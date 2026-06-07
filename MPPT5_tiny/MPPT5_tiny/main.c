/*
 * MPPT5_tiny.c
 *
 * Created: 27/05/2026 8:01:31 pm
 * Author : Teacher
 */ 

#define F_CPU 20000000UL
 
#include <avr/io.h>
#include <avr/cpufunc.h>
#include <util/delay.h>
#include <stdint.h>
//#include <stdlib.h>
#include <avr/interrupt.h>
//#include "lcd.h"
 
/* ===== CONFIG ===== */
#define SMALL_STEP          1
#define DUTY_MIN            5
#define DUTY_MAX            250
#define PWM_TOP             400
#define POWER_DEADBAND      200
#define BAUD_RATE           9600UL
#define USART_BAUD_VALUE    ((F_CPU * 64) / (16 * BAUD_RATE))
 
/* ADC thresholds (12-bit, 5V ref) — all parenthesized for macro safety */
#define BUS_HARD_MAX_ADC    ((uint16_t)(690))   // hard OVP limit
#define BUS_SOFT_MAX_ADC    ((uint16_t)(667))   // soft clamp begins here
#define BUS_RESUME_ADC      ((uint16_t)(647))   // resume MPPT below here
#define PANEL_MIN_ADC       ((uint16_t)(592)) // minimum panel voltage to start
#define PANEL_TRIP          ((uint16_t)(537)) // panel undervoltage trip
#define PV_VREF_MIN         PANEL_MIN_ADC
#define PV_VREF_MAX         ((uint16_t)(969))
 
#define current_c           163
#define voltage_c           567
#define bus_c               106
#define MPPT_AVG            20
#define MPPT_LOAD           40
 
/* ===== PI CONTROL ===== */
#define KP          1
#define KI          10
#define KP_BUS      5      // proportional only — no integral for bus clamp
#define I_LIMIT     5000    // anti-windup clamp
 
/* ================= GLOBALS ================= */
uint16_t v_adc, i_adc, bus_adc, mains_i_adc;
uint32_t power      = 0;
uint32_t prevPower  = 0;
 
uint8_t  mppt_counter       = 0;
uint8_t  mppt_counter_flag  = 0;
volatile uint8_t  pi_ticks      = 0;
volatile uint8_t  pi_ticks_flag = 0;
volatile uint8_t  lcd_flag      = 0;
 
uint16_t duty       = 0;
uint16_t v_ref      = 0;
uint8_t  dirr       = 0;
uint8_t  freeze_mppt= 0;
uint8_t  start      = 0;

uint16_t v_ref_saved = 0;
 
uint16_t solar_I    = 0;
//uint16_t mains      = 0;


/* Number of samples to accumulate before computing RMS */
#define RMS_SAMPLE_COUNT 256

/* EMA shift for offset tracking: time constant = (1 << EMA_SHIFT) * sample_period
   With shift=8 and ~10ms period => ~2.5s time constant, safely > one 50/60Hz cycle */
#define EMA_SHIFT 8
volatile uint16_t adc_count = 0;
volatile uint16_t send = 0;
volatile uint8_t send_flag = 0;
volatile uint8_t adc_flag = 0;
uint16_t counter = 0;
uint32_t voltage = 0;
uint32_t current = 0;
int32_t int_power = 0;

uint32_t V_mean_sq = 0;
uint32_t I_mean_sq = 0;
int32_t  mean_power = 0;

/* FIX: offsets tracked as Q8 fixed-point int32 for EMA, allowing live DC tracking */
int32_t v_offset_ema = 0;   /* = voltage_offset << EMA_SHIFT */
int32_t i_offset_ema = 0;   /* = current_offset << EMA_SHIFT */
 
/* UART */
volatile uint8_t send_store = 0;
volatile uint8_t tx_add     = 0;
volatile uint8_t rx_state   = 0;
volatile uint8_t rx_cmd     = 0;
volatile uint8_t rx_data    = 0;
 
uint8_t buffer3[90];
char    buffer[8];

/* ===== RX Forwarding Stream Storage ===== */
#define RX_PASSTHROUGH_LEN  14

volatile uint8_t rx_forward_ready = 0;
uint8_t rx_forward_buffer[RX_PASSTHROUGH_LEN];
 
/* ================= STATE MACHINES ================= */
typedef enum {
    MPPT_OFF,
    MPPT_SOFT,
    MPPT_RUN,
} mppt_state_t;
 
mppt_state_t mppt_state = MPPT_OFF;
 
typedef enum {
    LCD_NOR,
    LCD_OVP,
} lcd_mode_t;
 
lcd_mode_t lcd_status = LCD_NOR;
 
/* ================= PID CONTEXT ================= */
typedef struct {
    int32_t integral;
    uint8_t kp;
    uint8_t ki;
} pid_context_t;
 
pid_context_t panel_pid = {0, KP, KI};
 
/* ================= CLOCK ================= */
static void clock_init(void)
{
    ccp_write_io((void*)&(CLKCTRL.MCLKCTRLB),0);
}

/* ================= PLL =================== */
/*static void PLL_init(void)
{
	ccp_write_io((uint8_t *) &CLKCTRL.PLLCTRLA, CLKCTRL_MULFAC_2x_gc);
	//while (!(CLKCTRL.MCLKSTATUS & CLKCTRL_PLLS_bm));
}*/

/* ================= ADC ================= */
static void adc_init(void)
{
    VREF.CTRLA = VREF_ADC0REFSEL_4V34_gc;
    _delay_ms(1);
    ADC0.CTRLC = ADC_PRESC_DIV16_gc;
    ADC0.CTRLA = ADC_RESSEL_10BIT_gc | ADC_ENABLE_bm;
}
 
static uint16_t adc_read(uint8_t ch)
{
    ADC0.MUXPOS  = ch;
    ADC0.COMMAND = ADC_STCONV_bm;
    while (!(ADC0.INTFLAGS & ADC_RESRDY_bm));
    ADC0.INTFLAGS = ADC_RESRDY_bm;
    return ADC0.RES;
}
 
/* ================= PWM (TCA0) ================= */
/*static void pwm_init(void)
{
    //PORTMUX.TCAROUTEA   = PORTMUX_TCA0_PORTB_gc;
   // PORTB.DIRSET        = PIN0_bm;
    //PORTB.PIN0CTRL      = PORT_INVEN_bm;
 
    TCA0.SINGLE.PER     = PWM_TOP;
    TCA0.SINGLE.CMP0    = duty;
    TCA0.SINGLE.CTRLB   = TCA_SINGLE_WGMODE_SINGLESLOPE_gc | TCA_SINGLE_CMP0EN_bm;
    TCA0.SINGLE.CTRLA   = TCA_SINGLE_CLKSEL_DIV1_gc | TCA_SINGLE_ENABLE_bm;
}*/

/* ================= Timer D PWM ===================*/
void TIMER_TCD0_init(void)
{
	TCD0.CTRLA = TCD_CLKSEL_20MHZ_gc | TCD_CNTPRES_DIV1_gc | TCD_SYNCPRES_DIV1_gc;
	TCD0.CTRLB = TCD_WGMODE_DS_gc;
	//PORTMUX.TCDROUTEA = PORTMUX_TCD0_DEFAULT_gc;
	PORTA.DIRSET = PIN4_bm | PIN5_bm;
	ccp_write_io((void*)&(TCD0.FAULTCTRL),1 << TCD_CMPAEN_bp /* Compare A enable: enabled */
	| 0 << TCD_CMPA_bp /* Compare A value: disabled */
	| 0 << TCD_CMPB_bp /* Compare B value: disabled */
	| 1 << TCD_CMPBEN_bp /* Compare B enabled */
	);
	
	TCD0.CMPASET = 0;
	TCD0.CMPBSET = 401;
	TCD0.CMPBCLR = 400;
	
	TCD0.EVCTRLA = TCD_CFG_FILTER_gc /* Filter is enabled */
	| TCD_ACTION_FAULT_gc /* Event trigger a fault */
	| TCD_EDGE_RISE_HIGH_gc
	| 1 << TCD_TRIGEI_bp;
	
	TCD0.INPUTCTRLA=TCD_INPUTMODE_FREQ_gc;
	
	while (!(TCD0.STATUS & TCD_ENRDY_bm));
	TCD0.CTRLA |= TCD_ENABLE_bm;
}

/* =================OP AMP================= */
/*static void opamp_init(void)
{
	OPAMP.CTRLA = OPAMP_ENABLE_bm;
	OPAMP.TIMEBASE = F_CPU / 1000000;
	
	PORTD.PIN1CTRL = PORT_ISC_INPUT_DISABLE_gc;
	PORTD.PIN2CTRL = PORT_ISC_INPUT_DISABLE_gc;
	PORTD.PIN3CTRL = PORT_ISC_INPUT_DISABLE_gc;
	OPAMP.OP0INMUX = OPAMP_OP0INMUX_MUXNEG_INN_gc | OPAMP_OP0INMUX_MUXPOS_GND_gc;
	OPAMP.OP0CTRLA = OPAMP_RUNSTBY_bm | OPAMP_OP0CTRLA_OUTMODE_NORMAL_gc | OPAMP_ALWAYSON_bm;

	PORTD.DIRSET = PIN2_bm;
	
	PORTE.PIN1CTRL = PORT_ISC_INPUT_DISABLE_gc;
	PORTE.PIN2CTRL = PORT_ISC_INPUT_DISABLE_gc;
	PORTE.PIN3CTRL = PORT_ISC_INPUT_DISABLE_gc;
	OPAMP.OP2INMUX = OPAMP_OP2INMUX_MUXNEG_INN_gc | OPAMP_OP2INMUX_MUXPOS_GND_gc;
	OPAMP.OP2CTRLA = OPAMP_RUNSTBY_bm | OPAMP_OP2CTRLA_OUTMODE_NORMAL_gc | OPAMP_ALWAYSON_bm;

	PORTE.DIRSET = PIN2_bm;
	
}*/

/* ================= AC =================== */
/*uint8_t ac_calculate_trigger_voltage(uint16_t mV)
{
	uint8_t triggerVoltage = (((uint32_t)mV*256)/1023);
	return triggerVoltage;
}*/

void ac_init(void)
{
	PORTA.DIRSET=PIN7_bm;
	PORTA.PIN7CTRL = PORT_ISC_INPUT_DISABLE_gc;
	VREF.CTRLA = VREF_DAC0REFSEL_4V34_gc;
	AC0.MUXCTRLA = 0 << AC_INVERT_bp // Invert AC Output: disabled 
	| AC_MUXNEG_VREF_gc;
	//AC0.DACREF = ac_calculate_trigger_voltage(2816); // DAC Voltage
	//Reference: 1.207V 
	AC0.CTRLA = 1 << AC_ENABLE_bp  //Enable: enabled 
	| AC_HYSMODE_OFF_gc // No hysteresis 
	| AC_LPMODE_EN_gc // Power profile 0, lowest consumption and highest response time.
	
	| 1 << AC_OUTEN_bp //Output Buffer Enable: enabled 
	| 1 << AC_RUNSTDBY_bp; // Run in Standby Mode: disabled 
	//PORTMUX.ACROUTEA = PORTMUX_AC1_DEFAULT_gc;
} 

/* ================= Event user ================== */
void ac_trig_event_enable(void)
{
	EVSYS.ASYNCCH0 = 0x03; 
	EVSYS.ASYNCUSER6=EVSYS_ASYNCUSER0;
	//EVSYS.USEREVSYSEVOUTD = EVSYS_USER_CHANNEL0_gc;
}

 
/* ================= UART ================= */
void uart_init(void)
{
	PORTB.DIRSET = PIN2_bm;
	PORTB.DIRCLR = PIN3_bm;
	USART0.BAUD = USART_BAUD_VALUE;
	USART0.CTRLB = USART_TXEN_bm | USART_RXEN_bm;
	USART0.CTRLC = USART_CHSIZE_8BIT_gc;
	//PORTMUX.USARTROUTEA = PORTMUX_USART1_DEFAULT_gc;
	USART0.CTRLA = USART_RXCIE_bm;
}

 
ISR(USART0_DRE_vect)
{
    if (send_store != tx_add) {
        USART0.TXDATAL = buffer3[tx_add++];
    } else {
        USART0.CTRLA &= ~USART_DREIE_bm;
        send_store = 0;
        tx_add     = 0;
    }
}
 
ISR(USART0_RXC_vect)
{
    uint8_t b = USART0.RXDATAL;
    static uint8_t rx_index = 0;

    switch (rx_state) {
	    case 0:
	    if (b == '%') {
		    rx_state = 1;
	    }
	    break;
	    
	    case 1:
	    if (b == 'I') {
		    rx_forward_buffer[0] = '%';
		    rx_forward_buffer[1] = 'I';
		    rx_index = 2; // Start filling data fields right after header
		    rx_state = 2;
		    } else {
		    rx_state = 0; // Not our packet
	    }
	    break;
	    
	    case 2:
	    rx_forward_buffer[rx_index++] = b;
	    if (rx_index >= RX_PASSTHROUGH_LEN) {
		    if (rx_forward_buffer[RX_PASSTHROUGH_LEN - 1] == '\n') {
			    rx_forward_ready = 1; // Success! Frame is intact
		    }
		    rx_state = 0; // Reset state machine for the next packet
	    }
	    break;
	    
	    default:
	    rx_state = 0;
	    break;
    }
}
 
static void uart_tx_byte(uint8_t b)
{
    if (send_store < sizeof(buffer3))
        buffer3[send_store++] = b;
}
 
static void uart_tx_u16(uint16_t value)
{
    uart_tx_byte(value & 0xFF);
    uart_tx_byte((value >> 8) & 0xFF);
}
 
static void uart_tx_u32(uint32_t value)
{
    for (uint8_t i = 0; i < 4; i++)
        uart_tx_byte((value >> (i * 8)) & 0xFF);
}
 
static void uart_start(void)
{
    USART0.CTRLA |= USART_DREIE_bm;
}
 
/* ================= TIMER (1 ms @ 24MHz) ================= */
static void timer_init(void)
{
    TCB0.CCMP    = 12000;
    TCB0.CTRLA   = TCB_CLKSEL_CLKDIV1_gc | TCB_ENABLE_bm;
    TCB0.INTCTRL = TCB_CAPT_bm;
}
 
ISR(TCB0_INT_vect)
{
    static uint16_t lcd_tick = 0;
	
	adc_flag = 1;
 
    if (++lcd_tick >= 2000) {
        lcd_tick = 0;
        lcd_flag = 1;
    }
    if (++pi_ticks >= 5) {
        pi_ticks      = 0;
        pi_ticks_flag = 1;
    }
    TCB0.INTFLAGS = TCB_CAPT_bm;
}
 
/* ================= DUTY ================= */
static void update_duty(uint16_t x)
{
    duty           = x;
    TCA0_SINGLE_CMP0 = x;
	
	/* new part */
	int16_t cmpB = 401 - duty;

	if (cmpB < 0) cmpB = 0;
	if (cmpB > PWM_TOP + 1) cmpB = PWM_TOP + 1;

	TCD0.CMPASET = duty;
	TCD0.CMPBSET = cmpB;

	TCD0.CTRLE = TCD_SYNCEOC_bm;
}
 
/* ================= PID ================= */
static void PID(uint16_t Vr, uint16_t Vd, pid_context_t *pid)
{
    int16_t error    = (int16_t)Vd - (int16_t)Vr;
    pid->integral   += error;
 
    if (pid->integral >  I_LIMIT) pid->integral =  I_LIMIT;
    if (pid->integral < -I_LIMIT) pid->integral = -I_LIMIT;
 
    int32_t new_duty = ((int32_t)(pid->kp * error) >> 2)
                     + ((int32_t)(pid->ki * pid->integral) >> 7);
 
    if (new_duty > DUTY_MAX) new_duty = DUTY_MAX;
    if (new_duty < DUTY_MIN) new_duty = DUTY_MIN;
 
    update_duty((uint16_t)new_duty);
}
 
/* ================= SOFT START ================= */
static void softstart_run(void)
{
    duty++;
    update_duty(duty);
    if (duty >= DUTY_MIN) {
        v_ref      = v_adc;
        prevPower  = 0;
        mppt_state = MPPT_RUN;
        start      = 0;
        dirr       = 0;
        freeze_mppt = 0;
        panel_pid.integral = (int32_t)duty << 7; // bumpless entry into MPPT_RUN
    }
}
 
/* ================= BUS VOLTAGE CLAMP ================= */
static void bus_voltage_clamp(void)
{
    /* --- Resume --- */
    if (freeze_mppt && (bus_adc < BUS_RESUME_ADC)) {
        freeze_mppt        = 0;
        v_ref              = v_adc;   // anchor to where clamp settled
        prevPower          = 0;       // fresh MPPT start
        dirr               = 0;
		power              = 0;
		mppt_counter       = MPPT_LOAD;
		panel_pid.integral = (int32_t)duty << 7;
		//mppt_state         = MPPT_SOFT;
        // integral already mirrors current duty from shadowing during freeze
        return;
    }
 
    /* --- Hard OVP --- */
    else if (bus_adc >= BUS_HARD_MAX_ADC) {
        lcd_status         = LCD_OVP;
        mppt_state         = MPPT_OFF;
        panel_pid.integral = 0;
        dirr               = 0;
        freeze_mppt        = 1;
        update_duty(0);
        return;
    }
 
    /* --- Soft clamp: proportional only, one direction (reduce only) --- */
    else if (bus_adc >= BUS_SOFT_MAX_ADC) {
        freeze_mppt = 1;
 
        int16_t bus_error = (int16_t)(bus_adc - BUS_SOFT_MAX_ADC);
        int16_t step      = (bus_error * KP_BUS) >> 4;
 
        uint16_t new_duty = (duty > (uint16_t)step) ? duty - (uint16_t)step : 0;
        update_duty(new_duty);
 
        /* Shadow integral so resume is bumpless */
        panel_pid.integral = (int32_t)duty << 7;
    }
	
}
 
/* ================= MPPT (Perturb & Observe) ================= */
static void MPPT_PO(void)
{
    if (power < prevPower) dirr ^= 1;
 
    if (!dirr) v_ref -= SMALL_STEP;
    else       v_ref += SMALL_STEP;
 
    if (v_ref > PV_VREF_MAX) v_ref = PV_VREF_MAX;
    if (v_ref < PV_VREF_MIN) v_ref = PV_VREF_MIN;
 
    prevPower = power;
    power     = 0;
}
 
/* ================= DISPLAY HELPER ================= */
/* static float convert(uint16_t voltage, uint16_t current)
{
    return (voltage * voltage_c) * (current * current_c);
} */
 
/* ================= MAIN ================= */
int main(void)
{
    clock_init();
    adc_init();
    //pwm_init();
    timer_init();
	//opamp_init();
    uart_init();
    //i2c_init();
    //lcd_init();
	//PLL_init();
	TIMER_TCD0_init();
	//ac_init();
	//ac_trig_event_enable();
	
    sei();
 
    /* Calibrate current sensor zero-point */
    uint32_t solar_I_cal = 0;
    //uint32_t mains_cal   = 0;
    for (uint8_t i = 0; i < 32; i++) {
        solar_I_cal += adc_read(ADC_MUXPOS_AIN3_gc);
        //mains_cal   += adc_read(ADC_MUXPOS_AIN5_gc);
        _delay_us(5);
    }
    solar_I = (uint16_t)(solar_I_cal >> 5);
    //mains   = (uint16_t)(mains_cal   >> 5);
	
	uint32_t mains_I_Cab = 0;
	uint32_t mains_V_Cab = 0;
	for (uint8_t i = 0; i < 200; i++) {
		mains_I_Cab += adc_read(ADC_MUXPOS_AIN1_gc);
		mains_V_Cab += adc_read(ADC_MUXPOS_AIN2_gc);
	}
	 /* Initialise EMA accumulators in Q8 fixed-point */
	v_offset_ema = (int32_t)(mains_V_Cab / 200) << EMA_SHIFT;
	i_offset_ema = (int32_t)(mains_I_Cab / 200) << EMA_SHIFT;
 
    while (1)
    {
        /* --- ADC readings --- */
        v_adc   = adc_read(ADC_MUXPOS_AIN6_gc);
 
        int16_t i_raw = (int16_t)adc_read(ADC_MUXPOS_AIN3_gc) - (int16_t)solar_I;
        i_adc = (i_raw < 0) ? 0 : (uint16_t)i_raw;
 
        bus_adc = adc_read(ADC_MUXPOS_AIN7_gc);
 
        /*int16_t m_raw = (int16_t)adc_read(ADC_MUXPOS_AIN5_gc) - (int16_t)mains;
        mains_i_adc = (m_raw < 0) ? 0 : (uint16_t)m_raw;*/
 
        /* --- Panel undervoltage trip --- */
        if (v_adc < PANEL_TRIP) {
            update_duty(0);
            prevPower          = 0;
            dirr               = 0;
            mppt_state         = MPPT_OFF;
            pi_ticks           = 0;
            pi_ticks_flag      = 0;
            mppt_counter       = 0;
            mppt_counter_flag  = 0;
            panel_pid.integral = 0;
            freeze_mppt        = 0;
        }
 
        /* --- Control loop (5 ms cadence) --- */
        if (pi_ticks_flag)
        {
            pi_ticks_flag = 0;
 
            bus_voltage_clamp();
 
            switch (mppt_state)
            {
                case MPPT_OFF:
                    if (v_adc > PANEL_MIN_ADC) {
                        update_duty(0);
                        mppt_state = MPPT_SOFT;
                    }
                    break;
 
                case MPPT_SOFT:
                    start++;
                    if (start >= 128) {
                        softstart_run();
                        start = 0;
						//freeze_mppt = 0;
                    }
                    break;
 
                case MPPT_RUN:
                    if (lcd_status == LCD_OVP)
                        lcd_status = LCD_NOR;
 
                    if (!freeze_mppt && mppt_counter)
                        mppt_counter--;
 
                    if (freeze_mppt) {
                        /* Duty already managed by bus_voltage_clamp.
                           Integral shadowed there — nothing to do here. */
                    }
                    else {
                        /* Accumulate power samples */
                        if (mppt_counter < MPPT_AVG)
                            power += v_adc * i_adc;
 
                        /* Perturb & Observe */
                        if (!mppt_counter) {
                            MPPT_PO();
                            mppt_counter = MPPT_LOAD;
                        }
 
                        /* Panel voltage PID */
                        PID(v_ref, v_adc, &panel_pid);
                    }
                    break;
            }
        }
 
        /* --- LCD / UART (2 s cadence) --- */
        if (lcd_flag)
        {
            lcd_flag = 0;
 
            /* Telemetry packet */
            uart_tx_byte('%');
            uart_tx_byte('S');
            uart_tx_u32(0);           // placeholder power field
            uart_tx_u32(v_adc);
            uart_tx_u16(i_adc);
            
			
			uart_tx_byte(0);
			uart_tx_byte('%');
			uart_tx_byte('M');
			uart_tx_u32((uint32_t)mean_power);    /*FIX: was uart_tx_u32(int_power) */
			uart_tx_u32(V_mean_sq);
			uart_tx_u16((uint16_t)I_mean_sq);
			
			if (rx_forward_ready) {
				// Stream the captured array into the output buffer
				for (uint8_t i = 0; i < RX_PASSTHROUGH_LEN; i++) {
					uart_tx_byte(rx_forward_buffer[i]);
				}
				rx_forward_ready = 0; // Clear flag for next block
			}
			else {
				// Fallback placeholder structure to maintain fixed layout structure
				uart_tx_byte('%');
				uart_tx_byte('f');
				uart_tx_u32(0); // Empty mean_power
				uart_tx_u32(0); // Empty V_mean_sq
				uart_tx_u16(0); // Empty I_mean_sq
			}
			
			uart_start();
			
 
           /* lcd_clear();
 
            switch (lcd_status)
            {
                case LCD_NOR:
                    lcd_gotoxy(1, 1);
                    lcd_print("P1:");
                    utoa(convert(v_adc, i_adc), buffer, 10);
                    lcd_print(buffer);
                    lcd_gotoxy(10, 1);
                    lcd_print("C1:");
                    utoa(i_adc * current_c, buffer, 10);
                    lcd_print(buffer);
 
                    lcd_gotoxy(1, 2);
                    lcd_print("V1:");
                    utoa(v_adc * voltage_c, buffer, 10);
                    lcd_print(buffer);
 
                    lcd_gotoxy(1, 3);
                    lcd_print("BUS:");
                    dtostrf(bus_adc * bus_c, 3, 2, buffer);
                    lcd_print(buffer);
                    break;
 
                case LCD_OVP:
                    lcd_gotoxy(1, 1);
                    lcd_print("OV Protection");
                    break;
            } */
        }
		if (adc_flag)
			{
				adc_flag = 0;

				if (counter >= RMS_SAMPLE_COUNT)
				{
					V_mean_sq = voltage / counter;
					I_mean_sq = current / counter;
					mean_power = int_power / counter;   //FIX: signed 

					voltage   = 0;
					current   = 0;
					int_power = 0;
					counter   = 0;

				}
				else
				{
				// FIX: Read both channels back-to-back to minimise phase skew 
					uint16_t v_raw = adc_read(ADC_MUXPOS_AIN2_gc);
					uint16_t i_raw = adc_read(ADC_MUXPOS_AIN1_gc);

					// FIX: Update EMA offsets while AC is flowing.
					//   EMA update: acc += (new_sample - (acc >> SHIFT))
					 //  DC offset estimate = acc >> SHIFT                 
					v_offset_ema += (int32_t)v_raw - (v_offset_ema >> EMA_SHIFT);
					i_offset_ema += (int32_t)i_raw - (i_offset_ema >> EMA_SHIFT);

					int16_t v_sample = (int16_t)v_raw - (int16_t)(v_offset_ema >> EMA_SHIFT);
					int16_t i_sample = (int16_t)i_raw - (int16_t)(i_offset_ema >> EMA_SHIFT);

					// FIX: cast to int32_t before multiply to prevent signed overflow
					voltage   += (uint32_t)((int32_t)v_sample * v_sample);
					current   += (uint32_t)((int32_t)i_sample * i_sample);
					int_power += (int32_t)v_sample * i_sample;  // FIX: signed accumulator 

					counter++;
				}
        }
    }
}


