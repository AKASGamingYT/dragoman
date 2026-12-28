// tree.c, stp.c and the program of the switch chip's own processor (carrier.c), joined to a made-up switch chip. Front port 8 leads to the root of the tree, which stp.c
// plays as well; other ports send spanning tree packets that say nothing of use, as fast as they like. The way to the root must stay open.
#include <assert.h>
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ucontext.h>

#include "../main/config.h"
#include "../main/tree.h"

// carrier.c for a PC. It starts every transfer and then waits for it to end: there the transfer is done.
#define __sfr static uint8_t
#define __xdata
#define __code
#define __at(address)
#define R_BUSY transfer()
#define D_UNITS *move()
#define main carrier
#include "../carrier/carrier.c"
#undef main

enum { UPLINK = 7, RING = 85 };        // the network port's 6 KB hold 85 such packets
enum { BUS_US = 3500, REG_US = 30 };   // a register over the two wires: 45 bits of 75 us; and in the chip's own program, a guess on the slow side
static uint16_t regs[65536];
static uint8_t ring[RING][72], tx[80];
static int first, waiting, came[8], code_bytes;
static double now, carrier_at, second_at, flood_at, away, looked_at, judge_from, end_at;   // us
static int flooders, pace;             // ports, a bit each; packets a second from each
static bool older;                     // an older program is running in the chip
static stp_t root;
static ucontext_t esp, chip;
static jmp_buf over;
static void (*task)(void *);

// --- the chip -----------------------------------------------------------------------------------------------------------------------------------------------

static void arrive(int port, const uint8_t *bpdu)
{
    came[port]++;
    if (waiting == RING) return;
    uint8_t *f = ring[(first + waiting++) % RING];
    memset(f, 0, 72);
    memcpy(f, (const uint8_t[]){0x01, 0x80, 0xC2}, 3);
    f[12] = 0x88, f[13] = 0x99, f[19] = port, f[22] = f[23] = 0x42, f[24] = 3;
    memcpy(f + 25, bpdu, 36);
}

static uint8_t transfer(void)          // a register, read or written by carrier.c
{
    uint16_t a = R_AH << 8 | R_AL, v = R_WH << 8 | R_WL;
    carrier_at += REG_US;
    if (carrier_at > now) swapcontext(&chip, &esp);
    if (R_GO == 3) {
        if (a == 0x1A0C && waiting) first = (first + 1) % RING, waiting--;
        else if (a == 0x1A0D && tx[8 + 19] == 1 << UPLINK) stp_receive(&root, 0, tx + 8 + 25, 36);
        else regs[a] = v;
    } else {
        v = a == 0x1A04 ? waiting : a >= 0x1A00 && a < 0x1B00 ? 0 : regs[a];
        R_RH = v >> 8, R_RL = v;
    }
    return 0;
}

static uint8_t *move(void)             // between carrier.c's memory and the network port
{
    static uint8_t units;
    if (units) {
        uint8_t *m = (uint8_t *)((uintptr_t)in + (int16_t)((D_XH << 8 | D_XL) - (uint16_t)(uintptr_t)in));
        if (D_NH & 0x80) memcpy(tx, m, 8 * units);
        else memcpy(m, ring[first], 8 * units);
        units = 0;
    }
    return &units;
}

static void judge(void)                // whether the way to the root was open since the last look
{
    bool open = (regs[0x0A00] >> 2 * UPLINK & 3) == 3 && stp_state(&root, 0) == STP_FORWARDING;
    if (now > judge_from && !open) away += now - looked_at;
    looked_at = now;
}

static void pass(double us)
{
    static uint8_t poor[36] = {0, 0, 2, 2, 0x7C, [29] = 20, [31] = 2, [33] = 15};
    memset(poor + 5, 0xF0, 22);
    for (double end = now + us; now < end;) {
        double at = second_at < flood_at ? second_at : flood_at;
        now = at < end ? at : end;
        if (now == second_at) stp_second(&root), second_at += 1e6;
        if (now == flood_at) {
            for (int p = 0; p < 8; p++) if (flooders >> p & 1) arrive(p, poor);
            flood_at += 1e6 / pace * (.5 + rand() / (double)RAND_MAX);
        }
        if (!(regs[0x130C] & 0x20) || regs[0x1322] & 0x10) carrier_at = now;
        else if (older) regs[3] = 0xA500 | ((int)(now / 20000) & 0xFF);
        else if (carrier_at < now) swapcontext(&esp, &chip);
        judge();
        if (now > end_at) longjmp(over, 1);
    }
}

// --- what tree.c calls --------------------------------------------------------------------------------------------------------------------------------------

bool bus_read(uint16_t reg, uint16_t *v) { pass(BUS_US); *v = regs[reg]; return true; }
bool bus_write(uint16_t reg, uint16_t v)
{
    pass(BUS_US);
    regs[reg] = v;
    if (reg >= 0xE000) code_bytes++, older = false;
    return true;
}
void bus_lock(void) {}
void bus_unlock(void) {}
void chip_lock(void) {}
void chip_unlock(void) {}
int64_t esp_timer_get_time(void) { return now; }
void vTaskDelay(int ms) { pass(ms * 1e3); }
int xTaskCreate(void (*f)(void *), const char *name, int stack, void *arg, int priority, void *handle) { task = f; return 1; }

static void to_us(void *arg, int port, const uint8_t *bpdu, int len) { arrive(UPLINK, bpdu); }

// Two minutes of packets from `ports`. Returns the seconds without a way to the root.
static double flood(int ports, int packets, bool guard)
{
    static uint8_t stack[1 << 18];
    static config_t c;
    memset(regs, 0, sizeof regs);
    memset(came, 0, sizeof came);
    first = waiting = code_bytes = 0;
    now = carrier_at = away = looked_at = 0;
    judge_from = 40e6, end_at = judge_from + 120e6;
    second_at = rand() % 1000000 + 1, flood_at = packets ? judge_from : 1e18;
    flooders = ports, pace = packets;
    regs[0x1352 + UPLINK] = 0x16;
    c = (config_t){.stp = true, .priority = 0x8000};
    for (int p = 0; p < 8; p++) {
        c.port[p].tree = true;
        if (ports >> p & 1) regs[0x1352 + p] = 0x16, c.port[p].guard = guard, c.port[p].edge = EDGE_YES;
    }
    if (older) regs[0x130C] = 0x20;
    stp_init(&root, (const uint8_t[]){2, 0, 0, 0, 0, 1}, 0x1000, to_us, NULL);
    stp_link(&root, 0, true, 1000, true);
    getcontext(&chip);
    chip.uc_stack.ss_sp = stack, chip.uc_stack.ss_size = sizeof stack;
    makecontext(&chip, carrier, 0);
    tree_start((const uint8_t[]){2, 0, 0, 0, 0, 9});
    tree_config(&c);
    if (!setjmp(over)) task(NULL);
    printf("ports %02x, %4d packets/s each, BPDU guard %-3s: %5.1f s of 120 without a way to the root\n", ports, packets, guard ? "on" : "off", away / 1e6);
    return away;
}

int main(void)
{
    setlinebuf(stdout);
    double bad = 0;
    for (int guard = 0; guard < 2; guard++)
        for (int i = 0; i < 5; i++) bad += flood(0x01, (const int[]){0, 2, 50, 200, 1000}[i], guard);
    bad += flood(0x7F, 50, false);     // from all the others at once
    assert(!bad);
    older = true;                      // left running by the firmware before: it is replaced
    bad = flood(0, 0, false);
    assert(!older && code_bytes && !bad);
    puts("tree: ok");
}
