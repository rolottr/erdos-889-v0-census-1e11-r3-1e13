#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <omp.h>

static uint32_t *sieve_primes(uint32_t limit, uint32_t *out_cnt) {
    uint8_t *comp = calloc((size_t)limit + 1, 1);
    if (!comp) exit(2);
    for (uint32_t i = 2; (uint64_t)i * i <= limit; i++) {
        if (!comp[i]) {
            for (uint32_t j = i * i; j <= limit; j += i) comp[j] = 1;
        }
    }
    uint32_t cnt = 0;
    for (uint32_t i = 2; i <= limit; i++) if (!comp[i]) cnt++;
    uint32_t *pr = malloc((size_t)cnt * sizeof(uint32_t));
    if (!pr) exit(2);
    uint32_t k = 0;
    for (uint32_t i = 2; i <= limit; i++) if (!comp[i]) pr[k++] = i;
    free(comp);
    *out_cnt = cnt;
    return pr;
}

static uint32_t *build_max_pf(uint32_t limit) {
    uint32_t *mpf = calloc((size_t)limit + 1, sizeof(uint32_t));
    if (!mpf) exit(2);
    for (uint32_t i = 2; i <= limit; i++) {
        if (mpf[i] == 0) {
            for (uint32_t j = i; j <= limit; j += i) mpf[j] = i;
        }
    }
    return mpf;
}

static inline uint64_t mulmod64(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)(((__uint128_t)a * b) % m);
}

static uint64_t powmod64(uint64_t a, uint64_t e, uint64_t m) {
    uint64_t r = 1;
    a %= m;
    while (e) {
        if (e & 1) r = mulmod64(r, a, m);
        a = mulmod64(a, a, m);
        e >>= 1;
    }
    return r;
}

static int is_prime64(uint64_t n) {
    if (n < 2) return 0;
    static const uint32_t sp[] = {2,3,5,7,11,13,17,19,23,29,31,37};
    for (int i = 0; i < 12; i++) {
        if (n == sp[i]) return 1;
        if (n % sp[i] == 0) return 0;
    }
    uint64_t d = n - 1;
    int s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    static const uint64_t bases[] = {2, 325, 9375, 28178, 450775, 9780504, 1795265022ULL};
    for (int i = 0; i < 7; i++) {
        uint64_t a = bases[i] % n;
        if (a == 0) continue;
        uint64_t x = powmod64(a, d, n);
        if (x == 1 || x == n - 1) continue;
        int comp = 1;
        for (int r = 1; r < s; r++) {
            x = mulmod64(x, x, n);
            if (x == n - 1) { comp = 0; break; }
        }
        if (comp) return 0;
    }
    return 1;
}

static uint64_t gcd64(uint64_t a, uint64_t b) {
    while (b) { uint64_t t = a % b; a = b; b = t; }
    return a;
}

static uint64_t pollard_brent(uint64_t n, uint64_t seed) {
    if ((n & 1) == 0) return 2;
    for (uint64_t c = seed; ; c++) {
        uint64_t y = 2, r = 1, q = 1, g = 1, ys = 2, x = 2;
        uint64_t m = 128;
        while (g == 1) {
            x = y;
            for (uint64_t i = 0; i < r; i++) y = (mulmod64(y, y, n) + c) % n;
            uint64_t k = 0;
            while (k < r && g == 1) {
                ys = y;
                uint64_t lim = (m < r - k) ? m : (r - k);
                for (uint64_t i = 0; i < lim; i++) {
                    y = (mulmod64(y, y, n) + c) % n;
                    uint64_t diff = (x > y) ? (x - y) : (y - x);
                    q = mulmod64(q, diff, n);
                }
                g = gcd64(q, n);
                k += m;
            }
            r <<= 1;
        }
        if (g == n) {
            do {
                ys = (mulmod64(ys, ys, n) + c) % n;
                uint64_t diff = (x > ys) ? (x - ys) : (ys - x);
                g = gcd64(diff, n);
            } while (g == 1);
        }
        if (g != n) return g;
    }
}

static uint32_t g_small_p[200];
static int g_n_small_p = 0;

static void factor_rec(uint64_t n, uint64_t *pf, int *npf, uint64_t seed) {
    if (n <= 1) return;
    if (is_prime64(n)) {
        pf[(*npf)++] = n;
        return;
    }
    uint64_t d = pollard_brent(n, seed);
    factor_rec(d, pf, npf, seed + 1);
    factor_rec(n / d, pf, npf, seed + 2);
}

static uint64_t fast_P3_check(uint64_t m, uint32_t k, uint64_t seed) {
    uint64_t gt[64];
    int ngt = 0;
    uint64_t x = m;
    for (int i = 0; i < g_n_small_p; i++) {
        uint32_t p = g_small_p[i];
        if ((uint64_t)p * p > x) break;
        if (x % p == 0) {
            do { x /= p; } while (x % p == 0);
            if (p > k) {
                gt[ngt++] = p;
                if (ngt >= 2 && x > 1) {
                    return gt[ngt - 2];
                }
            }
        }
    }
    if (x > 1 && x > k) {
        if (ngt >= 2) return gt[ngt - 2];
        uint64_t pf[64];
        int npf = 0;
        for (int i = 0; i < ngt; i++) pf[npf++] = gt[i];
        factor_rec(x, pf, &npf, seed);
        for (int i = 1; i < npf; i++) {
            uint64_t v = pf[i];
            int j = i - 1;
            while (j >= 0 && pf[j] < v) { pf[j + 1] = pf[j]; j--; }
            pf[j + 1] = v;
        }
        int uniq = 0;
        for (int i = 0; i < npf; i++) {
            if (uniq == 0 || pf[i] != pf[uniq - 1]) pf[uniq++] = pf[i];
        }
        return (uniq >= 3) ? pf[2] : 0;
    }
    return (ngt >= 3) ? gt[ngt - 3] : 0;
}

static uint32_t K3_bound(uint64_t N) {
    uint32_t k = 0;
    for (;;) {
        __uint128_t v = (__uint128_t)(k + 1) * (k + 1) * (k + 1);
        if (v - (k + 1) < (__uint128_t)N) k++;
        else break;
    }
    return k;
}

typedef struct {
    uint64_t Q;
    uint32_t p1;
    uint32_t p2;
} PairQ;

int main(int argc, char **argv) {
    if (argc < 7) {
        fprintf(stderr, "Usage: %s A B H p1_lo p1_hi p2_hi [parity_mode] [seg_w]\n", argv[0]);
        return 1;
    }
    uint64_t A = strtoull(argv[1], NULL, 10);
    uint64_t B = strtoull(argv[2], NULL, 10);
    uint64_t H = strtoull(argv[3], NULL, 10);
    uint32_t p1_lo = (uint32_t)strtoul(argv[4], NULL, 10);
    uint32_t p1_hi = (uint32_t)strtoul(argv[5], NULL, 10);
    uint32_t p2_hi = (uint32_t)strtoul(argv[6], NULL, 10);
    int parity_mode = (argc >= 8) ? atoi(argv[7]) : 0;
    uint64_t SEG_W = (argc >= 9) ? strtoull(argv[8], NULL, 10) : 5000000000ULL;
    SEG_W = (SEG_W / H) * H;
    if (SEG_W == 0) SEG_W = H * 1000ULL;
    if (p1_lo < 2 * H) { fprintf(stderr, "Error: need p1_lo >= 2*H\n"); return 1; }

    uint32_t npr = 0;
    uint32_t *primes = sieve_primes(p2_hi > 1000 ? p2_hi : 1000, &npr);
    for (uint32_t i = 0; i < npr && primes[i] <= 1000 && g_n_small_p < 200; i++) {
        g_small_p[g_n_small_p++] = primes[i];
    }

    size_t q_cap = 262144, q_cnt = 0;
    PairQ *pairs = malloc(q_cap * sizeof(PairQ));
    for (uint32_t i = 0; i < npr; i++) {
        uint32_t p1 = primes[i];
        if (p1 < p1_lo || p1 > p1_hi) continue;
        if (parity_mode == 1 && (i & 1) != 0) continue;
        if (parity_mode == 2 && (i & 1) != 1) continue;
        for (uint32_t j = i + 1; j < npr; j++) {
            uint32_t p2 = primes[j];
            if (p2 > p2_hi) break;
            if (q_cnt == q_cap) {
                q_cap *= 2;
                pairs = realloc(pairs, q_cap * sizeof(PairQ));
            }
            pairs[q_cnt].Q = (uint64_t)p1 * (uint64_t)p2;
            pairs[q_cnt].p1 = p1;
            pairs[q_cnt].p2 = p2;
            q_cnt++;
        }
    }
    if (q_cnt == 0) { fprintf(stderr, "No prime pairs!\n"); return 1; }

    uint64_t min_Q = pairs[0].Q;
    for (size_t i = 1; i < q_cnt; i++) if (pairs[i].Q < min_Q) min_Q = pairs[i].Q;
    uint32_t k3_max = K3_bound(B);
    uint64_t max_t = (B + k3_max + p1_hi) / min_Q + 16;
    if (max_t > 20000000ULL) {
        fprintf(stderr, "max_t=%llu too large\n", (unsigned long long)max_t);
        return 1;
    }
    uint32_t *max_pf = build_max_pf((uint32_t)max_t);

    uint64_t nsegs = (B - A + SEG_W) / SEG_W;
    uint64_t total_buckets = 0, total_uncov = 0, total_exceptions = 0;
    uint64_t total_fallback_checks = 0, max_fallback_k = 0;
    uint64_t seed_base = (parity_mode == 2) ? 7ULL : 1ULL;

    struct timespec ts0, ts1;
    clock_gettime(CLOCK_MONOTONIC, &ts0);

    #pragma omp parallel reduction(+:total_buckets,total_uncov,total_exceptions,total_fallback_checks) reduction(max:max_fallback_k)
    {
        uint64_t max_nb = SEG_W / H + 2;
        uint64_t *bits = malloc(((max_nb + 63) >> 6) * sizeof(uint64_t));

        #pragma omp for schedule(dynamic, 1)
        for (uint64_t si = 0; si < nsegs; si++) {
            uint64_t seg_lo = A + si * SEG_W;
            uint64_t seg_hi = seg_lo + SEG_W - 1;
            if (seg_hi > B) seg_hi = B;
            uint64_t nb = (seg_hi - seg_lo + H) / H;
            uint64_t nwords = (nb + 63) >> 6;
            memset(bits, 0, nwords * sizeof(uint64_t));

            uint64_t m_start_min = seg_lo + H - 1;
            uint64_t m_end_max = seg_hi + p1_hi;

            for (size_t qi = 0; qi < q_cnt; qi++) {
                uint64_t Q = pairs[qi].Q;
                uint32_t p1 = pairs[qi].p1;
                uint32_t p2 = pairs[qi].p2;
                uint64_t m_lim = seg_hi + p1;
                if (m_lim > m_end_max) m_lim = m_end_max;

                uint64_t t = (m_start_min + Q - 1) / Q;
                uint64_t m = t * Q;
                while (m <= m_lim) {
                    if (max_pf[t] > p2) {
                        int64_t b_lo = 0;
                        if (m + 1 > seg_lo + p1) {
                            uint64_t diff = (m - p1 + 1) - seg_lo;
                            b_lo = (int64_t)((diff + H - 1) / H);
                        }
                        int64_t b_hi;
                        if (m >= seg_hi) {
                            b_hi = (int64_t)nb - 1;
                        } else {
                            b_hi = (int64_t)((m - seg_lo + 1) / H) - 1;
                        }
                        if (b_hi >= (int64_t)nb) b_hi = (int64_t)nb - 1;
                        for (int64_t b = b_lo; b <= b_hi; b++) {
                            bits[b >> 6] |= (1ULL << (b & 63));
                        }
                    }
                    t++;
                    m += Q;
                }
            }

            total_buckets += nb;

            for (uint64_t b = 0; b < nb; b++) {
                if ((bits[b >> 6] >> (b & 63)) & 1ULL) continue;
                total_uncov++;
                uint64_t u_lo = seg_lo + b * H;
                uint64_t u_hi = u_lo + H - 1;
                if (u_hi > seg_hi) u_hi = seg_hi;

                uint64_t cur = u_hi;
                while (cur >= u_lo) {
                    uint32_t klim = K3_bound(cur);
                    int covered = 0;
                    for (uint32_t k = 0; k <= klim; k++) {
                        total_fallback_checks++;
                        uint64_t m = cur + k;
                        uint64_t p3_lb = fast_P3_check(m, k, seed_base);
                        if (p3_lb > k) {
                            if (k > max_fallback_k) max_fallback_k = k;
                            covered = 1;
                            if (m <= p3_lb) { cur = 0; break; }
                            uint64_t nxt = m - p3_lb;
                            if (nxt < u_lo) { cur = 0; break; }
                            cur = nxt;
                            break;
                        }
                    }
                    if (!covered) {
                        total_exceptions++;
                        #pragma omp critical
                        fprintf(stderr, "EXCEPTION FOUND: n=%llu\n", (unsigned long long)cur);
                        if (cur == u_lo) break;
                        cur--;
                    } else if (cur == 0) {
                        break;
                    }
                }
            }
        }
        free(bits);
    }

    clock_gettime(CLOCK_MONOTONIC, &ts1);
    double elapsed = (ts1.tv_sec - ts0.tv_sec) + 1e-9 * (ts1.tv_nsec - ts0.tv_nsec);

    printf("COVER889_FAST mode=%d A=%llu B=%llu H=%llu pairs=%zu max_t=%llu buckets=%llu uncov=%llu fb_checks=%llu max_fb_k=%llu exceptions=%llu elapsed=%.3fs\n",
           parity_mode, (unsigned long long)A, (unsigned long long)B, (unsigned long long)H,
           q_cnt, (unsigned long long)max_t,
           (unsigned long long)total_buckets, (unsigned long long)total_uncov,
           (unsigned long long)total_fallback_checks, (unsigned long long)max_fallback_k,
           (unsigned long long)total_exceptions, elapsed);

    free(primes); free(pairs); free(max_pf);
    return total_exceptions ? 10 : 0;
}
