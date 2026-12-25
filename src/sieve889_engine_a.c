#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <omp.h>

/*
 * Engine A (Fast Bucketed) for Erdos #889 (exact C_3, C_4, C_5 census up to N <= 10^11):
 * - Descending suffix-max coverage: v_0(n) >= r iff max_{m>=n} (P_r(m) - m) >= 1 - n.
 * - Splits primes at Q = 563 (since 563*569*571*577 = 105.5e9 > 10^11 + 5000,
 *   every m <= 10^11 + 5000 has at most 3 distinct prime factors >= 563).
 * - Primes p <= 557 (102 primes): top-5 prime indices packed in 7-bit slots in uint64_t.
 * - Primes 563 <= p <= 4641: smallest such prime dividing m recorded in min_big[j].
 * - Primes p <= sqrt(M) (= 316,237): log2 scaled by 128 accumulated in uint16_t log_cnt,
 *   detecting any single prime factor > 316,237 with >1000-unit safety margin.
 * - Running descending offsets + super-segment bucketing: ZERO divisions per super-segment!
 */

static uint32_t Kr_bound(uint64_t N, int r) {
    uint32_t k = 0;
    for (;;) {
        __uint128_t v = 1;
        for (int i = 0; i < r; i++) v *= (k + 1);
        if (v - (k + 1) < (__uint128_t)N) k++;
        else break;
    }
    return k;
}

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

static inline uint64_t fnv_str(uint64_t h, const char *s) {
    while (*s) {
        h ^= (uint8_t)(*s++);
        h *= 1099511628211ULL;
    }
    return h;
}

typedef struct {
    uint64_t c3, c4, c5;
    uint64_t max_e3, max_e4, max_e5;
    uint64_t fnv4_dec, fnv5_dec;
} ChunkRes;

#define SUPER_BITS 16U
#define SUPER_W    (1U << SUPER_BITS) /* 65536 -> log_cnt 128 KB + min_big 128 KB = 256 KB */
#define SUPER_MASK (SUPER_W - 1U)
#define MINI_W     16384U             /* 4 mini-blocks per super-seg */

typedef struct {
    uint32_t off;
    uint16_t delta;
    uint16_t pad;
    uint32_t step; /* 0 for prime powers (pre-expanded into buckets) */
} SBNode;

typedef struct {
    SBNode *data;
    uint32_t len;
    uint32_t cap;
} SBucket;

static inline void sb_push(SBucket *b, uint32_t off, uint16_t delta, uint32_t step) {
    if (b->len == b->cap) {
        b->cap = b->cap ? b->cap * 2U : 16U;
        b->data = realloc(b->data, (size_t)b->cap * sizeof(SBNode));
    }
    b->data[b->len].off = off;
    b->data[b->len].delta = delta;
    b->data[b->len].step = step;
    b->len++;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s N [do_fnv_1e9]\n", argv[0]);
        return 1;
    }
    uint64_t N = strtoull(argv[1], NULL, 10);
    int do_fnv = (argc >= 3) ? atoi(argv[2]) : 0;
    if (N > 100000000000ULL) {
        fprintf(stderr, "N > 1e11 exceeds Q=563 theorem bound\n");
        return 1;
    }

    uint32_t K3 = Kr_bound(N, 3);
    uint32_t K4 = Kr_bound(N, 4);
    uint32_t K5 = Kr_bound(N, 5);
    uint64_t M = N + K3;
    uint32_t PMAX = (uint32_t)(sqrt((double)M)) + 16;
    while ((uint64_t)PMAX * PMAX <= M) PMAX++;

    uint32_t nprimes = 0;
    uint32_t *primes = sieve_primes(PMAX, &nprimes);

    uint32_t n_small = 0, n_mid = 0, n_direct = 0;
    for (uint32_t i = 0; i < nprimes; i++) {
        if (primes[i] <= 557) n_small = i + 1;
        if (primes[i] <= 4641) n_mid = i + 1;
        if (primes[i] <= SUPER_W) n_direct = i + 1;
    }

    uint32_t sp_val[128];
    memset(sp_val, 0, sizeof(sp_val));
    for (uint32_t i = 0; i < n_small; i++) sp_val[i + 1] = primes[i];

    uint16_t *log_shift = malloc((size_t)nprimes * sizeof(uint16_t));
    for (uint32_t i = 0; i < nprimes; i++) {
        uint16_t lq = (uint16_t)floor(128.0 * log2((double)primes[i]));
        log_shift[i] = (uint16_t)(lq << 3);
    }

    typedef struct { uint64_t pk; uint16_t lsh; } PPower;
    size_t pp_cap = 65536, pp_cnt = 0;
    PPower *ppowers = malloc(pp_cap * sizeof(PPower));
    for (uint32_t i = 0; i < nprimes; i++) {
        uint64_t p = primes[i];
        __uint128_t pk = (__uint128_t)p * p;
        while (pk <= (__uint128_t)M) {
            if (pp_cnt == pp_cap) {
                pp_cap *= 2;
                ppowers = realloc(ppowers, pp_cap * sizeof(PPower));
            }
            ppowers[pp_cnt].pk = (uint64_t)pk;
            ppowers[pp_cnt].lsh = log_shift[i];
            pp_cnt++;
            pk *= p;
        }
    }

    /* Split prime powers into small (<= SUPER_W) vs large (> SUPER_W) */
    size_t pp_small_cnt = 0, pp_large_cnt = 0;
    for (size_t i = 0; i < pp_cnt; i++) {
        if (ppowers[i].pk <= SUPER_W) pp_small_cnt++;
        else pp_large_cnt++;
    }
    PPower *pp_small = malloc((pp_small_cnt + 1) * sizeof(PPower));
    PPower *pp_large = malloc((pp_large_cnt + 1) * sizeof(PPower));
    size_t si_s = 0, si_l = 0;
    for (size_t i = 0; i < pp_cnt; i++) {
        if (ppowers[i].pk <= SUPER_W) pp_small[si_s++] = ppowers[i];
        else pp_large[si_l++] = ppowers[i];
    }

    uint64_t thr[16];
    int nthr = 0;
    for (uint64_t t = 10; t <= N; t *= 10) thr[nthr++] = t;
    if (nthr == 0 || thr[nthr - 1] != N) thr[nthr++] = N;

    typedef struct { uint64_t lo, hi; int thr_idx; } Chunk;
    size_t c_cap = 4096;
    Chunk *chunks = malloc(c_cap * sizeof(Chunk));
    int nchunks = 0;
    uint64_t prev = 0;
    uint64_t max_chunk = (N >= 10000000000ULL) ? 100000000ULL : 10000000ULL;
    if (do_fnv && N <= 1000000000ULL) max_chunk = N;
    for (int ti = 0; ti < nthr; ti++) {
        uint64_t cur = prev + 1;
        uint64_t end = thr[ti];
        while (cur <= end) {
            uint64_t hi = cur + max_chunk - 1;
            if (hi > end) hi = end;
            if ((size_t)nchunks == c_cap) {
                c_cap *= 2;
                chunks = realloc(chunks, c_cap * sizeof(Chunk));
            }
            chunks[nchunks].lo = cur;
            chunks[nchunks].hi = hi;
            chunks[nchunks].thr_idx = ti;
            nchunks++;
            cur = hi + 1;
        }
        prev = end;
    }

    ChunkRes *cres = calloc((size_t)nchunks, sizeof(ChunkRes));
    struct timespec ts0, ts1;
    clock_gettime(CLOCK_MONOTONIC, &ts0);

    #pragma omp parallel
    {
        uint16_t *log_cnt = malloc(SUPER_W * sizeof(uint16_t));
        uint16_t *min_big = malloc(SUPER_W * sizeof(uint16_t));
        uint64_t *pslots  = malloc(MINI_W * sizeof(uint64_t));
        uint32_t max_segs = (uint32_t)((max_chunk + K3 + SUPER_W) >> SUPER_BITS) + 4;
        SBucket *bkts = calloc(max_segs, sizeof(SBucket));
        /* Per-prime descending running offset within chunk for primes[n_small .. n_direct-1] */
        uint32_t *dir_off = malloc((n_direct + 1) * sizeof(uint32_t));
        uint32_t *pps_off = malloc((pp_small_cnt + 1) * sizeof(uint32_t));

        #pragma omp for schedule(dynamic, 1)
        for (int ci = 0; ci < nchunks; ci++) {
            uint64_t c_lo = chunks[ci].lo;
            uint64_t c_hi = chunks[ci].hi;
            uint32_t k3c = Kr_bound(c_hi, 3);
            uint64_t c_M = c_hi + k3c;
            uint64_t total_len = c_M - c_lo + 1;
            uint32_t nsegs = (uint32_t)((total_len + SUPER_W - 1) >> SUPER_BITS);

            /* We index segments s = 0 .. nsegs-1 DESCENDING from c_M:
               seg s covers [c_M - (s+1)*SUPER_W + 1, c_M - s*SUPER_W] clipped to c_lo.
               Let d = c_M - m in [0, total_len - 1].
               Segment s has d in [s*SUPER_W, min(total_len-1, (s+1)*SUPER_W - 1)].
               Within segment s, local index is k = d - s*SUPER_W in [0, len-1],
               where m = c_M - (s*SUPER_W + k) = seg_hi - k! */
            for (uint32_t s = 0; s < nsegs; s++) bkts[s].len = 0;

            /* Seed bucketed primes p > SUPER_W in descending coordinate d = c_M - m */
            for (uint32_t i = n_direct; i < nprimes; i++) {
                uint32_t p = primes[i];
                if ((uint64_t)p > c_M) break;
                uint64_t d0 = c_M % p; /* c_M - d0 is largest multiple of p <= c_M */
                if (d0 < total_len) {
                    sb_push(&bkts[d0 >> SUPER_BITS], (uint32_t)(d0 & SUPER_MASK),
                            (uint16_t)(log_shift[i] | 1U), p);
                }
            }
            /* Seed bucketed prime powers pk > SUPER_W */
            for (size_t i = 0; i < pp_large_cnt; i++) {
                uint64_t pk = pp_large[i].pk;
                if (pk > c_M) continue;
                uint64_t d = c_M % pk;
                uint16_t lsh = pp_large[i].lsh;
                while (d < total_len) {
                    sb_push(&bkts[d >> SUPER_BITS], (uint32_t)(d & SUPER_MASK), lsh, 0);
                    d += pk;
                }
            }

            /* Seed direct primes p in [563, SUPER_W] and small prime powers pk <= SUPER_W */
            for (uint32_t i = n_small; i < n_direct; i++) {
                dir_off[i] = (uint32_t)(c_M % primes[i]);
            }
            for (size_t i = 0; i < pp_small_cnt; i++) {
                pps_off[i] = (uint32_t)(c_M % pp_small[i].pk);
            }

            int64_t suf3 = -(int64_t)(c_M + 1000000ULL);
            int64_t suf4 = suf3;
            int64_t suf5 = suf3;
            uint64_t c3 = 0, c4 = 0, c5 = 0;
            uint64_t max_e3 = 0, max_e4 = 0, max_e5 = 0;
            uint64_t h4 = 14695981039346656037ULL;
            uint64_t h5 = 14695981039346656037ULL;
            char fbuf[32];

            for (uint32_t s = 0; s < nsegs; s++) {
                uint64_t d_base = (uint64_t)s << SUPER_BITS;
                uint32_t len = (d_base + SUPER_W <= total_len) ? SUPER_W : (uint32_t)(total_len - d_base);
                uint64_t seg_hi = c_M - d_base; /* m = seg_hi - k for k in [0, len-1] */

                memset(log_cnt, 0, len * sizeof(uint16_t));
                memset(min_big, 0, len * sizeof(uint16_t));

                /* 1. Direct mid primes 563 <= p <= 4641 */
                for (uint32_t i = n_small; i < n_mid; i++) {
                    uint32_t p = primes[i];
                    uint16_t delta = (uint16_t)(log_shift[i] | 1U);
                    uint32_t k = dir_off[i];
                    for (; k < len; k += p) {
                        log_cnt[k] += delta;
                        if (min_big[k] == 0) min_big[k] = (uint16_t)p;
                    }
                    dir_off[i] = k - len;
                }
                /* 2. Direct large primes 4643 <= p <= SUPER_W */
                for (uint32_t i = n_mid; i < n_direct; i++) {
                    uint32_t p = primes[i];
                    uint16_t delta = (uint16_t)(log_shift[i] | 1U);
                    uint32_t k = dir_off[i];
                    for (; k < len; k += p) {
                        log_cnt[k] += delta;
                    }
                    dir_off[i] = k - len;
                }
                /* 3. Small prime powers pk <= SUPER_W */
                for (size_t i = 0; i < pp_small_cnt; i++) {
                    uint32_t pk = (uint32_t)pp_small[i].pk;
                    uint16_t lsh = pp_small[i].lsh;
                    uint32_t k = pps_off[i];
                    for (; k < len; k += pk) {
                        log_cnt[k] += lsh;
                    }
                    pps_off[i] = k - len;
                }
                /* 4. Bucketed primes > SUPER_W and prime powers > SUPER_W */
                SBucket *bk = &bkts[s];
                for (uint32_t bi = 0; bi < bk->len; bi++) {
                    uint32_t k = bk->data[bi].off;
                    uint16_t delta = bk->data[bi].delta;
                    uint32_t step = bk->data[bi].step;
                    if (k < len) log_cnt[k] += delta;
                    if (step) {
                        uint64_t next_d = d_base + k + step;
                        if (next_d < total_len) {
                            sb_push(&bkts[next_d >> SUPER_BITS], (uint32_t)(next_d & SUPER_MASK), delta, step);
                        }
                    }
                }
                bk->len = 0;

                /* 5. Process mini-blocks in ASCENDING k order (= DESCENDING m order!) */
                for (uint32_t mb = 0; mb < len; mb += MINI_W) {
                    uint32_t mlen = (mb + MINI_W <= len) ? MINI_W : (len - mb);
                    uint64_t mb_hi = seg_hi - mb;      /* largest m in mini-block (at j=0) */
                    uint64_t mb_lo = mb_hi - mlen + 1; /* smallest m in mini-block (at j=mlen-1) */

                    memset(pslots, 0, mlen * sizeof(uint64_t));
                    for (uint32_t i = 0; i < n_small; i++) {
                        uint32_t p = primes[i];
                        uint16_t lsh = log_shift[i];
                        uint64_t idx1 = (uint64_t)(i + 1);
                        uint32_t j = (uint32_t)(mb_hi % p); /* mb_hi - j is multiple of p */
                        for (; j < mlen; j += p) {
                            pslots[j] = (pslots[j] << 7) | idx1;
                            log_cnt[mb + j] += lsh;
                        }
                    }

                    int check_large = (mb_hi > (uint64_t)PMAX);
                    int thresh = 0;
                    if (check_large) {
                        uint64_t ref_m = (mb_lo >= 16384ULL) ? mb_lo : 16384ULL;
                        thresh = (int)floor(128.0 * log2((double)ref_m)) - 1000;
                    }

                    for (uint32_t j = 0; j < mlen; j++) {
                        uint64_t m = mb_hi - j;
                        uint16_t lc = log_cnt[mb + j];
                        uint32_t cbig = lc & 7U;
                        if (check_large && m > (uint64_t)PMAX) {
                            int lsum = (int)(lc >> 3);
                            int th = (mb_lo >= 16384ULL) ? thresh : ((int)floor(128.0 * log2((double)m)) - 1000);
                            if (lsum < th) cbig++;
                        }

                        uint64_t ps = pslots[j];
                        uint32_t p3 = 0, p4 = 0, p5 = 0;
                        if (cbig == 0) {
                            p3 = sp_val[(ps >> 14) & 127U];
                            p4 = sp_val[(ps >> 21) & 127U];
                            p5 = sp_val[(ps >> 28) & 127U];
                        } else if (cbig == 1) {
                            p3 = sp_val[(ps >> 7) & 127U];
                            p4 = sp_val[(ps >> 14) & 127U];
                            p5 = sp_val[(ps >> 21) & 127U];
                        } else if (cbig == 2) {
                            p3 = sp_val[ps & 127U];
                            p4 = sp_val[(ps >> 7) & 127U];
                            p5 = sp_val[(ps >> 14) & 127U];
                        } else {
                            p3 = min_big[mb + j];
                            p4 = sp_val[ps & 127U];
                            p5 = sp_val[(ps >> 7) & 127U];
                        }

                        if (p3) {
                            int64_t v3 = (int64_t)p3 - (int64_t)m;
                            if (v3 > suf3) suf3 = v3;
                        }
                        if (p4) {
                            int64_t v4 = (int64_t)p4 - (int64_t)m;
                            if (v4 > suf4) suf4 = v4;
                        }
                        if (p5) {
                            int64_t v5 = (int64_t)p5 - (int64_t)m;
                            if (v5 > suf5) suf5 = v5;
                        }

                        if (m <= c_hi) {
                            int64_t need = 1 - (int64_t)m;
                            if (suf3 >= need) c3++;
                            else if (m > max_e3) max_e3 = m;

                            if (suf4 >= need) c4++;
                            else {
                                if (m > max_e4) max_e4 = m;
                                if (do_fnv) {
                                    snprintf(fbuf, sizeof(fbuf), "%llu,", (unsigned long long)m);
                                    h4 = fnv_str(h4, fbuf);
                                }
                            }

                            if (suf5 >= need) c5++;
                            else {
                                if (m > max_e5) max_e5 = m;
                                if (do_fnv) {
                                    snprintf(fbuf, sizeof(fbuf), "%llu,", (unsigned long long)m);
                                    h5 = fnv_str(h5, fbuf);
                                }
                            }
                        }
                    }
                }
            }

            cres[ci].c3 = c3; cres[ci].c4 = c4; cres[ci].c5 = c5;
            cres[ci].max_e3 = max_e3; cres[ci].max_e4 = max_e4; cres[ci].max_e5 = max_e5;
            cres[ci].fnv4_dec = h4; cres[ci].fnv5_dec = h5;
        }
        for (uint32_t s = 0; s < max_segs; s++) free(bkts[s].data);
        free(bkts);
        free(dir_off); free(pps_off);
        free(log_cnt); free(min_big); free(pslots);
    }

    clock_gettime(CLOCK_MONOTONIC, &ts1);
    double elapsed = (ts1.tv_sec - ts0.tv_sec) + 1e-9 * (ts1.tv_nsec - ts0.tv_nsec);

    printf("ENGINE_A_FAST N=%llu K3=%u K4=%u K5=%u PMAX=%u elapsed=%.3fs\n",
           (unsigned long long)N, K3, K4, K5, PMAX, elapsed);

    uint64_t tot3 = 0, tot4 = 0, tot5 = 0;
    uint64_t gmax3 = 0, gmax4 = 0, gmax5 = 0;
    int ci = 0;
    for (int ti = 0; ti < nthr; ti++) {
        while (ci < nchunks && chunks[ci].thr_idx == ti) {
            tot3 += cres[ci].c3;
            tot4 += cres[ci].c4;
            tot5 += cres[ci].c5;
            if (cres[ci].max_e3 > gmax3) gmax3 = cres[ci].max_e3;
            if (cres[ci].max_e4 > gmax4) gmax4 = cres[ci].max_e4;
            if (cres[ci].max_e5 > gmax5) gmax5 = cres[ci].max_e5;
            ci++;
        }
        uint64_t B = thr[ti];
        printf("B=%llu C3=%llu E3=%llu C4=%llu E4=%llu C5=%llu E5=%llu maxE3=%llu maxE4=%llu maxE5=%llu\n",
               (unsigned long long)B,
               (unsigned long long)tot3, (unsigned long long)(B - tot3),
               (unsigned long long)tot4, (unsigned long long)(B - tot4),
               (unsigned long long)tot5, (unsigned long long)(B - tot5),
               (unsigned long long)gmax3, (unsigned long long)gmax4, (unsigned long long)gmax5);
    }
    if (do_fnv && nchunks == 1) {
        printf("FNV4_DEC=%016llx FNV5_DEC=%016llx\n",
               (unsigned long long)cres[0].fnv4_dec, (unsigned long long)cres[0].fnv5_dec);
    }

    free(primes); free(log_shift); free(ppowers); free(pp_small); free(pp_large); free(chunks); free(cres);
    return 0;
}
