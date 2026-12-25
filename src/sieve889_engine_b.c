#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <omp.h>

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

#define SEG_BITS 13U
#define SEG_W    (1U << SEG_BITS)
#define SEG_MASK (SEG_W - 1U)

typedef struct {
    uint32_t p;
    uint32_t off;
} BNode;

typedef struct {
    BNode *data;
    uint32_t len;
    uint32_t cap;
} Bucket;

static inline void bucket_push(Bucket *b, uint32_t p, uint32_t off) {
    if (b->len == b->cap) {
        b->cap = b->cap ? b->cap * 2U : 16U;
        b->data = realloc(b->data, (size_t)b->cap * sizeof(BNode));
    }
    b->data[b->len].p = p;
    b->data[b->len].off = off;
    b->len++;
}

static inline void push_prime(uint32_t top[5], uint32_t p) {
    top[4] = top[3];
    top[3] = top[2];
    top[2] = top[1];
    top[1] = top[0];
    top[0] = p;
}

typedef struct {
    uint64_t c3, c4, c5;
    uint64_t max_e3, max_e4, max_e5;
} ChunkRes;

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s N\n", argv[0]);
        return 1;
    }
    uint64_t N = strtoull(argv[1], NULL, 10);
    uint32_t K3 = Kr_bound(N, 3);
    uint32_t K4 = Kr_bound(N, 4);
    uint32_t K5 = Kr_bound(N, 5);
    uint64_t M = N + K3;
    uint32_t PMAX = (uint32_t)(sqrt((double)M)) + 16;
    while ((uint64_t)PMAX * PMAX <= M) PMAX++;

    uint32_t nprimes = 0;
    uint32_t *primes = sieve_primes(PMAX, &nprimes);

    uint32_t n_small = 0;
    while (n_small < nprimes && primes[n_small] <= SEG_W) n_small++;

    typedef struct { uint64_t pk; uint32_t p; } PPower;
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
            ppowers[pp_cnt].p = (uint32_t)p;
            pp_cnt++;
            pk *= p;
        }
    }

    uint64_t thr[16];
    int nthr = 0;
    for (uint64_t t = 10; t <= N; t *= 10) thr[nthr++] = t;
    if (nthr == 0 || thr[nthr - 1] != N) thr[nthr++] = N;

    uint64_t max_chunk = 5000000ULL;
    typedef struct { uint64_t lo, hi; int thr_idx; } Chunk;
    size_t c_cap = 32768;
    Chunk *chunks = malloc(c_cap * sizeof(Chunk));
    int nchunks = 0;
    uint64_t prev = 0;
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
        uint64_t *prod = malloc(SEG_W * sizeof(uint64_t));
        uint32_t (*top)[5] = malloc(SEG_W * sizeof(uint32_t[5]));
        int32_t *diff3 = malloc((max_chunk + 2) * sizeof(int32_t));
        int32_t *diff4 = malloc((max_chunk + 2) * sizeof(int32_t));
        int32_t *diff5 = malloc((max_chunk + 2) * sizeof(int32_t));

        uint32_t max_segs = (uint32_t)((max_chunk + K3 + SEG_W) >> SEG_BITS) + 2;
        Bucket *bkts = calloc(max_segs, sizeof(Bucket));

        #pragma omp for schedule(dynamic, 1)
        for (int ci = 0; ci < nchunks; ci++) {
            uint64_t c_lo = chunks[ci].lo;
            uint64_t c_hi = chunks[ci].hi;
            uint64_t c_len = c_hi - c_lo + 1;
            uint32_t k3c = Kr_bound(c_hi, 3);
            uint64_t c_M = c_hi + k3c;
            uint64_t total_len = c_M - c_lo + 1;
            uint32_t nsegs = (uint32_t)((total_len + SEG_W - 1) >> SEG_BITS);

            memset(diff3, 0, (c_len + 1) * sizeof(int32_t));
            memset(diff4, 0, (c_len + 1) * sizeof(int32_t));
            memset(diff5, 0, (c_len + 1) * sizeof(int32_t));
            for (uint32_t s = 0; s < nsegs; s++) bkts[s].len = 0;

            for (uint32_t i = n_small; i < nprimes; i++) {
                uint32_t p = primes[i];
                if ((uint64_t)p > c_M) break;
                uint64_t rem = c_lo % p;
                uint64_t first = (rem == 0) ? 0 : (p - rem);
                if (first < total_len) {
                    bucket_push(&bkts[first >> SEG_BITS], p, (uint32_t)(first & SEG_MASK));
                }
            }
            for (size_t i = 0; i < pp_cnt; i++) {
                uint64_t pk = ppowers[i].pk;
                if (pk <= SEG_W || pk > c_M) continue;
                uint64_t rem = c_lo % pk;
                uint64_t first = (rem == 0) ? 0 : (pk - rem);
                while (first < total_len) {
                    bucket_push(&bkts[first >> SEG_BITS], ppowers[i].p | 0x80000000U, (uint32_t)(first & SEG_MASK));
                    first += pk;
                }
            }

            for (uint32_t s = 0; s < nsegs; s++) {
                uint64_t seg_lo = c_lo + ((uint64_t)s << SEG_BITS);
                uint32_t slen = (seg_lo + SEG_W - 1 <= c_M) ? SEG_W : (uint32_t)(c_M - seg_lo + 1);

                for (uint32_t j = 0; j < slen; j++) prod[j] = 1ULL;
                memset(top, 0, slen * sizeof(uint32_t[5]));

                for (uint32_t i = 0; i < n_small; i++) {
                    uint32_t p = primes[i];
                    if ((uint64_t)p > seg_lo + slen - 1) break;
                    uint64_t rem = seg_lo % p;
                    uint32_t j = (rem == 0) ? 0 : (uint32_t)(p - rem);
                    for (; j < slen; j += p) {
                        prod[j] *= p;
                        push_prime(top[j], p);
                    }
                }
                for (size_t i = 0; i < pp_cnt; i++) {
                    uint64_t pk = ppowers[i].pk;
                    if (pk > SEG_W) continue;
                    uint32_t p = ppowers[i].p;
                    uint64_t rem = seg_lo % pk;
                    uint32_t j = (rem == 0) ? 0 : (uint32_t)(pk - rem);
                    for (; j < slen; j += (uint32_t)pk) {
                        prod[j] *= p;
                    }
                }

                Bucket *bk = &bkts[s];
                for (uint32_t bi = 0; bi < bk->len; bi++) {
                    uint32_t tag = bk->data[bi].p;
                    uint32_t j = bk->data[bi].off;
                    if (tag & 0x80000000U) {
                        uint32_t p = tag & 0x7FFFFFFFU;
                        if (j < slen) prod[j] *= p;
                    } else {
                        uint32_t p = tag;
                        if (j < slen) {
                            prod[j] *= p;
                            uint32_t *t = top[j];
                            if (p > t[4]) {
                                int k = 4;
                                while (k > 0 && p > t[k - 1]) { t[k] = t[k - 1]; k--; }
                                t[k] = p;
                            }
                        }
                        uint64_t next_abs = ((uint64_t)s << SEG_BITS) + j + p;
                        if (next_abs < total_len) {
                            bucket_push(&bkts[next_abs >> SEG_BITS], p, (uint32_t)(next_abs & SEG_MASK));
                        }
                    }
                }
                bk->len = 0;

                for (uint32_t j = 0; j < slen; j++) {
                    uint64_t m = seg_lo + j;
                    uint32_t *t = top[j];
                    uint32_t p3, p4, p5;
                    if (prod[j] < m) {
                        p3 = t[1];
                        p4 = t[2];
                        p5 = t[3];
                    } else {
                        p3 = t[2];
                        p4 = t[3];
                        p5 = t[4];
                    }

                    if (p3) {
                        uint64_t a = (m >= (uint64_t)p3) ? (m - p3 + 1) : 1;
                        if (a <= c_hi) {
                            uint64_t lo = (a < c_lo) ? 0 : (a - c_lo);
                            uint64_t hi = (m > c_hi) ? (c_len - 1) : (m - c_lo);
                            diff3[lo]++;
                            diff3[hi + 1]--;
                        }
                    }
                    if (p4) {
                        uint64_t a = (m >= (uint64_t)p4) ? (m - p4 + 1) : 1;
                        if (a <= c_hi) {
                            uint64_t lo = (a < c_lo) ? 0 : (a - c_lo);
                            uint64_t hi = (m > c_hi) ? (c_len - 1) : (m - c_lo);
                            diff4[lo]++;
                            diff4[hi + 1]--;
                        }
                    }
                    if (p5) {
                        uint64_t a = (m >= (uint64_t)p5) ? (m - p5 + 1) : 1;
                        if (a <= c_hi) {
                            uint64_t lo = (a < c_lo) ? 0 : (a - c_lo);
                            uint64_t hi = (m > c_hi) ? (c_len - 1) : (m - c_lo);
                            diff5[lo]++;
                            diff5[hi + 1]--;
                        }
                    }
                }
            }

            int32_t a3 = 0, a4 = 0, a5 = 0;
            uint64_t c3 = 0, c4 = 0, c5 = 0;
            uint64_t max_e3 = 0, max_e4 = 0, max_e5 = 0;
            for (uint64_t i = 0; i < c_len; i++) {
                a3 += diff3[i];
                a4 += diff4[i];
                a5 += diff5[i];
                if (a3 > 0) c3++; else max_e3 = c_lo + i;
                if (a4 > 0) c4++; else max_e4 = c_lo + i;
                if (a5 > 0) c5++; else max_e5 = c_lo + i;
            }
            cres[ci].c3 = c3; cres[ci].c4 = c4; cres[ci].c5 = c5;
            cres[ci].max_e3 = max_e3; cres[ci].max_e4 = max_e4; cres[ci].max_e5 = max_e5;
        }

        for (uint32_t s = 0; s < max_segs; s++) free(bkts[s].data);
        free(bkts);
        free(prod); free(top);
        free(diff3); free(diff4); free(diff5);
    }

    clock_gettime(CLOCK_MONOTONIC, &ts1);
    double elapsed = (ts1.tv_sec - ts0.tv_sec) + 1e-9 * (ts1.tv_nsec - ts0.tv_nsec);

    printf("ENGINE_B N=%llu K3=%u K4=%u K5=%u PMAX=%u elapsed=%.3fs\n",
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

    free(primes); free(ppowers); free(chunks); free(cres);
    return 0;
}
