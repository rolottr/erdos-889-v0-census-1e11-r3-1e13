# Erdős Problem #889: Dual-Verified Exact $v_0(n) \ge 3, 4, 5$ Census to $10^{11}$ and Exhaustive $v_0(n) \ge 3$ Certification to $10^{13}$

**Claim scope: PARTIAL (finite exact computational data only).** This repository does not settle Erdős Problem #889 ($v_0(n) \to \infty$ as $n \to \infty$), which remains open.

## Problem & Exact Interval Reduction

For $n \ge 1$ and $k \ge 0$, let $v(n, k)$ count the distinct prime factors of $n + k$ that divide none of $n, n+1, \dots, n+k-1$, and let $v_0(n) = \max_{k \ge 0} v(n, k)$. Because a prime $p \mid (n+k)$ divides some $n+i$ ($0 \le i < k$) if and only if $p \le k$, we have $v(n,k) = \#\{p \mid n+k : p > k\}$.

Writing $P_r(m)$ for the $r$-th largest distinct prime factor of $m$ ($0$ if $\omega(m) < r$), we have the exact interval reduction:
$$v_0(n) \ge r \iff n \in \bigcup_{m \ge n} [m - P_r(m) + 1,\, m] \iff \max_{m \ge n} (P_r(m) - m) \ge 1 - n,$$
with finite lookahead truncation $m \le N + K_r(N)$ for all $n \le N$, where $K_r(N) = \max\{k \ge 0 : k^r - k < N\}$ (for $N = 10^{11}$: $K_3 = 4641, K_4 = 562, K_5 = 158$).

Let $C_r(B) = \#\{1 \le n \le B : v_0(n) \ge r\}$ and $E_r(B) = B - C_r(B)$.

## Prior Art & Frontiers Extended

- **Erdős–Selfridge (1967):** proved $v_0(n) \ge 2$ for all $n \ge 17$, with exact $r=2$ exception set $\{1, 2, 3, 4, 7, 8, 16\}$ (OEIS A401013 / A401014).
- **Erdős Problem a Day working report (2026-07-28):** established $E_3(5 \cdot 10^7) = 2{,}112$ (largest exception $14{,}433{,}526$).
- **Bitmatico (2026-12-24, EPAD `pwaz52`, Zenodo 25586250):** extended $v_0(n) \ge 3$ to $10^{12}$ ($E_3(10^{12}) = 2{,}112$, largest exception $14{,}433{,}526$).
- **davidbp87-droid (2026-12-25, `erdos-889-v0-ge4-census`):** computed the exact $r=4$ coverage table $C_4(B), E_4(B)$ through $B = 10^9$ ($C_4(10^9) = 945{,}958{,}018$, $E_4(10^9) = 54{,}041{,}982$).

**This package strictly extends both live computational frontiers with dual independent C11 engines:**
1. **100× extension of the exact $r = 4$ census ($10^9 \to 10^{11}$) plus the first exact $r = 5$ coverage census through $10^{11}$:**
   - At $B = 10^{11}$: $C_4(10^{11}) =$ <!-- const:C4_1E11 -->99509603831<!-- /const --> (<!-- const:C4_1E11_PCT -->99.5096<!-- /const -->%), $E_4(10^{11}) =$ <!-- const:E4_1E11 -->490396169<!-- /const --> (largest $r=4$ exception $\le 10^{11}$ is <!-- const:MAX_E4_1E11 -->99999999927<!-- /const -->).
   - At $B = 10^{11}$: $C_5(10^{11}) =$ <!-- const:C5_1E11 -->57171922663<!-- /const --> (<!-- const:C5_1E11_PCT -->57.1719<!-- /const -->%), $E_5(10^{11}) =$ <!-- const:E5_1E11 -->42828077337<!-- /const --> (crossing 50% coverage between $10^{10}$ and $10^{11}$).
2. **10× extension of the exhaustive $r = 3$ verification ($10^{12} \to 10^{13}$):**
   - $v_0(n) \ge 3$ holds for every integer $n$ with $14{,}433{,}527 \le n \le 10^{13}$, so $E_3(10^{13}) =$ <!-- const:E3_TOTAL -->2112<!-- /const --> with largest exception <!-- const:MAX_E3 -->14433526<!-- /const -->.

## Exact Decade Table ($10^1 \le B \le 10^{11}$)

All 99 table entries below agree bit-for-bit between Engine A (`src/sieve889_engine_a.c`) and Engine B (`src/sieve889_engine_b.c`), and match every prior $r=3,4$ row through $10^9$ identically:

| $B$ | $C_3(B)$ | $E_3(B)$ | $C_4(B)$ | $E_4(B)$ | $C_5(B)$ | $E_5(B)$ |
|---:|---:|---:|---:|---:|---:|---:|
| $10^1$ | 0 | 10 | 0 | 10 | 0 | 10 |
| $10^2$ | 16 | 84 | 0 | 100 | 0 | 100 |
| $10^3$ | 639 | 361 | 46 | 954 | 0 | 1,000 |
| $10^4$ | 9,020 | 980 | 1,986 | 8,014 | 66 | 9,934 |
| $10^5$ | 98,295 | 1,705 | 40,485 | 59,515 | 3,803 | 96,197 |
| $10^6$ | 997,946 | 2,054 | 602,845 | 397,155 | 97,534 | 902,466 |
| $10^7$ | 9,997,890 | 2,110 | 7,628,628 | 2,371,372 | 1,775,912 | 8,224,088 |
| $10^8$ | 99,997,888 | 2,112 | 87,632,404 | 12,367,596 | 27,002,992 | 72,997,008 |
| $10^9$ | 999,997,888 | 2,112 | 945,958,018 | 54,041,982 | 369,237,655 | 630,762,345 |
| $10^{10}$ | 9,999,997,888 | 2,112 | 9,812,019,113 | 187,980,887 | 4,710,001,253 | 5,289,998,747 |
| $10^{11}$ | 99,999,997,888 | 2,112 | 99,509,603,831 | 490,396,169 | 57,171,922,663 | 42,828,077,337 |

## Dual Independent Algorithms & Verification

### Part A: Exact $r = 3, 4, 5$ Census on $[1, 10^{11}]$
- **Engine A (`src/sieve889_engine_a.c`, 851.1s):** Processes chunks in descending $m$ order maintaining suffix maxima $\max_{m \ge n}(P_r(m) - m)$. Splits primes at $Q = 563$ (since $563 \cdot 569 \cdot 571 \cdot 577 > 10^{11} + 5000$, every $m \le 10^{11}+4641$ has at most 3 distinct prime factors $\ge 563$), packs top-5 small prime indices ($\le 557$) into 7-bit slots in `uint64_t`, records the smallest mid-prime in $[563, 4641]$, and detects any cofactor prime $> \sqrt{M}$ via scaled $\lfloor 128 \log_2 p \rfloor$ sums with a $>1000$-unit safety margin (zero divisions in the sieve loop).
- **Engine B (`src/sieve889_engine_b.c`, 1358.3s):** Completely independent architecture. Processes chunks in ascending $m$ order, tracks full `uint32_t` top-5 prime factors directly with bucketed large primes, detects cofactor primes $> \sqrt{M}$ via exact integer multiplication `uint64_t prod[j] *= p` (`prod[j] < m`, zero floating-point logs and zero bit-packing), and accumulates coverage via interval difference arrays.

### Part B: Exhaustive $v_0(n) \ge 3$ Certification on $[10^{11}, 10^{13}]$
- For any pair of primes $2H \le p_1 < p_2$ and multiple $m = p_1 p_2 t$, if the largest prime factor of $t$ exceeds $p_2$, then $P_3(m) \ge p_1 \ge 2H$, so $m$ certifies $v_0(n) \ge 3$ on the entire interval $[m - p_1 + 1, m]$ and every width-$H$ bucket contained therein. Every remaining uncovered bucket is exhaustively checked integer-by-integer via deterministic factorization (trial division + deterministic 64-bit Miller–Rabin + Brent Pollard-$\rho$).
- **Cover Engine C (`src/cover889_engine_c.c`, 505.7s across 4 contiguous bands):** Bucket widths $H \in \{400, 600, 800, 1500\}$ with fast exact lower-bound $P_3$ fallback; 0 exceptions on $[10^{11}, 10^{13}]$.
- **Cover Engine D (`src/cover889_engine_d.c`, 549.9s across 4 contiguous bands):** Non-aligned prime bucket widths $H' \in \{383, 577, 769, 1433\}$, shifted prime windows, different segment widths, and full deterministic factorization fallback; 0 exceptions on $[10^{11}, 10^{13}]$.

## Quick Verification (< 3 seconds, Python 3 stdlib only)

```sh
./verify.sh
```

`verify.py` directly recomputes $v_0(n)$ from the raw definition on $[1, 1000]$ (confirming the Erdős–Selfridge $r=2$ exception set and $C_3, C_4, C_5$ at $B \le 10^3$), exhaustively verifies the boundary exceptions $14{,}433{,}526$ ($r=3$), $99{,}999{,}999{,}927$ ($r=4$, plus all integers in $[99{,}999{,}999{,}928, 10^{11}]$), and $10^{11}$ ($r=5$), checks explicit $v_0(n) \ge 3$ prime witnesses at checkpoints up to $10^{13}$, cross-checks all four engine logs, and runs planted-fault negative controls (`--self-test`).
