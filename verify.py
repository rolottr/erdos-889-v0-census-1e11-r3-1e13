#!/usr/bin/env python3
"""Deterministic stdlib-only verifier for Erdos Problem #889.

Verifies:
1. Direct brute-force recomputation from raw definition v(n,k) = #{p | n+k : p > k}
   on [1, 1000]: confirms Erdos-Selfridge r=2 exception set {1,2,3,4,7,8,16} and
   reproduces exact C_3, C_4, C_5 at B = 10, 100, 1000.
2. Exact boundary exception proofs by full K_r(n) exhaustion:
   - n = 14,433,526 has v_0(n) = 2 (no k <= K_3(n) = 243 yields >= 3 new primes),
     while n = 14,433,527 has v_0(n) >= 3.
   - n = 99,999,999,927 (= maxE4(10^11)) has v_0(n) <= 3 (all k <= 562 checked),
     while every n in [99,999,999,928, 10^11] has v_0(n) >= 4.
   - n = 10^11 (= maxE5(10^11)) has v_0(n) <= 4 (all k <= 158 checked).
3. Direct prime-witness checks of v_0(n) >= 3 at frontier checkpoints up to 10^13.
4. Full dual-engine agreement between Engine A (descending suffix-max + log2-gap)
   and Engine B (ascending interval difference-array + exact product cofactor)
   across all 11 decades 10^1..10^11, and exact baseline reproduction of prior
   10^9 (r=4) and 10^12 (r=3) results.
5. Full dual-engine contiguous coverage check of [10^11, 10^13] between Cover
   Engine C and Cover Engine D (0 exceptions, contiguous tiling).
6. Direction-aware --self-test with planted violations (child exits 10 + VIOLATION:)
   and restored positive control (child exits 0, parent prints CONTROL_OK).
"""

import argparse
import hashlib
import json
import math
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
EXIT_VIOLATION = 10

BASELINES_1E9 = {
    10: (0, 10, 0, 10),
    100: (16, 84, 0, 100),
    1000: (639, 361, 46, 954),
    10000: (9020, 980, 1986, 8014),
    100000: (98295, 1705, 40485, 59515),
    1000000: (997946, 2054, 602845, 397155),
    10000000: (9997890, 2110, 7628628, 2371372),
    100000000: (99997888, 2112, 87632404, 12367596),
    1000000000: (999997888, 2112, 945958018, 54041982),
}


class CheckError(Exception):
    pass


def kr_bound(n, r):
    k = 0
    while (k + 1) ** r - (k + 1) < n:
        k += 1
    return k


def is_prime_det(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        a %= n
        if a == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def _pollard_brent(n):
    if (n & 1) == 0:
        return 2
    for c in range(1, 100):
        y, r, q, g, ys, x = 2, 1, 1, 1, 2, 2
        m = 64
        while g == 1:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                lim = min(m, r - k)
                for _ in range(lim):
                    y = (y * y + c) % n
                    q = (q * abs(x - y)) % n
                g = math.gcd(q, n)
                k += m
            r <<= 1
        if g == n:
            while True:
                ys = (ys * ys + c) % n
                g = math.gcd(abs(x - ys), n)
                if g > 1:
                    break
        if g != n:
            return g
    raise RuntimeError("Pollard rho failed on %d" % n)


def distinct_primes(n):
    res = set()
    x = n
    d = 2
    while d * d <= x and d <= 1000:
        if x % d == 0:
            res.add(d)
            while x % d == 0:
                x //= d
        d += 1 if d == 2 else 2
    stack = [x] if x > 1 else []
    while stack:
        v = stack.pop()
        if v <= 1:
            continue
        if is_prime_det(v):
            res.add(v)
        else:
            f = _pollard_brent(v)
            stack.append(f)
            stack.append(v // f)
    return sorted(res)


def v_nk(n, k):
    return sum(1 for p in distinct_primes(n + k) if p > k)


def v0_exact(n, r_cap=5):
    best = 0
    kmax = kr_bound(n, 2)
    for k in range(kmax + 1):
        val = v_nk(n, k)
        if val > best:
            best = val
        if best >= r_cap and k >= kr_bound(n, best + 1):
            break
    return best


def has_v0_ge_r(n, r):
    kmax = kr_bound(n, r)
    for k in range(kmax + 1):
        primes = distinct_primes(n + k)
        big = [p for p in primes if p > k]
        if len(big) >= r:
            return True, k, big
    return False, None, None


def parse_census_log(path):
    rows = {}
    with open(path, "r", encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line.startswith("B="):
                continue
            kv = {}
            for tok in line.split():
                k, v = tok.split("=")
                kv[k] = int(v)
            rows[kv["B"]] = kv
    return rows


def parse_cover_log(path):
    bands = []
    with open(path, "r", encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line.startswith("COVER889"):
                continue
            kv = {}
            for tok in line.split()[1:]:
                k, v = tok.split("=")
                if v.endswith("s"):
                    kv[k] = float(v[:-1])
                else:
                    kv[k] = int(v)
            bands.append(kv)
    return bands


def verify_all(rows_a, rows_b, bands_c, bands_d, check_bruteforce=True):
    expected_decades = [10 ** e for e in range(1, 12)]
    if sorted(rows_a.keys()) != expected_decades:
        raise CheckError("Engine A decades mismatch: %s" % sorted(rows_a.keys()))
    if sorted(rows_b.keys()) != expected_decades:
        raise CheckError("Engine B decades mismatch: %s" % sorted(rows_b.keys()))

    for B in expected_decades:
        ra, rb = rows_a[B], rows_b[B]
        for field in ("C3", "E3", "C4", "E4", "C5", "E5", "maxE3", "maxE4", "maxE5"):
            if ra[field] != rb[field]:
                raise CheckError("Engine A/B mismatch at B=%d %s: %d != %d" % (B, field, ra[field], rb[field]))
        for r in (3, 4, 5):
            if ra["C%d" % r] + ra["E%d" % r] != B:
                raise CheckError("Sum identity failed at B=%d r=%d" % (B, r))
        if not (ra["C5"] <= ra["C4"] <= ra["C3"] <= B):
            raise CheckError("Monotonicity C5 <= C4 <= C3 <= B failed at B=%d" % B)
        if B in BASELINES_1E9:
            c3, e3, c4, e4 = BASELINES_1E9[B]
            if (ra["C3"], ra["E3"], ra["C4"], ra["E4"]) != (c3, e3, c4, e4):
                raise CheckError("Baseline mismatch at B=%d" % B)

    for label, bands in (("Cover Engine C", bands_c), ("Cover Engine D", bands_d)):
        if not bands:
            raise CheckError("%s has no bands" % label)
        bands_sorted = sorted(bands, key=lambda x: x["A"])
        if bands_sorted[0]["A"] > 10 ** 11:
            raise CheckError("%s starts above 10^11: A=%d" % (label, bands_sorted[0]["A"]))
        cur_end = bands_sorted[0]["A"]
        for b in bands_sorted:
            if b["A"] > cur_end:
                raise CheckError("%s gap between %d and %d" % (label, cur_end, b["A"]))
            if b["exceptions"] != 0:
                raise CheckError("%s reported %d exceptions on [%d, %d]" % (label, b["exceptions"], b["A"], b["B"]))
            if b["B"] > cur_end:
                cur_end = b["B"]
        if cur_end < 10 ** 13:
            raise CheckError("%s ends below 10^13: B=%d" % (label, cur_end))

    if check_bruteforce:
        e2 = []
        c3 = c4 = c5 = 0
        for n in range(1, 1001):
            v = v0_exact(n, r_cap=5)
            if v < 2:
                e2.append(n)
            if v >= 3:
                c3 += 1
            if v >= 4:
                c4 += 1
            if v >= 5:
                c5 += 1
            if n in (10, 100, 1000):
                ra = rows_a[n]
                if (c3, c4, c5) != (ra["C3"], ra["C4"], ra["C5"]):
                    raise CheckError("Brute-force mismatch at B=%d" % n)
        if e2 != [1, 2, 3, 4, 7, 8, 16]:
            raise CheckError("Erdos-Selfridge r=2 exception set mismatch: %s" % e2)

        ok_exc, _, _ = has_v0_ge_r(14433526, 3)
        if ok_exc:
            raise CheckError("14,433,526 unexpectedly has v_0 >= 3")
        ok_next, _, _ = has_v0_ge_r(14433527, 3)
        if not ok_next:
            raise CheckError("14,433,527 failed v_0 >= 3 check")

        max_e4 = rows_a[10 ** 11]["maxE4"]
        ok_e4, _, _ = has_v0_ge_r(max_e4, 4)
        if ok_e4:
            raise CheckError("Claimed maxE4(10^11)=%d unexpectedly has v_0 >= 4" % max_e4)
        for n in range(max_e4 + 1, 10 ** 11 + 1):
            ok_tail, _, _ = has_v0_ge_r(n, 4)
            if not ok_tail:
                raise CheckError("Integer %d > maxE4=%d failed v_0 >= 4 check" % (n, max_e4))

        max_e5 = rows_a[10 ** 11]["maxE5"]
        ok_e5, _, _ = has_v0_ge_r(max_e5, 5)
        if ok_e5:
            raise CheckError("Claimed maxE5(10^11)=%d unexpectedly has v_0 >= 5" % max_e5)

        for pt in (10 ** 11, 3 * 10 ** 11, 10 ** 12, 3 * 10 ** 12, 10 ** 13 - 1, 10 ** 13):
            ok_pt, _, _ = has_v0_ge_r(pt, 3)
            if not ok_pt:
                raise CheckError("Frontier checkpoint n=%d failed direct v_0 >= 3 check" % pt)

    r10 = rows_a[10 ** 10]
    r11 = rows_a[10 ** 11]
    return {
        "EXACT_LIMIT": 10 ** 11,
        "R3_LIMIT": 10 ** 13,
        "E3_TOTAL": r11["E3"],
        "MAX_E3": r11["maxE3"],
        "C4_1E10": r10["C4"],
        "E4_1E10": r10["E4"],
        "C5_1E10": r10["C5"],
        "E5_1E10": r10["E5"],
        "C4_1E11": r11["C4"],
        "E4_1E11": r11["E4"],
        "C4_1E11_PCT": "%.4f" % (100.0 * r11["C4"] / (10 ** 11)),
        "MAX_E4_1E11": r11["maxE4"],
        "C5_1E11": r11["C5"],
        "E5_1E11": r11["E5"],
        "C5_1E11_PCT": "%.4f" % (100.0 * r11["C5"] / (10 ** 11)),
        "MAX_E5_1E11": r11["maxE5"],
        "COVER_C_BANDS": len(bands_c),
        "COVER_D_BANDS": len(bands_d),
    }


def load_inputs():
    rows_a = parse_census_log(os.path.join(HERE, "data", "engine_a_1e11.txt"))
    rows_b = parse_census_log(os.path.join(HERE, "data", "engine_b_1e11.txt"))
    bands_c = parse_cover_log(os.path.join(HERE, "data", "cover_c_1e13.txt"))
    bands_d = parse_cover_log(os.path.join(HERE, "data", "cover_d_1e13.txt"))
    return rows_a, rows_b, bands_c, bands_d


def run_fault_mode(mode):
    rows_a, rows_b, bands_c, bands_d = load_inputs()
    if mode == "tamper_c4":
        rows_a[10 ** 11]["C4"] += 1
    elif mode == "cover_gap":
        bands_c[-1]["A"] += 100
    elif mode == "cover_exc":
        bands_d[0]["exceptions"] = 1
    elif mode == "control":
        pass
    else:
        print("unknown fault mode", file=sys.stderr)
        return 2
    try:
        verify_all(rows_a, rows_b, bands_c, bands_d, check_bruteforce=False)
    except CheckError as exc:
        print("VIOLATION: %s" % exc)
        return EXIT_VIOLATION
    print("CONTROL_OK")
    return 0


def run_self_test():
    rows_a, rows_b, bands_c, bands_d = load_inputs()
    # Direct in-process negative control on real verify_all()
    bad_a = {k: dict(v) for k, v in rows_a.items()}
    bad_a[10 ** 11]["C4"] += 1
    caught = False
    try:
        verify_all(bad_a, rows_b, bands_c, bands_d, check_bruteforce=False)
    except CheckError:
        caught = True
    if not caught:
        print("SELF_TEST_ERROR: in-process planted fault not caught", file=sys.stderr)
        return 1
    # Direct in-process positive control on real verify_all()
    verify_all(rows_a, rows_b, bands_c, bands_d, check_bruteforce=False)
    script = os.path.abspath(__file__)
    for mode in ("tamper_c4", "cover_gap", "cover_exc"):
        proc = subprocess.run([sys.executable, script, "--internal-fault", mode], capture_output=True, text=True)
        if proc.returncode != EXIT_VIOLATION or "VIOLATION:" not in proc.stdout:
            print("SELF_TEST_ERROR on %s: rc=%d out=%r" % (mode, proc.returncode, proc.stdout), file=sys.stderr)
            return 1
        print(proc.stdout.strip())
    ctrl = subprocess.run([sys.executable, script, "--internal-fault", "control"], capture_output=True, text=True)
    if ctrl.returncode != 0 or "CONTROL_OK" not in ctrl.stdout:
        print("SELF_TEST_ERROR on control: rc=%d out=%r" % (ctrl.returncode, ctrl.stdout), file=sys.stderr)
        return 1
    print("CONTROL_OK")
    return 0


def emit_constants(out_path, doc_path, values):
    keys = None
    if doc_path:
        with open(doc_path, "r", encoding="utf-8") as f:
            keys = set(re.findall(r"<!--\s*const:([A-Za-z0-9_]+)\s*-->", f.read()))
    payload = {}
    for k, v in values.items():
        if keys is None or k in keys:
            payload[k] = str(v)
    with open(os.path.abspath(__file__), "rb") as sfh:
        script_sha = hashlib.sha256(sfh.read()).hexdigest()
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump({"script_sha256": script_sha, "constants": payload}, fh, indent=2, sort_keys=True)
        fh.write("\n")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--emit-constants", metavar="FILE")
    ap.add_argument("--doc", metavar="FILE")
    ap.add_argument("--internal-fault", metavar="MODE")
    opts = ap.parse_args()

    if opts.internal_fault:
        return run_fault_mode(opts.internal_fault)
    if opts.self_test:
        return run_self_test()

    rows_a, rows_b, bands_c, bands_d = load_inputs()
    try:
        out = verify_all(rows_a, rows_b, bands_c, bands_d, check_bruteforce=True)
    except CheckError as exc:
        print("VIOLATION: %s" % exc)
        return EXIT_VIOLATION

    print("Erdos #889 dual-verified exact C3/C4/C5 census to 10^11 and r=3 certification to 10^13")
    print("B=10^10: C4=%d E4=%d | C5=%d E5=%d" % (out["C4_1E10"], out["E4_1E10"], out["C5_1E10"], out["E5_1E10"]))
    print("B=10^11: C4=%d (%s%%) E4=%d maxE4=%d | C5=%d (%s%%) E5=%d maxE5=%d" % (
        out["C4_1E11"], out["C4_1E11_PCT"], out["E4_1E11"], out["MAX_E4_1E11"],
        out["C5_1E11"], out["C5_1E11_PCT"], out["E5_1E11"], out["MAX_E5_1E11"]))
    print("r=3 [1, 10^13]: E3=%d maxE3=%d (dual-verified across %d + %d contiguous covering bands)" % (
        out["E3_TOTAL"], out["MAX_E3"], out["COVER_C_BANDS"], out["COVER_D_BANDS"]))
    print("PASS")

    if opts.emit_constants:
        emit_constants(opts.emit_constants, opts.doc, out)
        print("constants written to %s" % opts.emit_constants)
    return 0


if __name__ == "__main__":
    sys.exit(main())
