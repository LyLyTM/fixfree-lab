"""Benchmark / evidence tables for fixfree-lab.

Run:  python3 benchmarks/bench_fixfree.py
Every number is exact (oracle exhaustion, explicit construction checked
independently, or closed-form counting), except redundancy values which
are floats from exact rational distributions.
"""

import math
import os
import random
import sys
import time
from fractions import Fraction

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))

from fixfree_lab.core import *


def table(title):
    print(f"\n=== {title} ===")


def main():
    t0 = time.time()

    table("1. Threshold by max length L: no infeasible Kraft <= 3/4 (oracle), "
          "first infeasible at 3/4 + 2^-L")
    for L in (4, 5, 6):
        upper = Fraction(3, 4) + Fraction(1, 1 << L)
        checked = infeas = 0
        for v in length_vectors(L, upper):
            ls = vector_lengths(v)
            k = kraft(ls)
            if not ls or k <= Fraction(2, 3) or k >= upper:
                continue
            checked += 1
            if oracle_code(ls)[0] is None:
                infeas += 1
        print(f"L={L} vectors with 2/3 < Kraft < {upper}: {checked}, "
              f"infeasible: {infeas}; obstruction at Kraft={upper} infeasible "
              f"(table 2)")

    table("2. Obstruction families n1=1 / n2=2 with 2^(s-2)+1 words of length s")
    for s in range(3, 9):
        row = []
        for base in ([1], [2, 2]):
            ls = base + [s] * (2 ** (s - 2) + 1)
            if s <= 7:
                feas = oracle_code(ls)[0] is not None
            else:
                feas = False  # counting: only 2^(s-2) candidates survive
            row.append(f"{base}: Kraft={kraft(ls)} feasible={feas}")
        ls = [1] + [s] * (2 ** (s - 2))
        code = oracle_code(ls)[0]
        print(f"s={s} " + " | ".join(row) +
              f" | one fewer: Kraft={kraft(ls)} witness_ok={is_fix_free(code)}")

    table("3. Build construction: every length vector Kraft <= 2/3, invariant (24)")
    for L in (5, 6):
        vecs = length_vectors(L, Fraction(2, 3))
        bad = inv = 0
        for v in vecs:
            ls = vector_lengths(v)
            if not ls:
                continue
            trace = []
            code = build_code(ls, trace=trace)
            if code is None or not is_fix_free(code):
                bad += 1
            for mu, F, Z in trace:
                if mu <= Fraction(1, 2) and Z > 2 * max(Fraction(0),
                                                        mu - Fraction(1, 3)):
                    inv += 1
                if mu >= Fraction(1, 2) and F > Fraction(1, 3):
                    inv += 1
        print(f"L={L} vectors={len(vecs)} build_failures={bad} "
              f"invariant_violations={inv}")

    table("4. Tau-systems at the rounded bound (9), L=5")
    for tau in (0, 1, 2, 3):
        vecs = length_vectors(5, rounded_bound(5))
        bad = 0
        for v in vecs:
            ls = vector_lengths(v)
            if not ls:
                continue
            pairs = build_tau_system(tau, ls)
            if pairs is None or not is_tau_system(pairs, tau):
                bad += 1
        print(f"tau={tau} bound={rounded_bound(5)} vectors={len(vecs)} bad={bad}")

    table("5. Greedy vs feasible (all vectors Kraft <= 3/4 are feasible, L<=6)")
    for L, order in ((6, "short-lex"), (6, "short-maxavail"), (5, "long-lex")):
        fail = tot = 0
        minfail = None
        for v in length_vectors(L, Fraction(3, 4)):
            ls = vector_lengths(v)
            if not ls:
                continue
            tot += 1
            if greedy_code(ls, order) is None:
                fail += 1
                k = kraft(ls)
                if minfail is None or k < minfail[0]:
                    minfail = (k, v)
        print(f"L={L} {order}: fails {fail}/{tot}, smallest-Kraft failure {minfail}")

    table("6. Canonical prefix code: how often is it already fix-free? (L=5)")
    for kmax in (Fraction(1, 2), Fraction(2, 3), Fraction(3, 4), Fraction(1)):
        tot = ok = 0
        for v in length_vectors(5, kmax):
            ls = vector_lengths(v)
            if not ls:
                continue
            tot += 1
            ok += is_fix_free(canonical_code(ls))
        print(f"Kraft <= {kmax}: {ok}/{tot} = {ok / tot:.3f}")

    table("7. Paper example (n2,n4,n5) = (1,4,5), Kraft 21/32: choice matters")
    bad = ["00", "0101", "0111", "1001", "1101"]
    good = ["00", "0101", "0111", "1010", "1011"]
    print(f"bad C4 choice: |A5| = {len(available(bad, 5))} < 5 needed")
    print(f"good C4 choice: |A5| = {len(available(good, 5))}")
    code = build_code([2, 4, 4, 4, 4, 5, 5, 5, 5, 5])
    print(f"Build length-4 part: {sorted(code[:5])} "
          f"(mu,F,Z) = {end_stats([(c, c) for c in code[:5]])}")
    print(f"Build full code fix-free: {is_fix_free(code)}")

    table("8. Ends F/Z: identity (6), bound (5) slack, min(F,Z) for Build codes")
    rng = random.Random(11)
    worst = None
    maxmin = Fraction(0)
    trials = 0
    for _ in range(300):
        ls = []
        while kraft(ls) < Fraction(rng.randint(1, 60), 100):
            ls.append(rng.randint(1, 7))
            if kraft(ls) > Fraction(3, 4):
                ls.pop()
                break
        code = build_code(ls) if kraft(ls) <= Fraction(2, 3) \
            else oracle_code(ls)[0]
        if not code:
            continue
        trials += 1
        mu, F, Z = end_stats([(c, c) for c in code])
        assert F - Z == 2 - 4 * mu
        n = max(len(c) for c in code) + 1
        slack = available_mass(code, n) - (Fraction(3, 4) - mu - min(F, Z) / 4)
        assert slack >= 0
        if worst is None or slack < worst[0]:
            worst = (slack, code, mu, F, Z)
        maxmin = max(maxmin, min(F, Z))
    print(f"trials={trials} worst slack of (5): {worst[0]} at code={worst[1]} "
          f"mu={worst[2]} F={worst[3]} Z={worst[4]}")
    print(f"max min(F,Z) over Build/oracle codes: {maxmin} (threshold 1/3)")
    bad = ["000", "001", "100", "0101", "0110"]
    print(f"bad-choice code {bad}: (mu,F,Z) = {end_stats([(c, c) for c in bad])}")

    table("9. Lemma 1: erasure injectivity is load-bearing")
    C = ["00"]
    W = ["0110", "0111", "1110", "1111"]
    print(f"W={W} t={[free_erasures(C, w) for w in W]} "
          f"predicted dZ=0, actual dZ={z_increment(C, W)}")
    W2 = ["0110", "1111", "0101", "1010"]
    pred = Fraction(2, 16) * sum(2 - free_erasures(C, w) for w in W2)
    print(f"matching W={W2} t={[free_erasures(C, w) for w in W2]} "
          f"predicted dZ={pred}, actual dZ={z_increment(C, W2)}")

    table("10. Selection vs matching in G_u: bounds (21) and (22)")
    for C in (["00"], ["00", "0110", "1111", "0101", "1010"], ["0"],
              ["00", "11"], ["010", "101"]):
        pairs = [(c, c) for c in C]
        mu, F, Z = end_stats(pairs)
        for n in range(max(len(c) for c in C) + 1, max(len(c) for c in C) + 3):
            sel = selection_size(pairs, 0, n)
            mat = max_matching_size(pairs, 0, n)
            print(f"C={C} n={n} mu={mu} sel={sel} |A_n|={len(available(C, n))} "
                  f"mat={mat} mat_mass={Fraction(mat, 1 << n)} "
                  f">= 1/2-mu={Fraction(1, 2) - mu}; "
                  f"G={Fraction(sel, 1 << n)} >= {Fraction(3, 4) - mu - min(F, Z) / 4}")

    table("11. Lemma 3 swaps: counts transform, F/Z preserved")
    rng = random.Random(3)
    checked = 0
    for _ in range(100):
        ls = [rng.randint(2, 5) for _ in range(rng.randint(1, 5))]
        if kraft(ls) > Fraction(2, 3):
            continue
        pairs = [(c, c) for c in build_code(ls)]
        n = max(ls) + 1
        u = rng.choice(words(n - 2))
        Lab, Rab, _, _ = graph_counts(pairs, 0, n, u)
        flip = {"0": "1", "1": "0"}
        for side in ("left", "right"):
            p2 = swap_system(pairs, 0, n, u, side)
            assert is_tau_system(p2, 0)
            assert end_stats(pairs)[1:] == end_stats(p2)[1:]
            L2, R2, _, _ = graph_counts(p2, 0, n, u)
            if side == "left":
                assert all(L2[(a, b)] == Lab[(flip[a], b)]
                           for a in "01" for b in "01") and R2 == Rab
            else:
                assert all(R2[(a, b)] == Rab[(a, flip[b])]
                           for a in "01" for b in "01") and L2 == Lab
            checked += 1
    print(f"swaps verified: {checked}")

    table("12. Counting codes; maximal codes with lengths <= 3")
    for ls in ([3, 3, 3], [2, 3, 3], [2, 4, 4], [2, 4, 4, 4, 4], [1, 3, 3],
               [2, 2, 4, 4], [3, 3, 4, 4], [2, 3, 4, 5]):
        print(f"lengths={ls} Kraft={kraft(ls)} codes={count_codes(ls)}")
    allw = [w for s in range(1, 4) for w in words(s)]
    maximal = []

    def rec(i, chosen):
        if i == len(allw):
            if all(any(conflicts(c, w) for c in chosen)
                   for w in allw if w not in chosen):
                maximal.append(tuple(chosen))
            return
        w = allw[i]
        if all(not conflicts(c, w) for c in chosen):
            rec(i + 1, chosen + [w])
        rec(i + 1, chosen)

    rec(0, [])
    ks = [kraft([len(c) for c in code]) for code in maximal]
    print(f"maximal codes (lengths<=3): {len(maximal)}, Kraft in "
          f"[{min(ks)}, {max(ks)}], sizes {min(len(c) for c in maximal)}.."
          f"{max(len(c) for c in maximal)}")

    table("13. Redundancy: Lemma 7 lengths vs bounds and vs optimal (m=3 grid)")
    print(f"rho(2/3)={rho(2/3):.6f} (<0.6711), rho(13/24)={rho(13/24):.6f} (<1), "
          f"log2(3)={math.log2(3):.6f}")
    rng = random.Random(5)
    worst_gap = None
    for _ in range(2000):
        m = rng.randint(2, 12)
        w = [rng.random() ** rng.choice([0.5, 1, 2, 4]) for _ in range(m)]
        tot = sum(w)
        probs = [Fraction(x / tot).limit_denominator(10 ** 6) for x in w]
        s = sum(probs)
        probs = [p / s for p in probs if p > 0]
        ls = lemma7_lengths(probs)
        assert kraft(ls) <= Fraction(2, 3)
        R, Rinf = redundancy(probs, ls)
        assert Rinf < math.log2(3) and R < rho(2 / 3) + float(max(probs))
        gap = rho(2 / 3) + float(max(probs)) - R
        if worst_gap is None or gap < worst_gap:
            worst_gap = gap
    print(f"Lemma 7 scan 2000 distributions: min slack of R < p1+rho(2/3): "
          f"{worst_gap:.4f}")
    worst_fix = (0.0, None)
    worst_gap_opt = (0.0, None)
    for i in range(1, 20):
        for j in range(1, 20 - i):
            probs = sorted([Fraction(i, 20), Fraction(j, 20),
                            Fraction(20 - i - j, 20)], reverse=True)
            lf = optimal_lengths(probs, "fix", 5)
            Rf, _ = redundancy(probs, lf)
            if Rf > worst_fix[0]:
                worst_fix = (Rf, (probs, lf))
            R7, _ = redundancy(probs, lemma7_lengths(probs))
            if R7 - Rf > worst_gap_opt[0]:
                worst_gap_opt = (R7 - Rf, (probs, lemma7_lengths(probs), lf))
    print(f"m=3 grid: worst optimal fix-free mean redundancy {worst_fix[0]:.6f} "
          f"at {worst_fix[1]}")
    print(f"m=3 grid: max Lemma-7 gap over optimal {worst_gap_opt[0]:.6f} "
          f"at {worst_gap_opt[1]}")

    table("14. Theorem 6 bound B(p); two-symbol worst case")
    grid = [i / 10000 for i in range(1, 10000)]
    mb = max((bound_B(p), p) for p in grid)
    print(f"max B(p) on grid p<1: {mb[0]:.6f} at p={mb[1]}; "
          f"B(3/8)={bound_B(3/8):.6f} B(5/8)={bound_B(5/8):.6f} B(1)=1")
    worst2 = max(
        (redundancy([Fraction(i, 100), Fraction(100 - i, 100)],
                    optimal_lengths([Fraction(i, 100),
                                     Fraction(100 - i, 100)], "fix", 4))[0], i)
        for i in range(50, 100))
    print(f"m=2 scan: worst optimal mean redundancy {worst2[0]:.6f} "
          f"at p1={worst2[1]}/100")

    table("15. Long-word reduction (Sec. V-A) and Build scaling")
    rng = random.Random(9)
    ok = 0
    for _ in range(30):
        ls = []
        while kraft(ls) < Fraction(1, 2):
            ls.append(rng.choice([2, 3, 4, 5, 8, 13, 21, 34]))
            if kraft(ls) > Fraction(2, 3):
                ls.pop()
                break
        code, k0, ops = long_word_code(ls)
        assert is_fix_free(code) and sorted(len(c) for c in code) == sorted(ls)
        ok += 1
    print(f"long-word construction verified on {ok} random length lists "
          f"(lengths up to 34)")
    ls = [3, 3, 3, 20, 25, 30]
    code, k0, ops = long_word_code(ls)
    print(f"example lengths={ls} k0={k0} marked={ops} code={code}")
    rng = random.Random(21)
    for m in (10, 20, 30):
        ls = []
        while len(ls) < m:
            ls.append(min(14, 1 + int(rng.expovariate(0.45))))
        while kraft(ls) > Fraction(2, 3):
            ls[rng.randrange(m)] += 1
        t = time.time()
        code = build_code(ls)
        print(f"Build m={m} Kraft={float(kraft(ls)):.3f} maxlen={max(ls)} "
              f"ok={is_fix_free(code)} time={time.time() - t:.2f}s")

    print(f"\ntotal time {time.time() - t0:.1f}s")


if __name__ == "__main__":
    main()
