import math
import random
import unittest
from fractions import Fraction
from itertools import product

from fixfree_lab.core import *


class TestPaperExample(unittest.TestCase):
    def test_choice_matters(self):
        bad = ["00", "0101", "0111", "1001", "1101"]
        good = ["00", "0101", "0111", "1010", "1011"]
        self.assertEqual(len(available(bad, 5)), 4)
        self.assertEqual(len(available(good, 5)), 9)
        self.assertEqual(kraft([2, 4, 4, 4, 4, 5, 5, 5, 5, 5]),
                         Fraction(21, 32))

    def test_build_recovers_paper_code(self):
        code = build_code([2, 4, 4, 4, 4, 5, 5, 5, 5, 5])
        self.assertTrue(is_fix_free(code))
        self.assertEqual(sorted(code[:5]),
                         ["00", "0101", "0110", "1010", "1111"])
        mu, F, Z = end_stats([(c, c) for c in code[:5]])
        self.assertEqual((mu, F, Z),
                         (Fraction(1, 2), Fraction(1, 4), Fraction(1, 4)))
        self.assertEqual(len(available(code[:5], 5)), 9)


class TestThreshold(unittest.TestCase):
    def test_obstruction_families(self):
        for s in range(3, 7):
            for base in ([1], [2, 2]):
                ls = base + [s] * (2 ** (s - 2) + 1)
                self.assertEqual(kraft(ls), Fraction(3, 4) + Fraction(1, 1 << s))
                code, _ = oracle_code(ls)
                self.assertIsNone(code, (base, s))
            ls = [1] + [s] * (2 ** (s - 2))
            self.assertEqual(kraft(ls), Fraction(3, 4))
            code, _ = oracle_code(ls)
            self.assertTrue(is_fix_free(code))

    def test_no_infeasible_up_to_three_quarters_L5(self):
        for v in length_vectors(5, Fraction(3, 4)):
            ls = vector_lengths(v)
            if not ls or kraft(ls) <= Fraction(2, 3):
                continue
            code, _ = oracle_code(ls)
            self.assertIsNotNone(code, v)

    def test_build_all_L5_up_to_two_thirds(self):
        for v in length_vectors(5, Fraction(2, 3)):
            ls = vector_lengths(v)
            if not ls:
                continue
            trace = []
            code = build_code(ls, trace=trace)
            self.assertTrue(is_fix_free(code), v)
            self.assertEqual(sorted(len(c) for c in code), ls)
            for mu, F, Z in trace:
                if mu <= Fraction(1, 2):
                    self.assertLessEqual(
                        Z, 2 * max(Fraction(0), mu - Fraction(1, 3)), v)
                if mu >= Fraction(1, 2):
                    self.assertLessEqual(F, Fraction(1, 3), v)

    def test_lemma8_short_words(self):
        # Kraft <= 3/4 with n1 = 1 or n2 >= 2: feasible (oracle, L=5)
        checked = 0
        for v in length_vectors(5, Fraction(3, 4)):
            if kraft(vector_lengths(v)) <= Fraction(2, 3):
                continue
            if v[0] == 1 or v[1] >= 2:
                checked += 1
                self.assertIsNotNone(oracle_code(vector_lengths(v))[0], v)
        self.assertGreater(checked, 0)


class TestGreedy(unittest.TestCase):
    def test_short_lex_fails_maxavail_succeeds(self):
        ls = [3, 3] + [5] * 8 + [6] * 13
        self.assertEqual(kraft(ls), Fraction(45, 64))
        self.assertIsNone(greedy_code(ls, "short-lex"))
        code = greedy_code(ls, "short-maxavail")
        self.assertTrue(is_fix_free(code))
        self.assertIsNotNone(oracle_code(ls)[0])

    def test_long_lex_fails_early(self):
        ls = [3] + [6] * 8
        self.assertEqual(kraft(ls), Fraction(1, 4))
        self.assertIsNone(greedy_code(ls, "long-lex"))
        self.assertTrue(is_fix_free(greedy_code(ls, "short-lex")))

    def test_canonical_usually_not_fix_free(self):
        tot = ok = 0
        for v in length_vectors(5, Fraction(2, 3)):
            ls = vector_lengths(v)
            if not ls:
                continue
            tot += 1
            ok += is_fix_free(canonical_code(ls))
        self.assertEqual((ok, tot), (149, 449))


class TestEnds(unittest.TestCase):
    def test_identities_random(self):
        rng = random.Random(11)
        for _ in range(60):
            ls = []
            while kraft(ls) < Fraction(rng.randint(1, 60), 100):
                ls.append(rng.randint(1, 7))
                if kraft(ls) > Fraction(2, 3):
                    ls.pop()
                    break
            code = build_code(ls)
            if not code:
                continue
            mu, F, Z = end_stats([(c, c) for c in code])
            self.assertEqual(F - Z, 2 - 4 * mu)
            n = max(len(c) for c in code) + 1
            G = available_mass(code, n)
            self.assertGreaterEqual(G, Fraction(3, 4) - mu - min(F, Z) / 4)
            # mass identity: |A| = 2^n (1 - 2mu) + |P cap S|
            inter = len(prefix_blocked(code, n) & suffix_blocked(code, n))
            self.assertEqual(len(available(code, n)),
                             int((1 << n) * (1 - 2 * mu)) + inter)

    def test_bound5_equality_case(self):
        code = ["0", "10001", "100001", "1000001"]
        mu, F, Z = end_stats([(c, c) for c in code])
        self.assertEqual((mu, F), (Fraction(71, 128), Fraction(0)))
        G = available_mass(code, 8)
        self.assertEqual(G, Fraction(3, 4) - mu - min(F, Z) / 4)

    def test_bad_choice_min_fz_above_third(self):
        code = ["000", "001", "100", "0101", "0110"]
        mu, F, Z = end_stats([(c, c) for c in code])
        self.assertEqual(min(F, Z), Fraction(5, 8))
        # Build on the same lengths keeps min(F, Z) <= 1/3
        built = build_code([3, 3, 3, 4, 4])
        _, F2, Z2 = end_stats([(c, c) for c in built])
        self.assertLessEqual(min(F2, Z2), Fraction(1, 3))

    def test_lemma1_injectivity_essential(self):
        C = ["00"]
        W = ["0110", "0111", "1110", "1111"]  # all t = 2, erasures collide
        self.assertEqual([free_erasures(C, w) for w in W], [2, 2, 2, 2])
        self.assertEqual(z_increment(C, W), Fraction(1, 2))  # not 0
        W2 = ["0110", "1111", "0101", "1010"]  # matching: Lemma 1 exact
        predicted = Fraction(2, 16) * sum(2 - free_erasures(C, w) for w in W2)
        self.assertEqual(z_increment(C, W2), predicted)
        self.assertEqual(predicted, Fraction(1, 4))


class TestGraphs(unittest.TestCase):
    def test_selection_equals_available_tau0(self):
        for C in (["00"], ["0"], ["00", "11"], ["010", "101"],
                  ["00", "0110", "1111", "0101", "1010"]):
            pairs = [(c, c) for c in C]
            mu, F, Z = end_stats(pairs)
            for n in range(max(len(c) for c in C) + 1,
                           max(len(c) for c in C) + 3):
                sel = selection_size(pairs, 0, n)
                self.assertEqual(sel, len(available(C, n)))
                mat = max_matching_size(pairs, 0, n)
                # eq. (21): matching mass >= 1/2 - mu
                self.assertGreaterEqual(Fraction(mat, 1 << n),
                                        Fraction(1, 2) - mu)
                # eq. (22) lower bound for G_n
                self.assertGreaterEqual(
                    Fraction(sel, 1 << n),
                    Fraction(3, 4) - mu - min(F, Z) / 4)

    def test_swaps_preserve_system_and_ends(self):
        rng = random.Random(3)
        checked = 0
        for _ in range(40):
            ls = [rng.randint(2, 5) for _ in range(rng.randint(1, 5))]
            if kraft(ls) > Fraction(2, 3):
                continue
            pairs = [(c, c) for c in build_code(ls)]
            n = max(ls) + 1
            u = rng.choice(words(n - 2))
            Lab, Rab, _, _ = graph_counts(pairs, 0, n, u)
            for side in ("left", "right"):
                p2 = swap_system(pairs, 0, n, u, side)
                self.assertTrue(is_tau_system(p2, 0))
                self.assertEqual(end_stats(pairs)[1:], end_stats(p2)[1:])
                L2, R2, _, _ = graph_counts(p2, 0, n, u)
                flip = {"0": "1", "1": "0"}
                if side == "left":
                    self.assertTrue(all(
                        L2[(a, b)] == Lab[(flip[a], b)]
                        for a in "01" for b in "01"))
                    self.assertEqual(R2, Rab)
                else:
                    self.assertTrue(all(
                        R2[(a, b)] == Rab[(a, flip[b])]
                        for a in "01" for b in "01"))
                    self.assertEqual(L2, Lab)
                checked += 1
        self.assertGreater(checked, 20)


class TestTauSystems(unittest.TestCase):
    def test_rounded_bound_values(self):
        self.assertEqual(rounded_bound(1), Fraction(1))
        self.assertEqual(rounded_bound(2), Fraction(3, 4))
        self.assertEqual(rounded_bound(3), Fraction(3, 4))
        self.assertEqual(rounded_bound(4), Fraction(11, 16))
        self.assertEqual(rounded_bound(5), Fraction(11, 16))

    def test_build_tau_rounded_bound_L4(self):
        for tau in (0, 1, 2):
            for v in length_vectors(4, rounded_bound(4)):
                ls = vector_lengths(v)
                if not ls:
                    continue
                pairs = build_tau_system(tau, ls)
                self.assertIsNotNone(pairs, (tau, v))
                self.assertTrue(is_tau_system(pairs, tau), (tau, v))

    def test_lift_lemma2(self):
        # (tau+1)-system for shortened lengths lifts to tau-system
        for tau in (0, 1, 2):
            ls = [3, 4, 4, 5]
            sub = build_tau_system(tau + 1, [s - 1 for s in ls])
            lifted = [lift_pair(pr, tau) for pr in sub]
            self.assertTrue(is_tau_system(lifted, tau))
            for (p, s), (p0, s0) in zip(lifted, sub):
                self.assertEqual(p[1:], p0)
                self.assertEqual(s[:-1], s0)

    def test_oracle_tau_agrees_build_L4(self):
        for v in length_vectors(4, Fraction(3, 4)):
            ls = vector_lengths(v)
            if not ls:
                continue
            wit = oracle_tau_system(1, ls)
            if wit is not None:
                self.assertTrue(is_tau_system(wit, 1), v)
            if kraft(ls) <= rounded_bound(4):
                self.assertIsNotNone(wit, v)


class TestCounting(unittest.TestCase):
    def test_counts(self):
        self.assertEqual(count_codes([3, 3, 3]), 56)
        self.assertEqual(count_codes([2, 3, 3]), 32)
        self.assertEqual(count_codes([2, 4, 4, 4, 4]), 504)
        self.assertEqual(count_codes([1, 3, 3]), 2)
        self.assertEqual(count_codes([2, 2, 4, 4]), 36)
        self.assertEqual(count_codes([1, 4, 4, 4, 4, 4]), 0)


class TestRedundancy(unittest.TestCase):
    def test_lemma7_bounds(self):
        rng = random.Random(5)
        for _ in range(200):
            m = rng.randint(2, 10)
            w = [rng.random() ** rng.choice([0.5, 1, 2]) for _ in range(m)]
            tot = sum(w)
            probs = [Fraction(x / tot).limit_denominator(10 ** 6) for x in w]
            s = sum(probs)
            probs = [p / s for p in probs if p > 0]
            p1 = float(max(probs))
            for a in (Fraction(2, 3), Fraction(5, 8), Fraction(1, 2)):
                ls = lemma7_lengths(probs, a)
                self.assertLessEqual(kraft(ls), a)
                R, Rinf = redundancy(probs, ls)
                self.assertLess(Rinf, math.log2(2 / float(a)) + 1e-9)
                self.assertLess(R, rho(float(a)) + p1 + 1e-9)

    def test_rho_values(self):
        self.assertAlmostEqual(rho(2 / 3), 0.6710338328, places=9)
        self.assertLess(rho(2 / 3), 0.6711)
        self.assertLess(rho(13 / 24), 1.0)

    def test_bound_B(self):
        for i in range(1, 1000):
            p = i / 1000
            self.assertLess(bound_B(p), 1.0)
        self.assertEqual(bound_B(1.0), 1.0)
        self.assertAlmostEqual(bound_B(3 / 8), 0.889316, places=5)
        self.assertAlmostEqual(bound_B(5 / 8), 0.795566, places=5)

    def test_lemma7_gap_vs_optimal(self):
        probs = [Fraction(13, 20), Fraction(1, 4), Fraction(1, 10)]
        l7 = lemma7_lengths(probs)
        lopt = optimal_lengths(probs, "fix", 5)
        self.assertEqual(l7, [2, 3, 4])
        self.assertEqual(lopt, [1, 2, 3])
        R7, _ = redundancy(probs, l7)
        Ropt, _ = redundancy(probs, lopt)
        self.assertAlmostEqual(R7 - Ropt, 1.0, places=9)

    def test_optimal_fix_vs_prefix_m3(self):
        worst = 0.0
        for i in range(1, 20):
            for j in range(1, 20 - i):
                probs = sorted([Fraction(i, 20), Fraction(j, 20),
                                Fraction(20 - i - j, 20)], reverse=True)
                lf = optimal_lengths(probs, "fix", 5)
                Rf, _ = redundancy(probs, lf)
                worst = max(worst, Rf)
        self.assertAlmostEqual(worst, 0.5810044064, places=6)

    def test_huffman_is_prefix_optimal(self):
        rng = random.Random(8)
        for _ in range(30):
            m = rng.randint(2, 6)
            w = [rng.random() + 0.05 for _ in range(m)]
            tot = sum(w)
            probs = [Fraction(x / tot).limit_denominator(10 ** 5) for x in w]
            s = sum(probs)
            probs = [p / s for p in probs]
            Rh, _ = redundancy(probs, huffman_lengths(probs))
            Ro, _ = redundancy(probs, optimal_lengths(probs, "prefix", 7))
            self.assertAlmostEqual(Rh, Ro, places=6)


class TestLongWords(unittest.TestCase):
    def test_long_word_construction(self):
        rng = random.Random(9)
        for _ in range(20):
            ls = []
            while kraft(ls) < Fraction(1, 2):
                ls.append(rng.choice([2, 3, 4, 5, 8, 13, 21, 34]))
                if kraft(ls) > Fraction(2, 3):
                    ls.pop()
                    break
            code, k0, ops = long_word_code(ls)
            self.assertTrue(is_fix_free(code), ls)
            self.assertEqual(sorted(len(c) for c in code), sorted(ls))

    def test_build_random_large(self):
        rng = random.Random(7)
        for _ in range(15):
            ls = []
            while kraft(ls) < Fraction(3, 5):
                ls.append(rng.randint(2, 12))
                if kraft(ls) > Fraction(2, 3):
                    ls.pop()
                    break
            code = build_code(ls)
            self.assertTrue(is_fix_free(code))
            self.assertEqual(sorted(len(c) for c in code), sorted(ls))


if __name__ == "__main__":
    unittest.main()
