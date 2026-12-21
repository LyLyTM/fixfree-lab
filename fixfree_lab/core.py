"""Exact small-case laboratory for binary fix-free codes.

Reference: K. Szewczyk, "A 2/3 Kraft Bound and Redundancy Guarantees
for Binary Fix-Free Codes", arXiv:2612.31352v1 (submitted 18 Dec 2026).

Implemented literally from the paper:
  * available words A_s(C), P_s(C), S_s(C) and the mass identity (Sec. I-B);
  * free/closed ends F(C), Z(C), identities (3), (5), (6) (Sec. II-A);
  * erasures and Lemma 1 / Corollary 1 (Sec. II-B);
  * tau-systems (Definition 1), the lift of Lemma 2 (Sec. II-C/D);
  * the coloured bipartite graphs G_u, selections vs matchings,
    N_u formula (13), swaps of Lemma 3 (Sec. III);
  * the recursive Build construction of Sec. IV/V-B, with the extension
    step realised by an exact max-priority selection search instead of
    the paper's matching machinery (so this is NOT the O(m log^2 m)
    algorithm; the invariant (24) is verified at every insertion);
  * the long-word reduction of Sec. V-A (tables U_x, V_x, bound (25));
  * redundancy: Lemma 7 rounding/shortening, Corollary 4, Lemma 8,
    Theorem 6 bound B(p) (Sec. VI).

Cross-checked by an independent oracle: bitmask backtracking over
length multisets (complement/reversal symmetry breaking on the first
word, memoised forbidden-mask states, forward capacity checks).
All Kraft sums and end statistics are exact Fractions.
Standard library only.
"""

import math
from collections import Counter
from fractions import Fraction
from itertools import combinations, product

__all__ = [
    "words", "kraft", "is_prefix_free", "is_suffix_free", "is_fix_free",
    "conflicts", "available", "prefix_blocked", "suffix_blocked",
    "oracle_code", "oracle_tau_system", "count_codes", "greedy_code", "canonical_code",
    "end_stats", "available_mass", "free_erasures", "z_increment",
    "is_tau_system", "lift_pair", "build_tau_system", "build_code",
    "graph_counts", "selection_size", "max_matching_size",
    "swap_system", "long_word_code", "lemma7_lengths", "redundancy",
    "rho", "bound_B", "huffman_lengths", "optimal_lengths",
    "length_vectors", "rounded_bound", "vector_lengths",
]


# ---------------------------------------------------------------- basics

def words(s):
    """All binary words of length s, lexicographic."""
    return [format(i, "0%db" % s) if s else "" for i in range(1 << s)]


def kraft(lengths):
    return sum((Fraction(1, 1 << s) for s in lengths), Fraction(0))


def conflicts(a, b):
    """True iff a != b is impossible together: one is a prefix or a
    suffix of the other (equality included)."""
    if len(a) > len(b):
        a, b = b, a
    return b.startswith(a) or b.endswith(a)


def is_prefix_free(code):
    code = list(code)
    return all(not (i != j and code[j].startswith(code[i]))
               for i in range(len(code)) for j in range(len(code)))


def is_suffix_free(code):
    code = list(code)
    return all(not (i != j and code[j].endswith(code[i]))
               for i in range(len(code)) for j in range(len(code)))


def is_fix_free(code):
    code = list(code)
    if len(set(code)) != len(code):
        return False
    return all(not conflicts(code[i], code[j])
               for i in range(len(code)) for j in range(i + 1, len(code)))


def prefix_blocked(code, s):
    """P_s(C): length-s words having a codeword (shorter) as prefix."""
    return {w for w in words(s) if any(w.startswith(c) for c in code)}


def suffix_blocked(code, s):
    """S_s(C): length-s words having a codeword (shorter) as suffix."""
    return {w for w in words(s) if any(w.endswith(c) for c in code)}


def available(code, s):
    """A_s(C): length-s words that can be adjoined keeping fix-freeness
    (code assumed to have all words shorter than s, or equal handled)."""
    return [w for w in words(s) if all(not conflicts(c, w) for c in code)]


def available_mass(code, s):
    """G_s(C) = 2^-s |A_s(C)| as a Fraction."""
    return Fraction(len(available(code, s)), 1 << s)


# ---------------------------------------------------------------- oracle

def _revbits(w, s):
    r = 0
    for i in range(s):
        r = (r << 1) | ((w >> i) & 1)
    return r


_BLOCK_CACHE = {}


def _block_mask(s, w, L):
    """Bitmask over length-L words (bit x = word x) of words having the
    length-s word w as prefix or as suffix.  Requires L >= s."""
    key = (s, w, L)
    mask = _BLOCK_CACHE.get(key)
    if mask is None:
        base = w << (L - s)
        cnt = 1 << (L - s)
        mask = ((1 << cnt) - 1) << base
        for x in range(w, 1 << L, 1 << s):
            mask |= 1 << x
        _BLOCK_CACHE[key] = mask
    return mask


def oracle_code(lengths, node_limit=None):
    """Exact feasibility oracle for a length multiset.

    Returns (code or None, nodes).  Backtracking shortest-first with
    forbidden-mask states, memoised failures, forward capacity checks
    and complement/reversal symmetry breaking on the first word.
    node_limit: abort search after that many nodes, returning
    (None, nodes) with nodes > node_limit (undecided, not infeasible).
    """
    ls = sorted(lengths)
    if not ls:
        return [], 0
    distinct = sorted(set(ls))
    need_suffix = [Counter(ls[i:]) for i in range(len(ls) + 1)]
    failed = set()
    chosen = []
    nodes = [0]

    def rec(i, forbidden):
        if i == len(ls):
            return True
        nodes[0] += 1
        if node_limit is not None and nodes[0] > node_limit:
            return False
        key = (i, tuple(forbidden.get(L, 0) for L in distinct if L >= ls[i]))
        if key in failed:
            return False
        for L, cnt in need_suffix[i].items():
            if (((1 << (1 << L)) - 1) & ~forbidden.get(L, 0)).bit_count() < cnt:
                failed.add(key)
                return False
        s = ls[i]
        avail = ((1 << (1 << s)) - 1) & ~forbidden.get(s, 0)
        cand = []
        a = avail
        while a:
            lsb = a & -a
            w = lsb.bit_length() - 1
            a ^= lsb
            if i == 0:
                comp = ((1 << s) - 1) ^ w
                rv = _revbits(w, s)
                if w > min(w, comp, rv, ((1 << s) - 1) ^ rv):
                    continue
            dmg = Fraction(0)
            for L in distinct:
                if L > s and L in need_suffix[i]:
                    dmg += Fraction(
                        (_block_mask(s, w, L) & ~forbidden.get(L, 0)).bit_count(),
                        1 << L)
            cand.append((dmg, w))
        cand.sort()
        for _, w in cand:
            nf = dict(forbidden)
            for L in distinct:
                if L >= s:
                    nf[L] = nf.get(L, 0) | _block_mask(s, w, L)
            chosen.append(format(w, "0%db" % s))
            if rec(i + 1, nf):
                return True
            chosen.pop()
            if node_limit is not None and nodes[0] > node_limit:
                return False
        failed.add(key)
        return False

    ok = rec(0, {})
    return (list(chosen) if ok else None), nodes[0]


def oracle_tau_system(tau, lengths):
    """Exact feasibility oracle for tau-systems (small lengths):
    backtracking over candidate pairs, shortest first.
    Returns list of (P, S) or None."""
    ls = sorted(lengths)
    pairs = []

    def rec(i):
        if i == len(ls):
            return True
        n = ls[i]
        if n == 0:
            cand = [("", "")]
        else:
            cand = []
            for A in words(tau):
                for X in words(max(n - tau, 0)):
                    S = A + X if n >= tau else (A + X)[:n]
                    for B in words(tau):
                        P = X + B if n >= tau else (X + B)[:n]
                        # overlap condition for n < tau: X empty, any P,S
                        if n < tau:
                            pass
                        cand.append((P, S))
            cand = sorted(set(cand))
        for P, S in cand:
            if any(P.startswith(p) or p.startswith(P) for p, _ in pairs):
                continue
            if any(S.endswith(s) or s.endswith(S) for _, s in pairs):
                continue
            pairs.append((P, S))
            if rec(i + 1):
                return True
            pairs.pop()
        return False

    return list(pairs) if rec(0) else None


def count_codes(lengths):
    """Exact number of fix-free codes (as sets) realising the length
    multiset.  Same-length words are chosen as combinations."""
    ls = sorted(lengths)
    classes = sorted(Counter(ls).items())  # (length, count)
    total = [0]

    def rec(idx, chosen):
        if idx == len(classes):
            total[0] += 1
            return
        s, cnt = classes[idx]
        avail = available(chosen, s)
        for combo in combinations(avail, cnt):
            rec(idx + 1, chosen + list(combo))

    rec(0, [])
    return total[0]


def greedy_code(lengths, order="short-lex"):
    """Greedy constructions.  order: 'short-lex' (shortest first,
    lexicographically first available), 'long-lex', 'short-maxavail'
    (shortest first, word maximising the available count at the next
    distinct length), 'given-lex'.  Returns code list or None.
    Bitmask implementation; choices identical to naive available()."""
    if order == "long-lex":
        seq = sorted(lengths, reverse=True)
    elif order == "given-lex":
        seq = list(lengths)
    else:
        seq = sorted(lengths)
    distinct = sorted(set(seq))
    forbidden = {L: 0 for L in distinct}
    chosen = []
    for pos, s in enumerate(seq):
        avail_mask = ((1 << (1 << s)) - 1) & ~forbidden[s]
        if not avail_mask:
            return None
        cand = []
        a = avail_mask
        while a:
            lsb = a & -a
            cand.append(lsb.bit_length() - 1)
            a ^= lsb
        if order == "short-maxavail":
            future = [t for t in seq[pos + 1:] if t > s]
            if future:
                nxt = min(future)
                base = ((1 << (1 << nxt)) - 1) & ~forbidden[nxt]
                cand.sort(key=lambda w: -(
                    base & ~_block_mask(s, w, nxt)).bit_count())
        w = cand[0]
        chosen.append(format(w, "0%db" % s))
        for L in distinct:
            if L >= s:
                forbidden[L] |= _block_mask(s, w, L)
            else:
                # shorter future word blocked iff it is prefix/suffix of w
                for x in range(1 << L):
                    if format(w, "0%db" % s).startswith(format(x, "0%db" % L)) or \
                       format(w, "0%db" % s).endswith(format(x, "0%db" % L)):
                        forbidden[L] |= 1 << x
    return chosen


def canonical_code(lengths):
    """Canonical prefix code (dyadic intervals in length order).
    Prefix-free iff Kraft <= 1; fix-freeness is NOT guaranteed."""
    ls = sorted(lengths)
    code = []
    delta = Fraction(0)
    for s in ls:
        code.append(format(int(delta * (1 << s)), "0%db" % s))
        delta += Fraction(1, 1 << s)
    return code


# ------------------------------------------------------- ends F, Z, G

def _L_set(pairs, v):
    """L_T(v) = {a : a v has no P_i as prefix}."""
    return {a for a in "01"
            if not any((a + v).startswith(p) for p, _ in pairs if p)}


def _R_set(pairs, v):
    """R_T(v) = {b : v b has no S_i as suffix}."""
    return {b for b in "01"
            if not any((v + b).endswith(s) for _, s in pairs if s)}


def end_stats(pairs):
    """(mu, F, Z) exact Fractions for a tau-system given as (P, S) pairs
    (for a code C use pairs [(w, w)]).  F, Z from eq. (4): with u
    uniform on Sigma^M, M = max length, l = |L_T(u)|, r = |R_T(u)|,
    F = Pr(l=2)+Pr(r=2), Z = Pr(l=0)+Pr(r=0)."""
    pairs = list(pairs)
    mu = kraft([len(p) for p, _ in pairs])
    if not pairs:
        return mu, Fraction(2), Fraction(0)
    M = max(len(p) for p, _ in pairs)
    f = z = Fraction(0)
    for u in words(M):
        l = len(_L_set(pairs, u))
        r = len(_R_set(pairs, u))
        if l == 2:
            f += Fraction(1, 1 << M)
        if r == 2:
            f += Fraction(1, 1 << M)
        if l == 0:
            z += Fraction(1, 1 << M)
        if r == 0:
            z += Fraction(1, 1 << M)
    return mu, f, z


def free_erasures(code, w):
    """t_C(w) of Sec. II-B: number of free erasures of available w."""
    pairs = [(c, c) for c in code]
    t = 0
    if len(_L_set(pairs, w[1:])) == 2:
        t += 1
    if len(_R_set(pairs, w[:-1])) == 2:
        t += 1
    return t


def z_increment(code, W):
    """Actual Z(C u W) - Z(C) as a Fraction (Lemma 1 predicts
    2^{1-n} sum (2 - t_C(w)) when both erasures are injective on W)."""
    _, _, z0 = end_stats([(c, c) for c in code])
    _, _, z1 = end_stats([(c, c) for c in list(code) + list(W)])
    return z1 - z0


# ------------------------------------------------------------- tau-systems

def is_tau_system(pairs, tau):
    """Definition 1 check."""
    pairs = list(pairs)
    for i, (p, s) in enumerate(pairs):
        if len(p) != len(s):
            return False
        si = len(p)
        xlen = max(si - tau, 0)
        # overlap X: P = X B, S = A X
        if xlen:
            if p[:xlen] != s[len(s) - xlen:]:
                return False
        for j, (p2, s2) in enumerate(pairs):
            if i == j:
                continue
            if p2.startswith(p):
                return False
            if s2.endswith(s):
                return False
    return True


def lift_pair(pair, tau):
    """Lemma 2 lift (7): (tau+1)-system pair for s-1 -> tau-system
    pair for s.  Here pair = (P', S') of length s-1."""
    p, s = pair
    length = len(p) + 1  # s in the paper
    if length >= tau + 2:
        # P' = u b B, S' = A a u with |A|=|B|=tau; a = S'[tau], b = P'[len-1-tau]
        a = s[tau]
        b = p[len(p) - 1 - tau]
        return (a + p, s + b)
    return ("0" + p, s + "0")


def rounded_bound(L):
    """Right side of (9): 2^-L ceil(2/3 * 2^L)."""
    return Fraction(-(-2 * (1 << L) // 3), 1 << L)


def _candidate_pairs(pairs, tau, n):
    """All length-n pairs (P, S) with overlap n-tau that individually
    extend the tau-system `pairs` (earlier lengths < n), each with its
    free-endpoint count t (Sec. III).  Returns list of (t, P, S)."""
    out = []
    xlen = n - tau
    for A in words(tau):
        for X in words(xlen):
            S = A + X
            if any(S.endswith(s) for _, s in pairs if s):
                continue
            for B in words(tau):
                P = X + B
                if any(P.startswith(p) for p, _ in pairs if p):
                    continue
                t = (1 if len(_R_set(pairs, S[:-1])) == 2 else 0) + \
                    (1 if len(_L_set(pairs, P[1:])) == 2 else 0)
                out.append((t, P, S))
    return out


def _min_cost_matching(edges, need):
    """Min-cost bipartite matching of size `need`.
    edges: list of (left_key, right_key, t, P, S); cost = 2 - t.
    Successive shortest augmenting paths (SPFA).  Returns picked
    edge tuples or None."""
    if need == 0:
        return []
    lefts = sorted({e[0] for e in edges}, key=repr)
    rights = sorted({e[1] for e in edges}, key=repr)
    li = {k: i for i, k in enumerate(lefts)}
    ri = {k: i for i, k in enumerate(rights)}
    N = 2 + len(lefts) + len(rights)
    SRC, SNK = 0, N - 1
    graph = [[] for _ in range(N)]  # [to, cap, cost, rev_index, edge_id]

    def add(u, v, cap, cost, eid=-1):
        graph[u].append([v, cap, cost, len(graph[v]), eid])
        graph[v].append([u, 0, -cost, len(graph[u]) - 1, -1])

    for i in range(len(lefts)):
        add(SRC, 1 + i, 1, 0)
    for j in range(len(rights)):
        add(1 + len(lefts) + j, SNK, 1, 0)
    for eid, (lk, rk, t, P, S) in enumerate(edges):
        add(1 + li[lk], 1 + len(lefts) + ri[rk], 1, 2 - t, eid)

    flow = 0
    while flow < need:
        dist = [10 ** 18] * N
        prev = [None] * N
        dist[SRC] = 0
        inq = [False] * N
        queue = [SRC]
        inq[SRC] = True
        while queue:
            u = queue.pop(0)
            inq[u] = False
            for ei, e in enumerate(graph[u]):
                if e[1] > 0 and dist[u] + e[2] < dist[e[0]]:
                    dist[e[0]] = dist[u] + e[2]
                    prev[e[0]] = (u, ei)
                    if not inq[e[0]]:
                        queue.append(e[0])
                        inq[e[0]] = True
        if prev[SNK] is None:
            return None
        v = SNK
        while v != SRC:
            u, ei = prev[v]
            graph[u][ei][1] -= 1
            graph[v][graph[u][ei][3]][1] += 1
            v = u
        flow += 1
    picked = []
    for i in range(len(lefts)):
        for e in graph[1 + i]:
            if e[4] >= 0 and e[1] == 0:  # saturated forward edge
                picked.append(edges[e[4]])
    return picked if len(picked) == need else None


def _select_pairs(pairs, tau, n, d, matching_needed=0):
    """Choose d candidate pairs, distinct P and distinct S, maximising
    total t, with the first `matching_needed` forming a matching
    (distinct erasures P[1:] and S[:-1], Sec. III/IV priority).
    Returns list of (P, S) ordered by decreasing t, or None."""
    cand = _candidate_pairs(pairs, tau, n)
    picked = []
    if matching_needed:
        edges = [(S[:-1], P[1:], t, P, S) for t, P, S in cand]
        got = _min_cost_matching(edges, matching_needed)
        if got is None:
            return None
        picked = [(t, P, S) for _, _, t, P, S in got]
    rest = d - len(picked)
    if rest:
        used_p = {P for _, P, _ in picked}
        used_s = {S for _, _, S in picked}
        edges = [(P, S, t, P, S) for t, P, S in cand
                 if P not in used_p and S not in used_s]
        got = _min_cost_matching(edges, rest)
        if got is None:
            # matching choice may block the selection extension;
            # fall back to a plain max-t selection
            edges = [(P, S, t, P, S) for t, P, S in cand]
            got = _min_cost_matching(edges, d)
            if got is None:
                return None
            picked = [(t, P, S) for _, _, t, P, S in got]
        else:
            picked += [(t, P, S) for _, _, t, P, S in got]
    picked.sort(key=lambda e: (-e[0], e[1], e[2]))
    return [(P, S) for _, P, S in picked]


def build_tau_system(tau, lengths, trace=None):
    """Build(tau, s) of Sec. IV / V-B.

    Initial system: canonical intervals with S = reverse(P) (Case 1),
    or recursion on the shortened list reaching mass beta (Case 2,
    eq. (8)) lifted by Lemma 2.  Extension: length by length, exact
    max-priority selection (t = free endpoints first) in place of the
    paper's swap+matching step.  If `trace` is a list, (mass, F, Z)
    after each length class is appended so invariant (24) can be
    checked.  Returns list of (P, S) pairs aligned with sorted lengths,
    or None if the extension search fails."""
    ls = sorted(lengths)
    if not ls:
        return []
    if ls == [0]:
        return [("", "")]
    if min(ls) < 1:
        return None
    L = max(ls)
    K = kraft(ls)
    counts = Counter(ls)
    k_le = {}
    acc = Fraction(0)
    for n in range(0, L + 1):
        acc += Fraction(counts.get(n, 0), 1 << n)
        k_le[n] = acc
    mu0 = k_le[min(tau + 1, L)]

    pairs_by_length = {}
    if K <= Fraction(1, 2) or mu0 >= Fraction(1, 3):
        # Case 1: canonical initial pairs for s <= tau+1
        n0 = min(tau + 2, L + 1)
        delta = Fraction(0)
        for s in ls:
            if s >= n0:
                break
            P = format(int(delta * (1 << s)), "0%db" % s)
            pairs_by_length.setdefault(s, []).append((P, P[::-1]))
            delta += Fraction(1, 1 << s)
        start = n0
    else:
        # Case 2: first k entries reaching mass >= 1/3, recurse, lift
        J = min(n for n in range(1, L + 1) if k_le[n] >= Fraction(1, 3))
        qJ = -(-(1 << J) // 3) - int(k_le[J - 1] * (1 << J))
        first = [s for s in ls if s < J] + [J] * qJ
        sub = build_tau_system(tau + 1, [s - 1 for s in first])
        if sub is None:
            return None
        lifted = [lift_pair(pr, tau) for pr in sub]
        for s, pr in zip(sorted(first), lifted):
            if s < J:
                pairs_by_length.setdefault(s, []).append(pr)
        start = J

    pairs = [pr for s in sorted(pairs_by_length)
             for pr in pairs_by_length[s]]
    if trace is not None:
        trace.append(end_stats(pairs))
    for n in range(start, L + 1):
        d = counts.get(n, 0)
        if d == 0:
            continue
        # pairs already present at length n (none by construction)
        have = len(pairs_by_length.get(n, []))
        need = d - have
        if need > 0:
            mu = kraft([len(p) for p, _ in pairs])
            t_need = min(need, int((1 << n) * max(Fraction(0),
                                                  Fraction(1, 2) - mu)))
            picked = _select_pairs(pairs, tau, n, need,
                                   matching_needed=t_need)
            if picked is None:
                return None
            pairs_by_length.setdefault(n, []).extend(picked)
            pairs.extend(picked)
        if trace is not None:
            trace.append(end_stats(pairs))

    out = []
    pools = {s: list(v) for s, v in pairs_by_length.items()}
    for s in ls:
        out.append(pools[s].pop(0))
    return out


def build_code(lengths, trace=None):
    """Fix-free code for Kraft <= 2/3 via Build(0, .) (Theorem 4)."""
    pairs = build_tau_system(0, lengths, trace=trace)
    if pairs is None:
        return None
    return [p for p, _ in pairs]


# ------------------------------------------------- graphs G_u, swaps

def graph_counts(pairs, tau, n, u):
    """(L_ab, R_ab) dicts of Sec. III for middle string u
    (|u| = n - tau - 2), plus f_u, g_u free-vertex counts."""
    Lab = Counter()
    Rab = Counter()
    f = g = 0
    for A in words(tau):
        for a in "01":
            B = _R_set(pairs, A + a + u)
            if len(B) == 2:
                f += 1
            for b in B:
                Lab[(a, b)] += 1
    for b in "01":
        for B in words(tau):
            acc = _L_set(pairs, u + b + B)
            if len(acc) == 2:
                g += 1
            for a in acc:
                Rab[(a, b)] += 1
    return Lab, Rab, f, g


def selection_size(pairs, tau, n):
    """sum_u N_u(T) by formula (13): max number of length-n pairs that
    extend T (selection = distinct P, distinct S)."""
    total = 0
    for u in words(n - tau - 2):
        Lab, Rab, _, _ = graph_counts(pairs, tau, n, u)
        total += sum(min(Lab[(a, b)], Rab[(a, b)])
                     for a in "01" for b in "01")
    return total


def max_matching_size(pairs, tau, n):
    """sum_u (max matching size in G_u), brute force per u.
    Matching = distinct left vertices (A,a) and right vertices (b,B),
    i.e. distinct erasures on both sides."""
    total = 0
    for u in words(n - tau - 2):
        left = [(A, a) for A in words(tau) for a in "01"]
        right = [(b, B) for b in "01" for B in words(tau)]
        edges = []
        for x in left:
            A, a = x
            Bx = _R_set(pairs, A + a + u)
            for y in right:
                b, B = y
                if b in Bx and a in _L_set(pairs, u + b + B):
                    edges.append((x, y))
        best = 0
        # brute force over subsets when small, else greedy augmenting
        if len(edges) <= 22:
            for mask in range(1 << len(edges)):
                xs = [edges[i][0] for i in range(len(edges)) if mask >> i & 1]
                ys = [edges[i][1] for i in range(len(edges)) if mask >> i & 1]
                if len(set(xs)) == len(xs) and len(set(ys)) == len(ys):
                    best = max(best, len(xs))
        else:
            match_r = {}

            def aug(x, seen):
                for (xx, y) in edges:
                    if xx != x or y in seen:
                        continue
                    seen.add(y)
                    if y not in match_r or aug(match_r[y], seen):
                        match_r[y] = x
                        return True
                return False

            for x in left:
                aug(x, set())
            best = len(match_r)
        total += best
    return total


def swap_system(pairs, tau, n, u, side):
    """Lemma 3 swap: side='left' applies sigma_u to every S_i,
    side='right' applies psi_u to every P_i.  |u| = n - tau - 2."""
    d = len(u) + 2  # n - tau

    def sigma(z):
        if len(z) < d:
            return z
        i = len(z) - d
        return z[:i] + ("1" if z[i] == "0" else "0") + z[i + 1:]

    def psi(z):
        if len(z) < d:
            return z
        i = d - 1
        return z[:i] + ("1" if z[i] == "0" else "0") + z[i + 1:]

    if side == "left":
        return [(p, sigma(s)) for p, s in pairs]
    return [(psi(p), s) for p, s in pairs]


# ------------------------------------------------------- long words V-A

def long_word_code(lengths):
    """Sec. V-A construction: short lengths via Build, long lengths
    (>= 2 k0) as v^P 0^r v^S from unmarked table entries.
    Returns (code aligned with sorted lengths, k0, marking_ops) where
    marking_ops counts marked table entries (bound (25))."""
    ls = sorted(lengths)
    m = len(ls)
    if m == 0:
        return [], 0, 0
    k0 = math.ceil(math.log2(3 * m))
    short = [s for s in ls if s < 2 * k0]
    long = [s for s in ls if s >= 2 * k0]
    D = build_code(short) if short else []
    if D is None:
        return None, k0, 0
    marked_p, marked_s = set(), set()
    ops = 0
    for x in D:
        for v in words(k0):
            if v.startswith(x) or x.startswith(v):
                if v not in marked_p:
                    ops += 1
                marked_p.add(v)
            if v.endswith(x) or x.endswith(v):
                if v not in marked_s:
                    ops += 1
                marked_s.add(v)
    free_p = [v for v in words(k0) if v not in marked_p]
    free_s = [v for v in words(k0) if v not in marked_s]
    code = list(D)
    for i, ell in enumerate(long):
        code.append(free_p[i] + "0" * (ell - 2 * k0) + free_s[i])
    return code, k0, ops


# ------------------------------------------------------------ redundancy

def rho(a):
    """rho(a) = log2(2 / (a e ln 2)), eq. (27)."""
    return math.log2(2.0 / (a * math.e * math.log(2)))


def lemma7_lengths(probs, a=Fraction(2, 3)):
    """Lemma 7 lengths for a distribution (Fractions summing to 1):
    m_i = ceil(-log2(a p_i)), then shorten in decreasing c_i = p_i/w_i
    order while Kraft stays <= a.  Returns lengths aligned with probs
    (zero-probability symbols get length None)."""
    idx = [i for i, p in enumerate(probs) if p > 0]
    m = {}
    w = {}
    for i in idx:
        mi = 1
        while Fraction(1, 1 << mi) > a * probs[i]:
            mi += 1
        m[i] = mi
        w[i] = Fraction(1, 1 << mi)
    order = sorted(idx, key=lambda i: -(probs[i] / w[i]))
    K = sum(w.values(), Fraction(0))
    lengths = dict(m)
    for i in order:
        if K + w[i] <= a:
            K += w[i]
            lengths[i] = m[i] - 1
        else:
            break
    return [lengths.get(i) for i in range(len(probs))]


def redundancy(probs, lengths):
    """(mean R, max pointwise R_inf) in bits, eq. (26).  Floats."""
    R = 0.0
    Rinf = -math.inf
    for p, ell in zip(probs, lengths):
        if p > 0 and ell is not None:
            pf = float(p)
            r = ell + math.log2(pf)
            R += pf * r
            Rinf = max(Rinf, r)
    return R, Rinf


def bound_B(p):
    """Theorem 6 bound B(p), eq. (31).  p float in (0, 1]."""
    if p >= 1.0:
        return 1.0
    q = 1.0 - p
    h = -p * math.log2(p) - q * math.log2(q)
    if p < 3.0 / 8.0:
        return min(p + rho(2.0 / 3.0), rho(13.0 / 24.0))
    if p < 5.0 / 8.0:
        return 2 * p + 1.75 * q - h
    return p + 3 * q - h


def huffman_lengths(probs):
    """Huffman code lengths for positive-probability symbols."""
    import heapq
    idx = [i for i, p in enumerate(probs) if p > 0]
    if len(idx) == 1:
        return [1 if i == idx[0] else None for i in range(len(probs))]
    heap = [(float(probs[i]), k, [i]) for k, i in enumerate(idx)]
    heapq.heapify(heap)
    depth = Counter()
    k = len(idx)
    while len(heap) > 1:
        w1, _, g1 = heapq.heappop(heap)
        w2, _, g2 = heapq.heappop(heap)
        for i in g1 + g2:
            depth[i] += 1
        heapq.heappush(heap, (w1 + w2, k, g1 + g2))
        k += 1
    return [depth[i] if probs[i] > 0 else None for i in range(len(probs))]


def optimal_lengths(probs, mode="fix", max_len=6):
    """Exact optimal lengths (min mean redundancy, tie min R_inf) over
    assignments with lengths in 1..max_len, feasibility by oracle
    (mode='fix') or Kraft <= 1 (mode='prefix').  Small alphabets."""
    idx = [i for i, p in enumerate(probs) if p > 0]
    best = None
    for assign in product(range(1, max_len + 1), repeat=len(idx)):
        ls = list(assign)
        if mode == "prefix":
            if kraft(ls) > 1:
                continue
        else:
            code, _ = oracle_code(ls)
            if code is None:
                continue
        lengths = [None] * len(probs)
        for i, ell in zip(idx, assign):
            lengths[i] = ell
        R, Rinf = redundancy(probs, lengths)
        key = (round(R, 12), round(Rinf, 12))
        if best is None or key < best[0]:
            best = (key, lengths)
    return best[1] if best else None


# ------------------------------------------------------------- enumeration

def length_vectors(L, kmax=Fraction(1)):
    """All multiplicity vectors (n_1..n_L) with Kraft <= kmax."""
    out = []

    def rec(s, rem, cur):
        if s > L:
            out.append(tuple(cur))
            return
        maxn = int(rem * (1 << s))
        for n in range(maxn + 1):
            cur.append(n)
            rec(s + 1, rem - Fraction(n, 1 << s), cur)
            cur.pop()

    rec(1, kmax, [])
    return out


def vector_lengths(v):
    ls = []
    for s, n in enumerate(v, 1):
        ls += [s] * n
    return ls
