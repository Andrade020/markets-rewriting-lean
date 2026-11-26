"""Replication script for the numerical claims of the paper
"When Does the Order of Trades Matter? Confluence, Critical Pairs, and Decentralized
Exchange" (draft v5, 2026-11-17). Numbers below refer to that draft.

Requirements: Python >= 3.8, standard library only (tested with Python 3.10.11).

Usage:
    python swap_dynamics.py examples    # Section 3.2 example, Remarks 10 and 11, the
                                        # strong-core example and the 4-cycle example
    python swap_dynamics.py thm9        # Theorem 9 / Remark 10 counts (n = 3, 4); ~1 min
    python swap_dynamics.py thm16 [--n6]# Theorem 16 and footnote counts (n = 4, 5[, 6])
    python swap_dynamics.py all [--n6]  # everything; writes results.md
The enumerations are checks on the proofs, not substitutes for them.

Representation. Agents and objects are 0..n-1. A preference of agent i is a rank vector
r[i][o] (0 = best). An allocation is a tuple a with a[i] = object held by agent i.

Method.
* Dynamics: `normal_forms` explores every allocation reachable from the endowment by
  helping swaps (depth-first search) and returns the swap-stable ones; the dynamics is
  order-independent from omega iff exactly one is returned (Proposition 6).
* Obstruction: `has_obstruction` checks Definition 7 over all ordered triples of agents
  and objects (the O(n^6) test of Theorem 9).
* TTC: `ttc` runs top trading cycles; `ttc_cycles` counts its cycles c(omega).
* Lengths: `maximal_lengths` returns the set of lengths of all maximal swap sequences.
* Symmetry reduction (Theorem 16 check): `obstruction_free_profiles(n)` enumerates profiles
  with agent 0 holding the identity ranking and the other agents forming a multiset of
  rankings (nondecreasing index order), pruning as soon as an obstruction appears among the
  agents chosen so far. Fixing agent 0's ranking is a relabeling of objects, applied to all
  agents and to the endowment, which preserves both the obstruction and the dynamics.
  Treating the other agents as a multiset is valid because permuting agents together with
  their endowments does not change the dynamics, and every endowment is then enumerated.
"""
import itertools
import sys
from collections import deque


def rank_from_order(order):
    r = [0] * len(order)
    for k, o in enumerate(order):
        r[o] = k
    return tuple(r)


def successors(pr, a):
    n = len(a)
    out = []
    for i in range(n):
        for j in range(i + 1, n):
            if pr[i][a[j]] < pr[i][a[i]] and pr[j][a[i]] < pr[j][a[j]]:
                b = list(a)
                b[i], b[j] = b[j], b[i]
                out.append(tuple(b))
    return out


def normal_forms(pr, omega):
    """Set of swap-stable allocations reachable from omega by helping swaps."""
    seen, stack, nfs = {omega}, [omega], set()
    while stack:
        a = stack.pop()
        succ = successors(pr, a)
        if not succ:
            nfs.add(a)
        for b in succ:
            if b not in seen:
                seen.add(b)
                stack.append(b)
    return nfs


def has_obstruction(pr, objects=None):
    """Triangle obstruction (Definition 7): i: b > c > a; j: a > b, a > c; k: a > c."""
    n = len(pr)
    objs = range(len(pr[0])) if objects is None else objects
    for i, j, k in itertools.permutations(range(n), 3):
        for a, b, c in itertools.permutations(objs, 3):
            if (pr[i][b] < pr[i][c] < pr[i][a] and pr[j][a] < pr[j][b]
                    and pr[j][a] < pr[j][c] and pr[k][a] < pr[k][c]):
                return True
    return False


def ttc(pr, omega):
    n = len(omega)
    holder = {omega[i]: i for i in range(n)}
    left, res = set(range(n)), {}
    while left:
        objs = {omega[i] for i in left}
        point = {i: holder[min(objs, key=lambda o: pr[i][o])] for i in left}
        i = next(iter(left))
        path = []
        while i not in path:
            path.append(i)
            i = point[i]
        cyc = path[path.index(i):]
        for x in cyc:
            res[x] = omega[point[x]]
        left -= set(cyc)
    return tuple(res[i] for i in range(n))


def ttc_cycles(pr, omega):
    n = len(omega)
    holder = {omega[i]: i for i in range(n)}
    left, count = set(range(n)), 0
    while left:
        objs = {omega[i] for i in left}
        point = {i: holder[min(objs, key=lambda o: pr[i][o])] for i in left}
        i = next(iter(left))
        path = []
        while i not in path:
            path.append(i)
            i = point[i]
        left -= set(path[path.index(i):])
        count += 1
    return count


def maximal_lengths(pr, omega):
    memo = {}

    def go(a):
        if a in memo:
            return memo[a]
        s = successors(pr, a)
        r = {0} if not s else set().union(*({l + 1 for l in go(b)} for b in s))
        memo[a] = r
        return r
    return go(omega)


def counts(n):
    orders = [rank_from_order(p) for p in itertools.permutations(range(n))]
    ends = list(itertools.permutations(range(n)))
    omega = tuple(range(n))
    tot = conf_fixed = free = robust = 0
    for prof in itertools.product(orders, repeat=n):
        tot += 1
        if len(normal_forms(prof, omega)) == 1:
            conf_fixed += 1
        f = not has_obstruction(prof)
        r = all(len(normal_forms(prof, e)) == 1 for e in ends)
        free += f
        robust += r
        assert not f or r, "sufficiency of Theorem 9 fails"  # never triggers
    return tot, conf_fixed, free, robust


def obstruction_free_profiles(n):
    """All obstruction-free profiles up to relabeling: agent 0 has the identity order,
    the other agents form a multiset (backtracking with pruning)."""
    ranks = [rank_from_order(p) for p in itertools.permutations(range(n))]
    out = []

    def bad_with_last(cur):
        m, new = len(cur), len(cur) - 1
        for trip in itertools.permutations(range(m), 3):
            if new not in trip:
                continue
            i, j, k = trip
            for a, b, c in itertools.permutations(range(n), 3):
                if (cur[i][b] < cur[i][c] < cur[i][a] and cur[j][a] < cur[j][b]
                        and cur[j][a] < cur[j][c] and cur[k][a] < cur[k][c]):
                    return True
        return False

    def rec(cur, start):
        if len(cur) == n:
            out.append(list(cur))
            return
        for idx in range(start, len(ranks)):
            cur.append(ranks[idx])
            if not bad_with_last(cur):
                rec(cur, idx)
            cur.pop()
    rec([ranks[0]], 0)
    return out


def check_core(n):
    profs = obstruction_free_profiles(n)
    for pr in profs:
        for om in itertools.permutations(range(n)):
            nf = normal_forms(pr, om)
            assert nf == {ttc(pr, om)}, (pr, om)
            assert maximal_lengths(pr, om) == {n - ttc_cycles(pr, om)}, (pr, om)
    return len(profs)


def letters(s):
    return rank_from_order(['abcd'.index(ch) for ch in s])


def run_examples(out):
    pr = [rank_from_order(p) for p in [(1, 2, 0), (0, 2, 1), (0, 1, 2)]]
    out.append(('Section 3.2 example: normal forms (x=0,y=1,z=2)',
                 sorted(normal_forms(pr, (0, 1, 2)))))
    pr = [rank_from_order(p) for p in [(0, 1, 2), (0, 1, 2), (1, 2, 0)]]
    out.append(('Remark 11 (single-peaked): normal forms', sorted(normal_forms(pr, (1, 2, 0)))))
    pr = [letters(s) for s in ['abcd', 'bacd', 'cabd', 'dacb']]
    outs = {frozenset(normal_forms(pr, e)) for e in itertools.permutations(range(4))}
    out.append(('Remark 10: obstruction present', has_obstruction(pr)))
    out.append(('Remark 10: outcomes over all 24 endowments', [sorted(x) for x in outs]))
    sub = [{o: pr[i][o] for o in (0, 1, 2)} for i in (0, 2, 3)]
    out.append(('Remark 10: sub-market {1,3,4} holding c,a,b', sorted(normal_forms(sub, (2, 0, 1)))))
    # Section 3.5: core vs strong core example
    pr = [rank_from_order(p) for p in [(0, 1, 2), (0, 1, 2), (2, 0, 1)]]
    om = (1, 2, 0)
    out.append(('Sec. 3.5 core example: obstruction, TTC, normal forms',
                (has_obstruction(pr), ttc(pr, om), sorted(normal_forms(pr, om)))))
    # Section 3.5: four-agent single cycle example
    pr = [letters(s) for s in ['abcd', 'bacd', 'cabd', 'dabc']]
    om = (1, 3, 0, 2)
    out.append(('Sec. 3.5 4-cycle example: obstruction, TTC cycles, outcome, lengths',
                (has_obstruction(pr), ttc_cycles(pr, om), sorted(normal_forms(pr, om)),
                 sorted(maximal_lengths(pr, om)))))


def run_thm9(out):
    for n in (3, 4):
        tot, cf, free, rob = counts(n)
        out.append((f'Theorem 9 / Remark 10, n={n}: profiles; order-independent at a fixed '
                    f'endowment; obstruction-free; order-independent from every endowment',
                    (tot, cf, free, rob)))


def run_thm16(out, n6):
    for n in ((4, 5, 6) if n6 else (4, 5)):
        k = check_core(n)
        out.append((f'Theorem 16, n={n}: obstruction-free profiles up to relabeling (all '
                    f'endowments end at TTC after n - c swaps along every trajectory)', k))


if __name__ == '__main__':
    mode = sys.argv[1] if len(sys.argv) > 1 else 'all'
    n6 = '--n6' in sys.argv
    out = []
    if mode in ('examples', 'all'):
        run_examples(out)
    if mode in ('thm9', 'all'):
        run_thm9(out)
    if mode in ('thm16', 'all'):
        run_thm16(out, n6)
    for k, v in out:
        print(f'{k}: {v}')
    if mode == 'all':
        with open('results.md', 'w', encoding='utf-8') as f:
            f.write('| check | result |\n|---|---|\n')
            for k, v in out:
                f.write(f'| {k} | {v} |\n')
        print('wrote results.md')
