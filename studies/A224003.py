"""Exact certificate for the empirical formula in https://oeis.org/A224003.
Hardin counts five-row arrays with entries in {0,1,2}. Each row and each
down-right diagonal weakly increases. Each up-right diagonal is unimodal.

Each edge appends one column. The two masks record whether each unfinished
diagonal has ever fallen. Rejecting every later rise enforces unimodality.
The columns only increase componentwise. A cycle would have to repeat one
column, and after five repetitions the mask no longer depends on its initial
value. Thus deletion of self-loops leaves a DAG. Each continuation series
H_s satisfies H_s = 1 + x sum H_t over its allowed successors. The function
solve clears its denominator using exponent 1 + sum_i(2 - column[i]).
When a self-loop is present, every other transition changes the column
and strictly decreases that exponent. The resulting polynomial identity
proves the asserted numerator for all widths. The final eleven evaluations
past the numerator's degree identify the eventual polynomial exactly, and
the exceptional widths down to seven are checked separately.

A second verification counts paths through width 66. Each strict column
change increases its sum, so at most eleven constant runs occur. Capping
their lengths at five preserves every window of up to five consecutive
columns and hence all diagonal tests. Every capped word of length L and k
saturated runs contributes x^L/(1-x)^k. The cleared numerator therefore
has degree at most 66. Both verification methods use exact integers.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import comb


# OEIS conjectures, with the first term at width 1. The column direction
# downward means starting at the top-left and walking down and to the right.
# Each polynomial for the eventual count is given as integers over a common
# denominator. Its advertised starting width is part of the claim.
CASES = (('A224003', 5, 3, 'increasing', [243, 1331, -12007, 30066, -30054, -549, 25985, -14349, -12093, 21780, -16227, 8401, -2928, 349, 116, -15, -7], 7, 604800, [-1351728000, -1770661440, 829113192, 202926780, 35953610, 3689385, 399651, 32370, 2340, 105, 7]),)


@lru_cache(None)
def one_minus_x(power):
    return tuple((-1)**k * comb(power, k) for k in range(power + 1))


def add_product(result, left, right, offset):
    size = len(left) + len(right) - 1 + offset
    result.extend([0] * max(0, size - len(result)))
    for i, a in enumerate(left, offset):
        for j, b in enumerate(right):
            result[i+j] += a*b


def trim(p):
    while p and p[-1] == 0:
        p.pop()
    return tuple(p)


def solve(height, colors, downward):
    """Solve the continuation equations by eliminating their self-loops."""
    mask = (1 << height) - 1
    origin = ((0,) * height, 0, 0)
    edge_total = 0
    loop_total = 0

    @lru_cache(None)
    def column_pairs(column):
        # The possible next columns are exactly those preserving every row.
        pairs = []
        for nxt in product(*(range(v, colors) for v in column)):
            down_rise = down_fall = up_rise = up_fall = 0
            for i in range(1, height):
                old, new = column[i-1], nxt[i]
                down_rise |= (old < new) << i
                down_fall |= (old > new) << i
                old, new = column[i], nxt[i-1]
                up_rise |= (old < new) << (i-1)
                up_fall |= (old > new) << (i-1)
            if downward == "increasing" and down_fall:
                continue
            pairs.append((nxt, down_rise, down_fall, up_rise, up_fall))
        return pairs

    @lru_cache(None)
    def successors(state):
        column, down, up = state
        shifted_down, shifted_up = (down << 1) & mask, up >> 1
        result = []
        for nxt, dr, df, ur, uf in column_pairs(column):
            if dr & shifted_down or ur & shifted_up:
                continue
            result.append((nxt, shifted_down | df, shifted_up | uf))
        return result

    def exponent(state):
        return 1 + sum(colors - 1 - v for v in state[0])

    @lru_cache(None)
    def numerator(state):
        nonlocal edge_total, loop_total
        next_states = successors(state)
        loop = state in next_states
        edge_total += len(next_states)
        loop_total += int(loop)
        power = exponent(state) - int(loop)
        p = list(one_minus_x(power))
        for t in next_states:
            if t == state:
                continue
            extra = power - exponent(t)
            assert extra >= 0
            add_product(p, one_minus_x(extra), numerator(t), 1)
        return trim(p)

    full = list(numerator(origin))
    degree = exponent(origin)
    # Remove the unique empty array, then divide by x to index from width 1.
    add_product(full, [-1], one_minus_x(degree), 0)
    assert full[0] == 0
    shifted_numerator = trim(full[1:])

    # Second computation: compute ordinary path counts without using any
    # polynomial operations, and verify the numerator through a proven bound.
    # Each constant-column run can be capped at height. See Proof.md.
    bound = degree * (height + 1)
    counts = [1]
    population = {origin: 1}
    for _ in range(bound):
        after = Counter()
        for state, count in population.items():
            for t in successors(state):
                after[t] += count
        counts.append(sum(after.values()))
        population = after
    independently_counted = []
    for j in range(1, bound+1):
        independently_counted.append(sum(
            coeff * counts[j-k] for k, coeff in enumerate(one_minus_x(degree))
            if j-k >= 1))
    assert trim(independently_counted) == shifted_numerator
    return (shifted_numerator, counts, numerator.cache_info().currsize,
            edge_total, loop_total)


def literal_count(height, colors, downward, width):
    """Build matrices row by row; read every maximal diagonal independently."""
    rows = list(combinations_with_replacement(range(colors), width))

    def unimodal(values):
        return any(all(a <= b for a, b in zip(values[:i], values[1:i+1]))
                   and all(a >= b for a, b in zip(values[i:], values[i+1:]))
                   for i in range(len(values)))

    def valid(matrix):
        for step in [-1, 1]:
            for intercept in range(-height, width+height):
                seq = [matrix[i][intercept + step*i] for i in range(height)
                       if 0 <= intercept + step*i < width]
                if len(seq) < 2:
                    continue
                if step == 1 and downward == "increasing":
                    if any(a > b for a, b in zip(seq, seq[1:])):
                        return False
                elif not unimodal(seq):
                    return False
        return True

    return sum(valid(matrix) for matrix in product(rows, repeat=height))


def coefficient(p, degree, width):
    return sum(v*comb(width-1-i+degree-1, degree-1)
               for i, v in enumerate(p) if width-1 >= i)


def main():
    for name, h, q, downward, conjecture, start, den, eventual in CASES:
        p, counts, states, edges, loops = solve(h, q, downward)
        assert p == tuple(conjecture), (name, p)
        d = 1 + h*(q-1)
        # For width >= len(p) each coefficient is polynomial in width
        # of degree <= d-1. Check d such values and the earlier edge cases.
        for n in range(start, max(start, len(p)) + d):
            assert den*coefficient(p, d, n) == sum(
                v*n**i for i, v in enumerate(eventual)), (name, n)
        for n in range(1, 4):
            assert counts[n] == literal_count(h, q, downward, n)
        print(f"{name}: {states} states, {edges} edges, {loops} self-loops")
        print(f"  numerator of sum a(n+1)x^n over (1-x)^{d}: {list(p)}")
        print(f"  first five positive widths: {counts[1:6]}")
        print(f"  eventual polynomial verified from width {start}")


if __name__ == "__main__":
    main()
