"""Generate Noperts/Triakis/FD/CornerData.lean on stdout (NumPy and SciPy).

Search for a positive linear dependence between products of the inequalities
in CornerForms.lean. The LP only selects columns. Recover the coefficients
over the rationals, then leave the independent check to Lean.
"""

from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import lcm, prod

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix


class Poly(dict):
    """Integer polynomial keyed by sorted tuples of variable indices."""

    def __add__(self, other):
        if isinstance(other, int):
            other = Poly({(): other})
        result = self.copy()
        for key, value in other.items():
            result[key] = result.get(key, 0) + value
        return Poly({k: v for k, v in result.items() if v})

    __radd__ = __add__

    def __neg__(self):
        return self * -1

    def __sub__(self, other):
        return self + -other

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if isinstance(other, int):
            other = Poly({(): other})
        result = {}
        for i, x in self.items():
            for j, y in other.items():
                key = tuple(sorted(i + j))
                result[key] = result.get(key, 0) + x * y
        return Poly({k: v for k, v in result.items() if v})

    __rmul__ = __mul__


s, t, a, b, c = [Poly({(i,): 1}) for i in range(5)]
D = 1 + 2*a*a + 2*b*b + c*c
flip = 2*s*s + t*t - 4*(b*t - c*s)


def dx(d, z, ell):
    return (d * (-2*a*a - c*c - s*(c + 2*a*b))
            + z * (a + b*c + s*(b - a*c))
            + ell * (-c + 2*a*b + s*(2*b*b + c*c)))


def dy(d, z, ell):
    return (d * (-2*a + 2*b*c - t*(c + 2*a*b))
            + z * (-2*a*a - 2*b*b + t*(b - a*c))
            + ell * (2*b + 2*a*c + t*(2*b*b + c*c)))


def contact(x, y, d, z, ell, slack=0):
    return x, y, x*dx(d, z, ell) + y*dy(d, z, ell) - D*slack


def gaps(high):
    left = [contact(-31, 9, -20, -20, 0), contact(-31, 9, -11, 11, 0)]
    if high:
        x, y = -9 - 20*t, 11 + 20*s
        left.extend([contact(x, y, -11, 11, 0), contact(x, y, 0, 20, -20),
                     contact(x, y, 0, 20, 20, 20*(11*t - 9*s))])
    else:
        x, y = -9 + 20*t, 11 - 20*s
        left.extend([contact(x, y, -11, 11, 0), contact(x, y, 0, 20, -20, 20*(9*s - 11*t)),
                     contact(x, y, 0, 20, 20), contact(-t, s, 0, 20, -20),
                     contact(-t, s, 0, 20, 20)])
    x, y = 9 + 20*t, 11 - 20*s
    right = [contact(31, 9, 20, -20, 0), contact(31, 9, 11, 11, 0),
             contact(x, y, 11, 11, 0), contact(x, y, 0, 20, -20),
             contact(x, y, 0, 20, 20, 20*(9*s + 11*t))]
    bottom = [dy(20, -20, 0), dy(-20, -20, 0)]
    for (lx, ly, le), (rx, ry, re), z in product(left, right, bottom):
        yield rx*(ly*z - le) - lx*(ry*z - re)


def indices(count, degree):
    for n in range(degree + 1):
        yield from combinations_with_replacement(range(count), n)


# Factor indices must agree with the concatenated lists in CornerForms.
FLIP = 11
GAPS = 12


def candidates(bounds, constraints, degree):
    for key in indices(len(bounds), degree):
        p = prod((bounds[i] for i in key), start=Poly({(): 1}))
        yield key, p
        if len(key) + 2 <= degree:
            yield key + (FLIP,), p * flip
        if len(key) <= 1:
            for i, gap in enumerate(constraints):
                if max(map(len, gap)) + len(key) <= degree:
                    yield key + (GAPS + i,), p * gap


def strict(key):
    return len(key) == 1 and key[0] >= GAPS


def recover(columns, selected):
    """Eliminate the selected polynomials, tracking each linear combination."""
    pivots = {}
    for i in selected:
        row = {k: Fraction(v) for k, v in columns[i][1].items()}
        coeffs = {i: Fraction(1)}
        while row:
            j = min(row)
            if j not in pivots:
                pivots[j] = row, coeffs
                break
            basis, weights = pivots[j]
            scale = row[j] / basis[j]
            for target, source in [(row, basis), (coeffs, weights)]:
                for k, v in source.items():
                    target[k] = target.get(k, 0) - scale * v
                    if not target[k]:
                        del target[k]
        else:
            if all(q > 0 for q in coeffs.values()) and any(strict(columns[k][0]) for k in coeffs):
                den = lcm(*(q.denominator for q in coeffs.values()))
                return [(columns[k][0], int(coeffs[k] * den)) for k in sorted(coeffs)]
    raise ValueError("No exact positive dependence in LP support")


def solve(high, sa, sb, sc, extra):
    bounds = [s if high else t, (11*t - 9*s) if high else (9*s - 11*t),
              sa*a, sb*b, sc*c, 1-4*s, 1-4*t, 1-4*sa*a, 1-4*sb*b, 1-4*sc*c]
    if extra:
        bounds.append(extra * (22*b - 9*sc*c))
    degree = 5 if extra == 1 else 4
    columns = list(candidates(bounds, list(gaps(high)), degree))
    rows = {k: i for i, k in enumerate(indices(5, degree))}
    matrix = np.zeros((len(rows) + 1, len(columns)))
    costs = np.empty(len(columns))
    for i, (key, p) in enumerate(columns):
        # Scale the variables to half the box width and normalize columns.
        costs[i] = sum(abs(v) * 0.125**len(k) for k, v in p.items())
        for k, v in p.items():
            matrix[rows[k], i] = v * 0.125**len(k)
        # The final row forces a strictly positive term without multipliers.
        if strict(key):
            matrix[-1, i] = costs[i]
            costs[i] *= 0.1
    result = linprog(np.ones(len(columns)), A_eq=csc_matrix(matrix / costs),
                     b_eq=[0] * len(rows) + [1], options={"primal_feasibility_tolerance": 1e-9})
    if not result.success:
        raise ValueError(result.message)
    return recover(columns, np.flatnonzero(result.x > 1e-9))


def generate():
    out = """module

public import Noperts.Triakis.FD.CornerForms

public section

/-!
# The 18 corner identities

Generated by `scripts/corner_identities.py`. Each pair in the list gives a natural
coefficient and indices into `factors ++ gaps`. The first two fields specify the
strictly positive term by its index in `gaps` and its coefficient.
-/

namespace Noperts.Triakis.FD.Corner
open Identity

set_option maxRecDepth 4096

"""
    table = {}
    for high, sa, sb, sc in product([False, True], [1, -1], [1, -1], [1, -1]):
        key = (high, sa > 0, sb > 0, sc > 0)
        split = high and sb == 1 and sa != sc
        for extra in ([1, -1] if split else [0]):
            cert = solve(high, sa, sb, sc, extra)
            first = next(i for i, (indices, _) in enumerate(cert) if strict(indices))
            (gap,), weight = cert.pop(first)
            terms = ",\n    ".join(f"({q}, {list(ks)})" for ks, q in cert)
            name = ("high" if high else "low") + "".join("P" if p else "N" for p in key[1:])
            name += {0: "", 1: "Outer", -1: "Inner"}[extra]
            args = " ".join(str(p).lower() for p in key)
            ext = str(extra > 0).lower() if split else "extra"
            binder = "" if split else " (extra : Bool)"
            proof = "decide +kernel" if split else "cases extra <;> decide +kernel"
            out += f"""private theorem {name}{binder} :
    ∃ cert : Cert, cert.check (factors {args} {ext}) (gaps {str(high).lower()}) = true := by
  refine ⟨⟨{gap - GAPS}, {weight}, [
    {terms}]⟩, ?_⟩
  {proof}

"""
            for e in ([extra > 0] if split else [False, True]):
                table[key + (e,)] = name if split else name + " " + str(e).lower()

    out += """theorem certificates (high pa pb pc extra : Bool) :
    ∃ cert : Cert, cert.check (factors high pa pb pc extra) (gaps high) = true := by
  cases high <;> cases pa <;> cases pb <;> cases pc <;> cases extra
"""
    for key in product([False, True], repeat=5):
        out += "  · exact " + table[key] + "\n"
    return out + "\nend Noperts.Triakis.FD.Corner\n"


if __name__ == "__main__":
    print(generate(), end="")
