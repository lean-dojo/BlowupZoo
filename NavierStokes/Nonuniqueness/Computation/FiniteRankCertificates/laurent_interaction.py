"""The Laurent interaction program of the stored even fields: exact mirror and module writer.

The Lean program `evenKernel` (Profile/FiniteRank/Laurent, EvenInteraction/Kernel) computes, at each
of the 607 nodes `beta_a`, the cosine parts of the ten transported values of the 19 fields as
rounded Laurent series in `theta`, their 33 field-Gram series, and 78 moment pairings. The mirror
reproduces every integer of that program exactly (Python integers, products of byte-packed rows),
so that the row bounds it writes are the program values rounded up to 30 significant bits.

Functions used by generate-even-interaction.py:
  write_words_probe(path)     a Lean file printing the 4848 words of trigTableLiteral606;
  derive_terms()              the 78 node terms (sympy), checked by the node identity;
  write_term_modules(out)     Laurent/NodeIdentity.lean and Laurent/RowProgram.lean;
  compute_rows(words, procs)  exact row values, part and first-stage magnitudes of all rows;
  write_row_modules(out, ...) EvenInteraction/RowBounds.lean, Rows00..50, KernelLam*.
"""
import json
import math
import os
import textwrap
from fractions import Fraction
from math import comb
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "..", "FiniteRank", "Data", "Even")
N, P, M, L, T, TP = 606, 612, 300, 150, 300, 604
QP = 2 * TP + 1
D, R1, R2, QLAM, PSCALE, R0 = 36, 46, 68, 56, 40, 100
NFIELDS = 19
HEADER = """/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

"""
NS = "NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction"
MOD = "NavierStokes.Nonuniqueness.Profile.FiniteRank"

# ------------------------------------------------------------------ data


def theorem_doc(text):
    """Wrap a declaration docstring without splitting inline code."""
    parts = text.split('`')
    for i in range(1, len(parts), 2):
        parts[i] = parts[i].replace(' ', '\u00a0')
    text = '`'.join(parts)
    return textwrap.fill(f'/-- {text} -/', 100, break_long_words=False,
                         break_on_hyphens=False).replace('\u00a0', ' ') + '\n'


def load_field(j):
    """The radial, polar (stencil of the radial rows) and swirl data rows on the grid 2^D."""
    d = json.load(open(os.path.join(DATA, f"j{j:02d}.json")))
    pr = d["precision"]
    u1 = [[int(d["u1"][L * m + l]) << (D - pr["u1"]) for l in range(L)] for m in range(M)]
    u3 = [[int(d["u3"][L * m + l]) << (D - pr["u3"]) for l in range(L)] for m in range(M)]
    r = lambda k, l: u1[k][l] if 0 <= k < M else 0
    pol = [[-(6 * r(m, l) + ((2 * m + 1) * r(m - 1, l) if m >= 1 else 0) - (2 * m + 3) * r(m + 1, l))
            for l in range(L)] for m in range(M + 1)]
    return [u1, pol, u3]


def conv_num(l, k):
    """conversionNumerator 150 l k."""
    n = l + 1
    if k > n:
        return 0
    return (1 if k == 0 else 2) * comb(2 * (n + k), n + k) * comb(2 * (n - k), n - k) * 2 ** (4 * L - 4 * n)


def cos_num(kappa, l, f):
    """cosNumer 150 kappa l f."""
    if kappa == 0:
        return conv_num(l, f // 2) if f % 2 == 0 else 0
    if kappa in (1, 2):
        return sum(4 * j * conv_num(l, j) for j in range(L + 1) if f // 2 < j) if f % 2 == 1 else 0
    if kappa == 3:
        return f * f * conv_num(l, f // 2) if f % 2 == 0 else 0
    if kappa == 4:
        return 2 * l + 1 if f == 2 * l + 1 else 0
    t = f // 2
    return (1 if t == 0 else (2 if t <= l else 0)) if f % 2 == 0 else 0


def lam_rows():
    """laurentCoeffInt 150 300 56 kappa l i for the six kinds."""
    rows = {}
    for kappa in range(6):
        rows[kappa] = []
        for l in range(L):
            den = 2 ** (4 * L) if kappa < 4 else 1
            ks = 4 * (2 * l + 2) * (2 * l + 3) if kappa in (2, 3) else 1
            r = []
            for i in range(2 * T + 1):
                f = abs(i - T)
                num = 2 ** QLAM * cos_num(kappa, l, f) * (2 if f == 0 else 1)
                dd = 2 * den * ks
                v = (2 * num + dd) // (2 * dd)
                r.append(-v if kappa == 1 else v)
            rows[kappa].append(r)
    return rows


# groups: (array, beta derivative, kinds of the blocks); parts v -> (group, block)
GROUPS = {0: (0, False, [0, 1]), 1: (1, False, [2, 3]), 2: (2, False, [5, 4]),
          3: (0, True, [0]), 4: (1, True, [2]), 5: (2, True, [5])}
PARTS = {0: (0, 0), 1: (1, 0), 3: (3, 0), 4: (4, 0), 5: (5, 0), 6: (0, 1), 7: (1, 1), 8: (2, 1),
         9: (2, 0), 2: (2, 0)}

# ------------------------------------------------------------------ packed integer arithmetic

_ONES = {}


def _ones(k, n):
    if (k, n) not in _ONES:
        _ONES[(k, n)] = int.from_bytes((b"\x01" + b"\x00" * (k // 8 - 1)) * n, "little")
    return _ONES[(k, n)]


def pack(xs, k):
    """sum x_i 2^(k i) for |x_i| < 2^(k-1)."""
    h = 1 << (k - 1)
    return int.from_bytes(b"".join((x + h).to_bytes(k // 8, "little") for x in xs), "little") - h * _ones(k, len(xs))


def unpack(v, k, n):
    """The n balanced digits of v in base 2^k."""
    h = 1 << (k - 1)
    w = v + h * _ones(k, n)
    assert 0 <= w < 1 << (k * n), "unpack overflow"
    b = w.to_bytes(k // 8 * n, "little")
    return [int.from_bytes(b[i * k // 8:(i + 1) * k // 8], "little") - h for i in range(n)]


def moment_row(r0, q):
    """laurentMoment r0 q r for r < 2q - 1."""
    out = []
    for r in range(2 * q - 1):
        if r + 1 == q or (r + 1 + q) % 2 == 1:
            out.append(0)
        else:
            dd = q - 1 - r if r + 1 < q else r + 1 - q
            out.append(2 ** r0 // (dd * dd - 1))
    return out


# ------------------------------------------------------------------ the node terms


def derive_terms():
    """The 78 terms of the node value: cos^2 beta times sum c sin^e0 cos^e1 cos^e2 (a a)(b b)."""
    import sympy as sp
    t0, t1, t2, s = sp.symbols("t0 t1 t2 s")
    a = {k: sp.Symbol(f"a{k}") for k in range(10)}
    b = {k: sp.Symbol(f"b{k}") for k in range(10)}
    sig = {0: 0, 1: 1, 2: 1, 3: 0, 4: 1, 5: 1, 6: 1, 7: 0, 8: 0, 9: 0}
    part = lambda k: 9 if k == 2 else k
    ua = {k: s ** sig[k] * a[part(k)] for k in range(10)}
    ub = {k: s ** sig[k] * b[part(k)] for k in range(10)}
    A = [ua[0], ua[1], ua[2], ua[9]]
    W = [[t0 * t1 * (t1 * ub[3] - t0 * ub[0]), t1 * (ub[6] - ub[1]), -(t1 * ub[2]), 0],
         [t0 * t1 * (t1 * ub[4] - t0 * ub[1]), t1 * (ub[7] + ub[0]), -(t1 * t2 * ub[9]), 0],
         [t0 * t1 * (t1 * ub[5] - t0 * ub[2]), t1 * ub[8], t1 * ub[0], t1 * t2 * ub[1]]]
    lhs = sp.expand(sum(sum(A[v] * W[c][v] for v in range(4)) ** 2 for c in range(3)))
    red = sp.expand(sp.Poly(lhs, s).rem(sp.Poly(s ** 2 - 1 + t2 ** 2, s)).as_expr())
    assert not red.has(s)
    q = sp.expand(sp.cancel(red / t1 ** 2))
    terms = {}
    for mono, cf in sp.Poly(q, t0, t1, t2, *[a[k] for k in range(10)], *[b[k] for k in range(10)]).terms():
        e0, e1, e2 = mono[0], mono[1], mono[2]
        av = [k for k in range(10) for _ in range(mono[3 + k])]
        bv = [k for k in range(10) for _ in range(mono[13 + k])]
        assert len(av) == 2 and len(bv) == 2
        key = (tuple(sorted(av)), tuple(sorted(bv)), e0, e1, e2)
        terms[key] = terms.get(key, 0) + int(cf)
    return [[list(S), list(Tt), e0, e1, e2, cf] for (S, Tt, e0, e1, e2), cf in sorted(terms.items()) if cf]


def _node_quotient(terms):
    """The quotient Q with LHS - t1^2 RHS = Q (s^2 - 1 + t2^2), in Lean syntax."""
    import re
    import sympy as sp
    t0, t1, t2, s = sp.symbols("t0 t1 t2 s")
    a = {k: sp.Symbol(f"a{k}") for k in range(10)}
    b = {k: sp.Symbol(f"b{k}") for k in range(10)}
    sig = {0: 0, 1: 1, 2: 1, 3: 0, 4: 1, 5: 1, 6: 1, 7: 0, 8: 0, 9: 0}
    part = lambda k: 9 if k == 2 else k
    ua = {k: s ** sig[k] * a[part(k)] for k in range(10)}
    ub = {k: s ** sig[k] * b[part(k)] for k in range(10)}
    A = [ua[0], ua[1], ua[2], ua[9]]
    W = [[t0 * t1 * (t1 * ub[3] - t0 * ub[0]), t1 * (ub[6] - ub[1]), -(t1 * ub[2]), 0],
         [t0 * t1 * (t1 * ub[4] - t0 * ub[1]), t1 * (ub[7] + ub[0]), -(t1 * t2 * ub[9]), 0],
         [t0 * t1 * (t1 * ub[5] - t0 * ub[2]), t1 * ub[8], t1 * ub[0], t1 * t2 * ub[1]]]
    lhs = sum(sum(A[v] * W[c][v] for v in range(4)) ** 2 for c in range(3))
    rhs = t1 ** 2 * sum(cf * t0 ** e0 * t1 ** e1 * t2 ** e2 * a[S[0]] * a[S[1]] * b[Tt[0]] * b[Tt[1]]
                        for S, Tt, e0, e1, e2, cf in terms)
    qq, rr = sp.div(sp.Poly(sp.expand(lhs - rhs), s), sp.Poly(s ** 2 - 1 + t2 ** 2, s))
    assert sp.expand(rr.as_expr()) == 0
    txt = sp.sstr(sp.expand(qq.as_expr()), order="lex").replace("**", "^")
    txt = re.sub(r"\ba(\d)\b", r"(a \1)", txt)
    return re.sub(r"\bb(\d)\b", r"(b \1)", txt)


def _wrap(items, first="  [", sep=", ", last="]", width=100):
    lines, cur = [], first
    for i, it in enumerate(items):
        piece = it + (sep if i + 1 < len(items) else last)
        if len(cur) + len(piece.rstrip()) > width:
            lines.append(cur.rstrip())
            cur = "    "
        cur += piece
    lines.append(cur.rstrip())
    return "\n".join(lines)


def write_term_modules(out_laurent, terms):
    """NodeIdentity.lean and the explicit row value of RowProgram.lean from the term list."""
    import re
    termlist = _wrap([f"⟨{cf}, {e0}, {e1}, {e2}, {S[0]}, {S[1]}, {Tt[0]}, {Tt[1]}⟩"
                      for S, Tt, e0, e1, e2, cf in terms])
    q = _node_quotient(terms).replace(" + ", "+").replace(" - ", "-")
    parts, sign = [], "+"
    for tok in re.findall(r"[+-]|[^+-]+", q):
        if tok in "+-":
            sign = tok
        else:
            parts.append((sign, tok.replace("*", " * ").replace("^", " ^ ")))
    qlines, cur = [], "    ("
    for k, (sg, body) in enumerate(parts):
        piece = (("-" if sg == "-" else "") + body) if k == 0 else f" {sg} {body}"
        if len(cur) + len(piece) > 98:
            qlines.append(cur.rstrip())
            cur = "      " + piece.lstrip()
        else:
            cur += piece
    qlines.append(cur + ") * hs")
    path = os.path.join(out_laurent, "NodeIdentity.lean")
    text = open(path).read()
    a0 = text.index("def gramTerms : List GramTerm :=\n") + len("def gramTerms : List GramTerm :=\n")
    a1 = text.index("\n\n/-- The node value in parts: the sum of the terms. -/")
    text = text[:a0] + termlist + text[a1:]
    b0 = text.index("  linear_combination\n") + len("  linear_combination\n")
    b1 = text.index("\n\nend NavierStokes.Nonuniqueness.FiniteRank.Laurent")
    text = text[:b0] + "\n".join(qlines) + text[b1:]
    open(path, "w").write(text)
    items = [f"K.termValue sb cb a {('(' + str(cf) + ')') if cf < 0 else cf} {e0} {e1} {e2} "
             f"{S[0]} {S[1]} {Tt[0]} {Tt[1]}" for S, Tt, e0, e1, e2, cf in terms]
    path = os.path.join(out_laurent, "RowProgram.lean")
    text = open(path).read()
    c0 = text.index("def rowValueOf (sb cb : ℤ) (a : ℕ) : ℤ :=\n") + len("def rowValueOf (sb cb : ℤ) (a : ℕ) : ℤ :=\n")
    # Replace only the expanded term list, preserving the following declaration docstring.
    c1 = text.index("\n\n", c0)
    text = text[:c0] + "  ([" + ",\n    ".join(items) + "] : List ℤ).sum" + text[c1:]
    open(path, "w").write(text)


# ------------------------------------------------------------------ the rows

_W = {}


def _init(words, terms, lam):
    _W["words"] = words
    _W["terms"] = terms
    _W["lam"] = {k: [pack(r, 200) for r in lam[k]] for k in lam}
    _W["fields"] = [load_field(j) for j in range(NFIELDS)]
    _W["rowpack"] = {(j, A): [pack(r, 200) for r in _W["fields"][j][A]]
                     for j in range(NFIELDS) for A in range(3)}
    _W["nrow"] = moment_row(R0, QP)


def _beta(a, m, dk):
    w = _W["words"]
    idx = 2 * ((2 * m + 2) * a % (4 * N))
    if dk:
        return (2 * m + 2) * (w[idx] - 2 ** 63)
    return w[idx + 1] - 2 ** 63


def row(a):
    """The exact program values of the row a: cb^2 V, cb, part bits, first-stage bits."""
    smax, cp = 0, {}
    for g, (A, dk, kinds) in GROUPS.items():
        for j in range(NFIELDS):
            rows = _W["rowpack"][(j, A)]
            acc = 0
            for m in range(len(rows)):
                acc += _beta(a, m, dk) * rows[m]
            H = unpack(acc, 200, L)
            smax = max(smax, max(abs(h) for h in H))
            Hp = [h >> R1 for h in H]
            for t, kappa in enumerate(kinds):
                acc = 0
                for l in range(L):
                    if Hp[l]:
                        acc += Hp[l] * _W["lam"][kappa][l]
                cp[(g, t, j)] = [x >> R2 for x in unpack(acc, 200, 2 * T + 1)]
    part = lambda v, j: cp[(PARTS[v][0], PARTS[v][1], j)]
    pbits = {v: max(max(abs(x) for x in part(v, j)) for j in range(NFIELDS)).bit_length()
             for v in (0, 1, 3, 4, 5, 6, 7, 8, 9)}
    G = {}

    def gram(v, vv):
        if (v, vv) not in G:
            acc = sum(pack(part(v, j), 128) * pack(part(vv, j), 128) for j in range(NFIELDS))
            G[(v, vv)] = unpack(acc, 128, 4 * T + 1)
        return G[(v, vv)]
    eta = {}

    def applied(v, vv, e):
        if (v, vv, e) not in eta:
            g = gram(v, vv)
            for _ in range(e):
                g = [(g[i] if i < len(g) else 0) + (g[i - 2] if i >= 2 else 0) for i in range(len(g) + 2)]
            pad = (QP - len(g)) // 2
            eta[(v, vv, e)] = [0] * pad + g + [0] * pad
        return eta[(v, vv, e)]
    w = _W["words"]
    sb = w[2 * (a % (4 * N)) + 1] - 2 ** 63
    cb = w[2 * (a % (4 * N))] - 2 ** 63
    V = 0
    for S, Tt, e0, e1, e2, cf in _W["terms"]:
        gS = gram(*S)
        pad = (QP - len(gS)) // 2
        xi = [0] * pad + gS + [0] * pad
        C = unpack(pack(xi, 256) * pack(applied(Tt[0], Tt[1], e2), 256), 256, 2 * QP - 1)
        nr = _W["nrow"]
        pr = 2 ** R0 * C[QP - 1] - sum(nr[r] * C[2 * QP - 2 - r] for r in range(2 * QP - 1) if nr[r])
        V += cf * 2 ** (62 * (4 - e0 - e1) + (4 - e2)) * sb ** e0 * cb ** e1 * pr
    return a, cb * cb * V, pbits, smax.bit_length()


def compute_rows(words, terms, procs=4):
    lam = lam_rows()
    with Pool(procs, initializer=_init, initargs=(words, terms, lam)) as pool:
        res = pool.map(row, range(N + 1), chunksize=4)
    return sorted(res)


def round_up(x, bits=30):
    if x <= 0:
        return 0, 0
    e = max(x.bit_length() - bits, 0)
    return -((-x) >> e), e


# ------------------------------------------------------------------ constants of the final theorem

ANGULAR_T = [1, 192, 192, 45150, 1, 299, 299]
COEFF_BOUND = 1945122047616800
INTERACTION_POLY = [
    [[0, 1, 1, 3, 10], [0, 0, 1, 3, 7], [1, 4, 13], [1, 4, 8], [1, 5, 9]],
    [[0, 1, 1, 3, 11], [0, 0, 1, 3, 8], [1, 4, 14], [1, 4, 7], [1, 2, 5, 16]],
    [[0, 1, 1, 3, 12], [0, 0, 1, 3, 9], [1, 4, 15], [1, 5, 7], [1, 2, 6, 8]]]


def factor_angular(v):
    if v == 9:
        return 6
    return 2 * (v % 3) if v < 6 else 2 * (v % 3) + 1


def delta(guard, gS):
    """(1/22) max_k pairPolyErr (interactionPoly k) (laurentX) (interactionE evenFactorError)."""
    ef = lambda v: (Fraction(COEFF_BOUND, 2 ** 36) * Fraction(ANGULAR_T[factor_angular(v)], 2 ** 62)
                    + (2 * T + 1) * (L * Fraction(2 ** (gS - 1), 2 ** (63 + D + QLAM))
                                     + Fraction(L * 2 ** 64 * 2 ** R1, 2 ** (62 + D + QLAM))
                                     + Fraction(1, 2 ** PSCALE)))
    gb = lambda v: 2 ** (guard[9 if v == 2 else v] - 1)
    tr = [0, 1, 2, 9]
    X = {0: 1 + Fraction(1, 2 ** 62), 1: 1 + Fraction(1, 2 ** 62), 2: Fraction(1)}
    E = {0: Fraction(1, 2 ** 62), 1: Fraction(1, 2 ** 62), 2: Fraction(1, 2 ** 62)}
    for k in range(4):
        X[3 + k], E[3 + k] = Fraction((2 * T + 1) * gb(tr[k]), 2 ** PSCALE), ef(tr[k])
    for k in range(10):
        X[7 + k], E[7 + k] = Fraction((2 * T + 1) * gb(k), 2 ** PSCALE), ef(k)
    best = 0
    for poly in INTERACTION_POLY:
        tot = 0
        for vs in poly:
            p1, p0 = Fraction(1), Fraction(1)
            for v in vs:
                p1 *= X[v] + E[v]
                p0 *= X[v]
            tot += p1 - p0
        best = max(best, tot / 22)
    return best


# ------------------------------------------------------------------ the row modules


def write_row_modules(out, rows, rows_per_module=12):
    """RowBounds.lean and the row check modules from the exact rows."""
    guard_bits = {}
    for a, cV, pbits, sbits in rows:
        for v, bits in pbits.items():
            guard_bits[v] = max(guard_bits.get(v, 0), bits)
    guard = [guard_bits[v] + 1 for v in (0, 1)] + [guard_bits[9] + 1] + \
        [guard_bits[v] + 1 for v in range(3, 10)]
    gS = max(r[3] for r in rows) + 1
    bounds = [round_up(cV) for _, cV, _, _ in rows]
    BT = sum((1 if a in (0, N) else 2) * (m << e) for a, (m, e) in enumerate(bounds))
    mT, eT = round_up(BT)
    blist = _wrap([f"Nat.shiftLeft {m} {e}" for m, e in bounds]) + " a 0"
    open(os.path.join(out, "RowBounds.lean"), "w").write(HEADER + f"""public import CAS.Numerics.SinWeightBounds
public import CAS.Numerics.PackedSlots

/-!
# The row bounds of the even interaction program

The guard widths of the cosine parts (`evenGuard`, the swirl `2` reads the part `9`) and of the
first-stage vectors (`evenStageGuard`), the bounds `cb² V` of the 607 `β` rows rounded up to 30
significant bits (`evenRowBound`), and their trapezoid sum (`evenRowBound_sum`).
-/

@[expose] public section

namespace {NS}

open CAS.Numerics

/-- The guard widths of the ten cosine parts. -/
def evenGuard (v : ℕ) : ℕ := List.getD {guard} v 0

/-- The guard width of the first-stage vectors. -/
def evenStageGuard : ℕ := {gS}

/-- The bound of the row `a`. -/
def evenRowBound (a : ℕ) : ℕ :=
  List.getD
{blist}

/-- The trapezoid sum of the row bounds. -/
def evenRowBoundTotal : ℕ := Nat.shiftLeft {mT} {eT}

{theorem_doc(
    'The doubled trapezoid sum of the 607 stored interaction-row bounds is at most '
    '`evenRowBoundTotal`, with endpoint weights one and interior weights two.')}theorem evenRowBound_sum :
    natSum 607 (fun a ↦ trapezoidDouble 606 a * evenRowBound a) ≤ evenRowBoundTotal := by
  decide +kernel

end {NS}
""")
    pred = ("(fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard\n"
            "      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a\n"
            "      (evenRowBound a) = true)")
    nmod = -(-(N + 1) // rows_per_module)
    for k in range(nmod):
        lo = rows_per_module * k
        cnt = min(rows_per_module, N + 1 - lo)
        body = HEADER + f"""public import {MOD}.EvenInteraction.Kernel
public import {MOD}.EvenInteraction.RowBounds
public import {MOD}.Laurent.Assembly

/-!
# The rows {lo} to {lo + cnt - 1} of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace {NS}

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

"""
        for a in range(lo, lo + cnt):
            body += theorem_doc(
                f'At β node `{a}π/1212`, all six first-stage vectors and nine Laurent parts '
                f'satisfy their signed-slot guards; the squared cosine word times the integer '
                f'interaction row value is at most `evenRowBound {a}`.') + f"""theorem evenRow_{a} : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 {a}) (cosW 606 trigTableLiteral606 {a}) {a}
    (evenRowBound {a}) = true := by
  decide +kernel

"""
        body += theorem_doc(
            f'For β rows `{lo} ≤ a < {lo + cnt}`, the first-stage and Laurent-part guards hold '
            f'and the cosine-weighted integer interaction value is at most `evenRowBound a`.') + f"theorem evenRows_{lo} : RangeAll {pred}\n    {lo} {cnt} := by\n  intro j\n  match j with\n"
        for t in range(cnt):
            body += f"  | ⟨{t}, _⟩ => exact ⟨by norm_num, evenRow_{lo + t}⟩\n"
        body += f"  | ⟨n + {cnt}, h⟩ => exact absurd h (by omega)\n\nend {NS}\n"
        open(os.path.join(out, f"Rows{k:02d}.lean"), "w").write(body)
    return dict(guard=guard, gS=gS, bounds=bounds, BT=(mT, eT), modules=nmod)


def write_lam_modules(out):
    """The coefficient row checks, in theorems of 25 rows."""
    names = []
    for g in range(6):
        gs = 2 if g < 3 else 1
        nchunk = 2 if g < 3 else 1
        size = L // nchunk
        for k in range(nchunk):
            lo, cnt = k * size, size
            name = f"KernelLam{g}{k}"
            names.append(name)
            blocks = "".join(theorem_doc(
                f'For angular indices `{lo + 25 * b} ≤ l < {lo + 25 * (b + 1)}`, group `{g}` '
                f'of the stored Laurent coefficients equals `lamRowSpec {g} l` and every '
                f'coefficient magnitude is below `2^64` at scale `2^56`.') + f"""theorem evenLamLit{g}_check{k}_{b} : ∀ l < 25,
    evenKernel.lam {g} (l + {lo + 25 * b}) =
      lamRowSpec {g} (l + {lo + 25 * b}) ∧ lamBoundOk {g} (l + {lo + 25 * b}) = true := by
  decide +kernel

""" for b in range(cnt // 25))
            steps = "".join(f"""  by_cases h{b} : l < {lo + 25 * (b + 1)}
  · have h := evenLamLit{g}_check{k}_{b} (l - {lo + 25 * b}) (by omega)
    rwa [Nat.sub_add_cancel (show {lo + 25 * b} ≤ l by omega)] at h
""" for b in range(cnt // 25 - 1))
            last = cnt // 25 - 1
            open(os.path.join(out, f"{name}.lean"), "w").write(HEADER + f"""public import {MOD}.EvenInteraction.Kernel

/-!
# The coefficient rows {lo} to {lo + cnt - 1} of the group {g} of the even interaction program

The literal rows are the rounded Laurent coefficients of the stored conversion rows, all below
`2 ^ 64` (`decide +kernel`).
-/

@[expose] public section

namespace {NS}

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

{blocks}{theorem_doc(
    f'For `{lo} ≤ l < {lo + cnt}`, the stored Laurent rows of group `{g}` equal '
    f'`lamRowSpec {g} l` and their coefficient magnitudes at scale `2^56` are below `2^64`.')}theorem evenLamLit{g}_check{k} : ∀ l, {lo} ≤ l → l < {lo + cnt} →
    evenKernel.lam {g} l = lamRowSpec {g} l ∧
      lamBoundOk {g} l = true := by
  intro l h₁ h₂
{steps}  have h := evenLamLit{g}_check{k}_{last} (l - {lo + 25 * last}) (by omega)
  rwa [Nat.sub_add_cancel (show {lo + 25 * last} ≤ l by omega)] at h

end {NS}
""")
    return names


def write_words_probe(path):
    open(path, "w").write(f"""import NavierStokes.Nonuniqueness.Profile.TrigTableLiterals
open NavierStokes.SpectralProfile CAS.Numerics

#eval show IO Unit from do
  for i in List.range {2 * (4 * N + 1)} do
    IO.println (slot 64 i trigTableLiteral606)
""")
