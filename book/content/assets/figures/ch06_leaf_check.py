"""The kernel's check of one chain of tubes, leaf by leaf: sub-box SB0 before the crossing, phase B.

Data: the nineteen `PieceCert` literals of `BoussinesqBlowup.Num.Cert.SubBox0.preB` (files
BoussinesqBlowup/Original/Num/Cert/SubBox0/PreB_p0.lean to PreB_p7.lean, certificates of the
original planar proof of the Boussinesq theorem, read through ch06_certs.py), the start box
`BoussinesqBlowup.Num.Cert.SubBox0.preInitB`, the parameter box
`BoussinesqBlowup.Num.Cert.SubBox0.preP` (e = psi0^2 in [0, 115292150460685 / 2^60], about
[0, 1/10000]), the crossing bracket `BoussinesqBlowup.Num.Cert.SubBox0.preSLo`,
`BoussinesqBlowup.Num.Cert.SubBox0.preSHi`, and the 128 cells of `BoussinesqBlowup.Num.hTab`. The
script runs the checker on these integers in exact integer arithmetic, transcribing
`BoussinesqBlowup.Num.leafOK`, `BoussinesqBlowup.Num.checkPiece`, `BoussinesqBlowup.Num.chainOK`
and `BoussinesqBlowup.Num.IPoly.encl`, the evaluators `BoussinesqBlowup.Num.evalI` and
`BoussinesqBlowup.Num.evalD` on the field `BoussinesqBlowup.Num.preRhsB` with the auxiliaries
`BoussinesqBlowup.Num.preAux`, and the interval operations
`BoussinesqBlowup.Num.FixedInterval.const`, `BoussinesqBlowup.Num.FixedInterval.add`,
`BoussinesqBlowup.Num.FixedInterval.sub`, `BoussinesqBlowup.Num.FixedInterval.neg`,
`BoussinesqBlowup.Num.FixedInterval.sqr`, `BoussinesqBlowup.Num.FixedInterval.hull`,
`BoussinesqBlowup.Num.FixedInterval.mul4` (equal to the checker's product by
`BoussinesqBlowup.Num.FixedInterval.mul_eq_mul4`) and `BoussinesqBlowup.Num.FixedInterval.div.reference`
(equal to its quotient by `BoussinesqBlowup.Num.FixedInterval.div_eq_reference`). The table is read
by `BoussinesqBlowup.Num.tabHOld`, equal to the checker's lookup by
`BoussinesqBlowup.Num.tabH_eq_tabHOld`. The script asserts that every leaf passes and that the
chain holds, which is what `BoussinesqBlowup.Num.Cert.SubBox0.preB_all` and
`BoussinesqBlowup.Num.Cert.SubBox0.preB_chain` have the kernel decide.

A leaf has six rows, the upper and the lower wall of C, Phi and r. A row passes when the lower end
of A + [-rho, rho] B is positive, with A the margin at the midpoint of the leaf, B the enclosure of
its derivative and rho the half-width, as in (6.5). The walls are decoded by
`BoussinesqBlowup.Num.IPoly.evalR`. The four trajectories are those of ch06_tube.py, the reduced
field `BoussinesqBlowup.rsField` with `BoussinesqBlowup.flatControl` as transcribed in ch05_common.py,
integrated with scipy's LSODA at (psi0, c0, w) = (0.01, 0.1, 0), (0.01, 0.125, 1.5), (0.005, 0.25, 0.75),
(0.004, 0, 1.5). Upper left: the current piece, with the r walls and the trajectories minus the
midline of the r tube. Upper right: the r tube so far. Lower left: the six rows of the last leaf
checked in the frame, as fractions of the upper end of A + [-rho, rho] B. Lower right: the lower end
of every row checked so far, and at each start of a piece the smallest of the gaps that `chainOK`
asks to be positive.
Writes ch06-leaf-check.gif and a still ch06-leaf-check.png of the last frame.
"""

from __future__ import annotations

import io
import re
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np
from PIL import Image
from scipy.integrate import solve_ivp

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402
from ch05_common import ATOL, RTOL, _pre_rhs  # noqa: E402
from ch06_certs import _PIECE, _polys, cert_files, source  # noqa: E402
from ch06_tube import PTS  # noqa: E402

ONE = 1 << 60
ONEm1 = ONE - 1

# ---------------------------------------------------------------- Num/Kernel.lean on integers


def shr(a):
    return a >> 60


def shr_up(a):
    return (a + ONEm1) >> 60


def d_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def d_sub(x, y):
    return (x[0] - y[1], x[1] - y[0])


def d_neg(x):
    return (-x[1], -x[0])


def d_mul(x, y):
    """FixedInterval.mul4: the four products of ends, the least shifted down and the largest up."""
    p = (x[0] * y[0], x[0] * y[1], x[1] * y[0], x[1] * y[1])
    return (shr(min(p)), shr_up(max(p)))


def d_sqr(x):
    """FixedInterval.sqr, case by case on the signs of the ends."""
    lo, hi = x
    if lo >= 0:
        return ((lo * lo) >> 60, (hi * hi + ONEm1) >> 60)
    if hi == 0:
        return (0, (lo * lo + ONEm1) >> 60)
    if hi > 0:
        return (0, (max(lo * lo, hi * hi) + ONEm1) >> 60)
    return ((hi * hi) >> 60, (lo * lo + ONEm1) >> 60)


def d_div(x, y):
    """FixedInterval.div.reference for a divisor with positive lower end (`fl` and `cl` are floor and ceiling)."""
    q1, q2 = (x[0] * ONE) // y[0], (x[0] * ONE) // y[1]
    q3, q4 = -((-x[1] * ONE) // y[0]), -((-x[1] * ONE) // y[1])
    return (min(q1, q2), max(q3, q4))


def d_const(q):
    q = Fraction(q)
    return ((q.numerator * ONE) // q.denominator, -((-q.numerator * ONE) // q.denominator))


def d_hull(x, y):
    return (min(x[0], y[0]), max(x[1], y[1]))


# ---------------------------------------------------------------- Num/Expr.lean


def eval_i(e, env):
    op = e[0]
    if op == "var":
        return env(e[1])
    if op in ("add", "sub", "mul", "div"):
        a, b = eval_i(e[1], env), eval_i(e[2], env)
        if a is None or b is None:
            return None
        if op == "div":
            return d_div(a, b) if b[0] > 0 else None
        return {"add": d_add, "sub": d_sub, "mul": d_mul}[op](a, b)
    a = eval_i(e[1], env)
    if a is None:
        return None
    return d_neg(a) if op == "neg" else d_sqr(a)


def eval_d(e, env):
    op = e[0]
    if op == "var":
        return env(e[1])
    if op in ("add", "sub", "mul", "div"):
        a, b = eval_d(e[1], env), eval_d(e[2], env)
        if a is None or b is None:
            return None
        (v1, g1), (v2, g2) = a, b
        if op == "add":
            return (d_add(v1, v2), d_add(g1, g2))
        if op == "sub":
            return (d_sub(v1, v2), d_sub(g1, g2))
        if op == "mul":
            return (d_mul(v1, v2), d_add(d_mul(g1, v2), d_mul(v1, g2)))
        if v2[0] <= 0:
            return None
        q = d_div(v1, v2)
        return (q, d_div(d_sub(g1, d_mul(q, g2)), v2))
    a = eval_d(e[1], env)
    if a is None:
        return None
    v, g = a
    if op == "neg":
        return (d_neg(v), d_neg(g))
    p = d_mul(v, g)
    return (d_sqr(v), d_add(p, p))


def var(i):
    return ("var", i)


# preRhsB: variables 0, 1, 2 are C, Phi, r, 3 is e, 4 and 5 are the auxiliaries S and K.
RHS = [var(1), var(4),
       ("sub", ("sub", var(5), ("mul", var(0), var(4))),
        ("div", ("sqr", var(2)), ("add", var(3), ("sqr", var(0)))))]
N_STATE, N_PARAM, N_AUX = 3, 1, 2

# ---------------------------------------------------------------- Num/Check.lean, polynomials


def p_eval(p, T):
    acc = (0, 0)
    for c in reversed(p):
        acc = d_add((c, c), d_mul(T, acc))
    return acc


def p_deriv(p):
    return [(j + 1) * c for j, c in enumerate(p[1:])]


def p_encl(p, T, M, R):
    p1 = p_deriv(p)
    p2 = p_deriv(p1)
    p3 = p_deriv(p2)
    p4 = p_deriv(p3)
    e0, e1, e2, e3 = p_eval(p, M), p_eval(p1, M), p_eval(p2, M), p_eval(p3, M)
    e4 = p_eval(p4, T)
    r2 = d_add(e2, d_mul(d_add(e3, d_mul(e4, R)), R))
    r1 = d_add(e1, d_mul(r2, R))
    r0 = d_add(e0, d_mul(r1, R))
    return dict(e0=e0, e1=e1, r0=r0, r1=r1, r2=r2)


# ---------------------------------------------------------------- Num/FlatStepLookup.lean

CW = 9007199254740992
MAX_CELLS = 32
CRUDE = [(0, ONE), (0, 3458764513820540928), (-13835058055282163712, 13835058055282163712)]
EMPTY = ([], [], [], 0, 0, 0)
HCELL = re.compile(r"⟨\[([^\]]*)\],\s*\[([^\]]*)\],\s*\[([^\]]*)\],\s*(\d+),\s*(\d+),\s*(\d+)⟩")


def read_table():
    files = (("hTabA", source("Num/FlatStepTableData/LowerSegments.lean")),
             ("hTabB", source("Num/FlatStepTableData.lean")))
    cells = []
    for name, path in files:
        text = path.read_text()
        start = text.index(f"def {name} : List HCell")
        ends = [text.find(mark, start + 10) for mark in ("\ndef ", "\nend ")]
        body = text[start:min([i for i in ends if i >= 0] + [len(text)])]
        for a, b, c, e0, e1, e2 in HCELL.findall(body):
            cells.append(tuple([int(x) for x in re.findall(r"-?\d+", s)] for s in (a, b, c))
                         + (int(e0), int(e1), int(e2)))
    assert len(cells) == 128
    return cells


TAB = read_table()


def eval_cell(j, k, lo, hi):
    c = TAB[k] if k < len(TAB) else EMPTY
    b = k * CW
    r = p_eval(c[j], (max(lo, b) - b, min(hi, b + CW) - b))
    return (r[0] - c[3 + j], r[1] + c[3 + j])


def tab_h(j, Y):
    lo, hi = max(0, min(Y[0], ONE)), max(0, min(Y[1], ONE))
    k1, k2 = min(lo // CW, 127), min(hi // CW, 127)
    if j == 0:
        a, b = eval_cell(0, k1, lo, lo), eval_cell(0, k2, hi, hi)
        return (max(0, a[0]), min(ONE, b[1]))
    if k1 + MAX_CELLS <= k2:
        return CRUDE[j]
    acc = eval_cell(j, k1, lo, hi)
    for k in range(k1 + 1, k2 + 1):
        acc = d_hull(acc, eval_cell(j, k, lo, hi))
    return acc


def pre_aux(U, P):
    E = P[0]
    H0, H1 = tab_h(0, U), tab_h(1, U)
    one = (ONE, ONE)
    eH2 = d_mul(E, d_sqr(H0))
    fS = d_hull(d_sub(one, d_mul(eH2, d_const(Fraction(1, 6)))), one)
    fK = d_hull(d_sub(one, d_mul(eH2, d_const(Fraction(1, 2)))), one)
    S = d_mul(H0, fS)
    return [(S, d_mul(H1, fK)), (fK, d_neg(d_mul(d_mul(E, S), H1)))]


# ---------------------------------------------------------------- leafOK, checkPiece, chainOK


def leaf_rows(P, pc, t1, t2):
    """The six rows of leafOK on the leaf [t1, t2] of piece pc: (lower end, A, B, rho) each."""
    T = (t1, t2)
    M = ((t1 + t2) // 2, -((-(t1 + t2)) // 2))
    rho = -((-(t2 - t1)) // 2)
    R = (-rho, rho)
    aux_u = pre_aux(d_add((pc["u0"], pc["u0"]), T), P)
    aux_m = pre_aux(d_add((pc["u0"], pc["u0"]), M), P)
    lo_e = [p_encl(pc["lo"][j], T, M, R) for j in range(N_STATE)]
    hi_e = [p_encl(pc["hi"][j], T, M, R) for j in range(N_STATE)]

    def env_d(i, on_hi):
        def f(k):
            if k < N_STATE:
                if k == i:
                    E = hi_e[k] if on_hi else lo_e[k]
                    return (E["r0"], E["r1"])
                return (d_hull(lo_e[k]["r0"], hi_e[k]["r0"]), d_hull(lo_e[k]["r1"], hi_e[k]["r1"]))
            if k - N_STATE < N_PARAM:
                return (P[k - N_STATE], (0, 0))
            return aux_u[k - N_STATE - N_PARAM]
        return f

    def env_m(i, on_hi):
        def f(k):
            if k < N_STATE:
                if k == i:
                    return (hi_e[k] if on_hi else lo_e[k])["e0"]
                return d_hull(lo_e[k]["e0"], hi_e[k]["e0"])
            if k - N_STATE < N_PARAM:
                return P[k - N_STATE]
            return aux_m[k - N_STATE - N_PARAM][0]
        return f

    rows = []
    for i in range(N_STATE):
        dh, vh = eval_d(RHS[i], env_d(i, True)), eval_i(RHS[i], env_m(i, True))
        dl, vl = eval_d(RHS[i], env_d(i, False)), eval_i(RHS[i], env_m(i, False))
        assert None not in (dh, vh, dl, vl)
        a_hi, b_hi = d_sub(hi_e[i]["e1"], vh), d_sub(hi_e[i]["r2"], dh[1])
        a_lo, b_lo = d_sub(vl, lo_e[i]["e1"]), d_sub(dl[1], lo_e[i]["r2"])
        for a, b in ((a_hi, b_hi), (a_lo, b_lo)):
            rows.append((d_add(a, d_mul(b, R)), a))
    return rows


def read_int(path, name):
    return int(re.search(r"def %s : ℤ := (-?\d+)" % name, path.read_text()).group(1))


def read_box(path, name):
    body = re.search(r"def %s : Array FixedInterval := #\[(.*?)\]\n" % name, path.read_text()).group(1)
    return [(int(a), int(b)) for a, b in re.findall(r"⟨\(?(-?\d+)\)?, \(?(-?\d+)\)?⟩", body)]


def read_pieces():
    out = []
    for f in cert_files("SubBox0", "PreB_p*.lean"):
        for m in _PIECE.finditer(f.read_text()):
            u0, ln, lo, hi, cuts = m.groups()
            out.append(dict(u0=int(u0), len=int(ln), lo=_polys(lo), hi=_polys(hi),
                            cuts=[int(c) for c in re.findall(r"-?\d+", cuts)]))
    out.sort(key=lambda d: d["u0"])
    return out


def run_checker():
    P = read_box(source("Num/Cert/SubBox0/PreParams.lean"), "preP")
    init = read_box(source("Num/Cert/SubBox0/PreParams.lean"), "preInitB")
    pcs = read_pieces()
    leaves = []
    for k, pc in enumerate(pcs):
        cuts = pc["cuts"]
        assert len(pc["lo"]) == len(pc["hi"]) == N_STATE and len(P) == N_PARAM and pc["len"] > 0
        assert cuts[0] == 0 and cuts[-1] == pc["len"] and all(a < b for a, b in zip(cuts, cuts[1:]))
        for t1, t2 in zip(cuts, cuts[1:]):
            rows = leaf_rows(P, pc, t1, t2)
            assert all(I[0] > 0 for I, _ in rows), "a leaf fails"
            leaves.append(dict(piece=k, t1=t1, t2=t2, rows=rows))
    # chainOK: the first piece starts strictly outside the start box, and each later piece starts
    # where the last ends with walls strictly outside the last walls at its end.
    gaps = [min(min(init[i][0] - pcs[0]["lo"][i][0], pcs[0]["hi"][i][0] - init[i][1])
                for i in range(N_STATE))]
    for prev, nxt in zip(pcs, pcs[1:]):
        assert nxt["u0"] == prev["u0"] + prev["len"]
        end = (prev["len"], prev["len"])
        gaps.append(min(min(p_eval(prev["lo"][i], end)[0] - nxt["lo"][i][0],
                            nxt["hi"][i][0] - p_eval(prev["hi"][i], end)[1]) for i in range(N_STATE)))
    assert all(g > 0 for g in gaps), "the chain fails"
    s_lo = read_int(source("Num/Cert/SubBox0/PreParams.lean"), "preSLo")
    s_hi = read_int(source("Num/Cert/SubBox0/PreParams.lean"), "preSHi")
    return P, pcs, leaves, gaps, s_lo, s_hi


# ---------------------------------------------------------------- drawing

ROW_NAMES = ["C, upper wall", "C, lower wall", "Φ, upper wall", "Φ, lower wall", "r, upper wall",
             "r, lower wall"]
ROW_COLOURS = [fs.BLUE, fs.BLUE, fs.ORANGE, fs.ORANGE, fs.GREEN, fs.GREEN]
TRAJ_COLOURS = [fs.INK, fs.ORANGE, fs.GREEN, fs.PURPLE]


def wall(poly, t):
    acc = 0.0 * t
    for c in reversed(poly):
        acc = acc * t + c / ONE
    return acc


def main():
    fs.setup()
    P, pcs, leaves, gaps, s_lo, s_hi = run_checker()
    n_leaves = len(leaves)
    u_mid = np.array([(pcs[L["piece"]]["u0"] + (L["t1"] + L["t2"]) / 2) / ONE for L in leaves])
    lower = np.array([[I[0] / ONE for I, _ in L["rows"]] for L in leaves])
    piece_start = np.array([pc["u0"] / ONE for pc in pcs])
    first_leaf = np.searchsorted(u_mid, piece_start)
    gap = np.array(gaps, dtype=float) / ONE
    k_min = np.unravel_index(np.argmin(lower), lower.shape)
    print("pieces", len(pcs), "leaves", n_leaves, "rows", lower.size, "all positive")
    print("smallest lower end", lower.min(), "on", ROW_NAMES[k_min[1]], "at u =", u_mid[k_min[0]])
    print("largest lower end", lower.max())
    print("start box gap", gap[0], " junction gaps from", gap[1:].min(), "to", gap[1:].max())
    ratio = np.array([[I[0] / I[1] for I, _ in L["rows"]] for L in leaves])
    for j in range(0, 6, 2):
        print(ROW_NAMES[j].split(",")[0], "rows: median lower end over upper end",
              np.median(ratio[:, j:j + 2]), " smallest", ratio[:, j:j + 2].min())
    print("e box", [x / ONE for x in P[0]], "crossing bracket", s_lo / ONE, s_hi / ONE)

    # The r walls of each piece, sampled finely, and the overview sampled leaf by leaf.
    end = (pcs[-1]["u0"] + pcs[-1]["len"]) / ONE
    fine = []
    for pc in pcs:
        t = np.linspace(0, pc["len"], 500) / ONE
        lo, hi = wall(pc["lo"][2], t), wall(pc["hi"][2], t)
        fine.append((pc["u0"] / ONE + t, lo, hi))
    seg_u, seg_lo, seg_hi = [], [], []
    for L in leaves:
        pc = pcs[L["piece"]]
        t = np.linspace(L["t1"], L["t2"], 5) / ONE
        seg_u.append(pc["u0"] / ONE + t)
        seg_lo.append(wall(pc["lo"][2], t))
        seg_hi.append(wall(pc["hi"][2], t))

    sims = []
    for psi, c0, w in PTS:
        sol = solve_ivp(_pre_rhs(psi), (0.0, end), [psi * c0, 0.0, psi * w, 0.0, 0.0], method="LSODA",
                        rtol=RTOL, atol=ATOL, dense_output=True)
        sims.append(sol)
    uu = np.linspace(0.5, end, 900)
    traj = [s.sol(uu)[2] for s in sims]

    def draw(fig, n):
        """The frame after the first n leaves have been checked."""
        L = leaves[n - 1]
        k = L["piece"]
        pc = pcs[k]
        u_now = (pc["u0"] + L["t2"]) / ONE
        final = n == n_leaves
        head = (f"sub-box SB0, phase B: all {n_leaves} leaves of the {len(pcs)} pieces checked, "
                "every row positive" if final else
                f"sub-box SB0, phase B: piece {k + 1} of {len(pcs)}, {n} of {n_leaves} leaves checked")
        fig.text(0.012, 0.968, head, fontsize=11, va="center")

        # Upper left: the current piece, straightened by the midline of its r tube.
        zu, zlo, zhi = fine[k]
        mid = 0.5 * (zlo + zhi)
        half = 0.5 * (zhi - zlo) * 1e3
        zoom = fig.add_axes([0.085, 0.575, 0.50, 0.31])
        done = zu <= u_now
        zoom.fill_between(zu[done], -half[done], half[done], color=fs.SKY, alpha=0.5, lw=0)
        now = (zu >= (pc["u0"] + L["t1"]) / ONE) & done & (not final)
        zoom.fill_between(zu[now], -half[now], half[now], color=fs.VERMILION, alpha=0.8, lw=0)
        zoom.plot(zu, half, color=fs.LINE, lw=1.0)
        zoom.plot(zu, -half, color=fs.LINE, lw=1.0)
        zoom.plot(zu[done], half[done], color=fs.BLUE, lw=1.1)
        zoom.plot(zu[done], -half[done], color=fs.BLUE, lw=1.1)
        ymax = 1.25 * half.max()
        cut_u = (pc["u0"] + np.array(pc["cuts"])) / ONE
        zoom.vlines(cut_u, -ymax, -0.9 * ymax, color=fs.MUTED, lw=0.6)
        for sol, col in zip(sims, TRAJ_COLOURS):
            m = zu <= u_now
            zoom.plot(zu[m], (sol.sol(zu[m])[2] - mid[m]) * 1e3, color=col, lw=1.0)
        if final:
            zoom.axvspan(s_lo / ONE, s_hi / ONE, color=fs.ORANGE, alpha=0.7, lw=0)
            zoom.text(s_lo / ONE - 0.0008, 0.5 * ymax, f"crossing in\n[{s_lo / ONE:.5f}, {s_hi / ONE:.5f}]",
                      fontsize=9, va="center", ha="right")
        zoom.set_xlim(zu[0], zu[-1])
        zoom.set_ylim(-ymax, ymax)
        zoom.tick_params(labelsize=9)
        zoom.set_xlabel("slow time u", fontsize=9, labelpad=1)
        zoom.set_ylabel("r minus midline (10⁻³)", fontsize=9)
        zoom.set_title(f"piece {k + 1}, {len(pc['cuts']) - 1} leaves"
                       + ("" if final else ", the current leaf in red"), fontsize=10, loc="left")

        # Upper right: the whole r tube of phase B so far.
        top = fig.add_axes([0.665, 0.575, 0.315, 0.31])
        top.fill_between(np.concatenate(seg_u[:n]), np.concatenate(seg_lo[:n]),
                         np.concatenate(seg_hi[:n]), color=fs.SKY, alpha=0.6, lw=0)
        top.plot(np.concatenate(seg_u[:n]), np.concatenate(seg_hi[:n]), color=fs.BLUE, lw=0.9)
        top.plot(np.concatenate(seg_u[:n]), np.concatenate(seg_lo[:n]), color=fs.BLUE, lw=0.9)
        m = uu <= u_now
        for y, col in zip(traj, TRAJ_COLOURS):
            top.plot(uu[m], y[m], color=col, lw=0.8)
        top.axvspan(zu[0], zu[-1], color=fs.VERMILION, alpha=0.18, lw=0)
        top.set_xlim(0.49, end + 0.01)
        top.set_ylim(-0.012, 0.33)
        top.set_xticks([0.5, 1.0, 1.5])
        top.tick_params(labelsize=9)
        top.set_xlabel("slow time u", fontsize=9, labelpad=1)
        top.set_ylabel("r = V/Θ", fontsize=9)
        top.set_title("the r tube so far", fontsize=10, loc="left")

        # Lower left: the six rows of the last leaf of the frame.
        bl = fig.add_axes([0.175, 0.085, 0.30, 0.38])
        for j, ((lo_end, hi_end), (a_lo, a_hi)) in enumerate(L["rows"]):
            y = 5 - j
            bl.barh(y, 1 - lo_end / hi_end, left=lo_end / hi_end, height=0.62,
                    color=ROW_COLOURS[j], alpha=0.35, lw=0)
            bl.barh(y, (a_hi - a_lo) / hi_end, left=a_lo / hi_end, height=0.62,
                    color=ROW_COLOURS[j], lw=0)
            bl.text(1.04, y, f"{lo_end / ONE:.1e}".replace("-", "−"), va="center", fontsize=9)
        bl.axvline(0, color=fs.VERMILION, lw=1.4)
        bl.set_yticks(range(6))
        bl.set_yticklabels(ROW_NAMES[::-1], fontsize=9)
        bl.set_xlim(-0.12, 1.36)
        bl.set_xticks([0, 0.5, 1])
        bl.set_xticklabels(["0", "1/2", "1"])
        bl.tick_params(labelsize=9)
        bl.set_ylim(-0.6, 5.5)
        bl.grid(False)
        bl.set_xlabel("dark A, light A + [−ρ, ρ]·B, over the upper end", fontsize=9, labelpad=1)
        bl.set_title(f"the six rows of leaf {n}", fontsize=10, loc="left")
        bl.text(1.04, 5.75, "lower end", fontsize=9, va="bottom")

        # Lower right: every lower end so far, and the chain gaps.
        br = fig.add_axes([0.625, 0.085, 0.355, 0.38])
        for j in range(6):
            br.scatter(u_mid[:n], lower[:n, j], s=5, color=ROW_COLOURS[j], lw=0,
                       marker="^" if j % 2 == 0 else "v")
        shown = piece_start <= u_now
        br.axvline(u_now, color=fs.VERMILION, lw=0.9)
        br.scatter(piece_start[shown], gap[:len(pcs)][shown], s=22, marker="D", color=fs.INK, lw=0)
        br.set_yscale("log")
        br.set_ylim(3e-15, 60)
        br.set_xlim(0.49, end + 0.01)
        br.set_xlabel("slow time u", fontsize=9, labelpad=1)
        br.tick_params(labelsize=9)
        br.set_title("lower ends so far, all above 0", fontsize=10, loc="left")
        handles = [fs.plt.Line2D([], [], ls="", marker="o", ms=4, color=c, label=t)
                   for c, t in ((fs.BLUE, "C rows"), (fs.ORANGE, "Φ rows"), (fs.GREEN, "r rows"))]
        handles.append(fs.plt.Line2D([], [], ls="", marker="D", ms=4, color=fs.INK, label="chain gaps"))
        br.legend(handles=handles, fontsize=9, loc="upper right", ncol=2, handletextpad=0.2,
                  columnspacing=0.8, borderaxespad=0.2)

    # Frames: the leaf counts grow evenly, and each new piece gets a frame of its own.
    counts = sorted(set(np.linspace(1, n_leaves, 36).round().astype(int)) | set(first_leaf[1:] + 1))
    frames = []
    for n in counts:
        fig = fs.plt.figure(figsize=(fs.WIDTH, 6.0))
        draw(fig, n)
        fs.check_no_dashes(fig)
        buf = io.BytesIO()
        fig.savefig(buf, format="png", dpi=80, facecolor="white")
        fs.plt.close(fig)
        buf.seek(0)
        frames.append(Image.open(buf).convert("RGB").quantize(colors=48, method=Image.MEDIANCUT))
    durations = [100] * (len(frames) - 1) + [1800]
    out = fs.ASSETS / "ch06-leaf-check.gif"
    frames[0].save(out, save_all=True, append_images=frames[1:], duration=durations, loop=0,
                   optimize=True)
    print("frames", len(frames), "gif bytes", out.stat().st_size)
    fig = fs.plt.figure(figsize=(fs.WIDTH, 6.0))
    draw(fig, n_leaves)
    fs.save(fig, "ch06-leaf-check.png")


if __name__ == "__main__":
    main()
