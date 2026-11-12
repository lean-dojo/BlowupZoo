#!/usr/bin/env python3
"""Writes the Lean modules of an interaction certificate for a family of decaying fields.

Stage `tables` writes the word literals, the data rows, the field definitions and the angular
rows (computed during elaboration with `nat_literal%` from the generic builders), and a probe
file that prints the exact row values and guard bits with the compiled programs. Stage
`certificate` reads the probe output and writes the stored row bounds, the table checks, the
row-check shards and the assembled theorem. Instance `synthetic` is a small random family
(two fields, M = L = 2, rules N = 8, P = 12); the stored even fields use
generate-even-interaction.py.

The synthetic stages predate the current angular-row and word-check APIs and need updating
before reuse. The exact arithmetic helpers below remain in use by generate-even-interaction.py.

Historical synthetic workflow (requires those API updates):
  generate-interaction.py tables --out DIR --probe FILE
  (compile the two modules, run `lake env lean FILE > probe.txt`)
  generate-interaction.py certificate --out DIR --probe-output probe.txt
"""
import argparse
import json
import math
import os
import random
from fractions import Fraction

PKG = "NavierStokes.Nonuniqueness.Profile.FiniteRank"
NS = "NavierStokes.Nonuniqueness.FiniteRank.Synthetic"
HEADER = """/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

"""

# ---------------------------------------------------------------- the instance parameters
P_SYN = dict(n=2, M=2, L=2, N=8, P=12, D=8, w1=82, d=2048, q=82, wE=88, alpha=2 ** 20,
             rho=2 ** 20, scale=22, seed=20261018, shards=3, h0=7)


def widths(p):
    """The output width w2 and the angular slot bound t from the a priori bounds."""
    M, L, d, q = p["M"], p["L"], p["d"], p["q"]
    rho = (2 * M + 2) * 2 ** 63
    assert 2 * (M + 1) * rho * d < 2 ** p["w1"]
    t = 2 ** (q + 8)
    w2 = (2 * L * ((M + 1) * rho * d) * t).bit_length() + 1
    return w2, t


# ---------------------------------------------------------------- exact angular coefficients
def central_binom(n):
    return math.comb(2 * n, n)


def conversion_numerator(L, l, j):
    if j > l + 1:
        return 0
    c = 1 if j == 0 else 2
    return c * central_binom(l + 1 + j) * central_binom(l + 1 - j) * 2 ** (4 * L - 4 * (l + 1))


def angular_coeffs(L, kind, l):
    """The signed coefficients c_{lk} and the exponent e of `angularPart_eq_modes`."""
    if kind < 4:
        out = []
        for k in range(L + 1):
            cn = conversion_numerator(L, l, k)
            out.append([cn, -cn * 2 * k, cn * 2 * k, cn * 4 * k * k][kind])
        return out, 4 * L
    if kind == 4:
        return [1 if k == l else 0 for k in range(L)], 0
    if kind == 5:
        return [2 * k + 1 if k == l else 0 for k in range(L)], 0
    return [(1 if s == 0 else 2) if s <= l else 0 for s in range(L)], 0


def angular_T(L, kind):
    """The least integer T with sum_k |c_lk| <= T 2^e for all l."""
    best = 0
    for l in range(L):
        c, e = angular_coeffs(L, kind, l)
        best = max(best, -(-sum(abs(x) for x in c) // 2 ** e))
    return best


def rho_needed(L):
    return max(abs(x) for kind in range(7) for l in range(L) for x in angular_coeffs(L, kind, l)[0])


# ---------------------------------------------------------------- data rows
def pack(values, w):
    """Biased slots of width w, first slot least significant."""
    x = 0
    for k, v in enumerate(values):
        u = v + 2 ** (w - 1)
        assert 0 <= u < 2 ** w
        x |= u << (w * k)
    return x


def synthetic_data(p):
    rng = random.Random(p["seed"])
    n, M, L = p["n"], p["M"], p["L"]
    rad = [[[rng.randint(-100, 100) for _ in range(L)] for _ in range(M)] for _ in range(n)]
    sw = [[[rng.randint(-100, 100) for _ in range(L)] for _ in range(M)] for _ in range(n)]
    pol = []
    for j in range(n):
        rows = []
        for m in range(M + 1):
            r = lambda k, l: rad[j][k][l] if 0 <= k < M else 0
            rows.append([-(6 * r(m, l) + ((2 * m + 1) * r(m - 1, l) if m >= 1 else 0)
                           - (2 * m + 3) * r(m + 1, l)) for l in range(L)])
        pol.append(rows)
    return rad, pol, sw


def coeff_sum(rows, M_rows):
    return sum((2 * m + 2) * sum(abs(v) for v in rows[m]) for m in range(M_rows))


# ---------------------------------------------------------------- Lean text
def lean_list(values, per_line=1, indent="    "):
    items = [str(v) for v in values]
    return "[" + (",\n" + indent).join(items) + "]"


def round_up(v, bits=30):
    """The least m 2^e at least v with m below 2^bits."""
    e = max(v.bit_length() - bits, 0)
    m = -(-v // 2 ** e)
    return m, e


def shift_text(v, bits=30):
    m, e = round_up(v, bits)
    return f"Nat.shiftLeft {m} {e}" if e else str(m)


def write(path, text):
    with open(path, "w") as f:
        f.write(text)


def stage_tables(args, p):
    n, M, L, N, P, D, w1 = p["n"], p["M"], p["L"], p["N"], p["P"], p["D"], p["w1"]
    w2, t = widths(p)
    rad, pol, sw = synthetic_data(p)
    assert max(abs(v) for f in pol for r in f for v in r) <= p["d"]
    assert rho_needed(L) <= p["rho"] and p["alpha"] >= rho_needed(L)
    assert 2 * (L + 1) * p["rho"] * 2 ** 63 < 2 ** p["wE"]
    out = args.out
    write(os.path.join(out, "InteractionWords.lean"), HEADER + f"""public import {PKG}.InteractionTables
public import CAS.Numerics.NatLiteral
meta import {PKG}.InteractionTables

/-!
# The stored words of a small interaction rule

The words `2^62 cos (k π / (2N))` and `2^62 sin (k π / (2N))`, `k ≤ 4N`, rounded by `trigPi`
and stored with offset `2^63` in slots of 64 bits, for the `β` rule `N = {N}` and the `θ` rule
`N = {P}`.
-/

@[expose] public section

namespace {NS}

open CAS.Numerics

/-- The words of the `β` rule. -/
def betaWords : ℕ := nat_literal% (packSlots 64 (2 * (4 * {N} + 1)) (fun i ↦ Int.toNat
    ((if i % 2 = 0 then (trigPi {N} 62 (i / 2)).1
      else (trigPi {N} 62 (i / 2)).2) + 2 ^ 63)))

/-- The words of the `θ` rule. -/
def thetaWords : ℕ := nat_literal% (packSlots 64 (2 * (4 * {P} + 1)) (fun i ↦ Int.toNat
    ((if i % 2 = 0 then (trigPi {P} 62 (i / 2)).1
      else (trigPi {P} 62 (i / 2)).2) + 2 ^ 63)))

end {NS}
""")
    radl = [pack(rad[j][m], w1) for j in range(n) for m in range(M)]
    poll = [pack(pol[j][m], w1) for j in range(n) for m in range(M + 1)]
    swl = [pack(sw[j][m], w1) for j in range(n) for m in range(M)]
    theta = []
    for kind in range(7):
        for l in range(L):
            theta.append(f"nat_literal% (angularRowBuild {L} {P} thetaWords {p['q']} {w2} {kind} "
                         f"{l})")
    write(os.path.join(out, "InteractionData.lean"), HEADER + f"""public import {PKG}.Synthetic.InteractionWords
meta import {PKG}.Synthetic.InteractionWords

/-!
# A small family of decaying fields

Two decaying fields with `M = {M}` radial and `L = {L}` angular modes and scale `{p['scale']}`: the
radial and swirl coefficients are the numerators over `2^{D}` stored in slots of {w1} bits
(`radRows`, `swRows`), the polar rows hold the numerators of the polar overwrite
(`polRows`), and `thetaRows` are the angular rows of the seven kinds at the nodes of the `θ`
rule, rounded from the stored words.
-/

@[expose] public section

namespace {NS}

open CAS.Numerics

/-- The radial rows of field `j`, mode `m`. -/
def radRows (j m : ℕ) : ℕ :=
  List.getD {lean_list(radl)} ({M} * j + m) 0

/-- The polar rows of field `j`, mode `m ≤ {M}`. -/
def polRows (j m : ℕ) : ℕ :=
  List.getD {lean_list(poll)} ({M + 1} * j + m) 0

/-- The swirl rows of field `j`, mode `m`. -/
def swRows (j m : ℕ) : ℕ :=
  List.getD {lean_list(swl)} ({M} * j + m) 0

/-- The angular rows of kind `κ` and index `l`. -/
def thetaRows (κ l : ℕ) : ℕ :=
  List.getD {lean_list(theta)} ({L} * κ + l) 0

/-- The fields. -/
noncomputable def field (j : Fin {n}) : DecayingCoefficients {M} {L} where
  scale := {p['scale']}
  radial m l := (signedSlot {w1} l (radRows j m) : ℝ) / 2 ^ {D}
  storedPolar _ _ := 0
  swirl m l := (signedSlot {w1} l (swRows j m) : ℝ) / 2 ^ {D}
  pressure _ _ := 0

end {NS}
""")
    # the probe
    rowcheck_args = (f"{n} {w2} (sinWord {N} betaWords a) (cosWord {N} betaWords a) "
                     f"(cosWord {P} thetaWords) (fun b ↦ sinWeightUpper {P} 100 (cosWord {P} "
                     f"thetaWords) b) (fun j k ↦ interactionFactorRow {N} {M} {L} betaWords a "
                     f"{w1} {w2} {P} (radRows j) (polRows j) (swRows j) thetaRows k)")
    h0 = p["h0"]
    write(args.probe, f"""import {PKG}.Synthetic.InteractionData

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank {NS}

#eval (List.range {N + 1}).map fun a ↦ interactionRowValue {rowcheck_args} 0 {h0}
#eval (List.range {N + 1}).map fun a ↦ interactionRowValue {rowcheck_args} {h0} {P + 1 - h0}
#eval (List.range 10).map fun k ↦ (List.range {N + 1}).foldl (fun aMax a ↦ Nat.max aMax
  ((List.range {n}).foldl (fun jMax j ↦ Nat.max jMax
    ((List.range {P + 1}).foldl (fun bMax b ↦ Nat.max bMax
      (Nat.log2 (slotAbs {w2} b (interactionFactorRow {N} {M} {L} betaWords a {w1} {w2} {P}
        (radRows j) (polRows j) (swRows j) thetaRows k)) + 2)) 0)) 0)) 0
#eval (List.range 14).foldl (fun iMax i ↦ Nat.max iMax
  ((List.range {P + 1}).foldl (fun bMax b ↦ Nat.max bMax
    (slotAbs {w2} b (thetaRows (i / {L}) (i % {L})))) 0)) 0
""")
    meta = dict(p=p, w2=w2, t=t, rad=rad, pol=pol, sw=sw)
    write(os.path.join(os.path.dirname(args.probe), "interaction-instance.json"), json.dumps(meta))


def parse_probe(path):
    import re
    text = open(path).read()
    lists = re.findall(r"\[[0-9,\s]*\]", text)
    rows = list(zip(json.loads(lists[0]), json.loads(lists[1])))
    guards = json.loads(lists[2])
    tmax = int(text[text.index(lists[2]) + len(lists[2]):].split()[0])
    return rows, guards, tmax


def pair_poly_err(monos, X, e):
    total = Fraction(0)
    for coeff, vs in monos:
        a = Fraction(1)
        b = Fraction(1)
        for v in vs:
            a *= X[v] + e[v]
            b *= X[v]
        total += coeff * (a - b)
    return total


INTERACTION_POLY = [
    [(1, [0, 1, 1, 3, 10]), (1, [0, 0, 1, 3, 7]), (1, [1, 4, 13]), (1, [1, 4, 8]),
     (1, [1, 5, 9])],
    [(1, [0, 1, 1, 3, 11]), (1, [0, 0, 1, 3, 8]), (1, [1, 4, 14]), (1, [1, 4, 7]),
     (1, [1, 2, 5, 16])],
    [(1, [0, 1, 1, 3, 12]), (1, [0, 0, 1, 3, 9]), (1, [1, 4, 15]), (1, [1, 5, 7]),
     (1, [1, 2, 6, 8])]]


def transport_index(v):
    return 9 if v == 3 else v


def factor_angular(v):
    if v == 9:
        return 6
    return 2 * (v % 3) if v < 6 else 2 * (v % 3) + 1


def stage_certificate(args, p):
    meta = json.load(open(os.path.join(os.path.dirname(args.probe_output),
                                       "interaction-instance.json")))
    n, M, L, N, P, D, w1, q = p["n"], p["M"], p["L"], p["N"], p["P"], p["D"], p["w1"], p["q"]
    w2, t = meta["w2"], meta["t"]
    rows, guards, tmax = parse_probe(args.probe_output)
    assert tmax <= t, (tmax, t)
    rup = lambda v: (lambda me: me[0] * 2 ** me[1])(round_up(v))
    lo = [rup(v[0]) for v in rows]
    hi = [rup(v[1]) for v in rows]
    h0 = p["h0"]
    guards = [g + 1 for g in guards]
    assert all(g < w2 for g in guards)
    K = D + 62 + q
    s = p["scale"]
    td = [1 if a in (0, N) else 2 for a in range(N + 1)]
    BT = sum(td[a] * (lo[a] + hi[a]) for a in range(N + 1))
    BT = (lambda me: me[0] * 2 ** me[1])(round_up(BT))
    C = max(max(coeff_sum(meta["rad"][j], M), coeff_sum(meta["pol"][j], M + 1),
                coeff_sum(meta["sw"][j], M)) for j in range(n))
    Tn = [angular_T(L, kind) for kind in range(7)]
    lam = 4 * (2 * L) * (2 * L + 1)
    etheta = [Fraction(Tn[k], 2 ** 62) + Fraction(2 * lam, 2 ** q) for k in range(7)]
    ef = [Fraction(C, 2 ** D) * (Fraction(1, 2 ** 62) * Tn[factor_angular(v)]
                                 + (1 + Fraction(1, 2 ** 62)) * etheta[factor_angular(v)])
          for v in range(10)]
    X = {}
    E = {}
    for v in range(17):
        if v < 3:
            X[v], E[v] = 1 + Fraction(1, 2 ** 62), Fraction(1, 2 ** 62)
        elif v < 7:
            k = transport_index(v - 3)
            X[v], E[v] = Fraction(2 ** (guards[k] - 1), 2 ** K), ef[k]
        else:
            X[v], E[v] = Fraction(2 ** (guards[v - 7] - 1), 2 ** K), ef[v - 7]
    delta_exact = max(Fraction(1, s) * pair_poly_err(m, X, E) for m in INTERACTION_POLY)
    delta_num = -(-delta_exact.numerator * 10 ** 30 // delta_exact.denominator)
    Qsum = Fraction(3141593 * BT, 4000000 * N)
    Q = Qsum / (s ** 2 * P * 2 ** 100 * 2 ** (372 + 4 * K))
    bound = s ** 3 * 4 * math.pi * (math.sqrt(Q) + float(Fraction(delta_num, 10 ** 30))
                                     * math.sqrt(3 * n ** 2 * math.pi / 2)) ** 2
    out = args.out
    write(os.path.join(out, "InteractionBounds.lean"), HEADER + f"""public import {PKG}.Synthetic.InteractionData

/-!
# The stored bounds of the small interaction rule

The bounds of the two halves of every `β` row (`rowBoundLo`, `rowBoundHi`), the guard bits of
the ten factors (`guardBit`), the trapezoid sum of the row bounds (`rowBoundTotal`), the bounds
`angularT` of the angular parts and the coefficient sum bound of the fields (`coeffBound`).
-/

@[expose] public section

namespace {NS}

/-- The bound of the nodes `b < {h0}` of the `β` row `a`. -/
def rowBoundLo (a : ℕ) : ℕ :=
  List.getD {lean_list([shift_text(v) for v in lo])} a 0

/-- The bound of the nodes `b ≥ {h0}` of the `β` row `a`. -/
def rowBoundHi (a : ℕ) : ℕ :=
  List.getD {lean_list([shift_text(v) for v in hi])} a 0

/-- The guard bits of the transported value `k`. -/
def guardBit (k : ℕ) : ℕ :=
  List.getD {lean_list(guards, indent=' ')} k 0

/-- The trapezoid sum of the row bounds. -/
def rowBoundTotal : ℕ := {shift_text(BT)}

/-- The bounds of the angular parts. -/
def angularT (κ : ℕ) : ℕ :=
  List.getD {lean_list(Tn, indent=' ')} κ 0

/-- The bound of the weighted coefficient sums. -/
def coeffBound : ℕ := {C}

end {NS}
""")
    write(os.path.join(out, "InteractionChecks.lean"), HEADER + f"""public import {PKG}.Synthetic.InteractionBounds
public import CAS.Numerics.Tactic
meta import {PKG}.Synthetic.InteractionBounds

/-!
# The table checks of the small interaction rule

The stored words equal `trigPi`, the data rows pass `fieldRowsCheck` and `coeffSumCheck`, the
angular rows pass `angularRowCheck`, and the trapezoid sum of the row bounds is at most
`rowBoundTotal` (`cega [fast]`).
-/

@[expose] public section

namespace {NS}

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank

theorem betaWords_check : wordsCheck {N} betaWords = true := by cega [fast]

theorem thetaWords_check : wordsCheck {P} thetaWords = true := by cega [fast]

theorem fieldRows_check : ∀ j : Fin {n},
    fieldRowsCheck {M} {L} {w1} {p['d']} (radRows j) (polRows j) (swRows j) = true := by
  cega [fast, batch := {n}]

theorem coeffSum_check : ∀ j : Fin {n},
    coeffSumCheck {M} {L} {w1} coeffBound (radRows j) (polRows j) (swRows j) = true := by
  cega [fast, batch := {n}]

theorem thetaRows_check : ∀ i : Fin {7 * L}, angularRowCheck {L} {P} {p['wE']} 0 {p['alpha']}
    (angularT (i / {L})) {q} {w2} (2 ^ {t.bit_length() - 1}) (i / {L}) (i % {L})
    (thetaRows (i / {L}) (i % {L})) (nodeWordRow {P} thetaWords {p['wE']}) = true := by
  cega [fast, batch := {7 * L}]

theorem rowBound_sum :
    natSum {N + 1} (fun a ↦ trapezoidDouble {N} a * (rowBoundLo a + rowBoundHi a)) ≤
      rowBoundTotal := by
  cega [fast]

end {NS}
""")
    shard_args = (f"{n} {N} {M} {L} {P} betaWords thetaWords {w1} {w2}\n    radRows polRows "
                  f"swRows thetaRows (fun b ↦ sinWeightUpper {P} 100 (cosWord {P} thetaWords) b)"
                  f"\n    guardBit")
    write(os.path.join(out, "InteractionRows.lean"), HEADER + f"""public import {PKG}.Synthetic.InteractionBounds
public import CAS.Numerics.Tactic
meta import {PKG}.Synthetic.InteractionBounds

/-!
# The row checks of the small interaction rule

Both halves of every `β` row `a ≤ {N}` pass `interactionShardCheck` with their stored bounds
(`cega [fast]`).
-/

@[expose] public section

namespace {NS}

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank

theorem shardLo_check : ∀ a : Fin {N + 1}, interactionShardCheck {shard_args} a 0 {h0}
    (rowBoundLo a) = true := by
  cega [fast, batch := 1]

theorem shardHi_check : ∀ a : Fin {N + 1}, interactionShardCheck {shard_args} a {h0}
    {P + 1 - h0} (rowBoundHi a) = true := by
  cega [fast, batch := 1]

end {NS}
""")
    lam_txt = f"(4 * (2 * {L}) * (2 * {L} + 1) : ℕ)"
    write(os.path.join(out, "Interaction.lean"), HEADER + f"""public import {PKG}.Synthetic.InteractionChecks
public import {PKG}.Synthetic.InteractionRows
public import NavierStokes.Nonuniqueness.Profile.Certificates.AngularConversionRows

/-!
# The interaction energy of the small family

The checks of the tables and of the {N + 1} rows give, through
`sum_integral_interaction_le_of_shardChecks`, the bound `synthetic_interaction_le` of the
interaction energy of the two fields of `field`, with the trapezoid sum `rowBoundTotal` of the
row bounds and the polynomial error `δ = {delta_num} / 10^30` (about {bound:.6e} in total).
-/

@[expose] public noncomputable section

namespace {NS}

open PDE.Analysis CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank MeasureTheory

theorem synthetic_interaction_le :
    ∑ i, ∑ j, ∫ x, ‖fderiv ℝ (field j).cartesianVelocity x ((field i).cartesianVelocity x)‖ ^ 2 ≤
      {s} ^ 3 * (4 * Real.pi * (√((3141593 * (rowBoundTotal : ℝ) / (4000000 * {N})) /
        ({s} ^ 2 * (({P} : ℝ) * 2 ^ 100 * 2 ^ (372 + 4 * ({D} + 62 + {q}))))) +
        {delta_num} / 10 ^ 30 * √(3 * ({n} : ℝ) ^ 2 * (Real.pi / 2))) ^ 2) := by
  have hcb := fun k hk ↦ NavierStokes.SpectralProfile.centralBinomLiteral_check ⟨k, hk⟩
  have hΘ := angularRowsSound_of_checks (L := {L}) (P := {P}) (lit := thetaWords)
    (w := {p['wE']}) (R := 0) (α := {p['alpha']}) (q := {q}) (w₂ := {w2})
    (t := 2 ^ {t.bit_length() - 1}) (Tn := angularT) (Θ := thetaRows) (fun κ hκ l hl ↦ by
      have := thetaRows_check ⟨{L} * κ + l, by omega⟩
      simp only [show ({L} * κ + l) / {L} = κ by omega, show ({L} * κ + l) % {L} = l by omega]
        at this
      exact this) (nodeRowsSound_nodeWordRow (by norm_num) _) hcb (by norm_num) (by norm_num)
    (wordsSound_of_check (by norm_num) thetaWords_check) (by norm_num)
  have hrows : ∀ j : Fin {n}, FieldRows (field j) {D} {w1} {p['d']} (radRows j) (polRows j)
      (swRows j) := fun j ↦ fieldRows_of_check (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        (fieldRows_check j)
  refine sum_integral_interaction_le_of_shardChecks field (s := {s}) (by norm_num)
    (fun _ ↦ rfl) (N := {N}) (P := {P}) (by norm_num) (by norm_num) (by norm_num)
    (wordsSound_of_check (by norm_num) betaWords_check)
    (wordsSound_of_check (by norm_num) thetaWords_check) hrows hΘ (by norm_num) (by norm_num)
    (Wden := ({P} : ℝ) * 2 ^ 100) (by positivity)
    (fun b ↦ quarterSinWeight_le_wordWeight (by norm_num)
      (wordsSound_of_check (by norm_num) thetaWords_check) b)
    (g := guardBit) (fun k hk ↦ by interval_cases k <;> decide)
    (h₀ := {h0}) (by norm_num) (boundLo := rowBoundLo) (boundHi := rowBoundHi)
    (fun a ha ↦ shardLo_check ⟨a, by omega⟩) (fun a ha ↦ shardHi_check ⟨a, by omega⟩)
    (ef := fun v ↦ (coeffBound : ℝ) / 2 ^ {D} * (1 / 2 ^ 62 * (angularT (factorAngular v) : ℝ) +
      (1 + 1 / 2 ^ 62) * ((angularT (factorAngular v) : ℝ) / 2 ^ 62 +
        2 * (({lam_txt} : ℕ) : ℝ) / 2 ^ {q} + 2 * ({L} + 1) * (2 ^ angularShift 0
          (factorAngular v) - 1) / 2 ^ angularDenExp {L} (factorAngular v))))
    (fun j v ↦ factorError_le_of_check (hrows j) (coeffSum_check j)
      (fun κ ↦ Nat.cast_nonneg _) (fun κ ↦ add_nonneg (by positivity) (div_nonneg
        (mul_nonneg (by positivity) (sub_nonneg.mpr (one_le_pow₀ (by norm_num))))
        (by positivity))) v)
    (δ := {delta_num} / 10 ^ 30) (by norm_num) ?_
    (sum_quarterTrapezoidWeight_mul_le (bound := fun a ↦ rowBoundLo a + rowBoundHi a)
      (by norm_num) rowBound_sum)
  intro k
  fin_cases k <;>
    norm_num [pairPolyErr, interactionPoly, prodErr, interactionX, interactionE, guardBit,
      coeffBound, angularT, factorAngular, transportIndex, slotBias, angularShift, angularDenExp]

end {NS}
""")
    print(json.dumps(dict(rows=len(rows), BT=BT, C=C, Tn=Tn, guards=guards, w2=w2, t=t,
                          delta=float(delta_exact), Q=float(Q), bound=bound)))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("stage", choices=["tables", "certificate"])
    ap.add_argument("--out", required=True)
    ap.add_argument("--probe")
    ap.add_argument("--probe-output")
    args = ap.parse_args()
    if args.stage == "tables":
        stage_tables(args, P_SYN)
    else:
        args.probe = args.probe_output
        stage_certificate(args, P_SYN)


if __name__ == "__main__":
    main()
