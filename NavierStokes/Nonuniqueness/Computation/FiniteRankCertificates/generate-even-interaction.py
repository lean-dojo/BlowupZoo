#!/usr/bin/env python3
"""Writes the Lean modules of the interaction certificate of the stored even fields.

The fields are `storedEvenField j` (the stored arrays of FiniteRank/finite-rank-fields.py); the
certificate bounds their interaction energy with the Laurent program `evenKernel` and transfers it
to `frozenEvenFields`.

Stage `tables` writes the wide data rows (chunks of 32 rows computed during elaboration from
`storedEvenTables`) and the angular rows (chunks of 8 rows computed by `angularChunkBuild`).
Stage `fields` writes the checks of the data rows and of the angular rows (`Fields.lean`).
Stage `words` writes a Lean probe that prints the words of `trigTableLiteral606`; stage `laurent`
reads its output, recomputes every integer of the program exactly (laurent_interaction.py) and
writes the node terms, the coefficient row checks, the row bounds and the 607 row checks, and
prints the constants of `EvenInteraction/Final.lean`.

Usage:
  generate-even-interaction.py tables --out DIR
  generate-even-interaction.py fields --out DIR
  generate-even-interaction.py words --out FILE.lean   (then: lake env lean FILE.lean > WORDS)
  generate-even-interaction.py laurent --out DIR --words WORDS [--procs 4] [--terms]
  (DIR is Profile/FiniteRank/EvenInteraction; --terms rewrites Laurent/NodeIdentity.lean and
  Laurent/RowProgram.lean)
"""
import argparse
import glob
import importlib.util
import json
import math
import os
import re
import sys
import textwrap
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("gi", os.path.join(HERE, "generate-interaction.py"))
gi = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gi)
sys.path.insert(0, HERE)
import laurent_interaction as LI  # noqa: E402

PKG = "NavierStokes.Nonuniqueness.Profile.FiniteRank"
MOD = PKG + ".EvenInteraction"
NS = "NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction"
HEADER = gi.HEADER
n, M, L, N, P, D = 19, 300, 150, 606, 612, 36
w1, d, q = 127, 2 ** 44, 82
CH, TCH = 32, 8
RSHIFT = 400
GROUPS = [range(0, 5), range(5, 10), range(10, 15), range(15, 19)]
s = 22


def theorem_doc(text):
    """Wrap a declaration docstring without splitting inline code."""
    parts = text.split('`')
    for i in range(1, len(parts), 2):
        parts[i] = parts[i].replace(' ', '\u00a0')
    text = '`'.join(parts)
    return textwrap.fill(f'/-- {text} -/', 100, break_long_words=False,
                         break_on_hyphens=False).replace('\u00a0', ' ') + '\n'


def params():
    rho = 2 ** gi.rho_needed(L).bit_length()
    Tn = [gi.angular_T(L, k) for k in range(7)]
    t = 2 ** (q + max(Tn).bit_length() + 1)
    r = (2 * M + 2) * 2 ** 63
    assert 2 * (M + 1) * r * d < 2 ** w1
    w2 = (2 * L * ((M + 1) * r * d) * t).bit_length() + 1
    wE = (2 * (L + 1) * rho * 2 ** 63).bit_length() + 1
    return dict(rho=rho, alpha=rho, Tn=Tn, t=t, w2=w2, wE=wE)


def write(path, text):
    gi.write(path, text)


def wrap_list(items, indent="    "):
    """A Lean list literal of the names `items`, wrapped below 100 characters."""
    lines, cur = [], "["
    for k, it in enumerate(items):
        piece = it + ("," if k + 1 < len(items) else "]")
        if len(indent) + len(cur) + len(piece) + 1 > 98:
            lines.append(cur.rstrip())
            cur = ""
        cur += piece + " "
    lines.append(cur.rstrip())
    return ("\n" + indent).join(lines)


def stage_tables(args):
    p = params()
    out = args.out
    os.makedirs(out, exist_ok=True)
    nchunks = {0: -(-M // CH), 1: -(-(M + 1) // CH), 2: -(-M // CH)}
    for g, js in enumerate(GROUPS):
        body = []
        for j in js:
            for A in range(3):
                for c in range(nchunks[A]):
                    body.append(f"/-- Rows `{CH * c}` to `{CH * c + CH - 1}` of array `{A}` of field `{j}`. -/\n"
                                f"def wideChunk{j:02d}_{A}_{c} : ℕ :=\n"
                                f"  nat_literal% (storedWideChunk {w1} {D} storedEvenTables{j:02d} {A} {c})\n")
            lists = []
            for A in range(3):
                lists.append(wrap_list([f"wideChunk{j:02d}_{A}_{c}" for c in range(nchunks[A])]))
            body.append(f"/-- The chunks of the arrays of field `{j}`. -/\n"
                        f"def wideChunks{j:02d} (A : ℕ) : List ℕ :=\n"
                        f"  cond (Nat.beq A 0)\n    {lists[0]}\n"
                        f"    (cond (Nat.beq A 1)\n    {lists[1]}\n    {lists[2]})\n")
        write(os.path.join(out, f"WideRows{g}.lean"), HEADER + f"""public import {PKG}.InteractionStored
public import CAS.Numerics.NatLiteral
meta import {PKG}.InteractionStored

/-!
# Wide data rows of the stored even fields {js.start} to {js.stop - 1}

The radial, polar and swirl rows of `storedWideRow` on the grid `2^{D}`, in slots of {w1} bits, by
chunks of {CH} rows computed during elaboration.
-/

@[expose] public section

namespace {NS}

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank

""" + "\n".join(body) + f"\nend {NS}\n")
    disp = "\n".join(f"  cond (Nat.beq j {j}) (wideChunks{j:02d} A) <|" for j in range(n - 1))
    disp += f"\n  wideChunks{n - 1:02d} A"
    write(os.path.join(out, "WideRows.lean"), HEADER + "".join(
        f"public import {MOD}.WideRows{g}\n" for g in range(len(GROUPS))) + f"""
/-!
# The wide data rows of the stored even fields

Row `m` of array `A` of field `j` is slot `m % {CH}` of chunk `m / {CH}`.
-/

@[expose] public section

namespace {NS}

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank

/-- The chunks of array `A` of field `j`. -/
def wideChunks (j A : ℕ) : List ℕ :=
{disp}

/-- Row `m` of array `A` of field `j`. -/
def wideRow (j A m : ℕ) : ℕ := slot ({w1} * 150) (m % {CH}) ((wideChunks j A).getD (m / {CH}) 0)

/-- The radial rows. -/
def evenRad (j m : ℕ) : ℕ := wideRow j 0 m

/-- The polar rows. -/
def evenPol (j m : ℕ) : ℕ := wideRow j 1 m

/-- The swirl rows. -/
def evenSw (j m : ℕ) : ℕ := wideRow j 2 m

end {NS}
""")
    w2, wE, alpha = p["w2"], p["wE"], p["alpha"]
    tch = -(-L // TCH)
    for k in range(7):
        body = []
        for c in range(tch):
            cnt = min(TCH, L - TCH * c)
            body.append(f"/-- Angular rows `{TCH * c}` to `{TCH * c + cnt - 1}` of kind `{k}`. -/\n"
                        f"def thetaChunk{k}_{c} : ℕ :=\n"
                        f"  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 {q} {w2} {k} "
                        f"{TCH * c} {cnt})\n")
        body.append(f"/-- The chunks of kind `{k}`. -/\n"
                    f"def thetaChunks{k} : List ℕ :=\n  " +
                    wrap_list([f"thetaChunk{k}_{c}" for c in range(tch)], indent="  ") + "\n")
        write(os.path.join(out, f"ThetaRows{k}.lean"), HEADER + f"""public import {PKG}.InteractionStored
public import CAS.Numerics.NatLiteral
meta import {PKG}.InteractionStored

/-!
# The angular rows of kind {k} at the nodes of the residual rule in `θ`

The rows of `angularChunkBuild` for the indices `l < 150` at the nodes `b π / 1224`, `b ≤ 612`,
in slots of {w2} bits, by chunks of {TCH} rows computed during elaboration.
-/

@[expose] public section

namespace {NS}

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank NavierStokes.SpectralProfile

""" + "\n".join(body) + f"\nend {NS}\n")
    disp = "\n".join(f"  cond (Nat.beq κ {k}) thetaChunks{k} <|" for k in range(6)) + "\n  thetaChunks6"
    write(os.path.join(out, "ThetaRows.lean"), HEADER + "".join(
        f"public import {MOD}.ThetaRows{k}\n" for k in range(7)) + f"""
/-!
# The angular rows at the nodes of the residual rule in `θ`

The angular row of kind `κ` and index `l` is slot `l % {TCH}` of chunk `l / {TCH}`.
-/

@[expose] public section

namespace {NS}

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank

/-- The chunks of kind `κ`. -/
def thetaChunks (κ : ℕ) : List ℕ :=
{disp}

/-- The angular row of kind `κ` and index `l`. -/
def thetaRow (κ l : ℕ) : ℕ := slot ({w2} * 613) (l % {TCH}) ((thetaChunks κ).getD (l / {TCH}) 0)

end {NS}
""")
    print(json.dumps(dict(w2=p["w2"], wE=p["wE"], Tn=p["Tn"], t_bits=p["t"].bit_length())))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("stage", choices=["tables", "fields", "words", "laurent"])
    ap.add_argument("--out", required=True)
    ap.add_argument("--words")
    ap.add_argument("--procs", type=int, default=4)
    ap.add_argument("--terms", action="store_true")
    args = ap.parse_args()
    if args.stage == "tables":
        stage_tables(args)
    elif args.stage == "fields":
        stage_fields(args)
    elif args.stage == "words":
        LI.write_words_probe(args.out)
    else:
        stage_laurent(args)


# ---------------------------------------------------------------- data and angular checks
DATA = os.path.join(HERE, "..", "FiniteRank", "Data", "Even")


def coeff_bound():
    best = 0
    for j in range(n):
        f = json.load(open(os.path.join(DATA, f"j{j:02d}.json")))
        pr, ps = f["precision"]["u1"], f["precision"]["u3"]
        rad = [[f["u1"][m * L + l] * 2 ** (D - pr) for l in range(L)] for m in range(M)]
        sw = [[f["u3"][m * L + l] * 2 ** (D - ps) for l in range(L)] for m in range(M)]
        r = lambda k, l: rad[k][l] if 0 <= k < M else 0
        pol = [[-(6 * r(m, l) + ((2 * m + 1) * r(m - 1, l) if m >= 1 else 0)
                  - (2 * m + 3) * r(m + 1, l)) for l in range(L)] for m in range(M + 1)]
        assert max(abs(v) for row in pol for v in row) <= d
        best = max(best, gi.coeff_sum(rad, M), gi.coeff_sum(pol, M + 1), gi.coeff_sum(sw, M))
    return best


def stage_fields(args):
    p = params()
    out = args.out
    w2, Tn, t = p["w2"], p["Tn"], p["t"]
    tb = t.bit_length() - 1
    C = coeff_bound()
    # modules
    write(os.path.join(out, "Bounds.lean"), HEADER + f"""public import {MOD}.WideRows
public import {MOD}.ThetaRows
public import NavierStokes.Nonuniqueness.Profile.ResidualWeights

/-!
# The stored bounds of the stored even fields

The bounds of the angular parts (`angularT`) and of the weighted coefficient sums of the fields
(`coeffBound`).
-/

@[expose] public section

namespace {NS}

/-- The bounds of the angular parts. -/
def angularT (κ : ℕ) : ℕ :=
  List.getD [{", ".join(str(x) for x in Tn)}] κ 0

/-- The bound of the weighted coefficient sums. -/
def coeffBound : ℕ := {C}

end {NS}
""")
    for j in range(n):
        write(os.path.join(out, f"FieldWide{j:02d}.lean"), HEADER + f"""public import {MOD}.Bounds
public import CAS.Numerics.Tactic
meta import {MOD}.Bounds

/-!
# The scaled numerators and coefficient sums of the stored even field {j}

The wide rows hold the scaled numerators of `storedEvenTables {j}` and have weighted coefficient
sums at most `coeffBound` (`cega [fast]`).
-/

@[expose] public section

namespace {NS}

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank

{theorem_doc(
    f'The radial and swirl rows of stored even field `{j}` contain its numerators rescaled to '
    f'`2^{D}` in signed {w1}-bit slots.')}theorem storedWide_check{j:02d} :
    storedWideCheck {w1} {D} (storedEvenTables {j}) (evenRad {j}) (evenSw {j}) = true := by
  cega [fast]

{theorem_doc(
    f'For stored even field `{j}`, each radial, overwritten polar and swirl array has weighted '
    f'absolute numerator sum at most `coeffBound`, with radial weights `2m + 2`.')}theorem coeffSum_check{j:02d} :
    coeffSumCheck {M} {L} {w1} coeffBound (evenRad {j}) (evenPol {j}) (evenSw {j}) = true := by
  cega [fast]

end {NS}
""")
        write(os.path.join(out, f"FieldStencil{j:02d}.lean"), HEADER + f"""public import {MOD}.Bounds
public import CAS.Numerics.Tactic
meta import {MOD}.Bounds

/-!
# The data rows of the stored even field {j}

The wide rows pass `fieldRowsCheck`: sizes, slot bounds and the polar rows as the stencil of
the radial rows (`cega [fast]`).
-/

@[expose] public section

namespace {NS}

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank

{theorem_doc(
    f'The {M} radial and swirl rows and {M + 1} polar rows of stored even field `{j}` fit '
    f'{L} signed {w1}-bit slots, have absolute entries at most `2^44`, and satisfy the polar '
    f'overwrite stencil of the radial coefficients.')}theorem fieldRows_check{j:02d} :
    fieldRowsCheck {M} {L} {w1} (2 ^ 44) (evenRad {j}) (evenPol {j}) (evenSw {j}) = true := by
  cega [fast]

end {NS}
""")
    parts, per = 15, 70
    for c in range(parts):
        write(os.path.join(out, f"ThetaChecks{c:02d}.lean"), HEADER + f"""public import {MOD}.Bounds
public import CAS.Numerics.Tactic
meta import {MOD}.Bounds

/-!
# The checks of the angular rows {c * per} to {c * per + per - 1}

Every angular row of the index range passes `angularRowCheck` against the stored words of the
rule in `θ` (`cega`, in the kernel).
-/

@[expose] public section

namespace {NS}

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank NavierStokes.SpectralProfile

{theorem_doc(
    f'For `{c * per} ≤ i < {(c + 1) * per}`, angular row `(i / {L}, i % {L})` fits its '
    f'{P + 1} slots and coefficient budgets, and each value is within two integer units of '
    f'the truncated angular combination at scale `2^{q}`.')}theorem thetaRows_range{c:02d} : RangeAll (fun i : Fin {7 * L} ↦ angularRowCheck {L} {P} 352
    {RSHIFT} (2 ^ 230) (angularT (i / {L})) {q} {w2} (2 ^ {tb}) (i / {L}) (i % {L})
    (thetaRow (i / {L}) (i % {L})) thetaNodeRow = true) {c * per} {per} := by
  unfold RangeAll
  cega [batch := 10]

end {NS}
""")
    def join_proof(names, final):
        """A tactic proof joining consecutive ranges level by level with `rangeAll_append`."""
        lines, level, cur = [], 0, list(names)
        while len(cur) > 1:
            nxt = []
            for i in range(0, len(cur) - 1, 2):
                h = f"h{level}_{i // 2}"
                lines.append(f"  have {h} := rangeAll_append {cur[i]} {cur[i + 1]}")
                nxt.append(h)
            if len(cur) % 2:
                nxt.append(cur[-1])
            cur, level = nxt, level + 1
        lines.append(f"  exact {final} {cur[0]}")
        return "\n".join(lines)
    write(os.path.join(out, "ThetaChecks.lean"), HEADER + "".join(
        f"public import {MOD}.ThetaChecks{c:02d}\n" for c in range(parts)) + f"""
/-!
# The checks of all angular rows

The ranges of the angular row checks join to all `7 · {L}` rows.
-/

@[expose] public section

namespace {NS}

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank NavierStokes.SpectralProfile

{theorem_doc(
    f'All {7 * L} angular rows of the seven kinds on {P + 1} θ nodes satisfy their slot and '
    f'coefficient budgets and the two-unit approximation test at scale `2^{q}`.')}theorem thetaRows_check : ∀ i : Fin {7 * L}, angularRowCheck {L} {P} 352 {RSHIFT} (2 ^ 230)
    (angularT (i / {L})) {q} {w2} (2 ^ {tb}) (i / {L}) (i % {L})
    (thetaRow (i / {L}) (i % {L})) thetaNodeRow = true := by
{join_proof([f"thetaRows_range{c:02d}" for c in range(parts)], "forall_of_rangeAll")}

end {NS}
""")
    lam_txt = f"(4 * (2 * {L}) * (2 * {L} + 1) : ℕ)"
    fin_cases = "\n".join(f"  · exact fieldRows_storedEvenField storedWide_check{j:02d} fieldRows_check{j:02d}"
                          for j in range(n))
    coeff_cases = "\n".join(f"  · exact coeffSum_check{j:02d}" for j in range(n))
    write(os.path.join(out, "Fields.lean"), HEADER + "".join(
        f"public import {MOD}.FieldWide{j:02d}\npublic import {MOD}.FieldStencil{j:02d}\n"
        for j in range(n)) + f"""public import {MOD}.ThetaChecks
public import NavierStokes.Nonuniqueness.Profile.Certificates.AngularConversionRows

/-!
# The data rows and the angular rows of the even fields

The checks of the data rows give `FieldRows` of every stored even field (`fieldRows`) and the
bound of their weighted coefficient sums (`coeffSum`); the checks of the angular rows give
`AngularRowsSound` of the stored rows `thetaRow` on the rule `P = {P}` (`evenAngularRowsSound`).
-/

@[expose] public noncomputable section

namespace {NS}

open PDE.Analysis CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.SpectralProfile MeasureTheory

{theorem_doc(
    f'Every stored even field is represented by its radial, polar and swirl rows at scale '
    f'`2^{D}`, in {w1}-bit slots with absolute numerator bound `2^44`.')}theorem fieldRows (j : Fin {n}) : FieldRows (storedEvenField j) {D} {w1} (2 ^ 44) (evenRad j)
    (evenPol j) (evenSw j) := by
  fin_cases j
{fin_cases}

{theorem_doc(
    'Every stored even field has radial, polar and swirl weighted absolute numerator sums at '
    'most `coeffBound`, with weights `2m + 2`.')}theorem coeffSum (j : Fin {n}) :
    coeffSumCheck {M} {L} {w1} coeffBound (evenRad j) (evenPol j) (evenSw j) = true := by
  fin_cases j
{coeff_cases}

set_option exponentiation.threshold 4096 in
/-- The angular rows of the even fields on the rule `P = {P}`. -/
theorem evenAngularRowsSound : AngularRowsSound {L} {P} {q} {w2} (2 ^ {tb})
    (fun κ ↦ (angularT κ : ℝ))
    (fun κ ↦ (angularT κ : ℝ) / 2 ^ 62 + 2 * ({lam_txt} : ℝ) / 2 ^ {q} +
      2 * ({L} + 1) * (2 ^ angularShift {RSHIFT} κ - 1) / 2 ^ angularDenExp {L} κ) thetaRow := by
  have hcb := fun k hk ↦ NavierStokes.SpectralProfile.centralBinomLiteral_check ⟨k, hk⟩
  exact angularRowsSound_of_checks (L := {L}) (P := {P}) (lit := trigTableLiteral612)
    (w := 352) (R := {RSHIFT}) (α := 2 ^ 230) (q := {q}) (w₂ := {w2}) (t := 2 ^ {tb})
    (Tn := angularT) (Θ := thetaRow) (fun κ hκ l hl ↦ by
      have := thetaRows_check ⟨{L} * κ + l, by omega⟩
      simp only [show ({L} * κ + l) / {L} = κ by omega, show ({L} * κ + l) % {L} = l by omega]
        at this
      exact this) nodeRowsSound_thetaNodeRow hcb (by norm_num) (by norm_num)
      wordsSound_trigTableLiteral612 (by norm_num)

end {NS}
""")


def stage_laurent(args):
    words = [int(x) for x in open(args.words).read().split()]
    assert len(words) == 2 * (4 * N + 1)
    terms = LI.derive_terms()
    if args.terms:
        LI.write_term_modules(os.path.join(args.out, "..", "Laurent"), terms)
    rows = LI.compute_rows(words, terms, args.procs)
    info = LI.write_row_modules(args.out, rows)
    LI.write_lam_modules(args.out)
    d = LI.delta(info["guard"], info["gS"])
    mT, eT = info["BT"]
    Q = Fraction(3141593 * (mT << eT), 4000000 * N) / Fraction(2) ** (376 + 100 + 4 * 40) / 22 ** 2
    sq = math.sqrt(float(Q))
    final = 22 ** 3 * (sq + float(d) * math.sqrt(3 * 361 * math.pi / 2)) ** 2 / (4 * math.pi)
    print(json.dumps(dict(guard=info["guard"], gS=info["gS"], delta=float(d), sqrtQ=sq,
                          modules=info["modules"], final=final, target=0.693 ** 2)))
    # the constants of EvenInteraction/Final.lean
    assert d <= Fraction(1028, 10 ** 9) and sq < 22645826809 / 10 ** 12


if __name__ == "__main__":
    main()
