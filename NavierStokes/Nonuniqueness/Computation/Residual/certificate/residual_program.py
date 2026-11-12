# generator of Profile/ResidualProgram.lean: the per-row program and its 26 factor-row bounds
import sys
import os
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.join(HERE, *(['..'] * 7))
BOUNDS = os.environ.get('RESIDUAL_BOUNDS', os.path.join(HERE, 'bounds'))
sys.path.insert(0, HERE)
from residual_tables import FACT, TH, KK, ROWS, spec_def, row_def, DEFS

APPROX = {
 0: ("approxEval_radial", "(radialTable {a})"),
 1: ("approxEval_dβ_radial", "((radialTable {a}).dβ)"),
 2: ("approxEval_dβ_dβ_radial", "((radialTable {a}).dβ.dβ)"),
 3: ("approxEval_dθ_radial", "((radialTable {a}).dθ)"),
 4: ("approxEval_divSinβ_radial", "(divSinβ (radialTable {a}))"),
 5: ("approxEval_dθ_divSinβ_radial", "((divSinβ (radialTable {a})).dθ)"),
 6: ("approxEval_radialDθDivSinβθ", "(divSinθ (divSinβ (radialTable {a})).dθ)"),
 7: ("approxEval_dθ_radialDθDivSinβθ", "((divSinθ (divSinβ (radialTable {a})).dθ).dθ)"),
 8: ("approxEval_polar", "(polarTable {a})"),
 9: ("approxEval_dβ_polar", "((polarTable {a}).dβ)"),
 10: ("approxEval_dβ_dβ_polar", "((polarTable {a}).dβ.dβ)"),
 11: ("approxEval_dθ_polar", "((polarTable {a}).dθ)"),
 12: ("approxEval_polarDivSinβθ", "(divSinθ (divSinβ (polarTable {a})))"),
 13: ("approxEval_dθ_polarDivSinβθ", "((divSinθ (divSinβ (polarTable {a}))).dθ)"),
 14: ("approxEval_dθ_dθ_polarDivSinβθ", "((divSinθ (divSinβ (polarTable {a}))).dθ.dθ)"),
 15: ("approxEval_swirl", "(swirlTable {a})"),
 16: ("approxEval_dβ_swirl", "((swirlTable {a}).dβ)"),
 17: ("approxEval_dβ_dβ_swirl", "((swirlTable {a}).dβ.dβ)"),
 18: ("approxEval_dθ_swirl", "((swirlTable {a}).dθ)"),
 19: ("approxEval_swirlDivSinθ", "(divSinθ (swirlTable {a}))"),
 20: ("approxEval_swirlDivSinβθ", "(divSinθ (divSinβ (swirlTable {a})))"),
 21: ("approxEval_dθ_swirlDivSinβθ", "((divSinθ (divSinβ (swirlTable {a}))).dθ)"),
 22: ("approxEval_dθ_dθ_swirlDivSinβθ", "((divSinθ (divSinβ (swirlTable {a}))).dθ.dθ)"),
 23: ("approxEval_pressure", "(pressureTable {a})"),
 24: ("approxEval_dβ_pressure", "((pressureTable {a}).dβ)"),
 25: ("approxEval_dθ_pressure", "((pressureTable {a}).dθ)"),
}
APART = {
 "Sin": "betaModesOf N lit j 1 (2 * ↑m + 1)",
 "Cos": "betaModesOf N lit j 0 (2 * ↑m + 1)",
 "DCos": "derivModes (betaModesOf N lit j) 1 (2 * ↑m + 1)",
 "DSinNeg": "derivModes (betaModesOf N lit j) 0 (2 * ↑m + 1)",
 "DDSin": "derivModes (derivModes (betaModesOf N lit j)) 1 (2 * ↑m + 1)",
 "Q": "divSinModes (betaModesOf N lit j) 1 (2 * ↑m + 1)",
}
ARRAY = {"rad": ("rowArray M radRow", "hrad", "M"), "pol": ("rowArray (M + 1) polRow", "hpol", "M + 1"),
         "sw": ("rowArray M swRow", "hsw", "M"), "pr": ("rowArray M prRow", "hpr", "M")}

def cbound(e):
    if "k" not in e: return "by norm_num"
    if "^" in e: return "by nlinarith"
    return "by omega"

def table(t):
    idx, name, data, beta, th = FACT[t]
    return APPROX[t][1].format(a="(" + ARRAY[data][0] + ")")

def factor_thm(t):
    idx, name, data, beta, th = FACT[t]
    kk, cp, cn, Gk, g = TH[th]
    arr, hrow, Mp = ARRAY[data]
    lem = APPROX[t][0]
    Mpp = "(M + 1)" if data == "pol" else "M"
    tl = f"    |{table(t)}.approxEval (betaModesOf N lit j)"
    if len(tl) > 100:
        tl = f"    |{table(t)}.approxEval\n        (betaModesOf N lit j)"
    hmle = "(Nat.lt_succ_iff.mp m.isLt)" if data == "pol" else "m.isLt.le"
    hRmle = "(Nat.lt_succ_iff.mp hm)" if data == "pol" else "hm.le"
    hRb = "hRb" if data == "pol" else "(mul_lt_of_succ_mul_lt hRb)"
    if beta in ("Sin", "Cos"):
        hbeta = f"betaCoef{beta}_sub (N := N) (M := M) (lit := lit) (m : ℕ) j"
        hR = f"fun m _ ↦ natAbs_betaCoef{beta}_sub_le (N := N) (lit := lit) (M := M) (Nat.zero_le _) j"
        # placeholder replaced below
        hR = None
    elif beta == "Q":
        hbeta = f"betaCoefQ_sub (N := N) (lit := lit) hM {hmle} j"
    else:
        hbeta = f"betaCoef{beta}_sub (N := N) (lit := lit) {hmle} j"
    if beta == "Q":
        hR = f"fun m hm ↦ natAbs_betaCoefQ_sub_le hM {hRmle} j"
    else:
        hR = f"fun m hm ↦ natAbs_betaCoef{beta}_sub_le {hRmle} j"
    hMarg = " (hM : M < 2 ^ 14)" if beta == "Q" else ""
    glit = "Or.inl rfl" if Gk == "Cos" else "Or.inr rfl"
    return f"""
set_option exponentiation.threshold 1024 in
/-- The packed row of factor {t} is within `2 ^ -156` of its table with replaced modes. -/
theorem abs_approxEval_sub_residualFactorRow_{t} {{N M lit : ℕ}}{hMarg}
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98) {{radRow polRow swRow prRow : ℕ → ℕ}}
    ({hrow} : PackedRows {Mpp} {ARRAY[data][0].split()[-1]}) (j : ℕ) {{n : ℕ}} (hn : n < 613) :
{tl}
        (betaModesOf 612 trigTableLiteral612 n) -
      (signedSlot 352 n (residualFactorRow N M lit radRow polRow swRow prRow j {t}) : ℝ) / 2 ^ 244| ≤
      1 / 2 ^ 156 := by
  rw [residualFactorRow_{t}]
  refine abs_sub_factorRow_{kk}_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) ({glit})
    (fun k hk ↦ by omega) _ hn ?_ {hrow}.1 {hrow}.2
    ({hR}) {hRb}
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le ({cbound(cp)}) ({cbound(cn)}))
  rw [{lem} ({arr}), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := thetaForm_{th} l hn
  simp only at hθ
  have hβ := {hbeta}
  rw [cast_rowArray, hθ, show {APART[beta]} =
    ((betaCoef{beta} N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring
"""

def memo_text():
    t = """/-- The stored node row `g` of the cosines in `θ`. -/
def storedThetaCosRow (g : ℕ) : ℕ := slot (352 * 613) g thetaCosLiteral

/-- The stored node row `g` of the sines in `θ`. -/
def storedThetaSinRow (g : ℕ) : ℕ := slot (352 * 613) g thetaSinLiteral

"""
    for name, n in [("storedThetaCosRow", "302"), ("storedThetaSinRow", "302"),
                    ("thetaConvRow", "150"), ("quotientConversionRow150", "150"),
                    ("thetaSwirlRow", "150"), ("thetaIdentityRow", "150")]:
        t += f"""/-- The rows `{name}` below `{n}` as an array, for compiled code. -/
def {name}Array : Array ℕ :=
  Array.ofFn (n := {n}) fun i ↦ {name} i

/-- `{name}` read from the array below `{n}`. -/
def {name}Fast (i : ℕ) : ℕ :=
  if h : i < {name}Array.size then {name}Array[i]
  else {name} i

/-- Compiled code reads `{name}` from the array; kernel checks are unchanged. -/
@[csimp] theorem {name}_eq_{name}Fast :
    @{name} = @{name}Fast := by
  funext i
  unfold {name}Fast
  split_ifs with h
  · simp [{name}Array]
  · rfl

"""
    return t

FASTROW = """
/-- The factors whose `β` coefficients are the quotients by `sin β`. -/
def residualFactorIsQ (t : ℕ) : Bool :=
  [4, 5, 6, 7, 12, 13, 14, 20, 21, 22].contains t

/-- The factor row `t` with the quotient coefficients read from a given prefix row `P`. -/
@[noinline] def residualFactorRowOfPrefix (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ)
    (j t P : ℕ) : ℕ :=
  let s := residualFactorSpec N M lit radRow polRow swRow prRow j t
  factorRow 224 150 s.rows (betaBias M)
    (if residualFactorIsQ t then betaCoefQOfPrefix M P else s.coef) s.data s.width s.count
    s.conv s.shift 352 613 (2 ^ 272) s.cp s.cn s.node

/-- `residualFactorRow` with the prefix row of the quotient coefficients computed once and
passed as a value, for compiled code. -/
def residualFactorRowFast (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (j t : ℕ) : ℕ :=
  residualFactorRowOfPrefix N M lit radRow polRow swRow prRow j t
    (if residualFactorIsQ t then betaQuotientPrefix N M lit j else 0)

/-- Compiled code evaluates `residualFactorRow` as `residualFactorRowFast`; proofs and kernel
checks are unchanged. -/
@[csimp] theorem residualFactorRow_eq_residualFactorRowFast :
    @residualFactorRow = @residualFactorRowFast := by
  funext N M lit radRow polRow swRow prRow j t
  unfold residualFactorRowFast residualFactorRowOfPrefix
  split_ifs with h
  · have ht : t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 20 ∨ t = 21 ∨
        t = 22 := by simpa [residualFactorIsQ] using h
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rfl
"""

HEADER = """/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.ResidualFactorBounds
public import NavierStokes.Nonuniqueness.Profile.ResidualFactorModes

/-!
# The per-row program of the residual rule

At the `β` node `j` the program evaluates each of the 26 factors of the node formula at the
613 nodes in `θ` as one packed number (`residualFactorRow`): the parameters of the three-stage
sum `factorRow` are selected by the factor index (`residualFactorSpec`), the `β` coefficients
are read from the stored trigonometric words, the data rows are those of the candidate and the
conversion and node rows are the stored `θ` tables. Every slot of the result is within
`2 ^ -156` of the factor table of the data arrays evaluated with the stored modes in `β` and
`θ` (`abs_approxEval_sub_residualFactorRow_0` to `_25`). The statements hold for every number
of modes `M < 2 ^ 14` with `(M + 1) (2M + 1)^2 2^63 < 2^98`, every `β` node count and every data
rows whose slots are bounded by `2 ^ 125` (`PackedRows`).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset CompactifiedTrig

"""

PRE = """/-- The coefficient array of `M'` packed data rows of 150 slots of width 224 over `2 ^ 120`. -/
def rowArray (M' : ℕ) (row : ℕ → ℕ) (m : Fin M') (l : Fin 150) : ℚ :=
  (signedSlot 224 l (row m) : ℚ) / 2 ^ 120

theorem cast_rowArray {M' : ℕ} {row : ℕ → ℕ} (m : Fin M') (l : Fin 150) :
    ((rowArray M' row m l : ℚ) : ℝ) = (signedSlot 224 l (row m) : ℝ) / 2 ^ 120 := by
  simp [rowArray]

/-- `M'` packed data rows of 150 slots of width 224, with slots bounded by `2 ^ 125`. -/
def PackedRows (M' : ℕ) (row : ℕ → ℕ) : Prop :=
  (∀ m < M', row m < 2 ^ (224 * 150)) ∧
    ∀ m < M', ∀ l < 150, (signedSlot 224 l (row m)).natAbs ≤ 2 ^ 125

/-- The check of `PackedRows`. -/
def packedRowsCheck (M' : ℕ) (row : ℕ → ℕ) : Bool :=
  natAll M' fun m ↦ Nat.blt (row m) (2 ^ (224 * 150)) &&
    natAll 150 fun l ↦ Nat.ble (slotAbs 224 l (row m)) (2 ^ 125)

theorem packedRows_of_check {M' : ℕ} {row : ℕ → ℕ} (h : packedRowsCheck M' row = true) :
    PackedRows M' row := by
  refine ⟨fun m hm ↦ ?_, fun m hm l hl ↦ ?_⟩
  · have h1 := natAll_spec h hm
    simp only [Bool.and_eq_true] at h1
    exact Nat.blt_eq.mp h1.1
  · have h1 := natAll_spec h hm
    simp only [Bool.and_eq_true] at h1
    have h2 : slotAbs 224 l (row m) ≤ 2 ^ 125 := Nat.le_of_ble_eq_true (natAll_spec h1.2 hl)
    have h3 := cast_slotAbs 224 l (row m)
    rw [Int.abs_eq_natAbs] at h3
    have h4 : slotAbs 224 l (row m) = (signedSlot 224 l (row m)).natAbs := by exact_mod_cast h3
    omega

{MEMO}theorem mul_lt_of_succ_mul_lt {M R K : ℕ} (h : (M + 1) * R < K) : M * R < K :=
  lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ M)) h

"""

if __name__ == "__main__":
    import subprocess
    defs = subprocess.run(["python3", os.path.join(HERE, "residual_tables.py")],
                          capture_output=True, text=True).stdout
    out = HEADER + PRE.replace("{MEMO}", memo_text()) + defs.rstrip("\n") + "\n"
    out += FASTROW
    for t in range(26):
        out += factor_thm(t)
    out += "\nend NavierStokes.SpectralProfile\n"
    open(sys.argv[1], "w").write(out)
