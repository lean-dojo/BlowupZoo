# generator of Profile/ResidualFactorNormSums.lean
import sys
import os
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.join(HERE, *(['..'] * 7))
BOUNDS = os.environ.get('RESIDUAL_BOUNDS', os.path.join(HERE, 'bounds'))
sys.path.insert(0, HERE)
from residual_tables import FACT
from residual_program import APPROX
from factor_tables import tab

L1 = {t: "l1Norm_" + APPROX[t][0][len("approxEval_"):] + "_le" for t in range(26)}
# beta weight exponent and theta weight (Nat expression in l) per factor
WB = {0: 0, 1: 1, 2: 2, 3: 0, 4: 1, 5: 1, 6: 1, 7: 1, 8: 0, 9: 1, 10: 2, 11: 0, 12: 1, 13: 1,
      14: 1, 15: 0, 16: 1, 17: 2, 18: 0, 19: 0, 20: 1, 21: 1, 22: 1, 23: 0, 24: 1, 25: 0}
# theta factor: (kind of frequency, power, angular)
WT = {0: ("", 0, "rad"), 1: ("", 0, "rad"), 2: ("", 0, "rad"), 3: ("e", 1, "rad"),
      4: ("", 0, "rad"), 5: ("e", 1, "rad"), 6: ("e", 2, "rad"), 7: ("e", 3, "rad"),
      8: ("", 0, "pol"), 9: ("", 0, "pol"), 10: ("", 0, "pol"), 11: ("e", 1, "pol"),
      12: ("e", 1, "pol"), 13: ("e", 2, "pol"), 14: ("e", 3, "pol"),
      15: ("", 0, "one"), 16: ("", 0, "one"), 17: ("", 0, "one"), 18: ("o", 1, "one"),
      19: ("o", 1, "one"), 20: ("o", 1, "one"), 21: ("o", 2, "one"), 22: ("o", 3, "one"),
      23: ("", 0, "one"), 24: ("", 0, "one"), 25: ("z", 1, "one")}

def wbeta(t):
    return {0: "1", 1: "2 * m + 1", 2: "(2 * m + 1) * (2 * m + 1)"}[WB[t]]

def wtheta(t):
    f, p, a = WT[t]
    fr = {"e": "2 * (l + 1)", "o": "2 * l + 1", "z": "2 * l", "": ""}[f]
    ang = {"rad": "radialAngularNumerator l", "pol": "polarAngularNumerator l", "one": ""}[a]
    parts = [f"({fr})"] * p
    if ang: parts.append(ang)
    return " * ".join(parts) if parts else "1"

def gen():
    o = ["""/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.ResidualFactorTables
public import NavierStokes.Nonuniqueness.Profile.ResidualNormWeights

/-!
# The norms of the factor tables as sums over the data rows

The `ℓ¹` bound of each factor table (`ResidualFactorNorms`) is a sum over the coefficients of
`|a m l|` times a weight `w_β(m) w_θ(l)`: a power of `2m + 1` and a power of the angular
frequency times the numerator of the angular norm over `2 ^ 600` for the radial and polar
tables (`residualNormWeightβ`, `residualNormWeightθ`, `residualNormShift`). For the stored data
rows this is the natural-number sum `weightedAbsSum` over `2 ^ (120 + shift)`
(`l1Norm_residualFactorTable_le`), and for arrays within `η` of zero it is at most `η` times
the product of the weight sums over `2 ^ shift` (`l1Norm_residualFactorTable_delta_le`). Both are
computable, so a certificate states them as checked bounds.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset CompactifiedTrig

variable {M : ℕ}

/-- The weight in `m` of the norm of factor `t`. -/
def residualNormWeightβ (t m : ℕ) : ℕ :=
  match t with"""]
    for t in range(26):
        o.append(f"  | {t} => {wbeta(t)}")
    o.append("  | _ => 0\n")
    o.append("""/-- The weight in `l` of the norm of factor `t`, over `2 ^ residualNormShift t`. -/
def residualNormWeightθ (t l : ℕ) : ℕ :=
  match t with""")
    for t in range(26):
        o.append(f"  | {t} => {wtheta(t)}")
    o.append("  | _ => 0\n")
    o.append("""/-- The power of two under the weight in `l`: `600` for the radial and polar factors. -/
def residualNormShift (t : ℕ) : ℕ := if t < 15 then 600 else 0

/-- The number of data rows of factor `t`. -/
def residualNormRows (M t : ℕ) : ℕ := if 8 ≤ t ∧ t < 15 then M + 1 else M

/-- The data rows of factor `t`. -/
def residualNormData (radRow polRow swRow prRow : ℕ → ℕ) (t : ℕ) : ℕ → ℕ :=
  if t < 8 then radRow else if t < 15 then polRow else if t < 23 then swRow else prRow

/-- The numerator of the norm bound of factor `t` over `2 ^ (120 + residualNormShift t)`. -/
def residualNormNumerator (M : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (t : ℕ) : ℕ :=
  weightedAbsSum (residualNormRows M t) 150 224 (residualNormData radRow polRow swRow prRow t)
    (residualNormWeightβ t) (residualNormWeightθ t)

/-- `residualNormNumerator` with the weights in `l` stored in an array and each data row read
once, for compiled code. -/
def residualNormNumeratorFast (M : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (t : ℕ) : ℕ :=
  let a := Array.ofFn (n := 150) fun l ↦ residualNormWeightθ t l
  let row := residualNormData radRow polRow swRow prRow t
  natSum (residualNormRows M t) fun m ↦
    let r := row m
    Nat.mul (residualNormWeightβ t m) (natSum 150 fun l ↦
      Nat.mul (slotAbs 224 l r) (if h : l < a.size then a[l] else residualNormWeightθ t l))

/-- Compiled code evaluates `residualNormNumerator` as `residualNormNumeratorFast`; proofs and
kernel checks are unchanged. -/
@[csimp] theorem residualNormNumerator_eq_residualNormNumeratorFast :
    @residualNormNumerator = @residualNormNumeratorFast := by
  funext M radRow polRow swRow prRow t
  unfold residualNormNumeratorFast residualNormNumerator weightedAbsSum
  simp only [Array.size_ofFn, Array.getElem_ofFn, dite_eq_ite, ite_self]

/-- The product of the weight sums of factor `t`, the numerator of the norm bound of its table
for arrays within `1` of zero, over `2 ^ residualNormShift t`. -/
def residualNormDelta (M t : ℕ) : ℕ :=
  Nat.mul (natSum (residualNormRows M t) (residualNormWeightβ t))
    (natSum 150 (residualNormWeightθ t))

/-- The bound of the changes of the component of factor `t`. -/
noncomputable def residualNormEta (ηR ηP ηS ηA : ℝ) (t : ℕ) : ℝ :=
  if t < 8 then ηR else if t < 15 then ηP else if t < 23 then ηS else ηA

set_option exponentiation.threshold 1024 in
/-- The norm of every factor table of the data rows is at most its weighted sum. -/
theorem l1Norm_residualFactorTable_le {radRow polRow swRow prRow : ℕ → ℕ} {t : ℕ} (ht : t < 26) :
    (residualFactorTable (rowArray M radRow) (rowArray (M + 1) polRow) (rowArray M swRow)
        (rowArray M prRow) t).2.2.l1Norm ≤
      (residualNormNumerator M radRow polRow swRow prRow t : ℝ) /
        2 ^ (120 + residualNormShift t) := by
  interval_cases t""")
    ROWN = {"rad": ("M", "radRow"), "pol": ("(M + 1)", "polRow"), "sw": ("M", "swRow"), "pr": ("M", "prRow")}
    for t in range(26):
        data = FACT[t][2]
        Mp, row = ROWN[data]
        d = 600 if t < 15 else 0
        ang = WT[t][2]
        angrw = {"rad": "radialAngularNorm_eq l.isLt", "pol": "polarAngularNorm_eq l.isLt", "one": None}[ang]
        rwline = f"    rw [{angrw}]\n" if angrw else ""
        ringl = "" if t in (1, 4, 9) else "\n    push_cast\n    ring"
        o.append(f"""  · refine ({L1[t]} (rowArray {Mp} {row})).trans (le_of_eq ?_)
    rw [show residualNormNumerator M radRow polRow swRow prRow {t} =
        weightedAbsSum {Mp} 150 224 {row} (residualNormWeightβ {t})
          (residualNormWeightθ {t}) from rfl,
      show residualNormShift {t} = {d} from rfl,
      ← sum_abs_mul_eq_weightedAbsSum {row} (fun m l ↦ ((rowArray {Mp} {row} m l : ℚ) : ℝ))
        (fun m l ↦ cast_rowArray m l) _ _ (fun m ↦ (residualNormWeightβ {t} m : ℝ))
        (fun l ↦ (residualNormWeightθ {t} l : ℝ) / 2 ^ {d}) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
{rwline}    simp only [residualNormWeightβ, residualNormWeightθ]{ringl}""")
    o.append("""
set_option exponentiation.threshold 1024 in
/-- The norm of the factor tables of arrays within `ηR`, `ηP`, `ηS` and `ηA` of zero. -/
theorem l1Norm_residualFactorTable_delta_le {ΔR ΔS ΔA : Fin M → Fin 150 → ℚ}
    {ΔP : Fin (M + 1) → Fin 150 → ℚ} {ηR ηP ηS ηA : ℝ} (hR : ∀ m l, |(ΔR m l : ℝ)| ≤ ηR)
    (hP : ∀ m l, |(ΔP m l : ℝ)| ≤ ηP) (hS : ∀ m l, |(ΔS m l : ℝ)| ≤ ηS)
    (hA : ∀ m l, |(ΔA m l : ℝ)| ≤ ηA) {t : ℕ} (ht : t < 26) :
    (residualFactorTable ΔR ΔP ΔS ΔA t).2.2.l1Norm ≤
      residualNormEta ηR ηP ηS ηA t * (residualNormDelta M t : ℝ) / 2 ^ residualNormShift t := by
  have key : ∀ {M' : ℕ} (Δ : Fin M' → Fin 150 → ℚ) (η : ℝ), (∀ m l, |(Δ m l : ℝ)| ≤ η) →
      ∀ (W : Fin M' → Fin 150 → ℝ) (wβ wθ : ℕ → ℕ) (d : ℕ),
      (∀ m l, W m l = (wβ m : ℝ) * ((wθ l : ℝ) / 2 ^ d)) →
      ∑ m : Fin M', ∑ l : Fin 150, |(Δ m l : ℝ)| * W m l ≤
        η * (Nat.mul (natSum M' wβ) (natSum 150 wθ) : ℝ) / 2 ^ d := by
    intro M' Δ η hη W wβ wθ d hW
    calc ∑ m : Fin M', ∑ l : Fin 150, |(Δ m l : ℝ)| * W m l
        ≤ ∑ m : Fin M', ∑ l : Fin 150, η * W m l := by
          refine sum_le_sum fun m _ ↦ sum_le_sum fun l _ ↦ ?_
          have hw : 0 ≤ W m l := by rw [hW]; positivity
          exact mul_le_mul_of_nonneg_right (hη m l) hw
      _ = _ := by
          rw [Nat.mul_eq, Nat.cast_mul, natSum_eq_sum, natSum_eq_sum, Nat.cast_sum, Nat.cast_sum,
            sum_mul_sum, ← Fin.sum_univ_eq_sum_range, mul_sum, sum_div]
          refine sum_congr rfl fun m _ ↦ ?_
          rw [← Fin.sum_univ_eq_sum_range, mul_sum, sum_div]
          refine sum_congr rfl fun l _ ↦ ?_
          rw [hW]
          field_simp
  interval_cases t""")
    ETA = {"rad": "ηR", "pol": "ηP", "sw": "ηS", "pr": "ηA"}
    DARR = {"rad": "ΔR", "pol": "ΔP", "sw": "ΔS", "pr": "ΔA"}
    HD = {"rad": "hR", "pol": "hP", "sw": "hS", "pr": "hA"}
    for t in range(26):
        data = FACT[t][2]
        d = 600 if t < 15 else 0
        ang = WT[t][2]
        angrw = {"rad": "radialAngularNorm_eq l.isLt", "pol": "polarAngularNorm_eq l.isLt", "one": None}[ang]
        rwline = f"\n    rw [{angrw}]" if angrw else ""
        ringl = "" if t in (1, 4, 9) else "\n    push_cast\n    ring"
        o.append(f"""  · rw [show residualNormEta ηR ηP ηS ηA {t} = {ETA[data]} by simp [residualNormEta],
      show residualNormShift {t} = {d} from rfl]
    refine ({L1[t]} {DARR[data]}).trans (key _ _ {HD[data]} _ (residualNormWeightβ {t})
      (residualNormWeightθ {t}) {d} fun m l ↦ ?_){rwline}
    simp only [residualNormWeightβ, residualNormWeightθ]{ringl}""")
    o.append("\nend NavierStokes.SpectralProfile\n")
    return "\n".join(o)

if __name__ == "__main__":
    open(sys.argv[1], "w").write(gen())
