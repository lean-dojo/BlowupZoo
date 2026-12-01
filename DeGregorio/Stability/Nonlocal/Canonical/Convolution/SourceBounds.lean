/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.Coefficients
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.SourcePairs
public import CAS.Numerics.Tactic
public meta import DeGregorio.Stability.Nonlocal.Canonical.Convolution.SourcePairs
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.JetPolynomials

/-!
# Uniform bounds for the centered source coefficients

Natural-number checks on the source pairs bound all four numerators on every panel, read
directly from the candidate value and slope integers. No stored index tree is needed.
-/

@[expose] public section

open DeGregorio.Certificates.Residual CAS.Numerics

namespace DeGregorio.Stability.Nonlocal.Canonical.Convolution

/-- Uniform absolute bounds proposed for the four centered source coefficients. -/
def sourceBound (r : Fin 4) : ℕ := ![4, 1, 1, 28] r

namespace SourceBounds

/-- The four numerator bounds of panel `i`, as natural comparisons. -/
def panelPairCheck (i : ℕ) : Bool :=
  let N := sourcePairs i
  Nat.ble (pairAbs N.n0) (4 * sourceDenominator) && Nat.ble (pairAbs N.n1) sourceDenominator &&
    Nat.ble (pairAbs N.n2) sourceDenominator && Nat.ble (pairAbs N.n3) (28 * sourceDenominator)

private theorem panels_checked_0 : natAll 4000 (fun k ↦ panelPairCheck (0 + k)) = true := by
  cega [fast]

private theorem panels_checked_1 : natAll 4000 (fun k ↦ panelPairCheck (4000 + k)) = true := by
  cega [fast]

private theorem abs_pairValue_le {x : ℕ × ℕ} {B : ℕ} (h : pairAbs x ≤ B) :
    |pairValue x| ≤ (B : ℤ) := by
  rw [← cast_pairAbs]
  exact_mod_cast h

/-- The integer numerator bound at every panel and degree. -/
private theorem sourceNumerator_le (r : Fin 4) (i : Fin 8000) :
    |sourceNumerator r i.val| ≤ (sourceBound r : ℤ) * sourceDenominator := by
  have hc : panelPairCheck i.val = true := by
    rcases (by omega : i.val < 4000 ∨ 4000 ≤ i.val) with h | h
    · exact natAll_range_spec panels_checked_0 (by omega) (by omega)
    · exact natAll_range_spec panels_checked_1 h (by omega)
  obtain ⟨h0, h1, h2, h3⟩ := pairValue_sourcePairs i.isLt
  simp only [panelPairCheck, Bool.and_eq_true, Nat.ble_eq] at hc
  fin_cases r
  · simpa [sourceBound, h0] using abs_pairValue_le hc.1.1.1
  · simpa [sourceBound, h1] using abs_pairValue_le hc.1.1.2
  · simpa [sourceBound, h2] using abs_pairValue_le hc.1.2
  · simpa [sourceBound, h3] using abs_pairValue_le hc.2

end SourceBounds

end DeGregorio.Stability.Nonlocal.Canonical.Convolution
end

/-!
# Absolute coefficient bounds for the spline jets

The integer checks cover the original centered cubic on every panel.
Differentiating its four coefficients gives bounds for the first two jets
without another numerical replay.
-/

@[expose] public section

open CAS.Splines DeGregorio.Profiles
open DeGregorio.Certificates.Residual
open scoped BigOperators

namespace DeGregorio.Stability.Nonlocal.Canonical.Convolution

/-- The common source denominator is strictly positive. -/
theorem sourceDenominator_pos : 0 < sourceDenominator := by
  norm_num [sourceDenominator, GlobalReplay.denominator]

/-- Every centered source coefficient satisfies its checked absolute bound. -/
theorem sourceCoefficient_le (r : Fin 4) (i : Fin 8000) :
    |candidateCenteredCoefficients 0 i r| ≤ sourceBound r := by
  have hd : (0 : ℚ) < sourceDenominator := by exact_mod_cast sourceDenominator_pos
  rw [sourceNumerator_eq, abs_div, abs_of_pos hd]
  apply (div_le_iff₀ hd).mpr
  exact_mod_cast SourceBounds.sourceNumerator_le r i

/-- Absolute bounds for the cubic, its first derivative, and its second derivative. -/
def jetBound (k : Fin 3) (r : Fin 4) : ℕ :=
  ![![4, 1, 1, 28], ![1, 2, 84, 0], ![2, 168, 0, 0]] k r

/-- The first three spline jets satisfy the displayed coefficient bounds. -/
private theorem jetCoefficient_le (k : Fin 3) (r : Fin 4) (i : Fin 8000) :
    |candidateCenteredCoefficients k.val i r| ≤ jetBound k r := by
  have h (v : Fin 4 → ℚ) (hv : ∀ r, |v r| ≤ sourceBound r) :
      |(differentiateCubicCoefficients^[k.val] v) r| ≤ jetBound k r := by
    have h0 := hv 0
    have h1 := hv 1
    have h2 := hv 2
    have h3 := hv 3
    norm_num [sourceBound] at h0 h1 h2 h3
    fin_cases k <;> fin_cases r <;>
      norm_num [Function.iterate_succ_apply', differentiateCubicCoefficients,
        jetBound, abs_mul] <;> linarith
  simpa only [candidateCenteredCoefficients, Function.iterate_zero_apply] using
    h (candidateCenteredCoefficients 0 i) (fun r ↦ sourceCoefficient_le r i)

/-- A convenient common bound for all coefficients used in the velocity convolution. -/
private theorem jetCoefficient_le_twoHundred (k : Fin 3) (r : Fin 4) (i : Fin 8000) :
    |(candidateCenteredCoefficients k.val i r : ℝ)| ≤ 200 := by
  have h : |candidateCenteredCoefficients k.val i r| ≤ 200 := by
    refine (jetCoefficient_le k r i).trans ?_
    fin_cases k <;> fin_cases r <;> norm_num [jetBound]
  exact_mod_cast h

/-- The mass bound holds for the 8000-panel table, with no data hypotheses. -/
theorem jetCoefficient_mass_le (k : Fin 3) (r : Fin 4) :
    (∑ i : Fin 8000, |(candidateCenteredCoefficients k.val i r : ℝ)|) ≤ 1600000 := by
  calc
    _ ≤ ∑ _i : Fin 8000, (200 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ jetCoefficient_le_twoHundred k r i
    _ = 1600000 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num

end DeGregorio.Stability.Nonlocal.Canonical.Convolution
end

/-!
# A uniform bound for the second spline jet

The centered second jet is affine. Its two checked coefficient bounds, `2`
and `168`, give `421/200` throughout every closed source panel. This bound
controls the logarithmic convolution between its certified midpoint values.
-/

@[expose] public section

open Set Polynomial CAS.Splines DeGregorio.Profiles
open DeGregorio.Certificates.Residual

namespace DeGregorio.Stability.Nonlocal.Canonical.Convolution

/-- Every point of a source panel is within half a cell of its midpoint. -/
theorem abs_sub_referenceMidpoint_le (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    |x - (referenceMidpointQ i : ℝ)| ≤ 1 / 1600 := by
  rw [← panelLeftQ_cast, ← panelRightQ_cast] at hx
  simp only [panelLeftQ, panelRightQ, referenceMidpointQ] at hx ⊢
  push_cast at hx ⊢
  exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- The second derivative of the source polynomial is bounded on its whole panel. -/
theorem abs_candidate_second_jet_le (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    |((profilePanel GlobalReplay.candidateSlopes i).derivative.derivative).eval x| ≤
      421 / 200 := by
  have h0 := jetCoefficient_le 2 0 i
  have h1 := jetCoefficient_le 2 1 i
  norm_num only [jetBound, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Matrix.head_cons, Matrix.head_fin_const, Fin.isValue] at h0 h1
  have h0' : |(candidateCenteredCoefficients 2 i 0 : ℝ)| ≤ 2 := by exact_mod_cast h0
  have h1' : |(candidateCenteredCoefficients 2 i 1 : ℝ)| ≤ 168 := by exact_mod_cast h1
  have he := candidateCenteredCoefficients_sound 2 i (x - (referenceMidpointQ i : ℝ))
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq,
    sub_add_cancel, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    mul_one] at he
  have hz2 : candidateCenteredCoefficients 2 i 2 = 0 := by
    simp [candidateCenteredCoefficients_two]
  have hz3 : candidateCenteredCoefficients 2 i 3 = 0 := by
    simp [candidateCenteredCoefficients_two]
  simp only [hz2, hz3, Rat.cast_zero, zero_mul, add_zero] at he
  rw [he]
  calc
    _ ≤ |(candidateCenteredCoefficients 2 i 0 : ℝ)| +
        |(candidateCenteredCoefficients 2 i 1 : ℝ)| * |x - (referenceMidpointQ i : ℝ)| := by
      simpa only [abs_mul] using abs_add_le
        (candidateCenteredCoefficients 2 i 0 : ℝ)
        ((candidateCenteredCoefficients 2 i 1 : ℝ) * (x - (referenceMidpointQ i : ℝ)))
    _ ≤ 2 + 168 * (1 / 1600 : ℝ) := by
      gcongr
      exact abs_sub_referenceMidpoint_le i hx
    _ = 421 / 200 := by norm_num

end DeGregorio.Stability.Nonlocal.Canonical.Convolution
end
