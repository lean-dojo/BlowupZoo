/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.ThirdSource.Correlation
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.SourcePairs
public meta import DeGregorio.Stability.Nonlocal.Canonical.Convolution.SourcePairs
public import CAS.Numerics.Tactic

/-!
# Whole-panel profile/third-jet bounds on the complete mesh

The candidate profile is a cubic on each panel of the mesh, and the cubic is small where its third
derivative is large. `abs_panel_mul_third_le` makes this exact: on each of the 8000 closed panels,
the cubic times its third derivative is at most `7/25` in absolute value. The proof reduces it to an
integer inequality in the coefficients of the panel, which `cega [fast]` checks in two runs of 4000
panels. `DeGregorio.Certificates.Residual.Convolution.ThirdSource.Variation` uses the bound.
-/

@[expose] public section

open CAS.Numerics

namespace DeGregorio.Certificates.Residual.Convolution.ThirdSource.CorrelationTable

open DeGregorio.Certificates.Residual
open DeGregorio.Profiles
open DeGregorio.Stability.Nonlocal.Canonical.Convolution

/-- All paper panel addresses, followed by harmless zero padding. -/
def data : CoefficientTree 13 :=
  .ofArrayBlock #[] 13 0

/-- The correlation predicate of panel `i`, in natural numbers from the source pairs. -/
private def panelPairCheck (i : ℕ) : Bool :=
  let N := sourcePairs i
  Nat.ble (25 * (pairAbs N.n0 * 1600 ^ 3 + pairAbs N.n1 * 1600 ^ 2 + pairAbs N.n2 * 1600 +
    pairAbs N.n3) * 6 * pairAbs N.n3) (7 * sourceDenominator ^ 2 * 1600 ^ 3)

private theorem panels_checked_0 : natAll 4000 (fun k ↦ panelPairCheck (0 + k)) = true := by
  cega [fast]

private theorem panels_checked_1 : natAll 4000 (fun k ↦ panelPairCheck (4000 + k)) = true := by
  cega [fast]

private theorem correlationCheck_of_lt {i : ℕ} (hi : i < 8000) (value : ℕ) :
    correlationCheck i value = true := by
  have hc : panelPairCheck i = true := by
    rcases (by omega : i < 4000 ∨ 4000 ≤ i) with h | h
    · exact natAll_range_spec panels_checked_0 (by omega) (by omega)
    · exact natAll_range_spec panels_checked_1 h (by omega)
  obtain ⟨h0, h1, h2, h3⟩ := pairValue_sourcePairs hi
  simp only [panelPairCheck, Nat.ble_eq] at hc
  have hz := (Nat.cast_le (α := ℤ)).mpr hc
  push_cast at hz
  simp only [cast_pairAbs, h0, h1, h2, h3] at hz
  simp only [correlationCheck, hi, ↓reduceIte, decide_eq_true_eq]
  exact hz

/-- All 8000 panels satisfy the exact correlation predicates. -/
private theorem data_checked : data.check correlationCheck 0 = true := by
  apply CoefficientTree.check_of_forall correlationCheck data 0
  intro i
  by_cases hi : i.val < 8000
  · exact correlationCheck_of_lt (by omega) _
  · simp only [correlationCheck, Nat.zero_add, hi, ↓reduceIte]

/-- Every closed panel satisfies the correlated product bound `0.28`. -/
theorem abs_panel_mul_third_le (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Set.Icc (Profiles.referenceMesh.panelLeft i)
      (Profiles.referenceMesh.panelRight i)) :
    |(profilePanel GlobalReplay.candidateSlopes i).eval x *
      (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative.derivative.eval x| ≤
        (7 / 25 : ℝ) := by
  apply abs_panel_mul_third_le_of_checked i _ hx
  have h := data.check_sound correlationCheck 0 data_checked
    (i := i.val) (by omega)
  simpa only [Nat.zero_add, correlationCheck] using h

end DeGregorio.Certificates.Residual.Convolution.ThirdSource.CorrelationTable
