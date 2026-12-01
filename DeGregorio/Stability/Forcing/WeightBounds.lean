/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.Tactic
public meta import DeGregorio.Profiles.NonlinearWeightBounds.Profile
public import DeGregorio.Profiles.NonlinearWeightBounds.Profile
public import DeGregorio.Stability.Forcing.WeightChecks
public import CAS.CEGA
public import PDE.Analysis.Approximation.Splines.HermiteDifferentialLowerBounds
public import DeGregorio.Profiles.EnergyWeights.Definitions
public import DeGregorio.LinearStability.Weight

/-!
# Weight comparisons for the residual forcing

Affine Hermite controls bound the two profile factors, including the certified
slope error. Their cutoff-weighted combination controls the singular weight;
elementary kernel estimates then give the comparisons used by the five residual
integrals. The full-mesh check and its whole-panel soundness live together here.
-/

/-!
## Affine profile-factor checks for the forcing energy

On the left half, we bound the origin factor and the mean of the two factors.
The cutoff is at least one half there, so these two estimates control their
cutoff-weighted combination. On the right half, we bound both factors directly.
Every check includes the certified uncertainty in the Hermite slopes.
-/

@[expose] public section

namespace DeGregorio.Stability.Forcing.WeightBounds

open Profiles.NonlinearWeightBounds Profiles.GlobalReplay

/-- The origin factor and the mean factor dominate `7x/12` after negation.
The scale clears the Bernstein and nodal denominators. -/
def LeftPanelCheck (i : ℕ) : Prop :=
  (∀ k : Fin 4, 35 * (3 * (i : ℤ) + k.val) * denominator ≤
    12 * differentialLower (-5) 1 0 0 i k) ∧
  (∀ k : Fin 4, 35 * (3 * (i : ℤ) + k.val) * denominator ≤
    2 * differentialLower (-30) 8 0 5000 i k)

instance (i : ℕ) : Decidable (LeftPanelCheck i) := by
  unfold LeftPanelCheck
  infer_instance

/-- Both negated factors dominate `2(10-x)/5` on a right panel. -/
def RightPanelCheck (i : ℕ) : Prop :=
  (∀ k : Fin 4, 2 * (24000 - 3 * (i : ℤ) - k.val) * denominator ≤
    differentialLower (-5) 1 0 0 i k) ∧
  (∀ k : Fin 4, 6 * (24000 - 3 * (i : ℤ) - k.val) * denominator ≤
    5 * differentialLower (-3) 1 0 8000 i k)

instance (i : ℕ) : Decidable (RightPanelCheck i) := by
  unfold RightPanelCheck
  infer_instance

end DeGregorio.Stability.Forcing.WeightBounds
end

/-!
## Finite certificate replay of the forcing weight's affine factor bounds

One indexed natural-number check covers both halves of the support. Every lower control
includes the exact spline’s certified slope error.
-/

@[expose] public section

namespace DeGregorio.Stability.Forcing.WeightBounds

open CAS.Numerics Profiles.NonlinearWeightBounds Profiles.GlobalReplay

private theorem leftPanelCheck_of_pair {i : ℕ} (hi : i < 8000)
    (h : forcingLeftPairCheck i = true) : LeftPanelCheck i := by
  simp only [forcingLeftPairCheck, Bool.and_eq_true] at h
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · have hk := controlsAbove_spec hi h.1 (c' := 0) rfl k
    simp only [pairValue_pairOfNat, leftBound, Nat.mul_eq, Nat.add_eq] at hk
    push_cast at hk
    exact hk
  · have hk := controlsAbove_spec hi h.2 (c' := 5000) rfl k
    simp only [pairValue_pairOfNat, leftBound, Nat.mul_eq, Nat.add_eq] at hk
    push_cast at hk
    exact hk

private theorem rightPanelCheck_of_pair {i : ℕ} (hi : i < 8000)
    (h : forcingRightPairCheck i = true) : RightPanelCheck i := by
  have hmk (p q : ℕ) : pairValue (p, q) = (p : ℤ) - q := rfl
  simp only [forcingRightPairCheck, Bool.and_eq_true] at h
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · have hk := controlsAbove_spec hi h.1 (c' := 0) rfl k
    simp only [rightBound, hmk, Nat.mul_eq, Nat.add_eq] at hk
    push_cast at hk
    linarith
  · have hk := controlsAbove_spec hi h.2 (c' := 8000) rfl k
    simp only [rightBound, hmk, Nat.mul_eq, Nat.add_eq] at hk
    push_cast at hk
    linarith

/-- Every panel satisfies the affine factor bounds used in the forcing estimate. -/
private theorem all_panels : ∀ i : Fin 4000,
    LeftPanelCheck i.val ∧ RightPanelCheck (4000 + i.val) := by
  intro i
  have hi := i.isLt
  have h : forcingPanelPairCheck i.val = true := by
    rcases (by omega : i.val < 2000 ∨ 2000 ≤ i.val) with h | h
    · rcases (by omega : i.val < 500 ∨ (500 ≤ i.val ∧ i.val < 1000) ∨
        (1000 ≤ i.val ∧ i.val < 1500) ∨ 1500 ≤ i.val) with h' | h' | h' | h'
      · exact natAll_range_spec forcing_panel_pairs_0 (by omega) (by omega)
      · exact natAll_range_spec forcing_panel_pairs_1 (by omega) (by omega)
      · exact natAll_range_spec forcing_panel_pairs_2 (by omega) (by omega)
      · exact natAll_range_spec forcing_panel_pairs_3 (by omega) (by omega)
    · rcases (by omega : i.val < 2500 ∨ (2500 ≤ i.val ∧ i.val < 3000) ∨
        (3000 ≤ i.val ∧ i.val < 3500) ∨ 3500 ≤ i.val) with h' | h' | h' | h'
      · exact natAll_range_spec forcing_panel_pairs_4 (by omega) (by omega)
      · exact natAll_range_spec forcing_panel_pairs_5 (by omega) (by omega)
      · exact natAll_range_spec forcing_panel_pairs_6 (by omega) (by omega)
      · exact natAll_range_spec forcing_panel_pairs_7 (by omega) (by omega)
  simp only [forcingPanelPairCheck, Bool.and_eq_true] at h
  exact ⟨leftPanelCheck_of_pair (by omega) h.1, rightPanelCheck_of_pair (by omega) h.2⟩

end DeGregorio.Stability.Forcing.WeightBounds
end

/-!
## From integer controls to affine profile bounds

The common nodal denominator and the panel width are cleared before replay.
`affine_le_differential_of_integer` restores their real meaning, applies the
Bernstein lower bound, and assembles the Hermite panel into the profile and its
derivatives.
-/

@[expose] public section

noncomputable section

open Set

namespace DeGregorio.Stability.Forcing.WeightBounds

open CAS.Splines Profiles Profiles.GlobalReplay Profiles.NonlinearWeightBounds

local notation "f₀" => interpolatedProfile exactSlopes

/-- A scaled integer affine comparison bounds a differential expression
throughout its closed panel, including interior knots. -/
private theorem affine_le_differential_of_integer
    (a b d center m s r : ℤ) (hm : 0 ≤ m) (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Ioo 0 10)
    (hpanel : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i))
    (hc : ∀ k : Fin 4,
      (s * (3 * (i.val : ℤ) + k.val) + 2400 * r) * denominator ≤
        m * differentialLower a b d center i.val k) :
    (s : ℝ) * x + r ≤
      (m * a : ℤ) * f₀ x +
        (m * b : ℤ) * (x - (center : ℝ) / 800) * deriv f₀ x +
        (m * d : ℤ) * (x - (center : ℝ) / 800) ^ 2 * deriv (deriv f₀) x := by
  have hcontrols (k : Fin 4) :
      3 * ((s : ℝ) * (referenceMesh.panelLeft i + (k.val : ℝ) * (1 / 800) / 3) + r) ≤
        hermiteDifferentialControl ((m * a : ℤ) : ℝ) (m * b : ℤ) (m * d : ℤ)
          ((referenceMesh.panelLeft i - (center : ℝ) / 800) / (1 / 800))
          ((referenceInput exactSlopes).value i.castSucc)
          ((referenceInput exactSlopes).value i.succ)
          ((1 / 800) * exactSlopes i.castSucc) ((1 / 800) * exactSlopes i.succ) k := by
    have hcast : ((s : ℝ) * (3 * i.val + k.val) + 2400 * r) * denominator ≤
        m * (differentialLower a b d center i.val k : ℝ) := by
      exact_mod_cast hc k
    have hn := hcast.trans (mul_le_mul_of_nonneg_left
      (differentialLower_le_exact a b d center i k) (by exact_mod_cast hm))
    have he : (m : ℝ) *
        hermiteDifferentialControl (a : ℝ) b d ((i.val : ℤ) - center)
          (800 * (valueInteger i.val : ℝ)) (800 * (valueInteger (i.val + 1) : ℝ))
          ((denominator : ℝ) * exactSlopes i.castSucc)
          ((denominator : ℝ) * exactSlopes i.succ) k =
        (800 * denominator : ℝ) *
          hermiteDifferentialControl ((m * a : ℤ) : ℝ) (m * b : ℤ) (m * d : ℤ)
            ((referenceMesh.panelLeft i - (center : ℝ) / 800) / (1 / 800))
            ((referenceInput exactSlopes).value i.castSucc)
            ((referenceInput exactSlopes).value i.succ)
            ((1 / 800) * exactSlopes i.castSucc) ((1 / 800) * exactSlopes i.succ) k := by
      simp only [referenceInput, all_values_eq]
      change _ = _ * hermiteDifferentialControl _ _ _
        (((i.val : ℝ) / 800 - (center : ℝ) / 800) / (1 / 800))
        ((valueInteger i.val : ℝ) / denominator)
        ((valueInteger (i.val + 1) : ℝ) / denominator) _ _ k
      fin_cases k <;>
        simp only [hermiteDifferentialControl, cubicDifferentialControl, denominator] <;>
        push_cast <;> cas
    rw [he] at hn
    have hl : ((s : ℝ) * (3 * i.val + k.val) + 2400 * r) * denominator =
        (800 * denominator : ℝ) *
          (3 * ((s : ℝ) * (referenceMesh.panelLeft i + (k.val : ℝ) * (1 / 800) / 3) + r)) := by
      change _ = _ * (3 * ((s : ℝ) * ((i.val : ℝ) / 800 + _ * _ / _) + r))
      ring
    rw [hl] at hn
    exact (mul_le_mul_iff_right₀ (by norm_num [denominator] :
      (0 : ℝ) < 800 * denominator)).mp hn
  let z := (x - referenceMesh.panelLeft i) / (1 / 800)
  have hz : z ∈ Icc (0 : ℝ) 1 := by
    dsimp [z]
    constructor
    · exact div_nonneg (sub_nonneg.mpr hpanel.1) (by norm_num)
    · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1 / 800)]
      linarith [referenceMesh_panel_width i, hpanel.2]
  have hxz : x = referenceMesh.panelLeft i + (1 / 800) * z := by dsimp [z]; cas
  have h := affine_le_hermite_differential_of_controls
    (m * a : ℤ) (m * b : ℤ) (m * d : ℤ) ((center : ℝ) / 800)
    (referenceMesh.panelLeft i) (1 / 800)
    ((referenceInput exactSlopes).value i.castSucc) ((referenceInput exactSlopes).value i.succ)
    (exactSlopes i.castSucc) (exactSlopes i.succ) s r (by norm_num) hz hcontrols
  have hx' : x ∈ Ioo 0 (referenceMesh.knot (Fin.last 8000)) := by
    simpa only [referenceMesh_endpoints.2] using hx
  unfold interpolatedProfile
  rw [(referenceInput exactSlopes).compactOddProfile_eq_piece referenceMesh
      referenceMesh_endpoints.1 (referenceInput_endpoints exactSlopes).1 i hpanel,
    (referenceInput exactSlopes).deriv_compactOddProfile_eq_panel referenceMesh
      referenceMesh_endpoints.1 (referenceInput_endpoints exactSlopes).1 i hx' hpanel,
    (referenceInput exactSlopes).deriv_deriv_compactOddProfile_eq_piece referenceMesh
      referenceMesh_endpoints.1 (referenceInput_endpoints exactSlopes).1
      c2SlopeEquations_exactSlopes i hx' hpanel]
  simpa only [HermiteData.polynomialData, referenceMesh_panel_width, hxz,
    polynomialJet_succ, polynomialJet_zero, referenceInput] using h

end DeGregorio.Stability.Forcing.WeightBounds
end
end

/-!
## Lower bounds for the energy denominator

The denominator vanishes at both ends of the profile. Its negative is at least
`7x/12` on the left half and `2(10-x)/5` on the right half. These estimates retain
the endpoint zeros needed when comparing the singular energy weight with the
residual integrals.
-/

@[expose] public section

noncomputable section

open Set

namespace DeGregorio.Stability.Forcing.WeightBounds

open Profiles CAS.Splines _root_.DeGregorio.LinearStability

local notation "f₀" => interpolatedProfile exactSlopes
local notation "H" => profileCombination 10 originCutoff rightCutoff f₀ (deriv f₀)

/-- On the left half the cutoff gives at least half its weight to the origin
factor. The checked origin and mean factors therefore control the combination. -/
private theorem neg_profileCombination_ge_left {x : ℝ} (hx : x ∈ Ioo 0 5) :
    (7 / 12 : ℝ) * x ≤ -H x := by
  obtain ⟨i, hpanel⟩ := referenceMesh.exists_mem_panel_of_mem_Icc (by norm_num)
    (show x ∈ Icc (referenceMesh.knot 0) (referenceMesh.knot (Fin.last 8000)) by
      rw [referenceMesh_endpoints.1, referenceMesh_endpoints.2]
      exact ⟨hx.1.le, hx.2.le.trans (by norm_num)⟩)
  have hi : i.val < 4000 := by
    have hl : (i.val : ℝ) / 800 ≤ x := hpanel.1
    have : (i.val : ℝ) < 4000 := by linarith [hx.2]
    exact_mod_cast this
  have hc := (all_panels ⟨i.val, hi⟩).1
  have hx10 : x ∈ Ioo (0 : ℝ) 10 := ⟨hx.1, hx.2.trans (by norm_num)⟩
  have h₀ := affine_le_differential_of_integer (-5) 1 0 0 12 35 0
    (by norm_num) i hx10 hpanel (by simpa using hc.1)
  have h₁ := affine_le_differential_of_integer (-30) 8 0 5000 2 35 0
    (by norm_num) i hx10 hpanel (by simpa using hc.2)
  norm_num at h₀ h₁
  have ha : (7 / 12 : ℝ) * x ≤ -originProfileFactor f₀ (deriv f₀) x := by
    unfold originProfileFactor
    linarith
  have hb : (7 / 12 : ℝ) * x ≤
      -(originProfileFactor f₀ (deriv f₀) x + rightProfileFactor 10 f₀ (deriv f₀) x) / 2 := by
    unfold originProfileFactor rightProfileFactor
    nlinarith only [h₁]
  have hhalf : (1 / 2 : ℝ) ≤ originCutoff x := by
    have h := antitone_originCutoff hx.2.le
    rw [originCutoff_eq_logistic (by norm_num : (5 : ℝ) ∈ Ioo 4 6)] at h
    norm_num at h
    exact h
  have hw₀ : 0 ≤ 2 * originCutoff x - 1 := by linarith
  have hw₁ : 0 ≤ 2 * (1 - originCutoff x) := by
    linarith [originCutoff_le_one x]
  have hsum := add_le_add
    (mul_le_mul_of_nonneg_left ha hw₀) (mul_le_mul_of_nonneg_left hb hw₁)
  unfold profileCombination rightCutoff
  nlinarith only [hsum]

/-- Both checked factors control the combination on the right half. -/
private theorem neg_profileCombination_ge_right {x : ℝ} (hx : x ∈ Ioo 5 10) :
    (2 / 5 : ℝ) * (10 - x) ≤ -H x := by
  obtain ⟨i, hpanel⟩ := referenceMesh.exists_mem_panel_of_mem_Icc (by norm_num)
    (show x ∈ Icc (referenceMesh.knot 0) (referenceMesh.knot (Fin.last 8000)) by
      rw [referenceMesh_endpoints.1, referenceMesh_endpoints.2]
      exact ⟨(by linarith [hx.1]), hx.2.le⟩)
  have hi : 4000 ≤ i.val := by
    have hr : x ≤ ((i.val : ℝ) + 1) / 800 := by
      simpa only [referenceMesh, StrictKnotMesh.panelRight, StrictKnotMesh.knot,
        Fin.val_succ, Nat.cast_add, Nat.cast_one] using hpanel.2
    have : (4000 : ℝ) < i.val + 1 := by linarith [hx.1]
    have : 4000 < i.val + 1 := by exact_mod_cast this
    omega
  have hc := (all_panels ⟨i.val - 4000, by omega⟩).2
  rw [Nat.add_sub_cancel' hi] at hc
  have hx10 : x ∈ Ioo (0 : ℝ) 10 := ⟨by linarith [hx.1], hx.2⟩
  have h₀ := affine_le_differential_of_integer (-5) 1 0 0 1 (-2) 20
    (by norm_num) i hx10 hpanel (by
      intro k
      convert hc.1 k using 1 <;> ring)
  have h₁ := affine_le_differential_of_integer (-3) 1 0 8000 5 (-6) 60
    (by norm_num) i hx10 hpanel (by
      intro k
      convert hc.2 k using 1
      ring)
  norm_num at h₀ h₁
  have ha : (2 / 5 : ℝ) * (10 - x) ≤ -originProfileFactor f₀ (deriv f₀) x := by
    unfold originProfileFactor
    linarith
  have hb : (2 / 5 : ℝ) * (10 - x) ≤ -rightProfileFactor 10 f₀ (deriv f₀) x := by
    unfold rightProfileFactor
    nlinarith only [h₁]
  have hsum := add_le_add
    (mul_le_mul_of_nonneg_left ha (originCutoff_nonneg x))
    (mul_le_mul_of_nonneg_left hb (rightCutoff_nonneg x))
  unfold profileCombination rightCutoff at *
  nlinarith only [hsum]

end DeGregorio.Stability.Forcing.WeightBounds
end
end

/-!
## Rational bounds for the forcing weight's numerator

All three terms of the singular kernel enter these comparisons. On the left,
a square bounds the inverse-square term by an inverse-fourth-power term and a
constant. On the right, cancellation of the endpoint factor leaves a bounded
rational function.
-/

@[expose] public section

noncomputable section

open Set

namespace DeGregorio.Stability.Forcing.WeightBounds

open _root_.DeGregorio.LinearStability

local notation "K" => singularKernel 10 (1 / 200) (1 / 250)

/-- The full singular numerator fits the left affine denominator bound.
The constant term accounts for the two less singular parts of the kernel. -/
private theorem neg_singularKernel_le_left {x : ℝ} (hx : x ∈ Ioo 0 5) :
    -K x ≤ ((7 / 12 : ℝ) * x) * ((7 / 4 : ℝ) / x ^ 4 + 1 / 400) := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hden : 0 < 100 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsmall : 1 / (200 * x ^ 2) ≤ 1 / (200 * x ^ 4) + (1 / 800 : ℝ) := by
    have he : 1 / (200 * x ^ 4) + (1 / 800 : ℝ) - 1 / (200 * x ^ 2) =
        (x ^ 2 - 2) ^ 2 / (800 * x ^ 4) := by cas using hx0
    have hn : 0 ≤ (x ^ 2 - 2) ^ 2 / (800 * x ^ 4) := by positivity
    rw [← he] at hn
    linarith
  have hright : 1 / (125 * (100 - x ^ 2)) ≤ (1 / 9375 : ℝ) := by
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 9375)
    nlinarith [hx.1, hx.2]
  have hsum : 1 / x ^ 4 + 1 / (200 * x ^ 2) + 1 / (125 * (100 - x ^ 2)) ≤
      (7 / 12 : ℝ) * ((7 / 4 : ℝ) / x ^ 4 + 1 / 400) := by
    have hp : 0 ≤ (x ^ 4)⁻¹ := inv_nonneg.mpr (pow_nonneg hx.1.le _)
    norm_num [div_eq_mul_inv, mul_inv_rev] at hsmall hright ⊢
    linarith
  have he : -K x =
      x * (1 / x ^ 4 + 1 / (200 * x ^ 2) + 1 / (125 * (100 - x ^ 2))) := by
    simp only [singularKernel, zpow_neg]
    cas using (And.intro hx0 hden.ne')
  rw [he]
  nlinarith only [mul_le_mul_of_nonneg_left hsum hx.1.le]

/-- Multiplying by the right endpoint distance bounds the entire numerator. -/
private theorem neg_singularKernel_mul_gap_le_right {x : ℝ} (hx : x ∈ Ioo 5 10) :
    -K x * (10 - x) ≤ (143 / 3000 : ℝ) := by
  have hxpos : 0 < x := by linarith [hx.1]
  have hspos : 0 < 10 - x := sub_pos.mpr hx.2
  have hdpos : 0 < 10 + x := by linarith
  have hden : 0 < 100 - x ^ 2 := by nlinarith [hxpos, hx.2]
  have hc : (125 : ℝ) ≤ x ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) hx.1.le 3
    norm_num at h
    exact h
  have hfirst : (10 - x) / x ^ 3 ≤ (1 / 25 : ℝ) := by
    apply (div_le_iff₀ (pow_pos hxpos _)).mpr
    linarith [hx.1]
  have hrest : (10 - x) / (200 * x) + x / (125 * (10 + x)) ≤ (23 / 3000 : ℝ) := by
    have he : (23 / 3000 : ℝ) -
        ((10 - x) / (200 * x) + x / (125 * (10 + x))) =
        (x - 5) * (14 * x + 300) / (3000 * x * (10 + x)) := by
      cas using (And.intro hxpos.ne' hdpos.ne')
    have hn : 0 ≤ (x - 5) * (14 * x + 300) / (3000 * x * (10 + x)) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hx.1.le) (by positivity)) (by positivity)
    rw [← he] at hn
    linarith
  have he : -K x * (10 - x) =
      (10 - x) / x ^ 3 + (10 - x) / (200 * x) + x / (125 * (10 + x)) := by
    simp only [singularKernel, zpow_neg]
    cas using (And.intro hxpos.ne' (And.intro hspos.ne' (And.intro hdpos.ne' hden.ne')))
  rw [he]
  linarith

end DeGregorio.Stability.Forcing.WeightBounds
end
end

/-!
## Comparing the energy weight with residual quadrature weights

The exact Hermite factor bounds control the denominator; elementary rational
inequalities control the numerator. Together they give upper bounds for `φ`
in terms of the three vorticity residual integrals.
-/

@[expose] public section

noncomputable section

open Set

namespace DeGregorio.Stability.Forcing.WeightBounds

open Profiles _root_.DeGregorio.LinearStability

local notation "f₀" => interpolatedProfile exactSlopes
local notation "H" => profileCombination 10 originCutoff rightCutoff f₀ (deriv f₀)
local notation "φ" => energyWeight 10 (1 / 200) (1 / 250)
  originCutoff rightCutoff f₀ (deriv f₀)
local notation "K" => singularKernel 10 (1 / 200) (1 / 250)

/-- The left forcing integral is controlled by IF1 and the unweighted IF3.
This bounds the energy weight, rather than an auxiliary Cauchy weight. -/
theorem energyWeight_le_left {x : ℝ} (hx : x ∈ Ioo 0 5) :
    φ x ≤ (7 / 4 : ℝ) / x ^ 4 + 1 / 400 := by
  have hx0 : 0 < x := hx.1
  have hd := neg_profileCombination_ge_left hx
  have hp : 0 < -H x := lt_of_lt_of_le (by positivity) hd
  have hb : 0 ≤ (7 / 4 : ℝ) / x ^ 4 + 1 / 400 := by positivity
  have hn : -K x ≤ ((7 / 4 : ℝ) / x ^ 4 + 1 / 400) * (-H x) := by
    calc
      -K x ≤ ((7 / 12 : ℝ) * x) * ((7 / 4 : ℝ) / x ^ 4 + 1 / 400) :=
        neg_singularKernel_le_left hx
      _ ≤ (-H x) * ((7 / 4 : ℝ) / x ^ 4 + 1 / 400) :=
        mul_le_mul_of_nonneg_right hd hb
      _ = _ := mul_comm _ _
  simpa only [energyWeight, div_eq_mul_inv, inv_neg, neg_mul_neg] using
    (div_le_iff₀ hp).mpr hn

/-- The right forcing integral is controlled by IF2, retaining its
inverse-square endpoint weight. -/
theorem energyWeight_le_right {x : ℝ} (hx : x ∈ Ioo 5 10) :
    φ x ≤ (143 / 1200 : ℝ) / (10 - x) ^ 2 := by
  have hs : 0 < 10 - x := sub_pos.mpr hx.2
  have hd := neg_profileCombination_ge_right hx
  have hp : 0 < -H x := lt_of_lt_of_le (by positivity) hd
  have hb : 0 ≤ (143 / 1200 : ℝ) / (10 - x) ^ 2 := by positivity
  have hn : -K x ≤ ((143 / 1200 : ℝ) / (10 - x) ^ 2) * (-H x) := by
    calc
      -K x ≤ (143 : ℝ) / (3000 * (10 - x)) := by
        apply (le_div_iff₀ (mul_pos (by norm_num) hs)).mpr
        nlinarith only [neg_singularKernel_mul_gap_le_right hx]
      _ = ((143 / 1200 : ℝ) / (10 - x) ^ 2) * ((2 / 5 : ℝ) * (10 - x)) := by
        cas using hs.ne'
      _ ≤ _ := mul_le_mul_of_nonneg_left hd hb
  simpa only [energyWeight, div_eq_mul_inv, inv_neg, neg_mul_neg] using
    (div_le_iff₀ hp).mpr hn

end DeGregorio.Stability.Forcing.WeightBounds
end
end
