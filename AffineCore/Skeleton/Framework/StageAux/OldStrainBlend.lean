/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.OldStrainState
import AffineCore.Skeleton.Framework.StageAux.IdentitiesFeedback
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.Stage1Controls
import BoussinesqBlowup.ReducedSystem.Prufer
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The old strain during the blend

We split the strain and rotation sums felt by a layer into the part from the layers below a pivot
`p` and the contribution of the layers between `p` and `i`. `strainE1` and `strainE2` are the stage
state versions of the error terms `E1`, `E2` of Lemma 4.1, with bounds `abs_strainE1_le` and
`abs_strainE2_le`. `feedbackIdx_sigma_form` writes the feedback of a layer as `-SigmaIdx` minus the
rotation sum times the tangent of its tilt, and `tiltPrev_rate_regroup` regroups the rate of the
tilt of the layer below the newest during the blend, when the steer is not yet active, into a main
term and these error terms.
-/

public section

noncomputable section

open Set

namespace AffineCore.Skeleton.StageAux.OldStrainBlend

open AffineCore.Skeleton.StageAux.OldStrainState AffineCore.Skeleton.StageAux.BoxesGrowth

/-- The change of the strain sum from pivot `p` to layer `i`: the layers below `p` weighted by the
difference of `⟨perp ehat k, ehat⟩^2` at `i` and at `p`. -/
def strainE1 {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (x : StageState m) (p i : Fin m) : ℝ :=
  ∑ k : Fin m, if k < p then
    Readings.ramp eta P t k * x.Omega k *
      ((inner ℝ (Mat2.perp (Readings.ehat P x k)) (Readings.ehat P x i)) ^ 2 -
        (inner ℝ (Mat2.perp (Readings.ehat P x k)) (Readings.ehat P x p)) ^ 2) else 0

/-- The strain exerted on layer `i` by the layers `k` with `p ≤ k < i`. -/
def SigmaBetween {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (x : StageState m)
    (p i : Fin m) : ℝ :=
  ∑ k : Fin m, if p ≤ k ∧ k < i then
    Readings.ramp eta P t k * x.Omega k *
      (inner ℝ (Mat2.perp (Readings.ehat P x k)) (Readings.ehat P x i)) ^ 2 else 0

/-- For `p < i`, the strain sum at `i` minus that at `p` is `strainE1 + SigmaBetween`. -/
theorem SigmaIdx_sub_eq_strainE1 {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (x : StageState m)
    {p i : Fin m} (hpi : p < i) :
    Readings.SigmaIdx eta P t x i - Readings.SigmaIdx eta P t x p =
      strainE1 eta P t x p i + SigmaBetween eta P t x p i := by
  unfold Readings.SigmaIdx strainE1 SigmaBetween
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  by_cases hkp : k < p
  · have hki : k < i := hkp.trans hpi
    rw [ite_eq_left hki, ite_eq_left hkp, ite_eq_left hkp,
        ite_eq_right (fun h ↦ absurd h.1 (not_le.2 hkp))]
    ring
  · rw [ite_eq_right hkp, ite_eq_right hkp]
    by_cases hki : k < i
    · rw [ite_eq_left hki, ite_eq_left ⟨not_lt.1 hkp, hki⟩]
      ring
    · rw [ite_eq_right hki, ite_eq_right (fun h ↦ absurd h.2 hki)]
      ring

/-- When `i = p + 1`, the strain between them comes from layer `p` alone. -/
theorem SigmaBetween_succ {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (x : StageState m)
    {p i : Fin m} (hpi : i.val = p.val + 1) :
    SigmaBetween eta P t x p i =
      Readings.ramp eta P t p * x.Omega p *
        (inner ℝ (Mat2.perp (Readings.ehat P x p)) (Readings.ehat P x i)) ^ 2 := by
  unfold SigmaBetween
  rw [Finset.sum_eq_single p]
  · rw [ite_eq_left ⟨le_rfl, Fin.lt_def.2 (by omega)⟩]
  · intro k _ hk
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    exact hk (Fin.ext (by have := Fin.lt_def.1 h2; have := Fin.le_def.1 h1; omega))
  · intro h
    exact absurd (Finset.mem_univ p) h

/-- `|sin² a - sin² b| ≤ (|a| + |b|) |a - b|`. -/
theorem abs_sin_sq_sub_sin_sq_le_mul (a b : ℝ) :
    |Real.sin a ^ 2 - Real.sin b ^ 2| ≤ (|a| + |b|) * |a - b| := by
  rw [BoussinesqBlowup.ReducedSystem.prufer_unique_aux2, abs_mul]
  exact mul_le_mul ((Real.abs_sin_le_abs).trans (abs_add_le a b)) Real.abs_sin_le_abs
    (abs_nonneg _) ((abs_nonneg a).trans (le_add_of_nonneg_right (abs_nonneg b)))

/-- With upward covectors and bounds on ramps, vorticities and angles below the pivot, `|strainE1|`
is at most `|thetaIdx p i|` times the sum of the ramp, vorticity and angle bounds. -/
theorem abs_strainE1_le {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (x : StageState m)
    {p i : Fin m} {Wb B Θi Θp : Fin m → ℝ}
    (hp : 0 < Readings.zeta P x p 1) (hi : 0 < Readings.zeta P x i 1)
    (hchart : ∀ k : Fin m, k < p → 0 < Readings.zeta P x k 1)
    (hw : ∀ k : Fin m, k < p → |Readings.ramp eta P t k| ≤ Wb k)
    (hΩ : ∀ k : Fin m, k < p → |x.Omega k| ≤ B k)
    (hθi : ∀ k : Fin m, k < p → |thetaIdx P x k i| ≤ Θi k)
    (hθp : ∀ k : Fin m, k < p → |thetaIdx P x k p| ≤ Θp k) :
    |strainE1 eta P t x p i| ≤
      |thetaIdx P x p i| * ∑ k : Fin m, if k < p then Wb k * B k * (Θi k + Θp k) else 0 := by
  unfold strainE1
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k _ ↦ ?_))
  by_cases hk : k < p
  · rw [ite_eq_left hk, ite_eq_left hk, inner_perp_ehat_ehat P x k i (hchart k hk) hi,
      inner_perp_ehat_ehat P x k p (hchart k hk) hp, neg_sq, neg_sq, abs_mul, abs_mul]
    have h1 := abs_sin_sq_sub_sin_sq_le_mul (thetaIdx P x k i) (thetaIdx P x k p)
    have hdiff : thetaIdx P x k i - thetaIdx P x k p = thetaIdx P x p i := by
      unfold thetaIdx; ring
    rw [hdiff] at h1
    have hWb : 0 ≤ Wb k := (abs_nonneg _).trans (hw k hk)
    have hB : 0 ≤ B k := (abs_nonneg _).trans (hΩ k hk)
    have h2 : (|thetaIdx P x k i| + |thetaIdx P x k p|) * |thetaIdx P x p i| ≤
        (Θi k + Θp k) * |thetaIdx P x p i| :=
      mul_le_mul_of_nonneg_right (add_le_add (hθi k hk) (hθp k hk)) (abs_nonneg _)
    calc |Readings.ramp eta P t k| * |x.Omega k| *
          |Real.sin (thetaIdx P x k i) ^ 2 - Real.sin (thetaIdx P x k p) ^ 2|
        ≤ Wb k * B k * ((Θi k + Θp k) * |thetaIdx P x p i|) :=
          mul_le_mul (mul_le_mul (hw k hk) (hΩ k hk) (abs_nonneg _) hWb) (h1.trans h2)
            (abs_nonneg _) (mul_nonneg hWb hB)
      _ = |thetaIdx P x p i| * (Wb k * B k * (Θi k + Θp k)) := by ring
  · rw [ite_eq_right hk, ite_eq_right hk, abs_zero, mul_zero]

/-- The rotation sum on layer `i`: the layers below it weighted by ramp, vorticity and
`⟨ehat k, ehat i⟩ ⟨perp ehat k, ehat i⟩`. -/
@[expose]
def rhoSum {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (x : StageState m) (i : Fin m) : ℝ :=
  ∑ k : Fin m, if k < i then
    Readings.ramp eta P t k * x.Omega k *
      (inner ℝ (Readings.ehat P x k) (Readings.ehat P x i) *
        inner ℝ (Mat2.perp (Readings.ehat P x k)) (Readings.ehat P x i)) else 0

/-- The rotation sum on layer `i` from the layers below the pivot `p`. -/
@[expose]
def strainE2 {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (x : StageState m) (p i : Fin m) : ℝ :=
  ∑ k : Fin m, if k < p then
    Readings.ramp eta P t k * x.Omega k *
      (inner ℝ (Readings.ehat P x k) (Readings.ehat P x i) *
        inner ℝ (Mat2.perp (Readings.ehat P x k)) (Readings.ehat P x i)) else 0

/-- When `i = p + 1`, the rotation sum on `i` is `strainE2` plus the contribution of layer `p`. -/
theorem rhoSum_eq_strainE2_add {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (x : StageState m)
    {p i : Fin m} (hpi : i.val = p.val + 1) :
    rhoSum eta P t x i = strainE2 eta P t x p i +
      Readings.ramp eta P t p * x.Omega p *
        (inner ℝ (Readings.ehat P x p) (Readings.ehat P x i) *
          inner ℝ (Mat2.perp (Readings.ehat P x p)) (Readings.ehat P x i)) := by
  unfold rhoSum strainE2
  have hsplit : ∀ k : Fin m, (k < i) = (k < p ∨ k = p) := by grind
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p), ← Finset.sum_erase_add (Finset.univ)
    (fun k ↦ if k < p then Readings.ramp eta P t k * x.Omega k *
      (inner ℝ (Readings.ehat P x k) (Readings.ehat P x i) *
        inner ℝ (Mat2.perp (Readings.ehat P x k)) (Readings.ehat P x i)) else 0)
    (Finset.mem_univ p),
    ite_eq_right (lt_irrefl p), add_zero, ite_eq_left (Fin.lt_def.2 (by omega))]
  congr 1
  refine Finset.sum_congr rfl (fun k hk ↦ ?_)
  have hkp : k ≠ p := (Finset.mem_erase.1 hk).1
  by_cases h : k < p
  · rw [ite_eq_left h, ite_eq_left (h.trans (Fin.lt_def.2 (by omega)))]
  · rw [ite_eq_right h, ite_eq_right]
    intro hki
    rcases (show k < p ∨ k = p from by rw [← hsplit k]; exact hki) with h' | h'
    · exact h h'
    · exact hkp h'

/-- With upward covectors and the bounds below the pivot, `|strainE2|` is at most the sum of ramp
bound times vorticity bound times angle bound. -/
theorem abs_strainE2_le {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (x : StageState m)
    {p i : Fin m} {Wb B Θi : Fin m → ℝ} (hi : 0 < Readings.zeta P x i 1)
    (hchart : ∀ k : Fin m, k < p → 0 < Readings.zeta P x k 1)
    (hw : ∀ k : Fin m, k < p → |Readings.ramp eta P t k| ≤ Wb k)
    (hΩ : ∀ k : Fin m, k < p → |x.Omega k| ≤ B k)
    (hθi : ∀ k : Fin m, k < p → |thetaIdx P x k i| ≤ Θi k) :
    |strainE2 eta P t x p i| ≤ ∑ k : Fin m, if k < p then Wb k * B k * Θi k else 0 := by
  unfold strainE2
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k _ ↦ ?_))
  by_cases hk : k < p
  · rw [ite_eq_left hk, ite_eq_left hk, abs_mul, abs_mul, abs_mul]
    have hζk : Readings.zeta P x k ≠ 0 := fun h ↦ by
      have := hchart k hk; rw [h] at this; exact lt_irrefl _ this
    have hζi : Readings.zeta P x i ≠ 0 := fun h ↦ by rw [h] at hi; exact lt_irrefl _ hi
    have h1 := abs_inner_ehat_ehat_le_one P x k i hζk hζi
    have h2 := (abs_inner_perp_ehat_ehat_le P x k i (hchart k hk) hi).trans (hθi k hk)
    have hWb : 0 ≤ Wb k := (abs_nonneg _).trans (hw k hk)
    have hB : 0 ≤ B k := (abs_nonneg _).trans (hΩ k hk)
    calc |Readings.ramp eta P t k| * |x.Omega k| *
          (|inner ℝ (Readings.ehat P x k) (Readings.ehat P x i)| *
            |inner ℝ (Mat2.perp (Readings.ehat P x k)) (Readings.ehat P x i)|)
        ≤ Wb k * B k * (1 * Θi k) :=
          mul_le_mul (mul_le_mul (hw k hk) (hΩ k hk) (abs_nonneg _) hWb)
            (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) (mul_nonneg (abs_nonneg _)
              (abs_nonneg _)) (mul_nonneg hWb hB)
      _ = Wb k * B k * Θi k := by ring
  · rw [ite_eq_right hk, ite_eq_right hk, abs_zero]

/-- The algebraic identity behind the blend estimate: the rate `-ψ̇ - Sp` regroups into the main
term `-ηb Ω (sin ϑ / cos φt) sin φp` plus a combination of the error terms `E1`, `E2`, `E3`. -/
private theorem rate_regroup_identity {ηb Sp St E₁ E₂ E₃ Ω ϑ φt φp ψdot Fp Ft ρdot : ℝ}
    (hφ : φt = ϑ + φp) (hcos : Real.cos φt ≠ 0)
    (hψ : ψdot = (1 - ηb) * Fp + ηb * Ft)
    (hFp : Fp = -Sp + E₃ * Real.tan φp) (hFt : Ft = -St + ρdot * Real.tan φt)
    (hS : St - Sp = E₁ + Ω * Real.sin ϑ ^ 2) (hρ : ρdot = E₂ + Ω * Real.sin ϑ * Real.cos ϑ) :
    -ψdot - Sp = -(ηb * Ω * (Real.sin ϑ / Real.cos φt) * Real.sin φp) +
      (ηb * E₁ - ηb * E₂ * Real.tan φt - (1 - ηb) * E₃ * Real.tan φp) := by
  have hsinp : Real.sin φp = Real.sin φt * Real.cos ϑ - Real.cos φt * Real.sin ϑ := by
    rw [show φp = φt - ϑ by linarith, Real.sin_sub]
  have hSt : St = Sp + E₁ + Ω * Real.sin ϑ ^ 2 := by linarith
  rw [hψ, hFp, hFt, hρ, hSt, hsinp, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  field_simp
  ring

/-- For upward covectors and a tilt with nonzero cosine, the feedback of layer `j` is `-SigmaIdx`
minus the rotation sum times `tan` of the tilt. -/
private theorem feedbackIdx_sigma_form {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ)
    (x : StageState m) (j : Fin m) (hj : 0 < Readings.zeta P x j 1)
    (hchart : ∀ k : Fin m, k < j → 0 < Readings.zeta P x k 1)
    (hcos : Real.cos (tiltChart P x j) ≠ 0) :
    Readings.feedbackIdx eta P t x j =
      -Readings.SigmaIdx eta P t x j - rhoSum eta P t x j * Real.tan (tiltChart P x j) := by
  have hζ : Readings.zeta P x j ≠ 0 := fun h ↦ by rw [h] at hj; exact lt_irrefl _ hj
  have hr : ‖Readings.zeta P x j‖ ≠ 0 := norm_ne_zero_iff.2 hζ
  have hzeta : Readings.zeta P x j = ‖Readings.zeta P x j‖ • Mat2.unitAt (tiltChart P x j) := by
    rw [← ehat_eq_unitAt_tiltChart P x j hj]
    exact (ReadoutDict.norm_smul_unitVec _).symm
  have hF : Readings.feedbackIdx eta P t x j =
      -(∑ k ∈ Finset.univ.filter (· < j), Readings.ramp eta P t k * x.Omega k *
          (Mat2.unitAt (tiltChart P x k)) 0 *
          inner ℝ (Mat2.perp (Mat2.unitAt (tiltChart P x k)))
            (‖Readings.zeta P x j‖ • Mat2.unitAt (tiltChart P x j))) /
        ((‖Readings.zeta P x j‖ • Mat2.unitAt (tiltChart P x j)) 1) := by
    unfold Readings.feedbackIdx
    rw [← hzeta, Finset.sum_filter]
    congr 2
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    by_cases hk : k < j
    · rw [ite_eq_left hk, ite_eq_left hk, ehat_eq_unitAt_tiltChart P x k (hchart k hk)]
    · rw [ite_eq_right hk, ite_eq_right hk]
  rw [hF, IdentitiesFeedback.closed_form _ _ _ _ _ hr]
  have hsig := IdentitiesFeedback.sigma_form (Finset.univ.filter (· < j))
    (fun k ↦ Readings.ramp eta P t k) (fun k ↦ x.Omega k) (fun k ↦ thetaIdx P x k j)
    (tiltChart P x j) hcos
  have hθ : ∀ k, tiltChart P x j - thetaIdx P x k j = tiltChart P x k := by
    intro k; unfold thetaIdx; ring
  simp only [hθ] at hsig
  have hswap : ∑ k ∈ Finset.univ.filter (· < j), Readings.ramp eta P t k * x.Omega k *
      Real.sin (tiltChart P x k) * Real.sin (tiltChart P x j - tiltChart P x k) =
      ∑ k ∈ Finset.univ.filter (· < j), Readings.ramp eta P t k * x.Omega k *
      Real.sin (tiltChart P x k) * Real.sin (thetaIdx P x k j) := by rfl
  rw [hswap, hsig]
  have hS : ∑ k ∈ Finset.univ.filter (· < j), Readings.ramp eta P t k * x.Omega k *
      Real.sin (thetaIdx P x k j) ^ 2 = Readings.SigmaIdx eta P t x j := by
    unfold Readings.SigmaIdx
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    by_cases hk : k < j
    · rw [ite_eq_left hk, ite_eq_left hk, inner_perp_ehat_ehat P x k j (hchart k hk) hj, neg_sq]
    · rw [ite_eq_right hk, ite_eq_right hk]
  have hR : ∑ k ∈ Finset.univ.filter (· < j), Readings.ramp eta P t k * x.Omega k *
      Real.sin (thetaIdx P x k j) * Real.cos (thetaIdx P x k j) = -rhoSum eta P t x j := by
    unfold rhoSum
    rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    by_cases hk : k < j
    · rw [ite_eq_left hk, ite_eq_left hk, inner_perp_ehat_ehat P x k j (hchart k hk) hj,
        inner_ehat_ehat P x k j (hchart k hk) hj]
      ring
    · rw [ite_eq_right hk, ite_eq_right hk, neg_zero]
  rw [hS, hR]
  ring

/-- With frozen `z1 = 0` and `lam = 0`, the control is the blend `(1 - omega1)` of the newest
feedback and `omega1` of the feedback below it. -/
theorem control_frozen_zero {m : ℕ} (pr : SteerProfiles) (P : Planting m) (c : StageClock)
    (F : StageFrozen) (hz : F.z1 = 0) (hl : F.lam = 0) (t : ℝ) (x : StageState m) :
    StageField.control pr P c F t x =
      (1 - StageField.omega1 pr c F t) * Readings.feedback pr.eta P t x m +
        StageField.omega1 pr c F t * Readings.feedback pr.eta P t x (m - 1) := by
  unfold StageField.control
  rw [Stage1Controls.Zdot_eq_zero pr c F hz hl t, zero_div, sub_zero]
  ring

/-- The feedback indexed by `i + 1` is the feedback rate of layer `i`. -/
theorem feedback_eq_feedbackIdx {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (x : StageState m)
    (i : Fin m) : Readings.feedback eta P t x (i.val + 1) = Readings.feedbackIdx eta P t x i := by
  unfold Readings.feedback
  rw [dite_eq_left ⟨Nat.succ_pos _, i.isLt⟩]
  congr 1

/-- During the blend of a stage with `j + 1 ≥ 2` layers and no steer term, the rate of the angle of
the layer below the newest regroups into the main term and the error terms `strainE1` and
`strainE2`. -/
theorem tiltPrev_rate_regroup {j : ℕ} (hj : 1 ≤ j) (pr : SteerProfiles) (P : Planting (j + 1))
    (c : StageClock) (F : StageFrozen) (hz : F.z1 = 0) (hl : F.lam = 0) (t : ℝ)
    (x : StageState (j + 1))
    (hchart : ∀ k : Fin (j + 1), 0 < Readings.zeta P x k 1)
    (hcos_t : Real.cos (tiltChart P x (Fin.last j)) ≠ 0)
    (hcos_p : Real.cos (tiltChart P x ⟨j - 1, by omega⟩) ≠ 0) :
    -(StageField.control pr P c F t x) - Readings.SigmaIdx pr.eta P t x ⟨j - 1, by omega⟩ =
      -((1 - StageField.omega1 pr c F t) *
          (Readings.ramp pr.eta P t ⟨j - 1, by omega⟩ * x.Omega ⟨j - 1, by omega⟩) *
          (Real.sin (thetaIdx P x ⟨j - 1, by omega⟩ (Fin.last j)) /
            Real.cos (tiltChart P x (Fin.last j))) *
          Real.sin (tiltChart P x ⟨j - 1, by omega⟩)) +
      ((1 - StageField.omega1 pr c F t) * strainE1 pr.eta P t x ⟨j - 1, by omega⟩ (Fin.last j) -
        (1 - StageField.omega1 pr c F t) * (-strainE2 pr.eta P t x ⟨j - 1, by omega⟩ (Fin.last j)) *
          Real.tan (tiltChart P x (Fin.last j)) -
        (1 - (1 - StageField.omega1 pr c F t)) * (-rhoSum pr.eta P t x ⟨j - 1, by omega⟩) *
          Real.tan (tiltChart P x ⟨j - 1, by omega⟩)) := by
  set p : Fin (j + 1) := ⟨j - 1, by omega⟩ with hp
  set i : Fin (j + 1) := Fin.last j with hi
  have hpi : i.val = p.val + 1 := by simp [hp, hi]; omega
  have hlt : p < i := Fin.lt_def.2 (by omega)
  have hψ : StageField.control pr P c F t x =
      (1 - (1 - StageField.omega1 pr c F t)) * Readings.feedbackIdx pr.eta P t x p +
        (1 - StageField.omega1 pr c F t) * Readings.feedbackIdx pr.eta P t x i := by
    rw [control_frozen_zero pr P c F hz hl t x]
    have h1 : Readings.feedback pr.eta P t x (j + 1) = Readings.feedbackIdx pr.eta P t x i := by
      rw [← feedback_eq_feedbackIdx]; simp [hi]
    have h2 : Readings.feedback pr.eta P t x (j + 1 - 1) = Readings.feedbackIdx pr.eta P t x p := by
      rw [← feedback_eq_feedbackIdx]; congr 1
    rw [h1, h2]
    ring
  have hFp := feedbackIdx_sigma_form pr.eta P t x p (hchart p) (fun k _ ↦ hchart k) hcos_p
  have hFt := feedbackIdx_sigma_form pr.eta P t x i (hchart i) (fun k _ ↦ hchart k) hcos_t
  have hS : Readings.SigmaIdx pr.eta P t x i - Readings.SigmaIdx pr.eta P t x p =
      strainE1 pr.eta P t x p i +
        (Readings.ramp pr.eta P t p * x.Omega p) * Real.sin (thetaIdx P x p i) ^ 2 := by
    rw [SigmaIdx_sub_eq_strainE1 pr.eta P t x hlt, SigmaBetween_succ pr.eta P t x hpi,
      inner_perp_ehat_ehat P x p i (hchart p) (hchart i), neg_sq]
  have hρ : -rhoSum pr.eta P t x i = -strainE2 pr.eta P t x p i +
      (Readings.ramp pr.eta P t p * x.Omega p) * Real.sin (thetaIdx P x p i) *
        Real.cos (thetaIdx P x p i) := by
    rw [rhoSum_eq_strainE2_add pr.eta P t x hpi, inner_perp_ehat_ehat P x p i (hchart p) (hchart i),
      inner_ehat_ehat P x p i (hchart p) (hchart i)]
    ring
  have hφ : tiltChart P x i = thetaIdx P x p i + tiltChart P x p := by unfold thetaIdx; ring
  have hFp' : Readings.feedbackIdx pr.eta P t x p =
      -Readings.SigmaIdx pr.eta P t x p +
        (-rhoSum pr.eta P t x p) * Real.tan (tiltChart P x p) := by linarith
  have hFt' : Readings.feedbackIdx pr.eta P t x i =
      -Readings.SigmaIdx pr.eta P t x i +
        (-rhoSum pr.eta P t x i) * Real.tan (tiltChart P x i) := by linarith
  exact rate_regroup_identity hφ hcos_t hψ hFp' hFt' hS hρ

end AffineCore.Skeleton.StageAux.OldStrainBlend
