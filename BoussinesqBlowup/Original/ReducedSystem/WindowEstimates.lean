/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.ReducedSystem.Prufer
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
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
import Mathlib.Topology.Sheaves.Init

/-!
# Lemma E.1: a bracket on the ratio and small-angle bounds

Facts about the pre-crossing run of a stage that the numerical windows read. Under the hypotheses of
Lemma 2.1 the ratio `V / Θ` never exceeds the larger of its starting value and `sqrt(ψ₀^2 + C^2)`
(`lemmaE1_c_bracket`), since the torque is at most one and the Riccati equation pulls the ratio down
above that level.

The rest are tools for the window certificates: the first two derivatives of the over-tilt control
`arctan(ψ₀ g) / ψ₀` (`lemmaE1_k_PD2`), used for the second derivative of the control in W5, Taylor
bounds for sine and cosine, and polynomial enclosures of `sin x` and `tan x` for small `x ≥ 0`
(`lemmaE1_k_sin_small`, `lemmaE1_k_tan_small`).
-/

public section

noncomputable section
open Real Set

namespace BoussinesqBlowup.WindowEstimates

/-- Exit barrier. Let `r` be continuous on `[a, b]` and `M` continuous and monotone, with
`r(a) ≤ M(a)`. If `r' ≤ 0` wherever `r > M`, then `r ≤ M` on all of `[a, b]`. -/
private theorem lemmaE1_c_bracket_exit_aux {r r' M : ℝ → ℝ} {a b : ℝ}
    (hrc : ContinuousOn r (Icc a b)) (hMc : ContinuousOn M (Icc a b)) (hMm : MonotoneOn M (Icc a b))
    (hr : ∀ t ∈ Ioo a b, HasDerivAt r (r' t) t) (hneg : ∀ t ∈ Ioo a b, M t < r t → r' t ≤ 0)
    (ha : r a ≤ M a) : ∀ t ∈ Icc a b, r t ≤ M t := by
  intro t₁ ht₁
  by_contra hpos
  push Not at hpos
  set S : Set ℝ := Icc a t₁ ∩ (fun t ↦ r t - M t) ⁻¹' (Iic 0)
  have hSc : IsClosed S :=
    ((hrc.sub hMc).mono (Icc_subset_Icc_right ht₁.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have haS : a ∈ S := ⟨⟨le_rfl, ht₁.1⟩, by simp only [mem_preimage, mem_Iic]; linarith⟩
  have hSne : S.Nonempty := ⟨a, haS⟩
  have hSbdd : BddAbove S := ⟨t₁, fun s hs ↦ hs.1.2⟩
  set t₀ := sSup S
  have ht₀S : t₀ ∈ S := hSc.csSup_mem hSne hSbdd
  have hat₀ : a ≤ t₀ := ht₀S.1.1
  have ht₀t₁ : t₀ ≤ t₁ := ht₀S.1.2
  have hPt₀ : r t₀ - M t₀ ≤ 0 := ht₀S.2
  have hlt : t₀ < t₁ := lt_of_le_of_ne ht₀t₁ (fun h ↦ by rw [h] at hPt₀; linarith)
  have hposI : ∀ s, t₀ < s → s ≤ t₁ → M s < r s := by
    intro s hs1 hs2
    by_contra hle
    push Not at hle
    have hsS : s ∈ S := ⟨⟨hat₀.trans hs1.le, hs2⟩, by simp only [mem_preimage, mem_Iic]; linarith⟩
    exact absurd (le_csSup hSbdd hsS) (not_le.2 hs1)
  have ht₁b : t₁ ≤ b := ht₁.2
  have hder : ∀ s ∈ Ioo t₀ t₁, HasDerivAt r (r' s) s ∧ r' s ≤ 0 := fun s hs ↦
    ⟨hr s ⟨lt_of_le_of_lt hat₀ hs.1, lt_of_lt_of_le hs.2 ht₁b⟩,
      hneg s ⟨lt_of_le_of_lt hat₀ hs.1, lt_of_lt_of_le hs.2 ht₁b⟩ (hposI s hs.1 hs.2.le)⟩
  have hanti : AntitoneOn r (Icc t₀ t₁) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact hrc.mono (Icc_subset_Icc hat₀ ht₁b)
    · rw [interior_Icc]; exact fun s hs ↦ (hder s hs).1.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro s hs; rw [(hder s hs).1.deriv]; exact (hder s hs).2
  have h1 : r t₁ ≤ r t₀ := hanti (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt.le
  have h2 : M t₀ ≤ M t₁ := hMm ⟨hat₀, ht₀t₁.trans ht₁b⟩ ht₁ ht₀t₁
  linarith

/-- Lemma E.1, the bracket on the ratio. Under the hypotheses of Lemma 2.1, for every slow time up
to the crossing, `V / Θ ≤ max(V(0) / Θ(0), sqrt(ψ₀^2 + C^2))`. -/
theorem lemmaE1_c_bracket {ψ₀ c₀ Θ₀ W₀ sv : ℝ} {p : ℝ → ℝ} {x : ℝ → St}
    (h : BoussinesqBlowup.ReducedSystem.IsRunToCrossing ψ₀ c₀ Θ₀ W₀ sv p x) :
    ∀ s ∈ Icc 0 sv, (x s).V / (x s).Θ ≤
      max ((x 0).V / (x 0).Θ) (Real.sqrt (feedDen ψ₀ (x s).C)) := by
  obtain ⟨hcont, hder⟩ := h.solves
  have hpos := ReducedSystem.amplitudes_pos h
  obtain ⟨_, -, hCm, hCnn⟩ := ReducedSystem.clock_nonneg_monotoneOn h
  have hΘd : ∀ s ∈ Ioo 0 sv,
      HasDerivAt (fun s ↦ (x s).Θ) ((x s).V / feedDen ψ₀ (x s).C) s := by
    intro s hs
    have := (hasDerivAt_pi.1 (hder s hs)) 2
    simpa [rsField, St.Θ] using this
  have hVd : ∀ s ∈ Ioo 0 sv,
      HasDerivAt (fun s ↦ (x s).V) (torque ψ₀ (p s) (x s).C * (x s).Θ) s := by
    intro s hs
    have := (hasDerivAt_pi.1 (hder s hs)) 3
    simpa [rsField, St.V] using this
  have hΘc : ContinuousOn (fun s ↦ (x s).Θ) (Icc 0 sv) :=
    (continuous_apply 2).comp_continuousOn hcont
  have hVc : ContinuousOn (fun s ↦ (x s).V) (Icc 0 sv) :=
    (continuous_apply 3).comp_continuousOn hcont
  have hCc : ContinuousOn (fun s ↦ (x s).C) (Icc 0 sv) :=
    (continuous_apply 0).comp_continuousOn hcont
  have hΘ0 : (x 0).Θ = Θ₀ := by rw [h.init]; simp [rsInit, St.Θ]
  have hΘpos : ∀ s ∈ Icc 0 sv, 0 < (x s).Θ := by
    intro s hs
    rcases hs.1.eq_or_lt with h0 | h0
    · rw [← h0, hΘ0]; exact h.Θ₀_pos
    · exact (hpos s ⟨h0, hs.2⟩).1
  have htorque : ∀ s ∈ Ioo 0 sv, torque ψ₀ (p s) (x s).C ≤ 1 := by
    intro s hs
    obtain ⟨h0, h1⟩ := h.range s (Ioo_subset_Icc_self hs)
    have hsin : 0 ≤ sin (ψ₀ * p s) := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
    have : 0 ≤ (x s).C * sin (ψ₀ * p s) / ψ₀ :=
      div_nonneg (mul_nonneg (hCnn s (Ioo_subset_Icc_self hs)) hsin) h.ψ₀_pos.le
    unfold torque
    linarith [cos_le_one (ψ₀ * p s)]
  have hrd : ∀ s ∈ Ioo 0 sv, HasDerivAt (fun s ↦ (x s).V / (x s).Θ)
      ((torque ψ₀ (p s) (x s).C * (x s).Θ * (x s).Θ -
          (x s).V * ((x s).V / feedDen ψ₀ (x s).C)) / (x s).Θ ^ 2) s := fun s hs ↦
    (hVd s hs).div (hΘd s hs) (hΘpos s (Ioo_subset_Icc_self hs)).ne'
  have hrc : ContinuousOn (fun s ↦ (x s).V / (x s).Θ) (Icc 0 sv) :=
    hVc.div hΘc (fun s hs ↦ (hΘpos s hs).ne')
  have hMc : ContinuousOn (fun s ↦ max ((x 0).V / (x 0).Θ) (Real.sqrt (feedDen ψ₀ (x s).C)))
      (Icc 0 sv) := by
    unfold feedDen
    exact continuousOn_const.sup
      (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.add (hCc.pow 2)))
  have hMm : MonotoneOn (fun s ↦ max ((x 0).V / (x 0).Θ) (Real.sqrt (feedDen ψ₀ (x s).C)))
      (Icc 0 sv) := by
    intro s hs t ht hst
    have hC : (x s).C ≤ (x t).C := hCm hs ht hst
    have hC0 : 0 ≤ (x s).C := hCnn s hs
    refine max_le_max le_rfl (Real.sqrt_le_sqrt ?_)
    unfold feedDen
    nlinarith
  have hneg : ∀ s ∈ Ioo 0 sv,
      max ((x 0).V / (x 0).Θ) (Real.sqrt (feedDen ψ₀ (x s).C)) < (x s).V / (x s).Θ →
      (torque ψ₀ (p s) (x s).C * (x s).Θ * (x s).Θ -
          (x s).V * ((x s).V / feedDen ψ₀ (x s).C)) / (x s).Θ ^ 2 ≤ 0 := by
    intro s hs hlt
    have hΘ := hΘpos s (Ioo_subset_Icc_self hs)
    have hm : 0 < feedDen ψ₀ (x s).C := by have := h.ψ₀_pos; unfold feedDen; positivity
    have hsq : Real.sqrt (feedDen ψ₀ (x s).C) < (x s).V / (x s).Θ :=
      lt_of_le_of_lt (le_max_right _ _) hlt
    have hsq0 : 0 ≤ Real.sqrt (feedDen ψ₀ (x s).C) := Real.sqrt_nonneg _
    have hsq2 : Real.sqrt (feedDen ψ₀ (x s).C) ^ 2 = feedDen ψ₀ (x s).C := Real.sq_sqrt hm.le
    have hV : Real.sqrt (feedDen ψ₀ (x s).C) * (x s).Θ < (x s).V := (lt_div_iff₀ hΘ).1 hsq
    have hV2 : feedDen ψ₀ (x s).C * (x s).Θ ^ 2 < (x s).V ^ 2 := by
      have h0 : 0 ≤ Real.sqrt (feedDen ψ₀ (x s).C) * (x s).Θ := mul_nonneg hsq0 hΘ.le
      nlinarith
    have hnum : torque ψ₀ (p s) (x s).C * (x s).Θ * (x s).Θ -
        (x s).V * ((x s).V / feedDen ψ₀ (x s).C) ≤ 0 := by
      have h3 : (x s).Θ ^ 2 < (x s).V * ((x s).V / feedDen ψ₀ (x s).C) := by
        rw [← mul_div_assoc, lt_div_iff₀ hm]
        nlinarith
      nlinarith [htorque s hs, mul_pos hΘ hΘ]
    exact div_nonpos_iff.2 (Or.inr ⟨hnum, (pow_pos hΘ 2).le⟩)
  exact lemmaE1_c_bracket_exit_aux hrc hMc hMm hrd hneg (le_max_left _ _)

/-- The fourth-order Taylor polynomial is a global upper bound for cosine. -/
theorem cos_le_taylor_four (x : ℝ) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  wlog hx : 0 ≤ x generalizing x
  · simpa [Even.neg_pow (⟨2, rfl⟩ : Even 4)] using this (-x) (by linarith)
  let f : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t
  have hmono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro t ht
    have hderiv : deriv f t = -t + t ^ 3 / 6 + sin t := by
      simp (disch := fun_prop) [f]
      ring
    rw [hderiv]
    linarith [sin_ge_sub_cube (interior_subset ht : t ∈ Ici 0)]
  simpa [f] using hmono (by simp) hx hx

/-- The fifth-order Taylor polynomial is an upper bound for sine on the nonnegative axis. -/
private theorem sin_le_taylor_five {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f : ℝ → ℝ := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - sin t
  have hmono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro t _
    have hderiv : deriv f t = 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t := by
      simp (disch := fun_prop) [f]
      ring
    rw [hderiv]
    linarith [cos_le_taylor_four t]
  simpa [f] using hmono (by simp) hx hx

/-- The sixth-order Taylor polynomial is a global lower bound for cosine. -/
private theorem taylor_six_le_cos (x : ℝ) : 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ cos x := by
  wlog hx : 0 ≤ x generalizing x
  · simpa [Even.neg_pow (⟨2, rfl⟩ : Even 4), Even.neg_pow (⟨3, rfl⟩ : Even 6)] using
      this (-x) (by linarith)
  let f : ℝ → ℝ := fun t ↦ cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)
  have hmono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro t ht
    have hderiv : deriv f t = -sin t + t - t ^ 3 / 6 + t ^ 5 / 120 := by
      simp (disch := fun_prop) [f]
      ring
    rw [hderiv]
    linarith [sin_le_taylor_five (interior_subset ht : t ∈ Ici 0)]
  simpa [f] using hmono (by simp) hx hx

/-- Derivatives of the over-tilt control. If `g` has derivative `gd` near `u` with `gd u = g₁`, and
`gd` has derivative `g₂` at `u`, then `arctan(ψ₀ g) / ψ₀` has derivative `g₁ / (1 + ψ₀^2 g^2)` at
`u`, and that quotient `gd / (1 + ψ₀^2 g^2)` has derivative
`g₂ / (1 + ψ₀^2 g^2) - 2 ψ₀^2 g g₁^2 / (1 + ψ₀^2 g^2)^2`. -/
theorem lemmaE1_k_PD2 {ψ₀ u g₁ g₂ : ℝ} {g gd : ℝ → ℝ} (hψ : ψ₀ ≠ 0)
    (hg : ∀ᶠ v in nhds u, HasDerivAt g (gd v) v) (hg₁ : gd u = g₁) (hgd : HasDerivAt gd g₂ u) :
    HasDerivAt (fun v ↦ arctan (ψ₀ * g v) / ψ₀) (g₁ / (1 + ψ₀ ^ 2 * g u ^ 2)) u ∧
      HasDerivAt (fun v ↦ gd v / (1 + ψ₀ ^ 2 * g v ^ 2))
        (g₂ / (1 + ψ₀ ^ 2 * g u ^ 2) - 2 * ψ₀ ^ 2 * g u * g₁ ^ 2 /
          (1 + ψ₀ ^ 2 * g u ^ 2) ^ 2) u := by
  subst hg₁
  have hgu : HasDerivAt g (gd u) u := hg.self_of_nhds
  have h2 : (1 : ℝ) + ψ₀ ^ 2 * g u ^ 2 ≠ 0 := by positivity
  constructor
  · refine ((hgu.const_mul ψ₀).arctan.div_const ψ₀).congr_deriv ?_
    field_simp
  · have hden : HasDerivAt (fun v ↦ 1 + ψ₀ ^ 2 * g v ^ 2) (ψ₀ ^ 2 * (2 * g u * gd u)) u :=
      (((hgu.fun_pow 2).const_mul (ψ₀ ^ 2)).const_add 1).congr_deriv (by norm_num)
    refine (hgd.div hden h2).congr_deriv ?_
    rw [div_sub_div _ _ h2 (pow_ne_zero 2 h2), div_eq_div_iff (pow_ne_zero 2 h2)
      (mul_ne_zero h2 (pow_ne_zero 2 h2))]
    ring

/-- For `x ≥ 0`, `x (1 - x^2 / 6) ≤ sin x ≤ x (1 - x^2 / 6 + x^4 / 120)`. -/
theorem lemmaE1_k_sin_small {x : ℝ} (hx0 : 0 ≤ x) :
    x * (1 - x ^ 2 / 6) ≤ sin x ∧ sin x ≤ x * (1 - x ^ 2 / 6 + x ^ 4 / 120) := by
  constructor
  · have := Real.sin_ge_sub_cube hx0
    nlinarith
  · nlinarith [sin_le_taylor_five hx0]

/-- For `0 ≤ x ≤ 0.02`, `x (1 + x^2 / 3) ≤ tan x ≤ x (1 + x^2 / 3 + 0.14 x^4)`. -/
theorem lemmaE1_k_tan_small {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 0.02) :
    x * (1 + x ^ 2 / 3) ≤ tan x ∧ tan x ≤ x * (1 + x ^ 2 / 3 + 0.14 * x ^ 4) := by
  have h4 := cos_le_taylor_four x
  have h5 := sin_le_taylor_five hx0
  have h6 := taylor_six_le_cos x
  have h3 := Real.sin_ge_sub_cube hx0
  have hcos : 0 < cos x :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  have hx2 : x ^ 2 ≤ 0.0004 := by nlinarith
  rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hcos, div_le_iff₀ hcos]
  constructor
  · have hA : 0 ≤ x * (1 + x ^ 2 / 3) := by positivity
    have hk : 0 ≤ x ^ 5 * (1 / 8 - x ^ 2 / 72) := mul_nonneg (pow_nonneg hx0 5) (by nlinarith)
    calc x * (1 + x ^ 2 / 3) * cos x ≤ x * (1 + x ^ 2 / 3) * (1 - x ^ 2 / 2 + x ^ 4 / 24) :=
          mul_le_mul_of_nonneg_left (by linarith) hA
      _ ≤ sin x := by linarith
  · have hA : 0 ≤ x * (1 + x ^ 2 / 3 + 0.14 * x ^ 4) := by positivity
    have h64 : x ^ 6 ≤ x ^ 4 := by nlinarith [pow_nonneg hx0 4]
    have hk : 0 ≤ 1 / 150 - 23 / 400 * x ^ 2 + 29 / 5400 * x ^ 4 - 7 / 36000 * x ^ 6 := by linarith
    have hk' := mul_nonneg (pow_nonneg hx0 5) hk
    calc sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by linarith
      _ ≤ x * (1 + x ^ 2 / 3 + 0.14 * x ^ 4) * (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) := by
          linarith
      _ ≤ x * (1 + x ^ 2 / 3 + 0.14 * x ^ 4) * cos x := mul_le_mul_of_nonneg_left (by linarith) hA

end BoussinesqBlowup.WindowEstimates
