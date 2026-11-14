/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Axis.Coefficients.Space
import Mathlib.Analysis.Complex.Liouville

/-!
# Uniform analytic input for the natural-axis coefficient space

Functions holomorphic on one common complex neighborhood of the whole real parameter interval give
elements of the analytic coefficient space of Appendix B.2. The neighborhood is the closed tube of
radius `ρ` around the interval. A holomorphic function bounded by one on the tube
(`UnitHolomorphic`) has real jets bounded by `m! ρ⁻ᵐ`, by the Cauchy estimates. For `ε < ρ` this is
dominated by the space weight times `radiusLoss (ε / ρ) = ∑ (m + 1)² (ε / ρ)ᵐ`. Such a function
defines a degree-zero element of `AxisSpace I ε` of norm at most `radiusLoss (ε / ρ)`. The main
application is to normalized exponentials `exp (Λ F) / C` with a bound on `Re F` over a compact set,
which give the uniform axis data.

## Main definitions

* `closedTube`: the closed complex tube of radius `ρ` around the window.
* `UnitHolomorphic`: holomorphic on the tube and bounded by one.
* `radiusLoss`: the series `∑ (m + 1)² qᵐ`.
* `UnitHolomorphic.toAxisSpace`: the degree-zero element of `AxisSpace I ε`.
* `normalizedExp`: the normalized exponential `exp (Λ F) / C`.

## Main results

* `UnitHolomorphic.abs_realJet_le`: the Cauchy bound on real jets.
* `UnitHolomorphic.norm_toAxisSpace_le`: the norm bound `radiusLoss (ε / ρ)`.
* `uniform_normalizedExp_axisData_of_compact`: uniform axis data for normalized exponentials.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition B.2: the Cauchy inequality on a complex neighborhood, whose strict radius
  absorbs the factor `(β + 1)²` in the norm (B.4).
-/

public section

noncomputable section

namespace NavierStokes.AnalyticCoefficientBounds

open Set Metric Filter Complex
open scoped Topology ContDiff NNReal
open AxisCoefficientSpace

/-- The closed radius-`ρ` neighborhood of the real parameter interval. -/
@[expose] def closedTube (I : Window) (ρ : ℝ) : Set ℂ :=
  {z | ∃ x ∈ I.interval, dist z (x : ℂ) ≤ ρ}

/-- The closed ball of radius `ρ` about a point of the interval lies in the tube. -/
private theorem closedBall_subset_closedTube (I : Window) (ρ : ℝ)
    {x : ℝ} (hx : x ∈ I.interval) :
    closedBall (x : ℂ) ρ ⊆ closedTube I ρ :=
  fun _ hz ↦ ⟨x, hx, hz⟩

/-- Points of the real interval lie in the tube. -/
private theorem real_mem_closedTube (I : Window) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {x : ℝ} (hx : x ∈ I.interval) : (x : ℂ) ∈ closedTube I ρ :=
  ⟨x, hx, by simpa using hρ⟩

/-- A uniform complex value bound, with holomorphy on a neighborhood of
the same closed tube. No derivative estimates occur in this predicate. -/
structure UnitHolomorphic (I : Window) (ρ : ℝ) (f : ℂ → ℂ) : Prop where
  /-- The function is analytic on a neighborhood of the closed complex tube. -/
  analytic : AnalyticOnNhd ℂ f (closedTube I ρ)
  /-- The function has norm at most one throughout the closed complex tube. -/
  norm_le_one : ∀ z ∈ closedTube I ρ, ‖f z‖ ≤ 1

/-- The real part of a complex jet, evaluated on the real axis. -/
def realJet (f : ℂ → ℂ) (m : ℕ) (x : ℝ) : ℝ :=
  (iteratedDeriv m f (x : ℂ)).re

/-- At a real point of analyticity, the derivative of the real `m`-jet is the real `(m + 1)`-jet. -/
private theorem hasDerivAt_realJet {f : ℂ → ℂ} {x : ℝ}
    (hf : AnalyticAt ℂ f (x : ℂ)) (m : ℕ) :
    HasDerivAt (realJet f m) (realJet f (m + 1) x) x := by
  have hm : AnalyticAt ℂ (iteratedDeriv m f) (x : ℂ) := by
    simpa only [iteratedDeriv_eq_iterate] using hf.iterated_deriv m
  unfold realJet
  simpa only [iteratedDeriv_succ] using hm.differentiableAt.hasDerivAt.real_of_complex

/-- Cauchy estimate: a function bounded by one on the radius-`ρ` tube has `|realJet f m x| ≤ m! ρ⁻ᵐ`
on the interval. -/
private theorem UnitHolomorphic.abs_realJet_le {I : Window} {ρ : ℝ} {f : ℂ → ℂ}
    (hf : UnitHolomorphic I ρ f) (hρ : 0 < ρ) (m : ℕ)
    {x : ℝ} (hx : x ∈ I.interval) :
    |realJet f m x| ≤ (m.factorial : ℝ) * (ρ⁻¹) ^ m := by
  apply (Complex.abs_re_le_norm _).trans
  -- Mathlib's Cauchy estimate retains the exact factorial and radius loss.
  simpa only [mul_one, div_eq_mul_inv, inv_pow] using
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hρ
      (hf.analytic.differentiableOn.diffContOnCl_ball
        (closedBall_subset_closedTube I ρ hx))
      (fun z hz ↦ hf.norm_le_one z (closedBall_subset_closedTube I ρ hx
        (sphere_subset_closedBall hz)))

/-- The loss in passing from a complex radius to the coefficient radius. -/
def radiusLoss (q : ℝ) : ℝ := ∑' m : ℕ, ((m : ℝ) + 1) ^ 2 * q ^ m

/-- For `0 ≤ q < 1`, the series `∑ (m + 1)² qᵐ` defining `radiusLoss q` converges. -/
private theorem summable_radiusLoss {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun m : ℕ ↦ ((m : ℝ) + 1) ^ 2 * q ^ m) := by
  have hn : ‖q‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg hq] using hq1
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hn
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have h0 := summable_geometric_of_norm_lt_one hn
  convert! (h2.add (h1.mul_left 2)).add h0 using 1
  ext m
  ring

/-- `radiusLoss q` is nonnegative for `q ≥ 0`. -/
theorem radiusLoss_nonneg {q : ℝ} (hq : 0 ≤ q) : 0 ≤ radiusLoss q :=
  tsum_nonneg (fun _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hq _))

/-- Each term `(m + 1)² qᵐ` is at most the sum `radiusLoss q`. -/
private theorem term_le_radiusLoss {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    ((m : ℝ) + 1) ^ 2 * q ^ m ≤ radiusLoss q :=
  (summable_radiusLoss hq hq1).le_tsum m
    (fun _ _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hq _))

/-- The Cauchy bound fits the exact degree-zero weight of the paper. -/
private theorem cauchy_bound_le_weight {ε ρ : ℝ} (hε : 0 < ε) (hερ : ε < ρ) (m : ℕ) :
    (m.factorial : ℝ) * (ρ⁻¹) ^ m ≤
      radiusLoss (ε / ρ) * AxisWeightEstimates.weight ε 0 m := by
  have hρ : 0 < ρ := hε.trans hερ
  have hq : 0 ≤ ε / ρ := (div_pos hε hρ).le
  have hq1 : ε / ρ < 1 := (div_lt_one hρ).mpr hερ
  have hpow : (ε / ρ) ^ m * (ε⁻¹) ^ m = (ρ⁻¹) ^ m := by cas
  have heq : ((m : ℝ) + 1) ^ 2 * (ε / ρ) ^ m *
      AxisWeightEstimates.weight ε 0 m = (m.factorial : ℝ) * (ρ⁻¹) ^ m := by
    simp only [AxisWeightEstimates.weight, pow_zero, Nat.choose_self,
      Nat.cast_zero, Nat.cast_one, zero_add, one_pow, one_mul, mul_one]
    calc
      ((m : ℝ) + 1) ^ 2 * (ε / ρ) ^ m *
          ((ε⁻¹) ^ m * (m.factorial : ℝ) / ((m : ℝ) + 1) ^ 2) =
          ((ε / ρ) ^ m * (ε⁻¹) ^ m) * (m.factorial : ℝ) := by cas
      _ = (m.factorial : ℝ) * (ρ⁻¹) ^ m := by rw [hpow, mul_comm]
  rw [← heq]
  exact mul_le_mul_of_nonneg_right (term_le_radiusLoss hq hq1 m)
    (AxisWeightEstimates.weight_pos hε 0 m).le

/-- A coefficient family concentrated at radial degree zero. -/
def degreeZeroJet (f : ℂ → ℂ) (n m : ℕ) (x : ℝ) : ℝ :=
  if n = 0 then realJet f m x else 0

/-- The degree-zero jet of order `m` has the order-`m + 1` jet as derivative within the interval. -/
private theorem UnitHolomorphic.degreeZeroJet_hasDerivWithinAt
    {I : Window} {ρ : ℝ} {f : ℂ → ℂ}
    (hf : UnitHolomorphic I ρ f) (hρ : 0 < ρ) (n m : ℕ)
    {x : ℝ} (hx : x ∈ I.interval) :
    HasDerivWithinAt (degreeZeroJet f n m) (degreeZeroJet f n (m + 1) x) I.interval x := by
  change HasDerivWithinAt (fun y ↦ if n = 0 then realJet f m y else 0)
    (if n = 0 then realJet f (m + 1) x else 0) I.interval x
  by_cases hn : n = 0 <;> simp only [hn, ↓reduceIte]
  exacts [(hasDerivAt_realJet (hf.analytic x (real_mem_closedTube I hρ.le hx)) m).hasDerivWithinAt,
    hasDerivWithinAt_const x I.interval 0]

/-- Each degree-zero jet is bounded by `radiusLoss (ε / ρ)` times the coefficient-space weight. -/
theorem UnitHolomorphic.degreeZeroJet_bound {I : Window} {ε ρ : ℝ} {f : ℂ → ℂ}
    (hf : UnitHolomorphic I ρ f) (hε : 0 < ε) (hερ : ε < ρ)
    (n m : ℕ) {x : ℝ} (hx : x ∈ I.interval) :
    |degreeZeroJet f n m x| ≤
      radiusLoss (ε / ρ) * AxisWeightEstimates.weight ε n m := by
  by_cases hn : n = 0
  · subst n
    simpa only [degreeZeroJet, ↓reduceIte] using
      (hf.abs_realJet_le (hε.trans hερ) m hx).trans (cauchy_bound_le_weight hε hερ m)
  · simp only [degreeZeroJet, ite_eq_right hn, abs_zero]
    exact mul_nonneg (radiusLoss_nonneg (div_nonneg hε.le (hε.trans hερ).le))
      (AxisWeightEstimates.weight_pos hε n m).le

/-- A bounded holomorphic function supplies a degree-zero element
of the compatible coefficient Banach space. -/
@[expose] def UnitHolomorphic.toAxisSpace {I : Window} {ε ρ : ℝ} {f : ℂ → ℂ}
    (hf : UnitHolomorphic I ρ f) (hε : 0 < ε) (hερ : ε < ρ) : AxisSpace I ε :=
  ofJetFamily I (AxisWeightEstimates.weight ε) (AxisWeightEstimates.weight_pos hε)
    (degreeZeroJet f)
    (fun n m ↦ by
      intro x hx
      exact (hf.degreeZeroJet_hasDerivWithinAt (hε.trans hερ) n m hx).continuousWithinAt)
    (fun n m _ hx ↦ by exact hf.degreeZeroJet_hasDerivWithinAt (hε.trans hερ) n m hx)
    (radiusLoss (ε / ρ)) (radiusLoss_nonneg (div_nonneg hε.le (hε.trans hερ).le))
    (fun n m _ hx ↦ by exact hf.degreeZeroJet_bound hε hερ n m hx)

/-- The coefficient-space norm of a unit-holomorphic function is at most `radiusLoss (ε / ρ)`. -/
private theorem UnitHolomorphic.norm_toAxisSpace_le {I : Window} {ε ρ : ℝ} {f : ℂ → ℂ}
    (hf : UnitHolomorphic I ρ f) (hε : 0 < ε) (hερ : ε < ρ) :
    ‖hf.toAxisSpace hε hερ‖ ≤ radiusLoss (ε / ρ) := by
  unfold UnitHolomorphic.toAxisSpace
  exact norm_ofJetFamily_le _ _ _ _ _ _ _ _ _

/-- The degree-`n` coefficient of `toAxisSpace` is `Re f` for `n = 0` and zero otherwise. -/
theorem UnitHolomorphic.coefficient_toAxisSpace {I : Window} {ε ρ : ℝ} {f : ℂ → ℂ}
    (hf : UnitHolomorphic I ρ f) (hε : 0 < ε) (hερ : ε < ρ)
    (n : ℕ) {x : ℝ} (hx : x ∈ I.interval) :
    coefficient I (AxisWeightEstimates.weight ε) (hf.toAxisSpace hε hερ) n x =
      if n = 0 then (f (x : ℂ)).re else 0 := by
  unfold UnitHolomorphic.toAxisSpace
  rw [coefficient_ofJetFamily _ _ _ _ _ _ _ _ _ n hx]
  simp only [degreeZeroJet, realJet, iteratedDeriv_zero]

/-- The normalized axis exponential, defined on the whole complex plane
but bounded using the common complex neighborhood. -/
def normalizedExp (F : ℂ → ℂ) (Λ C : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((Λ : ℂ) * F z) / (C : ℂ)

/-- One lower bound on `C` supplies all derivative bounds simultaneously.
The upper bound on `Re F` is imposed on the complex tube, not only on its real axis. -/
private theorem normalizedExp_unitHolomorphic {I : Window} {ρ Λ C M : ℝ} {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F (closedTube I ρ))
    (hM : ∀ z ∈ closedTube I ρ, (F z).re ≤ M)
    (hΛ : 0 ≤ Λ) (hC : Real.exp (Λ * M) ≤ C) :
    UnitHolomorphic I ρ (normalizedExp F Λ C) := by
  have hCpos : 0 < C := (Real.exp_pos _).trans_le hC
  have hCne : (C : ℂ) ≠ 0 := by exact_mod_cast hCpos.ne'
  constructor
  · intro z hz
    unfold normalizedExp
    exact ((analyticAt_const.mul (hF z hz)).cexp).div analyticAt_const hCne
  · intro z hz
    simp only [normalizedExp, norm_div, Complex.norm_exp, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hCpos, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    apply (div_le_one hCpos).mpr
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hM z hz) hΛ)).trans hC

/-- Supremum over a fixed compact complex set, used for the
normalization threshold `exp(Λ sup Re F)`. -/
def realPartSup (F : ℂ → ℂ) (K : Set ℂ) : ℝ :=
  sSup ((fun z ↦ (F z).re) '' K)

/-- `realPartSup F K` bounds the real part of a continuous function on a compact set. -/
theorem re_le_realPartSup {F : ℂ → ℂ} {K : Set ℂ}
    (hK : IsCompact K) (hF : ContinuousOn F K) {z : ℂ} (hz : z ∈ K) :
    (F z).re ≤ realPartSup F K :=
  le_csSup (hK.bddAbove_image (Complex.continuous_re.comp_continuousOn hF))
    (mem_image_of_mem (fun z ↦ (F z).re) hz)

/-- At a real point where `F` is real, `Re (normalizedExp F Λ C) = exp (Λ Re F) / C`. -/
private theorem normalizedExp_re_of_real {F : ℂ → ℂ} {Λ C x : ℝ}
    (hreal : (F (x : ℂ)).im = 0) :
    (normalizedExp F Λ C (x : ℂ)).re = Real.exp (Λ * (F (x : ℂ)).re) / C := by
  have heq : F (x : ℂ) = ((F (x : ℂ)).re : ℂ) := by
    apply Complex.ext <;> simp [hreal]
  rw [normalizedExp, heq, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    ← Complex.ofReal_div, Complex.ofReal_re]
  simp only [Complex.ofReal_re]

/-- Uniform degree-zero axis data from a function analytic on a compact neighborhood `K` of the
tube: fix `I, ε, ρ, K, F`; then for every `Λ ≥ 0` and every `C ≥ exp (Λ sup_K Re F)` the element
with degree-zero coefficient `exp (Λ F) / C` has norm at most `radiusLoss (ε / ρ)`, a bound
independent of `Λ` and `C`. -/
theorem uniform_normalizedExp_axisData_of_compact
    {I : Window} {ε ρ : ℝ} {F : ℂ → ℂ} {K : Set ℂ}
    (hε : 0 < ε) (hερ : ε < ρ)
    (hK : IsCompact K) (hF : AnalyticOnNhd ℂ F K)
    (hcover : ∀ x ∈ I.interval, closedBall (x : ℂ) ρ ⊆ K)
    (hreal : ∀ x ∈ I.interval, (F (x : ℂ)).im = 0) :
    ∀ Λ : ℝ, 0 ≤ Λ → ∀ C : ℝ, Real.exp (Λ * realPartSup F K) ≤ C →
      ∃ a : AxisSpace I ε,
        ‖a‖ ≤ radiusLoss (ε / ρ) ∧
        (∀ x ∈ I.interval, coefficient I (AxisWeightEstimates.weight ε) a 0 x =
          Real.exp (Λ * (F (x : ℂ)).re) / C) ∧
        (∀ n : ℕ, n ≠ 0 → ∀ x ∈ I.interval,
          coefficient I (AxisWeightEstimates.weight ε) a n x = 0) := by
  intro Λ hΛ C hC
  have hsub : closedTube I ρ ⊆ K := fun z ⟨x, hx, hz⟩ ↦ hcover x hx hz
  let hf := normalizedExp_unitHolomorphic (hF.mono hsub)
    (fun z hz ↦ re_le_realPartSup hK hF.continuousOn (hsub hz)) hΛ hC
  refine ⟨hf.toAxisSpace hε hερ, hf.norm_toAxisSpace_le hε hερ, fun x hx ↦ ?_,
    fun n hn x hx ↦ ?_⟩
  · rw [hf.coefficient_toAxisSpace hε hερ 0 hx, ite_eq_left rfl]
    exact normalizedExp_re_of_real (hreal x hx)
  · rw [hf.coefficient_toAxisSpace hε hερ n hx, ite_eq_right hn]

end NavierStokes.AnalyticCoefficientBounds
