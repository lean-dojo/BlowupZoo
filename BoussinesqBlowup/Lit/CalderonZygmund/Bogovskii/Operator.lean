/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.MeasureTheory.Measure.Haar.Unique

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

public import BoussinesqBlowup.Lit.CalderonZygmund.Bogovskii.Operator.Basic

/-!
# The divergence of Bogovskii's operator and its `L^q` bound

The divergence of Bogovskii's field is `divE (bogOp η g) = (∫ η) g - (∫ g) η` (`divE_bogOp`), from
the traces of the terms with derivatives on `g` and on `η` (`sum_bogOp_fderiv_right_apply`,
`sum_bogOp_fderiv_left_apply`). A pointwise bound by a convolution with `C (|z| + |z|^(1-n))`
(`norm_bogOp_le_integral`) makes Bogovskii's operator bounded on every `L^q` for data supported in
a fixed ball (`eLpNorm_bogOp_le`). The planar `BoussinesqBlowup.Lit.bogPiece` is its case `n = 2`.
The definitions, the kernel bounds, the smoothness and the changes of variables are in
`BoussinesqBlowup.Lit.CalderonZygmund.Bogovskii.Operator.Basic`.

## References

* M. E. Bogovskii, *Solution of the first boundary value problem for the equation of continuity of
  an incompressible medium*, Dokl. Akad. Nauk SSSR 248 (1979), no. 5, 1037–1040 (Russian),
  [Math-Net.Ru](https://www.mathnet.ru/eng/dan43056); English translation in Sov. Math. Dokl. 20
  (1979), 1094–1098. The origin of the operator.
-/

public section

set_option maxSynthPendingDepth 3
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal Convolution
noncomputable section
namespace BoussinesqBlowup.Lit.CalderonZygmund
variable {n : ℕ}

/-- The trace of the terms with derivatives on `g`:
`Σⱼ (bogOp η (∂ⱼ g) x)ⱼ = ∫ Φ(x, z) Dg(x - z) z dz`. -/
private theorem sum_bogOp_fderiv_right_apply {η g : En n → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (x : En n) :
    ∑ j : Fin n, (bogOp η (fun y ↦ fderiv ℝ g y (EuclideanSpace.single j (1 : ℝ))) x) j
      = ∫ z, bogPhi η x z * fderiv ℝ g (x - z) z := by
  classical
  have hI : ∀ j : Fin n, Integrable (fun z : En n ↦
      fderiv ℝ g (x - z) (EuclideanSpace.single j (1 : ℝ)) • bogKer η x z) volume := by
    intro j
    obtain ⟨hg', hg'c, -⟩ := smoothCpt_fderiv_apply hg hgc (EuclideanSpace.single j (1 : ℝ))
    exact bogOp_integrable hη hηc hg'.continuous hg'c x
  have hcoord : ∀ j : Fin n,
      (bogOp η (fun y ↦ fderiv ℝ g y (EuclideanSpace.single j (1 : ℝ))) x) j
        = ∫ z, fderiv ℝ g (x - z) (EuclideanSpace.single j (1 : ℝ)) * (bogPhi η x z * z j) := by
    intro j
    have h1 := (EuclideanSpace.proj j : En n →L[ℝ] ℝ).integral_comp_comm (hI j)
    simp only [bogOp]
    rw [show (∫ z, fderiv ℝ g (x - z) (EuclideanSpace.single j (1 : ℝ)) • bogKer η x z) j
        = (EuclideanSpace.proj j : En n →L[ℝ] ℝ)
            (∫ z, fderiv ℝ g (x - z) (EuclideanSpace.single j (1 : ℝ)) • bogKer η x z) from rfl,
              ← h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [EuclideanSpace.coe_proj, bogKer, PiLp.smul_apply, smul_eq_mul]
  have hIj : ∀ j : Fin n, Integrable (fun z : En n ↦
      fderiv ℝ g (x - z) (EuclideanSpace.single j (1 : ℝ)) * (bogPhi η x z * z j)) volume := by
    intro j
    refine (((EuclideanSpace.proj j : En n →L[ℝ] ℝ).integrable_comp (hI j))).congr
      (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [EuclideanSpace.coe_proj, bogKer, PiLp.smul_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl fun j _ ↦ hcoord j, ← integral_finsetSum _ fun j _ ↦ hIj j]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  have hsum : ∑ j, z j • EuclideanSpace.single j (1 : ℝ) = z := by
    simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
      using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr z
  have hz : fderiv ℝ g (x - z) z
      = ∑ j, z j * fderiv ℝ g (x - z) (EuclideanSpace.single j (1 : ℝ)) := by
    calc fderiv ℝ g (x - z) z =
          fderiv ℝ g (x - z) (∑ j, z j • EuclideanSpace.single j (1 : ℝ)) := by
          grind
      _ = ∑ j, z j * fderiv ℝ g (x - z) (EuclideanSpace.single j (1 : ℝ)) := by norm_num
  beta_reduce
  rw [hz, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The trace of the terms with derivatives on `η`: `Σⱼ (bogOp (∂ⱼ η) g x)ⱼ` as an integral of `g`
against the ray integral of `Dη`. -/
private theorem sum_bogOp_fderiv_left_apply {η g : En n → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (x : En n) :
    ∑ j : Fin n, (bogOp (fun y ↦ fderiv ℝ η y (EuclideanSpace.single j (1 : ℝ))) g x) j
      = ∫ z, g (x - z) * ∫ t in Ioi (0 : ℝ), fderiv ℝ η (x + t • z) z * (1 + t) ^ (n - 1) := by
  classical
  have hsm : ∀ j : Fin n, ContDiff ℝ ∞ (fun y ↦ fderiv ℝ η y (EuclideanSpace.single j (1 : ℝ)))
      ∧ HasCompactSupport (fun y ↦ fderiv ℝ η y (EuclideanSpace.single j (1 : ℝ))) := fun j ↦
    let h := smoothCpt_fderiv_apply hη hηc (EuclideanSpace.single j (1 : ℝ)); ⟨h.1, h.2.1⟩
  have hI : ∀ j : Fin n, Integrable (fun z : En n ↦
      g (x - z) • bogKer (fun y ↦ fderiv ℝ η y (EuclideanSpace.single j (1 : ℝ))) x z) volume :=
    fun j ↦ bogOp_integrable (hsm j).1 (hsm j).2 hg.continuous hgc x
  have hcoord : ∀ j : Fin n,
      (bogOp (fun y ↦ fderiv ℝ η y (EuclideanSpace.single j (1 : ℝ))) g x) j
        = ∫ z, g (x - z) * (bogPhi (fun y ↦ fderiv ℝ η y (EuclideanSpace.single j (1 : ℝ))) x z
            * z j) := by
    intro j
    have h1 := (EuclideanSpace.proj j : En n →L[ℝ] ℝ).integral_comp_comm (hI j)
    simp only [bogOp]
    rw [show (∫ z, g (x - z) • bogKer (fun y ↦
        fderiv ℝ η y (EuclideanSpace.single j (1 : ℝ))) x z) j
        = (EuclideanSpace.proj j : En n →L[ℝ] ℝ)
            (∫ z, g (x - z) • bogKer (fun y ↦ fderiv ℝ η y (EuclideanSpace.single j (1 : ℝ))) x z)
        from rfl, ← h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [EuclideanSpace.coe_proj, bogKer, PiLp.smul_apply, smul_eq_mul]
  have hIj : ∀ j : Fin n, Integrable (fun z : En n ↦
      g (x - z) * (bogPhi (fun y ↦ fderiv ℝ η y (EuclideanSpace.single j (1 : ℝ))) x z * z j))
      volume := by
    intro j
    refine (((EuclideanSpace.proj j : En n →L[ℝ] ℝ).integrable_comp (hI j))).congr
      (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [EuclideanSpace.coe_proj, bogKer, PiLp.smul_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl fun j _ ↦ hcoord j, ← integral_finsetSum _ fun j _ ↦ hIj j]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  beta_reduce
  rw [← Finset.mul_sum]
  congr 1
  have hbasis : ∀ y : En n, fderiv ℝ η y z
      = ∑ j, z j * fderiv ℝ η y (EuclideanSpace.single j (1 : ℝ)) := by
    intro y
    have hsum : ∑ j, z j • EuclideanSpace.single j (1 : ℝ) = z := by
      simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
        using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr z
    calc fderiv ℝ η y z = fderiv ℝ η y (∑ j, z j • EuclideanSpace.single j (1 : ℝ)) := by rw [hsum]
      _ = ∑ j, z j * fderiv ℝ η y (EuclideanSpace.single j (1 : ℝ)) := by norm_num
  by_cases hz : z = 0
  · subst hz
    simp
  · have hint : ∀ j : Fin n, IntegrableOn (fun t : ℝ ↦
        fderiv ℝ η (x + t • z) (EuclideanSpace.single j (1 : ℝ)) * (1 + t) ^
          (n - 1)) (Ioi 0) volume :=
      fun j ↦ bogPhi_integrableOn (hsm j).1 (hsm j).2 x z hz (n - 1)
    calc ∑ j, bogPhi (fun y ↦ fderiv ℝ η y (EuclideanSpace.single j (1 : ℝ))) x z * z j
        = ∑ j, ∫ t in Ioi (0 : ℝ), z j * (fderiv ℝ η (x + t • z) (EuclideanSpace.single j (1 : ℝ))
            * (1 + t) ^ (n - 1)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [bogPhi]
          rw [mul_comm, ← integral_const_mul]
      _ = ∫ t in Ioi (0 : ℝ), ∑ j, z j * (fderiv ℝ η (x + t • z) (EuclideanSpace.single j (1 : ℝ))
            * (1 + t) ^ (n - 1)) :=
          (integral_finsetSum _ fun j _ ↦ (hint j).const_mul (z j)).symm
      _ = ∫ t in Ioi (0 : ℝ), fderiv ℝ η (x + t • z) z * (1 + t) ^ (n - 1) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          rw [hbasis (x + t • z), Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The divergence of Bogovskii's field: `divE (bogOp η g) x = (∫ η) g x - (∫ g) η x`. -/
theorem divE_bogOp {η g : En n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (x : En n) :
    divE (bogOp η g) x = (∫ y, η y) * g x - (∫ y, g y) * η x := by
  classical
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    have h0 : Module.finrank ℝ (En 0) = 0 := by simp
    have hS : Subsingleton (En 0) := (Module.finrank_zero_iff (R := ℝ)).mp h0
    have hL : divE (bogOp η g) x = 0 := by simp [divE]
    have hη' : η = fun _ ↦ η x := funext fun y ↦ by rw [Subsingleton.elim y x]
    have hg' : g = fun _ ↦ g x := funext fun y ↦ by rw [Subsingleton.elim y x]
    rw [hL, hη', hg']
    simp only [integral_const, smul_eq_mul]
    ring
  · have : Nontrivial (En n) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hnpos)
    have h1 : divE (bogOp η g) x
        = ∑ j : Fin n, (bogOp (fun y ↦ fderiv ℝ η y (EuclideanSpace.single j (1 : ℝ))) g x) j
          + ∑ j : Fin n,
            (bogOp η (fun y ↦ fderiv ℝ g y (EuclideanSpace.single j (1 : ℝ))) x) j := by
      simp only [divE, fderiv_bogOp_apply hη hηc (hg.of_le (by simp)) hgc, PiLp.add_apply,
        Finset.sum_add_distrib]
    rw [h1, sum_bogOp_fderiv_left_apply hη hηc hg hgc x,
        sum_bogOp_fderiv_right_apply hη hηc hg hgc x,
      bog_cv_one hη hηc hg hgc x]
    have hae0 : ∀ᵐ z ∂(volume : Measure (En n)), z ≠ 0 := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : En n))] with z hz
      simpa using hz
    have haex : ∀ᵐ y ∂(volume : Measure (En n)), y ≠ x := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with y hy
      simpa using hy
    have hI : ∫ z, g (x - z) * ∫ t in Ioi (0 : ℝ), fderiv ℝ η (x + t • z) z * (1 + t) ^ (n - 1)
        = ∫ z, g (x - z) * (-η x - ((n : ℝ) - 1)
            * ∫ t in Ioi (0 : ℝ), η (x + t • z) * (1 + t) ^ (n - 2)) := by
      refine integral_congr_ae ?_
      filter_upwards [hae0] with z hz
      rw [bog_line_ibp hη hηc x z hz]
    have hII : ∫ y, η y * ∫ s in Ioi (0 : ℝ),
        (1 + s) ^ (n - 1) * fderiv ℝ g (x + s • (x - y)) (y - x)
        = ∫ y, η y * (g x + ((n : ℝ) - 1)
            * ∫ s in Ioi (0 : ℝ), (1 + s) ^ (n - 2) * g (x + s • (x - y))) := by
      refine integral_congr_ae ?_
      filter_upwards [haex] with y hy
      rw [bog_line_ibp' hg hgc x y hy]
    rw [hI, hII]
    have hgsub : ∫ z, g (x - z) = ∫ y, g y := integral_sub_left_eq_self g volume x
    rcases Nat.lt_or_ge n 2 with hn1 | hn2
    · have hn : n = 1 := by omega
      subst hn
      simp only [Nat.cast_one, sub_self, zero_mul, sub_zero, add_zero]
      rw [integral_mul_const, integral_mul_const, hgsub]
      ring
    · obtain ⟨hzt, hys⟩ := bog_cv_two_integrable hη hηc hg hgc hn2 x
      have hJz : Integrable (fun z ↦ g (x - z)
          * ∫ t in Ioi (0 : ℝ), η (x + t • z) * (1 + t) ^ (n - 2)) volume := by
        refine hzt.integral_prod_left.congr (Filter.Eventually.of_forall fun z ↦ ?_)
        change (∫ t in Ioi (0 : ℝ), g (x - z) * (η (x + t • z) * (1 + t) ^ (n - 2)))
          = g (x - z) * ∫ t in Ioi (0 : ℝ), η (x + t • z) * (1 + t) ^ (n - 2)
        exact integral_const_mul _ _
      have hJy : Integrable (fun y ↦ η y
          * ∫ s in Ioi (0 : ℝ), (1 + s) ^ (n - 2) * g (x + s • (x - y))) volume := by
        refine hys.integral_prod_left.congr (Filter.Eventually.of_forall fun y ↦ ?_)
        change (∫ s in Ioi (0 : ℝ), η y * ((1 + s) ^ (n - 2) * (s ^ n / s ^ (n - 2 + 2))
            * g (x - s • (y - x)))) = η y * ∫ s in Ioi (0 : ℝ),
              (1 + s) ^ (n - 2) * g (x + s • (x - y))
        rw [integral_const_mul]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
        have hs' : (s : ℝ) ≠ 0 := ne_of_gt hs
        have e1 : s ^ n / s ^ (n - 2 + 2) = 1 := by cas
        have e2 : x - s • (y - x) = x + s • (x - y) := by
          rw [smul_sub, smul_sub]; abel
        rw [e1, mul_one, e2]
      have hgz : Integrable (fun z ↦ g (x - z)) volume :=
        (hg.continuous.integrable_of_hasCompactSupport hgc).comp_sub_left x
      have hηi : Integrable η volume := hη.continuous.integrable_of_hasCompactSupport hηc
      have eI : ∫ z, g (x - z) * (-η x - ((n : ℝ) - 1)
            * ∫ t in Ioi (0 : ℝ), η (x + t • z) * (1 + t) ^ (n - 2))
          = -η x * (∫ y, g y) - ((n : ℝ) - 1)
            * ∫ z, g (x - z) * ∫ t in Ioi (0 : ℝ), η (x + t • z) * (1 + t) ^ (n - 2) := by
        have : (fun z ↦ g (x - z) * (-η x - ((n : ℝ) - 1)
              * ∫ t in Ioi (0 : ℝ), η (x + t • z) * (1 + t) ^ (n - 2)))
            = fun z ↦ (-η x) * g (x - z) - ((n : ℝ) - 1)
              * (g (x - z) * ∫ t in Ioi (0 : ℝ), η (x + t • z) * (1 + t) ^ (n - 2)) := by grind
        rw [this, integral_sub (hgz.const_mul _) (hJz.const_mul _), integral_const_mul,
          integral_const_mul, hgsub]
      have eII : ∫ y, η y * (g x + ((n : ℝ) - 1)
            * ∫ s in Ioi (0 : ℝ), (1 + s) ^ (n - 2) * g (x + s • (x - y)))
          = g x * (∫ y, η y) + ((n : ℝ) - 1)
            * ∫ y, η y * ∫ s in Ioi (0 : ℝ), (1 + s) ^ (n - 2) * g (x + s • (x - y)) := by
        have : (fun y ↦ η y * (g x + ((n : ℝ) - 1)
              * ∫ s in Ioi (0 : ℝ), (1 + s) ^ (n - 2) * g (x + s • (x - y))))
            = fun y ↦ g x * η y + ((n : ℝ) - 1)
              * (η y * ∫ s in Ioi (0 : ℝ), (1 + s) ^ (n - 2) * g (x + s • (x - y))) := by grind
        rw [this, integral_add (hηi.const_mul _) (hJy.const_mul _), integral_const_mul,
          integral_const_mul]
      rw [eI, eII, bog_cv_two hη hηc hg hgc hn2 x]
      ring

/-- A pointwise bound by a convolution: `|bogOp η g x| ≤ ∫ |g (x - z)| C (|z| + |z|^(1-n))` over a
fixed ball, for `g` supported in the ball of radius `R₀`. -/
private theorem norm_bogOp_le_integral {η : En n → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (R₀ : ℝ) :
    ∃ C R' : ℝ, 0 ≤ C ∧ ∀ g : En n → ℝ, SmoothCpt g → tsupport g ⊆ closedBall 0 R₀ →
      ∀ x : En n, ‖bogOp η g x‖ ≤
        ∫ z, |g (x - z)| * (closedBall (0 : En n) R').indicator
          (fun z ↦ C * (‖z‖ + ‖z‖ ^ (1 - (n : ℝ)))) z := by
  obtain ⟨Rη, hRη⟩ := hηc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨CK, hCK⟩ := norm_bogKer_le hη hηc (max R₀ Rη)
  refine ⟨max CK 0, max R₀ Rη + R₀, le_max_right _ _, fun g hg hgR x ↦ ?_⟩
  set k : En n → ℝ := (closedBall (0 : En n) (max R₀ Rη + R₀)).indicator
    (fun z ↦ max CK 0 * (‖z‖ + ‖z‖ ^ (1 - (n : ℝ)))) with hk
  have hk0 : ∀ z, 0 ≤ k z := fun z ↦ Set.indicator_nonneg (fun w _ ↦ by positivity) z
  have hrhs0 : 0 ≤ ∫ z, |g (x - z)| * k z :=
    integral_nonneg fun z ↦ mul_nonneg (abs_nonneg _) (hk0 z)
  by_cases hx : max R₀ Rη < ‖x‖
  · rw [bogOp_eq_zero_of_norm_gt hRη hgR hx, norm_zero]
    exact hrhs0
  rw [not_lt] at hx
  obtain ⟨M, hM⟩ := hg.1.continuous.bounded_above_of_compact_support hg.2
  have hki : Integrable k volume :=
    IntegrableOn.integrable_indicator ((integrableOn_bogMajorant _).const_mul _)
      measurableSet_closedBall
  have hint : Integrable (fun z ↦ |g (x - z)| * k z) volume := by
    refine hki.bdd_mul (c := M) ?_ (Filter.Eventually.of_forall fun z ↦ ?_)
    · exact (continuous_abs.comp
          (hg.1.continuous.comp (continuous_sub_left x))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_abs]
      exact (Real.norm_eq_abs _).symm.le.trans (hM _)
  unfold bogOp
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z ↦ norm_nonneg _) hint
    (Filter.Eventually.of_forall fun z ↦ ?_)
  change ‖g (x - z) • bogKer η x z‖ ≤ |g (x - z)| * k z
  by_cases hgz : g (x - z) = 0
  · rw [hgz, zero_smul, norm_zero, abs_zero, zero_mul]
  have hzR : z ∈ closedBall (0 : En n) (max R₀ Rη + R₀) := by
    have h1 := hgR (subset_tsupport _ (Function.mem_support.mpr hgz))
    rw [mem_closedBall, dist_zero_right] at h1 ⊢
    calc ‖z‖ = ‖x - (x - z)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖x‖ + ‖x - z‖ := norm_sub_le _ _
      _ ≤ max R₀ Rη + R₀ := add_le_add hx h1
  rw [hk, Set.indicator_of_mem hzR, norm_smul, Real.norm_eq_abs]
  by_cases hz : z = 0
  · subst hz
    simp only [bogKer, smul_zero, norm_zero, mul_zero]
    positivity
  · exact mul_le_mul_of_nonneg_left ((hCK x hx z hz).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) (abs_nonneg _)

/-- Bogovskii's operator is bounded on `L^q` for `q ≥ 1`, on smooth data supported in a fixed ball.
-/
theorem eLpNorm_bogOp_le {η : En n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (R₀ : ℝ) (q : ℝ≥0∞) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : En n → ℝ, SmoothCpt g → tsupport g ⊆ closedBall 0 R₀ →
      eLpNorm (bogOp η g) q volume ≤ ENNReal.ofReal C * eLpNorm g q volume := by
  obtain ⟨C, R', hC, hb⟩ := norm_bogOp_le_integral hη hηc R₀
  set k : En n → ℝ := (closedBall (0 : En n) R').indicator
    (fun z ↦ C * (‖z‖ + ‖z‖ ^ (1 - (n : ℝ))))
  set K : En n → ℂ := fun z ↦ ((k z : ℝ) : ℂ) with hK
  have hk0 : ∀ z, 0 ≤ k z := fun z ↦ Set.indicator_nonneg (fun w _ ↦ by positivity) z
  have hki : Integrable k volume :=
    IntegrableOn.integrable_indicator ((integrableOn_bogMajorant R').const_mul C)
      measurableSet_closedBall
  have hKi : Integrable K volume := hki.ofReal
  have hKtop : eLpNorm K 1 volume ≠ ⊤ := (memLp_one_iff_integrable.mpr hKi).eLpNorm_ne_top
  refine ⟨(eLpNorm K 1 volume).toReal, ENNReal.toReal_nonneg, fun g hg hgR ↦ ?_⟩
  obtain ⟨M, hM⟩ := hg.1.continuous.bounded_above_of_compact_support hg.2
  set f : En n → ℂ := fun y ↦ ((|g y| : ℝ) : ℂ) with hf
  have hfn : ∀ y, ‖f y‖ = ‖g y‖ := fun y ↦ by cas
  have hfB : BoundedCompactSupport f :=
    ⟨(Complex.continuous_ofReal.comp (continuous_abs.comp hg.1.continuous)).aestronglyMeasurable,
      ⟨M, fun y ↦ (hfn y).le.trans (hM y)⟩,
      hg.2.comp_left (g := fun r : ℝ ↦ ((|r| : ℝ) : ℂ)) (by simp)⟩
  have h1 : ∀ x, ‖bogOp η g x‖ ≤ ‖kop K f x‖ := by
    intro x
    refine (hb g hg hgR x).trans (le_of_eq ?_)
    rw [kop_apply]
    have hfun : (fun z ↦ K z * f (x - z)) = fun z ↦ (((|g (x - z)| * k z : ℝ)) : ℂ) := by
      funext z
      rw [hK, hf, Complex.ofReal_mul, mul_comm]
    rw [hfun, integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg fun z ↦ mul_nonneg (abs_nonneg _) (hk0 z))]
  calc eLpNorm (bogOp η g) q volume ≤ eLpNorm (kop K f) q volume :=
        eLpNorm_mono (contDiff_bogOp hη hηc hg.1 hg.2).continuous.aestronglyMeasurable h1
    _ ≤ eLpNorm K 1 volume * eLpNorm f q volume := kop_Lp_of_integrable hKi hfB q hq
    _ = ENNReal.ofReal (eLpNorm K 1 volume).toReal * eLpNorm g q volume := by
        rw [ENNReal.ofReal_toReal hKtop,
          eLpNorm_congr_norm_ae hfB.aesm hg.1.continuous.aestronglyMeasurable
            (Filter.Eventually.of_forall hfn)]

end BoussinesqBlowup.Lit.CalderonZygmund
