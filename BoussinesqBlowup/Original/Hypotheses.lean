/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.MeasureTheory.Measure.Haar.Unique

import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.MeasureTheory.Group.Integral
import PDE.Analysis.Integration.CompactByParts
import PDE.FDeriv.Laplacian.Commutation
import PDE.FDeriv.PartialDeriv.Norm
import PDE.FDeriv.PartialDeriv.Support

public import BoussinesqBlowup.Original.Hypotheses.BiotSavart
public import Mathlib.Analysis.Convolution

/-!
# The kernel of the Leray projection

`lerayQ_ker` identifies the kernel of `lerayQ` with the divergence-free fields and shows that the
gradient part of every field is orthogonal to them. A field that is both weakly divergence free and
weakly curl free has weakly harmonic components, so it vanishes by Weyl's lemma and the Liouville
theorem `liouville_L2` (`lerayQ_ker_auxZero`). Along the way we prove that the Newtonian kernel is
locally integrable (`Gfun_locallyIntegrable`), that the iterated derivative of order `n` is at most
`2^n` times the largest iterated partial (`iteratedFDeriv_iterPartial`), and that the Laplacian
commutes with partial derivatives (`laplacian_pd_comm`). The two literature propositions, their
norms and kernels and the Biot-Savart law are in `BoussinesqBlowup.Hypotheses.BiotSavart`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric InnerProductSpace Laplacian
open scoped ContDiff ENNReal NNReal
namespace BoussinesqBlowup

open PDE

/-- The `L^2` pairing of a field with an `L^2` class as an integral of the dot product. -/
private theorem lerayQ_ker_auxInner (F : R2 → R2) (hF : MemLp F 2 volume) (d : L2Vec) :
    inner ℝ (toL2Vec F) d = ∫ x, ((F x) 0 * (d x) 0 + (F x) 1 * (d x) 1) := by
  rw [toL2Vec, dite_eq_left hF, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hF.coeFn_toLp] with x hx
  rw [hx, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- The `L^2` pairing of two square integrable fields as an integral of the dot product. -/
theorem lerayQ_ker_auxInner2 (F G : R2 → R2) (hF : MemLp F 2 volume) (hG : MemLp G 2 volume) :
    inner ℝ (toL2Vec F) (toL2Vec G) = ∫ x, ((F x) 0 * (G x) 0 + (F x) 1 * (G x) 1) := by
  rw [lerayQ_ker_auxInner F hF]
  refine integral_congr_ae ?_
  have hG' : (toL2Vec G : R2 → R2) =ᵐ[volume] G := by
    rw [toL2Vec, dite_eq_left hG]
    exact hG.coeFn_toLp
  filter_upwards [hG'] with x hx
  rw [hx]

/-- The gradient of a smooth compactly supported function is continuous, compactly supported and
square integrable. -/
theorem lerayQ_ker_auxGradMem (φ : R2 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Continuous (fun x ↦ (pd 0 φ x) • e 0 + (pd 1 φ x) • e 1) ∧
    HasCompactSupport (fun x ↦ (pd 0 φ x) • e 0 + (pd 1 φ x) • e 1) ∧
    MemLp (fun x ↦ (pd 0 φ x) • e 0 + (pd 1 φ x) • e 1) 2 volume := by
  have hcont : Continuous (fun x ↦ (pd 0 φ x) • e 0 + (pd 1 φ x) • e 1) :=
    ((contDiff_top_partialDeriv (i := 0) hφ).continuous.smul continuous_const).add
      ((contDiff_top_partialDeriv (i := 1) hφ).continuous.smul continuous_const)
  have hsupp : HasCompactSupport (fun x ↦ (pd 0 φ x) • e 0 + (pd 1 φ x) • e 1) :=
    HasCompactSupport.intro hc fun x hx ↦ by simp [lerayQ_ker_auxPdZero φ x hx]
  exact ⟨hcont, hsupp, hcont.memLp_of_hasCompactSupport hsupp⟩

/-- The rotated gradient of a smooth compactly supported function is continuous, compactly supported
and square integrable. -/
theorem lerayQ_ker_auxPerpMem (φ : R2 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Continuous (perpGrad φ) ∧ HasCompactSupport (perpGrad φ) ∧ MemLp (perpGrad φ) 2 volume := by
  have hcont : Continuous (perpGrad φ) := by
    change Continuous (fun x ↦ -(pd 1 φ x) • e 0 + (pd 0 φ x) • e 1)
    exact ((contDiff_top_partialDeriv (i := 1) hφ).continuous.neg.smul continuous_const).add
      ((contDiff_top_partialDeriv (i := 0) hφ).continuous.smul continuous_const)
  have hsupp : HasCompactSupport (perpGrad φ) :=
    HasCompactSupport.intro hc fun x hx ↦ by simp [perpGrad, lerayQ_ker_auxPdZero φ x hx]
  exact ⟨hcont, hsupp, hcont.memLp_of_hasCompactSupport hsupp⟩

/-- Integration by parts `∫ f ∂ᵢ g = -∫ ∂ᵢ f g` for `f` compactly supported. -/
theorem lerayQ_ker_auxIBP (f g : R2 → ℝ) (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (i : Fin 2) :
    ∫ x, f x * pd i g x = - ∫ x, pd i f x * g x := by
  apply PDE.Analysis.integral_mul_partialDeriv_eq_neg <;>
      first | assumption | (apply ContDiff.of_le <;> first | assumption | simp)

/-- Gradients and rotated gradients of test functions are orthogonal in `L^2`. -/
private theorem lerayQ_ker_auxOrth (φ ψ : R2 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    inner ℝ (toL2Vec (fun x ↦ (pd 0 φ x) • e 0 + (pd 1 φ x) • e 1)) (toL2Vec (perpGrad ψ)) = 0 := by
  rw [lerayQ_ker_auxInner2 _ _ (lerayQ_ker_auxGradMem φ hφ hcφ).2.2
      (lerayQ_ker_auxPerpMem ψ hψ hcψ).2.2]
  have hs : ∀ x, ((pd 0 φ x) • e 0 + (pd 1 φ x) • e 1) 0 * (perpGrad ψ x) 0 +
      ((pd 0 φ x) • e 0 + (pd 1 φ x) • e 1) 1 * (perpGrad ψ x) 1 =
      pd 1 φ x * pd 0 ψ x - pd 0 φ x * pd 1 ψ x := by
    intro x
    simp [perpGrad, e]
    ring
  simp_rw [hs]
  have h1 := lerayQ_ker_auxIBP (pd 1 φ) ψ (contDiff_top_partialDeriv (i := 1) hφ)
    (HasCompactSupport.partialDeriv hcφ 1) hψ 0
  have h2 := lerayQ_ker_auxIBP (pd 0 φ) ψ (contDiff_top_partialDeriv (i := 0) hφ)
    (HasCompactSupport.partialDeriv hcφ 0) hψ 1
  have hi1 : Integrable (fun x ↦ pd 1 φ x * pd 0 ψ x) volume :=
    ((contDiff_top_partialDeriv (i := 1) hφ).continuous.mul
      (contDiff_top_partialDeriv (i := 0) hψ).continuous)
      |>.integrable_of_hasCompactSupport ((HasCompactSupport.partialDeriv hcφ 1).mul_right)
  have hi2 : Integrable (fun x ↦ pd 0 φ x * pd 1 ψ x) volume :=
    ((contDiff_top_partialDeriv (i := 0) hφ).continuous.mul
      (contDiff_top_partialDeriv (i := 1) hψ).continuous)
      |>.integrable_of_hasCompactSupport ((HasCompactSupport.partialDeriv hcφ 0).mul_right)
  rw [integral_sub hi1 hi2, h1, h2]
  simp_rw [lerayQ_ker_auxPdComm φ hφ 0 1]
  ring

/-- Gradients of test functions are curl free. -/
private theorem lerayQ_ker_auxLe : gradTests ≤ perpGradTestsᗮ := by
  refine (Submodule.isOrtho_span.2 ?_).le
  rintro u ⟨φ, hφ, hcφ, rfl⟩ v ⟨ψ, hψ, hcψ, rfl⟩
  exact lerayQ_ker_auxOrth φ ψ hφ hcφ hψ hcψ

/-- `toL2Vec` commutes with differences of square integrable fields. -/
private theorem lerayQ_ker_auxSub (F G : R2 → R2) (hF : MemLp F 2 volume) (hG : MemLp G 2 volume) :
    toL2Vec F - toL2Vec G = toL2Vec (F - G) := by
  rw [toL2Vec, dite_eq_left hF, toL2Vec, dite_eq_left hG, toL2Vec, dite_eq_left (hF.sub hG)]
  exact (MemLp.toLp_sub hF hG).symm

/-- `toL2Vec` commutes with sums of square integrable fields. -/
private theorem lerayQ_ker_auxAdd (F G : R2 → R2) (hF : MemLp F 2 volume) (hG : MemLp G 2 volume) :
    toL2Vec F + toL2Vec G = toL2Vec (F + G) := by
  rw [toL2Vec, dite_eq_left hF, toL2Vec, dite_eq_left hG, toL2Vec, dite_eq_left (hF.add hG)]
  exact (MemLp.toLp_add hF hG).symm

/-- A field that is both weakly divergence free and weakly curl free has weakly harmonic components:
`∫ d_k Δχ = 0` for every test function `χ`. -/
private theorem lerayQ_ker_auxWeak (d : L2Vec) (hd : d ∈ divFreeL2) (hc : d ∈ curlFreeL2)
    (χ : R2 → ℝ) (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ) (k : Fin 2) :
    ∫ x, (d x) k * Δ χ x = 0 := by
  have hgrad : ∀ φ : R2 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      inner ℝ (toL2Vec (fun x ↦ (pd 0 φ x) • e 0 + (pd 1 φ x) • e 1)) d = 0 := by
    intro φ hφ hcφ
    have hmem : toL2Vec (fun x ↦ (pd 0 φ x) • e 0 + (pd 1 φ x) • e 1) ∈ gradTests :=
      Submodule.subset_span ⟨φ, hφ, hcφ, rfl⟩
    exact (Submodule.mem_orthogonal _ _).1 hd _ hmem
  have hperp : ∀ ψ : R2 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      inner ℝ (toL2Vec (perpGrad ψ)) d = 0 := by
    intro ψ hψ hcψ
    have hmem : toL2Vec (perpGrad ψ) ∈ perpGradTests := Submodule.subset_span ⟨ψ, hψ, hcψ, rfl⟩
    exact (Submodule.mem_orthogonal _ _).1 hc _ hmem
  have hs : ∀ i, ContDiff ℝ ∞ (pd i χ) := (fun i ↦ contDiff_top_partialDeriv (i := i) hχ)
  have hcs : ∀ i, HasCompactSupport (pd i χ) := HasCompactSupport.partialDeriv hcχ
  fin_cases k
  · have h1 := hgrad (pd 0 χ) (hs 0) (hcs 0)
    have h2 := hperp (pd 1 χ) (hs 1) (hcs 1)
    have hm1 := (lerayQ_ker_auxGradMem (pd 0 χ) (hs 0) (hcs 0)).2.2
    have hm2 := (lerayQ_ker_auxPerpMem (pd 1 χ) (hs 1) (hcs 1)).2.2
    have h : inner ℝ (toL2Vec (fun x ↦ (pd 0 (pd 0 χ) x) • e 0 + (pd 1 (pd 0 χ) x) • e 1) -
        toL2Vec (perpGrad (pd 1 χ))) d = 0 := by
      rw [inner_sub_left, h1, h2, sub_zero]
    rw [lerayQ_ker_auxSub _ _ hm1 hm2, lerayQ_ker_auxInner _ (hm1.sub hm2)] at h
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.sub_apply, perpGrad, biotSavart_curl_aux χ hχ, lerayQ_ker_auxPdComm χ hχ 1 0]
    simp [e]
    ring
  · have h1 := hgrad (pd 1 χ) (hs 1) (hcs 1)
    have h2 := hperp (pd 0 χ) (hs 0) (hcs 0)
    have hm1 := (lerayQ_ker_auxGradMem (pd 1 χ) (hs 1) (hcs 1)).2.2
    have hm2 := (lerayQ_ker_auxPerpMem (pd 0 χ) (hs 0) (hcs 0)).2.2
    have h : inner ℝ (toL2Vec (fun x ↦ (pd 0 (pd 1 χ) x) • e 0 + (pd 1 (pd 1 χ) x) • e 1) +
        toL2Vec (perpGrad (pd 0 χ))) d = 0 := by
      rw [inner_add_left, h1, h2, add_zero]
    rw [lerayQ_ker_auxAdd _ _ hm1 hm2, lerayQ_ker_auxInner _ (hm1.add hm2)] at h
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply, perpGrad, biotSavart_curl_aux χ hχ, lerayQ_ker_auxPdComm χ hχ 1 0]
    simp [e]
    ring

/-- Only zero is both weakly divergence free and weakly curl free in `L^2`, by Weyl's lemma and
`liouville_L2`. -/
private theorem lerayQ_ker_auxZero (hP : PotentialTheoryR2) (d : L2Vec) (hd : d ∈ divFreeL2)
    (hc : d ∈ curlFreeL2) : d = 0 := by
  have hcomp : ∀ k : Fin 2, (fun x ↦ (d x) k) =ᵐ[volume] (0 : R2 → ℝ) := by
    intro k
    have hmem : MemLp (fun x ↦ (d x) k) 2 volume :=
      (EuclideanSpace.proj k : R2 →L[ℝ] ℝ).comp_memLp' (Lp.memLp d)
    have hli : LocallyIntegrable (fun x ↦ (d x) k) volume := hmem.locallyIntegrable (by norm_num)
    obtain ⟨h, hh, hae⟩ := hP.weyl _ hli (fun φ hφ hcφ ↦ lerayQ_ker_auxWeak d hd hc φ hφ hcφ k)
    have hh2 : MemLp h 2 volume := hmem.ae_eq hae
    have h0 : ∀ x, h x = 0 := liouville_L2 h hh hh2
    filter_upwards [hae] with x hx
    rw [hx, h0]
    rfl
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [hcomp 0, hcomp 1] with x h0 h1
  ext k
  fin_cases k
  · simpa using h0
  · simpa using h1

/-- The kernel of `lerayQ` is the divergence-free fields, and the gradient part of every field is
orthogonal to them. -/
theorem lerayQ_ker (hP : PotentialTheoryR2) :
    LinearMap.ker (lerayQ : L2Vec →L[ℝ] L2Vec).toLinearMap = divFreeL2 ∧
    ∀ v w : L2Vec, w ∈ divFreeL2 → inner ℝ (lerayQ v) w = 0 := by
  have hA : perpGradTestsᗮᗮ = divFreeL2 := by
    have hle : perpGradTestsᗮᗮ ≤ gradTestsᗮ := Submodule.orthogonal_le lerayQ_ker_auxLe
    have hbot : perpGradTestsᗮᗮᗮ ⊓ gradTestsᗮ = ⊥ := by
      rw [Submodule.triorthogonal_eq_orthogonal, eq_bot_iff]
      intro d hd
      exact (Submodule.mem_bot ℝ).2 (lerayQ_ker_auxZero hP d hd.2 hd.1)
    have h := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hle
    rwa [hbot, sup_bot_eq] at h
  have hker : LinearMap.ker (lerayQ : L2Vec →L[ℝ] L2Vec).toLinearMap = perpGradTestsᗮᗮ := by
    ext v
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, lerayQ, ContinuousLinearMap.coe_comp,
      Function.comp_apply, Submodule.subtypeL_apply, ZeroMemClass.coe_eq_zero,
      Submodule.orthogonalProjectionOnto_eq_zero_iff]
  refine ⟨hker.trans hA, fun v w hw ↦ ?_⟩
  have hv : lerayQ v ∈ curlFreeL2 := by
    simp only [lerayQ, ContinuousLinearMap.coe_comp, Function.comp_apply, Submodule.subtypeL_apply]
    exact Submodule.coe_mem _
  rw [← hA] at hw
  exact Submodule.inner_right_of_mem_orthogonal hv hw

/-- `|log |z|| ≤ |z|⁻¹ + |z|`. -/
theorem Gfun_locallyIntegrable_aux1 (z : R2) : |Real.log ‖z‖| ≤ ‖z‖⁻¹ + ‖z‖ := by
  have h0 : 0 ≤ ‖z‖ := norm_nonneg z
  have h1 : -‖z‖⁻¹ ≤ Real.log ‖z‖ := Real.neg_inv_le_log h0
  have h2 : Real.log ‖z‖ ≤ ‖z‖ := Real.log_le_self h0
  have h3 : 0 ≤ ‖z‖⁻¹ := inv_nonneg.2 h0
  rw [abs_le]
  constructor <;> linarith

/-- The Newtonian kernel is locally integrable. -/
theorem Gfun_locallyIntegrable : LocallyIntegrable Gfun volume := by
  have hb : LocallyIntegrable (fun z : R2 ↦ (2 * π)⁻¹ * (‖z‖⁻¹ + ‖z‖)) volume :=
    (biotSavart_kernel_aux3.add continuous_norm.locallyIntegrable).smul ((2 * π)⁻¹ : ℝ)
  have hm : Measurable Gfun := by
    unfold Gfun
    exact measurable_const.mul (Real.measurable_log.comp measurable_norm)
  refine hb.mono hm.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
  have hπ : 0 < (2 * π)⁻¹ := by positivity
  have hpos : 0 ≤ (2 * π)⁻¹ * (‖z‖⁻¹ + ‖z‖) := by positivity
  rw [Gfun, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hπ, abs_of_nonneg hpos]
  exact mul_le_mul_of_nonneg_left (Gfun_locallyIntegrable_aux1 z) hπ.le

/-- An iterated partial is the iterated derivative applied to basis vectors. -/
private theorem iteratedFDeriv_iterPartial_aux1 (f : R2 → ℝ) (hf : ContDiff ℝ ∞ f) :
    ∀ (w : List (Fin 2)) (x : R2),
      iteratedPartialDeriv w f x = iteratedFDeriv ℝ w.length f x (fun k ↦ e (w.get k)) := by
  intro w
  induction w with
  | nil =>
    intro x
    simp [iteratedPartialDeriv_word_pd]
  | cons i w ih =>
    intro x
    have hfun : iteratedPartialDeriv w f = fun y ↦
        iteratedFDeriv ℝ w.length f y (fun k ↦ e (w.get k)) :=
      funext ih
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ w.length f) x :=
      (hf.differentiable_iteratedFDeriv
        (by rw [← WithTop.coe_natCast]; exact WithTop.coe_lt_coe.2 (ENat.natCast_lt_top _))) x
    change pd i (iteratedPartialDeriv w f) x = _
    rw [pd, hfun, fderiv_continuousMultilinear_apply_const_apply hd]
    change _ = iteratedFDeriv ℝ (w.length + 1) f x (fun k ↦ e ((i :: w).get k))
    rw [iteratedFDeriv_succ_apply_left]
    congr 1

/-- The basis vectors are unit vectors. -/
theorem iteratedFDeriv_iterPartial_aux2 (i : Fin 2) : ‖e i‖ = 1 := by
  simp [e]

/-- The iterated derivative on basis vectors is the iterated partial along the matching word. -/
private theorem iteratedFDeriv_iterPartial_aux3 (f : R2 → ℝ) (hf : ContDiff ℝ ∞ f) (n : ℕ)
    (σ : Fin n → Fin 2) (x : R2) :
    iteratedFDeriv ℝ n f x (fun k ↦ e (σ k)) = iteratedPartialDeriv (List.ofFn σ) f x := by
  rw [iteratedFDeriv_iterPartial_aux1 f hf]
  have hlen : (List.ofFn σ).length = n := List.length_ofFn
  have key : ∀ (m : ℕ) (h : m = n) (v : Fin m → R2) (v' : Fin n → R2),
      (∀ k : Fin m, v k = v' (Fin.cast h k)) → iteratedFDeriv ℝ n f x v' =
        iteratedFDeriv ℝ m f x v := by
    intro m h v v' hv
    subst h
    congr 1
    funext k
    rw [hv k]
    rfl
  refine key _ hlen _ _ fun k ↦ ?_
  rw [List.get_ofFn]

/-- A planar vector is `Σᵢ vᵢ eᵢ`. -/
theorem iteratedFDeriv_iterPartial_aux4 (v : R2) : v = ∑ i : Fin 2, v i • e i := by
  have h := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v
  have hb : ∀ i, (EuclideanSpace.basisFun (Fin 2) ℝ) i = e i := fun i ↦ by simp [e]
  simp only [EuclideanSpace.basisFun_repr, hb] at h
  exact h.symm

/-- `|vᵢ| ≤ |v|`. -/
theorem abs_apply_le_norm (v : R2) (i : Fin 2) : |v i| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le v i

/-- A coordinate of a finite sum of planar vectors is the sum of the coordinates. -/
theorem R2.sum_apply {ι : Type*} (s : Finset ι) (f : ι → R2) (m : Fin 2) :
    (∑ i ∈ s, f i) m = ∑ i ∈ s, f i m := by
  norm_num

/-- Iterated partials are bounded by the iterated derivative, and the iterated derivative of order
`n` is at most `2^n` times the largest iterated partial of order `n`. -/
theorem iteratedFDeriv_iterPartial (f : R2 → ℝ) (hf : ContDiff ℝ ∞ f) (x : R2) :
    (∀ w : List (Fin 2), |iteratedPartialDeriv w f x| ≤ ‖iteratedFDeriv ℝ w.length f x‖) ∧
    ∀ n : ℕ, ‖iteratedFDeriv ℝ n f x‖ ≤
      2 ^ n * ⨆ w : {w : List (Fin 2) // w.length = n}, |iteratedPartialDeriv w.1 f x| := by
  have hbdd : ∀ n : ℕ, BddAbove (Set.range fun w : {w : List (Fin 2) // w.length = n} ↦
      |iteratedPartialDeriv w.1 f x|) := by
    intro n
    have : Fintype {w : List (Fin 2) // w.length = n} :=
      inferInstanceAs (Fintype (List.Vector (Fin 2) n))
    exact (Set.finite_range _).bddAbove
  refine ⟨fun w ↦ ?_, fun n ↦ ?_⟩
  · simpa only [Real.norm_eq_abs] using
      norm_iteratedPartialDeriv_le_norm_iteratedFDeriv w (contDiff_infty.mp hf w.length).contDiffAt
  · set S := ⨆ w : {w : List (Fin 2) // w.length = n}, |iteratedPartialDeriv w.1 f x| with hS
    have hS0 : 0 ≤ S := by
      have : Nonempty {w : List (Fin 2) // w.length = n} :=
        ⟨⟨List.replicate n 0, List.length_replicate⟩⟩
      exact le_ciSup_of_le (hbdd n) ⟨List.replicate n 0, List.length_replicate⟩ (abs_nonneg _)
    have hσ : ∀ σ : Fin n → Fin 2, |iteratedFDeriv ℝ n f x (fun k ↦ e (σ k))| ≤ S := by
      intro σ
      rw [iteratedFDeriv_iterPartial_aux3 f hf n σ x]
      exact le_ciSup (hbdd n) ⟨List.ofFn σ, List.length_ofFn⟩
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
    set A := iteratedFDeriv ℝ n f x with hA
    have hexp : A m = ∑ σ : Fin n → Fin 2, (∏ k, m k (σ k)) * A (fun k ↦ e (σ k)) := by
      have h1 : m = fun k ↦ ∑ i : Fin 2, m k i • e i :=
        funext fun k ↦ iteratedFDeriv_iterPartial_aux4 (m k)
      conv_lhs => rw [h1]
      rw [A.map_sum (fun k i ↦ m k i • e i)]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [A.map_smul_univ (fun k ↦ m k (σ k)) (fun k ↦ e (σ k)), smul_eq_mul]
    rw [hexp]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ σ : Fin n → Fin 2, |(∏ k, m k (σ k)) * A (fun k ↦ e (σ k))| ≤
        (∏ k, ‖m k‖) * S := by
      intro σ
      rw [abs_mul, Finset.abs_prod]
      refine mul_le_mul ?_ (hσ σ) (abs_nonneg _) (Finset.prod_nonneg fun k _ ↦ norm_nonneg _)
      exact Finset.prod_le_prod₀ (fun k _ ↦ abs_nonneg _) fun k _ ↦ abs_apply_le_norm _ _
    refine (Finset.sum_le_sum fun σ _ ↦ hterm σ).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    ring_nf
    rfl

/-- The Laplacian commutes with partial derivatives of a smooth `f`. -/
theorem laplacian_pd_comm (f : R2 → ℝ) (hf : ContDiff ℝ ∞ f) (j : Fin 2) (x : R2) :
    Δ (pd j f) x = pd j (Δ f) x := by
  have hΔ : ∀ g : R2 → ℝ, ContDiff ℝ ∞ g → Δ g = PDE.laplacian g := fun g hg ↦ funext fun y ↦
    (hg.contDiffAt.of_le ENat.LEInfty.out).coordinate_laplacian_eq_laplacian.symm
  rw [hΔ f hf, hΔ (pd j f) (contDiff_top_partialDeriv hf)]
  exact (PDE.partialDeriv_laplacian_at j (hf.contDiffAt.of_le ENat.LEInfty.out)).symm

/-- The Newtonian potential as the convolution `Gfun * F`. -/
theorem biotSavart_contDiff_param_aux1 (F : R2 → ℝ) (x : R2) :
    newtonPotential F x = MeasureTheory.convolution Gfun F
      (ContinuousLinearMap.mul ℝ ℝ) volume x := by
  unfold newtonPotential MeasureTheory.convolution
  simp only [ContinuousLinearMap.mul_apply']
  have := MeasureTheory.integral_sub_left_eq_self (fun y ↦ Gfun y * F (x - y)) volume x
  simp only [sub_sub_cancel] at this
  exact this

end BoussinesqBlowup
