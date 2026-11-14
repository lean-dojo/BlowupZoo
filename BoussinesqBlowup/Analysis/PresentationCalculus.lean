/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Data.Set.Finite.List
import PDE.Analysis.Calculus.PowerBounds
import PDE.FDeriv.PartialDeriv.Support.Iterated

public import BoussinesqBlowup.Analysis.Presentation
public import BoussinesqBlowup.Analysis.PolynomialTransport.Bounds
import BoussinesqBlowup.Analysis.CNorm.SumProd
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import BoussinesqBlowup.Analysis.Taylor

/-!
# Calculus for the iteration lemma

The calculus the iteration lemma for layered constructions runs on.
`abs_iteratedPartialDeriv_comp_clm_le` bounds the derivatives of `F ∘ A` for a linear map `A` with
entries at most `K` by `(2K)^|w| M`, `iteratedPartialDeriv_comp_smul` gives the derivatives of
`U (λ y)`, and `iteratedPartialDeriv_intervalIntegral` differentiates under a time integral.

The `Reg_auxD_*` lemmas concern regular families: families `f a` of planar functions, indexed by
a set `A` of parameters, with every member smooth and every iterated partial jointly continuous in
`(a, x)` on `A × ℝ^2`. Regular families are closed under constants, sums, products, partial
derivatives, compositions with continuous matrices and reparametrisation, their time integrals are
smooth with partials under the integral, and the amplitudes of presentations built by `Pres.add`,
`Pres.mul` and the other operations stay regular. The last lemmas bound the `C^j` norms of sums
and band coefficients.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace BoussinesqBlowup.Analysis

open PDE

variable (f : ℝ^2 → ℝ)

/-- The chain rule for a composition with a linear map `A`:
`∂ᵢ (F ∘ A) x = A(eᵢ)₀ ∂₀F (A x) + A(eᵢ)₁ ∂₁F (A x)`. -/
private theorem L3_20_calc_chain_bound_aux_chain {F : ℝ^2 → ℝ} (hF : Differentiable ℝ F)
    (A : ℝ^2 →L[ℝ] (ℝ^2))
    (i : Fin 2) : ∂[i] (fun x ↦ F (A x))
      = fun x ↦ A (EuclideanSpace.single i (1 : ℝ)) 0 * ∂[0] F (A x) +
        A (EuclideanSpace.single i (1 : ℝ)) 1 * ∂[1] F (A x) := by
  funext x
  unfold PDE.partialDeriv
  rw [show (fun x ↦ F (A x)) = F ∘ ⇑A from rfl, fderiv_comp x (hF (A x)) A.differentiableAt,
    A.fderiv, ContinuousLinearMap.comp_apply]
  conv_lhs => rw [R11_dw_aux_basis (A (EuclideanSpace.single i (1 : ℝ)))]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The chain rule bound: if the entries `A(eᵢ)ⱼ` are at most `K` in absolute value and the partials
of order at most `|w|` of the `C^|w|` function `F` are bounded by `M`, then the iterated partial of
`F ∘ A` along `w` is at most `(2K)^|w| M`. -/
theorem abs_iteratedPartialDeriv_comp_clm_le (A : ℝ^2 →L[ℝ] (ℝ^2)) (K : ℝ)
    (hK : ∀ i j : Fin 2, |A (EuclideanSpace.single i (1 : ℝ)) j| ≤ K)
    (hK0 : 0 ≤ K) :
    ∀ (w : List (Fin 2)) (F : ℝ^2 → ℝ) (M : ℝ), 0 ≤ M → ContDiff ℝ w.length F →
      (∀ v : List (Fin 2), v.length ≤ w.length → ∀ y, |iteratedPartialDeriv v F y| ≤ M) →
      ∀ x, |iteratedPartialDeriv w (fun x ↦ F (A x)) x| ≤ (2 * K) ^ w.length * M := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
      intro F M _ _ hb x
      simpa [iteratedPartialDeriv_word] using hb [] le_rfl (A x)
  | append_singleton u i ih =>
      intro F M hM hF hb x
      simp only [List.length_append, List.length_singleton] at hF hb ⊢
      have hne : ((u.length + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero u.length
      have hFd : Differentiable ℝ F := hF.differentiable hne
      have hdj : ∀ j : Fin 2, ContDiff ℝ u.length (∂[j] F) :=
        fun j ↦ cnorm_lt_top_aux2 hF [j] u.length
          (by simp only [List.length_cons, List.length_nil]; omega)
      have hcj : ∀ j : Fin 2, ContDiff ℝ u.length (fun x ↦ ∂[j] F (A x)) :=
        fun j ↦ (hdj j).comp A.contDiff
      have hbj : ∀ j : Fin 2, ∀ v : List (Fin 2), v.length ≤ u.length →
          ∀ y, |iteratedPartialDeriv v (∂[j] F) y| ≤ M := by
        intro j v hv y
        have := hb (v ++ [j]) (by simp; omega) y
        rwa [iterPartial_append] at this
      rw [iterPartial_append]
      change |iteratedPartialDeriv u (∂[i] (fun x ↦ F (A x))) x| ≤ _
      rw [L3_20_calc_chain_bound_aux_chain hFd A i,
        iterPartial_add ((contDiff_const).mul (hcj 0)) ((contDiff_const).mul (hcj 1)) u le_rfl]
      simp only [iterPartial_const_mul]
      have h0 := ih (∂[0] F) M hM (hdj 0) (hbj 0) x
      have h1 := ih (∂[1] F) M hM (hdj 1) (hbj 1) x
      calc |A (EuclideanSpace.single i (1 : ℝ)) 0 * iteratedPartialDeriv u (fun x ↦ ∂[0] F (A x)) x
            + A (EuclideanSpace.single i (1 : ℝ)) 1 * iteratedPartialDeriv u
              (fun x ↦ ∂[1] F (A x)) x|
          ≤ |A (EuclideanSpace.single i (1 : ℝ)) 0| * |iteratedPartialDeriv u
            (fun x ↦ ∂[0] F (A x)) x|
            + |A (EuclideanSpace.single i (1 : ℝ)) 1| * |iteratedPartialDeriv u
              (fun x ↦ ∂[1] F (A x)) x| := by
            refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
        _ ≤ K * ((2 * K) ^ u.length * M) + K * ((2 * K) ^ u.length * M) := by
            gcongr
            · exact hK _ _
            · exact hK _ _
        _ = (2 * K) ^ (u.length + 1) * M := by ring

/-- The scaling rule for a smooth function: the iterated partial of `y ↦ U (λ y)` along `w` is
`λ^|w|` times that of `U` at `λ x`. -/
theorem iteratedPartialDeriv_comp_smul {U : ℝ^2 → ℝ} (hU : ContDiff ℝ (⊤ : ℕ∞) U) (lam : ℝ) :
    ∀ w : List (Fin 2), iteratedPartialDeriv w (fun y : ℝ^2 ↦ U (lam • y)) =
      fun x : ℝ^2 ↦ lam ^ w.length * iteratedPartialDeriv w U (lam • x) := by
  intro w
  induction w with
  | nil => funext h; simp [iteratedPartialDeriv_word]
  | cons d w ih =>
      have hd : Differentiable ℝ (iteratedPartialDeriv w U) :=
        (contDiff_top_iteratedPartialDeriv hU _).differentiable (by simp)
      change ∂[d] (iteratedPartialDeriv w (fun y : ℝ^2 ↦ U (lam • y))) = _
      rw [ih, partialDeriv_const_mul]
      funext h
      have h1 : HasFDerivAt (fun y : ℝ^2 ↦ iteratedPartialDeriv w U (lam • y))
          ((fderiv ℝ (iteratedPartialDeriv w U) (lam • h)).comp
            (lam • ContinuousLinearMap.id ℝ (ℝ^2))) h :=
        (hd _).hasFDerivAt.comp h ((hasFDerivAt_id h).const_smul lam)
      have hpd : ∂[d] (fun y : ℝ^2 ↦ iteratedPartialDeriv w U (lam • y)) h =
          lam * ∂[d] (iteratedPartialDeriv w U) (lam • h) := by
        simp only [PDE.partialDeriv, h1.fderiv, ContinuousLinearMap.comp_apply, FunLike.coe_smul,
          Pi.smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
      rw [hpd, List.length_cons, pow_succ]
      change _ = lam ^ w.length * lam * ∂[d] (iteratedPartialDeriv w U) (lam • h)
      ring

/-- A linear functional on the plane is `L(e₀)` times the first coordinate plus `L(e₁)` times the
second. -/
private theorem L3_20_calc_DUI_aux_clm (L : ℝ^2 →L[ℝ] ℝ) :
    L = (L (EuclideanSpace.single 0 (1 : ℝ))) • (EuclideanSpace.proj (𝕜 := ℝ) 0 : ℝ^2 →L[ℝ] ℝ)
      + (L (EuclideanSpace.single 1 (1 : ℝ))) • (EuclideanSpace.proj (𝕜 := ℝ) 1 : ℝ^2 →L[ℝ] ℝ) := by
  ext v
  have hv : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext k; fin_cases k <;> simp
  conv_lhs => rw [hv]
  simp [smul_eq_mul]
  ring

/-- A linear functional on the plane whose values on the basis vectors are at most `M` has norm at
most `2M`. -/
theorem opNorm_le_two_mul_of_basis (L : ℝ^2 →L[ℝ] ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h0 : |L (EuclideanSpace.single 0 (1 : ℝ))| ≤ M)
    (h1 : |L (EuclideanSpace.single 1 (1 : ℝ))| ≤ M) : ‖L‖ ≤ 2 * M := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hv : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext k; fin_cases k <;> simp
  have hexp : L v = v 0 * L (EuclideanSpace.single 0 (1 : ℝ)) +
      v 1 * L (EuclideanSpace.single 1 (1 : ℝ)) := by
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hv0 : |v 0| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le v 0
  have hv1 : |v 1| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le v 1
  rw [Real.norm_eq_abs, hexp]
  calc |v 0 * L (EuclideanSpace.single 0 (1 : ℝ)) + v 1 * L (EuclideanSpace.single 1 (1 : ℝ))| ≤
        |v 0| * |L (EuclideanSpace.single 0 (1 : ℝ))| +
        |v 1| * |L (EuclideanSpace.single 1 (1 : ℝ))| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    _ ≤ ‖v‖ * M + ‖v‖ * M := by gcongr
    _ = 2 * M * ‖v‖ := by ring

/-- One derivative under the time integral: under the hypotheses of
`iteratedPartialDeriv_intervalIntegral`, the function
`x ↦ ∫_a^c ∂^w H s x ds` has derivative `∫_a^c D(∂^w H s)(x₀) ds` at `x₀` when `|w| + 1 ≤ m`, and
the integrand is interval integrable. -/
private theorem L3_20_calc_DUI_aux_step (m : ℕ) (a b c : ℝ) (hac : a ≤ c) (hcb : c ≤ b)
    (H : ℝ → ℝ^2 → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hs : ∀ s ∈ Icc a b, ContDiff ℝ m (H s))
    (hbd : ∀ s ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ m →
      ∀ x, |iteratedPartialDeriv w (H s) x| ≤ M)
    (hc : ∀ w : List (Fin 2), w.length ≤ m →
      ContinuousOn (fun q : ℝ × ℝ^2 ↦ iteratedPartialDeriv w (H q.1) q.2) (Icc a b ×ˢ univ))
    (w : List (Fin 2)) (hw' : w.length + 1 ≤ m) (x₀ : ℝ^2) :
    HasFDerivAt (fun x ↦ ∫ s in a..c, iteratedPartialDeriv w (H s) x)
      (∫ s in a..c, fderiv ℝ (iteratedPartialDeriv w (H s)) x₀) x₀ ∧
    IntervalIntegrable (fun s ↦ fderiv ℝ (iteratedPartialDeriv w (H s)) x₀) volume a c := by
  have hIcc : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hcb
  have hΙ : Set.uIoc a c ⊆ Icc a b := by grind
  have hcs : ∀ (v : List (Fin 2)), v.length ≤ m → ∀ x : ℝ^2,
      ContinuousOn (fun s ↦ iteratedPartialDeriv v (H s) x) (Icc a b) := by
    intro v hv x
    exact (hc v hv).comp (continuousOn_id.prodMk continuousOn_const)
      fun s hs' ↦ Set.mk_mem_prod hs' (mem_univ _)
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (fun s ↦ iteratedPartialDeriv w (H s) x)
      (volume.restrict (Set.uIoc a c)) :=
    Filter.Eventually.of_forall fun x ↦
      ((hcs w (by omega) x).mono hΙ).aestronglyMeasurable measurableSet_uIoc
  have hF_int : IntervalIntegrable (fun s ↦ iteratedPartialDeriv w (H s) x₀) volume a c :=
    ((hcs w (by omega) x₀).mono (by rw [Set.uIcc_of_le hac]; exact hIcc)).intervalIntegrable
  have hF'eq : ∀ s x, fderiv ℝ (iteratedPartialDeriv w (H s)) x
      = (iteratedPartialDeriv (0 :: w) (H s) x) • (EuclideanSpace.proj (𝕜 := ℝ) 0 : ℝ^2 →L[ℝ] ℝ)
        + (iteratedPartialDeriv (1 :: w) (H s) x) •
          (EuclideanSpace.proj (𝕜 := ℝ) 1 : ℝ^2 →L[ℝ] ℝ) :=
    fun s x ↦ L3_20_calc_DUI_aux_clm _
  have hF'_meas : AEStronglyMeasurable (fun s ↦ fderiv ℝ (iteratedPartialDeriv w (H s)) x₀)
      (volume.restrict (Set.uIoc a c)) := by
    simp only [hF'eq]
    exact ((((hcs (0 :: w) (by simpa using hw') x₀).mono hΙ).aestronglyMeasurable
        measurableSet_uIoc).smul
        aestronglyMeasurable_const).add
      ((((hcs (1 :: w) (by simpa using hw') x₀).mono hΙ).aestronglyMeasurable
        measurableSet_uIoc).smul
        aestronglyMeasurable_const)
  have h_bound : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Set.uIoc a c → ∀ x ∈ Metric.ball x₀ 1,
      ‖fderiv ℝ (iteratedPartialDeriv w (H s)) x‖ ≤ 2 * M :=
    Filter.Eventually.of_forall fun s hs' x _ ↦
      opNorm_le_two_mul_of_basis _ hM (hbd s (hΙ hs') (0 :: w) (by simpa using hw') x)
        (hbd s (hΙ hs') (1 :: w) (by simpa using hw') x)
  have h_diff : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Set.uIoc a c → ∀ x ∈ Metric.ball x₀ 1,
      HasFDerivAt (fun x ↦ iteratedPartialDeriv w (H s) x)
        (fderiv ℝ (iteratedPartialDeriv w (H s)) x) x :=
    Filter.Eventually.of_forall fun s hs' x _ ↦
      (((cnorm_lt_top_aux2 (hs s (hΙ hs')) w 1 (by omega)).differentiable one_ne_zero)
        x).hasFDerivAt
  have key := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (Metric.ball_mem_nhds x₀ one_pos) hF_meas hF_int hF'_meas h_bound
      intervalIntegrable_const h_diff
  have hint : IntervalIntegrable (fun s ↦ fderiv ℝ (iteratedPartialDeriv w (H s)) x₀)
      volume a c := by
    refine (intervalIntegrable_const (c := 2 * M)).mono_fun hF'_meas ?_
    rw [← ae_restrict_iff' measurableSet_uIoc] at h_bound
    refine h_bound.mono fun s hs' ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hs' x₀ (Metric.mem_ball_self one_pos)
  exact ⟨key, hint⟩

/-- Differentiation under a time integral: if `H s` is `C^m` for `s ∈ [a, b]`, its partials of
order at most `m` are bounded by `M` and jointly continuous in `(s, x)`, then for `a ≤ c ≤ b` every
iterated partial of order at most `m` of `x ↦ ∫_a^c H s x ds` is the integral of the iterated
partials. -/
theorem iteratedPartialDeriv_intervalIntegral (m : ℕ) (a b c : ℝ) (hac : a ≤ c) (hcb : c ≤ b)
    (H : ℝ → ℝ^2 → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hs : ∀ s ∈ Icc a b, ContDiff ℝ m (H s))
    (hbd : ∀ s ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ m →
      ∀ x, |iteratedPartialDeriv w (H s) x| ≤ M)
    (hc : ∀ w : List (Fin 2), w.length ≤ m →
      ContinuousOn (fun q : ℝ × ℝ^2 ↦ iteratedPartialDeriv w (H q.1) q.2) (Icc a b ×ˢ univ)) :
    ∀ w : List (Fin 2), w.length ≤ m →
      iteratedPartialDeriv w (fun x ↦ ∫ s in a..c, H s x) = fun x ↦
        ∫ s in a..c, iteratedPartialDeriv w (H s) x := by
  intro w
  induction w with
  | nil => intro _; rfl
  | cons i w ihw =>
      intro hw
      have hw' : w.length + 1 ≤ m := by simpa using hw
      have ih := ihw (by omega)
      funext x₀
      change ∂[i] (iteratedPartialDeriv w fun x ↦ ∫ s in a..c, H s x) x₀ = _
      rw [ih]
      obtain ⟨key, hint⟩ := L3_20_calc_DUI_aux_step m a b c hac hcb H M hM hs hbd hc w hw' x₀
      rw [PDE.partialDeriv, key.fderiv, ContinuousLinearMap.intervalIntegral_apply hint]
      rfl

/-- The Taylor polynomial of degree one at the origin has constant gradient, equal to the gradient
of `g` at the origin. -/
theorem partialDeriv_taylorTrunc_one (g : ℝ^2 → ℝ) (q : Fin 2) (x : ℝ^2) :
    ∂[q] (taylorTrunc 1 g) x = ∂[q] g 0 := by
  have h : taylorTrunc 1 g = fun z : ℝ^2 ↦ (g 0 + ∂[1] g 0 * z 1) + ∂[0] g 0 * z 0 := by
    funext z; simp [taylorTrunc, Finset.sum_range_succ, mixedPartial,
        iteratedPartialDeriv_word]; ring
  have hd0 : Differentiable ℝ (fun _ : ℝ^2 ↦ g 0) := differentiable_const _
  have hd1 : Differentiable ℝ (fun z : ℝ^2 ↦ ∂[1] g 0 * z 1) := (differentiable_coord 1).const_mul _
  have hd2 : Differentiable ℝ (fun z : ℝ^2 ↦ ∂[0] g 0 * z 0) := (differentiable_coord 0).const_mul _
  have hd01 : Differentiable ℝ (fun z : ℝ^2 ↦ g 0 + ∂[1] g 0 * z 1) := hd0.add hd1
  rw [h, partialDeriv_add hd01 hd2]
  beta_reduce
  rw [partialDeriv_add hd0 hd1]
  beta_reduce
  rw [partialDeriv_const, partialDeriv_const_mul, partialDeriv_const_mul,
      partialDeriv_coord, partialDeriv_coord]
  fin_cases q <;> simp

/-- Products of smooth families whose iterated partials are jointly continuous on `A × ℝ^2` again
have jointly continuous iterated partials. -/
private theorem continuousOn_iteratedPartialDeriv_mul {α : Type*} [TopologicalSpace α] (A : Set α)
    (f g : α → ℝ^2 → ℝ)
    (hf : ∀ a ∈ A, ContDiff ℝ (⊤ : ℕ∞) (f a)) (hg : ∀ a ∈ A, ContDiff ℝ (⊤ : ℕ∞) (g a))
    (hfc : ∀ w : List (Fin 2),
      ContinuousOn (fun q : α × ℝ^2 ↦ iteratedPartialDeriv w (f q.1) q.2) (A ×ˢ univ))
    (hgc : ∀ w : List (Fin 2),
      ContinuousOn (fun q : α × ℝ^2 ↦ iteratedPartialDeriv w (g q.1) q.2) (A ×ˢ univ)) :
    ∀ w : List (Fin 2),
      ContinuousOn (fun q : α × ℝ^2 ↦ iteratedPartialDeriv w (fun x ↦ f q.1 x * g q.1 x) q.2)
        (A ×ˢ univ) := by
  have key : ∀ w : List (Fin 2), ∀ f g : α → ℝ^2 → ℝ,
      (∀ a ∈ A, ContDiff ℝ (⊤ : ℕ∞) (f a)) → (∀ a ∈ A, ContDiff ℝ (⊤ : ℕ∞) (g a)) →
      (∀ w : List (Fin 2), ContinuousOn (fun q : α × ℝ^2 ↦
        iteratedPartialDeriv w (f q.1) q.2) (A ×ˢ univ)) →
      (∀ w : List (Fin 2), ContinuousOn (fun q : α × ℝ^2 ↦
        iteratedPartialDeriv w (g q.1) q.2) (A ×ˢ univ)) →
      ContinuousOn (fun q : α × ℝ^2 ↦ iteratedPartialDeriv w (fun x ↦ f q.1 x * g q.1 x) q.2)
        (A ×ˢ univ) := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
        intro f g _ _ hfc hgc
        exact (hfc []).mul (hgc [])
    | append_singleton u i ih =>
        intro f g hf hg hfc hgc
        have hfstA : ∀ q ∈ A ×ˢ (univ : Set (ℝ^2)), q.1 ∈ A := fun q hq ↦ (mem_prod.1 hq).1
        have hdf : ∀ a ∈ A, ContDiff ℝ (⊤ : ℕ∞) (∂[i] (f a)) := fun a ha ↦
          contDiff_top_iteratedPartialDeriv (hf a ha) [i]
        have hdg : ∀ a ∈ A, ContDiff ℝ (⊤ : ℕ∞) (∂[i] (g a)) := fun a ha ↦
          contDiff_top_iteratedPartialDeriv (hg a ha) [i]
        have hdfc : ∀ v : List (Fin 2),
            ContinuousOn (fun q : α × ℝ^2 ↦ iteratedPartialDeriv v (∂[i] (f q.1)) q.2)
              (A ×ˢ univ) := by
          intro v
          have h := hfc (v ++ [i])
          simpa only [iterPartial_append, iteratedPartialDeriv_word] using h
        have hdgc : ∀ v : List (Fin 2),
            ContinuousOn (fun q : α × ℝ^2 ↦ iteratedPartialDeriv v (∂[i] (g q.1)) q.2)
              (A ×ˢ univ) := by
          intro v
          have h := hgc (v ++ [i])
          simpa only [iterPartial_append, iteratedPartialDeriv_word] using h
        have ih1 := ih (fun a ↦ ∂[i] (f a)) g hdf hg hdfc hgc
        have ih2 := ih f (fun a ↦ ∂[i] (g a)) hf hdg hfc hdgc
        have heq : ∀ q ∈ A ×ˢ (univ : Set (ℝ^2)),
            iteratedPartialDeriv (u ++ [i]) (fun x ↦ f q.1 x * g q.1 x) q.2 =
              iteratedPartialDeriv u (fun x ↦ ∂[i] (f q.1) x * g q.1 x) q.2 +
                iteratedPartialDeriv u (fun x ↦ f q.1 x * ∂[i] (g q.1) x) q.2 := by
          intro q hq
          have ha := hfstA q hq
          rw [iterPartial_append]
          change iteratedPartialDeriv u (∂[i] (fun x ↦ f q.1 x * g q.1 x)) q.2 = _
          rw [PDE.Analysis.partialDeriv_mul_eq ((hf q.1 ha).differentiable (by simp))
              ((hg q.1 ha).differentiable (by simp)) i,
            iterPartial_add (((hdf q.1 ha).mul (hg q.1 ha)).of_le (by exact_mod_cast le_top))
              (((hf q.1 ha).mul (hdg q.1 ha)).of_le (by exact_mod_cast le_top)) u le_rfl]
        refine ContinuousOn.congr ?_ heq
        exact ih1.add ih2
  exact fun w ↦ key w f g hf hg hfc hgc

/-- Continuity of a parameter integral with variable upper limit: if `F t s x` is continuous on
`[a, b] × [a, b] × ℝ^2`, then `(t, x) ↦ ∫_a^t F t s x ds` is continuous on `[a, b] × ℝ^2`. -/
theorem continuousOn_intervalIntegral_param (a b : ℝ) (F : ℝ → ℝ → ℝ^2 → ℝ)
    (hF : ContinuousOn (fun r : ℝ × ℝ × ℝ^2 ↦ F r.1 r.2.1 r.2.2) (Icc a b ×ˢ Icc a b ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × ℝ^2 ↦ ∫ s in a..q.1, F q.1 s q.2) (Icc a b ×ˢ univ) := by
  rcases lt_or_ge b a with hba | hab
  · have he : Icc a b ×ˢ (univ : Set (ℝ^2)) = ∅ := by grind
    rw [he]; exact continuousOn_empty _
  set cl : ℝ → ℝ := fun x ↦ max a (min b x) with hcl
  have hcl_cont : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  have hcl_mem : ∀ x, cl x ∈ Icc a b := fun x ↦ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hcl_id : ∀ x ∈ Icc a b, cl x = x := fun x hx ↦ by grind
  have hG : Continuous (fun p : (ℝ × ℝ^2) × ℝ ↦ F (cl p.1.1) (cl p.2) p.1.2) := by
    have hmap : Continuous (fun p : (ℝ × ℝ^2) × ℝ ↦ (cl p.1.1, cl p.2, p.1.2)) :=
      (hcl_cont.comp (continuous_fst.comp continuous_fst)).prodMk
        ((hcl_cont.comp continuous_snd).prodMk (continuous_snd.comp continuous_fst))
    have hinto : ∀ p : (ℝ × ℝ^2) × ℝ, (cl p.1.1, cl p.2, p.1.2) ∈
        Icc a b ×ˢ Icc a b ×ˢ (univ : Set (ℝ^2)) :=
      fun p ↦ ⟨hcl_mem _, hcl_mem _, mem_univ _⟩
    exact hF.comp_continuous hmap hinto
  have hI : Continuous (fun q : ℝ × ℝ^2 ↦ ∫ s in a..cl q.1, F (cl q.1) (cl s) q.2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (q : ℝ × ℝ^2) (s : ℝ) ↦ F (cl q.1) (cl s) q.2) hG (hcl_cont.comp continuous_fst)
  refine hI.continuousOn.congr fun q hq ↦ ?_
  have hq1 : q.1 ∈ Icc a b := hq.1
  change (∫ s in a..q.1, F q.1 s q.2) = ∫ s in a..cl q.1, F (cl q.1) (cl s) q.2
  rw [hcl_id q.1 hq1]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hs' : s ∈ Icc a b := (uIcc_subset_Icc ⟨le_rfl, hab⟩ hq1) hs
  change F q.1 s q.2 = F q.1 (cl s) q.2
  rw [hcl_id s hs']

/-- A point of `A × ℝ^2` has its first coordinate in `A`. -/
private theorem Reg_auxD_fst_mem {α : Type*} {A : Set α} {q : α × ℝ^2}
    (hq : q ∈ A ×ˢ (univ : Set (ℝ^2))) :
    q.1 ∈ A := (mem_prod.1 hq).1

/-- A family of constant functions with continuous values is regular. -/
theorem Reg_auxD_const {α : Type*} [TopologicalSpace α] {A : Set α} {c : α → ℝ}
    (hc : ContinuousOn c A) :
    (∀ a ∈ A, ContDiff ℝ (⊤ : ℕ∞) ((fun (a : α) (_ : ℝ^2) ↦ c a) a)) ∧
      ∀ w : List (Fin 2), ContinuousOn
        (fun q : α × ℝ^2 ↦ iteratedPartialDeriv w ((fun (a : α) (_ : ℝ^2) ↦ c a) q.1) q.2)
          (A ×ˢ univ) := by
  refine ⟨fun a _ ↦ contDiff_const, fun w ↦ ?_⟩
  by_cases hw : w = []
  · subst hw
    exact hc.comp continuousOn_fst fun q hq ↦ Reg_auxD_fst_mem hq
  · have e : ∀ q : α × ℝ^2, iteratedPartialDeriv w ((fun (a : α) (_ : ℝ^2) ↦ c a) q.1) q.2 =
        0 := fun q ↦ by
      change iteratedPartialDeriv w (fun _ : ℝ^2 ↦ c q.1) q.2 = 0
      rw [iterPartial_const (c q.1) w hw]
    simp only [e]
    exact continuousOn_const

/-- A family that does not depend on the parameter and consists of one smooth function is
regular. -/
theorem Reg_auxD_xonly {α : Type*} [TopologicalSpace α] {A : Set α} {φ : ℝ^2 → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    (∀ a ∈ A, ContDiff ℝ (⊤ : ℕ∞) ((fun (_ : α) (x : ℝ^2) ↦ φ x) a)) ∧
      ∀ w : List (Fin 2), ContinuousOn
        (fun q : α × ℝ^2 ↦ iteratedPartialDeriv w ((fun (_ : α) (x : ℝ^2) ↦ φ x) q.1) q.2)
          (A ×ˢ univ) :=
  ⟨fun _ _ ↦ hφ, fun w ↦
    ((contDiff_top_iteratedPartialDeriv hφ w).continuous.comp continuous_snd).continuousOn⟩

/-- The sum of two regular families is regular. -/
theorem Reg_auxD_add {α : Type*} [TopologicalSpace α] {A : Set α} {f g : α → ℝ^2 → ℝ}
    (hf : (∀ a ∈ A, ContDiff ℝ (⊤ : ℕ∞) (f a)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun q : α × ℝ^2 ↦
        iteratedPartialDeriv w (f q.1) q.2) (A ×ˢ univ))
    (hg : (∀ a ∈ A, ContDiff ℝ (⊤ : ℕ∞) (g a)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun q : α × ℝ^2 ↦
        iteratedPartialDeriv w (g q.1) q.2) (A ×ˢ univ)) :
    (∀ a ∈ A, ContDiff ℝ (⊤ : ℕ∞) ((fun a x ↦ f a x + g a x) a)) ∧
      ∀ w : List (Fin 2), ContinuousOn
        (fun q : α × ℝ^2 ↦ iteratedPartialDeriv w ((fun a x ↦ f a x + g a x) q.1) q.2)
          (A ×ˢ univ) := by
  refine ⟨fun a ha ↦ (hf.1 a ha).add (hg.1 a ha), fun w ↦ ?_⟩
  refine ((hf.2 w).add (hg.2 w)).congr fun q hq ↦ ?_
  have ha := Reg_auxD_fst_mem hq
  have h1 : ContDiff ℝ w.length (f q.1) := (hf.1 q.1 ha).of_le (by exact_mod_cast le_top)
  have h2 : ContDiff ℝ w.length (g q.1) := (hg.1 q.1 ha).of_le (by exact_mod_cast le_top)
  change iteratedPartialDeriv w (fun x ↦ f q.1 x + g q.1 x) q.2 =
      iteratedPartialDeriv w (f q.1) q.2 +
      iteratedPartialDeriv w (g q.1) q.2
  rw [iterPartial_add h1 h2 w le_rfl]

/-- A regular family multiplied by a continuous scalar function of the parameter is regular. -/
theorem Reg_auxD_smul {α : Type*} [TopologicalSpace α] {A : Set α} {c : α → ℝ} {g : α → ℝ^2 → ℝ}
    (hc : ContinuousOn c A)
    (hg : (∀ a ∈ A, ContDiff ℝ (⊤ : ℕ∞) (g a)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun q : α × ℝ^2 ↦
        iteratedPartialDeriv w (g q.1) q.2) (A ×ˢ univ)) :
    (∀ a ∈ A, ContDiff ℝ (⊤ : ℕ∞) ((fun a x ↦ c a * g a x) a)) ∧
      ∀ w : List (Fin 2), ContinuousOn
        (fun q : α × ℝ^2 ↦ iteratedPartialDeriv w ((fun a x ↦ c a * g a x) q.1) q.2)
          (A ×ˢ univ) := by
  refine ⟨fun a ha ↦ contDiff_const.mul (hg.1 a ha), fun w ↦ ?_⟩
  refine ((hc.comp continuousOn_fst fun q hq ↦ Reg_auxD_fst_mem hq).mul (hg.2 w)).congr fun q _ ↦ ?_
  change iteratedPartialDeriv w (fun x ↦ c q.1 * g q.1 x) q.2 =
      c q.1 * iteratedPartialDeriv w (g q.1) q.2
  rw [iterPartial_const_mul]

/-- The negation of a regular family is regular. -/
theorem Reg_auxD_neg {α : Type*} [TopologicalSpace α] {A : Set α} {g : α → ℝ^2 → ℝ}
    (hg : (∀ a ∈ A, ContDiff ℝ (⊤ : ℕ∞) (g a)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun q : α × ℝ^2 ↦
        iteratedPartialDeriv w (g q.1) q.2) (A ×ˢ univ)) :
    (∀ a ∈ A, ContDiff ℝ (⊤ : ℕ∞) ((fun a x ↦ -g a x) a)) ∧
      ∀ w : List (Fin 2), ContinuousOn
        (fun q : α × ℝ^2 ↦ iteratedPartialDeriv w ((fun a x ↦ -g a x) q.1) q.2) (A ×ˢ univ) := by
  have h := Reg_auxD_smul (continuousOn_const (c := (-1 : ℝ))) hg
  have e : ∀ a : α, (fun x : ℝ^2 ↦ -g a x) = fun x ↦ (-1 : ℝ) * g a x :=
    fun a ↦ funext fun x ↦ by ring
  refine ⟨fun a ha ↦ ?_, fun w ↦ ?_⟩
  · change ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ -g a x); rw [e a]; exact h.1 a ha
  · have : (fun q : α × ℝ^2 ↦ iteratedPartialDeriv w ((fun a x ↦ -g a x) q.1) q.2) =
        fun q : α × ℝ^2 ↦ iteratedPartialDeriv w ((fun a x ↦ (-1 : ℝ) * g a x) q.1) q.2 := by
      norm_num
    rw [this]; exact h.2 w

/-- The difference of two regular families is regular. -/
theorem Reg_auxD_sub {α : Type*} [TopologicalSpace α] {A : Set α} {f g : α → ℝ^2 → ℝ}
    (hf : (∀ a ∈ A, ContDiff ℝ (⊤ : ℕ∞) (f a)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun q : α × ℝ^2 ↦
        iteratedPartialDeriv w (f q.1) q.2) (A ×ˢ univ))
    (hg : (∀ a ∈ A, ContDiff ℝ (⊤ : ℕ∞) (g a)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun q : α × ℝ^2 ↦
        iteratedPartialDeriv w (g q.1) q.2) (A ×ˢ univ)) :
    (∀ a ∈ A, ContDiff ℝ (⊤ : ℕ∞) ((fun a x ↦ f a x - g a x) a)) ∧
      ∀ w : List (Fin 2), ContinuousOn
        (fun q : α × ℝ^2 ↦ iteratedPartialDeriv w ((fun a x ↦ f a x - g a x) q.1) q.2)
          (A ×ˢ univ) := by
  have h := Reg_auxD_add hf (Reg_auxD_neg hg)
  have e : ∀ a : α, (fun x : ℝ^2 ↦ f a x - g a x) = fun x ↦ f a x + -g a x :=
    fun a ↦ funext fun x ↦ by ring
  refine ⟨fun a ha ↦ ?_, fun w ↦ ?_⟩
  · change ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ f a x - g a x); rw [e a]; exact h.1 a ha
  · have : (fun q : α × ℝ^2 ↦ iteratedPartialDeriv w ((fun a x ↦ f a x - g a x) q.1) q.2) =
        fun q : α × ℝ^2 ↦ iteratedPartialDeriv w ((fun a x ↦ f a x + -g a x) q.1) q.2 := by rfl
    rw [this]; exact h.2 w

/-- The product of two regular families is regular. -/
theorem Reg_auxD_mul {α : Type*} [TopologicalSpace α] {A : Set α} {f g : α → ℝ^2 → ℝ}
    (hf : (∀ a ∈ A, ContDiff ℝ (⊤ : ℕ∞) (f a)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun q : α × ℝ^2 ↦
        iteratedPartialDeriv w (f q.1) q.2) (A ×ˢ univ))
    (hg : (∀ a ∈ A, ContDiff ℝ (⊤ : ℕ∞) (g a)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun q : α × ℝ^2 ↦
        iteratedPartialDeriv w (g q.1) q.2) (A ×ˢ univ)) :
    (∀ a ∈ A, ContDiff ℝ (⊤ : ℕ∞) ((fun a x ↦ f a x * g a x) a)) ∧
      ∀ w : List (Fin 2), ContinuousOn
        (fun q : α × ℝ^2 ↦ iteratedPartialDeriv w ((fun a x ↦ f a x * g a x) q.1) q.2)
          (A ×ˢ univ) :=
  ⟨fun a ha ↦ (hf.1 a ha).mul (hg.1 a ha),
    continuousOn_iteratedPartialDeriv_mul A f g hf.1 hg.1 hf.2 hg.2⟩

/-- A finite sum of regular families is regular. -/
theorem Reg_auxD_sum {α ι : Type*} [TopologicalSpace α] {A : Set α} (s : Finset ι)
    {F : ι → α → ℝ^2 → ℝ}
    (hF : ∀ k ∈ s, (∀ a ∈ A, ContDiff ℝ (⊤ : ℕ∞) (F k a)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun q : α × ℝ^2 ↦
        iteratedPartialDeriv w (F k q.1) q.2) (A ×ˢ univ)) :
    (∀ a ∈ A, ContDiff ℝ (⊤ : ℕ∞) ((fun a x ↦ ∑ k ∈ s, F k a x) a)) ∧
      ∀ w : List (Fin 2), ContinuousOn
        (fun q : α × ℝ^2 ↦ iteratedPartialDeriv w ((fun a x ↦ ∑ k ∈ s, F k a x) q.1) q.2)
          (A ×ˢ univ) := by
  refine ⟨fun a ha ↦ ContDiff.sum fun k hk ↦ (hF k hk).1 a ha, fun w ↦ ?_⟩
  refine (continuousOn_finsetSum s fun k hk ↦ (hF k hk).2 w).congr fun q hq ↦ ?_
  have ha := Reg_auxD_fst_mem hq
  change iteratedPartialDeriv w (fun x ↦ ∑ k ∈ s, F k q.1 x) q.2 = ∑ k ∈ s,
      iteratedPartialDeriv w (F k q.1) q.2
  rw [iterPartial_finset_sum s (fun k ↦ F k q.1) (fun k hk ↦ (hF k hk).1 q.1 ha)]

/-- The partial derivatives of a regular family form a regular family. -/
theorem Reg_auxD_pderiv {α : Type*} [TopologicalSpace α] {A : Set α} {g : α → ℝ^2 → ℝ} (i : Fin 2)
    (hg : (∀ a ∈ A, ContDiff ℝ (⊤ : ℕ∞) (g a)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun q : α × ℝ^2 ↦
        iteratedPartialDeriv w (g q.1) q.2) (A ×ˢ univ)) :
    (∀ a ∈ A, ContDiff ℝ (⊤ : ℕ∞) ((fun a x ↦ ∂[i] (g a) x) a)) ∧
      ∀ w : List (Fin 2), ContinuousOn
        (fun q : α × ℝ^2 ↦ iteratedPartialDeriv w ((fun a x ↦ ∂[i] (g a) x) q.1) q.2) (A ×ˢ univ) :=
  ⟨fun a ha ↦ contDiff_top_iteratedPartialDeriv (hg.1 a ha) [i], fun w ↦ by
    simpa only [iterPartial_append, iteratedPartialDeriv_word] using hg.2 (w ++ [i])⟩

/-- Reparametrising a regular family by a continuous map `π : B → A` gives a regular family on
`B`. -/
theorem Reg_auxD_param {α γ : Type*} [TopologicalSpace α] [TopologicalSpace γ]
    {A : Set α} {B : Set γ}
    {g : α → ℝ^2 → ℝ} {π : γ → α} (hπ : ContinuousOn π B) (hπB : MapsTo π B A)
    (hg : (∀ a ∈ A, ContDiff ℝ (⊤ : ℕ∞) (g a)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun q : α × ℝ^2 ↦
        iteratedPartialDeriv w (g q.1) q.2) (A ×ˢ univ)) :
    (∀ b ∈ B, ContDiff ℝ (⊤ : ℕ∞) ((fun b x ↦ g (π b) x) b)) ∧
      ∀ w : List (Fin 2), ContinuousOn
        (fun q : γ × ℝ^2 ↦ iteratedPartialDeriv w ((fun b x ↦ g (π b) x) q.1) q.2) (B ×ˢ univ) :=
  ⟨fun b hb ↦ hg.1 (π b) (hπB hb), fun w ↦
    (hg.2 w).comp
      ((hπ.comp continuousOn_fst fun _q hq ↦ Reg_auxD_fst_mem hq).prodMk continuousOn_snd)
      fun _q hq ↦ mk_mem_prod (hπB (Reg_auxD_fst_mem hq)) (mem_univ _)⟩

/-- `linMap Z` is a continuous linear map `T` with `T(eᵢ)ₖ = Z k i`. -/
private theorem Reg_auxD_linCLM (Z : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ T : ℝ^2 →L[ℝ] (ℝ^2), (∀ x, T x = linMap Z x) ∧
    ∀ i k : Fin 2, T (EuclideanSpace.single i (1 : ℝ)) k = Z k i := by
  have hadd : ∀ x y : ℝ^2, linMap Z (x + y) = linMap Z x + linMap Z y := by
    intro x y; ext i; fin_cases i <;> simp [linMap] <;> ring
  have hsmul : ∀ (a : ℝ) (x : ℝ^2), linMap Z (a • x) = a • linMap Z x := by
    intro a x; ext i; fin_cases i <;> simp [linMap] <;> ring
  refine ⟨LinearMap.toContinuousLinearMap (IsLinearMap.mk' (linMap Z) ⟨hadd, hsmul⟩), fun x ↦ rfl,
    fun i k ↦ ?_⟩
  change linMap Z (EuclideanSpace.single i (1 : ℝ)) k = Z k i
  fin_cases i <;> fin_cases k <;> simp [linMap]

/-- Composing a regular family with linear maps `linMap (Z a)` whose entries are continuous in the
parameter gives a regular family. -/
theorem Reg_auxD_comp {α : Type*} [TopologicalSpace α] {A : Set α} {F : α → ℝ^2 → ℝ}
    {Z : α → Matrix (Fin 2) (Fin 2) ℝ}
    (hF : (∀ a ∈ A, ContDiff ℝ (⊤ : ℕ∞) (F a)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun q : α × ℝ^2 ↦
        iteratedPartialDeriv w (F q.1) q.2) (A ×ˢ univ))
    (hZ : ∀ i j : Fin 2, ContinuousOn (fun a ↦ Z a i j) A) :
    (∀ a ∈ A, ContDiff ℝ (⊤ : ℕ∞) ((fun a x ↦ F a (linMap (Z a) x)) a)) ∧
      ∀ w : List (Fin 2), ContinuousOn
        (fun q : α × ℝ^2 ↦ iteratedPartialDeriv w ((fun a x ↦ F a (linMap (Z a) x)) q.1) q.2)
          (A ×ˢ univ) := by
  choose T hT hTe using fun a ↦ Reg_auxD_linCLM (Z a)
  have hfun : ∀ (a : α) (G : ℝ^2 → ℝ), (fun x ↦ G (linMap (Z a) x)) = fun x ↦
      G (T a x) := fun a G ↦ by
    grind
  have hfst : ∀ q ∈ A ×ˢ (univ : Set (ℝ^2)), q.1 ∈ A := fun q hq ↦ (mem_prod.1 hq).1
  have hA : ∀ i : Fin 2, ContinuousOn (fun a ↦ T a (EuclideanSpace.single i (1 : ℝ))) A := by
    intro i
    have h : ∀ a, T a (EuclideanSpace.single i (1 : ℝ)) =
        Z a 0 i • EuclideanSpace.single 0 (1 : ℝ) + Z a 1 i • EuclideanSpace.single 1 (1 : ℝ) :=
      fun a ↦ by
      conv_lhs => rw [R11_dw_aux_basis (T a (EuclideanSpace.single i (1 : ℝ)))]
      rw [hTe a i 0, hTe a i 1]
    simp_rw [h]
    exact ((hZ 0 i).smul continuousOn_const).add ((hZ 1 i).smul continuousOn_const)
  have hAx : ContinuousOn (fun q : α × ℝ^2 ↦ T q.1 q.2) (A ×ˢ univ) := by
    have h : ∀ q : α × ℝ^2, T q.1 q.2 = q.2 0 • T q.1 (EuclideanSpace.single 0 (1 : ℝ)) +
        q.2 1 • T q.1 (EuclideanSpace.single 1 (1 : ℝ)) := by
      intro q
      conv_lhs => rw [R11_dw_aux_basis q.2]
      rw [map_add, map_smul, map_smul]
    simp_rw [h]
    refine ContinuousOn.add ?_ ?_
    · exact (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_snd).continuousOn).smul
        ((hA 0).comp continuousOn_fst hfst)
    · exact (((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_snd).continuousOn).smul
        ((hA 1).comp continuousOn_fst hfst)
  have hAij : ∀ i j : Fin 2, ContinuousOn (fun a ↦ T a (EuclideanSpace.single i (1 : ℝ)) j) A :=
    fun i j ↦
    (EuclideanSpace.proj j).continuous.comp_continuousOn (hA i)
  refine ⟨fun a ha ↦ ?_, ?_⟩
  · change ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ F a (linMap (Z a) x))
    rw [hfun a]; exact (hF.1 a ha).comp (T a).contDiff
  suffices key : ∀ (w : List (Fin 2)) (G : α → ℝ^2 → ℝ), (∀ a ∈ A, ContDiff ℝ (⊤ : ℕ∞) (G a)) →
      (∀ v : List (Fin 2), ContinuousOn (fun q : α × ℝ^2 ↦
        iteratedPartialDeriv v (G q.1) q.2) (A ×ˢ univ)) →
      ContinuousOn (fun q : α × ℝ^2 ↦
        iteratedPartialDeriv w (fun x ↦ G q.1 (T q.1 x)) q.2) (A ×ˢ univ) by
    intro w
    have e : (fun q : α × ℝ^2 ↦ iteratedPartialDeriv w ((fun a x ↦ F a (linMap (Z a) x)) q.1) q.2) =
        fun q : α × ℝ^2 ↦ iteratedPartialDeriv w (fun x ↦ F q.1 (T q.1 x)) q.2 := by grind
    rw [e]; exact key w F hF.1 hF.2
  intro w
  induction w using List.reverseRecOn with
  | nil =>
      intro G _ hGc
      exact (hGc []).comp (continuousOn_fst.prodMk hAx) (fun q hq ↦
          mk_mem_prod (hfst q hq) (mem_univ _))
  | append_singleton u i ih =>
      intro G hG hGc
      have hGd : ∀ a ∈ A, Differentiable ℝ (G a) := fun a ha ↦ (hG a ha).differentiable (by simp)
      have hdj : ∀ j : Fin 2, ∀ a ∈ A, ContDiff ℝ (⊤ : ℕ∞) (∂[j] (G a)) := fun j a ha ↦
        contDiff_top_iteratedPartialDeriv (hG a ha) [j]
      have hcj : ∀ j : Fin 2, ∀ v : List (Fin 2),
          ContinuousOn (fun q : α × ℝ^2 ↦ iteratedPartialDeriv v (∂[j] (G q.1)) q.2)
            (A ×ˢ univ) := by
        intro j v
        simpa only [iterPartial_append, iteratedPartialDeriv_word] using hGc (v ++ [j])
      have ih0 := ih (fun a ↦ ∂[0] (G a)) (hdj 0) (hcj 0)
      have ih1 := ih (fun a ↦ ∂[1] (G a)) (hdj 1) (hcj 1)
      have heq : ∀ q ∈ A ×ˢ (univ : Set (ℝ^2)),
          iteratedPartialDeriv (u ++ [i]) (fun x ↦ G q.1 (T q.1 x)) q.2 =
          T q.1 (EuclideanSpace.single i (1 : ℝ)) 0 * iteratedPartialDeriv u (fun x ↦
            ∂[0] (G q.1) (T q.1 x)) q.2 +
          T q.1 (EuclideanSpace.single i (1 : ℝ)) 1 * iteratedPartialDeriv u (fun x ↦
            ∂[1] (G q.1) (T q.1 x)) q.2 := by
        intro q hq
        have ha := hfst q hq
        rw [iterPartial_append]
        change iteratedPartialDeriv u (∂[i] (fun x ↦ G q.1 (T q.1 x))) q.2 = _
        have hcj' : ∀ j : Fin 2, ContDiff ℝ u.length (fun x ↦ ∂[j] (G q.1) (T q.1 x)) := fun j ↦
          ((hdj j q.1 ha).of_le (by exact_mod_cast le_top)).comp (T q.1).contDiff
        rw [L3_20_calc_chain_bound_aux_chain (hGd q.1 ha) (T q.1) i,
          iterPartial_add (contDiff_const.mul (hcj' 0)) (contDiff_const.mul (hcj' 1)) u le_rfl]
        simp only [iterPartial_const_mul]
      refine ContinuousOn.congr ?_ heq
      exact ((((hAij i 0).comp continuousOn_fst hfst).mul ih0).add
        (((hAij i 1).comp continuousOn_fst hfst).mul ih1))

/-- The zero family is regular. -/
theorem Reg_auxD_zero2 {α : Type*} [TopologicalSpace α] (A : Set α) :
    (∀ a ∈ A, ContDiff ℝ (⊤ : ℕ∞) ((fun (_ : α) (_ : ℝ^2) ↦ (0 : ℝ)) a)) ∧
      ∀ w : List (Fin 2), ContinuousOn
        (fun q : α × ℝ^2 ↦ iteratedPartialDeriv w ((fun (_ : α) (_ : ℝ^2) ↦ (0 : ℝ)) q.1) q.2)
          (A ×ˢ univ) :=
  Reg_auxD_const (c := fun _ ↦ (0 : ℝ)) continuousOn_const

/-- Dividing a regular family by a constant gives a regular family. -/
theorem Reg_auxD_divc {α : Type*} [TopologicalSpace α] {A : Set α} {g : α → ℝ^2 → ℝ} (d : ℝ)
    (hg : (∀ a ∈ A, ContDiff ℝ (⊤ : ℕ∞) (g a)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun q : α × ℝ^2 ↦
        iteratedPartialDeriv w (g q.1) q.2) (A ×ˢ univ)) :
    (∀ a ∈ A, ContDiff ℝ (⊤ : ℕ∞) ((fun a x ↦ g a x / d) a)) ∧
      ∀ w : List (Fin 2), ContinuousOn
        (fun q : α × ℝ^2 ↦ iteratedPartialDeriv w ((fun a x ↦ g a x / d) q.1) q.2) (A ×ˢ univ) := by
  have h := Reg_auxD_smul (continuousOn_const (c := d⁻¹)) hg
  have e : ∀ a : α, (fun x : ℝ^2 ↦ g a x / d) = fun x ↦ d⁻¹ * g a x :=
    fun a ↦ funext fun x ↦ by ring
  refine ⟨fun a ha ↦ ?_, fun w ↦ ?_⟩
  · change ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ g a x / d); rw [e a]; exact h.1 a ha
  · have : (fun q : α × ℝ^2 ↦ iteratedPartialDeriv w ((fun a x ↦ g a x / d) q.1) q.2) =
        fun q : α × ℝ^2 ↦ iteratedPartialDeriv w ((fun a x ↦ d⁻¹ * g a x) q.1) q.2 := by grind
    rw [this]; exact h.2 w

/-- A regular family or zero, by a decidable condition, is regular. -/
private theorem Reg_auxD_ite {α : Type*} [TopologicalSpace α] {A : Set α} {g : α → ℝ^2 → ℝ}
    (P : Prop) [Decidable P]
    (hg : (∀ a ∈ A, ContDiff ℝ (⊤ : ℕ∞) (g a)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun q : α × ℝ^2 ↦
        iteratedPartialDeriv w (g q.1) q.2) (A ×ˢ univ)) :
    (∀ a ∈ A, ContDiff ℝ (⊤ : ℕ∞) ((fun a x ↦ if P then g a x else 0) a)) ∧
      ∀ w : List (Fin 2), ContinuousOn
        (fun q : α × ℝ^2 ↦ iteratedPartialDeriv w ((fun a x ↦ if P then g a x else 0) q.1) q.2)
          (A ×ˢ univ) := by
  by_cases hP : P
  · simp only [ite_eq_left hP]; exact hg
  · simp only [ite_eq_right hP]; exact Reg_auxD_zero2 A

/-- The choice between two regular families by a decidable condition is regular. -/
private theorem Reg_auxD_ite2 {α : Type*} [TopologicalSpace α] {A : Set α} {f g : α → ℝ^2 → ℝ}
    (P : Prop) [Decidable P]
    (hf : (∀ a ∈ A, ContDiff ℝ (⊤ : ℕ∞) (f a)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun q : α × ℝ^2 ↦
        iteratedPartialDeriv w (f q.1) q.2) (A ×ˢ univ))
    (hg : (∀ a ∈ A, ContDiff ℝ (⊤ : ℕ∞) (g a)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun q : α × ℝ^2 ↦
        iteratedPartialDeriv w (g q.1) q.2) (A ×ˢ univ)) :
    (∀ a ∈ A, ContDiff ℝ (⊤ : ℕ∞) ((fun a x ↦ if P then f a x else g a x) a)) ∧
      ∀ w : List (Fin 2), ContinuousOn
        (fun q : α × ℝ^2 ↦ iteratedPartialDeriv w ((fun a x ↦ if P then f a x else g a x) q.1) q.2)
          (A ×ˢ univ) := by
  by_cases hP : P
  · simp only [ite_eq_left hP]; exact hf
  · simp only [ite_eq_right hP]; exact hg

/-- If the amplitudes of a presentation form regular families in time on `J`, so do its band
coefficients `coef`. -/
theorem Reg_auxD_P_coef {J : Set ℝ} {P : Pres}
    (hP : ∀ l (s : Fin 2), (∀ t ∈ J, ContDiff ℝ (⊤ : ℕ∞) (P.g l s t)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun q : ℝ × ℝ^2 ↦
        iteratedPartialDeriv w (P.g l s q.1) q.2) (J ×ˢ univ)) :
    ∀ l (s : Fin 2), (∀ t ∈ J, ContDiff ℝ (⊤ : ℕ∞) (P.coef l s t)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun q : ℝ × ℝ^2 ↦
        iteratedPartialDeriv w (P.coef l s q.1) q.2) (J ×ˢ univ) := by
  intro l s
  by_cases hl : l ≤ P.L
  · have e : P.coef l s = P.g l s := by funext t x; simp [Pres.coef, hl]
    rw [e]; exact hP l s
  · have e : P.coef l s = fun _ _ ↦ 0 := by funext t x; simp [Pres.coef, hl]
    rw [e]; exact Reg_auxD_zero2 J

/-- The amplitudes of the sum of two presentations with regular amplitudes are regular. -/
theorem Reg_auxD_P_add {J : Set ℝ} {P Q : Pres}
    (hP : ∀ l (s : Fin 2), (∀ t ∈ J, ContDiff ℝ (⊤ : ℕ∞) (P.g l s t)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun q : ℝ × ℝ^2 ↦
        iteratedPartialDeriv w (P.g l s q.1) q.2) (J ×ˢ univ))
    (hQ : ∀ l (s : Fin 2), (∀ t ∈ J, ContDiff ℝ (⊤ : ℕ∞) (Q.g l s t)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun q : ℝ × ℝ^2 ↦
        iteratedPartialDeriv w (Q.g l s q.1) q.2) (J ×ˢ univ)) :
    ∀ l (s : Fin 2), (∀ t ∈ J, ContDiff ℝ (⊤ : ℕ∞) ((Pres.add P Q).g l s t)) ∧
      ∀ w : List (Fin 2), ContinuousOn
        (fun q : ℝ × ℝ^2 ↦ iteratedPartialDeriv w ((Pres.add P Q).g l s q.1) q.2) (J ×ˢ univ) :=
  fun l s ↦ Reg_auxD_add (Reg_auxD_P_coef hP l s) (Reg_auxD_P_coef hQ l s)

/-- The amplitudes of the negation of a presentation with regular amplitudes are regular. -/
theorem Reg_auxD_P_neg {J : Set ℝ} {P : Pres}
    (hP : ∀ l (s : Fin 2), (∀ t ∈ J, ContDiff ℝ (⊤ : ℕ∞) (P.g l s t)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun q : ℝ × ℝ^2 ↦
        iteratedPartialDeriv w (P.g l s q.1) q.2) (J ×ˢ univ)) :
    ∀ l (s : Fin 2), (∀ t ∈ J, ContDiff ℝ (⊤ : ℕ∞) ((Pres.neg P).g l s t)) ∧
      ∀ w : List (Fin 2), ContinuousOn
        (fun q : ℝ × ℝ^2 ↦ iteratedPartialDeriv w ((Pres.neg P).g l s q.1) q.2) (J ×ˢ univ) :=
  fun l s ↦ Reg_auxD_neg (hP l s)

/-- Multiplying a presentation with regular amplitudes by a regular family gives regular
amplitudes. -/
theorem Reg_auxD_P_smulFun {J : Set ℝ} {P : Pres} {a : ℝ → ℝ^2 → ℝ}
    (ha : (∀ t ∈ J, ContDiff ℝ (⊤ : ℕ∞) (a t)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun q : ℝ × ℝ^2 ↦
        iteratedPartialDeriv w (a q.1) q.2) (J ×ˢ univ))
    (hP : ∀ l (s : Fin 2), (∀ t ∈ J, ContDiff ℝ (⊤ : ℕ∞) (P.g l s t)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun q : ℝ × ℝ^2 ↦
        iteratedPartialDeriv w (P.g l s q.1) q.2) (J ×ˢ univ)) :
    ∀ l (s : Fin 2), (∀ t ∈ J, ContDiff ℝ (⊤ : ℕ∞) ((Pres.smulFun a P).g l s t)) ∧
      ∀ w : List (Fin 2), ContinuousOn
        (fun q : ℝ × ℝ^2 ↦ iteratedPartialDeriv w ((Pres.smulFun a P).g l s q.1) q.2) (J ×ˢ univ) :=
  fun l s ↦ Reg_auxD_mul ha (hP l s)

/-- Removing band zero from a presentation keeps its amplitudes regular. -/
theorem Reg_auxD_P_Ppos {J : Set ℝ} {P : Pres}
    (hP : ∀ l (s : Fin 2), (∀ t ∈ J, ContDiff ℝ (⊤ : ℕ∞) (P.g l s t)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun q : ℝ × ℝ^2 ↦
        iteratedPartialDeriv w (P.g l s q.1) q.2) (J ×ˢ univ)) :
    ∀ l (s : Fin 2), (∀ t ∈ J, ContDiff ℝ (⊤ : ℕ∞) ((Pres.Ppos P).g l s t)) ∧
      ∀ w : List (Fin 2), ContinuousOn
        (fun q : ℝ × ℝ^2 ↦ iteratedPartialDeriv w ((Pres.Ppos P).g l s q.1) q.2) (J ×ˢ univ) := by
  intro l s
  by_cases hl : l = 0
  · have e : (Pres.Ppos P).g l s = fun _ _ ↦ 0 := by funext t x; simp [Pres.Ppos, hl]
    rw [e]; exact Reg_auxD_zero2 J
  · have e : (Pres.Ppos P).g l s = P.g l s := by funext t x; simp [Pres.Ppos, hl]
    rw [e]; exact hP l s

/-- The product of two presentations with regular amplitudes has regular amplitudes. -/
private theorem Reg_auxD_P_mul {J : Set ℝ} {P Q : Pres}
    (hP : ∀ l (s : Fin 2), (∀ t ∈ J, ContDiff ℝ (⊤ : ℕ∞) (P.g l s t)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun q : ℝ × ℝ^2 ↦
        iteratedPartialDeriv w (P.g l s q.1) q.2) (J ×ˢ univ))
    (hQ : ∀ l (s : Fin 2), (∀ t ∈ J, ContDiff ℝ (⊤ : ℕ∞) (Q.g l s t)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun q : ℝ × ℝ^2 ↦
        iteratedPartialDeriv w (Q.g l s q.1) q.2) (J ×ˢ univ)) :
    ∀ l (s : Fin 2), (∀ t ∈ J, ContDiff ℝ (⊤ : ℕ∞) ((Pres.mul P Q).g l s t)) ∧
      ∀ w : List (Fin 2), ContinuousOn
        (fun q : ℝ × ℝ^2 ↦ iteratedPartialDeriv w ((Pres.mul P Q).g l s q.1) q.2) (J ×ˢ univ) := by
  intro l s
  dsimp only [Pres.mul]
  exact Reg_auxD_sum (Finset.range (P.L + 1)) fun l₁ _ ↦
      Reg_auxD_sum (Finset.range (Q.L + 1)) fun l₂ _ ↦
    Reg_auxD_ite2 (s = 0)
      (Reg_auxD_add
        (Reg_auxD_ite (l₁ + l₂ = l) (Reg_auxD_divc 2
          (Reg_auxD_add (Reg_auxD_mul (hP l₁ 0) (hQ l₂ 1)) (Reg_auxD_mul (hP l₁ 1) (hQ l₂ 0)))))
        (Reg_auxD_ite (((l₁ : ℤ) - l₂).natAbs = l)
          (Reg_auxD_divc 2 (Reg_auxD_smul (c := fun _ ↦ (((l₁ : ℤ) - l₂).sign : ℝ))
          continuousOn_const
          (Reg_auxD_sub (Reg_auxD_mul (hP l₁ 0) (hQ l₂ 1)) (Reg_auxD_mul (hP l₁ 1) (hQ l₂ 0)))))))
      (Reg_auxD_add
        (Reg_auxD_ite (l₁ + l₂ = l) (Reg_auxD_divc 2
          (Reg_auxD_sub (Reg_auxD_mul (hP l₁ 1) (hQ l₂ 1)) (Reg_auxD_mul (hP l₁ 0) (hQ l₂ 0)))))
        (Reg_auxD_ite (((l₁ : ℤ) - l₂).natAbs = l) (Reg_auxD_divc 2
          (Reg_auxD_add (Reg_auxD_mul (hP l₁ 1) (hQ l₂ 1)) (Reg_auxD_mul (hP l₁ 0) (hQ l₂ 0))))))

/-- The dot product of two vectors of presentations with regular amplitudes has regular
amplitudes. -/
theorem Reg_auxD_P_dot {J : Set ℝ} {U V : Fin 2 → Pres}
    (hU : ∀ q l (s : Fin 2), (∀ t ∈ J, ContDiff ℝ (⊤ : ℕ∞) ((U q).g l s t)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun q' : ℝ × ℝ^2 ↦
        iteratedPartialDeriv w ((U q).g l s q'.1) q'.2) (J ×ˢ univ))
    (hV : ∀ q l (s : Fin 2), (∀ t ∈ J, ContDiff ℝ (⊤ : ℕ∞) ((V q).g l s t)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun q' : ℝ × ℝ^2 ↦
        iteratedPartialDeriv w ((V q).g l s q'.1) q'.2) (J ×ˢ univ)) :
    ∀ l (s : Fin 2), (∀ t ∈ J, ContDiff ℝ (⊤ : ℕ∞) ((Pres.dot U V).g l s t)) ∧
      ∀ w : List (Fin 2), ContinuousOn
        (fun q : ℝ × ℝ^2 ↦ iteratedPartialDeriv w ((Pres.dot U V).g l s q.1) q.2) (J ×ˢ univ) :=
  Reg_auxD_P_add (Reg_auxD_P_mul (hU 0) (hV 0)) (Reg_auxD_P_mul (hU 1) (hV 1))

/-- Bounds on each iterated partial, uniform over `s ∈ S'`, give one bound for all words of length
at most `m`. -/
private theorem Reg_auxD_unifBound (S' : Set ℝ) (H : ℝ → ℝ^2 → ℝ)
    (hbd : ∀ w : List (Fin 2), ∃ M : ℝ, ∀ s ∈ S', ∀ x, |iteratedPartialDeriv w (H s) x| ≤ M)
    (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ S', ∀ w : List (Fin 2), w.length ≤ m →
    ∀ x, |iteratedPartialDeriv w (H s) x| ≤ M := by
  classical
  choose M hM using hbd
  have hfin := List.finite_length_le (Fin 2) m
  refine ⟨∑ w ∈ hfin.toFinset, |M w|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  intro s hs w hw x
  have hmem : w ∈ hfin.toFinset := by simpa using hw
  calc |iteratedPartialDeriv w (H s) x| ≤ M w := hM w s hs x
    _ ≤ |M w| := le_abs_self _
    _ ≤ ∑ w ∈ hfin.toFinset, |M w| :=
        Finset.single_le_sum (f := fun w ↦ |M w|) (fun _ _ ↦ abs_nonneg _) hmem

/-- A regular family on `[a, b]` whose members are supported in one closed ball has each iterated
partial bounded uniformly in `s` and `x`. -/
theorem Reg_auxD_bound_of_supp {a b R : ℝ} {H : ℝ → ℝ^2 → ℝ}
    (hH : (∀ s ∈ Icc a b, ContDiff ℝ (⊤ : ℕ∞) (H s)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun q : ℝ × ℝ^2 ↦ iteratedPartialDeriv w (H q.1) q.2)
        (Icc a b ×ˢ univ))
    (hsupp : ∀ s ∈ Icc a b, tsupport (H s) ⊆ Metric.closedBall (0 : ℝ^2) R) :
    ∀ w : List (Fin 2), ∃ M : ℝ, ∀ s ∈ Icc a b, ∀ x, |iteratedPartialDeriv w (H s) x| ≤ M := by
  intro w
  have hK : IsCompact (Icc a b ×ˢ Metric.closedBall (0 : ℝ^2) R) :=
    isCompact_Icc.prod (isCompact_closedBall 0 R)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    ((hH.2 w).mono (prod_mono Subset.rfl (subset_univ _)))
  refine ⟨max M 0, fun s hs x ↦ ?_⟩
  by_cases hx : x ∈ Metric.closedBall (0 : ℝ^2) R
  · have h := hM (s, x) (mk_mem_prod hs hx)
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  · have h0 : iteratedPartialDeriv w (H s) x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
      hx ((tsupport_iteratedPartialDeriv_subset w _).trans (hsupp s hs) h)
    rw [h0, abs_zero]; exact le_max_right _ _

/-- The derivative of `x ↦ ∫_a^c' H s x ds` at `x₀` is the integral of the derivatives, for a
regular family `H` on `[a, b]` with bounded partials. -/
private theorem Reg_auxD_int_step (a b : ℝ) {H : ℝ → ℝ^2 → ℝ}
    (hH : (∀ s ∈ Icc a b, ContDiff ℝ (⊤ : ℕ∞) (H s)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun q : ℝ × ℝ^2 ↦ iteratedPartialDeriv w (H q.1) q.2)
        (Icc a b ×ˢ univ))
    (hbd : ∀ w : List (Fin 2), ∃ M : ℝ, ∀ s ∈ Icc a b, ∀ x, |iteratedPartialDeriv w (H s) x| ≤ M)
    {c' : ℝ} (hc : c' ∈ Icc a b) (x₀ : ℝ^2) :
    HasFDerivAt (fun x ↦ ∫ s in a..c', H s x) (∫ s in a..c', fderiv ℝ (H s) x₀) x₀ ∧
    IntervalIntegrable (fun s ↦ fderiv ℝ (H s) x₀) volume a c' := by
  obtain ⟨M, hM0, hM⟩ := Reg_auxD_unifBound (Icc a b) H hbd 1
  exact L3_20_calc_DUI_aux_step 1 a b c' hc.1 hc.2 H M hM0
    (fun s hs ↦ (hH.1 s hs).of_le (by exact_mod_cast le_top))
    (fun s hs w hw x ↦ hM s hs w hw x) (fun w _ ↦ hH.2 w) [] (by simp) x₀

/-- For a regular family `H` on `[a, b]` with bounded partials, `x ↦ ∫_a^c' H s x ds` is `C^n` for
every `n`. -/
theorem Reg_auxD_int_smooth (a b : ℝ) : ∀ (n : ℕ) (H : ℝ → ℝ^2 → ℝ),
    ((∀ s ∈ Icc a b, ContDiff ℝ (⊤ : ℕ∞) (H s)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun q : ℝ × ℝ^2 ↦ iteratedPartialDeriv w (H q.1) q.2)
        (Icc a b ×ˢ univ)) →
    (∀ w : List (Fin 2), ∃ M : ℝ, ∀ s ∈ Icc a b, ∀ x, |iteratedPartialDeriv w (H s) x| ≤ M) →
    ∀ c' ∈ Icc a b, ContDiff ℝ n (fun x ↦ ∫ s in a..c', H s x) := by
  intro n
  induction n with
  | zero =>
      intro H hH hbd c' hc
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x ↦
        (Reg_auxD_int_step a b hH hbd hc x).1.continuousAt)
  | succ n ih =>
      intro H hH hbd c' hc
      have hdiff : ∀ x, HasFDerivAt (fun x ↦ ∫ s in a..c', H s x)
          (∫ s in a..c', fderiv ℝ (H s) x) x :=
        fun x ↦ (Reg_auxD_int_step a b hH hbd hc x).1
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
        contDiff_succ_iff_fderiv_apply]
      refine ⟨fun x ↦ (hdiff x).differentiableAt, fun h ↦
          absurd h (WithTop.natCast_ne_top n), fun y ↦ ?_⟩
      have hH' : (∀ s ∈ Icc a b, ContDiff ℝ (⊤ : ℕ∞)
            ((fun s x ↦ y 0 * ∂[0] (H s) x + y 1 * ∂[1] (H s) x) s)) ∧
          ∀ w : List (Fin 2), ContinuousOn (fun q : ℝ × ℝ^2 ↦ iteratedPartialDeriv w
            ((fun s x ↦ y 0 * ∂[0] (H s) x + y 1 * ∂[1] (H s) x) q.1) q.2)
            (Icc a b ×ˢ univ) :=
        Reg_auxD_add (Reg_auxD_smul continuousOn_const (Reg_auxD_pderiv 0 hH))
          (Reg_auxD_smul continuousOn_const (Reg_auxD_pderiv 1 hH))
      have hbd' : ∀ w : List (Fin 2), ∃ M : ℝ, ∀ s ∈ Icc a b, ∀ x,
          |iteratedPartialDeriv w (fun x ↦ y 0 * ∂[0] (H s) x + y 1 * ∂[1] (H s) x) x| ≤ M := by
        intro w
        obtain ⟨M0, hM0⟩ := hbd (w ++ [0])
        obtain ⟨M1, hM1⟩ := hbd (w ++ [1])
        refine ⟨|y 0| * |M0| + |y 1| * |M1|, fun s hs x ↦ ?_⟩
        have h0 : ContDiff ℝ w.length (fun x ↦ y 0 * ∂[0] (H s) x) :=
          contDiff_const.mul ((contDiff_top_iteratedPartialDeriv (hH.1 s hs) [0]).of_le
            (by exact_mod_cast le_top))
        have h1 : ContDiff ℝ w.length (fun x ↦ y 1 * ∂[1] (H s) x) :=
          contDiff_const.mul ((contDiff_top_iteratedPartialDeriv (hH.1 s hs) [1]).of_le
            (by exact_mod_cast le_top))
        have e : iteratedPartialDeriv w (fun x ↦ y 0 * ∂[0] (H s) x + y 1 * ∂[1] (H s) x) x =
            y 0 * iteratedPartialDeriv (w ++ [0]) (H s) x +
              y 1 * iteratedPartialDeriv (w ++ [1]) (H s) x := by
          rw [iterPartial_add h0 h1 w le_rfl]
          simp only [iterPartial_const_mul, iterPartial_append, iteratedPartialDeriv_word]
        rw [e]
        calc |y 0 * iteratedPartialDeriv (w ++ [0]) (H s) x +
              y 1 * iteratedPartialDeriv (w ++ [1]) (H s) x|
            ≤ |y 0| * |iteratedPartialDeriv (w ++ [0]) (H s) x| +
              |y 1| * |iteratedPartialDeriv (w ++ [1]) (H s) x| := by
              refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
          _ ≤ |y 0| * |M0| + |y 1| * |M1| :=
              add_le_add (mul_le_mul_of_nonneg_left
                ((hM0 s hs x).trans (le_abs_self _)) (abs_nonneg _))
                (mul_le_mul_of_nonneg_left ((hM1 s hs x).trans (le_abs_self _)) (abs_nonneg _))
      have key := ih _ hH' hbd' c' hc
      have e : (fun x ↦ fderiv ℝ (fun x ↦ ∫ s in a..c', H s x) x y) =
          fun x ↦ ∫ s in a..c', y 0 * ∂[0] (H s) x + y 1 * ∂[1] (H s) x := by
        funext x
        rw [(hdiff x).fderiv, ContinuousLinearMap.intervalIntegral_apply
            (Reg_auxD_int_step a b hH hbd hc x).2]
        exact intervalIntegral.integral_congr fun s _ ↦ fderiv_apply_eq_auxTR (H s) x y
      rw [e]; exact key

/-- For a regular family `H` on `[a, b]` with bounded partials, iterated partials commute with the
time integral `∫_a^c'`. -/
theorem Reg_auxD_int_iter (a b : ℝ) {H : ℝ → ℝ^2 → ℝ}
    (hH : (∀ s ∈ Icc a b, ContDiff ℝ (⊤ : ℕ∞) (H s)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun q : ℝ × ℝ^2 ↦ iteratedPartialDeriv w (H q.1) q.2)
        (Icc a b ×ˢ univ))
    (hbd : ∀ w : List (Fin 2), ∃ M : ℝ, ∀ s ∈ Icc a b, ∀ x, |iteratedPartialDeriv w (H s) x| ≤ M)
    {c' : ℝ} (hc : c' ∈ Icc a b) (w : List (Fin 2)) :
    iteratedPartialDeriv w (fun x ↦ ∫ s in a..c', H s x) = fun x ↦
      ∫ s in a..c', iteratedPartialDeriv w (H s) x := by
  obtain ⟨M, hM0, hM⟩ := Reg_auxD_unifBound (Icc a b) H hbd w.length
  exact iteratedPartialDeriv_intervalIntegral w.length a b c' hc.1 hc.2 H M hM0
    (fun s hs ↦ (hH.1 s hs).of_le (by exact_mod_cast le_top))
    (fun s hs w' hw' x ↦ hM s hs w' hw' x) (fun w' _ ↦ hH.2 w') w le_rfl

/-- A family equal at each parameter of `A` to a regular family is regular. -/
theorem Reg_auxD_congr {α : Type*} [TopologicalSpace α] {A : Set α} {F G : α → ℝ^2 → ℝ}
    (hFG : ∀ a ∈ A, F a = G a)
    (hG : (∀ a ∈ A, ContDiff ℝ (⊤ : ℕ∞) (G a)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun q : α × ℝ^2 ↦
        iteratedPartialDeriv w (G q.1) q.2) (A ×ˢ univ)) :
    (∀ a ∈ A, ContDiff ℝ (⊤ : ℕ∞) (F a)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun q : α × ℝ^2 ↦
        iteratedPartialDeriv w (F q.1) q.2) (A ×ˢ univ) :=
  ⟨fun a ha ↦ by rw [hFG a ha]; exact hG.1 a ha, fun w ↦ (hG.2 w).congr fun q hq ↦ by grind⟩

/-- Bounds `r` and `s` on the `C^j` norms of two smooth functions give the bound `r + s` for their
sum. -/
theorem cnorm_add_le_ofReal {j : ℕ} {f g : ℝ^2 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h1 : cnorm j f ≤ ENNReal.ofReal r) (h2 : cnorm j g ≤ ENNReal.ofReal s) :
    cnorm j (fun x ↦ f x + g x) ≤ ENNReal.ofReal (r + s) := by
  refine cnorm_le_of_forall_le fun w hw x ↦ ?_
  rw [iterPartial_add (hf.of_le (by exact_mod_cast le_top))
      (hg.of_le (by exact_mod_cast le_top)) w hw]
  exact (abs_add_le _ _).trans (add_le_add (abs_iterPartial_le_of_cnorm_le hr h1 w hw x)
    (abs_iterPartial_le_of_cnorm_le hs h2 w hw x))

/-- A band coefficient `coef` is either the amplitude itself or the zero function. -/
theorem coef_eq_g_or_eq_zero (P : Pres) (l : ℕ) (s : Fin 2) (t : ℝ) :
    P.coef l s t = P.g l s t ∨ P.coef l s t = fun _ ↦ 0 := by
  by_cases h : l ≤ P.L
  · left; funext x; simp [Pres.coef, h]
  · right; funext x; simp [Pres.coef, h]

/-- The `C^m` norm of a band coefficient is at most that of the amplitude, and the coefficient is
`C^m` when the amplitude is. -/
theorem cnorm_coef_le (P : Pres) (l : ℕ) (s : Fin 2) (t : ℝ) (m : ℕ) :
    cnorm m (P.coef l s t) ≤ cnorm m (P.g l s t) ∧
      (ContDiff ℝ m (P.g l s t) → ContDiff ℝ m (P.coef l s t)) := by
  rcases coef_eq_g_or_eq_zero P l s t with h | h <;> rw [h]
  · exact ⟨le_rfl, id⟩
  · exact ⟨by rw [cnorm_zero]; exact zero_le, fun _ ↦ contDiff_const⟩

end BoussinesqBlowup.Analysis
