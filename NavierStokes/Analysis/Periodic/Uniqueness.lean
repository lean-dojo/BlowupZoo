/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import Mathlib.Analysis.Calculus.TangentCone.Prod
import NavierStokes.Analysis.Periodic.Integration
import Mathlib.Analysis.InnerProductSpace.Calculus
import PDE.Analysis.Calculus.SpaceTime.TimeFirst
import PDE.Analysis.Evolution.Time.GronwallInterior
import PDE.FDeriv.Calculus
import PDE.FDeriv.Laplacian.Regularity
import CAS.CEGA

/-!
# Classical uniqueness for periodic Navier–Stokes fields

Two smooth, periodic, divergence-free solutions with the same force and the same data at
time `a` agree on `[a, b]` (`classical_uniqueness_on_Icc`). The proof is the energy method
behind Corollary 10.6: the difference `w = u - v` satisfies
`E'(t) = -2 ∫|∇w|² - 2 ∫ w · (∇u) w` over the unit cube (`energy_balance`), since the
transport and pressure terms integrate to zero by periodic integration by parts. Bounding
`∇u` on the cube gives `E' ≤ 2B E`, and Gronwall's inequality from `E(a) = 0` forces
`E ≡ 0`. Gronwall's inequality and the coordinate derivative facts come from LeanPDE.

## Main definitions

* `energy`: the cube energy of the difference of two fields.

## Main results

* `energy_balance`: the energy identity for the difference of two solutions.
* `classical_uniqueness_on_Icc`: periodic classical uniqueness on `[a, b]`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Corollary 10.6, last paragraph: the energy estimate for the difference and Gronwall.
-/

noncomputable section

open Set Filter
open scoped Topology BigOperators ContDiff InnerProductSpace

namespace NavierStokes.PeriodicUniqueness

open ProblemStatement
open PDE (contDiff_top_partialDeriv fderiv_apply_eq_sum_smul_partialDeriv)

/-- The time slab `[a, b] × ℝ³`. -/
abbrev slab (a b : ℝ) : Set SpaceTime := Icc a b ×ˢ univ

/-- The spatial derivative of a difference is the difference of spatial derivatives. -/
private theorem spatialDerivative_sub {u v : VelocityField} {t : ℝ}
    (hu : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ u (t, x)))
    (hv : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ v (t, x))) (x : ℝ^3) :
    spatialDerivative (u - v) t x = spatialDerivative u t x - spatialDerivative v t x :=
  fderiv_fun_sub (hu.differentiable (by simp) x)
    (hv.differentiable (by simp) x)

/-- The spatial divergence of a difference is the difference of divergences. -/
theorem spatialDivergence_sub {u v : VelocityField} {t : ℝ}
    (hu : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ u (t, x)))
    (hv : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ v (t, x))) (x : ℝ^3) :
    spatialDivergence (u - v) t x = spatialDivergence u t x - spatialDivergence v t x := by
  simp only [spatialDivergence, spatialDerivative_sub hu hv,
    _root_.sub_apply, PiLp.sub_apply, Finset.sum_sub_distrib]

/-- The difference of advection terms: `(u·∇)u - (v·∇)v = (∇u)(u - v) + (∇(u - v)) v`. -/
theorem advection_difference {u v : VelocityField} {t : ℝ}
    (hu : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ u (t, x)))
    (hv : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ v (t, x))) (x : ℝ^3) :
    advection u t x - advection v t x =
      spatialDerivative u t x ((u - v) (t, x)) +
        spatialDerivative (u - v) t x (v (t, x)) := by
  simp only [advection, spatialDerivative_sub hu hv, Pi.sub_apply,
    map_sub, _root_.sub_apply]
  abel

/-- The difference `w = u - v` of two solutions satisfies
`∂ₜw = Δw - (∇u) w - (∇w) v - ∇(p - q)`. -/
theorem difference_equation {u v : VelocityField} {p q : PressureField} {t : ℝ} {x : ℝ^3}
    (hu : ContDiff ℝ ∞ (fun y : ℝ^3 ↦ u (t, y)))
    (hv : ContDiff ℝ ∞ (fun y : ℝ^3 ↦ v (t, y)))
    (hp : ContDiff ℝ ∞ (fun y : ℝ^3 ↦ p (t, y)))
    (hq : ContDiff ℝ ∞ (fun y : ℝ^3 ↦ q (t, y)))
    (htu : DifferentiableAt ℝ (fun s : ℝ ↦ u (s, x)) t)
    (htv : DifferentiableAt ℝ (fun s : ℝ ↦ v (s, x)) t)
    (hNS : navierStokesResidual u p t x = navierStokesResidual v q t x) :
    temporalDerivative (u - v) t x = spatialLaplacian (u - v) t x -
      spatialDerivative u t x ((u - v) (t, x)) -
      spatialDerivative (u - v) t x (v (t, x)) - pressureGradient (p - q) t x := by
  have hL : spatialLaplacian (u - v) t x =
      spatialLaplacian u t x - spatialLaplacian v t x := by
    have hu2 : ContDiffAt ℝ 2 (fun y : ℝ^3 ↦ u (t, y)) x := hu.contDiffAt.of_le (by simp)
    have hv2 : ContDiffAt ℝ 2 (fun y : ℝ^3 ↦ v (t, y)) x := hv.contDiffAt.of_le (by simp)
    change PDE.laplacian (fun y ↦ u (t, y) - v (t, y)) x =
      PDE.laplacian (fun y ↦ u (t, y)) x - PDE.laplacian (fun y ↦ v (t, y)) x
    rw [(hu2.sub hv2).coordinate_laplacian_eq_laplacian, hu2.coordinate_laplacian_eq_laplacian,
      hv2.coordinate_laplacian_eq_laplacian]
    exact hu2.laplacian_sub hv2
  have hP : pressureGradient (p - q) t x =
      pressureGradient p t x - pressureGradient q t x := by
    unfold pressureGradient
    have hderiv := fderiv_fun_sub (hp.differentiable (by simp) x)
      (hq.differentiable (by simp) x)
    simp only [Pi.sub_apply, hderiv, _root_.sub_apply, sub_smul,
      Finset.sum_sub_distrib]
  have hT : temporalDerivative (u - v) t x =
      temporalDerivative u t x - temporalDerivative v t x := by
    unfold temporalDerivative
    rw [show (fun s ↦ (u - v) (s, x)) = (fun s ↦ u (s, x) - v (s, x)) from rfl,
      fderiv_fun_sub htu htv]
    rfl
  have ha := advection_difference hu hv x
  rw [hT, hL, hP]
  unfold navierStokesResidual at hNS
  have heq := sub_eq_zero.mpr hNS
  rw [show temporalDerivative u t x + advection u t x - spatialLaplacian u t x +
      pressureGradient p t x -
      (temporalDerivative v t x + advection v t x - spatialLaplacian v t x +
        pressureGradient q t x) =
      temporalDerivative u t x - temporalDerivative v t x +
        (advection u t x - advection v t x) -
        (spatialLaplacian u t x - spatialLaplacian v t x) +
        (pressureGradient p t x - pressureGradient q t x) by abel, ha] at heq
  apply sub_eq_zero.mp
  convert! heq using 1
  abel

/-- The only indefinite energy term is controlled by the operator norm of
the first velocity gradient. -/
theorem nonlinear_energy_bound (A : ℝ^3 →L[ℝ] ℝ^3) (w : ℝ^3) {B : ℝ}
    (hB : ‖A‖ ≤ B) : -⟪w, A w⟫_ℝ ≤ B * ‖w‖ ^ 2 := by
  calc
    -⟪w, A w⟫_ℝ ≤ |⟪w, A w⟫_ℝ| := neg_le_abs _
    _ ≤ ‖w‖ * ‖A w‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖w‖ * (‖A‖ * ‖w‖) := mul_le_mul_of_nonneg_left (A.le_opNorm w) (norm_nonneg w)
    _ ≤ ‖w‖ * (B * ‖w‖) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hB (norm_nonneg w)) (norm_nonneg w)
    _ = B * ‖w‖ ^ 2 := by ring

/-- The ordinary spatial derivative at a time endpoint is the restriction
of the joint within-derivative to spatial directions. -/
theorem spatialDerivative_eq_within_comp {a b t : ℝ} {u : VelocityField}
    (hu : ContDiffOn ℝ ∞ u (slab a b)) (ht : t ∈ Icc a b) (x : ℝ^3) :
    spatialDerivative u t x =
      (fderivWithin ℝ u (slab a b) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ^3) :=
  ((hu.differentiableOn (by simp) (t, x) ⟨ht, mem_univ x⟩).hasFDerivAt_prodMk_right isOpen_univ
    ⟨ht, mem_univ x⟩).fderiv

/-- A field smooth on a slab has a bounded spatial gradient on `[a, b] × K` for compact `K`. -/
theorem exists_gradient_bound {a b : ℝ} (hab : a < b) {u : VelocityField}
    (hu : ContDiffOn ℝ ∞ u (slab a b)) {K : Set ℝ^3} (hK : IsCompact K) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Icc a b, ∀ x ∈ K, ‖spatialDerivative u t x‖ ≤ B := by
  have hs : UniqueDiffOn ℝ (slab a b) := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have hD := (hu.fderivWithin hs (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).continuousOn
  have hDK : ContinuousOn (fderivWithin ℝ u (slab a b)) (Icc a b ×ˢ K) :=
    hD.mono (fun z hz ↦ ⟨hz.1, mem_univ z.2⟩)
  obtain ⟨B, hBpos, hB⟩ :=
    ((isCompact_Icc.prod hK).image_of_continuousOn hDK).isBounded.exists_pos_norm_le
  refine ⟨B, hBpos, ?_⟩
  intro t ht x hx
  apply ContinuousLinearMap.opNorm_le_bound _ hBpos.le
  intro w
  rw [spatialDerivative_eq_within_comp hu ht x, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply]
  calc
    ‖(fderivWithin ℝ u (slab a b) (t, x)) (0, w)‖ ≤
        ‖fderivWithin ℝ u (slab a b) (t, x)‖ * ‖((0 : ℝ), w)‖ :=
      (fderivWithin ℝ u (slab a b) (t, x)).le_opNorm _
    _ ≤ B * ‖((0 : ℝ), w)‖ := mul_le_mul_of_nonneg_right
      (hB _ ⟨(t, x), ⟨ht, hx⟩, rfl⟩) (norm_nonneg _)
    _ = B * ‖w‖ := by simp

/-- Reconstruction in the standard Euclidean coordinate basis. -/
theorem sum_coordinates (x : ℝ^3) :
    (∑ i : Fin 3, x i • coordinateVector i) = x := by
  apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
  ext j
  change (EuclideanSpace.proj j) (∑ i : Fin 3, x i • coordinateVector i) = x j
  simp only [map_sum, map_smul]
  simp [coordinateVector]

/-- Each point has a representative in the unit cube with the same value under every
function having the three unit coordinate periods. -/
theorem exists_cube_representative {W : Type*} {f : ℝ^3 → W}
    (hf : ∀ i : Fin 3, Function.Periodic f (coordinateVector i)) (x : ℝ^3) :
    ∃ y : ℝ^3, (∀ i : Fin 3, y i ∈ Icc (0 : ℝ) 1) ∧ f y = f x := by
  let y : ℝ^3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun i ↦ Int.fract (x i))
  have hy : ∀ i : Fin 3, y i ∈ Icc (0 : ℝ) 1 := fun i ↦
    ⟨Int.fract_nonneg (x i), (Int.fract_lt_one (x i)).le⟩
  refine ⟨y, hy, ?_⟩
  have hxy : x = y + ∑ i : Fin 3, (⌊x i⌋ : ℤ) • coordinateVector i := by
    apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
    ext j
    change x j = (EuclideanSpace.proj j) (y + ∑ i : Fin 3, (⌊x i⌋ : ℤ) • coordinateVector i)
    simp only [map_add, map_sum, map_zsmul]
    simp [y, coordinateVector, Int.fract_add_floor]
  have hsum (s : Finset (Fin 3)) :
      Function.Periodic f (∑ i ∈ s, (⌊x i⌋ : ℤ) • coordinateVector i) := by
    induction s using Finset.induction_on with
    | empty => simp [Function.Periodic]
    | @insert i s his ih =>
      simpa only [Finset.sum_insert his] using ((hf i).zsmul ⌊x i⌋).add_period ih
  have hp : Function.Periodic f (∑ i : Fin 3, (⌊x i⌋ : ℤ) • coordinateVector i) := by grind
  rw [hxy]
  exact (hp y).symm

/-- Each component of a smooth vector field is smooth. -/
theorem component_contDiff {f : ℝ^3 → ℝ^3} (hf : ContDiff ℝ ∞ f) (j : Fin 3) :
    ContDiff ℝ ∞ (fun x ↦ f x j) :=
  (EuclideanSpace.proj j : ℝ^3 →L[ℝ] ℝ).contDiff.comp hf

/-- The derivative of a component is the component of the derivative. -/
theorem fderiv_component {f : ℝ^3 → ℝ^3} (hf : ContDiff ℝ ∞ f)
    (j : Fin 3) (x v : ℝ^3) :
    fderiv ℝ (fun y ↦ f y j) x v = fderiv ℝ f x v j := by
  have h := ((EuclideanSpace.proj j : ℝ^3 →L[ℝ] ℝ).hasFDerivAt.comp x
    (hf.differentiable (by simp) x).hasFDerivAt).fderiv
  exact congrArg (fun A : ℝ^3 →L[ℝ] ℝ ↦ A v) h

/-- The derivative of `‖f‖²` in direction `v` is `2⟪f, Df v⟫`. -/
theorem fderiv_normsq {f : ℝ^3 → ℝ^3} (hf : ContDiff ℝ ∞ f) (x v : ℝ^3) :
    fderiv ℝ (fun y ↦ ‖f y‖ ^ 2) x v = 2 * ⟪f x, fderiv ℝ f x v⟫_ℝ := by
  rw [((hf.differentiable (by simp) x).hasFDerivAt.norm_sq).fderiv]
  simp

/-- The pressure gradient paired with a vector is the directional derivative of the
pressure. -/
theorem inner_pressureGradient (p : PressureField) (t : ℝ) (x w : ℝ^3) :
    ⟪w, pressureGradient p t x⟫_ℝ = fderiv ℝ (fun y ↦ p (t, y)) x w := by
  rw [fderiv_apply_eq_sum_smul_partialDeriv]
  simp only [pressureGradient, inner_sum, inner_smul_right, smul_eq_mul,
    partialDeriv_eq_fderiv_coordinateVector, coordinateVector,
    EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The time derivative of the pointwise energy density `‖u‖²` is `2⟪u, ∂ₜu⟫`. -/
theorem energy_density_derivative {u : VelocityField} {t : ℝ} {x : ℝ^3}
    (hu : DifferentiableAt ℝ (fun s ↦ u (s, x)) t) :
    HasDerivAt (fun s : ℝ ↦ ‖u (s, x)‖ ^ 2)
      (2 * ⟪u (t, x), temporalDerivative u t x⟫_ℝ) t :=
  hu.hasDerivAt.norm_sq

open PeriodicIntegration
open PDE (contDiff_top_partialDeriv fderiv_apply_eq_sum_smul_partialDeriv)

/-- Periodic integration by parts: the cube integral of `Df · v` vanishes when `v` is
divergence-free. -/
private theorem cubeIntegral_fderiv_apply_zero {f : ℝ^3 → ℝ} {v : ℝ^3 → ℝ^3}
    (hf : ContDiff ℝ ∞ f) (hv : ContDiff ℝ ∞ v)
    (hpf : UnitPeriods f) (hpv : UnitPeriods v)
    (hdiv : ∀ x, (∑ i : Fin 3, ∂[i] v x i) = 0) :
    cubeIntegral (fun x ↦ fderiv ℝ f x (v x)) = 0 := by
  have h : cubeIntegral (fun x ↦ fderiv ℝ f x (v x)) =
      -cubeIntegral (fun x ↦ f x * ∑ i : Fin 3, ∂[i] v x i) := by
    have hleft : (fun x ↦ fderiv ℝ f x (v x)) =
        (fun x ↦ ∑ i : Fin 3, v x i * ∂[i] f x) := by
      funext x
      exact fderiv_apply_eq_sum_smul_partialDeriv f x (v x)
    have hright : (fun x ↦ f x * ∑ i : Fin 3, ∂[i] v x i) =
        (fun x ↦ ∑ i : Fin 3, f x * ∂[i] v x i) := by
      funext x
      exact Finset.mul_sum _ _ _
    rw [hleft, hright, cubeIntegral_sum Finset.univ _ (fun i _ ↦
        (component_contDiff hv i).continuous.fun_mul (contDiff_top_partialDeriv hf).continuous),
      cubeIntegral_sum Finset.univ _ (fun i _ ↦
        hf.continuous.fun_mul (component_contDiff (contDiff_top_partialDeriv hv) i).continuous),
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have h := cubeIntegral_mul_partial ((component_contDiff hv i).of_le (by simp))
      (hf.of_le (by simp)) (fun x j ↦ congrArg (fun w : ℝ^3 ↦ w i) (hpv x j)) hpf i
    simpa only [partialDeriv_eq_fderiv_coordinateVector, fderiv_component hv] using h
  rw [h]
  simp only [hdiv, mul_zero, cubeIntegral_zero, neg_zero]

/-- Divergence-free transport has zero contribution to the energy. -/
private theorem cubeIntegral_transport_energy_zero {w v : ℝ^3 → ℝ^3}
    (hw : ContDiff ℝ ∞ w) (hv : ContDiff ℝ ∞ v)
    (hpw : UnitPeriods w) (hpv : UnitPeriods v)
    (hdiv : ∀ x, (∑ i : Fin 3, ∂[i] v x i) = 0) :
    cubeIntegral (fun x ↦ ⟪w x, fderiv ℝ w x (v x)⟫_ℝ) = 0 := by
  have h := cubeIntegral_fderiv_apply_zero (hw.norm_sq ℝ) hv
    (fun x i ↦ congrArg (fun w : ℝ^3 ↦ ‖w‖ ^ 2) (hpw x i)) hpv hdiv
  have hfun : (fun x ↦ fderiv ℝ (fun y ↦ ‖w y‖ ^ 2) x (v x)) =
      (fun x ↦ 2 * ⟪w x, fderiv ℝ w x (v x)⟫_ℝ) := by
    funext x
    exact fderiv_normsq hw x (v x)
  rw [hfun, cubeIntegral_const_mul] at h
  linarith

/-- Periodic integration by parts for the inner product of two fields. -/
private theorem cubeIntegral_inner_partial {f g : ℝ^3 → ℝ^3}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hpf : UnitPeriods f) (hpg : UnitPeriods g) (i : Fin 3) :
    cubeIntegral (fun x ↦ ⟪f x, ∂[i] g x⟫_ℝ) = -cubeIntegral (fun x ↦ ⟪∂[i] f x, g x⟫_ℝ) := by
  have hp : UnitPeriods (fun x ↦ ⟪f x, g x⟫_ℝ) := by
    intro x j
    change ⟪f (x + coordinateVector j), g (x + coordinateVector j)⟫_ℝ = _
    rw [hpf x j, hpg x j]
  have h := cubeIntegral_partial_eq_zero ((hf.inner ℝ hg).of_le (by simp)) hp i
  have hfun : (∂[i] (fun x ↦ ⟪f x, g x⟫_ℝ)) =
      (fun x ↦ ⟪f x, ∂[i] g x⟫_ℝ + ⟪∂[i] f x, g x⟫_ℝ) := by
    funext x
    exact fderiv_inner_apply ℝ (hf.differentiable (by simp) x) (hg.differentiable (by simp) x) _
  rw [hfun, cubeIntegral_add
    (hf.inner ℝ (contDiff_top_partialDeriv hg)).continuous
    ((contDiff_top_partialDeriv hf).inner ℝ hg).continuous] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The viscosity term is minus the integrated sum of squared
coordinate derivatives of the difference field. -/
private theorem cubeIntegral_laplacian_energy {w : VelocityField} {t : ℝ}
    (hw : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ w (t, x)))
    (hpw : UnitPeriods (fun x : ℝ^3 ↦ w (t, x))) :
    cubeIntegral (fun x ↦ ⟪w (t, x), spatialLaplacian w t x⟫_ℝ) =
      -(∑ i : Fin 3, cubeIntegral (fun x ↦ ‖∂[i] (fun y ↦ w (t, y)) x‖ ^ 2)) := by
  have hsum : cubeIntegral (fun x ↦ ⟪w (t, x), spatialLaplacian w t x⟫_ℝ) =
      ∑ i : Fin 3, cubeIntegral (fun x ↦
        ⟪w (t, x), ∂[i] ∂[i] (fun y ↦ w (t, y)) x⟫_ℝ) := by
    simp only [spatialLaplacian, inner_sum]
    exact cubeIntegral_sum Finset.univ _ (fun i _ ↦
      (hw.inner ℝ (contDiff_top_partialDeriv (contDiff_top_partialDeriv hw))).continuous)
  rw [hsum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [partialDeriv_eq_fderiv_coordinateVector]
  simpa only [partialDeriv_eq_fderiv_coordinateVector, real_inner_self_eq_norm_sq] using
    cubeIntegral_inner_partial hw (contDiff_top_partialDeriv hw) hpw
      (fun x j ↦ congrArg (fun A : ℝ^3 →L[ℝ] ℝ^3 ↦ A (coordinateVector i)) (by
        rw [← fderiv_comp_add_right (coordinateVector j)]
        exact congrArg (fun g : ℝ^3 → ℝ^3 ↦ fderiv ℝ g x) (funext fun y ↦ hpw y j))) i

/-- Pressure has zero energy contribution when the difference velocity
is divergence free. -/
private theorem cubeIntegral_pressure_energy_zero {w : VelocityField} {p : PressureField} {t : ℝ}
    (hw : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ w (t, x)))
    (hp : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ p (t, x)))
    (hpw : UnitPeriods (fun x : ℝ^3 ↦ w (t, x)))
    (hpp : UnitPeriods (fun x : ℝ^3 ↦ p (t, x)))
    (hdiv : ∀ x, spatialDivergence w t x = 0) :
    cubeIntegral (fun x ↦ ⟪w (t, x), pressureGradient p t x⟫_ℝ) = 0 := by
  have hfun : (fun x ↦ ⟪w (t, x), pressureGradient p t x⟫_ℝ) =
      (fun x ↦ fderiv ℝ (fun y ↦ p (t, y)) x (w (t, x))) := by
    funext x
    exact inner_pressureGradient p t x (w (t, x))
  rw [hfun]
  exact cubeIntegral_fderiv_apply_zero hp hw hpp hpw hdiv

/-- The Laplacian of a spatially smooth field is smooth. -/
theorem spatialLaplacian_contDiff {w : VelocityField} {t : ℝ}
    (hw : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ w (t, x))) :
    ContDiff ℝ ∞ (spatialLaplacian w t) :=
  hw.coordinate_laplacian (by simp)

/-- The gradient of a spatially smooth pressure is smooth. -/
theorem pressureGradient_contDiff {p : PressureField} {t : ℝ}
    (hp : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ p (t, x))) :
    ContDiff ℝ ∞ (pressureGradient p t) := by
  change ContDiff ℝ ∞ (fun x ↦ ∑ i : Fin 3,
    ∂[i] (fun y ↦ p (t, y)) x • coordinateVector i)
  exact ContDiff.sum fun i _ ↦ (contDiff_top_partialDeriv hp).smul contDiff_const

/-- The difference of unit-periodic functions is unit-periodic. -/
private theorem unitPeriods_sub {V : Type*} [Sub V] {f g : ℝ^3 → V}
    (hf : UnitPeriods f) (hg : UnitPeriods g) : UnitPeriods (f - g) := by
  intro x i
  change f (x + coordinateVector i) - g (x + coordinateVector i) = f x - g x
  rw [hf x i, hg x i]

/-- Squared `L²` distance, using the unit-cube Lebesgue integral. -/
noncomputable def energy (u v : VelocityField) (t : ℝ) : ℝ :=
  cubeIntegral (fun x ↦ ‖(u - v) (t, x)‖ ^ 2)

/-- The formal time derivative of `energy`, the cube integral of `2⟪w, ∂ₜw⟫` for `w = u - v`. -/
noncomputable def energyRate (u v : VelocityField) (t : ℝ) : ℝ :=
  cubeIntegral (fun x ↦ 2 * ⟪(u - v) (t, x), temporalDerivative (u - v) t x⟫_ℝ)

/-- The dissipation `∑ᵢ ∫ ‖∂ᵢw‖²` over the unit cube. -/
noncomputable def dissipation (w : VelocityField) (t : ℝ) : ℝ :=
  ∑ i : Fin 3, cubeIntegral (fun x ↦ ‖∂[i] (fun y ↦ w (t, y)) x‖ ^ 2)

/-- The stretching term `∫ ⟪w, (∇u) w⟫` over the unit cube. -/
noncomputable def coupling (u w : VelocityField) (t : ℝ) : ℝ :=
  cubeIntegral (fun x ↦ ⟪w (t, x), spatialDerivative u t x (w (t, x))⟫_ℝ)

/-- The energy balance `E' = -2 ∑ᵢ ∫ |∂ᵢw|² - 2 ∫ ⟪w, (∇u) w⟫` for `w = u - v`: the
pressure and transport terms integrate to zero over the cube. -/
theorem energy_balance {u v : VelocityField} {p q : PressureField} {t : ℝ}
    (hu : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ u (t, x)))
    (hv : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ v (t, x)))
    (hp : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ p (t, x)))
    (hq : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ q (t, x)))
    (hpu : UnitPeriods (fun x : ℝ^3 ↦ u (t, x)))
    (hpv : UnitPeriods (fun x : ℝ^3 ↦ v (t, x)))
    (hpp : UnitPeriods (fun x : ℝ^3 ↦ p (t, x)))
    (hpq : UnitPeriods (fun x : ℝ^3 ↦ q (t, x)))
    (hdu : ∀ x, spatialDivergence u t x = 0)
    (hdv : ∀ x, spatialDivergence v t x = 0)
    (htu : ∀ x, DifferentiableAt ℝ (fun s : ℝ ↦ u (s, x)) t)
    (htv : ∀ x, DifferentiableAt ℝ (fun s : ℝ ↦ v (s, x)) t)
    (hNS : ∀ x, navierStokesResidual u p t x = navierStokesResidual v q t x) :
    energyRate u v t = -2 * dissipation (u - v) t - 2 * coupling u (u - v) t := by
  have hw : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ (u - v) (t, x)) := hu.sub hv
  have hpw : UnitPeriods (fun x : ℝ^3 ↦ (u - v) (t, x)) := unitPeriods_sub hpu hpv
  have hdw : ∀ x, spatialDivergence (u - v) t x = 0 := by
    intro x
    rw [spatialDivergence_sub hu hv, hdu x, hdv x, sub_self]
  have hL := (hw.inner ℝ (spatialLaplacian_contDiff hw)).continuous
  have hN :=
    (hw.inner ℝ ((hu.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply hw)).continuous
  have hT :=
    (hw.inner ℝ ((hw.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply hv)).continuous
  have hP := (hw.inner ℝ (pressureGradient_contDiff (p := p - q) (t := t) (hp.sub hq))).continuous
  have hEq : (fun x ↦ ⟪(u - v) (t, x), temporalDerivative (u - v) t x⟫_ℝ) =
      (fun x ↦ ⟪(u - v) (t, x), spatialLaplacian (u - v) t x⟫_ℝ -
        ⟪(u - v) (t, x), spatialDerivative u t x ((u - v) (t, x))⟫_ℝ -
        ⟪(u - v) (t, x), spatialDerivative (u - v) t x (v (t, x))⟫_ℝ -
        ⟪(u - v) (t, x), pressureGradient (p - q) t x⟫_ℝ) := by
    funext x
    rw [difference_equation hu hv hp hq (htu x) (htv x) (hNS x)]
    simp only [inner_sub_right]
  unfold energyRate
  rw [cubeIntegral_const_mul, hEq]
  change 2 * cubeIntegral (fun x ↦
    ⟪(u - v) (t, x), spatialLaplacian (u - v) t x⟫_ℝ -
    ⟪(u - v) (t, x), fderiv ℝ (fun y ↦ u (t, y)) x ((u - v) (t, x))⟫_ℝ -
    ⟪(u - v) (t, x), fderiv ℝ (fun y ↦ (u - v) (t, y)) x (v (t, x))⟫_ℝ -
    ⟪(u - v) (t, x), pressureGradient (p - q) t x⟫_ℝ) = _
  rw [cubeIntegral_sub ((hL.fun_sub hN).fun_sub hT) hP, cubeIntegral_sub (hL.fun_sub hN) hT,
    cubeIntegral_sub hL hN, cubeIntegral_laplacian_energy hw hpw,
    cubeIntegral_transport_energy_zero hw hv hpw hpv hdv,
    cubeIntegral_pressure_energy_zero hw (hp.sub hq) hpw (unitPeriods_sub hpp hpq) hdw]
  simp only [sub_zero, dissipation, coupling, spatialDerivative]
  ring

/-- A bound `‖∇u‖ ≤ B` on the unit cube gives `-∫ ⟪w, (∇u) w⟫ ≤ B E`. -/
private theorem neg_coupling_le_energy {u v : VelocityField} {t B : ℝ}
    (hu : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ u (t, x)))
    (hv : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ v (t, x)))
    (hB : ∀ y ∈ cube, ‖spatialDerivative u t (toSpace y)‖ ≤ B) :
    -coupling u (u - v) t ≤ B * energy u v t := by
  have hw : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ (u - v) (t, x)) := hu.sub hv
  unfold coupling energy
  rw [← cubeIntegral_neg, ← cubeIntegral_const_mul]
  apply cubeIntegral_mono_on_cube
    (hw.inner ℝ
      ((hu.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply hw)).continuous.neg
    (continuous_const.mul (hw.norm_sq ℝ).continuous)
  intro y hy
  exact nonlinear_energy_bound _ _ (hB y hy)

/-- A field smooth on a slab is differentiable in time at interior times. -/
theorem time_differentiable_at_interior {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b t : ℝ} {u : SpaceTime → V} (hu : ContDiffOn ℝ ∞ u (slab a b))
    (ht : t ∈ Ioo a b) (x : ℝ^3) :
    DifferentiableAt ℝ (fun s : ℝ ↦ u (s, x)) t :=
  ((hu.of_le (by simp)).hasDerivAt_prodMk_left_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
    univ_mem).differentiableAt

/-- Classical uniqueness on `[a, b]` for the periodic Navier–Stokes equation with viscosity
one: two smooth periodic divergence-free solutions with the same force and the same data at
time `a` agree. -/
theorem classical_uniqueness_on_Icc {a b : ℝ}
    {u v : VelocityField} {p q : PressureField} {f : VelocityField}
    (hu : ContDiffOn ℝ ∞ u (slab a b))
    (hv : ContDiffOn ℝ ∞ v (slab a b))
    (hp : ContDiffOn ℝ ∞ p (slab a b))
    (hq : ContDiffOn ℝ ∞ q (slab a b))
    (hpu : UnitSpatialPeriodsOn (Icc a b) u)
    (hpv : UnitSpatialPeriodsOn (Icc a b) v)
    (hpp : UnitSpatialPeriodsOn (Icc a b) p)
    (hpq : UnitSpatialPeriodsOn (Icc a b) q)
    (hdu : ∀ t ∈ Ioo a b, ∀ x : ℝ^3, spatialDivergence u t x = 0)
    (hdv : ∀ t ∈ Ioo a b, ∀ x : ℝ^3, spatialDivergence v t x = 0)
    (hNSu : ∀ t ∈ Ioo a b, ∀ x : ℝ^3, navierStokesResidual u p t x = f (t, x))
    (hNSv : ∀ t ∈ Ioo a b, ∀ x : ℝ^3, navierStokesResidual v q t x = f (t, x))
    (hinitial : ∀ x : ℝ^3, u (a, x) = v (a, x)) :
    ∀ t ∈ Icc a b, ∀ x : ℝ^3, u (t, x) = v (t, x) := by
  rcases le_or_gt b a with hab | hab
  · intro t ht x
    simpa only [le_antisymm (ht.2.trans hab) ht.1] using hinitial x
  have hcompact : IsCompact (toSpace '' cube) :=
    (show IsCompact cube from isCompact_Icc).image toSpace.continuous
  obtain ⟨B, _, hB⟩ := exists_gradient_bound hab hu hcompact
  have hbound : ∀ t ∈ Ioo a b, energyRate u v t ≤ (2 * B) * energy u v t := by
    intro t ht
    have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
    have hsu := hu.contDiff_prodMk_right ht'
    have hsv := hv.contDiff_prodMk_right ht'
    rw [energy_balance hsu hsv (hp.contDiff_prodMk_right ht') (hq.contDiff_prodMk_right ht')
      (hpu t ht') (hpv t ht') (hpp t ht') (hpq t ht') (hdu t ht) (hdv t ht)
      (time_differentiable_at_interior hu ht) (time_differentiable_at_interior hv ht)
      (fun x ↦ (hNSu t ht x).trans (hNSv t ht x).symm)]
    have hd : 0 ≤ dissipation (u - v) t :=
      Finset.sum_nonneg fun _ _ ↦ cubeIntegral_nonneg fun _ ↦ sq_nonneg _
    nlinarith [neg_coupling_le_energy hsu hsv fun y hy ↦ hB t ht' (toSpace y) ⟨y, hy, rfl⟩]
  -- Differentiation under the integral sign, by joint smoothness on the compact cube.
  have hderiv (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt (energy u v) (energyRate u v t) t := by
    have hF : ContDiffOn ℝ 1 (fun z : SpaceTime ↦ ‖(u - v) z‖ ^ 2) (Ioo a b ×ˢ univ) :=
      (((hu.sub hv).norm_sq ℝ).of_le (by simp)).mono
        (fun z hz ↦ ⟨⟨hz.1.1.le, hz.1.2.le⟩, hz.2⟩)
    have h := hasDerivAt_cubeIntegral_of_contDiffOn isOpen_Ioo hF ht
    have hrate : (fun x ↦ deriv (fun s : ℝ ↦ ‖(u - v) (s, x)‖ ^ 2) t) =
        (fun x ↦ 2 * ⟪(u - v) (t, x), temporalDerivative (u - v) t x⟫_ℝ) :=
      funext fun x ↦ (energy_density_derivative
        (time_differentiable_at_interior (u := u - v) (hu.sub hv) ht x)).deriv
    rwa [hrate] at h
  have hF : ContDiffOn ℝ ∞ (fun z : SpaceTime ↦ ‖(u - v) z‖ ^ 2) (Icc a b ×ˢ univ) :=
    (hu.sub hv).norm_sq ℝ
  have h0 : energy u v a = 0 := by cas
  intro t ht x
  -- The nonnegative difference energy has zero initial trace, so Grönwall forces it to vanish.
  have hzero : energy u v t = 0 :=
    PDE.Analysis.Evolution.eq_zero_on_Icc_of_deriv_le_mul
      (cubeIntegral_continuousOn isCompact_Icc hF.continuousOn)
      (fun _ _ ↦ cubeIntegral_nonneg fun _ ↦ sq_nonneg _)
      (fun t ht ↦ (hderiv t ht).differentiableAt)
      (fun t ht ↦ (hderiv t ht).deriv.le.trans (hbound t ht)) h0 t ht
  -- Zero energy forces `u = v` on the cube, hence everywhere by periodicity.
  have hc := eq_zero_on_cube_of_integral_norm_sq_eq_zero
    ((hu.contDiff_prodMk_right ht).continuous.sub (hv.contDiff_prodMk_right ht).continuous) hzero
  have hpw : UnitPeriods (fun z : ℝ^3 ↦ (u - v) (t, z)) :=
    unitPeriods_sub (hpu t ht) (hpv t ht)
  obtain ⟨z, hz, hzx⟩ := exists_cube_representative
    (f := fun z : ℝ^3 ↦ (u - v) (t, z)) (fun i y ↦ hpw y i) x
  have hcz := hc (toSpace.symm z) ⟨fun i ↦ (hz i).1, fun i ↦ (hz i).2⟩
  rw [toSpace.apply_symm_apply] at hcz
  exact sub_eq_zero.mp (hzx.symm.trans hcz)

end NavierStokes.PeriodicUniqueness
