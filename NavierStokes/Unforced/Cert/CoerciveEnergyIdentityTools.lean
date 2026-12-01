/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveNodes
import PDE.Analysis.Scalar.ElementaryBounds

/-!
# Calculus tools for the energy identity: components, the curl as a linear map, time derivatives

Integrations by parts in coordinates prove the energy identity for a smooth perturbation, and these
are the calculus lemmas they use: components, the curl as a linear map, derivatives in time.
`Breakdown.Coercive.EnergyIdentityInternal.ibp` is the integration by parts `∫ f ∂ⱼg = -∫ (∂ⱼf) g`
for continuously differentiable `f` and `g` on `ℝ³` with `f` of compact support.
`NavierStokes.Unforced.Cert.CoerciveEnergyIdentityStretch` and the modules that prove the energy
identity for smooth perturbations use them.

## Motivation

The energy identity for a smooth perturbation is proved by integrations by parts in
coordinates. This module collects the calculus lemmas that these computations use: derivatives
of components, one integration by parts, the curl as a continuous linear map, and derivatives
in time of functions of time and space; it serves the energy identity of the coercive chain
and of the cell chain (question `unforced`).

## The idea

The computations replace a vector field by its three components, a second derivative
`D²u(eₖ, eⱼ)ᵢ` by the derivative of the scalar function `∂ⱼuᵢ`, and the curl of a field by a
fixed linear map applied to its gradient. The lemmas here justify these rewritings. The
integration by parts is `∫ f ∂ⱼg = -∫ (∂ⱼf) g` for continuously differentiable `f` and `g` with
`f` of compact support. For a function of `(σ, y)` that is differentiable jointly, the
derivative in time is the full derivative applied to the vector `(1, 0)`, and for smooth
functions the derivatives in time and in space commute.

## Main results

* **general lemma** `Breakdown.Coercive.EnergyIdentityInternal.ibp`: for continuously differentiable
  `f`, `g` on `ℝ³` with `f` of compact support, `∫ f ∂ⱼg = -∫ (∂ⱼf) g`.
* **general lemma** `PDE.Analysis.fderiv_coordinate` (in `PDE.Analysis.Scalar.ElementaryBounds`),
  `Breakdown.Coercive.EnergyIdentityInternal.fderiv_second_component`,
  `Breakdown.Coercive.EnergyIdentityInternal.d2_eq`: the derivative of a component is the component
  of the derivative, to first and to second order.
* **general lemma** `Breakdown.Coercive.EnergyIdentityInternal.d2_symm`: the second derivative of a
  smooth field is symmetric.
* **definition** `Breakdown.Coercive.EnergyIdentityInternal.curlCLM`: the curl as a continuous
  linear map on the linear maps of `ℝ³`. It agrees with `curlVec`
  (`Breakdown.Coercive.EnergyIdentityInternal.curlCLM_apply`).
* **general lemma** `Breakdown.Coercive.EnergyIdentityInternal.curl_sq`:
  `|curl G|² = Σᵢⱼ (G eⱼ)ᵢ² - Σᵢⱼ (G eⱼ)ᵢ (G eᵢ)ⱼ`.
* **general lemma** `Breakdown.Coercive.EnergyIdentityInternal.joint_partial`: if `F` is `m` times
  continuously differentiable in `(σ, y)` and `n + 1 ≤ m`, then its derivative in `y` is `n`
  times continuously differentiable in `(σ, y)`.
* **general lemma** `PDE.Analysis.deriv_parameter_eq` (in
  `PDE.Analysis.Calculus.Prod.ParameterDerivative`),
  `Breakdown.Coercive.EnergyIdentityInternal.time_hasDeriv`,
  `Breakdown.Coercive.EnergyIdentityInternal.mixed_partial`: the derivative in time of a jointly
  differentiable function, and the exchange of the derivatives in time and in space for a smooth
  scalar function.
* **general lemma** `Breakdown.Coercive.EnergyIdentityInternal.joint_continuous_weight`: for a
  profile `W` that is twice continuously differentiable in `(σ, y)`, the fields `W`, `∇W` and `∇²W`
  are continuous in `(σ, y)`.

There are 10 further lemmas.

* **general lemma** `Breakdown.Coercive.EnergyIdentityInternal.curl_norm_le`,
  `Breakdown.Coercive.gradSlice_continuous`, in the last section of the file: basic facts that
  several modules use. Each has its own docstring.

## Relations

The module uses the definitions of `NavierStokes.Unforced.Cert.CoerciveNodes`.
`NavierStokes.Unforced.Cert.CoerciveEnergyIdentityStretch` and
`NavierStokes.Unforced.Cert.CoerciveSmoothEnergyIdentityCutoff` import it. Its lemmas are used
in the modules that prove the energy identity for smooth perturbations, among them
`NavierStokes.Unforced.Cert.CoerciveSmoothEnergyIdentityTime` and
`NavierStokes.Unforced.Cert.CoerciveSmoothEnergyIdentityTransport`, and for a profile with a
weak second derivative in `NavierStokes.Unforced.Cert.ExtendedCoerciveEnergyIdentityPoint`.

## What stays open

Nothing: the lemmas are general facts of calculus.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace EnergyIdentityInternal


theorem fderiv_clm_left {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : E →L[ℝ] F) {g : Space → E} {y : Space} (h : DifferentiableAt ℝ g y) :
    fderiv ℝ (fun x => L (g x)) y = L.comp (fderiv ℝ g y) :=
  (L.hasFDerivAt.comp y h.hasFDerivAt).fderiv

theorem fderiv_second_component (u : Space → Space) (hu : ContDiff ℝ 2 u) (y : Space) (i j k : Fin 3) :
    fderiv ℝ (fun x => fderiv ℝ (fun z => u z i) x (unitVector j)) y (unitVector k) =
      fderiv ℝ (fun x => fderiv ℝ u x) y (unitVector k) (unitVector j) i := by
  have hd : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hdd : Differentiable ℝ (fun x => fderiv ℝ u x) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have e : (fun x => fderiv ℝ (fun z => u z i) x (unitVector j)) =
      fun x => ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp
        (ContinuousLinearMap.apply ℝ Space (unitVector j))) (fderiv ℝ u x) := by
    funext x
    rw [PDE.Analysis.fderiv_coordinate (hd x)]
    rfl
  rw [e, fderiv_clm_left _ (hdd y)]
  rfl

/-- For continuously differentiable `f`, `g` on `ℝ³` with `f` of compact support,
`∫ f ∂ⱼg = -∫ (∂ⱼf) g`. -/
theorem ibp (f g : Space → ℝ) (j : Fin 3) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport f) :
    ∫ y, f y * fderiv ℝ g y (unitVector j) = -∫ y, fderiv ℝ f y (unitVector j) * g y := by
  have cf := hf.continuous
  have cg := hg.continuous
  have cf' : Continuous fun y => fderiv ℝ f y (unitVector j) :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have cg' : Continuous fun y => fderiv ℝ g y (unitVector j) :=
    (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact (cf'.mul cg).integrable_of_hasCompactSupport ((hc.fderiv_apply (𝕜 := ℝ) _).mul_right)
  · exact (cf.mul cg').integrable_of_hasCompactSupport hc.mul_right
  · exact (cf.mul cg).integrable_of_hasCompactSupport hc.mul_right
  · exact fun x _ => (hf.differentiable (by norm_num)) x
  · exact fun x _ => (hg.differentiable (by norm_num)) x

theorem curlVec_add (G K : Space →L[ℝ] Space) : curlVec (G + K) = curlVec G + curlVec K := by
  simp only [curlVec, add_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib,
    add_smul]

theorem curlVec_smul (c : ℝ) (G : Space →L[ℝ] Space) : curlVec (c • G) = c • curlVec G := by
  simp only [curlVec, smul_apply, PiLp.smul_apply, smul_eq_mul, Finset.smul_sum,
    smul_smul, Finset.mul_sum]
  congr 1; funext i; congr 1; congr 1; funext j; congr 1; funext l; ring

def curlLinear : (Space →L[ℝ] Space) →ₗ[ℝ] Space where
  toFun := curlVec
  map_add' := curlVec_add
  map_smul' := curlVec_smul

/-- The curl as a continuous linear map on the linear maps of `ℝ³`. It agrees with `curlVec`
(`Breakdown.Coercive.EnergyIdentityInternal.curlCLM_apply`). -/
def curlCLM : (Space →L[ℝ] Space) →L[ℝ] Space := LinearMap.toContinuousLinearMap curlLinear

theorem curlCLM_apply (G : Space →L[ℝ] Space) : curlCLM G = curlVec G := rfl

theorem space_fderiv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℝ → Space → E)
    (hF : Differentiable ℝ (fun z : ℝ × Space => F z.1 z.2)) (σ : ℝ) (y : Space) :
    fderiv ℝ (F σ) y =
      (fderiv ℝ (fun z : ℝ × Space => F z.1 z.2) (σ, y)).comp (ContinuousLinearMap.inr ℝ ℝ Space) :=
  ((hF (σ, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right σ y)).fderiv

/-- If `F` is `m` times continuously differentiable in `(σ, y)` and `n + 1 ≤ m`, then its derivative
in `y` is `n` times continuously differentiable in `(σ, y)`. -/
theorem joint_partial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℝ → Space → E)
    {m n : WithTop ℕ∞} (hF : ContDiff ℝ m (fun z : ℝ × Space => F z.1 z.2)) (hmn : n + 1 ≤ m)
    (h1 : m ≠ 0) : ContDiff ℝ n (fun z : ℝ × Space => fderiv ℝ (F z.1) z.2) := by
  have hd := hF.differentiable h1
  have e : (fun z : ℝ × Space => fderiv ℝ (F z.1) z.2) = fun z =>
      (fderiv ℝ (fun z : ℝ × Space => F z.1 z.2) z).comp (ContinuousLinearMap.inr ℝ ℝ Space) := by
    funext z
    exact space_fderiv_eq F hd z.1 z.2
  rw [e]
  exact (hF.fderiv_right hmn).clm_comp contDiff_const

theorem joint_continuous_weight {W : ℝ → Space → Space}
    (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) :
    Continuous (fun z : ℝ × Space => W z.1 z.2) ∧
    Continuous (fun z : ℝ × Space => fderiv ℝ (W z.1) z.2) ∧
    Continuous (fun z : ℝ × Space => fderiv ℝ (fun x => fderiv ℝ (W z.1) x) z.2) := by
  have h1 : ContDiff ℝ 1 (fun z : ℝ × Space => fderiv ℝ (W z.1) z.2) :=
    joint_partial W hW (by norm_num) (by simp)
  have h2 : ContDiff ℝ 0 (fun z : ℝ × Space => fderiv ℝ (fun x => fderiv ℝ (W z.1) x) z.2) :=
    joint_partial (fun σ x => fderiv ℝ (W σ) x) h1 (by norm_num) (by simp)
  exact ⟨hW.continuous, h1.continuous, h2.continuous⟩

theorem d2_eq (u : Space → Space) (hu : ContDiff ℝ ∞ u) (y : Space) (i j k : Fin 3) :
    fderiv ℝ (fun x => fderiv ℝ u x (unitVector j) i) y (unitVector k) =
      fderiv ℝ (fun x => fderiv ℝ u x) y (unitVector k) (unitVector j) i := by
  have hdd : Differentiable ℝ (fun x => fderiv ℝ u x) :=
    (hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have h := fderiv_clm_left ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp
    (ContinuousLinearMap.apply ℝ Space (unitVector j))) (hdd y)
  change fderiv ℝ (fun x => ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp
    (ContinuousLinearMap.apply ℝ Space (unitVector j))) (fderiv ℝ u x)) y (unitVector k) = _
  rw [h]
  rfl

/-- The second derivative of a smooth field is symmetric. -/
theorem d2_symm (u : Space → Space) (hu : ContDiff ℝ ∞ u) (y a b : Space) :
    fderiv ℝ (fun x => fderiv ℝ u x) y a b = fderiv ℝ (fun x => fderiv ℝ u x) y b a :=
  (hu.contDiffAt.isSymmSndFDerivAt (by simp)) a b

theorem one_le_inf : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top

/-- For a linear map `G` of `ℝ³`, `|curl G|² = Σᵢⱼ (G eⱼ)ᵢ² - Σᵢⱼ (G eⱼ)ᵢ (G eᵢ)ⱼ`. -/
theorem curl_sq (G : Space →L[ℝ] Space) :
    ‖curlVec G‖ ^ 2 = ∑ i : Fin 3, ∑ j : Fin 3, (G (unitVector j) i) ^ 2 -
      ∑ j : Fin 3, ∑ i : Fin 3, G (unitVector j) i * G (unitVector i) j := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [curlVec, alternatingSymbol, Fin.sum_univ_three, unitVector]
  ring

theorem apply_self (L : Space →L[ℝ] Space) (y : Space) (i : Fin 3) :
    L y i = ∑ k : Fin 3, y k * L (unitVector k) i := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr y]
  simp [unitVector, map_sum, map_smul]

theorem time_hasDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℝ → Space → E)
    (hF : Differentiable ℝ (fun z : ℝ × Space => F z.1 z.2)) (σ : ℝ) (y : Space) :
    HasDerivAt (fun s => F s y) (fderiv ℝ (fun z : ℝ × Space => F z.1 z.2) (σ, y) (1, 0)) σ := by
  have h := (hF (σ, y)).hasFDerivAt.comp_hasDerivAt σ ((hasDerivAt_id σ).prodMk (hasDerivAt_const σ y))
  simp only [Function.comp_def, id] at h
  exact h

theorem mixed_partial (F : ℝ → Space → ℝ) (hF : ContDiff ℝ ∞ (fun z : ℝ × Space => F z.1 z.2))
    (σ : ℝ) (y : Space) (j : Fin 3) :
    fderiv ℝ (fun x => deriv (fun s => F s x) σ) y (unitVector j) =
      deriv (fun s => fderiv ℝ (F s) y (unitVector j)) σ := by
  have hd : Differentiable ℝ (fun z : ℝ × Space => F z.1 z.2) := hF.differentiable (by simp)
  have h1 : ContDiff ℝ ∞ (fun z : ℝ × Space => fderiv ℝ (fun z : ℝ × Space => F z.1 z.2) z) :=
    hF.fderiv_right (by simp)
  have hdd : Differentiable ℝ (fun z : ℝ × Space => fderiv ℝ (fun z : ℝ × Space => F z.1 z.2) z) :=
    h1.differentiable (by simp)
  have eL : (fun x => deriv (fun s => F s x) σ) = fun x =>
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Space)))
        (fderiv ℝ (fun z : ℝ × Space => F z.1 z.2) (σ, x)) := by
    funext x
    exact (time_hasDeriv F hd σ x).deriv
  have eR : (fun s => fderiv ℝ (F s) y (unitVector j)) = fun s =>
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), unitVector j))
        (fderiv ℝ (fun z : ℝ × Space => F z.1 z.2) (s, y)) := by
    funext s
    rw [space_fderiv_eq F hd s y]
    rfl
  rw [eL, eR]
  have hx : DifferentiableAt ℝ (fun x => fderiv ℝ (fun z : ℝ × Space => F z.1 z.2) (σ, x)) y :=
    (hdd.comp (differentiable_const σ |>.prodMk differentiable_id)) y
  rw [fderiv_clm_left _ hx]
  have hs := time_hasDeriv (fun s x => fderiv ℝ (fun z : ℝ × Space => F z.1 z.2) (s, x)) hdd σ y
  have h3 := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), unitVector j)).hasFDerivAt.comp_hasDerivAt σ hs
  simp only [Function.comp_def] at h3
  rw [h3.deriv]
  rw [space_fderiv_eq (fun s x => fderiv ℝ (fun z : ℝ × Space => F z.1 z.2) (s, x)) hdd σ y]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, ContinuousLinearMap.inr_apply]
  exact (hF.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

end EnergyIdentityInternal

end Coercive

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown.Coercive

open MeasureTheory Filter Topology in
open scoped ContDiff ENNReal in
/-- For a smooth perturbation `v` (`IsSmoothPerturbation P v`), the map `(σ, y) ↦ fderiv ℝ (v σ) y`
is continuous on `ℝ × ℝ³`. The field `(σ, y) ↦ v σ y` is smooth. -/
theorem gradSlice_continuous (P : ℝ) (v : ℝ → Space → Space) (hv : IsSmoothPerturbation P v) :
    Continuous (fun z : ℝ × Space => fderiv ℝ (v z.1) z.2) :=
  (EnergyIdentityInternal.joint_partial v hv.smooth (m := ∞) (n := ∞) (by simp) (by simp)).continuous

end Breakdown.Coercive

namespace Breakdown.Coercive.EnergyIdentityInternal

open MeasureTheory Filter Topology in
open scoped ContDiff ENNReal in
/-- For every continuous linear map `G` of `ℝ³`, `‖curlVec G‖ ≤ ‖curlCLM‖ * ‖G‖`, where `curlCLM` is
the map `G ↦ curlVec G` as a continuous linear map and `‖curlCLM‖`, `‖G‖` are operator norms. -/
theorem curl_norm_le (G : Space →L[ℝ] Space) : ‖curlVec G‖ ≤ ‖curlCLM‖ * ‖G‖ := by
  rw [← curlCLM_apply]
  exact curlCLM.le_opNorm G

end Breakdown.Coercive.EnergyIdentityInternal
