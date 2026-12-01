/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveEnergyIdentityTools
public import NavierStokes.Unforced.Cert.CoerciveStatementLemmas
import PDE.Analysis.Scalar.ElementaryBounds
public import NavierStokes.Unforced.Space.Calculus

/-!
# Pointwise identities for the stretch term of the energy identity

The energy identity pairs the convection term `A = (W·∇)u + (u·∇)W` with `-Δu` and rewrites the
result as the integral of the stretch form.
`Breakdown.Coercive.EnergyIdentityInternal.curl_grad_point` is the pointwise identity behind it: for
divergence free `u` and `W₀` of class `C²`, `(curl A)·ω` with `ω = curl u` splits into a transport
term, two terms of the stretch form and a cross term.
`NavierStokes.Unforced.Cert.CoerciveSmoothEnergyIdentityStretch` integrates these identities for
smooth perturbations.

## Motivation

The energy identity pairs the convection term `(W·∇)u + (u·∇)W` of the linearized equations
with `-Δu` and rewrites the result as the integral of the stretch form, a quadratic expression
in the velocity and the curl of `u` with coefficients from `∇W` and `∇²W`. This module proves
the identities at a point that this rewriting uses, for the energy identity of the coercive
chain and of the cell chain (question `unforced`).

## The idea

For a divergence free `u`, `-Δu = curl ω` with `ω = curl u`. So the pairing of the convection
term `A` with `-Δu` becomes, after one integration by parts, the pairing of `curl A` with `ω`.
At a point, `(curl A)·ω` is the sum of a transport term `((W·∇)ω)·ω`, of the two terms
`-ω·Sω` and `((u·∇)Ω)·ω` of the stretch form, and of a cross term `-Σᵢⱼ Ωⱼ ∂ⱼuᵢ ωᵢ`; here `S`
is the symmetric part of `∇W` and `Ω = curl W`. The transport term integrates to zero because
`W` is divergence free. The cross term gives, after two integrations by parts that this module
prepares at the level of the integrands, the third term of the stretch form. The integrations
themselves are done in the modules that use these identities.

## Main results

* **general lemma** `Breakdown.Coercive.EnergyIdentityInternal.ssp_curl`: for a twice continuously
  differentiable divergence free `u`, `(-Δu)ᵢ = Σⱼₗ εᵢⱼₗ ∂ⱼ(curl u)ₗ`.
* **general lemma** `Breakdown.Coercive.EnergyIdentityInternal.curl_grad_point`: for twice
  continuously differentiable divergence free `u` and `W₀`, the identity at a point for
  `-Σᵢⱼₗ εᵢⱼₗ ∂ⱼAᵢ (curl u)ₗ` with `A = (W₀·∇)u + (u·∇)W₀`, with the four terms described above.
* **general lemma** `Breakdown.Coercive.EnergyIdentityInternal.A_deriv_jets`: the derivative of `A`
  in coordinates, in terms of the first and second derivatives of `u` and `W₀`.
* **general lemma** `Breakdown.Coercive.EnergyIdentityInternal.x_split`,
  `Breakdown.Coercive.EnergyIdentityInternal.x_expand`,
  `Breakdown.Coercive.EnergyIdentityInternal.y_point`: three identities at a point for the
  cross term `X = -Σᵢⱼ Ωⱼ ∂ⱼuᵢ ωᵢ`. The first writes `X` as a sum of terms `cₜ ∂u`. The second
  says that `-Σₜ (∂cₜ) u`, the integrand after one integration by parts, is twice the third
  term of the stretch form plus a sum of terms `dₜ ∂²u`. The third says that
  `Σₜ (∂dₜ) ∂u = X`. With two integrations by parts they give that `X` and the third term
  have the same integral.
* **general lemma** `Breakdown.Coercive.EnergyIdentityInternal.curl_deriv`,
  `Breakdown.Coercive.EnergyIdentityInternal.d2_symm_two`,
  `Breakdown.Coercive.EnergyIdentityInternal.div_deriv_zero_two`: the derivative of the curl in
  coordinates, the symmetry of the second derivative, and the vanishing of the derivative of
  the divergence, for twice continuously differentiable fields.

There are 37 further lemmas: the 27 values of the alternating symbol `εᵢⱼₗ` (`eps_000` to
`eps_222`) and 10 lemmas on the curl in coordinates, on derivatives of products and on
regularity.

## Relations

The module uses `Breakdown.Coercive.EnergyIdentityInternal.curlCLM` of
`NavierStokes.Unforced.Cert.CoerciveEnergyIdentityTools`; `Breakdown.stretchForm` is defined in
`NavierStokes.Unforced.Cert.CoerciveStatement`. The integrated identity for smooth
perturbations is proved with these lemmas in
`NavierStokes.Unforced.Cert.CoerciveSmoothEnergyIdentityStretch`, and
`NavierStokes.Unforced.Cert.ExtendedCoerciveEnergyIdentityPoint` and
`NavierStokes.Unforced.Cert.ExtendedCoerciveEnergyIdentityStretch` use them for a profile with
a weak second derivative.

## What stays open

Nothing: the identities hold at every point under the stated regularity. The integrated
identity is not proved in this module.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace EnergyIdentityInternal

theorem mul_deriv (f g : Space → ℝ) (y w : Space) (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) :
    fderiv ℝ (fun x => f x * g x) y w = fderiv ℝ f y w * g y + f y * fderiv ℝ g y w := by
  rw [show (fun x => f x * g x) = f * g from rfl, (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem curl_comp_eq (u : Space → Space) (l : Fin 3) :
    (fun x => curlVec (fderiv ℝ u x) l) =
      fun x => ((EuclideanSpace.proj l : Space →L[ℝ] ℝ).comp curlCLM) (fderiv ℝ u x) := rfl

theorem curl_contDiff (u : Space → Space) {m n : WithTop ℕ∞} (hu : ContDiff ℝ m u) (h : n + 1 ≤ m)
    (l : Fin 3) : ContDiff ℝ n (fun x => curlVec (fderiv ℝ u x) l) := by
  rw [curl_comp_eq]
  exact ((EuclideanSpace.proj l : Space →L[ℝ] ℝ).comp curlCLM).contDiff.comp (hu.fderiv_right h)

theorem curl_deriv (u : Space → Space) (hu : ContDiff ℝ 2 u) (y : Space) (l j : Fin 3) :
    fderiv ℝ (fun x => curlVec (fderiv ℝ u x) l) y (unitVector j) =
      ∑ a : Fin 3, ∑ b : Fin 3, alternatingSymbol l a b *
        fderiv ℝ (fun x => fderiv ℝ u x) y (unitVector j) (unitVector a) b := by
  have hdd : Differentiable ℝ (fun x => fderiv ℝ u x) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  rw [curl_comp_eq, fderiv_clm_left _ (hdd y)]
  simp only [ContinuousLinearMap.comp_apply, curlCLM_apply]
  exact curlVec_apply _ l

theorem d2_symm_two (u : Space → Space) (hu : ContDiff ℝ 2 u) (y a b : Space) :
    fderiv ℝ (fun x => fderiv ℝ u x) y a b = fderiv ℝ (fun x => fderiv ℝ u x) y b a :=
  (hu.contDiffAt.isSymmSndFDerivAt (by simp)) a b

theorem eps_000 : alternatingSymbol 0 0 0 = 0 := by norm_num [alternatingSymbol]
theorem eps_001 : alternatingSymbol 0 0 1 = 0 := by norm_num [alternatingSymbol]
theorem eps_002 : alternatingSymbol 0 0 2 = 0 := by norm_num [alternatingSymbol]
theorem eps_010 : alternatingSymbol 0 1 0 = 0 := by norm_num [alternatingSymbol]
theorem eps_011 : alternatingSymbol 0 1 1 = 0 := by norm_num [alternatingSymbol]
theorem eps_012 : alternatingSymbol 0 1 2 = 1 := by norm_num [alternatingSymbol]
theorem eps_020 : alternatingSymbol 0 2 0 = 0 := by norm_num [alternatingSymbol]
theorem eps_021 : alternatingSymbol 0 2 1 = -1 := by norm_num [alternatingSymbol]
theorem eps_022 : alternatingSymbol 0 2 2 = 0 := by norm_num [alternatingSymbol]
theorem eps_100 : alternatingSymbol 1 0 0 = 0 := by norm_num [alternatingSymbol]
theorem eps_101 : alternatingSymbol 1 0 1 = 0 := by norm_num [alternatingSymbol]
theorem eps_102 : alternatingSymbol 1 0 2 = -1 := by norm_num [alternatingSymbol]
theorem eps_110 : alternatingSymbol 1 1 0 = 0 := by norm_num [alternatingSymbol]
theorem eps_111 : alternatingSymbol 1 1 1 = 0 := by norm_num [alternatingSymbol]
theorem eps_112 : alternatingSymbol 1 1 2 = 0 := by norm_num [alternatingSymbol]
theorem eps_120 : alternatingSymbol 1 2 0 = 1 := by norm_num [alternatingSymbol]
theorem eps_121 : alternatingSymbol 1 2 1 = 0 := by norm_num [alternatingSymbol]
theorem eps_122 : alternatingSymbol 1 2 2 = 0 := by norm_num [alternatingSymbol]
theorem eps_200 : alternatingSymbol 2 0 0 = 0 := by norm_num [alternatingSymbol]
theorem eps_201 : alternatingSymbol 2 0 1 = 1 := by norm_num [alternatingSymbol]
theorem eps_202 : alternatingSymbol 2 0 2 = 0 := by norm_num [alternatingSymbol]
theorem eps_210 : alternatingSymbol 2 1 0 = -1 := by norm_num [alternatingSymbol]
theorem eps_211 : alternatingSymbol 2 1 1 = 0 := by norm_num [alternatingSymbol]
theorem eps_212 : alternatingSymbol 2 1 2 = 0 := by norm_num [alternatingSymbol]
theorem eps_220 : alternatingSymbol 2 2 0 = 0 := by norm_num [alternatingSymbol]
theorem eps_221 : alternatingSymbol 2 2 1 = 0 := by norm_num [alternatingSymbol]
theorem eps_222 : alternatingSymbol 2 2 2 = 0 := by norm_num [alternatingSymbol]

theorem div_deriv_zero_two (u : Space → Space) (hu : ContDiff ℝ 2 u) (hd : ∀ y, divergenceAt u y = 0)
    (y : Space) (j : Fin 3) :
    ∑ i : Fin 3, fderiv ℝ (fun x => fderiv ℝ u x) y (unitVector j) (unitVector i) i = 0 := by
  have h1 : ∀ i : Fin 3, DifferentiableAt ℝ (fun x => fderiv ℝ (fun z => u z i) x (unitVector i)) y := by
    intro i
    have hc : ContDiff ℝ 1 (fun x => fderiv ℝ (fun z => u z i) x (unitVector i)) :=
      ((((EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp hu).fderiv_right (m := 1)
        (by norm_num)).clm_apply contDiff_const)
    exact (hc.differentiable (by norm_num)) y
  have hdu : Differentiable ℝ u := hu.differentiable (by norm_num)
  have e : (fun x => ∑ i : Fin 3, fderiv ℝ (fun z => u z i) x (unitVector i)) = fun _ => 0 := by
    funext x
    simp only [PDE.Analysis.fderiv_coordinate (hdu x)]
    exact hd x
  have h2 : fderiv ℝ (fun x => ∑ i : Fin 3, fderiv ℝ (fun z => u z i) x (unitVector i)) y (unitVector j) =
      ∑ i : Fin 3, fderiv ℝ (fun x => fderiv ℝ (fun z => u z i) x (unitVector i)) y (unitVector j) := by
    rw [fderiv_fun_sum (fun i _ => h1 i)]
    simp
  rw [e] at h2
  simp only [fderiv_second_component u hu y] at h2
  rw [← h2]
  simp

/-- For a twice continuously differentiable divergence free `u`, `(-Δu)ᵢ = Σⱼₗ εᵢⱼₗ ∂ⱼ(curl u)ₗ`. -/
theorem ssp_curl (u : Space → Space) (hu : ContDiff ℝ 2 u) (hd : ∀ y, divergenceAt u y = 0)
    (y : Space) (i : Fin 3) :
    (-secondDerivTrace (fderiv ℝ (fun x => fderiv ℝ u x) y)) i =
      ∑ j : Fin 3, ∑ l : Fin 3, alternatingSymbol i j l *
        fderiv ℝ (fun x => curlVec (fderiv ℝ u x) l) y (unitVector j) := by
  simp only [curl_deriv u hu]
  have t := div_deriv_zero_two u hu hd y
  have t0 := t 0
  have t1 := t 1
  have t2 := t 2
  simp only [Fin.sum_univ_three] at t0 t1 t2
  have s10 := d2_symm_two u hu y (unitVector 1) (unitVector 0)
  have s20 := d2_symm_two u hu y (unitVector 2) (unitVector 0)
  have s21 := d2_symm_two u hu y (unitVector 2) (unitVector 1)
  simp only [s10, s20, s21] at t0 t1 t2
  fin_cases i <;>
  · simp [secondDerivTrace, Fin.sum_univ_three, alternatingSymbol, s10, s20, s21]
    linarith

theorem A_deriv (u W₀ : Space → Space) (hu : ContDiff ℝ 2 u) (hW : ContDiff ℝ 2 W₀) (y w : Space) :
    fderiv ℝ (fun x => fderiv ℝ u x (W₀ x) + fderiv ℝ W₀ x (u x)) y w =
      (fderiv ℝ (fun x => fderiv ℝ u x) y w (W₀ y) + fderiv ℝ u y (fderiv ℝ W₀ y w)) +
      (fderiv ℝ (fun x => fderiv ℝ W₀ x) y w (u y) + fderiv ℝ W₀ y (fderiv ℝ u y w)) := by
  have du : Differentiable ℝ u := hu.differentiable (by norm_num)
  have dW : Differentiable ℝ W₀ := hW.differentiable (by norm_num)
  have ddu : Differentiable ℝ (fun x => fderiv ℝ u x) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have ddW : Differentiable ℝ (fun x => fderiv ℝ W₀ x) :=
    (hW.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  rw [fderiv_fun_add ((ddu y).clm_apply (dW y)) ((ddW y).clm_apply (du y))]
  rw [add_apply, fderiv_clm_apply (ddu y) (dW y), fderiv_clm_apply (ddW y) (du y)]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  abel

theorem A_deriv_jets (u W₀ : Space → Space) (hu : ContDiff ℝ 2 u) (hW : ContDiff ℝ 2 W₀) (y : Space)
    (i j : Fin 3) :
    fderiv ℝ (fun x => fderiv ℝ u x (W₀ x) + fderiv ℝ W₀ x (u x)) y (unitVector j) i =
      ∑ k : Fin 3, (W₀ y k * fderiv ℝ (fun x => fderiv ℝ u x) y (unitVector j) (unitVector k) i
        + fderiv ℝ W₀ y (unitVector j) k * fderiv ℝ u y (unitVector k) i
        + u y k * fderiv ℝ (fun x => fderiv ℝ W₀ x) y (unitVector j) (unitVector k) i
        + fderiv ℝ u y (unitVector j) k * fderiv ℝ W₀ y (unitVector k) i) := by
  rw [A_deriv u W₀ hu hW]
  simp only [PiLp.add_apply]
  rw [apply_self (fderiv ℝ (fun x => fderiv ℝ u x) y (unitVector j)) (W₀ y) i,
    apply_self (fderiv ℝ u y) (fderiv ℝ W₀ y (unitVector j)) i,
    apply_self (fderiv ℝ (fun x => fderiv ℝ W₀ x) y (unitVector j)) (u y) i,
    apply_self (fderiv ℝ W₀ y) (fderiv ℝ u y (unitVector j)) i]
  simp only [Finset.sum_add_distrib]
  ring

set_option maxHeartbeats 2000000 in
theorem curl_grad_point (u W₀ : Space → Space) (hu : ContDiff ℝ 2 u) (hW : ContDiff ℝ 2 W₀)
    (hd : ∀ y, divergenceAt u y = 0) (hWd : ∀ y, divergenceAt W₀ y = 0) (y : Space) :
    -∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, alternatingSymbol i j l *
        fderiv ℝ (fun x => fderiv ℝ u x (W₀ x) + fderiv ℝ W₀ x (u x)) y (unitVector j) i *
          curlVec (fderiv ℝ u y) l =
      ∑ l : Fin 3, ∑ k : Fin 3, (W₀ y k * curlVec (fderiv ℝ u y) l) *
          fderiv ℝ (fun x => curlVec (fderiv ℝ u x) l) y (unitVector k)
      + (-(∑ i : Fin 3, ∑ j : Fin 3, curlVec (fderiv ℝ u y) i *
          ((fderiv ℝ W₀ y (unitVector j) i + fderiv ℝ W₀ y (unitVector i) j) / 2) * curlVec (fderiv ℝ u y) j)
        + ∑ j : Fin 3, (∑ m : Fin 3, u y m * vortGrad (fderiv ℝ (fun x => fderiv ℝ W₀ x) y) j m) *
          curlVec (fderiv ℝ u y) j)
      + -(∑ i : Fin 3, ∑ j : Fin 3, curlVec (fderiv ℝ W₀ y) j * fderiv ℝ u y (unitVector j) i *
          curlVec (fderiv ℝ u y) i) := by
  simp only [curl_deriv u hu]
  simp only [A_deriv_jets u W₀ hu hW, curlVec_apply, vortGrad]
  have tu := hd y
  have tW := hWd y
  simp only [divergenceAt, Fin.sum_univ_three] at tu tW
  have eu : fderiv ℝ u y (unitVector 2) 2 = -fderiv ℝ u y (unitVector 0) 0 - fderiv ℝ u y (unitVector 1) 1 := by
    linarith
  have eW : fderiv ℝ W₀ y (unitVector 2) 2 = -fderiv ℝ W₀ y (unitVector 0) 0 - fderiv ℝ W₀ y (unitVector 1) 1 := by
    linarith
  have s10 := d2_symm_two u hu y (unitVector 1) (unitVector 0)
  have s20 := d2_symm_two u hu y (unitVector 2) (unitVector 0)
  have s21 := d2_symm_two u hu y (unitVector 2) (unitVector 1)
  have r10 := d2_symm_two W₀ hW y (unitVector 1) (unitVector 0)
  have r20 := d2_symm_two W₀ hW y (unitVector 2) (unitVector 0)
  have r21 := d2_symm_two W₀ hW y (unitVector 2) (unitVector 1)
  simp only [Fin.sum_univ_three]
  simp only [eps_000, eps_001, eps_002, eps_010, eps_011, eps_012, eps_020, eps_021, eps_022, eps_100, eps_101, eps_102, eps_110, eps_111, eps_112, eps_120, eps_121, eps_122, eps_200, eps_201, eps_202, eps_210, eps_211, eps_212, eps_220, eps_221, eps_222]
  simp only [s10, s20, s21, r10, r20, r21]
  rw [eu, eW]
  ring

theorem const_mul_deriv (c : ℝ) (a : Space → ℝ) (y w : Space) (ha : DifferentiableAt ℝ a y) :
    fderiv ℝ (fun x => c * a x) y w = c * fderiv ℝ a y w := by
  rw [(ha.hasFDerivAt.const_mul c).fderiv]
  simp only [smul_apply, smul_eq_mul]

theorem cmul_deriv (c : ℝ) (f g : Space → ℝ) (y w : Space) (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) :
    fderiv ℝ (fun x => c * (f x * g x)) y w = c * (fderiv ℝ f y w * g y + f y * fderiv ℝ g y w) := by
  have h : HasFDerivAt (fun x => c * (f x * g x)) (c • (f y • fderiv ℝ g y + g y • fderiv ℝ f y)) y :=
    (hf.hasFDerivAt.mul hg.hasFDerivAt).const_mul c
  rw [h.fderiv]
  simp only [smul_apply, add_apply, smul_eq_mul]
  ring

theorem x_split (u W₀ : Space → Space) (hu : Differentiable ℝ u) (y : Space) :
    -(∑ i : Fin 3, ∑ j : Fin 3, curlVec (fderiv ℝ W₀ y) j * fderiv ℝ u y (unitVector j) i *
        curlVec (fderiv ℝ u y) i) =
      ∑ t : Fin 3 × Fin 3 × Fin 3 × Fin 3, (-alternatingSymbol t.1 t.2.2.1 t.2.2.2 *
        (curlVec (fderiv ℝ W₀ y) t.2.1 * fderiv ℝ u y (unitVector t.2.1) t.1)) *
          fderiv ℝ (fun x => u x t.2.2.2) y (unitVector t.2.2.1) := by
  simp only [Fintype.sum_prod_type, PDE.Analysis.fderiv_coordinate (hu y), curlVec_apply (fderiv ℝ u y)]
  simp only [Fin.sum_univ_three]
  ring

set_option maxHeartbeats 4000000 in
theorem x_expand (u W₀ : Space → Space) (hu : ContDiff ℝ ∞ u) (hW : ContDiff ℝ 2 W₀) (y : Space) :
    -(∑ t : Fin 3 × Fin 3 × Fin 3 × Fin 3, fderiv ℝ (fun x => -alternatingSymbol t.1 t.2.2.1 t.2.2.2 *
        (curlVec (fderiv ℝ W₀ x) t.2.1 * fderiv ℝ u x (unitVector t.2.1) t.1)) y (unitVector t.2.2.1) *
          u y t.2.2.2) =
      2 * ((1 / 2 : ℝ) * ∑ i : Fin 3, ∑ m : Fin 3, ∑ l : Fin 3, ∑ j : Fin 3,
        alternatingSymbol i m l * vortGrad (fderiv ℝ (fun x => fderiv ℝ W₀ x) y) j m
          * fderiv ℝ u y (unitVector j) i * u y l) +
      ∑ t : Fin 3 × Fin 3 × Fin 3 × Fin 3, (alternatingSymbol t.1 t.2.2.1 t.2.2.2 *
        (curlVec (fderiv ℝ W₀ y) t.2.1 * u y t.2.2.2)) *
          fderiv ℝ (fun x => fderiv ℝ u x (unitVector t.2.2.1) t.1) y (unitVector t.2.1) := by
  have dO : ∀ j, DifferentiableAt ℝ (fun x => curlVec (fderiv ℝ W₀ x) j) y := fun j =>
    ((curl_contDiff W₀ hW (n := 1) (by norm_num) j).differentiable (by norm_num)) y
  have dD : ∀ j i, DifferentiableAt ℝ (fun x => fderiv ℝ u x (unitVector j) i) y := fun j i =>
    ((d1_smooth hu j i).differentiable (by simp)) y
  simp only [cmul_deriv _ _ _ y _ (dO _) (dD _ _), curl_deriv W₀ hW, d2_eq u hu, vortGrad,
    Fintype.sum_prod_type]
  have s10 := d2_symm u hu y (unitVector 1) (unitVector 0)
  have s20 := d2_symm u hu y (unitVector 2) (unitVector 0)
  have s21 := d2_symm u hu y (unitVector 2) (unitVector 1)
  simp only [Fin.sum_univ_three]
  simp only [s10, s20, s21]
  ring

set_option maxHeartbeats 2000000 in
theorem y_point (u W₀ : Space → Space) (hu : ContDiff ℝ ∞ u) (hW : ContDiff ℝ 2 W₀) (y : Space) :
    ∑ t : Fin 3 × Fin 3 × Fin 3 × Fin 3, fderiv ℝ (fun x => alternatingSymbol t.1 t.2.2.1 t.2.2.2 *
        (curlVec (fderiv ℝ W₀ x) t.2.1 * u x t.2.2.2)) y (unitVector t.2.1) *
          fderiv ℝ u y (unitVector t.2.2.1) t.1 =
      -(∑ i : Fin 3, ∑ j : Fin 3, curlVec (fderiv ℝ W₀ y) j * fderiv ℝ u y (unitVector j) i *
        curlVec (fderiv ℝ u y) i) := by
  have hdu : Differentiable ℝ u := hu.differentiable (by simp)
  have dO : ∀ j, DifferentiableAt ℝ (fun x => curlVec (fderiv ℝ W₀ x) j) y := fun j =>
    ((curl_contDiff W₀ hW (n := 1) (by norm_num) j).differentiable (by norm_num)) y
  have dU : ∀ l, DifferentiableAt ℝ (fun x => u x l) y := fun l =>
    ((coord_smooth hu l).differentiable (by simp)) y
  simp only [cmul_deriv _ _ _ y _ (dO _) (dU _), curl_deriv W₀ hW, PDE.Analysis.fderiv_coordinate (hdu y),
    Fintype.sum_prod_type]
  simp only [curlVec_apply]
  have r10 := d2_symm_two W₀ hW y (unitVector 1) (unitVector 0)
  have r20 := d2_symm_two W₀ hW y (unitVector 2) (unitVector 0)
  have r21 := d2_symm_two W₀ hW y (unitVector 2) (unitVector 1)
  simp only [Fin.sum_univ_three]
  simp only [eps_000, eps_001, eps_002, eps_010, eps_011, eps_012, eps_020, eps_021, eps_022, eps_100, eps_101, eps_102, eps_110, eps_111, eps_112, eps_120, eps_121, eps_122, eps_200, eps_201, eps_202, eps_210, eps_211, eps_212, eps_220, eps_221, eps_222]
  simp only [r10, r20, r21]
  ring


theorem cmul_contDiff (c : ℝ) (f g : Space → ℝ) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (fun x => c * (f x * g x)) :=
  contDiff_const.mul (hf.mul hg)

theorem cmul_contDiff_one (c : ℝ) (g : Space → ℝ) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (fun x => c * g x) :=
  contDiff_const.mul hg

theorem A_contDiff (u W₀ : Space → Space) (hu : ContDiff ℝ 2 u) (hW : ContDiff ℝ 2 W₀) :
    ContDiff ℝ 1 (fun x => fderiv ℝ u x (W₀ x) + fderiv ℝ W₀ x (u x)) :=
  ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply (hW.of_le (by norm_num))).add
    ((hW.fderiv_right (m := 1) (by norm_num)).clm_apply (hu.of_le (by norm_num)))

end EnergyIdentityInternal

end Coercive

end Breakdown
