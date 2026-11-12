/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import PDE.Analysis.Normed.PiLp.CompareExp

public import Euler.Mean.Localization.Cutoff.CurlBound
import Euler.Analysis.Pressure.Estimates.RadialPotentialL2
import Euler.Analysis.Smooth.Limit
import Euler.Analysis.Calculus.Spatial.Vector
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PDE.Analysis.Calculus.LocalExtension
import PDE.FDeriv.PartialDeriv
import CAS.CEGA
import PDE.Analysis.Integration.ParametricIntervalSmooth.Local

/-!
# Divergence-free truncation by a radial vector potential

For a smooth divergence-free velocity `u` on `ℝ³`, the radial average `A(x) = ∫₀¹ t·u(tx) dt`
satisfies `2A + DA·x = u`, and the potential `ψ = −x × A` has `curl ψ = u`. Cutting off the
potential and taking the curl, `curl(χψ)`, gives a compact smooth divergence-free velocity equal to
`u` where `χ = 1`. The truncation error is `curl(χψ) − χu`, which involves only `∇χ` and `A`, not
derivatives of `u`. With the dilated bump `truncationCutoff R`, equal to `1` on the ball of radius
`R` and supported in the ball of radius `2R`, `finiteEnergyTruncation u R` has energy at most
`truncationEnergyConstant` times that of `u`, uniformly in `R`. No Sobolev regularity of `u` is
assumed. The bump `PDE.Analysis.standardBump 3`, the product rule `partialDeriv_mul` and the
bound `‖v‖ ≤ ∑ᵢ ‖vᵢ‖` (`PiLp.norm_le_sum_norm`) come from LeanPDE.

## Main definitions

* `radialAverage`: the radial average `A(x) = ∫₀¹ t·u(tx) dt`, whose negative cross product with `x`
  is a vector potential for `u`
* `radialPotential`: the radial vector potential `−x × A(x)`, in the curl convention of the
  development
* `potentialTruncation`: the truncation `curl(χψ)` of `u`, with `ψ` its radial potential and `χ` a
  cutoff
* `scaledCutoff`: the dilated cutoff `x ↦ χ(x/R)`; its weighted derivative bound `‖Dχ(x)‖‖x‖` does
  not depend on `R`
* `truncationCutoff`: the standard bump dilated by `R`: equal to `1` on the ball of radius `R`,
  supported in the ball of radius `2R`
* `finiteEnergyTruncation`: the compact divergence-free truncation of `u` at radius `R`
* `truncationEnergyConstant`: the constant `2 + 1152C²`, with `C` the weighted derivative bound of
  the standard bump; it does not depend on the velocity or the radius

## Main results

* `radialPotential_smooth`: the radial potential of a smooth field is smooth
* `truncationCutoff_compact`: for `R > 0` the truncation cutoff is compactly supported
* `truncationCutoff_support`: for `R > 0` the truncation cutoff is supported in the ball of radius
  `2R`
* `finiteEnergyTruncation_divergence`: the truncation at radius `R` is divergence free
* `finiteEnergyTruncation_support`: the truncation at radius `R > 0` is supported in the ball of
  radius `2R`
* `finiteEnergyTruncation_eq`: the truncation at radius `R` equals `u` on the open ball of radius
  `R`
* `finiteEnergyTruncation_energy_bound`: for smooth divergence-free `u` in `L²` and `R > 0`, the
  truncation at radius `R` is in `L²` with energy at most `truncationEnergyConstant` times the
  energy of `u`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Theorem 1.1.
-/

public section

noncomputable section


open PDE (partialDeriv)
open Set MeasureTheory Filter EulerSmoothLimit EulerVectorCalculus
open PDE.Analysis (standardBump)
open scoped ContDiff Topology

namespace Euler.ComparatorBridge

open PDE (norm_partialDeriv_le_norm_fderiv partialDeriv_mul)

/-- The coordinate potential `−x × u(x)`. -/
@[expose] def negativeCrossPotential (u : ℝ^3 → ℝ^3) (i : Fin 3) (x : ℝ^3) : ℝ :=
  x (i + 2) * u x (i + 1) - x (i + 1) * u x (i + 2)

/-- The potential `−x × u(x)` of a smooth field is smooth. -/
private theorem negativeCrossPotential_smooth (u : ℝ^3 → ℝ^3)
    (hu : ContDiff ℝ ∞ u) (i : Fin 3) :
    ContDiff ℝ ∞ (negativeCrossPotential u i) := by
  have hc (j : Fin 3) : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ x j) :=
    (EuclideanSpace.proj j : ℝ^3 →L[ℝ] ℝ).contDiff
  exact ((hc _).mul ((hc _).comp hu)).sub ((hc _).mul ((hc _).comp hu))

/-- The product rule for the partial derivatives of `−x × u(x)`. -/
private theorem partialDeriv_negativeCrossPotential
    (u : ℝ^3 → ℝ^3) (hu : Differentiable ℝ u) (i j : Fin 3) (x : ℝ^3) :
    ∂[j] (negativeCrossPotential u i) x =
      (EuclideanSpace.single j (1 : ℝ) : ℝ^3) (i + 2) * u x (i + 1) +
      x (i + 2) * (fderiv ℝ u x (EuclideanSpace.single j 1)) (i + 1) -
      ((EuclideanSpace.single j (1 : ℝ) : ℝ^3) (i + 1) * u x (i + 2) +
      x (i + 1) * (fderiv ℝ u x (EuclideanSpace.single j 1)) (i + 2)) := by
  have hc (a : Fin 3) := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x a
  have hv (a : Fin 3) :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (u x) a).comp x (hu x).hasFDerivAt
  have hd := ((hc (i + 2)).mul (hv (i + 1))).sub
    ((hc (i + 1)).mul (hv (i + 2)))
  change HasFDerivAt (negativeCrossPotential u i) _ x at hd
  rw [partialDeriv, hd.fderiv]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    PiLp.proj_apply, smul_eq_mul, Function.comp_apply]
  ring

/-- The identity `curl(−x × u) = 2u + Du·x − (div u)·x`. -/
private theorem curl_negativeCrossPotential
    (u : ℝ^3 → ℝ^3) (hu : Differentiable ℝ u) (x : ℝ^3) :
    curl (negativeCrossPotential u) x =
      (2 : ℝ) • u x + fderiv ℝ u x x - divergence u x • x := by
  have hx : (∑ j : Fin 3, x j • (EuclideanSpace.single j 1 : ℝ^3)) = x := by
    simpa using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x
  have hd (i : Fin 3) : (fderiv ℝ u x x) i =
      ∑ j : Fin 3, x j * (fderiv ℝ u x (EuclideanSpace.single j 1)) i := by
    calc
      (fderiv ℝ u x x) i =
          (fderiv ℝ u x (∑ j : Fin 3, x j • EuclideanSpace.single j 1)) i := by rw [hx]
      _ = _ := by simp [map_sum, map_smul, smul_eq_mul]
  ext i
  fin_cases i <;>
    simp [curl_apply, partialDeriv_negativeCrossPotential u hu,
      divergence_eq_coordinate_sum, Fin.sum_univ_three, PiLp.sub_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hd] <;> ring

/-- The radial average `A(x) = ∫₀¹ t·u(tx) dt`, whose negative cross product with `x` is a vector
potential for `u`. -/
@[expose] def radialAverage (u : ℝ^3 → ℝ^3) (x : ℝ^3) : ℝ^3 :=
  ∫ t in (0 : ℝ)..1, t • u (t • x)

/-- For smooth `u`, the radial integrand `(x,t) ↦ t·u(tx)` is jointly smooth. -/
private theorem radialIntegrand_smooth (u : ℝ^3 → ℝ^3) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun xt : ℝ^3 × ℝ ↦ xt.2 • u (xt.2 • xt.1)) :=
  contDiff_snd.smul (hu.comp (contDiff_snd.smul contDiff_fst))

/-- The radial average of a smooth field is smooth. -/
private theorem radialAverage_smooth (u : ℝ^3 → ℝ^3) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (radialAverage u) :=
  PDE.Analysis.contDiff_intervalIntegral (radialIntegrand_smooth u hu) 0 1

/-- The `x`-derivative of the radial integrand is `t²·Du(tx)`. -/
private theorem radialIntegrand_parameterDerivative
    (u : ℝ^3 → ℝ^3) (hu : ContDiff ℝ ∞ u) (x : ℝ^3) (t : ℝ) :
    (fderiv ℝ (fun xt : ℝ^3 × ℝ ↦ xt.2 • u (xt.2 • xt.1)) (x, t)).comp
      (ContinuousLinearMap.inl ℝ ℝ^3 ℝ) = t ^ 2 • fderiv ℝ u (t • x) := by
  have hf := radialIntegrand_smooth u hu
  have hin : HasFDerivAt (fun y : ℝ^3 ↦ (y, t))
      (ContinuousLinearMap.inl ℝ ℝ^3 ℝ) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) t x)
  have hpartial := ((hf.differentiable (by simp)) (x, t)).hasFDerivAt.comp x hin
  have hscaled := (((hu.differentiable (by simp)) (t • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul t)).const_smul t
  have he : t • ((fderiv ℝ u (t • x)).comp (t • ContinuousLinearMap.id ℝ ℝ^3)) =
      t ^ 2 • fderiv ℝ u (t • x) := by
    ext y
    simp [smul_smul, pow_two]
  rw [he] at hscaled
  exact hpartial.unique hscaled

/-- Differentiation under the integral: `DA(x) = ∫₀¹ t²·Du(tx) dt`. -/
private theorem fderiv_radialAverage (u : ℝ^3 → ℝ^3) (hu : ContDiff ℝ ∞ u) (x : ℝ^3) :
    fderiv ℝ (radialAverage u) x = ∫ t in (0 : ℝ)..1, t ^ 2 • fderiv ℝ u (t • x) := by
  have h := PDE.Analysis.hasFDerivAt_intervalIntegral_of_contDiff
    ((radialIntegrand_smooth u hu).of_le (by simp)) 0 1 x
  change HasFDerivAt (radialAverage u) _ x at h
  rw [h.fderiv]
  apply intervalIntegral.integral_congr
  intro t _
  exact radialIntegrand_parameterDerivative u hu x t

/-- The integrand `t ↦ t²·Du(tx)` is continuous. -/
private theorem radialDerivative_continuous (u : ℝ^3 → ℝ^3) (hu : ContDiff ℝ ∞ u)
    (x : ℝ^3) : Continuous (fun t : ℝ ↦ t ^ 2 • fderiv ℝ u (t • x)) :=
  (continuous_id.pow 2).smul
    ((hu.fderiv_right (m := ∞) (by simp)).continuous.comp
      (continuous_id.smul continuous_const))

/-- The radial average of a divergence-free field is divergence free. -/
private theorem divergence_radialAverage (u : ℝ^3 → ℝ^3) (hu : ContDiff ℝ ∞ u)
    (hdiv : ∀ x, divergence u x = 0) (x : ℝ^3) :
    divergence (radialAverage u) x = 0 := by
  rw [divergence, ← coordinateTrace_eq_linearTrace, fderiv_radialAverage u hu]
  rw [← coordinateTrace.intervalIntegral_comp_comm
    ((radialDerivative_continuous u hu x).intervalIntegrable 0 1)]
  have he : (fun t : ℝ ↦ coordinateTrace (t ^ 2 • fderiv ℝ u (t • x))) = 0 := by
    funext t
    rw [map_smul, coordinateTrace_eq_linearTrace]
    change t ^ 2 • divergence u (t • x) = 0
    rw [hdiv, smul_zero]
  rw [he]
  exact intervalIntegral.integral_zero

/-- The radial homotopy identity `2A(x) + DA(x)·x = u(x)`, from differentiating `t²u(tx)`. -/
private theorem radialAverage_radial_identity
    (u : ℝ^3 → ℝ^3) (hu : ContDiff ℝ ∞ u) (x : ℝ^3) :
    (2 : ℝ) • radialAverage u x + fderiv ℝ (radialAverage u) x x = u x := by
  have hd : Continuous (fun t : ℝ ↦ (t ^ 2 • fderiv ℝ u (t • x)) x) :=
    (radialDerivative_continuous u hu x).clm_apply continuous_const
  have htime (t : ℝ) : HasDerivAt (fun r : ℝ ↦ r ^ 2 • u (r • x))
      ((2 * t) • u (t • x) + t ^ 2 • fderiv ℝ u (t • x) x) t := by
    have hspace := ((hu.differentiable (by simp)) (t • x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).smul_const x)
    convert! ((hasDerivAt_id t).pow 2).smul hspace using 1
    simp [Function.comp_apply, add_comm]
  have hv2 : Continuous (fun t : ℝ ↦ (2 * t) • u (t • x)) := by fun_prop
  have hd2 : Continuous (fun t : ℝ ↦ t ^ 2 • fderiv ℝ u (t • x) x) := by omega
  have hcont : Continuous (fun t : ℝ ↦
      (2 * t) • u (t • x) + t ^ 2 • fderiv ℝ u (t • x) x) := by
    exact hv2.add hd2
  have ht : (∫ t in (0 : ℝ)..1,
      (2 * t) • u (t • x) + t ^ 2 • fderiv ℝ u (t • x) x) =
      (1 : ℝ) ^ 2 • u ((1 : ℝ) • x) - (0 : ℝ) ^ 2 • u ((0 : ℝ) • x) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ htime t)
      (hcont.intervalIntegrable 0 1)
  have hi : (∫ t in (0 : ℝ)..1,
      (2 * t) • u (t • x) + t ^ 2 • fderiv ℝ u (t • x) x) =
      (2 : ℝ) • radialAverage u x + fderiv ℝ (radialAverage u) x x := by
    rw [intervalIntegral.integral_add (hv2.intervalIntegrable 0 1) (hd2.intervalIntegrable 0 1),
      fderiv_radialAverage u hu,
      ContinuousLinearMap.intervalIntegral_apply
        ((radialDerivative_continuous u hu x).intervalIntegrable 0 1)]
    congr 1
    change (∫ t in (0 : ℝ)..1, (2 * t) • u (t • x)) =
      (2 : ℝ) • (∫ t in (0 : ℝ)..1, t • u (t • x))
    rw [← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro t _
    simp [smul_smul]
  rw [hi] at ht
  simpa using ht

/-- The radial vector potential `−x × A(x)`, in the curl convention of the development. -/
@[expose] def radialPotential (u : ℝ^3 → ℝ^3) : Fin 3 → ℝ^3 → ℝ :=
  negativeCrossPotential (radialAverage u)

/-- The radial potential of a smooth field is smooth. -/
private theorem radialPotential_smooth (u : ℝ^3 → ℝ^3) (hu : ContDiff ℝ ∞ u)
    (i : Fin 3) : ContDiff ℝ ∞ (radialPotential u i) :=
  negativeCrossPotential_smooth _ (radialAverage_smooth u hu) i

/-- The curl of the radial potential of a smooth divergence-free field is the field. -/
private theorem curl_radialPotential (u : ℝ^3 → ℝ^3) (hu : ContDiff ℝ ∞ u)
    (hdiv : ∀ x, divergence u x = 0) (x : ℝ^3) :
    curl (radialPotential u) x = u x := by
  rw [radialPotential, curl_negativeCrossPotential _
    ((radialAverage_smooth u hu).differentiable (by simp)),
    divergence_radialAverage u hu hdiv, zero_smul, sub_zero]
  exact radialAverage_radial_identity u hu x

/-- The truncation `curl(χψ)` of `u`, with `ψ` its radial potential and `χ` a cutoff. -/
@[expose] def potentialTruncation (u : ℝ^3 → ℝ^3) (χ : ℝ^3 → ℝ) : ℝ^3 → ℝ^3 :=
  curl (fun i x ↦ χ x * radialPotential u i x)

/-- The truncation of a smooth field by a smooth cutoff is smooth. -/
private theorem potentialTruncation_smooth (u : ℝ^3 → ℝ^3) (hu : ContDiff ℝ ∞ u)
    (χ : ℝ^3 → ℝ) (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (potentialTruncation u χ) :=
  contDiff_curl _ (fun i ↦ hχ.mul (radialPotential_smooth u hu i))

/-- The truncation is divergence free. -/
private theorem potentialTruncation_divergence (u : ℝ^3 → ℝ^3) (hu : ContDiff ℝ ∞ u)
    (χ : ℝ^3 → ℝ) (hχ : ContDiff ℝ ∞ χ) (x : ℝ^3) :
    divergence (potentialTruncation u χ) x = 0 :=
  divergence_curl _ (fun i ↦ hχ.mul (radialPotential_smooth u hu i)) x

/-- The truncation is supported in the support of the cutoff. -/
private theorem potentialTruncation_support (u : ℝ^3 → ℝ^3) (χ : ℝ^3 → ℝ) :
    tsupport (potentialTruncation u χ) ⊆ tsupport χ :=
  tsupport_curl_subset _ _ (isClosed_tsupport χ)
    (fun _ ↦ tsupport_mul_subset_left)

/-- A compactly supported cutoff gives a compactly supported truncation. -/
private theorem potentialTruncation_compact (u : ℝ^3 → ℝ^3) (χ : ℝ^3 → ℝ)
    (hχ : HasCompactSupport χ) : HasCompactSupport (potentialTruncation u χ) :=
  hχ.of_isClosed_subset (isClosed_tsupport _) (potentialTruncation_support u χ)

/-- Where the cutoff is `1` near `x`, the truncation equals `u` at `x`. -/
private theorem potentialTruncation_eq (u : ℝ^3 → ℝ^3) (hu : ContDiff ℝ ∞ u)
    (hdiv : ∀ x, divergence u x = 0) (χ : ℝ^3 → ℝ) (x : ℝ^3)
    (hχ : χ =ᶠ[𝓝 x] 1) : potentialTruncation u χ x = u x := by
  have he (i : Fin 3) : (fun y ↦ χ y * radialPotential u i y) =ᶠ[𝓝 x]
      radialPotential u i := by
    filter_upwards [hχ] with y hy
    simp only [hy, Pi.one_apply, one_mul]
  exact (curl_congr_nhds _ _ x he).trans (curl_radialPotential u hu hdiv x)

/-- The product rule `curl(χψ)ᵢ = χ·(curl ψ)ᵢ + ∂_{i+1}χ·ψ_{i+2} − ∂_{i+2}χ·ψ_{i+1}`. -/
private theorem curl_mul_apply (χ : ℝ^3 → ℝ) (ψ : Fin 3 → ℝ^3 → ℝ)
    (hχ : Differentiable ℝ χ) (hψ : ∀ i, Differentiable ℝ (ψ i))
    (x : ℝ^3) (i : Fin 3) :
    curl (fun j y ↦ χ y * ψ j y) x i = χ x * curl ψ x i +
      ∂[i + 1] χ x * ψ (i + 2) x -
      ∂[i + 2] χ x * ψ (i + 1) x := by
  simp only [curl_apply, partialDeriv_mul (hχ x) (hψ _ x)]
  ring

/-- Each component of the radial potential is at most `2‖x‖‖A(x)‖`. -/
private theorem norm_radialPotential_le (u : ℝ^3 → ℝ^3) (i : Fin 3) (x : ℝ^3) :
    ‖radialPotential u i x‖ ≤ 2 * ‖x‖ * ‖radialAverage u x‖ := by
  have hprod (j k : Fin 3) : ‖x j * radialAverage u x k‖ ≤
      ‖x‖ * ‖radialAverage u x‖ := by
    rw [norm_mul]
    exact mul_le_mul (PiLp.norm_apply_le x j) (PiLp.norm_apply_le (radialAverage u x) k)
      (norm_nonneg _) (norm_nonneg _)
  exact (norm_sub_le _ _).trans (by grind)

/-- The truncation error satisfies `‖curl(χψ) − χu‖ ≤ 12‖Dχ(x)‖‖x‖‖A(x)‖`, with no derivative of
`u` in the bound. -/
private theorem potentialTruncation_error_bound
    (u : ℝ^3 → ℝ^3) (hu : ContDiff ℝ ∞ u) (hdiv : ∀ x, divergence u x = 0)
    (χ : ℝ^3 → ℝ) (hχ : ContDiff ℝ ∞ χ) (x : ℝ^3) :
    ‖potentialTruncation u χ x - χ x • u x‖ ≤
      12 * ‖fderiv ℝ χ x‖ * ‖x‖ * ‖radialAverage u x‖ := by
  have he (i : Fin 3) : (potentialTruncation u χ x - χ x • u x) i =
      ∂[i + 1] χ x * radialPotential u (i + 2) x -
      ∂[i + 2] χ x * radialPotential u (i + 1) x := by
    simp only [potentialTruncation, curl_mul_apply χ _ (hχ.differentiable (by simp))
      (fun j ↦ (radialPotential_smooth u hu j).differentiable (by simp)),
      curl_radialPotential u hu hdiv, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hp (i j : Fin 3) :
      ‖∂[i] χ x * radialPotential u j x‖ ≤ ‖fderiv ℝ χ x‖ * (2 * ‖x‖ * ‖radialAverage u x‖) := by
    rw [norm_mul]
    exact mul_le_mul (norm_partialDeriv_le_norm_fderiv i χ x) (norm_radialPotential_le u j x)
      (norm_nonneg _) (norm_nonneg _)
  calc
    ‖potentialTruncation u χ x - χ x • u x‖ ≤
        ∑ i : Fin 3, ‖(potentialTruncation u χ x - χ x • u x) i‖ :=
      PiLp.norm_le_sum_norm _
    _ ≤ ∑ _i : Fin 3, 4 * ‖fderiv ℝ χ x‖ * ‖x‖ * ‖radialAverage u x‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [he]
      exact (norm_sub_le _ _).trans (by grind)
    _ = _ := by simp; ring

/-- If `|χ| ≤ 1` and `‖Dχ(x)‖‖x‖ ≤ C`, the truncation is at most `‖u(x)‖ + 12C‖A(x)‖`. -/
private theorem potentialTruncation_norm_bound
    (u : ℝ^3 → ℝ^3) (hu : ContDiff ℝ ∞ u) (hdiv : ∀ x, divergence u x = 0)
    (χ : ℝ^3 → ℝ) (hχ : ContDiff ℝ ∞ χ) (C : ℝ)
    (hχbound : ∀ x, ‖χ x‖ ≤ 1)
    (hderiv : ∀ x, ‖fderiv ℝ χ x‖ * ‖x‖ ≤ C) (x : ℝ^3) :
    ‖potentialTruncation u χ x‖ ≤ ‖u x‖ + 12 * C * ‖radialAverage u x‖ := by
  have herror := potentialTruncation_error_bound u hu hdiv χ hχ x
  have hmain : ‖χ x • u x‖ ≤ ‖u x‖ := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right (hχbound x) (norm_nonneg _)).trans_eq (one_mul _)
  have hsplit := norm_le_norm_sub_add (potentialTruncation u χ x) (χ x • u x)
  have hscale := mul_le_mul_of_nonneg_right (hderiv x) (norm_nonneg (radialAverage u x))
  nlinarith

/-- For `u` in `L²` and a compactly supported cutoff with `|χ| ≤ 1` and `‖Dχ(x)‖‖x‖ ≤ C`, the
truncation is in `L²` with energy at most `(2 + 1152C²)` times the energy of `u`. -/
private theorem potentialTruncation_energy_bound
    (u : ℝ^3 → ℝ^3) (hu : ContDiff ℝ ∞ u) (hdiv : ∀ x, divergence u x = 0)
    (huL2 : MemLp u 2 volume) (χ : ℝ^3 → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχcompact : HasCompactSupport χ) (C : ℝ)
    (hχbound : ∀ x, ‖χ x‖ ≤ 1)
    (hderiv : ∀ x, ‖fderiv ℝ χ x‖ * ‖x‖ ≤ C) :
    MemLp (potentialTruncation u χ) 2 volume ∧
      (∫ x : ℝ^3, ‖potentialTruncation u χ x‖ ^ 2) ≤
        (2 + 1152 * C ^ 2) * (∫ x : ℝ^3, ‖u x‖ ^ 2) := by
  have hw : MemLp (potentialTruncation u χ) 2 volume :=
    (potentialTruncation_smooth u hu χ hχ).continuous.memLp_of_hasCompactSupport
      (potentialTruncation_compact u χ hχcompact)
  have hui : Integrable (fun x : ℝ^3 ↦ ‖u x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm huL2.aestronglyMeasurable).mp huL2
  have hwi : Integrable (fun x : ℝ^3 ↦ ‖potentialTruncation u χ x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mp hw
  obtain ⟨hB, hBE⟩ := radial_average_memLp_and_energy u hu.continuous huL2
  change MemLp (radialAverage u) 2 volume at hB
  change (∫ x : ℝ^3, ‖radialAverage u x‖ ^ 2) ≤ 4 * (∫ x : ℝ^3, ‖u x‖ ^ 2) at hBE
  have hBi : Integrable (fun x : ℝ^3 ↦ ‖radialAverage u x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hB.aestronglyMeasurable).mp hB
  have hp (x : ℝ^3) : ‖potentialTruncation u χ x‖ ^ 2 ≤
      2 * ‖u x‖ ^ 2 + 288 * C ^ 2 * ‖radialAverage u x‖ ^ 2 := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) (potentialTruncation_norm_bound
      u hu hdiv χ hχ C hχbound hderiv x) 2
    nlinarith [sq_nonneg (‖u x‖ - 12 * C * ‖radialAverage u x‖)]
  refine ⟨hw, ?_⟩
  calc
    (∫ x : ℝ^3, ‖potentialTruncation u χ x‖ ^ 2) ≤
        ∫ x : ℝ^3, 2 * ‖u x‖ ^ 2 + 288 * C ^ 2 * ‖radialAverage u x‖ ^ 2 :=
      integral_mono hwi ((hui.const_mul 2).add (hBi.const_mul (288 * C ^ 2))) hp
    _ = 2 * (∫ x : ℝ^3, ‖u x‖ ^ 2) +
        288 * C ^ 2 * (∫ x : ℝ^3, ‖radialAverage u x‖ ^ 2) := by
      rw [integral_add (hui.const_mul 2) (hBi.const_mul (288 * C ^ 2)),
        integral_const_mul, integral_const_mul]
    _ ≤ (2 + 1152 * C ^ 2) * (∫ x : ℝ^3, ‖u x‖ ^ 2) := by nlinarith

/-- The dilated cutoff `x ↦ χ(x/R)`; its weighted derivative bound `‖Dχ(x)‖‖x‖` does not depend
on `R`. -/
def scaledCutoff (χ : ℝ^3 → ℝ) (R : ℝ) (x : ℝ^3) : ℝ := χ (R⁻¹ • x)

/-- A dilated smooth cutoff is smooth. -/
private theorem scaledCutoff_smooth (χ : ℝ^3 → ℝ) (hχ : ContDiff ℝ ∞ χ) (R : ℝ) :
    ContDiff ℝ ∞ (scaledCutoff χ R) :=
  hχ.comp (contDiff_id.const_smul R⁻¹)

/-- A dilated compactly supported cutoff with `R ≠ 0` is compactly supported. -/
private theorem scaledCutoff_compact (χ : ℝ^3 → ℝ) (hχ : HasCompactSupport χ)
    (R : ℝ) (hR : R ≠ 0) : HasCompactSupport (scaledCutoff χ R) :=
  hχ.comp_smul (inv_ne_zero hR)

/-- Dilation preserves the weighted derivative bound `‖Dχ(x)‖‖x‖ ≤ C`. -/
private theorem scaledCutoff_derivative_position_bound
    (χ : ℝ^3 → ℝ) (C : ℝ)
    (hC : ∀ x, ‖fderiv ℝ χ x‖ * ‖x‖ ≤ C) (R : ℝ) (x : ℝ^3) :
    ‖fderiv ℝ (scaledCutoff χ R) x‖ * ‖x‖ ≤ C := by
  have hd : fderiv ℝ (scaledCutoff χ R) x = R⁻¹ • fderiv ℝ χ (R⁻¹ • x) :=
    fderiv_comp_smul (f := χ) R⁻¹
  rw [hd, norm_smul]
  convert hC (R⁻¹ • x) using 1
  simp [norm_smul]
  ring

/-- A smooth compactly supported cutoff has a finite weighted derivative bound `‖Dχ(x)‖‖x‖ ≤ C`. -/
private theorem exists_derivative_position_bound (χ : ℝ^3 → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχcompact : HasCompactSupport χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖fderiv ℝ χ x‖ * ‖x‖ ≤ C := by
  have hcompact : HasCompactSupport (fun x : ℝ^3 ↦ ‖fderiv ℝ χ x‖ * ‖x‖) :=
    (hχcompact.fderiv ℝ).norm.mul_right
  have hcont : Continuous (fun x : ℝ^3 ↦ ‖fderiv ℝ χ x‖ * ‖x‖) :=
    (hχ.fderiv_right (m := ∞) (by simp)).continuous.norm.mul continuous_norm
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuous hcont
  have hb (x : ℝ^3) : ‖fderiv ℝ χ x‖ * ‖x‖ ≤ C := by
    simpa only [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using hC x
  exact ⟨C, by simpa using hb 0, hb⟩

/-- The standard bump, equal to `1` on the unit ball and supported in the ball of radius `2`,
dilated by `R`: it equals `1` on the ball of radius `R` and is supported in the ball of radius
`2R`. -/
def truncationCutoff (R : ℝ) : ℝ^3 → ℝ := scaledCutoff (standardBump 3) R

/-- The truncation cutoff is smooth. -/
theorem truncationCutoff_smooth (R : ℝ) : ContDiff ℝ ∞ (truncationCutoff R) :=
  scaledCutoff_smooth _ (standardBump 3).contDiff R

/-- The truncation cutoff is at most `1`. -/
private theorem truncationCutoff_norm_le (R : ℝ) (x : ℝ^3) : ‖truncationCutoff R x‖ ≤ 1 := by
  change ‖standardBump 3 (R⁻¹ • x)‖ ≤ 1
  rw [Real.norm_of_nonneg (standardBump 3).nonneg]
  exact (standardBump 3).le_one

/-- For `R > 0` the truncation cutoff is compactly supported. -/
private theorem truncationCutoff_compact (R : ℝ) (hR : 0 < R) :
    HasCompactSupport (truncationCutoff R) :=
  scaledCutoff_compact _ (standardBump 3).hasCompactSupport R hR.ne'

/-- For `R > 0` the truncation cutoff is supported in the ball of radius `2R`. -/
private theorem truncationCutoff_support (R : ℝ) (hR : 0 < R) :
    tsupport (truncationCutoff R) ⊆ Metric.closedBall 0 (2 * R) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  have hz : R⁻¹ • x ∈ Function.support (standardBump 3 : ℝ^3 → ℝ) := hx
  rw [(standardBump 3).support_eq] at hz
  have hn : R⁻¹ * ‖x‖ < 2 := by
    simpa only [standardBump, mem_ball_zero_iff, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hR.le)] using hz
  have hxR : ‖x‖ < 2 * R := by
    rw [← div_eq_inv_mul] at hn
    exact (div_lt_iff₀ hR).mp hn
  exact mem_closedBall_zero_iff.mpr hxR.le

/-- For `‖x‖ < R` the truncation cutoff is `1` near `x`. -/
private theorem truncationCutoff_eventually_one (R : ℝ) (hR : 0 < R) (x : ℝ^3)
    (hx : ‖x‖ < R) : truncationCutoff R =ᶠ[𝓝 x] 1 := by
  have hz : R⁻¹ • x ∈ Metric.ball (0 : ℝ^3) (standardBump 3).rIn := by
    change ‖R⁻¹ • x - 0‖ < 1
    rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
      ← div_eq_inv_mul, div_lt_one hR]
    exact hx
  have hp := (standardBump 3).eventuallyEq_one_of_mem_ball hz
  have hscale : Continuous (fun y : ℝ^3 ↦ R⁻¹ • y) := continuous_id.const_smul R⁻¹
  exact hp.comp_tendsto hscale.continuousAt

/-- The compact divergence-free truncation of `u` at radius `R`. -/
def finiteEnergyTruncation (u : ℝ^3 → ℝ^3) (R : ℝ) : ℝ^3 → ℝ^3 :=
  potentialTruncation u (truncationCutoff R)

/-- The truncation at radius `R` is divergence free. -/
theorem finiteEnergyTruncation_divergence
    (u : ℝ^3 → ℝ^3) (hu : ContDiff ℝ ∞ u) (R : ℝ) (x : ℝ^3) :
    divergence (finiteEnergyTruncation u R) x = 0 :=
  potentialTruncation_divergence u hu _ (truncationCutoff_smooth R) x

/-- The truncation at radius `R > 0` is supported in the ball of radius `2R`. -/
theorem finiteEnergyTruncation_support (u : ℝ^3 → ℝ^3) (R : ℝ) (hR : 0 < R) :
    tsupport (finiteEnergyTruncation u R) ⊆ Metric.closedBall 0 (2 * R) :=
  (potentialTruncation_support u _).trans (truncationCutoff_support R hR)

/-- The truncation at radius `R` equals `u` on the open ball of radius `R`. -/
theorem finiteEnergyTruncation_eq
    (u : ℝ^3 → ℝ^3) (hu : ContDiff ℝ ∞ u) (hdiv : ∀ x, divergence u x = 0)
    (R : ℝ) (hR : 0 < R) (x : ℝ^3) (hx : ‖x‖ < R) :
    finiteEnergyTruncation u R x = u x :=
  potentialTruncation_eq u hu hdiv _ x (truncationCutoff_eventually_one R hR x hx)

private theorem unitTruncationBump_derivative_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖fderiv ℝ (standardBump 3 : ℝ^3 → ℝ) x‖ * ‖x‖ ≤ C :=
  exists_derivative_position_bound _ (standardBump 3).contDiff (standardBump 3).hasCompactSupport

/-- The constant `2 + 1152C²`, with `C` the weighted derivative bound of the standard bump; it does
not depend on the velocity or the radius. -/
def truncationEnergyConstant : ℝ := 2 + 1152 * unitTruncationBump_derivative_bound.choose ^ 2

/-- The truncation energy constant `2 + 1152C²` is nonnegative. -/
theorem truncationEnergyConstant_nonneg : 0 ≤ truncationEnergyConstant := by cas

/-- For smooth divergence-free `u` in `L²` and `R > 0`, the truncation at radius `R` is in `L²`
with energy at most `truncationEnergyConstant` times the energy of `u`. -/
theorem finiteEnergyTruncation_energy_bound
    (u : ℝ^3 → ℝ^3) (hu : ContDiff ℝ ∞ u) (hdiv : ∀ x, divergence u x = 0)
    (huL2 : MemLp u 2 volume) (R : ℝ) (hR : 0 < R) :
    MemLp (finiteEnergyTruncation u R) 2 volume ∧
      (∫ x : ℝ^3, ‖finiteEnergyTruncation u R x‖ ^ 2) ≤
        truncationEnergyConstant * (∫ x : ℝ^3, ‖u x‖ ^ 2) := by
  apply potentialTruncation_energy_bound u hu hdiv huL2 _ (truncationCutoff_smooth R)
    (truncationCutoff_compact R hR) unitTruncationBump_derivative_bound.choose
    (truncationCutoff_norm_le R)
  exact scaledCutoff_derivative_position_bound _ _
    unitTruncationBump_derivative_bound.choose_spec.2 R

end Euler.ComparatorBridge
