/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.FDeriv.WithLp

import Core.Calculus.SpatialCurl
public import Euler.Analysis.Smooth.Limit
public import PDE.FDeriv.PartialDeriv
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Coordinate curl, vector potentials and linear data

The coordinate derivative `∂ᵢ f` and the curl of a vector potential `ψ`, `(curl ψ)ᵢ = ∂_{i+1}
ψ_{i+2} - ∂_{i+2} ψ_{i+1}`, agree with `Core.SpatialCurl.curl` for differentiable potentials
(`curl_eq_spatialCurl_curl`). The curl is divergence free, local, preserves support, and maps even
potentials to odd fields. The potential `-(1/3) a × L a` has curl `L a` for trace-free `L`; this is
the base datum (5.1) of §5.1 before the cutoff is applied.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 16.1.
-/

public section

noncomputable section

section

namespace EulerVectorCalculus

open PDE (partialDeriv)
open EulerSmoothLimit
open scoped ContDiff

/-- The three-dimensional curl of a vector potential in standard coordinates. -/
@[expose] def curl (ψ : Fin 3 → ℝ^3 → ℝ) (x : ℝ^3) : ℝ^3 :=
  (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm
    (fun i ↦ ∂[i + 1] (ψ (i + 2)) x - ∂[i + 2] (ψ (i + 1)) x)

/-- The `i`-th component of the curl is `∂_{i+1} ψ_{i+2} - ∂_{i+2} ψ_{i+1}`, indices mod 3. -/
@[simp] theorem curl_apply (ψ : Fin 3 → ℝ^3 → ℝ) (x : ℝ^3) (i : Fin 3) :
    curl ψ x i = ∂[i + 1] (ψ (i + 2)) x - ∂[i + 2] (ψ (i + 1)) x := by rfl

/-- For differentiable potentials, componentwise curl agrees with the Jacobian curl. -/
private theorem curl_eq_spatialCurl_curl (ψ : Fin 3 → ℝ^3 → ℝ) (hψ : ∀ i, Differentiable ℝ (ψ i)) :
    curl ψ = Core.SpatialCurl.curl
      (fun x ↦ (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm (fun i ↦ ψ i x)) := by
  have hA : Differentiable ℝ
      (fun x ↦ (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm (fun i ↦ ψ i x)) :=
    (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm.differentiable.comp
      (differentiable_pi.mpr hψ)
  funext x
  ext i
  rw [Core.SpatialCurl.curl_apply (hA x)]
  rfl

/-- The curl of a smooth potential is smooth. -/
theorem contDiff_curl (ψ : Fin 3 → ℝ^3 → ℝ) (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) :
    ContDiff ℝ ∞ (curl ψ) := by
  rw [curl_eq_spatialCurl_curl ψ (fun i ↦ (hψ i).differentiable (by simp))]
  exact Core.SpatialCurl.contDiff_curl
    ((EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm.contDiff.comp
      (contDiff_pi.mpr hψ)) (by simp)

/-- `div curl ψ = 0` for smooth potentials. -/
theorem divergence_curl (ψ : Fin 3 → ℝ^3 → ℝ)
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (x : ℝ^3) : divergence (curl ψ) x = 0 := by
  rw [curl_eq_spatialCurl_curl ψ (fun i ↦ (hψ i).differentiable (by simp)),
    divergence_eq_coordinate_sum]
  apply Core.SpatialCurl.divergence_curl
  exact (((EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm.contDiff.comp
    (contDiff_pi.mpr hψ)).of_le (by simp)).contDiffAt

/-- The curl is supported in any closed set containing the supports of the potential components. -/
theorem tsupport_curl_subset (ψ : Fin 3 → ℝ^3 → ℝ) (K : Set ℝ^3)
    (hK : IsClosed K) (hψ : ∀ i, tsupport (ψ i) ⊆ K) :
    tsupport (curl ψ) ⊆ K := by
  apply closure_minimal _ hK
  intro x hx
  by_contra hnot
  have hzero : curl ψ x = 0 := by
    ext i
    have hp (a b : Fin 3) : ∂[b] (ψ a) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦
        hnot (hψ a (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single b 1) h))
    simp only [curl_apply, hp, sub_self, PiLp.zero_apply]
  exact hx hzero

/-- Coordinate derivatives of even functions are odd. -/
private theorem partialDeriv_odd_of_even (f : ℝ^3 → ℝ) (hf : Differentiable ℝ f)
    (heven : ∀ x, f (-x) = f x) (i : Fin 3) (x : ℝ^3) :
    ∂[i] f (-x) = -∂[i] f x := by
  have he : (fun y ↦ f (-y)) = f := funext heven
  have hd : HasFDerivAt (fun y ↦ f (-y))
      ((fderiv ℝ f (-x)).comp (-ContinuousLinearMap.id ℝ ℝ^3)) x :=
    (hf (-x)).hasFDerivAt.comp x (hasFDerivAt_id x).neg
  have hv := congrArg (fun A : ℝ^3 →L[ℝ] ℝ ↦ A (EuclideanSpace.single i 1)) hd.fderiv
  rw [he] at hv
  simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
    map_neg] at hv
  exact neg_eq_iff_eq_neg.mp hv.symm

/-- The curl of an even potential is odd. -/
theorem odd_curl_of_even (ψ : Fin 3 → ℝ^3 → ℝ)
    (hψ : ∀ i, Differentiable ℝ (ψ i)) (heven : ∀ i x, ψ i (-x) = ψ i x) (x : ℝ^3) :
    curl ψ (-x) = -curl ψ x := by
  ext i
  simp only [curl_apply, PiLp.neg_apply,
    partialDeriv_odd_of_even _ (hψ _) (heven _) _ _]
  ring

/-- The vector potential `-x × (L x) / 3` in cyclic coordinates. -/
@[expose] def linearPotential (L : ℝ^3 →L[ℝ] ℝ^3) (i : Fin 3) (x : ℝ^3) : ℝ :=
  (-1 / 3 : ℝ) * (x (i + 1) * (L x) (i + 2) - x (i + 2) * (L x) (i + 1))

/-- The linear potential is smooth. -/
theorem contDiff_linearPotential (L : ℝ^3 →L[ℝ] ℝ^3) (i : Fin 3) :
    ContDiff ℝ ∞ (linearPotential L i) := by
  have hc (j : Fin 3) : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ x j) :=
    (EuclideanSpace.proj j : ℝ^3 →L[ℝ] ℝ).contDiff
  have hL (j : Fin 3) : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ L x j) := (hc j).comp L.contDiff
  exact contDiff_const.mul (((hc _).mul (hL _)).sub ((hc _).mul (hL _)))

/-- The linear potential is even. -/
theorem linearPotential_even (L : ℝ^3 →L[ℝ] ℝ^3) (i : Fin 3) (x : ℝ^3) :
    linearPotential L i (-x) = linearPotential L i x := by cas

/-- Explicit coordinate derivatives of the linear potential. -/
private theorem partialDeriv_linearPotential (L : ℝ^3 →L[ℝ] ℝ^3) (i j : Fin 3)
    (x : ℝ^3) :
    ∂[j] (linearPotential L i) x =
      -((EuclideanSpace.single j (1 : ℝ) : ℝ^3) (i + 1) * (L x) (i + 2) +
        x (i + 1) * (L (EuclideanSpace.single j 1)) (i + 2) -
        ((EuclideanSpace.single j (1 : ℝ) : ℝ^3) (i + 2) * (L x) (i + 1) +
        x (i + 2) * (L (EuclideanSpace.single j 1)) (i + 1))) / 3 := by
  have hc (a : Fin 3) := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x a
  have hL (a : Fin 3) := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (L x) a).comp x L.hasFDerivAt
  have hd := (((hc (i + 1)).mul (hL (i + 2))).sub
    ((hc (i + 2)).mul (hL (i + 1)))).const_mul (-1 / 3 : ℝ)
  change HasFDerivAt (linearPotential L i) _ x at hd
  unfold partialDeriv
  rw [hd.fderiv]
  simp only [sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, Function.comp_apply, PiLp.proj_apply, smul_eq_mul]
  ring

/-- `curl(-(1/3) a × L a) = L a - (tr L / 3) a`. -/
private theorem curl_linearPotential (L : ℝ^3 →L[ℝ] ℝ^3) (x : ℝ^3) :
    curl (linearPotential L) x = L x -
      (LinearMap.trace ℝ ℝ^3 L.toLinearMap / 3) • x := by
  have hx : (∑ j : Fin 3, x j • (EuclideanSpace.single j 1 : ℝ^3)) = x := by
    simpa using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x
  have hL (i : Fin 3) : (L x) i =
      ∑ j : Fin 3, x j * (L (EuclideanSpace.single j 1)) i := by
    nth_rw 1 [← hx]
    simp [map_sum, map_smul, smul_eq_mul]
  rw [← coordinateTrace_eq_linearTrace]
  ext i
  fin_cases i <;>
    simp [curl_apply, partialDeriv_linearPotential, coordinateTrace,
      Fin.sum_univ_three, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, hL] <;> ring

/-- For trace-free `L`, the linear potential has curl `L a`. -/
theorem curl_linearPotential_of_trace_zero (L : ℝ^3 →L[ℝ] ℝ^3)
    (hL : LinearMap.trace ℝ ℝ^3 L.toLinearMap = 0) (x : ℝ^3) :
    curl (linearPotential L) x = L x := by
  rw [curl_linearPotential, hL, zero_div, zero_smul, sub_zero]

/-- The curl at `x` depends only on the germ of the potential at `x`. -/
theorem curl_congr_nhds (ψ φ : Fin 3 → ℝ^3 → ℝ) (x : ℝ^3)
    (h : ∀ i, ψ i =ᶠ[nhds x] φ i) : curl ψ x = curl φ x := by
  ext i
  simp only [curl_apply, partialDeriv, (h (i + 2)).fderiv_eq,
    (h (i + 1)).fderiv_eq]

end EulerVectorCalculus

end

end
