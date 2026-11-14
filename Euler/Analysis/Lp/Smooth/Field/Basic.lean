/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.ContDiff.Bounds

public import Euler.Analysis.Lp.Smooth.Approximation

/-!
# Smooth square-integrable fields

A `SmoothL2Field` is a smooth field on `R³` all of whose derivatives are square integrable. Its
translation orbit `a ↦ A(· + a)` in L² is smooth, with derivatives the L² classes of the ordinary
derivatives and the norm of the `n`-th derivative at most the L² norm of the `n`-th jet. This is how
the Sobolev spaces of §3.6 are realized as spaces with a smooth translation action.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace EulerLpTranslation

open MeasureTheory Euler.LpDerivative Filter
open scoped ContDiff Topology

universe u

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Translation commutes with currying a derivative field. -/
private theorem derivativeMap_translation (D : L2Space (ℝ^3 →L[ℝ] V)) (a : ℝ^3) :
    derivativeMap volume (translation a D) =
      (translation a).toContinuousLinearMap.comp (derivativeMap volume D) := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  filter_upwards [derivativeMap_ae volume (translation a D) v, translation_ae a D,
    translation_ae a (derivativeMap volume D v),
    (measurePreserving_add_right (volume : Measure ℝ^3) a).quasiMeasurePreserving.ae
      (derivativeMap_ae volume D v)] with x hm ht hv hd
  change derivativeMap volume (translation a D) v x = translation a (derivativeMap volume D v) x
  rw [hm, ht, hv, hd]

/-- A smooth field on space whose derivative tensors of every order are square integrable. -/
structure SmoothL2Field (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  /-- The field. -/
  field : ℝ^3 → V
  /-- The field is smooth. -/
  smooth : ContDiff ℝ ∞ field
  /-- Every derivative tensor is square integrable. -/
  integrable : ∀ n : ℕ, MemLp (iteratedFDeriv ℝ n field) 2 volume

namespace SmoothL2Field

/-- The field of a smooth L² field is square integrable. -/
theorem memLp (A : SmoothL2Field V) : MemLp A.field 2 volume :=
  (A.integrable 0).congr_norm A.smooth.continuous.aestronglyMeasurable
    (Eventually.of_forall (fun _ ↦ norm_iteratedFDeriv_zero))

/-- The L² class of the field. -/
@[expose] def toLp (A : SmoothL2Field V) : L2Space V := A.memLp.toLp A.field

/-- The L² class agrees almost everywhere with the field. -/
theorem toLp_ae (A : SmoothL2Field V) : A.toLp =ᵐ[volume] A.field := A.memLp.coeFn_toLp

/-- The L² class of the `n`-th derivative. -/
@[expose] def jetLp (A : SmoothL2Field V) (n : ℕ) : L2Space (ℝ^3 [×n]→L[ℝ] V) :=
  (A.integrable n).toLp (iteratedFDeriv ℝ n A.field)

/-- The derivative field, again a smooth L² field. -/
@[expose] def derivative (A : SmoothL2Field V) : SmoothL2Field (ℝ^3 →L[ℝ] V) where
  field := fderiv ℝ A.field
  smooth := A.smooth.fderiv_right (m := ∞) (by simp)
  integrable n := (A.integrable (n + 1)).congr_norm
    ((A.smooth.fderiv_right (m := ∞) (by simp)).continuous_iteratedFDeriv
        (by simp)).aestronglyMeasurable
    (Eventually.of_forall (fun x ↦ norm_iteratedFDeriv_fderiv.symm))

/-- The translation orbit is differentiable, with derivative the translated derivative field. -/
theorem translation_hasFDerivAt (A : SmoothL2Field V) (a : ℝ^3) :
    HasFDerivAt (fun b : ℝ^3 ↦ translation b A.toLp)
      (derivativeMap volume (translation a A.derivative.toLp)) a := by
  rw [derivativeMap_translation]
  exact translation_hasFDerivAt_all A.toLp (derivativeMap volume A.derivative.toLp)
    (smooth_hasFDerivAt A.field A.smooth A.memLp A.derivative.memLp) a

/-- The Fréchet derivative of the translation orbit. -/
theorem translation_fderiv (A : SmoothL2Field V) :
    fderiv ℝ (fun a : ℝ^3 ↦ translation a A.toLp) =
      fun a ↦ derivativeBundling volume (translation a A.derivative.toLp) :=
  funext (fun a ↦ (A.translation_hasFDerivAt a).fderiv)

/-- Induction on the order for the smoothness of the translation orbit. -/
private theorem contDiff_translation_nat (n : ℕ) :
    ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] (A : SmoothL2Field V),
      ContDiff ℝ n (fun a : ℝ^3 ↦ translation a A.toLp) := by
  induction n with
  | zero =>
    intro V _ _ A
    exact contDiff_zero.mpr (translation_continuous A.toLp)
  | succ n ih =>
    intro V _ _ A
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun a ↦ (A.translation_hasFDerivAt a).differentiableAt, by simp, ?_⟩
    rw [A.translation_fderiv]
    exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := (n : WithTop ℕ∞))
      (E := L2Space (ℝ^3 →L[ℝ] V)) (F := ℝ^3 →L[ℝ] L2Space V)
      (derivativeBundling (p := 2) volume)).comp (ih (ℝ^3 →L[ℝ] V) A.derivative)

/-- All-order smoothness of the translation orbit follows from the ordinary spatial L² jets. -/
theorem translation_contDiff (A : SmoothL2Field V) :
    ContDiff ℝ ∞ (fun a : ℝ^3 ↦ translation a A.toLp) :=
  contDiff_infty.mpr (fun n ↦ contDiff_translation_nat n V A)

/-- The order-zero jet has the norm of the field. -/
theorem norm_jetLp_zero (A : SmoothL2Field V) : ‖A.jetLp 0‖ = ‖A.toLp‖ := by
  simp only [jetLp, toLp, Lp.norm_toLp]
  congr 1
  exact eLpNorm_congr_norm_ae (A.integrable 0).aestronglyMeasurable
    A.memLp.aestronglyMeasurable
    (Eventually.of_forall (fun x ↦ norm_iteratedFDeriv_zero))

/-- The jets of the derivative field have the norms of the higher jets. -/
theorem norm_derivative_jetLp (A : SmoothL2Field V) (n : ℕ) :
    ‖A.derivative.jetLp n‖ = ‖A.jetLp (n + 1)‖ := by
  simp only [jetLp, Lp.norm_toLp]
  congr 1
  exact eLpNorm_congr_norm_ae (A.derivative.integrable n).aestronglyMeasurable
    (A.integrable (n + 1)).aestronglyMeasurable
    (Eventually.of_forall (fun x ↦ norm_iteratedFDeriv_fderiv))

/-- Translation jets are controlled with constant one by the ordinary spatial L² jets. -/
theorem norm_iteratedFDeriv_translation_le (A : SmoothL2Field V) (n : ℕ) (a : ℝ^3) :
    ‖iteratedFDeriv ℝ n (fun b : ℝ^3 ↦ translation b A.toLp) a‖ ≤ ‖A.jetLp n‖ := by
  induction n generalizing V with
  | zero => rw [norm_iteratedFDeriv_zero, (translation a).norm_map, A.norm_jetLp_zero]
  | succ n ih =>
    rw [← norm_iteratedFDeriv_fderiv, A.translation_fderiv]
    have h := ContinuousLinearMap.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (E := ℝ^3)
      (F := L2Space (ℝ^3 →L[ℝ] V)) (G := ℝ^3 →L[ℝ] L2Space V)
      (derivativeBundling (p := 2) volume)
      (A.derivative.translation_contDiff.contDiffAt (x := a)) (n := n) (by simp)
    exact h.trans ((mul_le_mul_of_nonneg_right
      (derivativeBundling_norm_le_one (P := ℝ^3) (V := V) (p := 2) volume) (norm_nonneg _)).trans
      (by simpa only [one_mul, A.norm_derivative_jetLp n] using ih A.derivative))

end SmoothL2Field

end EulerLpTranslation
