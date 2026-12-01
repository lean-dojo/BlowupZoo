/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Lp.Smooth.Field.Basic
public import Euler.Analysis.Lp.MultilinearBundling

/-!
# Translation jets are ordinary derivatives

The `n`-th Fréchet derivative of the translation orbit of a smooth L² field, evaluated on directions
`v`, is almost everywhere the ordinary `n`-th derivative of the field at `x + a` on `v`. So the L²
jets of the translation action and the ordinary derivatives agree.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace EulerLpTranslation.SmoothL2Field

open MeasureTheory Euler.LpDerivative Filter
open scoped ContDiff Topology

universe u

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The `n`-th L² jet agrees almost everywhere with the `n`-th derivative. -/
theorem jetLp_ae (A : SmoothL2Field V) (n : ℕ) :
    A.jetLp n =ᵐ[volume] iteratedFDeriv ℝ n A.field := (A.integrable n).coeFn_toLp

/-- Translation jets are the translated ordinary derivatives almost everywhere. -/
theorem iteratedFDeriv_translation_ae (A : SmoothL2Field V) (n : ℕ)
    (a : ℝ^3) (v : Fin n → ℝ^3) :
    iteratedFDeriv ℝ n (fun b : ℝ^3 ↦ translation b A.toLp) a v =ᵐ[volume]
      fun x ↦ iteratedFDeriv ℝ n A.field (x + a) v := by
  induction n generalizing V with
  | zero =>
    simp only [iteratedFDeriv_zero_apply]
    filter_upwards [translation_ae a A.toLp,
      (measurePreserving_add_right (volume : Measure ℝ^3) a).quasiMeasurePreserving.ae
        A.toLp_ae] with x ht hf
    exact ht.trans hf
  | succ n ih =>
    have he : iteratedFDeriv ℝ (n + 1) (fun b : ℝ^3 ↦ translation b A.toLp) a v =
        derivativeMap volume
          (iteratedFDeriv ℝ n (fun b : ℝ^3 ↦ translation b A.derivative.toLp) a (Fin.init v))
          (v (Fin.last n)) := by
      rw [iteratedFDeriv_succ_apply_right, A.translation_fderiv]
      change (iteratedFDeriv ℝ n
        ((derivativeBundling (P := ℝ^3) (V := V) (p := 2) volume) ∘
          fun b : ℝ^3 ↦ translation b A.derivative.toLp) a (Fin.init v)) (v (Fin.last n)) = _
      rw [(derivativeBundling (P := ℝ^3) (V := V) (p := 2) volume).iteratedFDeriv_comp_left
        (A.derivative.translation_contDiff.contDiffAt (x := a)) (by simp)]
      rfl
    rw [he]
    filter_upwards [derivativeMap_ae volume
      (iteratedFDeriv ℝ n (fun b : ℝ^3 ↦ translation b A.derivative.toLp) a (Fin.init v))
      (v (Fin.last n)), ih A.derivative (Fin.init v)] with x hm hi
    rw [hm, hi]
    exact (iteratedFDeriv_succ_apply_right (f := A.field) (x := x + a) v).symm

/-- The entire parameter derivative tensor is a bounded linear image of the spatial L² tensor. -/
theorem iteratedFDeriv_translation_eq (A : SmoothL2Field V) (n : ℕ) (a : ℝ^3) :
    iteratedFDeriv ℝ n (fun b : ℝ^3 ↦ translation b A.toLp) a =
      multilinearBundling (P := ℝ^3) (V := V) volume n (translation a (A.jetLp n)) := by
  apply ContinuousMultilinearMap.ext
  intro v
  apply Lp.ext
  filter_upwards [A.iteratedFDeriv_translation_ae n a v,
    multilinearBundling_ae volume n (translation a (A.jetLp n)) v,
    translation_ae a (A.jetLp n),
    (measurePreserving_add_right (volume : Measure ℝ^3) a).quasiMeasurePreserving.ae
      (A.jetLp_ae n)] with x hd hm ht hj
  rw [hd, hm, ht, hj]

end EulerLpTranslation.SmoothL2Field
