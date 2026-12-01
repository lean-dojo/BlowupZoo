/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Lp.Smooth.Field.Jets
public import Euler.Analysis.Lp.Smooth.Family.Jets
public import Euler.Mean.Translation.Time.Basic

/-!
# Translation hypotheses from forcing jets

The spatial estimates of Lemma 3.2 take the forcing as a smooth translation orbit in the time L²
space. That orbit comes from a time family of smooth L² fields whose spatial jets are square
integrable in time. The value of the resulting family at `a` is the translate of the forcing by `a`.

## Main definitions

* `forcingFamily`: the translation orbit of the forcing.

## Main results

* `forcing_translation_contDiff`: smooth slices with L² jets give a smooth orbit.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Lemma 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 7.4, 8.3 and 8.4.
-/

public section

noncomputable section


namespace Euler.MeanForcing

open MeasureTheory EulerLpTranslation Euler.LpDerivative Euler.TimeLp Euler.TimeLpBoundedMap
  Euler.LpSmoothFamily Filter
open scoped ContDiff Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Each spatial derivative of the translation orbit of `A t` is square integrable in time. -/
theorem orbitJet_memLp (T : ℝ) (A : ℝ → SmoothL2Field V)
    (hA : ∀ n, MemLp (fun t ↦ (A t).jetLp n) 2 (timeMeasure T)) (n : ℕ) (a : ℝ^3) :
    MemLp (fun t ↦ iteratedFDeriv ℝ n (fun b : ℝ^3 ↦ translation b (A t).toLp) a)
      2 (timeMeasure T) := by
  have h :=
    ((hA n).continuousLinearMap_comp
        (translation (V := ℝ^3 [×n]→L[ℝ] V) a).toContinuousLinearMap).continuousLinearMap_comp
    (multilinearBundling (P := ℝ^3) (V := V) volume n)
  exact h.ae_eq (Eventually.of_forall (fun t ↦ (A t).iteratedFDeriv_translation_eq n a |>.symm))

/-- The smooth family of time L² fields `a ↦ (t ↦ A t translated by a)`. -/
def forcingFamily (T : ℝ) (A : ℝ → SmoothL2Field V)
    (hA : ∀ n, MemLp (fun t ↦ (A t).jetLp n) 2 (timeMeasure T)) :
    SmoothFamily (timeMeasure T) ℝ^3 (L2Space V) where
  field a t := translation a (A t).toLp
  smooth := Eventually.of_forall (fun t ↦ (A t).translation_contDiff)
  jet n a := (orbitJet_memLp T A hA n a).toLp
    (fun t ↦ iteratedFDeriv ℝ n (fun b : ℝ^3 ↦ translation b (A t).toLp) a)
  jet_ae n a := (orbitJet_memLp T A hA n a).coeFn_toLp
  bound n := (hA n).norm.toLp (fun t ↦ ‖(A t).jetLp n‖)
  bounded n := by
    filter_upwards [(hA n).norm.coeFn_toLp] with t ht
    intro a
    rw [ht]
    exact (A t).norm_iteratedFDeriv_translation_le n a

/-- The value of `forcingFamily` at `a` is the translate of the forcing `f` by `a`. -/
private theorem forcingFamily_value_eq (T : ℝ) (A : ℝ → SmoothL2Field V)
    (hA : ∀ n, MemLp (fun t ↦ (A t).jetLp n) 2 (timeMeasure T))
    (f : TimeLp T (L2Space V)) (hf : f =ᵐ[timeMeasure T] fun t ↦ (A t).toLp) (a : ℝ^3) :
    (forcingFamily T A hA).value a = timeLiftIsometry T (translation a) f := by
  apply Lp.ext
  filter_upwards [(forcingFamily T A hA).value_ae a,
    timeLift_ae T (translation a).toContinuousLinearMap f, hf] with t hv ht he
  change (forcingFamily T A hA).value a t = timeLift T (translation a).toContinuousLinearMap f t
  rw [hv, ht, he]
  rfl

/-- Smooth forcing slices with square-integrable spatial jets have a smooth Bochner translation
orbit. -/
theorem forcing_translation_contDiff (T : ℝ) (A : ℝ → SmoothL2Field V)
    (hA : ∀ n, MemLp (fun t ↦ (A t).jetLp n) 2 (timeMeasure T))
    (f : TimeLp T (L2Space V)) (hf : f =ᵐ[timeMeasure T] fun t ↦ (A t).toLp) :
    ContDiff ℝ ∞ (fun a : ℝ^3 ↦ timeLiftIsometry T (translation a) f) := by
  have he : (fun a : ℝ^3 ↦ timeLiftIsometry T (translation a) f) =
      (forcingFamily T A hA).value :=
    funext (fun a ↦ (forcingFamily_value_eq T A hA f hf a).symm)
  rw [he]
  exact (forcingFamily T A hA).contDiff_value

end Euler.MeanForcing
