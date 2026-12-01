/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.MeasureTheory.Integral.Prod

public import NavierStokes.Analysis.Parametric.TorusInverse
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Torus means of radial aliases

The normalized unit-square average `torusMean` is the Haar average on `(ℝ/ℤ)²` whose preservation
Lemma 6.2 records for changes of torus. It is linear and translation invariant and commutes with
radial integrals, so the torus mean of a radially integrated source is the radial integral of its
slice means.

## Main definitions

* `TorusPeriodic`: integer translation invariance on the universal cover.
* `torusMean`, `sliceMean`: the unit-square average and the average of one radial slice.

## Main results

* `torusMean_translate`, `torusMean_add`, `torusMean_smul`: translation invariance and linearity.
* `torusMean_intervalIntegral`: the torus mean commutes with radial integrals.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory
open scoped ContDiff Interval Topology BigOperators

namespace NavierStokes.FourierAlias

open TorusInverse

/-- A radial variable together with a point of the universal cover. -/
abbrev State := ℝ × Plane

section Averages

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Integer translation invariance of a function on the universal cover. -/
@[expose] noncomputable def TorusPeriodic (f : Plane → F) : Prop :=
  ∀ Y : Plane, ∀ k : Frequency, f (Y + ((k.1 : ℝ), (k.2 : ℝ))) = f Y

/-- The normalized unit-square average. -/
@[expose] noncomputable def torusMean (f : Plane → F) : F :=
  ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, f (x, y)

/-- The torus mean of the slice at radial variable `U`. -/
@[expose] noncomputable def sliceMean (f : State → F) (U : ℝ) : F := torusMean (fun Y ↦ f (U, Y))

/-- Averaging is invariant under any real torus translation. -/
theorem torusMean_translate {f : Plane → F} (hp : TorusPeriodic f) (Y : Plane) :
    torusMean (fun Z ↦ f (Z + Y)) = torusMean f := by
  have htr {g : ℝ → F} (hg : Periodic g 1) (c : ℝ) :
      (∫ x in (0 : ℝ)..1, g (x + c)) = ∫ x in (0 : ℝ)..1, g x := by
    rw [intervalIntegral.integral_comp_add_right]
    simpa only [zero_add, add_zero, add_comm] using hg.intervalIntegral_add_eq c 0
  have hx (y : ℝ) : (∫ x in (0 : ℝ)..1, f (x + Y.1, y + Y.2)) =
      ∫ x in (0 : ℝ)..1, f (x, y + Y.2) :=
    htr (g := fun x ↦ f (x, y + Y.2)) (fun x ↦ by simpa using hp (x, y + Y.2) (1, 0)) Y.1
  have hy : Periodic (fun y ↦ ∫ x in (0 : ℝ)..1, f (x, y)) 1 := fun y ↦
    intervalIntegral.integral_congr fun x _ ↦ by simpa using hp (x, y) (0, 1)
  change (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, f (x + Y.1, y + Y.2)) = _
  simp_rw [hx]
  exact htr hy Y.2

/-- The torus mean is homogeneous. -/
theorem torusMean_smul (c : ℝ) (f : Plane → F) :
    torusMean (fun Y ↦ c • f Y) = c • torusMean f := by
  simp only [torusMean, intervalIntegral.integral_smul]

/-- Fubini on two compact real intervals. -/
private theorem intervalIntegral_comm {g : Plane → F} (hg : Continuous g) (a b c d : ℝ) :
    (∫ y in c..d, ∫ x in a..b, g (x, y)) = ∫ x in a..b, ∫ y in c..d, g (x, y) :=
  intervalIntegral_intervalIntegral_swap <|
    ((hg.comp continuous_swap).continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

/-- The torus mean is additive on continuous functions. -/
theorem torusMean_add {f g : Plane → F} (hf : Continuous f) (hg : Continuous g) :
    torusMean (fun Y ↦ f Y + g Y) = torusMean f + torusMean g := by
  have hcf : Continuous (fun y ↦ ∫ x in (0 : ℝ)..1, f (x, y)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y x ↦ f (x, y)) (hf.comp continuous_swap) 0 1
  have hcg : Continuous (fun y ↦ ∫ x in (0 : ℝ)..1, g (x, y)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y x ↦ g (x, y)) (hg.comp continuous_swap) 0 1
  have hx (y : ℝ) : (∫ x in (0 : ℝ)..1, f (x, y) + g (x, y)) =
      (∫ x in (0 : ℝ)..1, f (x, y)) + ∫ x in (0 : ℝ)..1, g (x, y) :=
    intervalIntegral.integral_add
      ((hf.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
      ((hg.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
  unfold torusMean
  simp_rw [hx]
  exact intervalIntegral.integral_add (hcf.intervalIntegrable _ _) (hcg.intervalIntegrable _ _)

/-- The torus mean commutes with subtraction of continuous functions. -/
theorem torusMean_sub {f g : Plane → F} (hf : Continuous f) (hg : Continuous g) :
    torusMean (fun Y ↦ f Y - g Y) = torusMean f - torusMean g := by
  simp only [sub_eq_add_neg]
  rw [torusMean_add hf hg.fun_neg]
  simp only [torusMean, intervalIntegral.integral_neg]

/-- The torus and radial averages commute as iterated integrals. -/
theorem torusMean_intervalIntegral {g : State → F} (hg : Continuous g) (a b : ℝ) :
    torusMean (fun Y ↦ ∫ s in a..b, g (s, Y)) = ∫ s in a..b, sliceMean g s := by
  have hx (y : ℝ) : (∫ x in (0 : ℝ)..1, ∫ s in a..b, g (s, (x, y))) =
      ∫ s in a..b, ∫ x in (0 : ℝ)..1, g (s, (x, y)) :=
    intervalIntegral_comm (g := fun p : Plane ↦ g (p.1, (p.2, y)))
      (hg.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))) a b 0 1
  have hc : Continuous (fun p : Plane ↦ ∫ x in (0 : ℝ)..1, g (p.1, (x, p.2))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : Plane) x ↦ g (p.1, (x, p.2)))
      (hg.comp (continuous_fst.fst.prodMk (continuous_snd.prodMk continuous_fst.snd))) 0 1
  change (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, ∫ s in a..b, g (s, (x, y))) = _
  simp_rw [hx]
  exact intervalIntegral_comm hc a b 0 1

end Averages

end NavierStokes.FourierAlias
