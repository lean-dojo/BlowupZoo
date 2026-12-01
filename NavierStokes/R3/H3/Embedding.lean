/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.H3.BoxIntegral
import Mathlib.MeasureTheory.Group.Integral
import PDE.FDeriv.PartialDeriv.Transforms
-- Makes ℝ's operations and other definitions irreducible outside modules; proofs here need it.
import CAS.Irreducible

/-!
# The whole-space H³ supremum estimate

For a smooth field with finite `H³` energy, `‖f(x)‖² ≤ 8 E(f)` at every point, where `E` is
the derivative `H³` energy (`norm_sq_le_eight_derivativeH3Energy`). The unit-cube estimate
of the periodic Sobolev lemma is applied after translating `x` to the corner of the cube,
and each integral over the cube is bounded by the Lebesgue integral over all of `ℝ³`. Taking
square roots gives `‖f(x)‖ ≤ √8 ‖f‖_{H³}`.

## Main results

* `norm_sq_le_eight_derivativeH3Energy`: `‖f(x)‖² ≤ 8 E(f)` for smooth fields of finite
  `H³` energy.

## References

* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Pure and Applied Mathematics
  140, Academic Press, New York, 2003, [Zbl 1098.46001](https://zbmath.org/?q=an:1098.46001).
  The Sobolev imbedding theorem.
-/

noncomputable section

open Set MeasureTheory
open scoped BigOperators ContDiff

namespace NavierStokesR3.H3Embedding

open NavierStokes.ProblemStatement NavierStokes.PeriodicIntegration PDE

/-- The squared `L²` norm is translation invariant. -/
private theorem squareEnergy_translate (f : ℝ^3 → ℝ^3) (a : ℝ^3) :
    squareEnergy (fun x ↦ f (x + a)) = squareEnergy f :=
  integral_add_right_eq_self (fun x ↦ ‖f x‖ ^ 2) a

/-- The mixed derivative energy is translation invariant. -/
private theorem mixedEnergy_translate (f : ℝ^3 → ℝ^3) (a : ℝ^3) :
    mixedEnergy (fun x ↦ f (x + a)) = mixedEnergy f := by
  simp only [mixedEnergy, PDE.partialDeriv_comp_add_right, squareEnergy_translate]

/-- Finite `H³` energy is preserved by translation. -/
private theorem HasFiniteH3.translate {f : ℝ^3 → ℝ^3} (h : HasFiniteH3 f) (a : ℝ^3) :
    HasFiniteH3 (fun x ↦ f (x + a)) := by
  have hi {g : ℝ^3 → ℝ} (hg : Integrable g) : Integrable (fun x ↦ g (x + a)) :=
    ((measurePreserving_add_right volume a).integrable_comp hg.aestronglyMeasurable).2 hg
  refine ⟨hi h.1, ?_, ?_, ?_⟩
  · intro i
    simpa only [PDE.partialDeriv_comp_add_right] using hi (h.2.1 i)
  · intro i j
    simpa only [PDE.partialDeriv_comp_add_right] using hi (h.2.2.1 i j)
  · intro i j k
    simpa only [PDE.partialDeriv_comp_add_right] using hi (h.2.2.2 i j k)

/-- The mixed energy over the unit cube is at most the mixed energy over `ℝ³`. -/
private theorem cubeMixedEnergy_le_mixedEnergy {f : ℝ^3 → ℝ^3}
    (hf : ContDiff ℝ ∞ f) (hi : HasFiniteH3 f) :
    NavierStokes.PeriodicSobolev.mixedEnergy f ≤ mixedEnergy f := by
  have hd (g : ℝ^3 → ℝ^3) (hg : ContDiff ℝ ∞ g) (i : Fin 3) :=
    contDiff_top_partialDeriv (i := i) hg
  have h0 := hd f hf 0
  have h1 := hd f hf 1
  have h2 := hd f hf 2
  have h10 := hd _ h0 1
  have h20 := hd _ h0 2
  have h21 := hd _ h1 2
  have h210 := hd _ h10 2
  have hb {g : ℝ^3 → ℝ^3} (hg : Continuous g)
      (hgi : Integrable (fun x ↦ ‖g x‖ ^ 2)) :
      NavierStokes.PeriodicSobolev.boxIntegral
        (NavierStokes.PeriodicSobolev.sqField g) ≤ squareEnergy g :=
    boxIntegral_le_integral (hg.norm.pow 2) hgi (fun x ↦ sq_nonneg _)
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (hb hf.continuous hi.1) (hb h0.continuous (hi.2.1 0)))
    (hb h1.continuous (hi.2.1 1))) (hb h2.continuous (hi.2.1 2)))
    (hb h10.continuous (hi.2.2.1 1 0))) (hb h20.continuous (hi.2.2.1 2 0)))
    (hb h21.continuous (hi.2.2.1 2 1))) (hb h210.continuous (hi.2.2.2 2 1 0))

/-- H³(ℝ³) controls the value at every spatial point, with a universal
constant independent of the support or of the chosen point. -/
theorem norm_sq_le_eight_derivativeH3Energy {f : ℝ^3 → ℝ^3}
    (hf : ContDiff ℝ ∞ f) (hi : HasFiniteH3 f) (x : ℝ^3) :
    ‖f x‖ ^ 2 ≤ 8 * derivativeH3Energy f := by
  have hs : ContDiff ℝ ∞ (fun y ↦ f (y + x)) :=
    hf.comp (contDiff_id.add contDiff_const)
  have hlocal := NavierStokes.PeriodicSobolev.norm_sq_le_eight_mixedEnergy_on_cube hs 0
    (fun _ ↦ by simp)
  have hglobal := cubeMixedEnergy_le_mixedEnergy hs (hi.translate x)
  rw [mixedEnergy_translate] at hglobal
  have hm := mixedEnergy_le_derivativeH3Energy f
  simpa only [zero_add] using hlocal.trans (mul_le_mul_of_nonneg_left
    (hglobal.trans hm) (by norm_num : (0 : ℝ) ≤ 8))

end NavierStokesR3.H3Embedding
