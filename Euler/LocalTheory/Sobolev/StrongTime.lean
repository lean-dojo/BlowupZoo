/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.LocalTheory.Sobolev.Tower
import Euler.Analysis.Calculus.Injective.PathDerivativeWithin

/-!
# From an L² time law to Sobolev and pointwise time laws

Let `A` and `B` be smooth field paths with continuous jets, and let `B` be the `L²` time
derivative of `A` on `(0,T)`. Then `B` is the time derivative of `A` in every ordinary
Sobolev space. Bounded point evaluation on a high enough Sobolev space then gives the
classical pointwise time law. This upgrade turns the `L²` equations of §5.1 into classical
Euler equations.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 16.1.
-/

public section

noncomputable section

namespace EulerOrdinarySobolev

open Set MeasureTheory ContinuousLinearMap EulerLpTranslation EulerLpTranslation.SmoothL2Field
  Euler.MeanOrdinaryLift Euler.MeanSmoothRepresentative Euler.SmoothFieldSobolevTime
  Euler.CylinderSobolevSpace Euler.VolterraConvolution
open scoped ContDiff

variable (T : ℝ) (hT : 0 ≤ T)
  (A B : Icc (0 : ℝ) T → SmoothL2Field ℝ^3)
  (hA : ∀ n, Continuous (fun t ↦ (A t).jetLp n))
  (hB : ∀ n, Continuous (fun t ↦ (B t).jetLp n))
  (hd : ∀ t (ht : t ∈ Ioo 0 T),
    HasDerivAt (fun r ↦ (A (projIcc 0 T hT r)).toLp) (B ⟨t, ht.1.le, ht.2.le⟩).toLp t)

include hd in
/-- The `L²` time law lifts to every Sobolev order. -/
theorem sobolev_derivative_of_l2 (q : ℕ) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (sobolevPath A hA q))
      (sobolevPath B hB q t) (Icc (0 : ℝ) T) t := by
  apply Euler.InjectivePathDerivative.hasDerivWithinAt_of_injective_map
    (valueOperator 1 q) (value_injective 1) T hT (sobolevPath A hA q) (sobolevPath B hB q)
  intro r hr
  have h := ordinaryLift.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r (hd r hr)
  have he : (fun s ↦ valueOperator 1 q (extendPath T hT (sobolevPath A hA q) s)) =
      fun s ↦ ordinaryLift (A (projIcc 0 T hT s)).toLp := by
    funext s
    exact ordinarySobolev_value q _ _
  rw [he]
  have hb : valueOperator 1 q (extendPath T hT (sobolevPath B hB q) r) =
      ordinaryLift (B ⟨r, hr.1.le, hr.2.le⟩).toLp := by
    change value 1 (ordinarySobolev q (B (projIcc 0 T hT r)).toLp _) = _
    erw [ordinarySobolev_value, projIcc_of_mem hT ⟨hr.1.le, hr.2.le⟩]
  rw [hb]
  exact h

include hA hB hd in
/-- The `L²` time law gives the pointwise time law at every point. -/
theorem pointwise_derivative_of_l2 (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    HasDerivWithinAt (fun r ↦ (A (projIcc 0 T hT r)).field x)
      ((B t).field x) (Icc (0 : ℝ) T) t := by
  let L := observation 3 (le_refl 3) (x, (0 : AddCircle (1 : ℝ)))
  have hs := sobolev_derivative_of_l2 T hT A B hA hB hd 3 t
  have h := L.hasFDerivAt.comp_hasDerivWithinAt (t : ℝ) hs
  have he : (fun r ↦ L (extendPath T hT (sobolevPath A hA 3) r)) =
      fun r ↦ (A (projIcc 0 T hT r)).field x := by
    funext r
    exact observation_apply 3 (le_refl 3) (x, (0 : AddCircle (1 : ℝ))) _
  have hb : L (sobolevPath B hB 3 t) = (B t).field x :=
    observation_apply 3 (le_refl 3) (x, (0 : AddCircle (1 : ℝ))) _
  simpa only [Function.comp_def, he, hb] using h

end EulerOrdinarySobolev
