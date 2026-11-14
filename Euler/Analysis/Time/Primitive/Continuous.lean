/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Continuous.Time.Integral
public import Euler.Analysis.Time.Primitive.Initial

/-!
# Primitives of continuous paths

For a continuous path, the Bochner initial primitive is the ordinary integral. A path with zero
initial value and derivative `q` is the initial primitive of `q`, and the inclusion of continuous
paths into L² is injective for `T > 0`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.TimeContinuousPrimitive

open Set MeasureTheory ContinuousLinearMap Euler.TimeLp Euler.InitialTimePrimitive
  Euler.TerminalTimePrimitive Euler.VolterraConvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (T : ℝ) (hT : 0 ≤ T)

/-- The initial primitive of a continuous path is its continuous-time integral. -/
private theorem initialPrimitive_pathLp (f : C(Icc (0 : ℝ) T, E)) :
    initialPrimitive T hT (pathLp T hT f) = Euler.ContinuousTimeIntegral.integral T hT f := by
  apply ContinuousMap.ext
  intro t
  rw [initialPrimitive_apply]
  exact initialRealPrimitive_eq_integral_of_ae T (pathLp T hT f) (extendPath T hT f)
    (pathLp_ae T hT f) t.property

/-- A path vanishing at zero is the initial primitive of its derivative. -/
theorem primitive_eq_path (p q : C(Icc (0 : ℝ) T, E))
    (hd : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT p) (q t) (Icc (0 : ℝ) T) t)
    (hzero : p ⟨0, le_rfl, hT⟩ = 0) :
    initialPrimitive T hT (pathLp T hT q) = p := by
  rw [initialPrimitive_pathLp]
  apply ContinuousMap.ext
  intro t
  have he := Euler.ContinuousTimeIntegral.eq_initial_add_integral T hT q (extendPath T hT p) hd t
  simpa only [extendPath, projIcc_of_mem hT t.property,
    projIcc_of_mem hT (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT⟩), hzero, zero_add] using he.symm

/-- A path vanishing at both endpoints has derivative with zero initial trace. -/
theorem initialTrace_eq_zero (p q : C(Icc (0 : ℝ) T, E))
    (hd : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT p) (q t) (Icc (0 : ℝ) T) t)
    (hzero : p ⟨0, le_rfl, hT⟩ = 0) (hterminal : p ⟨T, hT, le_rfl⟩ = 0) :
    initialTrace T hT (pathLp T hT q) = 0 := by
  have he := initialPrimitive_eq_terminal_sub T hT (pathLp T hT q) ⟨T, hT, le_rfl⟩
  rw [primitive_eq_path T hT p q hd hzero, hterminal, terminalPrimitive_terminal, zero_sub] at he
  exact neg_eq_zero.mp he.symm

/-- A path vanishing at both endpoints is the terminal primitive of its derivative. -/
theorem primitiveTimeLp_eq_pathLp (p q : C(Icc (0 : ℝ) T, E))
    (hd : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT p) (q t) (Icc (0 : ℝ) T) t)
    (hzero : p ⟨0, le_rfl, hT⟩ = 0) (hterminal : p ⟨T, hT, le_rfl⟩ = 0) :
    primitiveTimeLp T hT (pathLp T hT q) = pathLp T hT p := by
  have hc : terminalPrimitive T hT (pathLp T hT q) = p := by
    apply ContinuousMap.ext
    intro t
    have he := initialPrimitive_eq_terminal_sub T hT (pathLp T hT q) t
    rw [primitive_eq_path T hT p q hd hzero, initialTrace_eq_zero T hT p q hd hzero hterminal,
      sub_zero] at he
    exact he.symm
  change pathLp T hT (terminalPrimitive T hT (pathLp T hT q)) = pathLp T hT p
  rw [hc]

omit [CompleteSpace E] [NormedSpace ℝ E] in
/-- The inclusion of continuous paths into L² is injective for `T > 0`. -/
theorem pathLp_injective (hTpos : 0 < T) :
    Function.Injective (pathLp (E := E) T hT) := by
  intro p q he
  have hae : extendPath T hT p =ᵐ[timeMeasure T] extendPath T hT q :=
    (pathLp_ae T hT p).symm.trans (he ▸ pathLp_ae T hT q)
  have hfun := Measure.eqOn_Icc_of_ae_eq volume hTpos.ne hae
    (extendPath_continuous T hT p).continuousOn (extendPath_continuous T hT q).continuousOn
  apply ContinuousMap.ext
  intro t
  simpa only [extendPath, projIcc_of_mem hT t.property] using hfun t.property

end Euler.TimeContinuousPrimitive
