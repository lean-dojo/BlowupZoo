/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Variational.Inverse
public import Euler.Analysis.Time.H1.OperatorProduct

/-!
# Label displacements and mean variational tests

The variational problem (3.21) is posed on derivatives of the physical displacement. This file
proves that every solenoidal terminal `H¹` label path `b` gives an admissible physical test through
`F`: the derivative of `F b` lies in the mean test class (`productDerivative_mem_mean`), and
`meanTestMap` is the resulting bounded map. The converse, that every admissible mean test arises in
this way when also `F t (F⁻¹ t x) = x`, is `meanForward_backward` in
`Euler.Mean.Fixed.FrameTransport`.

## Main definitions

* `solenoidalFrame`: the frame restricted to solenoidal fields.
* `meanTestMap`: the map from solenoidal label derivatives to mean tests.

## Main results

* `productDerivative_mem_mean`: every solenoidal terminal `H¹` path gives a mean test.
* `meanTestMap_primitive`: the displacement primitive of the test is `F b`.
* `meanTestMap_trace`: the initial trace of the test is `F(0) b(0)`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section


namespace Euler.MeanVariationalInverse

open MeasureTheory Set Filter InnerProductSpace ContinuousLinearMap
  Euler.TimeLp Euler.TerminalTimePrimitive Euler.TimeH1OperatorProduct
  EulerMeanSolenoidal Euler.VolterraConvolution
open scoped Topology

variable (T : ℝ) (hT : 0 ≤ T) (FInv F F' : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))

/-- Restrict the physical deformation to solenoidal label fields. -/
@[expose] def solenoidalFrame : C(Icc (0 : ℝ) T, solenoidalSpace →L[ℝ] L2) :=
  ⟨fun t ↦ (F t).comp solenoidalSpace.subtypeL,
    F.continuous.clm_comp continuous_const⟩

/-- The restricted frame has derivative `F_t` restricted to solenoidal fields. -/
theorem solenoidalFrame_hasDerivWithinAt
    (hF : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F) (F' t) (Icc (0 : ℝ) T) t) :
    ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT (solenoidalFrame T F))
        (solenoidalFrame T F' t) (Icc (0 : ℝ) T) t := by
  intro t
  have h := (hF t).clm_comp
    (hasDerivWithinAt_const (t : ℝ) (Icc (0 : ℝ) T) solenoidalSpace.subtypeL)
  change HasDerivWithinAt (fun s ↦ (extendPath T hT F s).comp solenoidalSpace.subtypeL)
    ((F' t).comp solenoidalSpace.subtypeL) (Icc (0 : ℝ) T) t
  simpa only [ContinuousLinearMap.comp_zero, add_zero] using h

variable (hF : ∀ t : Icc (0 : ℝ) T,
  HasDerivWithinAt (extendPath T hT F) (F' t) (Icc (0 : ℝ) T) t)
  (hInv : ∀ (t : Icc (0 : ℝ) T) (x : L2), FInv t (F t x) = x)

include hF hInv in
/-- Every solenoidal terminal H¹ path supplies an admissible physical test. -/
theorem productDerivative_mem_mean (v : TimeLp T solenoidalSpace) :
    productDerivative T hT (solenoidalFrame T F) (solenoidalFrame T F') v ∈
      meanDerivatives T hT FInv := by
  intro t
  rw [terminalPrimitive_productDerivative T hT (solenoidalFrame T F)
    (solenoidalFrame T F') (solenoidalFrame_hasDerivWithinAt T hT F F' hF) v t]
  change FInv t (F t ((terminalPrimitive T hT v t : solenoidalSpace) : L2)) ∈ solenoidalSpace
  rw [hInv]
  exact (terminalPrimitive T hT v t).property

/-- A bounded map from solenoidal label derivatives to admissible mean tests. -/
@[expose] def meanTestMap : TimeLp T solenoidalSpace →L[ℝ] meanDerivatives T hT FInv :=
  (productDerivative T hT (solenoidalFrame T F) (solenoidalFrame T F')).codRestrict
    (meanDerivatives T hT FInv) (productDerivative_mem_mean T hT FInv F F' hF hInv)

/-- The test derivative is the product-rule L² field. -/
@[simp] theorem meanTestMap_coe (v : TimeLp T solenoidalSpace) :
    (meanTestMap T hT FInv F F' hF hInv v : TimeLp T L2) =
      productDerivative T hT (solenoidalFrame T F) (solenoidalFrame T F') v := by rfl

/-- Its displacement primitive is the physical test `F b`. -/
theorem meanTestMap_primitive (v : TimeLp T solenoidalSpace) :
    meanPrimitive T hT FInv (meanTestMap T hT FInv F F' hF hInv v) =
      timeMultiplier T hT (solenoidalFrame T F) (primitiveTimeLp T hT v) :=
  primitiveTimeLp_productDerivative T hT (solenoidalFrame T F) (solenoidalFrame T F')
    (solenoidalFrame_hasDerivWithinAt T hT F F' hF) v

/-- The initial trace of the physical test is `F(0) b(0)`. -/
theorem meanTestMap_trace (v : TimeLp T solenoidalSpace) :
    meanTrace T hT FInv (meanTestMap T hT FInv F F' hF hInv v) =
      F ⟨0, le_rfl, hT⟩ ((initialTrace T hT v : solenoidalSpace) : L2) :=
  initialTrace_productDerivative T hT (solenoidalFrame T F) (solenoidalFrame T F')
    (solenoidalFrame_hasDerivWithinAt T hT F F' hF) v

end Euler.MeanVariationalInverse
