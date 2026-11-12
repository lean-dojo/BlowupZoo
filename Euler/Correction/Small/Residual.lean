/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Correction.Small.Bounds
public import Euler.Analysis.Cylinder.Lifted.Exact.Pointwise

/-!
# The residual identity for a static approximation

For a static approximation the prescribed residual is its spatial convection at every finite Sobolev
order, with zero pressure. This is the residual identity `ApproximationResidual` of the correction
theorem.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.6 and 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5, 10 and 16.1.
-/

public section

noncomputable section

namespace Euler.SmallCorrection

open Set MeasureTheory InnerProductSpace ContinuousLinearMap Euler.LiftedGradientSpace
  Euler.AllOrderCorrectionData Euler.AllOrderDriftCorrection Euler.CylinderSobolevSpace
  Euler.CylinderSmoothOrbit Euler.PacketCylinderField Euler.PacketProfileRecursion
  Euler.CylinderPathProduct Euler.CorrectionResidualCancellation Euler.SobolevCoefficientPressure
  Euler.ConstantCorrection Euler.VolterraConvolution Euler.MetricTransport

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField} (G : Field P T raw)

/-- The canonical field of the tower of `G` is its pointwise field. -/
private theorem fieldTower_pointField (t : Icc (0 : ℝ) T) :
    G.toFieldTower.pointField t=pointField P G.path G.orbit t :=
  G.toFieldTower.pointField_unique t _
    (smoothField_continuous P _ (pointField_smooth P G.path G.orbit t))
    (pointField_ae P G.path G.orbit t)

/-- The nonlinearity at the approximation `εG` is the convection residual. -/
private theorem nonlinearity_eq_residual (ε : ℝ) (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) :
    nonlinearity P ((input G ε).atOrder P q) hq t
      ((G.smul ε).toFieldTower.realization (q+1) t) =
      (residual G ε).toFieldTower.realization q t := by
  apply value_injective P
  rw [(residual G ε).toFieldTower_value]
  apply Lp.ext
  have hn := Euler.AllOrderDriftCorrection.nonlinearity_value_ae P (input G ε)
    (G.smul ε).toFieldTower q hq t
  have hr := advectionPath_ae P (G.smul ε).path (G.smul ε).path
    (G.smul ε).orbit (G.smul ε).orbit t
  filter_upwards [hn,hr] with x hn hr
  rw [hn]
  change _ = advectionPath P (G.smul ε).path (G.smul ε).path
    (G.smul ε).orbit (G.smul ε).orbit t x
  rw [hr]
  simp only [pointNonlinearity,input,data,tower,coefficient,
    zero_apply,zero_add,smul_zero,Finset.sum_const_zero,add_zero,
    transportDirection,one_smul,inner_zero_left]
  rw [fieldTower_pointField (G.smul ε)]

/-- Every realization of the zero field is zero. -/
private theorem zero_tower (q : ℕ) (t : Icc (0 : ℝ) T) :
    (Field.zero P T).toFieldTower.realization q t=0 := by
  apply value_injective P
  rw [(Field.zero P T).toFieldTower_value]
  rfl

/-- Every realization of a scaled zero field is zero. -/
private theorem scaled_zero_tower (ε : ℝ) (q : ℕ) (t : Icc (0 : ℝ) T) :
    ((Field.zero P T).smul ε).toFieldTower.realization q t=0 := by
  apply value_injective P
  rw [((Field.zero P T).smul ε).toFieldTower_value]
  change ε • (0 : LiftL2 P)=0
  exact smul_zero ε

/-- The residual identity of a static approximation, with zero pressure. -/
@[expose] def approximationResidual (hT : 0 < T) (ε : ℝ)
    (hstatic : TimeDerivative hT.le G (Field.zero P T)) :
    ApproximationResidual P hT (input G ε) where
  pressure := (Field.zero P T).toFieldTower
  gradient _ := (gradientSpace P 1 (0 : ℝ^3)).zero_mem
  equation q hq t ht := by
    let s : Icc (0 : ℝ) T := ⟨t,ht.1.le,ht.2.le⟩
    have hd := ((G.smul ε).toFieldTower_hasDerivWithinAt ((Field.zero P T).smul ε)
      hT.le (hstatic.smul ε) q s).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    rw [scaled_zero_tower ε q s] at hd
    change HasDerivAt (extendPath T hT.le ((G.smul ε).toFieldTower.realization q))
      ((residual G ε).toFieldTower.realization q s-
        nonlinearity P ((input G ε).atOrder P q) hq s
          ((G.smul ε).toFieldTower.realization (q+1) s)-
        coefficientSobolevOperator P ((input G ε).metric.jet q s)
          ((Field.zero P T).toFieldTower.realization q s)) t
    rw [nonlinearity_eq_residual G ε q hq s,zero_tower,sub_self,map_zero,sub_zero]
    exact hd

end Euler.SmallCorrection
