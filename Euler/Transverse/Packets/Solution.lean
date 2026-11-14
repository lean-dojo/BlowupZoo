/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Transverse.Packets.Joined.Fields.Parity

import Euler.Transverse.Packets.Jets
import Euler.Transverse.Packets.Corrector.Operator
import Euler.Transverse.Packets.Pressure.Gradient.Basic
import Euler.Transverse.Packets.Pressure.Parity
import Euler.Transverse.Packets.Parity
import Euler.Transverse.Packets.Joined.Provider
import Euler.Transverse.Packets.Primary.Fields.Pressure
public import Euler.Transverse.Packets.Primary.Fields.Corrector
public import Euler.Packets.Pressure.Witness
public import Euler.Packets.Cylinder.Parity.Jet
public import Euler.Transverse.Packets.Joined.Corrector.Basic

/-!
# Solutions of the transverse equation

The recursion of §3.5 uses the transverse inverse (3.29) only through a few properties of its
output: the velocity `A`, its time derivative, the curl corrector `C_A` and the pressure `π` are
cylinder fields supported in the packet support, `A` is tangent with zero angle mean, and the pair
`(A, π)` solves the jet equation. A `Solution` records these properties for one forcing, and a
`Solver` gives a solution for every admissible forcing.

There are three sources of solutions: the forward solution from prescribed initial data
(`Forcing.solution`), the solution joined from a history on `[0, τ]`
(`Solver.joined`), and the homogeneous primary with terminal data
(`Euler.TransversePacketPrimary.solution`).

## Main definitions

* `Solution`: a solution of the transverse equation with the fields the recursion consumes.
* `Solution.JointParity`: the joint parity of a solution.
* `Solver`: a solution for every admissible forcing.
* `Solver.forward`, `Solver.joined`: the forward and the joined solvers.

## Main statements

* `Solver.forward_preservesParity`, `Solver.joined_preservesParity`: both solvers preserve the
  joint parity.
* `Euler.TransversePacketPrimary.solution_jointParity`: parity of the homogeneous solution.
-/

public section

noncomputable section

namespace Euler.TransversePacketProvider

open Set InnerProductSpace Euler.LpCylinderTranslation Euler.LiftedGradientSpace
  Euler.CylinderScalarPrimitive Euler.PacketPointJets Euler.PacketProfileRecursion
  Euler.PacketCylinderField Euler.PacketPressure
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)] {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- A solution `(A, π)` of the transverse equation (3.29) with forcing `raw` on `[0, T]`, with
the cylinder fields of `A`, `A_t`, `C_A`, its time derivative and `π` that the recursion
consumes. -/
structure Solution (P : ℝ) [Fact (0 < P)] (D : Data U) (raw : VectorField) where
  /-- The velocity `A`. -/
  vector : VectorField
  /-- The time derivative `A_t`. -/
  vectorDerivative : VectorField
  /-- The pressure `π`. -/
  scalar : ScalarField
  /-- The time derivative of the curl corrector. -/
  correctorDerivative : VectorField
  /-- `A` as a cylinder field. -/
  vectorField : Field P D.T vector
  /-- `A_t` as a cylinder field. -/
  vectorDerivativeField : Field P D.T vectorDerivative
  /-- The stored velocity time derivative is the cylinder-path time derivative of the velocity
  on [0,T]. -/
  vectorField_time : TimeDerivative D.T_pos.le vectorField vectorDerivativeField
  /-- The curl corrector `C_A` as a cylinder field. -/
  correctorField : Field P D.T (D.curlCorrector P vector)
  /-- The time derivative of `C_A` as a cylinder field. -/
  correctorDerivativeField : Field P D.T correctorDerivative
  /-- The stored corrector time derivative is the cylinder-path time derivative of the curl
  corrector on [0,T]. -/
  correctorField_time : TimeDerivative D.T_pos.le correctorField correctorDerivativeField
  /-- The cylinder path of `π`. -/
  pressurePath : C(Icc (0 : ℝ) D.T,CylinderL2 P ℝ)
  /-- The pressure cylinder path has a smooth joint spatial/angular translation orbit. -/
  pressurePath_orbit : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a pressurePath)
  /-- On [0,T], the scalar pressure equals the point representative of its smooth cylinder path. -/
  scalar_eq_pointField : ∀ (t : Icc (0 : ℝ) D.T) x θ,
    scalar (t,(x,θ)) = scalarPointField P pressurePath pressurePath_orbit t (x,(θ : AddCircle P))
  /-- At every real time and angular coordinate, velocity vanishes outside the packet spatial
  support. -/
  vector_zero_outside : ∀ (t : ℝ) x, x ∉ D.support → ∀ θ, vector (t,(x,θ)) = 0
  /-- On [0,T], the curl corrector vanishes outside the packet spatial support for every angular
  coordinate. -/
  corrector_zero_outside : ∀ (t : Icc (0 : ℝ) D.T) x, x ∉ D.support → ∀ θ,
    D.curlCorrector P vector (t,(x,θ)) = 0
  /-- On [0,T], pressure vanishes outside the packet spatial support for every angular
  coordinate. -/
  scalar_zero_outside : ∀ (t : Icc (0 : ℝ) D.T) x, x ∉ D.support → ∀ θ, scalar (t,(x,θ)) = 0
  /-- On [0,T], velocity is orthogonal to the current normal field at every spatial/angular
  point. -/
  vector_tangent : ∀ (t : Icc (0 : ℝ) D.T) x θ,
    ⟪D.normalField (t,(x,θ)),vector (t,(x,θ))⟫_ℝ = 0
  /-- At every real time and spatial point, the velocity integral over one angular period [0,P]
  is zero. -/
  vector_mean_zero : ∀ (t : ℝ) x, (∫ θ in (0 : ℝ)..P, vector (t,(x,θ))) = 0
  /-- At every real time, the pressure is smooth jointly in spatial and real angular
  coordinates. -/
  scalar_smooth : ∀ t : ℝ, ContDiff ℝ ∞ (fun y : ℝ^3 × ℝ ↦ scalar (t,y))
  /-- On [0,T], the linear strain/transport term of the sliced velocity jet plus the fast
  pressure-gradient term equals the raw forcing pointwise. -/
  jet_equation : ∀ (t : Icc (0 : ℝ) D.T) x θ,
    linearPart (D.strain (t,(x,θ))) (slicedJet (Icc (0 : ℝ) D.T) vector (t,(x,θ))) +
      fastPressure (D.normalField (t,(x,θ))) (pressureJet scalar (t,(x,θ))) = raw (t,(x,θ))

namespace Solution

variable {D : Data U} {raw : VectorField} (A : Solution P D raw)

/-- The pressure gradient `dπ` as a cylinder field. -/
@[expose] def scalarGradientField : Field P D.T (pressureGradient A.scalar) :=
  Euler.PacketCylinderField.scalarGradientField A.scalar A.pressurePath A.pressurePath_orbit
    A.scalar_eq_pointField

/-- The angular pressure force `∂θ π m₀` as a cylinder field. -/
@[expose]
def angularField : Field P D.T (fun z ↦ (pressureJet A.scalar z).2 angleDirection • D.m₀) :=
  angularGradientField P A.scalar A.pressurePath A.pressurePath_orbit A.scalar_eq_pointField D.m₀

/-- The pressure `π` is a gradient in the closed lifted gradient space. -/
def pressureWitness (κ : ℝ) (m : ℝ^3) : GradientWitness P D.T κ m A.scalar :=
  GradientWitness.compact A.scalar A.pressurePath A.pressurePath_orbit A.scalar_eq_pointField
    D.support D.support_compact A.scalar_zero_outside

/-- The pressure gradient `dπ` vanishes outside the spatial support of the data. -/
theorem scalarGradient_zero_outside (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (hx : x ∉ D.support)
    (θ : ℝ) : pressureGradient A.scalar (t,(x,θ)) = 0 :=
  pressureGradient_zero_outside A.scalar t D.support D.support_compact.isClosed
    (A.scalar_zero_outside t) x hx θ

/-- `A` and `C_A` are odd and `π` is even under the joint reflection `(x, θ) ↦ (-x, -θ)`. -/
structure JointParity : Prop where
  /-- On [0,T], velocity changes sign under the joint reflection (x,θ) ↦ (-x,-θ). -/
  vector_odd : ∀ (t : Icc (0 : ℝ) D.T) x θ, A.vector (t,(-x,-θ)) = -A.vector (t,(x,θ))
  /-- On [0,T], the curl corrector changes sign under the joint spatial/angular reflection. -/
  corrector_odd : ∀ (t : Icc (0 : ℝ) D.T) x θ,
    D.curlCorrector P A.vector (t,(-x,-θ)) = -D.curlCorrector P A.vector (t,(x,θ))
  /-- On [0,T], pressure is unchanged under the joint reflection (x,θ) ↦ (-x,-θ). -/
  scalar_even : ∀ (t : Icc (0 : ℝ) D.T) x θ, A.scalar (t,(-x,-θ)) = A.scalar (t,(x,θ))

end Solution

/-- A transverse inverse: a solution for every admissible forcing. -/
structure Solver (P : ℝ) [Fact (0 < P)] (D : Data U) where
  /-- The solution with forcing `G`. -/
  solve : ∀ {raw : VectorField}, Forcing P D raw → Solution P D raw

namespace Solver

variable {D : Data U} (S : Solver P D)

/-- The total raw-field map of the solver, `(0,0)` on inputs that are not admissible. -/
@[expose] def highSolve (raw : VectorField) : VectorField × ScalarField := by
  classical
  exact if h : Nonempty (Forcing P D raw) then
    ((S.solve (Classical.choice h)).vector,(S.solve (Classical.choice h)).scalar)
  else (0,0)

/-- On admissible forcing the high solve is the solution of the chosen witness. -/
theorem highSolve_of_admissible {raw : VectorField} (h : Nonempty (Forcing P D raw)) :
    S.highSolve raw =
      ((S.solve (Classical.choice h)).vector,(S.solve (Classical.choice h)).scalar) := by
  simp only [highSolve,dite_eq_left h]

/-- The solver maps jointly odd forcing to solutions with the joint parity. -/
@[expose] def PreservesParity : Prop :=
  ∀ {raw : VectorField} (G : Forcing P D raw), Euler.PacketCylinderField.JointOdd D.T raw →
    (S.solve G).JointParity

end Solver

namespace Forcing

variable [CompleteSpace U] {D : Data U} {raw : VectorField} (G : Forcing P D raw)
  (I : InitialData P D)

/-- The forward solution from the initial data `I`. -/
@[expose] def solution : Solution P D raw where
  vector := G.vector I
  vectorDerivative := G.vectorDerivative I
  scalar := G.scalar I
  correctorDerivative := G.correctorDerivative I
  vectorField := G.vectorField I
  vectorDerivativeField := G.vectorDerivativeField I
  vectorField_time := G.vectorField_time I
  correctorField := G.curlCorrectorField I
  correctorDerivativeField := G.correctorDerivativeField I
  correctorField_time := G.curlCorrectorField_time I
  pressurePath := G.pressurePath I
  pressurePath_orbit := G.pressurePath_orbit I
  scalar_eq_pointField := G.scalar_eq_pointField I
  vector_zero_outside := G.vector_zero_outside I
  corrector_zero_outside t x hx θ :=
    (G.curlCorrector_eq I t x θ).trans (G.corrector_zero_outside I t x hx θ)
  scalar_zero_outside t := G.scalar_zero_outside I t
  vector_tangent t := G.vector_tangent I t
  vector_mean_zero := G.vector_mean_zero I
  scalar_smooth := G.scalar_spatial_smooth I
  jet_equation := by exact G.jet_equation I

/-- For even data and odd initial data, the forward solution of odd forcing has the joint parity. -/
theorem solution_jointParity (hSym : ∀ x, -x ∈ D.support ↔ x ∈ D.support)
    (hF : ∀ t x, D.F.field t (-x) = D.F.field t x) (hM : ∀ t x, D.M.field t (-x) = D.M.field t x)
    (hraw : Euler.PacketCylinderField.JointOdd D.T raw)
    (hI : Euler.CylinderFieldReflection.reflection P (I.value : CylinderL2 P U) =
      -(I.value : CylinderL2 P U)) :
    (G.solution I).JointParity where
  vector_odd := G.vector_odd I hSym hF hM hraw hI
  corrector_odd t x θ := by
    change D.curlCorrector P (G.vector I) _ = -D.curlCorrector P (G.vector I) _
    rw [G.curlCorrector_eq I t (-x) (-θ),G.curlCorrector_eq I t x θ]
    exact G.corrector_odd_of_data I hSym hF hM hraw hI t x θ
  scalar_even := G.scalar_even I hSym hF hM hraw hI

end Forcing

/-- The forward solver from the initial data `I`. -/
@[expose] def Solver.forward [CompleteSpace U] {D : Data U} (I : InitialData P D) : Solver P D :=
  ⟨fun G ↦ G.solution I⟩

/-- For even data and odd initial data, the forward solver preserves the joint parity. -/
theorem Solver.forward_preservesParity [CompleteSpace U] {D : Data U} (I : InitialData P D)
    (hSym : ∀ x, -x ∈ D.support ↔ x ∈ D.support)
    (hF : ∀ t x, D.F.field t (-x) = D.F.field t x) (hM : ∀ t x, D.M.field t (-x) = D.M.field t x)
    (hI : Euler.CylinderFieldReflection.reflection P (I.value : CylinderL2 P U) =
      -(I.value : CylinderL2 P U)) :
    (Solver.forward I).PreservesParity := fun G hraw ↦
  G.solution_jointParity I hSym hF hM hraw hI

end Euler.TransversePacketProvider

namespace Euler.TransversePacketJoin

open Set Euler.TransversePacketProvider Euler.PacketProfileRecursion

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))

/-- The solution joined from the history `B` on `[0, τ]` and its forward continuation. -/
@[expose] def solution {raw : VectorField} (G : Forcing P D raw) : Solution P D raw where
  vector := vector τ hτ hτT B G
  vectorDerivative := vectorDerivative τ hτ hτT B G
  scalar := scalar τ hτ hτT B G
  correctorDerivative := correctorDerivative τ hτ hτT B G
  vectorField := vectorField τ hτ hτT B G
  vectorDerivativeField := vectorDerivativeField τ hτ hτT B G
  vectorField_time := vectorField_time τ hτ hτT B G
  correctorField := correctorField τ hτ hτT B G
  correctorDerivativeField := correctorDerivativeField τ hτ hτT B G
  correctorField_time := correctorField_time τ hτ hτT B G
  pressurePath := pressurePath τ hτ hτT B G
  pressurePath_orbit := pressurePath_orbit τ hτ hτT B G
  scalar_eq_pointField := scalar_eq_pointField τ hτ hτT B G
  vector_zero_outside := vector_zero_outside τ hτ hτT B G
  corrector_zero_outside t x hx θ := by
    exact (curlCorrector_eq τ hτ hτT B G t x θ).trans
      (corrector_zero_outside τ hτ hτT B G t x hx θ)
  scalar_zero_outside := scalar_zero_outside τ hτ hτT B G
  vector_tangent := by exact vector_tangent τ hτ hτT B G
  vector_mean_zero := vector_mean_zero τ hτ hτT B G
  scalar_smooth := by exact scalar_smooth τ hτ hτT B G
  jet_equation := by exact jet_equation τ hτ hτT B G

/-- The solver joined from the history `B` on `[0, τ]`. -/
@[expose] def _root_.Euler.TransversePacketProvider.Solver.joined : Solver P D :=
  ⟨fun G ↦ solution τ hτ hτT B G⟩

/-- For even data and an even history, the joined solver preserves the joint parity. -/
theorem _root_.Euler.TransversePacketProvider.Solver.joined_preservesParity
    (hSym : ∀ x, -x ∈ D.support ↔ x ∈ D.support)
    (hF : ∀ t x, D.F.field t (-x) = D.F.field t x) (hM : ∀ t x, D.M.field t (-x) = D.M.field t x)
    (hH : ∀ t x, B.H.field t (-x) = B.H.field t x) :
    (Solver.joined (P := P) τ hτ hτT B).PreservesParity := fun G hraw ↦
  { vector_odd := vector_odd τ hτ hτT B G hSym hF hM hH hraw
    corrector_odd := curlCorrector_odd τ hτ hτT B G hSym hF hM hH hraw
    scalar_even := scalar_even τ hτ hτT B G hSym hF hM hH hraw }

end Euler.TransversePacketJoin

namespace Euler.TransversePacketPrimary

open Set Euler.TransversePacketProvider Euler.PacketProfileRecursion

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) (Y : InitialData P D)

/-- The homogeneous solution with terminal data `Y`: the history on `[0, τ]` and the forward
continuation (3.9). -/
@[expose] def solution : Solution P D 0 where
  vector := vector τ hτ hτT B Y
  vectorDerivative := vectorDerivative τ hτ hτT B Y
  scalar := scalar τ hτ hτT B Y
  correctorDerivative := correctorDerivative τ hτ hτT B Y
  vectorField := vectorField τ hτ hτT B Y
  vectorDerivativeField := vectorDerivativeField τ hτ hτT B Y
  vectorField_time := vectorField_time τ hτ hτT B Y
  correctorField := correctorField τ hτ hτT B Y
  correctorDerivativeField := correctorDerivativeField τ hτ hτT B Y
  correctorField_time := correctorField_time τ hτ hτT B Y
  pressurePath := pressurePath τ hτ hτT B Y
  pressurePath_orbit := pressurePath_orbit τ hτ hτT B Y
  scalar_eq_pointField := scalar_eq_pointField τ hτ hτT B Y
  vector_zero_outside := vector_zero_outside τ hτ hτT B Y
  corrector_zero_outside t x hx θ :=
    (curlCorrector_eq τ hτ hτT B Y t x θ).trans (corrector_zero_outside τ hτ hτT B Y t x hx θ)
  scalar_zero_outside t := by exact scalar_zero_outside τ hτ hτT B Y t
  vector_tangent := vector_tangent τ hτ hτT B Y
  vector_mean_zero := vector_mean_zero τ hτ hτT B Y
  scalar_smooth := scalar_smooth τ hτ hτT B Y
  jet_equation := by exact jet_equation τ hτ hτT B Y

open Euler.CylinderFieldReflection Euler.LpCylinderTranslation in
/-- For even data and history and odd terminal data, the homogeneous solution has the joint
parity. -/
theorem solution_jointParity (hSym : ∀ x, -x ∈ D.support ↔ x ∈ D.support)
    (hF : ∀ t x, D.F.field t (-x) = D.F.field t x) (hM : ∀ t x, D.M.field t (-x) = D.M.field t x)
    (hH : ∀ t x, B.H.field t (-x) = B.H.field t x)
    (hY : reflection P (Y.value : CylinderL2 P U) = -(Y.value : CylinderL2 P U)) :
    (solution τ hτ hτT B Y).JointParity where
  vector_odd := vector_odd τ hτ hτT B Y hSym hF hM hH hY
  corrector_odd := curlCorrector_odd τ hτ hτT B Y hSym hF hM hH hY
  scalar_even := scalar_even τ hτ hτT B Y hSym hF hM hH hY

end Euler.TransversePacketPrimary
