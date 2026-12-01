/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.InstanceStatements
public import Mathlib.RingTheory.Polynomial.Bernstein
public import NavierStokes.Unforced.CertCell.StatementDefs

/-!
# Scalar chart bounds and rational weight data: definitions and statements

Away from the origin, a chart bound is the function `t ^ a (1 - t) ^ d · s(t, x)` of the chart time
`t` and `x = y₂ / ‖y‖`, with `s` constant on the cells of a mesh.
`Breakdown.CertCell.ScalarShape.ChartBoundFacts` says that every chart bound is measurable and
axisymmetric, and that its mirror at the flipped point takes the value of the bound at the point.
The other definitions are mostly tables of fractions for weight values, with decidable conditions.
`NavierStokes.Unforced.CertCell.ScalarPlaneMin` proves `ChartBoundFacts` and
`NavierStokes.Unforced.CertCell.ShapeMeasurable` assumes it.

## Motivation

A cell system gives the pointwise bounds of the model, the speeds and the weights of the
coercive estimate as explicit scalar functions in the chart. The cell layer needs them to be
measurable, invariant under rotations about the axis and compatible with the flip. This
module states these facts for chart bounds, and it defines a description of weight values by
rational numbers. It serves the coercive clause of the extended certificate in the cell layer
(question `unforced`).

## The idea

A chart bound (`ChartBound`) is the function `t ^ a (1 - t) ^ d · s(t, x)` away from the
origin, with a fixed value at the origin; `t` is the chart time, `x = y₂ / ‖y‖`, and `s` is
constant on the cells of a tensor mesh, with one table of values for the upper half space and
one for the lower, and the smaller of the two values on the plane `y₂ = 0`. The mirror of a
chart bound exchanges the two tables. `ChartBoundFacts` is the proposition that every chart
bound is measurable and axisymmetric and that the mirror bound at the flipped point has the
value of the bound at the point.

The rest of the module is a second layer of data, in which every number is a fraction with an
integer numerator and a natural denominator. A rational mesh has fractions as breaks. A
coefficient table gives, on each cell, the coefficients of a polynomial in the Bernstein basis
of the cell. Conditions on such tables are written as equalities and inequalities between
integers, and are decidable: positive denominators, matching finite differences across the
breaks (joins of a given order), nonnegative coefficients, a constant core, a flat value at
`t = 0`, positive entries. Six propositions say that these conditions imply the corresponding
conditions on splines and step functions. Four theorems follow. Weight values given by
rational tables are valid if the six propositions hold and the tables satisfy the conditions.
They are flip closed if the tables are mirror closed. Bound values and speeds given by chart
bounds are axisymmetric and compatible with the flip if `ChartBoundFacts` holds and the tables
are mirror closed.

## Main results

* **definition** `Breakdown.CertCell.ScalarShape.ChartBound.mirror`: the chart bound with the
  mirrored step data and the same power and origin value.
* **definition** `Breakdown.CertCell.ScalarShape.ChartBoundFacts`: for all chart parameters
  `P` and chart bounds `B`, the function `B.eval P` is measurable and axisymmetric, and
  `B.mirror.eval P (flipPoint y) = B.eval P y` for every `y`.

The other declarations are the definitions and statements of the rational layer described
above; they are not listed here.

## Relations

`Breakdown.CertCell.ScalarShape.ChartBound` and its evaluation are defined in
`NavierStokes.Unforced.CertCell.StatementDefs`. `ChartBoundFacts` is proved in
`NavierStokes.Unforced.CertCell.ScalarPlaneMin`
(`Breakdown.CertCell.ScalarShape.chartBoundFacts`) and is a hypothesis of
`NavierStokes.Unforced.CertCell.ShapeMeasurable`,
`NavierStokes.Unforced.CertCell.AssemblyExteriorValueSets` and
`NavierStokes.Unforced.CertCell.TopStatements`.

## What stays open

The module contains definitions and statements; `ChartBoundFacts` is proved elsewhere in the
library. The theorem on the validity of rational weight values takes the six propositions of
the rational layer as hypotheses.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace ScalarShape

open CellCert.GivenFields (ChartParams IsChartParams chartT heightRatio Spline TensorMesh IsTensorMesh
  cellCount cellIndex atFirst atSecond tDeriv xDeriv)
open Instance (ChartScalar SplineJoins IsJoinedScalar IsConstantCore IsFlatAtOrigin HasNonnegValues StepDatum
  IsPositiveStep EpsGiven MuGiven WeightValues IsWeightValues IsFlipClosedValues)

namespace ChartBound

/-- The chart bound with the mirrored step data and the same power and origin value. -/
def mirror (B : ChartBound) : ChartBound := ⟨B.data.mirror, B.tPower, B.originValue⟩

end ChartBound

/-- The proposition that the function of a chart bound is measurable and axisymmetric, and that the
mirrored bound gives its flip. For all chart parameters `P` and chart bounds `B`, `B.eval P` is
measurable, `IsAxisymmetric (B.eval P)`, and `B.mirror.eval P (flipPoint y) = B.eval P y` for every
`y`. -/
def ChartBoundFacts : Prop :=
  ∀ (P : ChartParams) (B : ChartBound), Measurable (B.eval P) ∧ IsAxisymmetric (B.eval P) ∧
    ∀ y : Space, B.mirror.eval P (flipPoint y) = B.eval P y

structure Frac where
  num : ℤ
  den : ℕ

namespace Frac

def ofInt (n : ℤ) : Frac := ⟨n, 1⟩

def add (a b : Frac) : Frac := ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩

def mul (a b : Frac) : Frac := ⟨a.num * b.num, a.den * b.den⟩

def neg (a : Frac) : Frac := ⟨-a.num, a.den⟩

def sub (a b : Frac) : Frac := add a (neg b)

def pow (a : Frac) : ℕ → Frac
  | 0 => ofInt 1
  | n + 1 => mul (pow a n) a

def sum : List Frac → Frac
  | [] => ofInt 0
  | a :: l => add a (sum l)

end Frac

def fracAt (l : List Frac) (i : ℕ) (d : ℤ) : Frac := l.getD i (Frac.ofInt d)

structure RationalMesh where
  tBreaks : List Frac
  xBreaks : List Frac

namespace RationalMesh

def IsValid (M : RationalMesh) : Prop :=
  (∀ b ∈ M.tBreaks, 0 < b.den) ∧ (∀ b ∈ M.xBreaks, 0 < b.den) ∧
    M.tBreaks.IsChain (fun a b : Frac => a.num * (b.den : ℤ) < b.num * (a.den : ℤ)) ∧
    M.xBreaks.IsChain (fun a b : Frac => a.num * (b.den : ℤ) < b.num * (a.den : ℤ)) ∧
    (M.tBreaks.head?.map Frac.num) = some 0 ∧ (M.xBreaks.head?.map Frac.num) = some 0 ∧
    (M.tBreaks.getLast?.map (fun b : Frac => b.num - b.den)) = some 0 ∧
    (M.xBreaks.getLast?.map (fun b : Frac => b.num - b.den)) = some 0

def tCount (M : RationalMesh) : ℕ := M.tBreaks.length - 1

def xCount (M : RationalMesh) : ℕ := M.xBreaks.length - 1

def tWidth (M : RationalMesh) (i : ℕ) : Frac := Frac.sub (fracAt M.tBreaks (i + 1) 1) (fracAt M.tBreaks i 0)

def xWidth (M : RationalMesh) (j : ℕ) : Frac := Frac.sub (fracAt M.xBreaks (j + 1) 1) (fracAt M.xBreaks j 0)

end RationalMesh

def coefAt (c : List (List Frac)) (a b : ℕ) : Frac := fracAt (c.getD a []) b 0

def windowDiff (o : ℕ) (w : ℕ → Frac) : Frac :=
  Frac.sum ((List.range (o + 1)).map fun k =>
    Frac.mul (Frac.ofInt ((-1 : ℤ) ^ (o - k) * (Nat.choose o k : ℤ))) (w k))

def scaledDiff (o deg : ℕ) (w : ℕ → Frac) (h : Frac) : Frac :=
  Frac.mul (Frac.mul (windowDiff o w) (Frac.ofInt (Nat.descFactorial deg o : ℤ))) (Frac.pow h o)

def FracEq (a b : Frac) : Prop := a.num * (b.den : ℤ) = b.num * (a.den : ℤ)

instance (a b : Frac) : Decidable (FracEq a b) := by unfold FracEq; infer_instance

structure CoefficientHalf where
  mesh : RationalMesh
  degT : ℕ
  degX : ℕ
  coef : List (List (List (List Frac)))

namespace CoefficientHalf

variable (H : CoefficientHalf)

def cell (i j : ℕ) : List (List Frac) := (H.coef.getD i []).getD j []

def CoefDenPos : Prop :=
  ∀ i < H.mesh.tCount, ∀ j < H.mesh.xCount, ∀ a ≤ H.degT, ∀ b ≤ H.degX, 0 < (coefAt (H.cell i j) a b).den

def TJoins (a : ℕ) : Prop :=
  ∀ i < H.mesh.tCount, 1 ≤ i → ∀ j < H.mesh.xCount, ∀ o ≤ a, ∀ b ≤ H.degX,
    FracEq (scaledDiff o H.degT (fun k => coefAt (H.cell (i - 1) j) (H.degT - o + k) b) (H.mesh.tWidth i))
      (scaledDiff o H.degT (fun k => coefAt (H.cell i j) k b) (H.mesh.tWidth (i - 1)))

def XJoins (a : ℕ) : Prop :=
  ∀ j < H.mesh.xCount, 1 ≤ j → ∀ i < H.mesh.tCount, ∀ o ≤ a, ∀ t ≤ H.degT,
    FracEq (scaledDiff o H.degX (fun k => coefAt (H.cell i (j - 1)) t (H.degX - o + k)) (H.mesh.xWidth j))
      (scaledDiff o H.degX (fun k => coefAt (H.cell i j) t k) (H.mesh.xWidth (j - 1)))

def CoefNonneg : Prop :=
  ∀ i < H.mesh.tCount, ∀ j < H.mesh.xCount, ∀ a ≤ H.degT, ∀ b ≤ H.degX, 0 ≤ (coefAt (H.cell i j) a b).num

def CoefConstantBelow (tStar v : Frac) : Prop :=
  ∀ i < H.mesh.tCount,
    (fracAt H.mesh.tBreaks (i + 1) 1).num * (tStar.den : ℤ) ≤ tStar.num * ((fracAt H.mesh.tBreaks (i + 1) 1).den : ℤ) →
    ∀ j < H.mesh.xCount, ∀ a ≤ H.degT, ∀ b ≤ H.degX, FracEq (coefAt (H.cell i j) a b) v

def CoefFlatAtZero (v : Frac) : Prop :=
  ∀ j < H.mesh.xCount, ∀ b ≤ H.degX, FracEq (coefAt (H.cell 0 j) 0 b) v

instance (a : ℕ) : Decidable (H.TJoins a) := by unfold TJoins; infer_instance

instance (a : ℕ) : Decidable (H.XJoins a) := by unfold XJoins; infer_instance

instance : Decidable H.CoefNonneg := by unfold CoefNonneg; infer_instance

instance : Decidable H.CoefDenPos := by unfold CoefDenPos; infer_instance

instance (tStar v : Frac) : Decidable (H.CoefConstantBelow tStar v) := by unfold CoefConstantBelow; infer_instance

instance (v : Frac) : Decidable (H.CoefFlatAtZero v) := by unfold CoefFlatAtZero; infer_instance

end CoefficientHalf

instance (M : RationalMesh) : Decidable M.IsValid := by unfold RationalMesh.IsValid; infer_instance

structure CoefficientScalar where
  upper : CoefficientHalf
  lower : CoefficientHalf
  decay : ℕ

namespace CoefficientScalar

variable (B : CoefficientScalar)

def mirror : CoefficientScalar := ⟨B.lower, B.upper, B.decay⟩

def PlaneJoins (a : ℕ) : Prop :=
  ∀ i < B.upper.mesh.tCount, ∀ o ≤ a, ∀ t ≤ B.upper.degT,
    FracEq (scaledDiff o B.upper.degX (fun k => coefAt (B.upper.cell i 0) t k) (B.lower.mesh.xWidth 0))
      (Frac.mul (Frac.ofInt ((-1 : ℤ) ^ o))
        (scaledDiff o B.lower.degX (fun k => coefAt (B.lower.cell i 0) t k) (B.upper.mesh.xWidth 0)))

instance (a : ℕ) : Decidable (B.PlaneJoins a) := by unfold PlaneJoins; infer_instance

structure JoinClauses (a : ℕ) : Prop where
  upper_den : B.upper.CoefDenPos
  lower_den : B.lower.CoefDenPos
  same_t : B.upper.mesh.tBreaks = B.lower.mesh.tBreaks
  same_degT : B.upper.degT = B.lower.degT
  same_degX : B.upper.degX = B.lower.degX
  upper_t : B.upper.TJoins a
  upper_x : B.upper.XJoins a
  lower_t : B.lower.TJoins a
  lower_x : B.lower.XJoins a
  plane : B.PlaneJoins a

def CoefNonneg : Prop := B.upper.CoefDenPos ∧ B.lower.CoefDenPos ∧ B.upper.CoefNonneg ∧ B.lower.CoefNonneg

def CoefConstantCore (tStar v : Frac) : Prop :=
  0 < tStar.den ∧ 0 < v.den ∧ 0 < tStar.num ∧
    (∃ i < B.upper.mesh.tBreaks.length, FracEq (fracAt B.upper.mesh.tBreaks i 0) tStar) ∧ B.upper.CoefDenPos ∧
    B.lower.CoefDenPos ∧ B.upper.CoefConstantBelow tStar v ∧ B.lower.CoefConstantBelow tStar v

def CoefFlat (v : Frac) : Prop :=
  0 < v.den ∧ B.upper.CoefDenPos ∧ B.lower.CoefDenPos ∧ B.upper.CoefFlatAtZero v ∧ B.lower.CoefFlatAtZero v

end CoefficientScalar

structure StepValues where
  mesh : RationalMesh
  upper : List (List Frac)
  lower : List (List Frac)
  decay : ℤ

namespace StepValues

variable (T : StepValues)

def mirror : StepValues := ⟨T.mesh, T.lower, T.upper, T.decay⟩

def EntriesPositive : Prop :=
  T.mesh.IsValid ∧ ∀ i < T.mesh.tCount, ∀ j < T.mesh.xCount,
    0 < (coefAt T.upper i j).den ∧ 0 < (coefAt T.upper i j).num ∧
      0 < (coefAt T.lower i j).den ∧ 0 < (coefAt T.lower i j).num

instance : Decidable T.EntriesPositive := by unfold EntriesPositive; infer_instance

end StepValues

structure EpsValues where
  modes : Set (ℤ × ℤ)
  weight : CoefficientScalar
  share1 : StepValues
  share2 : StepValues
  len : StepValues
  t0 : StepValues
  t1 : StepValues
  t2 : StepValues
  t3 : StepValues
  scale : StepValues

structure MuValues where
  modes : Set (ℤ × ℤ)
  weight : CoefficientScalar
  share : StepValues
  t4 : StepValues
  eta : ℝ

def EpsValues.mirror (e : EpsValues) : EpsValues :=
  ⟨flipLabel '' e.modes, e.weight.mirror, e.share1.mirror, e.share2.mirror, e.len.mirror, e.t0.mirror,
    e.t1.mirror, e.t2.mirror, e.t3.mirror, e.scale.mirror⟩

def MuValues.mirror (u : MuValues) : MuValues :=
  ⟨flipLabel '' u.modes, u.weight.mirror, u.share.mirror, u.t4.mirror, u.eta⟩

structure RationalWeightValues (C : Type) (nE nM : ℕ) where
  chart : ChartParams
  centralRadius : Frac
  classOf : ℤ × ℤ → C
  strainWeight : C → CoefficientScalar
  vorticityWeight : C → CoefficientScalar
  eps : Fin nE → EpsValues
  mu : Fin nM → MuValues
  c : ℝ
  cμ : ℝ

def EpsValues.StepsPositive (e : EpsValues) : Prop :=
  e.share1.EntriesPositive ∧ e.share2.EntriesPositive ∧ e.len.EntriesPositive ∧ e.t0.EntriesPositive ∧
    e.t1.EntriesPositive ∧ e.t2.EntriesPositive ∧ e.t3.EntriesPositive ∧ e.scale.EntriesPositive

def MuValues.StepsPositive (u : MuValues) : Prop := u.share.EntriesPositive ∧ u.t4.EntriesPositive

structure WeightValuesShape {C : Type} {nE nM : ℕ} (W : RationalWeightValues C nE nM) : Prop where
  classes_finite : Finite C
  chart_valid : IsChartParams W.chart
  c_pos : 0 < W.c
  c_lt_one : W.c < 1
  cμ_pos : 0 < W.cμ
  cμ_lt_one : W.cμ < 1
  strain_meshes : ∀ c, (W.strainWeight c).upper.mesh.IsValid ∧ (W.strainWeight c).lower.mesh.IsValid
  vorticity_meshes : ∀ c, (W.vorticityWeight c).upper.mesh.IsValid ∧ (W.vorticityWeight c).lower.mesh.IsValid
  eps_meshes : ∀ β, (W.eps β).weight.upper.mesh.IsValid ∧ (W.eps β).weight.lower.mesh.IsValid
  mu_meshes : ∀ β, (W.mu β).weight.upper.mesh.IsValid ∧ (W.mu β).weight.lower.mesh.IsValid
  strain_decay : ∀ c, (W.strainWeight c).decay = 0
  vorticity_decay : ∀ c, (W.vorticityWeight c).decay = 0
  eps_decay : ∀ β, (W.eps β).weight.decay = 1
  mu_decay : ∀ β, (W.mu β).weight.decay = 2

structure WeightCoefficientsGiven {C : Type} {nE nM : ℕ} (W : RationalWeightValues C nE nM) : Prop where
  strain_joins_given : ∀ c, (W.strainWeight c).JoinClauses 2
  strain_core_given : ∀ c, ∃ v : Frac, (W.strainWeight c).CoefConstantCore W.centralRadius v
  strain_nonneg_given : ∀ c, (W.strainWeight c).CoefNonneg
  vorticity_joins_given : ∀ c, (W.vorticityWeight c).JoinClauses 2
  vorticity_core_given : ∀ c, ∃ v : Frac, (W.vorticityWeight c).CoefConstantCore W.centralRadius v
  eps_joins_given : ∀ β, (W.eps β).weight.JoinClauses 0
  eps_flat_given : ∀ β, ∃ v : Frac, (W.eps β).weight.CoefFlat v
  eps_nonneg_given : ∀ β, (W.eps β).weight.CoefNonneg
  eps_steps_given : ∀ β, (W.eps β).StepsPositive
  mu_joins_given : ∀ β, (W.mu β).weight.JoinClauses 0
  mu_flat_given : ∀ β, ∃ v : Frac, (W.mu β).weight.CoefFlat v
  mu_nonneg_given : ∀ β, (W.mu β).weight.CoefNonneg
  mu_steps_given : ∀ β, (W.mu β).StepsPositive
  mu_eta_given : ∀ β, 0 < (W.mu β).eta
  class_neg_given : ∀ ι, W.strainWeight (W.classOf (-ι)) = W.strainWeight (W.classOf ι) ∧
    W.vorticityWeight (W.classOf (-ι)) = W.vorticityWeight (W.classOf ι)

structure IsMirrorClosedRational {C : Type} {nE nM : ℕ} (W : RationalWeightValues C nE nM)
    (epsMirror : Equiv.Perm (Fin nE)) (muMirror : Equiv.Perm (Fin nM)) : Prop where
  strain_flip : ∀ ι, W.strainWeight (W.classOf (flipLabel ι)) = (W.strainWeight (W.classOf ι)).mirror
  vorticity_flip : ∀ ι, W.vorticityWeight (W.classOf (flipLabel ι)) = (W.vorticityWeight (W.classOf ι)).mirror
  eps_flip : ∀ β, W.eps (epsMirror β) = (W.eps β).mirror
  mu_flip : ∀ β, W.mu (muMirror β) = (W.mu β).mirror

structure BoundValueSetsMirrorClosed (T : BoundValues) : Prop where
  harmonics_flip : ∀ β ∈ T.harmonics, flipLabel β ∈ T.harmonics
  ampW_flip : ∀ β, T.ampW (flipLabel β) = (T.ampW β).mirror
  ampGradW_flip : ∀ β, T.ampGradW (flipLabel β) = (T.ampGradW β).mirror
  ampVort_flip : ∀ β, T.ampVort (flipLabel β) = (T.ampVort β).mirror
  ampGradVort_flip : ∀ β, T.ampGradVort (flipLabel β) = (T.ampGradVort β).mirror
  supVort_even : T.supVort.mirror = T.supVort
  supGradVort_even : T.supGradVort.mirror = T.supGradVort

structure BoundValuesFlipFacts (h : HarmonicBounds) : Prop where
  harmonics_flip : ∀ β ∈ h.harmonics, flipLabel β ∈ h.harmonics
  amplitudes_flip : ∀ β y, h.ampW (flipLabel β) (flipPoint y) = h.ampW β y
    ∧ h.ampGradW (flipLabel β) (flipPoint y) = h.ampGradW β y
    ∧ h.ampVort (flipLabel β) (flipPoint y) = h.ampVort β y
    ∧ h.ampGradVort (flipLabel β) (flipPoint y) = h.ampGradVort β y
  sups_flip : ∀ y, h.supVort (flipPoint y) = h.supVort y ∧ h.supGradVort (flipPoint y) = h.supGradVort y
  amplitudes_axi : ∀ β φ y, h.ampW β (axialRot φ y) = h.ampW β y
    ∧ h.ampGradW β (axialRot φ y) = h.ampGradW β y
    ∧ h.ampVort β (axialRot φ y) = h.ampVort β y
    ∧ h.ampGradVort β (axialRot φ y) = h.ampGradVort β y
  sups_axi : ∀ φ y, h.supVort (axialRot φ y) = h.supVort y ∧ h.supGradVort (axialRot φ y) = h.supGradVort y

end ScalarShape

end CertCell

end Breakdown
