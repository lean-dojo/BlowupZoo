/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.ShapeJetEntry
public import NavierStokes.Unforced.CertCell.ShapeKnots
public import NavierStokes.Unforced.CertCell.ShapeKnotsNull
public import NavierStokes.Unforced.CertCell.StatementDefs

/-!
# Jets with scaled derivatives and Jacobi bubbles: definitions and the entry they give

The data of a cell system store the jets in a scaled form: the polynomial of a derivative of order
`p` at a break is divided by the `p`-th power of a local scale, and the bubbles are Jacobi
polynomials times a weight. `Breakdown.CertCell.GivenShape.layerShapeFacts_of_scaled` shows that
`JetParts`, `ScaledJetParts` and `IsScaledJetEntry D X F S` give `LayerShapeFacts D X`.
`Breakdown.CertCell.GivenShape.ScaledJetParts` contains the two statements that the scaled form
gives the same splines and valid jet data. `Breakdown.CertCell.cellJunctions_of_parts` in
`NavierStokes.Unforced.CertCell.CellLayerJunctions` and
`NavierStokes.Unforced.CertCell.TopStatements` use the theorem.

## Motivation

The data of a cell system store the jets of the splines in a scaled form: derivatives at a
mesh point are divided by powers of a local scale, and the functions inside a cell are
Jacobi polynomials times a weight. This module defines the scaled form, states that it
gives the same splines and valid jet data, and derives the entry condition for jets from
the entry condition for scaled jets. It serves the given field of the cell layer (question
`unforced`).

## The idea

A scaled jet axis adds to a jet axis a scale for each break and a constant for each bubble
index. The polynomial of a node `(k, p)` is the nodal polynomial divided by the `p`-th
power of the scale of the break `k`. The polynomial of a bubble `j` on a cell `[a, b]` is
`c_j (1 - ξ²)^n P_j(ξ)`, where `ξ` is the affine variable of the cell with values in
`[-1, 1]`, `n` the depth and `P_j` the polynomial `symmetricJacobi (2n) j`. Both are
combinations of the plain basis polynomials, with the matrix `convert`; `toJet` applies the
matrix to the coefficients. In a scaled jet entry the second derivative of the given field
is the second derivative of the shape field set to zero on the knot set of the splines
(`knotZeroHess`), a null set; the facts about the model are transferred across this
change.

## Main results

* **definition** `Breakdown.CertCell.GivenShape.cellVariable`,
  `Breakdown.CertCell.GivenShape.jacobiBubble`: the polynomial `2X/(b - a) - (a + b)/(b - a)`
  and the bubble `c (1 - ξ²)^n · symmetricJacobi (2n) j (ξ)` with `ξ` the cell variable.
* **definition** `Breakdown.CertCell.GivenShape.ScaledJetAxis.dofPoly`,
  `Breakdown.CertCell.GivenShape.ScaledJetSpline.toSpline`: the polynomials of the scaled
  degrees of freedom on a cell, and the spline with these polynomials and the stored
  coefficients.
* **definition** `Breakdown.CertCell.GivenShape.ScaledSplineAgreementHolds`: for every
  scaled jet spline `H` on the two reference intervals, `H.toJet.toSpline` agrees with
  `H.toSpline`.
* **definition** `Breakdown.CertCell.GivenShape.ScaledJetDataHolds`: valid scaled jet data
  `S` give valid jet data `S.toJets`.
* **definition** `Breakdown.CertCell.GivenShape.ScaledJetParts`: the triple of `JetParts`
  and the two statements above.
* **all** `Breakdown.CertCell.GivenShape.givenJetEntry_of_scaled`: `ScaledJetParts` and
  `IsScaledJetEntry D X F S` give `IsGivenJetEntry` for the data `D` with `givenHess`
  replaced by `shapeHess F.params F.model`, and the jets `S.toJets`.
* **all** `Breakdown.CertCell.GivenShape.layerShapeFacts_of_scaled`: `JetParts`,
  `ScaledJetParts` and `IsScaledJetEntry D X F S` give `LayerShapeFacts D X`.

## Relations

The scaled data and `Breakdown.CertCell.GivenShape.IsScaledJetEntry` are defined in
`NavierStokes.Unforced.CertCell.StatementDefs`. The module uses
`Breakdown.CertCell.GivenShape.layerShapeFacts_of_jets` of
`NavierStokes.Unforced.CertCell.ShapeJetEntry` and the knot sets of
`NavierStokes.Unforced.CertCell.ShapeKnots` and
`NavierStokes.Unforced.CertCell.ShapeKnotsNull`. The two statements are proved in
`NavierStokes.Unforced.CertCell.ShapeJetScaledAgree` and
`NavierStokes.Unforced.CertCell.ShapeJetScaledValid`. The theorems are used by
`NavierStokes.Unforced.CertCell.CellLayerJunctions`,
`NavierStokes.Unforced.CertCell.TopStatements` and
`NavierStokes.Unforced.CellReduction.CellLayerBreakdownCompose`.

## What stays open

`JetParts` and `ScaledJetParts` are hypotheses of the two theorems; they are closed in
`NavierStokes.Unforced.CertCell.CellLayerJunctions` and
`NavierStokes.Unforced.CertCell.CellLayerPartProofs`. That the data of a cell system form a
scaled jet entry is the condition `given_shape` of the cell system.
-/

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

open CellCert.GivenFields (Spline cellCount)

def cellVariable (a b : ℝ) : Polynomial ℝ :=
  Polynomial.C (2 / (b - a)) * Polynomial.X - Polynomial.C ((a + b) / (b - a))

def jacobiBubble (n j : ℕ) (c a b : ℝ) : Polynomial ℂ :=
  (Polynomial.C c * (1 - cellVariable a b ^ 2) ^ n * (symmetricJacobi (2 * n) j).comp (cellVariable a b)).map
    (algebraMap ℝ ℂ)

namespace ScaledJetAxis

def dofPoly (A : ScaledJetAxis) (i : ℕ) : JetDof → Polynomial ℂ
  | .node k p => Polynomial.C ((((A.scale.getD k 1)⁻¹ ^ p : ℝ) : ℂ)) * A.base.dofPoly i (.node k p)
  | .bubble i' j =>
    if i' = i ∧ j < A.bubbleCount then
      jacobiBubble A.depth j (A.bubbleConst.getD j 0) (A.breaks.getD i 0) (A.breaks.getD (i + 1) 0)
    else 0

end ScaledJetAxis

namespace ScaledJetSpline

def toSpline (H : ScaledJetSpline) : Spline :=
  ⟨⟨H.tAxis.breaks, H.xAxis.breaks⟩, fun i j => ∑ d ∈ H.tAxis.base.dofs, ∑ e ∈ H.xAxis.base.dofs,
    MvPolynomial.C (H.coef d e) * embedFirst (H.tAxis.dofPoly i d) * embedSecond (H.xAxis.dofPoly j e)⟩

end ScaledJetSpline

namespace ScaledKeyData

end ScaledKeyData

namespace ScaledJetData

end ScaledJetData

/-- The proposition that the scaled form of a jet spline gives the same spline as its plain form.
For every scaled jet spline `H` with `IsJetAxis H.tAxis.base 0 1` and
`IsJetAxis H.xAxis.base (-1) 1`, `SplineAgrees H.toJet.toSpline H.toSpline`. -/
def ScaledSplineAgreementHolds : Prop :=
  ∀ H : ScaledJetSpline, IsJetAxis H.tAxis.base 0 1 → IsJetAxis H.xAxis.base (-1) 1 →
    SplineAgrees H.toJet.toSpline H.toSpline

/-- The proposition that valid scaled jet data give valid jet data: `IsScaledJetData S` implies
`IsGivenJetData S.toJets` for every `S`. -/
def ScaledJetDataHolds : Prop :=
  ∀ S : ScaledJetData, IsScaledJetData S → IsGivenJetData S.toJets

/-- The three propositions `JetParts`, `ScaledSplineAgreementHolds` and `ScaledJetDataHolds` as one
structure. The second says that the scaled form of a jet spline gives the same spline as its plain
form, the third that valid scaled jet data give valid jet data. -/
structure ScaledJetParts : Prop where
  jets : JetParts
  agrees : ScaledSplineAgreementHolds
  data_valid : ScaledJetDataHolds

/-- If `ScaledJetParts`, then a scaled jet entry gives a given jet entry, with the second derivative
of the shape field as `givenHess`. That is, `IsScaledJetEntry D X F S` implies `IsGivenJetEntry { D
with givenHess := shapeHess F.params F.model } X F S.toJets`. -/
theorem givenJetEntry_of_scaled (h : ScaledJetParts) {k : ℕ} {C : Type} {nE nM : ℕ}
    (D : CellLayerData k C nE nM) (X : Instance.InstanceData k C nE nM) (F : GivenShapeEntry k)
    (S : ScaledJetData) (hS : IsScaledJetEntry D X F S) :
    IsGivenJetEntry { D with givenHess := shapeHess F.params F.model } X F S.toJets where
  jets := h.data_valid S hS.jets
  model_eq := hS.model_eq
  params_valid := hS.params_valid
  actuatorParams_valid := hS.actuatorParams_valid
  actuators_valid := hS.actuators_valid
  azimuth_eq := hS.azimuth_eq
  actuatorAzimuth_eq := hS.actuatorAzimuth_eq
  given_eq := hS.given_eq
  givenHess_eq := rfl
  labels_cover := hS.labels_cover
  labels_symm := hS.labels_symm
  actuator_eq := hS.actuator_eq
  actuatorModes_eq := hS.actuatorModes_eq


/-- A scaled jet entry gives the shape facts of the cell layer, `LayerShapeFacts D X`. The
hypotheses are `JetParts`, `ScaledJetParts` and `IsScaledJetEntry D X F S`. The proof applies
`layerShapeFacts_of_jets` to the data with `givenHess` replaced by `shapeHess F.params F.model`,
through `givenJetEntry_of_scaled`, and transfers the three facts on the second derivative to
`D.givenHess`, which is `shapeHess F.params F.model` set to zero where `KnotZero.planeOf y` lies in
`mirrorKnots F.params F.model`, a null set of points that the flip maps to itself. -/
theorem layerShapeFacts_of_scaled (hJ : JetParts) (h : ScaledJetParts)
    {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (X : Instance.InstanceData k C nE nM)
    (F : GivenShapeEntry k) (S : ScaledJetData) (hS : IsScaledJetEntry D X F S) : LayerShapeFacts D X := by
  have hF := layerShapeFacts_of_jets hJ { D with givenHess := shapeHess F.params F.model } X F S.toJets
    (givenJetEntry_of_scaled h D X F S hS)
  have hnull := KnotNull.shapeKnotsNullSpace F.params F.model hS.params_valid
  have hH : D.givenHess = KnotZero.zeroOn (mirrorKnots F.params F.model) (shapeHess F.params F.model) :=
    hS.givenHess_eq
  refine ⟨hF.actuator_shape, ?_, ?_, ?_, hF.harmonics_span⟩
  · rw [hH]
    exact KnotZero.flipModel_zeroOn (mirrorKnots_closed F.params F.model) hF.flip_model
  · obtain ⟨B, hB⟩ := hF.model_state
    rw [hH]
    exact ⟨B, KnotZero.weakHessianState_zeroOn hnull hB⟩
  · rw [hH]
    exact KnotZero.harmonicExpansion_zeroOn _ hF.model_harmonics

end GivenShape

end CertCell

end Breakdown
