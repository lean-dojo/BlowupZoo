/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.LocalFieldDefs2
public import NavierStokes.Unforced.CertCell.LocalFaceSides
public import NavierStokes.Unforced.CertCell.LocalFaceTangent
public import NavierStokes.Unforced.CertCell.LocalFaceHeight
public import NavierStokes.Unforced.CertCell.LocalFaceStrip
public import NavierStokes.Unforced.CertCell.LocalFaceTraceFree
public import NavierStokes.Unforced.CertCell.LocalFaceTurn

/-!
# The strain moments on the faces of a cell are linear in the true data of a local field

The energy form of a cell uses the moments of every entry of the gradient on the four faces, and
only some of them are stored in the true data. By `Breakdown.CertCell.LocalField.localStrainFace`,
for a cell layout and a locally admissible tuple, `L.strainFaceValue n x e a b l = ∑ d,
L.strainFaceRow n e a b l d * L.trueData x d`. It needs `l ≤ L.degSide`, and `r₁ ≠ 0` for the inner
radial face. `Breakdown.CertCell.LocalField.localRepresents` concludes that the true data represent
the field, and `NavierStokes.Unforced.CertCell.HarmonicEnergyValueClosed` uses it.

## Motivation

The energy form of a cell uses the moments of every entry of the gradient on the four faces.
Only some of these are stored in the true data. This module proves that every strain face
moment of a field without the class symmetry is the value of an explicit row on the true
data, and concludes that the true data represent the field. It serves the cell calculus of
the cell layer (question `unforced`).

## The idea

Fix a face and an entry `(a, b)` of the gradient, where `b` is the direction of the
derivative. If `b` is normal to the face, the moment is a side gradient value, which the
layout evaluates by a row. If `b` is the angular direction, the angular identity replaces the
entry by modes of the velocity on the face, divided by the radius on a radial face. If `b`
is tangent to the face, integration by parts along the face moves the derivative to the test
polynomial and leaves two corner values. This gives all entries except that the layout
stores only two of the three diagonal entries: the third is minus the sum of the other two,
because the trace of the gradient vanishes on the face. Row by row, the proof rewrites the
row of the layout with linearity of the map that applies a row to the true data.

## Main results

* **all** `Breakdown.CertCell.LocalField.localStrainFace`: the proposition
  `LocalStrainFaceStatement`: for a cell layout, a locally admissible tuple, a resolved mode,
  a face (the inner radial face only if `r₁ ≠ 0`), entries `a`, `b` and `l ≤ L.degSide`,
  `L.strainFaceValue n x e a b l = ∑ d, L.strainFaceRow n e a b l d * L.trueData x d`.
* **all** `Breakdown.CertCell.LocalField.localRepresents`: the proposition
  `LocalRepresentsStatement`: the true data of a locally admissible tuple represent its
  velocity, gradient and second derivative (`Represents`).
* **all** `Breakdown.CertCell.LocalField.localStrainFace_of`: the strain face statement from
  the seven statements on side velocity rows, side gradient rows, radial tangent, radial
  turn, height normal, height turn and the vanishing trace on faces.
* **all** `Breakdown.CertCell.LocalField.localRepresents_of`: the representation from the
  strain face statement.

There are 13 further lemmas: linearity of `rowValue`, closure properties of polynomial
functions, two index identities, and a variant of the first implication with the radial
turn statement as its only hypothesis.

## Relations

The statements are defined in `NavierStokes.Unforced.CertCell.LocalFieldDefs2`. The seven
inputs are proved in `NavierStokes.Unforced.CertCell.LocalFaceSides`,
`NavierStokes.Unforced.CertCell.LocalFaceTangent`,
`NavierStokes.Unforced.CertCell.LocalFaceHeight`,
`NavierStokes.Unforced.CertCell.LocalFaceStrip`,
`NavierStokes.Unforced.CertCell.LocalFaceTraceFree` and
`NavierStokes.Unforced.CertCell.LocalFaceTurn`.
`NavierStokes.Unforced.CertCell.HarmonicEnergyValueClosed` uses
`Breakdown.CertCell.LocalField.localRepresents`.

The module uses the shared lemmas `Breakdown.CellCert.CellFormula.rowValue` of
`NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellFormula`.

The module uses the shared lemmas `Breakdown.CellCert.CellFormula.corner_eval` of
`NavierStokes.Unforced.FracCell.SegmentExpand`.

## What stays open

Nothing: the statements are proved for every cell layout and every locally admissible tuple.
-/

@[expose] public section

open MeasureTheory Matrix Set

noncomputable section

namespace Breakdown

namespace CertCell

namespace LocalField

open SteadyCert CellCert CellCert.Assembly CellCert.CellAnalysis CellCert.CellFormula CellCert.CellEnergy

namespace Internal.StrainFaceRows

theorem radialIndex_val (e : Fin 2) : CellLayout.sideRadialIndex ⟨e.val, by omega⟩ = e := by
  unfold CellLayout.sideRadialIndex
  fin_cases e <;> simp

theorem heightIndex_val (e : Fin 2) : CellLayout.sideHeightIndex ⟨e.val + 2, by omega⟩ = e := by
  unfold CellLayout.sideHeightIndex
  fin_cases e <;> simp

end Internal.StrainFaceRows

open Internal.StrainFaceRows

/-- The strain moments on the faces of a cell are rows applied to the true data, given seven
statements on face moments. The hypotheses are `LocalSideVelocityEvalStatement`,
`LocalSideGradientEvalStatement`, `LocalRadialTangentStatement`, `LocalRadialTurnStatement`,
`LocalHeightNormalStatement`, `LocalHeightTurnStatement` and `LocalFaceTraceFreeStatement`, and the
conclusion is `LocalStrainFaceStatement`. The proof evaluates the row `faceBaseRow` of each entry by
the direction of the derivative (normal: a side gradient row, angular: the turn statement, tangent:
corner values and a side velocity row), and gets the diagonal entry that the layout does not store
from the vanishing trace on the face. -/
theorem localStrainFace_of (hV : LocalSideVelocityEvalStatement) (hG : LocalSideGradientEvalStatement)
    (hRT : LocalRadialTangentStatement) (hRU : LocalRadialTurnStatement) (hHN : LocalHeightNormalStatement)
    (hHU : LocalHeightTurnStatement) (hTF : LocalFaceTraceFreeStatement) :
    LocalStrainFaceStatement := by
  intro k N c K S B L hL x hx n e a b l hl he
  have hb := hL.box_eq
  have hvel : ∀ (a' : Fin 3) (f : ℝ → ℝ), IsPolyFn (L.degSide + 1) f →
      CellCert.CellFormula.rowValue L x (L.sideVelocityRow n e a' f) = L.sideVelocityValue n x e a' f :=
    fun a' f hf => hV c K S B L hL x hx n e a' f he hf
  have hgrad : ∀ (a' : Fin 3) (t : ℝ → ℝ), IsPolyFn L.degSide t →
      CellCert.CellFormula.rowValue L x (L.sideGradientRow n e a' t) = L.sideGradientValue n x e a' t :=
    fun a' t ht => hG c K S B L hL x hx n e a' t he ht
  have hturn : ∀ (a' : Fin 3) (f : ℝ → ℝ), IsPolyFn (L.degSide + 1) f →
      CellCert.CellFormula.rowValue L x (L.turnSideRow n e a' f) = L.turnValue n x e a' f := by
    intro a' f hf
    unfold CellLayout.turnSideRow CellLayout.turnValue
    dsimp only
    split_ifs
    · rw [CellCert.CellFormula.rowValue_sub, CellCert.CellFormula.rowValue_smul, hvel _ _ hf, hvel _ _ hf]
    · rw [CellCert.CellFormula.rowValue_add, CellCert.CellFormula.rowValue_smul, hvel _ _ hf, hvel _ _ hf]
    · rw [CellCert.CellFormula.rowValue_smul, hvel _ _ hf]
  have pH : IsPolyFn l (L.bases.heightPoly l) := CellCert.CellFormula.polyFn_sum l (L.bases.heightCoef l)
  have pR : IsPolyFn l (L.bases.radialPoly l) := CellCert.CellFormula.polyFn_sum l (L.bases.radialCoef l)
  have hface : ∀ a' b' : Fin 3, CellCert.CellFormula.rowValue L x (L.faceBaseRow n e a' b' l) = L.strainFaceValue n x e a' b' l := by
    intro a' b'
    unfold CellLayout.faceBaseRow CellLayout.strainFaceValue
    by_cases he2 : e.val < 2
    · rw [ite_eq_left he2, ite_eq_left he2]
      obtain rfl | rfl | rfl : b' = 0 ∨ b' = 1 ∨ b' = 2 := by fin_cases b' <;> simp
      · rw [ite_eq_right (by decide), ite_eq_right (by decide), hgrad _ _ (CellCert.CellFormula.polyFn_mono pH hl)]
        unfold CellLayout.sideGradientValue
        rw [ite_eq_left he2]
      · rw [ite_eq_right (by decide), ite_eq_left rfl, CellCert.CellFormula.rowValue_smul, hturn _ _ (CellCert.CellFormula.polyFn_mono pH (by omega))]
        exact (hRU c K S B L hL x hx n e a' _ he2 he (CellCert.CellFormula.polyFn_any pH)).symm
      · have hri : CellLayout.sideRadialIndex e = 1 ∨ K.r₁ ≠ 0 := by
          by_cases h0 : e.val = 0
          · exact Or.inr (he h0)
          · left
            unfold CellLayout.sideRadialIndex
            rw [ite_eq_right h0]
        rw [ite_eq_left rfl, CellCert.CellFormula.rowValue_sub, CellCert.CellFormula.rowValue_sub, CellCert.CellFormula.rowValue_smul, CellCert.CellFormula.rowValue_smul, CellCert.CellFormula.corner_eval hL x n _ _ a' hri,
          CellCert.CellFormula.corner_eval hL x n _ _ a' hri, hvel _ _ (CellCert.CellFormula.polyFn_mono (CellCert.CellFormula.polyFn_deriv pH) (by omega))]
        exact (hRT c K S B L hL x hx n e a' _ he2 he (CellCert.CellFormula.polyFn_any pH)).symm
    · rw [ite_eq_right he2, ite_eq_right he2]
      have he2' : 2 ≤ e.val := by omega
      obtain rfl | rfl | rfl : b' = 0 ∨ b' = 1 ∨ b' = 2 := by fin_cases b' <;> simp
      · rw [ite_eq_left rfl, CellCert.CellFormula.rowValue_sub, CellCert.CellFormula.rowValue_sub, CellCert.CellFormula.rowValue_smul, CellCert.CellFormula.rowValue_smul,
          CellCert.CellFormula.corner_eval hL x n 1 _ a' (Or.inl rfl),
          hvel _ _ (CellCert.CellFormula.polyFn_mono (CellCert.CellFormula.polyFn_deriv (CellCert.CellFormula.polyFn_mulX pR)) (by omega)),
          hHN c K S B L hL x hx n e a' _ he2' (CellCert.CellFormula.polyFn_any pR)]
        congr 1
        congr 1
        by_cases h0 : K.r₁ = 0
        · have h0' : L.box.r₁ = 0 := by rw [hb]; exact h0
          simp [h0']
        · rw [CellCert.CellFormula.corner_eval hL x n 0 _ a' (Or.inr h0)]
      · rw [ite_eq_right (by decide), ite_eq_left rfl, hturn _ _ (CellCert.CellFormula.polyFn_mono pR (by omega))]
        exact (hHU c K S B L hL x hx n e a' _ he2' (CellCert.CellFormula.polyFn_any pR)).symm
      · rw [ite_eq_right (by decide), ite_eq_right (by decide), hgrad _ _ (CellCert.CellFormula.polyFn_mono pR hl)]
        unfold CellLayout.sideGradientValue
        rw [ite_eq_right he2]
  show L.strainFaceValue n x e a b l = CellCert.CellFormula.rowValue L x (L.strainFaceRow n e a b l)
  unfold CellLayout.strainFaceRow
  split_ifs with h1 h2
  · obtain ⟨he2, rfl, rfl⟩ := h1
    rw [CellCert.CellFormula.rowValue_neg, CellCert.CellFormula.rowValue_add, hface, hface]
    have hri0 : CellLayout.sideRadialIndex e = 0 → K.r₁ ≠ 0 := by
      intro h0
      refine he ?_
      by_contra hne
      unfold CellLayout.sideRadialIndex at h0
      rw [ite_eq_right hne] at h0
      exact absurd h0 (by decide)
    have htf := (hTF c K S B L hL x hx n (CellLayout.sideRadialIndex e) (L.bases.heightPoly l)
      (CellCert.CellFormula.polyFn_any pH) hri0).1
    simp only [CellLayout.strainFaceValue, ite_eq_left he2]
    linear_combination htf
  · obtain ⟨he2, rfl, rfl⟩ := h2
    rw [CellCert.CellFormula.rowValue_neg, CellCert.CellFormula.rowValue_add, hface, hface]
    have htf := localFaceHeightTraceFree c K S B L hL x hx n (CellLayout.sideHeightIndex e) (L.bases.radialPoly l) (CellCert.CellFormula.polyFn_any pR)
    simp only [CellLayout.strainFaceValue, ite_eq_right (show ¬ e.val < 2 by omega)]
    linear_combination htf
  · exact (hface a b).symm

/-- The strain face statement `LocalStrainFaceStatement` follows from `LocalRadialTurnStatement`
alone. The proof is `localStrainFace_of` applied to the six other inputs: `localSideVelocityEval_of`
and `localSideGradientEval_of` with `localSideStripIntegrable`, `localRadialTangent`,
`localHeightNormal`, `localHeightTurn_of` and `localFaceTraceFree`. -/
theorem localStrainFace_of_turn (hRU : LocalRadialTurnStatement) : LocalStrainFaceStatement :=
  localStrainFace_of (localSideVelocityEval_of localSideStripIntegrable)
    (localSideGradientEval_of localSideStripIntegrable) localRadialTangent hRU localHeightNormal
    (localHeightTurn_of localSideStripIntegrable) localFaceTraceFree

/-- If `LocalStrainFaceStatement` holds, the true data of a locally admissible tuple represent its
velocity, gradient and second derivative. This is the proposition `LocalRepresentsStatement`:
`Represents K B (layoutIndex L) c.order x.1 x.2.1 x.2.2.1 (L.trueData x)` for every cell layout `L`
with `IsCellLayout c K S B L` and every `x` with `IsLocalAdmissible x`. The hypothesis says that
every strain face moment is the value of a row on the true data: `L.strainFaceValue n x e a b l = ∑
d, L.strainFaceRow n e a b l d * L.trueData x d` for `l ≤ L.degSide`, on the inner radial face only
if `K.r₁ ≠ 0`. -/
theorem localRepresents_of (hSF : LocalStrainFaceStatement) : LocalRepresentsStatement := by
  intro k N c K S B L hL x hx
  have ho := hL.order_eq
  have hb := hL.box_eq
  have hbs := hL.bases_eq
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n a b j l
    show L.trueData x (CellDatum.lowStrain n a b j l) = _
    simp only [CellDatum.lowStrain, CellLayout.trueData, Sum.elim_inl, CellLayout.gradModeOf]
    rw [ho, hb, hbs]
  · intro n a j l
    show L.trueData x (CellDatum.lowVelocity n a j l) = _
    simp only [CellDatum.lowVelocity, CellLayout.trueData, Sum.elim_inl, Sum.elim_inr]
    unfold CellLayout.velMode
    rw [ho, hb, hbs]
  · intro n e a b l he
    show CellCert.CellFormula.linForm (L.strainFaceRow n ⟨e.val, by omega⟩ a b l) (L.trueData x) = _
    have hl : (l : ℕ) ≤ L.degSide := by have := l.isLt; omega
    have h := hSF c K S B L hL x hx n ⟨e.val, by omega⟩ a b l hl (fun h => he (Fin.ext h))
    rw [CellCert.CellFormula.linForm, ← h]
    simp only [CellLayout.strainFaceValue, CellLayout.gradModeOf, CellLayout.secondModeOf]
    rw [ite_eq_left (show e.val < 2 by omega), radialIndex_val, ho, hb, hbs]
    rfl
  · intro n e a b j
    show CellCert.CellFormula.linForm (L.strainFaceRow n ⟨e.val + 2, by omega⟩ a b j) (L.trueData x) = _
    have hl : (j : ℕ) ≤ L.degSide := by have := j.isLt; omega
    have h := hSF c K S B L hL x hx n ⟨e.val + 2, by omega⟩ a b j hl (fun h => by simp at h)
    rw [CellCert.CellFormula.linForm, ← h]
    simp only [CellLayout.strainFaceValue, CellLayout.gradModeOf, CellLayout.secondModeOf]
    rw [ite_eq_right (show ¬ (e.val + 2 < 2) by omega), heightIndex_val, ho, hb, hbs]
    rfl

/-- Every strain moment on a face of a cell is an explicit row applied to the true data of a locally
admissible tuple. For a cell layout, a resolved mode `n`, a face `e` (the inner radial face only if
`r₁ ≠ 0`), entries `a`, `b` and `l ≤ L.degSide`, `L.strainFaceValue n x e a b l = ∑ d,
L.strainFaceRow n e a b l d * L.trueData x d`. The proof is `localStrainFace_of_turn` applied to
`localRadialTurn`. -/
theorem localStrainFace : LocalStrainFaceStatement :=
  localStrainFace_of_turn localRadialTurn

/-- The true data of a locally admissible tuple represent its velocity, gradient and second
derivative. For a cell layout `L`, the vector `L.trueData x` satisfies `Represents`: its strain and
velocity slots are the basis coefficients of the modes, and its face rows give the face moments of
the gradient modes. The proof is `localRepresents_of` applied to `localStrainFace`. -/
theorem localRepresents : LocalRepresentsStatement :=
  localRepresents_of localStrainFace

end LocalField

end CertCell

end Breakdown
