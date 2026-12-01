/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StrainFace
public import NavierStokes.Unforced.FracCell.StrainFaceFaceTraceFree
public import NavierStokes.Unforced.FracCell.StrainFaceSideStripIntegrable
public import NavierStokes.Unforced.FracCell.StrainFaceRadialTangent
public import NavierStokes.Unforced.FracCell.StrainFaceRadialTurn
public import NavierStokes.Unforced.FracCell.StrainFaceHeightNormal
public import NavierStokes.Unforced.FracCell.StrainFaceHeightTurn
public import NavierStokes.Unforced.FracCell.RadialMixedWeak
public import NavierStokes.Unforced.FracCell.CircleWeak
public import NavierStokes.Unforced.FracCell.ModeRadialWeakProof
public import PDE.Analysis.Scalar.Definitions

/-!
# Face moments of the gradient from the cell data: the closed proof

## Motivation

This module proves the goal of the family, `StrainFaceStatement`: for an admissible field,
every moment of an entry of a gradient mode on a face of a cell, against a basis polynomial
of degree at most `degSide`, is a fixed linear combination of the cell data. The only
hypothesis left is the integrability of the gradient modes on cells that touch the axis. It
serves the analogue with fractional dissipation, in the bound for one cell
(question `unforced`).

## The idea

In the frame `(r, θ, z)` the gradient has three kinds of entries on a face, and the
derivative across the face is a datum (`sideGradientRow`). The derivative in the angle is
`1/r` times a combination of velocity components, so its moment is a combination of velocity
moments (`turnSideRow`). The derivative along the face is moved to the test polynomial by an
integration by parts, which leaves the values at the two corners (`cornerAt`) and a velocity
moment against the derivative of the polynomial. The proof evaluates the row `faceBaseRow`
on the data in these cases, for the two kinds of faces. One diagonal entry is treated apart:
the derivative across the face of the normal component is minus the sum of the other two
diagonal entries, because the gradient of an admissible field has trace zero. This trace
identity is used only where the statement needs it: on a radial face only when the face has
a row (the inner face of a cell on the axis is excluded), and on the faces `z = const`,
where the weight `r` makes the integrands integrable without a further hypothesis.

## Main results

* **all** `Breakdown.CellCert.CellFormula.strainFace_of_axis`: if
  `AxisGradModeIntegrableStatement` holds, then `StrainFaceStatement` holds: for every
  admissible tuple `x` in a valid layout `L` of a cell `K`, every resolved mode `n`, every
  face `e` (with `K.r₁ ≠ 0` if `e` is the inner radial face), all entries `a`, `b` and every
  `l ≤ L.degSide`, the value `L.strainFaceValue n x e a b l` is the sum over the data `d` of
  `L.strainFaceRow n e a b l d * L.trueData x d`.

The module has 14 private declarations: the twelve declarations of
`NavierStokes.Unforced.FracCell.StrainFace` again (rows evaluated on the data, polynomial
test functions, corner values), the trace identity on the faces `z = const` (`heightTrace`),
and the composition from seven statements (`strainFace_guarded`).

## Relations

The theorem composes `Breakdown.CellCert.CellFormula.sideVelocityEval_of`,
`Breakdown.CellCert.CellFormula.sideGradientEval_of`,
`Breakdown.CellCert.CellFormula.sideStripIntegrable_holds`,
`Breakdown.CellCert.CellFormula.radialTangent_holds`,
`Breakdown.CellCert.CellFormula.radialTurn_holds`,
`Breakdown.CellCert.CellFormula.heightNormal_holds`,
`Breakdown.CellCert.CellFormula.heightTurn_of_circle` and
`Breakdown.CellCert.CellFormula.faceTraceFree_of`, with
`Breakdown.CellCert.CellAnalysis.modeRadialWeak`,
`Breakdown.CellCert.CellFormula.radialMixedWeak_holds` and
`Breakdown.CellCert.CellEnergy.circleWeak` as inputs. It is used, with
`Breakdown.CellCert.CellFormula.axisGradModeIntegrable_holds`, by
`Breakdown.CellCert.CellFormula.strainFace_holds` in
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly` and by
`Breakdown.CellCert.CellFormula.layoutRowValue_holds` in
`NavierStokes.Unforced.FracCell.LayoutRowValue`.

## What stays open

`AxisGradModeIntegrableStatement` is a hypothesis of the theorem; it is proved in
`NavierStokes.Unforced.FracCell.AxisGradModeIntegrable`, so the two users have no hypothesis
left. The inner radial face of a cell on the axis has no row.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Matrix Set

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellFormula

open SteadyCert Assembly CellAnalysis

open Internal.StrainFaceFaceTraceFree in
private theorem heightTrace {k N : ℕ} (c : FracCellData k N) (K : CellBox)
    (S : CellScalars) (B : CellBases) (L : CellLayout) (hL : IsCellLayout c K S B L) (x : FieldTuple k)
    (hx : IsAdmissible c x) (n : ℤ) (i : Fin 2) (t : ℝ → ℝ) (htp : IsPolyFun t) :
    heightFaceMoment L.box (L.gradModeOf n x 0 0) (L.secondModeOf n x 0 0 2) i t
        + heightFaceMoment L.box (L.gradModeOf n x 1 1) (L.secondModeOf n x 1 1 2) i t
        + heightFaceMoment L.box (L.gradModeOf n x 2 2) (L.secondModeOf n x 2 2 2) i t = 0 := by
  have hK : IsCellBox K := hL.box_valid
  have hf : IsSecondOrderField L.order x.1 x.2.1 x.2.2.1 := by rw [hL.order_eq]; exact hx.1
  have ht : Continuous t := by
    obtain ⟨q, hq⟩ := htp
    rw [show t = fun u => q.eval u from funext hq]
    exact q.continuous
  have hz : K.z₁ ≤ K.z₂ := hK.z_order.2.le
  have hGw : ∀ a b : Fin 3, IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * gradMode L.order n x.2.1 a b p) K.rect :=
    fun a b => LowEntry.Internal.gradMode_int K hK L.order n hf.measurable_gradient hf.gradient_two a b
  have hH : ∀ a b e : Fin 3, IntegrableOn
      (fun p => (K.lineWeight p.1 : ℂ) * modeThird L.order n x.2.2.1 a b e p) K.rect :=
    fun a b e => third_int K hK hf n a b e
  rw [hL.box_eq]
  simp only [CellLayout.gradModeOf, CellLayout.secondModeOf]
  unfold heightFaceMoment
  split_ifs with h1
  · exact height_zero K K.z₂ K.z₁ (by rw [min_eq_right hz, max_eq_left hz]; rfl)
      (fun a => gradMode L.order n x.2.1 a a) (fun a => modeThird L.order n x.2.2.1 a a 2) t
      (fun a => height_int K (hGw a a) (hH a a 2) _ _ ht)
      (grad_sum K hK hf n) (third_sum K hK hf n 2)
  · exact height_zero K K.z₁ K.z₂ (by rw [min_eq_left hz, max_eq_right hz]; rfl)
      (fun a => gradMode L.order n x.2.1 a a) (fun a => modeThird L.order n x.2.2.1 a a 2) t
      (fun a => height_int K (hGw a a) (hH a a 2) _ _ ht)
      (grad_sum K hK hf n) (third_sum K hK hf n 2)

private theorem strainFace_guarded (hV : SideVelocityEvalStatement) (hG : SideGradientEvalStatement)
    (hRT : RadialTangentStatement) (hRU : RadialTurnStatement) (hHN : HeightNormalStatement)
    (hHU : HeightTurnStatement) (hA : AxisGradModeIntegrableStatement) : StrainFaceStatement := by
  intro k N c K S B L hL x hx n e a b l hl he
  have hb := hL.box_eq
  have hvel : ∀ (a' : Fin 3) (f : ℝ → ℝ), IsPolyFn (L.degSide + 1) f →
      rowValue L x (L.sideVelocityRow n e a' f) = L.sideVelocityValue n x e a' f :=
    fun a' f hf => hV c K S B L hL x hx n e a' f he hf
  have hgrad : ∀ (a' : Fin 3) (t : ℝ → ℝ), IsPolyFn L.degSide t →
      rowValue L x (L.sideGradientRow n e a' t) = L.sideGradientValue n x e a' t :=
    fun a' t ht => hG c K S B L hL x hx n e a' t he ht
  have hturn : ∀ (a' : Fin 3) (f : ℝ → ℝ), IsPolyFn (L.degSide + 1) f →
      rowValue L x (L.turnSideRow n e a' f) = L.turnValue n x e a' f := by
    intro a' f hf
    unfold CellLayout.turnSideRow CellLayout.turnValue
    dsimp only
    split_ifs
    · rw [rowValue_sub, rowValue_smul, hvel _ _ hf, hvel _ _ hf]
    · rw [rowValue_add, rowValue_smul, hvel _ _ hf, hvel _ _ hf]
    · rw [rowValue_smul, hvel _ _ hf]
  have pH : IsPolyFn l (L.bases.heightPoly l) := polyFn_sum l (L.bases.heightCoef l)
  have pR : IsPolyFn l (L.bases.radialPoly l) := polyFn_sum l (L.bases.radialCoef l)
  have hface : ∀ a' b' : Fin 3, rowValue L x (L.faceBaseRow n e a' b' l) = L.strainFaceValue n x e a' b' l := by
    intro a' b'
    unfold CellLayout.faceBaseRow CellLayout.strainFaceValue
    by_cases he2 : e.val < 2
    · rw [ite_eq_left he2, ite_eq_left he2]
      obtain rfl | rfl | rfl : b' = 0 ∨ b' = 1 ∨ b' = 2 := by fin_cases b' <;> simp
      · rw [ite_eq_right (by decide), ite_eq_right (by decide), hgrad _ _ (polyFn_mono pH hl)]
        unfold CellLayout.sideGradientValue
        rw [ite_eq_left he2]
      · rw [ite_eq_right (by decide), ite_eq_left rfl, rowValue_smul, hturn _ _ (polyFn_mono pH (by omega))]
        exact (hRU c K S B L hL x hx n e a' _ he2 he (polyFn_any pH)).symm
      · have hri : CellLayout.sideRadialIndex e = 1 ∨ K.r₁ ≠ 0 := by
          by_cases h0 : e.val = 0
          · exact Or.inr (he h0)
          · left
            unfold CellLayout.sideRadialIndex
            rw [ite_eq_right h0]
        rw [ite_eq_left rfl, rowValue_sub, rowValue_sub, rowValue_smul, rowValue_smul, corner_eval hL x n _ _ a' hri,
          corner_eval hL x n _ _ a' hri, hvel _ _ (polyFn_mono (polyFn_deriv pH) (by omega))]
        exact (hRT c K S B L hL x hx n e a' _ he2 he (polyFn_any pH)).symm
    · rw [ite_eq_right he2, ite_eq_right he2]
      have he2' : 2 ≤ e.val := by omega
      obtain rfl | rfl | rfl : b' = 0 ∨ b' = 1 ∨ b' = 2 := by fin_cases b' <;> simp
      · rw [ite_eq_left rfl, rowValue_sub, rowValue_sub, rowValue_smul, rowValue_smul, corner_eval hL x n 1 _ a' (Or.inl rfl),
          hvel _ _ (polyFn_mono (polyFn_deriv (polyFn_mulX pR)) (by omega)),
          hHN c K S B L hL x hx n e a' _ he2' (polyFn_any pR)]
        congr 1
        congr 1
        by_cases h0 : K.r₁ = 0
        · have h0' : L.box.r₁ = 0 := by rw [hb]; exact h0
          simp [h0']
        · rw [corner_eval hL x n 0 _ a' (Or.inr h0)]
      · rw [ite_eq_right (by decide), ite_eq_left rfl, hturn _ _ (polyFn_mono pR (by omega))]
        exact (hHU c K S B L hL x hx n e a' _ he2' (polyFn_any pR)).symm
      · rw [ite_eq_right (by decide), ite_eq_right (by decide), hgrad _ _ (polyFn_mono pR hl)]
        unfold CellLayout.sideGradientValue
        rw [ite_eq_right he2]
  show L.strainFaceValue n x e a b l = rowValue L x (L.strainFaceRow n e a b l)
  unfold CellLayout.strainFaceRow
  split_ifs with h1 h2
  · obtain ⟨he2, rfl, rfl⟩ := h1
    rw [rowValue_neg, rowValue_add, hface, hface]
    have hri0 : CellLayout.sideRadialIndex e = 0 → K.r₁ ≠ 0 := by
      intro h0
      refine he ?_
      by_contra hne
      unfold CellLayout.sideRadialIndex at h0
      rw [ite_eq_right hne] at h0
      exact absurd h0 (by decide)
    have htf := (faceTraceFree_of hA c K S B L hL x hx n (CellLayout.sideRadialIndex e) (L.bases.heightPoly l)
      (polyFn_any pH) hri0).1
    simp only [CellLayout.strainFaceValue, ite_eq_left he2]
    linear_combination htf
  · obtain ⟨he2, rfl, rfl⟩ := h2
    rw [rowValue_neg, rowValue_add, hface, hface]
    have htf := heightTrace c K S B L hL x hx n (CellLayout.sideHeightIndex e) (L.bases.radialPoly l) (polyFn_any pR)
    simp only [CellLayout.strainFaceValue, ite_eq_right (show ¬ e.val < 2 by omega)]
    linear_combination htf
  · exact (hface a b).symm

theorem strainFace_of_axis (hA : AxisGradModeIntegrableStatement) : StrainFaceStatement :=
  strainFace_guarded (sideVelocityEval_of sideStripIntegrable_holds) (sideGradientEval_of sideStripIntegrable_holds)
    radialTangent_holds radialTurn_holds (heightNormal_holds CellAnalysis.modeRadialWeak radialMixedWeak_holds)
    (heightTurn_of_circle sideStripIntegrable_holds CellEnergy.circleWeak) hA

end CellFormula

end CellCert

end Breakdown
