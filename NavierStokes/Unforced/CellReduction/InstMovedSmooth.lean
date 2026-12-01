/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.InstMovedSmoothFactor
public import NavierStokes.Unforced.CertCell.CellLayerClosed
public import NavierStokes.Unforced.CertCell.ShapeFieldSmooth

/-!
# The profile family is jointly `C¹` in the parameter, the time and the point

The clause `profile_smooth` of an extended certificate asks that the profile `W(q, σ, y)` be `C¹` in
the three variables together, although the parameter `q` enters the radial phase inside an
exponential. `Breakdown.CellReduction.Instantiation.movedFieldJointSmooth_holds` proves this for the
profile defined by valid shape data, the proposition `MovedFieldJointSmoothHolds`. The proof starts
from the formula `Breakdown.CellReduction.Instantiation.Internal.keyVector_moved` for a key vector
with the phase `Φ + a X`. `NavierStokes.Unforced.CellReduction.CellLayerBreakdownClosed` passes it
to `Breakdown.CellReduction.Instantiation.instantiation_holds_of_open`.

## Motivation

The clause `profile_smooth` of an extended certificate asks that the profile `W(q, σ, y)` be
`C¹` in the three variables together. The parameter enters the radial phase, inside an
exponential. Is the profile defined by shape data still `C¹` in `q`? This module proves it. It
serves the instantiation of the extended certificate by shape data, a step of the cell layer
(question `unforced`).

## The idea

A key vector with the phase `Φ + a X` is `(1 - a) e^{ijaX(|y|²)} v₀ + a e^{ij(a-1)X(|y|²)} v₁`,
with the key vectors `v₀`, `v₁` for `a = 0` and `a = 1`. The factor `e^{ijaX(|y|²)}` is `C¹`
in `(a, y)`. Each key vector is a time factor `e^{2πinσ}` times a `C¹` function of `y`, so it
is `C¹` in `(σ, y)`. Hence a shape field is `C¹` in `(a, σ, y)`. The profile is such a field
at `a = ∑ rateᵢ qᵢ` plus `∑ qᵢ` times such fields, and these operations keep the class `C¹`.

## Main results

* **all** `Breakdown.CellReduction.Instantiation.movedFieldJointSmooth_holds`: the proposition
  `MovedFieldJointSmoothHolds`: for valid shape parameters `P`, a radial phase `moving`, rates,
  valid origin profiles and valid field data, the map
  `(q, σ, y) ↦ affineField (movedParams P moving (phaseRate rate q)) g centre gt tangent q σ y`
  is `C¹`.

This is the one main result of the module.

## Relations

The module uses `Breakdown.CellReduction.Instantiation.Internal.keyVector_moved` of
`NavierStokes.Unforced.CellReduction.InstMovedSmoothFactor`,
`Breakdown.CellReduction.Instantiation.movedParamsValid_holds`, and the smoothness of a key
vector at a fixed phase, `Breakdown.CertCell.GivenShape.typeOneKeySmooth_closed` and
`Breakdown.CertCell.GivenShape.typeTwoKeySmooth_closed`.
`NavierStokes.Unforced.CellReduction.CellLayerBreakdownClosed` passes the result to
`Breakdown.CellReduction.Instantiation.instantiation_holds_of_open`;
`NavierStokes.Unforced.CertTorus.CertificateCorollary` uses it too.

## What stays open

Nothing: the statement is proved for all valid shape data. That the profile of a certificate
is given by such data is a condition of the cell system.
-/

@[expose] public section

open scoped ContDiff

noncomputable section

namespace Breakdown

namespace CellReduction

namespace Instantiation

open CertCell CertCell.GivenShape

namespace Internal

theorem keyVector_jointSmooth {P : ShapeParams} {D : TimeFieldData} (hP : IsShapeParams P)
    (hD : IsTimeFieldData D) {κ : FieldKey} (hκ : κ ∈ D.keys) :
    ContDiff ℝ 1 (fun z : ℝ × Space => keyVector P κ (D.amp κ) z.1 z.2) := by
  have h0 : ContDiff ℝ 1 (keyVector P κ (D.amp κ) 0) := by
    by_cases h : κ.label.1 = 0
    · exact (typeTwoKeySmooth_closed P D κ 0 hP hD hκ h).smooth
    · exact (typeOneKeySmooth_closed P D κ 0 hP hD hκ h).smooth
  have he : (fun z : ℝ × Space => keyVector P κ (D.amp κ) z.1 z.2) =
      fun z => CertCell.GivenShape.Internal.keyTimeFactor κ z.1 • keyVector P κ (D.amp κ) 0 z.2 := by
    funext z
    rw [CertCell.GivenShape.Internal.keyVector_eq_timeFactor]
    rfl
  rw [he]
  exact ((CertCell.GivenShape.Internal.contDiff_keyTimeFactor κ).comp contDiff_fst).smul
    (h0.comp contDiff_snd)

theorem movedField_jointSmooth {P : ShapeParams} {moving : ℝ → ℝ} {D : TimeFieldData}
    (hP : IsShapeParams P) (hm : IsRadialPhase moving) (hD : IsTimeFieldData D) :
    ContDiff ℝ 1 (fun z : ℝ × ℝ × Space => shapeInfoField (movedParams P moving z.1) D z.2.1 z.2.2) := by
  have hP1 : IsShapeParams (movedParams P moving 1) := movedParamsValid_holds P moving 1 hP hm
  have he : (fun z : ℝ × ℝ × Space => shapeInfoField (movedParams P moving z.1) D z.2.1 z.2.2) =
      fun z => realPartVec (∑ κ ∈ D.keys,
        ((((1 - z.1 : ℝ) : ℂ) * movePhase κ.phaseIndex moving z.1 z.2.2) • keyVector P κ (D.amp κ) z.2.1 z.2.2 +
          (((z.1 : ℝ) : ℂ) * movePhase κ.phaseIndex moving (z.1 - 1) z.2.2) •
            keyVector (movedParams P moving 1) κ (D.amp κ) z.2.1 z.2.2)) := by
    funext z
    simp only [shapeInfoField, complexField]
    congr 1
    exact Finset.sum_congr rfl fun κ _ => keyVector_moved P moving hP.phase hm κ (D.amp κ) z.1 z.2.1 z.2.2
  rw [he]
  refine realPartVec.contDiff.comp (ContDiff.sum fun κ hκ => ?_)
  have hA : ContDiff ℝ 1 (fun z : ℝ × ℝ × Space => (z.1, z.2.2)) :=
    contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  have hB : ContDiff ℝ 1 (fun z : ℝ × ℝ × Space => (z.1 - 1, z.2.2)) :=
    (contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.comp contDiff_snd)
  have hC : ContDiff ℝ 1 (fun z : ℝ × ℝ × Space => z.2) := contDiff_snd
  have c1 : ContDiff ℝ 1 (fun z : ℝ × ℝ × Space => (((1 - z.1 : ℝ) : ℂ))) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_fst)
  have c2 : ContDiff ℝ 1 (fun z : ℝ × ℝ × Space => (((z.1 : ℝ) : ℂ))) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  exact ((c1.mul ((contDiff_movePhase _ hm).comp hA)).smul ((keyVector_jointSmooth hP hD hκ).comp hC)).add
    ((c2.mul ((contDiff_movePhase _ hm).comp hB)).smul ((keyVector_jointSmooth hP1 hD hκ).comp hC))

end Internal

open Breakdown.CellReduction.Instantiation.Internal in
/-- The map `(q, σ, y) ↦ affineField (movedParams P moving (phaseRate rate q)) g centre gt tangent q
σ y` is `C¹`. Here `P` are valid shape parameters, `moving` is a radial phase, `rate` are rates, `g`
and the `gt i` are valid origin profiles, and `centre` and the `tangent i` are valid field data.
This is the proposition `MovedFieldJointSmoothHolds`. -/
theorem movedFieldJointSmooth_holds : MovedFieldJointSmoothHolds := by
  intro k P moving rate g centre gt tangent hP hm hg hgt hc ht
  have hPg : ∀ g' : OriginProfile, IsOriginProfile g' → IsShapeParams (withOrigin P g') :=
    fun g' hg' => ⟨hP.chartLength_pos, hP.azimuthOrder_pos, hP.phase, hg'⟩
  have hrate : ContDiff ℝ 1 (fun q : Fin k → ℝ => phaseRate rate q) := by
    unfold phaseRate
    exact ContDiff.sum fun i _ => contDiff_const.mul (contDiff_apply ℝ (fun _ => ℝ) i)
  have hmap : ContDiff ℝ 1 (fun z : (Fin k → ℝ) × ℝ × Space => (phaseRate rate z.1, z.2)) :=
    (hrate.comp contDiff_fst).prodMk contDiff_snd
  have hpiece : ∀ (g' : OriginProfile) (D : TimeFieldData), IsOriginProfile g' → IsTimeFieldData D →
      ContDiff ℝ 1 (fun z : (Fin k → ℝ) × ℝ × Space =>
        shapeInfoField (withOrigin (movedParams P moving (phaseRate rate z.1)) g') D z.2.1 z.2.2) :=
    fun g' D hg' hD => by
      have hw : ∀ a : ℝ, withOrigin (movedParams P moving a) g' = movedParams (withOrigin P g') moving a :=
        fun _ => rfl
      have h1 := movedField_jointSmooth (hPg g' hg') hm hD
      have h2 := ContDiff.comp h1 hmap
      simp only [hw]
      exact h2
  unfold affineField
  refine ContDiff.add (hpiece g centre hg hc) (ContDiff.sum fun i _ => ?_)
  have h3 := ContDiff.smul ((contDiff_apply ℝ (fun _ => ℝ) i).comp (contDiff_fst (𝕜 := ℝ) (E := Fin k → ℝ) (F := ℝ × Space)))
    (hpiece (gt i) (tangent i) (hgt i) (ht i))
  exact h3

end Instantiation

end CellReduction

end Breakdown
