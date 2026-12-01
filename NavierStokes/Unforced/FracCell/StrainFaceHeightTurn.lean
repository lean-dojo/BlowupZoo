/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StrainFaceDefs
public import NavierStokes.Unforced.FracCell.StAngularHeightMode
public import NavierStokes.Unforced.FracCell.AngularHeightMode
public import NavierStokes.Unforced.FracCell.AngularMode
import PDE.Analysis.MeasureTheory.AlmostEverywhere
import PDE.Analysis.Scalar.Definitions

/-!
# The angular entry of the gradient on a face of constant height is a velocity moment

## Motivation

On a face `z = const` of a cell the data hold moments of the velocity modes. Do they fix the
moments of the entries `G_{a1}` of the gradient, the derivative in the angle? This module
proves `HeightTurnStatement`: with the weight `r` of the face, the moment of `G_{a1}` is the
combination `turnValue` of velocity moments. It serves the analogue with fractional
dissipation, in the bound for one cell (question `unforced`). The cell layer of the unforced
equations uses the lemma `strip_turn`.

## The idea

For almost every `(r, z)` with `r > 0` the modes satisfy `r G₀₁ = i k v₀ - v₁`,
`r G₁₁ = i k v₁ + v₀` and `r G₂₁ = i k v₂` with `k = n m` (`AngularModeStatement`). This is
the derivative in `θ` of a vector field written in the rotating frame. The same holds one
derivative in `z` higher (`AngularHeightModeStatement`). A moment on the face `z = c` is an
integral over the cell of `F/(c - o) + (z - o)/(c - o) · ∂_z F` against a test function, and
the face moment of the gradient carries the weight `r`. The factor `r` turns `G_{a1}` and
its derivative in `z` into the combinations of `v` and `∂_z v`, so the integrand becomes a
combination of integrands of velocity moments without weight (`strip_turn`).

## Main results

* **all** `Breakdown.CellCert.CellFormula.heightTurn_of`: if `SideStripIntegrableStatement`,
  `AngularModeStatement` and `AngularHeightModeStatement` hold, then `HeightTurnStatement`
  holds.
* **all** `Breakdown.CellCert.CellFormula.heightTurn_of_circle`: the same conclusion from
  `SideStripIntegrableStatement` and `CircleWeakStatement`, the integration by parts on
  circles from which the two angular statements follow.
* **general lemma** `Breakdown.CellCert.CellFormula.StrainFaceHeightTurn.strip_turn`: if
  `r F = λ Fa + μ Fb` and `r dF = λ dFa + μ dFb` almost everywhere for `r > 0`, and the strip
  integrands of `(Fa, dFa)` and `(Fb, dFb)` are integrable, then the strip moment of
  `(F, dF)` with the weight `r` is `λ` times the strip moment of `(Fa, dFa)` plus `μ` times
  that of `(Fb, dFb)`, both with the weight `1`.

One private lemma says that the axis has measure zero in the half plane.

## Relations

The statements are defined in `NavierStokes.Unforced.FracCell.StrainFaceDefs`,
`NavierStokes.Unforced.FracCell.StAngularMode`,
`NavierStokes.Unforced.FracCell.StAngularHeightMode` and
`NavierStokes.Unforced.FracCell.StCircleWeak`. The second theorem uses
`Breakdown.CellCert.CellFormula.angularMode` and
`Breakdown.CellCert.CellFormula.angularHeightMode_of_circle`. It is used in
`NavierStokes.Unforced.FracCell.StrainFaceGuarded`, in the proof of
`Breakdown.CellCert.CellFormula.strainFace_of_axis`.
`NavierStokes.Unforced.CertCell.LocalFaceHeight` uses `strip_turn`.

## What stays open

The hypotheses are statements that other modules prove:
`Breakdown.CellCert.CellFormula.sideStripIntegrable_holds` and
`Breakdown.CellCert.CellEnergy.circleWeak`. Nothing else.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellFormula

open SteadyCert Assembly CellAnalysis

namespace StrainFaceHeightTurn

/-- A height strip moment of `(F, dF)` with the weight `r` splits into moments with the weight `1`
if `r F = lam Fa + mu Fb` and `r dF = lam dFa + mu dFb`. Precisely, `heightStripMoment c o lo hi
(fun r => r) F dF t = lam * heightStripMoment c o lo hi (fun _ => 1) Fa dFa t + mu *
heightStripMoment c o lo hi (fun _ => 1) Fb dFb t`. The two relations hold almost everywhere for
`r > 0`, `0 ≤ lo`, `t` is continuous, and the strip integrands of `(Fa, dFa)` and `(Fb, dFb)` are
integrable. -/
lemma strip_turn (c o lo hi : ℝ) (hlo : 0 ≤ lo) (F dF Fa dFa Fb dFb : ℝ × ℝ → ℂ) (lam mu : ℂ)
    (t : ℝ → ℝ) (ht : Continuous t)
    (hF : ∀ᵐ p : ℝ × ℝ ∂volume, 0 < p.1 →
      (p.1 : ℂ) * F p = lam * Fa p + mu * Fb p ∧ (p.1 : ℂ) * dF p = lam * dFa p + mu * dFb p)
    (ha : IntegrableOn (fun p : ℝ × ℝ => ((((1 / (c - o) : ℝ)) : ℂ) * Fa p
        + (((p.2 - o) / (c - o) : ℝ) : ℂ) * dFa p) * ((1 : ℝ) : ℂ))
      (Set.Icc lo hi ×ˢ Set.Icc (min c o) (max c o)))
    (hb : IntegrableOn (fun p : ℝ × ℝ => ((((1 / (c - o) : ℝ)) : ℂ) * Fb p
        + (((p.2 - o) / (c - o) : ℝ) : ℂ) * dFb p) * ((1 : ℝ) : ℂ))
      (Set.Icc lo hi ×ˢ Set.Icc (min c o) (max c o))) :
    heightStripMoment c o lo hi (fun r => r) F dF t =
      lam * heightStripMoment c o lo hi (fun _ => 1) Fa dFa t
        + mu * heightStripMoment c o lo hi (fun _ => 1) Fb dFb t := by
  unfold heightStripMoment
  have hSm : MeasurableSet (Set.Icc lo hi ×ˢ Set.Icc (min c o) (max c o)) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hSc : IsCompact (Set.Icc lo hi ×ˢ Set.Icc (min c o) (max c o)) := isCompact_Icc.prod isCompact_Icc
  have htc : ContinuousOn (fun p : ℝ × ℝ => ((t p.1 : ℝ) : ℂ))
      (Set.Icc lo hi ×ˢ Set.Icc (min c o) (max c o)) :=
    (Complex.continuous_ofReal.comp (ht.comp continuous_fst)).continuousOn
  have ia : IntegrableOn (fun p : ℝ × ℝ => ((((1 / (c - o) : ℝ)) : ℂ) * Fa p
      + (((p.2 - o) / (c - o) : ℝ) : ℂ) * dFa p) * ((((fun _ : ℝ => (1 : ℝ)) p.1 * t p.1 : ℝ)) : ℂ))
      (Set.Icc lo hi ×ˢ Set.Icc (min c o) (max c o)) :=
    (ha.mul_continuousOn htc hSc).congr_fun (fun p _ => by push_cast; ring) hSm
  have ib : IntegrableOn (fun p : ℝ × ℝ => ((((1 / (c - o) : ℝ)) : ℂ) * Fb p
      + (((p.2 - o) / (c - o) : ℝ) : ℂ) * dFb p) * ((((fun _ : ℝ => (1 : ℝ)) p.1 * t p.1 : ℝ)) : ℂ))
      (Set.Icc lo hi ×ˢ Set.Icc (min c o) (max c o)) :=
    (hb.mul_continuousOn htc hSc).congr_fun (fun p _ => by push_cast; ring) hSm
  have hcongr : ∫ p in Set.Icc lo hi ×ˢ Set.Icc (min c o) (max c o),
      ((((1 / (c - o) : ℝ)) : ℂ) * F p + (((p.2 - o) / (c - o) : ℝ) : ℂ) * dF p) *
        ((((fun r : ℝ => r) p.1 * t p.1 : ℝ)) : ℂ) =
      ∫ p in Set.Icc lo hi ×ˢ Set.Icc (min c o) (max c o),
        (lam * (((((1 / (c - o) : ℝ)) : ℂ) * Fa p + (((p.2 - o) / (c - o) : ℝ) : ℂ) * dFa p) *
            ((((fun _ : ℝ => (1 : ℝ)) p.1 * t p.1 : ℝ)) : ℂ))
          + mu * (((((1 / (c - o) : ℝ)) : ℂ) * Fb p + (((p.2 - o) / (c - o) : ℝ) : ℂ) * dFb p) *
            ((((fun _ : ℝ => (1 : ℝ)) p.1 * t p.1 : ℝ)) : ℂ))) := by
    refine setIntegral_congr_ae hSm ?_
    filter_upwards [hF, ae_fst_ne_zero] with p hp hp0 hmem
    have hr : 0 < p.1 := lt_of_le_of_ne (le_trans hlo (Set.mem_prod.mp hmem).1.1) (Ne.symm hp0)
    obtain ⟨h1, h2⟩ := hp hr
    calc ((((1 / (c - o) : ℝ)) : ℂ) * F p + (((p.2 - o) / (c - o) : ℝ) : ℂ) * dF p) *
          ((((fun r : ℝ => r) p.1 * t p.1 : ℝ)) : ℂ)
        = ((((1 / (c - o) : ℝ)) : ℂ) * ((p.1 : ℂ) * F p)
            + (((p.2 - o) / (c - o) : ℝ) : ℂ) * ((p.1 : ℂ) * dF p)) * ((t p.1 : ℝ) : ℂ) := by
          push_cast
          ring
      _ = _ := by
          rw [h1, h2]
          push_cast
          ring
  rw [hcongr, integral_add (ia.const_mul lam) (ib.const_mul mu), integral_const_mul, integral_const_mul]
  ring

end StrainFaceHeightTurn

open StrainFaceHeightTurn

theorem heightTurn_of (hI : SideStripIntegrableStatement) (hA : AngularModeStatement)
    (hS : AngularHeightModeStatement) : HeightTurnStatement := by
  intro k N c K S B L hL x hx n e a t he ht
  have hsec : IsSecondOrderField L.order x.1 x.2.1 x.2.2.1 := hL.order_eq ▸ hx.1
  have hK : IsCellBox L.box := hL.box_eq ▸ hL.box_valid
  have htc : Continuous t := by
    obtain ⟨q, hq⟩ := ht
    have e1 : t = fun u => q.eval u := funext hq
    rw [e1]
    exact q.continuous
  have hA' := hA L.order x.1 x.2.1 x.2.2.1 hsec n
  have hS' := hS L.order x.1 x.2.1 x.2.2.1 hsec n
  have hI' : ∀ b : Fin 3, _ := fun b => (hI c K S B L hL x hx n e b (fun h => absurd h (by omega))).2 he
  have hlo : 0 ≤ L.box.r₁ := hK.r_order.1
  obtain ⟨co, oo, hface, hside, hint⟩ : ∃ co oo : ℝ,
      (∀ F dF : ℝ × ℝ → ℂ, heightFaceMoment L.box F dF (CellLayout.sideHeightIndex e) t =
        heightStripMoment co oo L.box.r₁ L.box.r₂ (fun r => r) F dF t) ∧
      (∀ b : Fin 3, L.sideVelocityValue n x e b t =
        heightStripMoment co oo L.box.r₁ L.box.r₂ (fun _ => 1) (L.velMode n x b) (L.gradModeOf n x b 2) t) ∧
      (∀ b : Fin 3, IntegrableOn (fun p : ℝ × ℝ => ((((1 / (co - oo) : ℝ)) : ℂ) * L.velMode n x b p
          + (((p.2 - oo) / (co - oo) : ℝ) : ℂ) * L.gradModeOf n x b 2 p) * ((1 : ℝ) : ℂ))
        (Set.Icc L.box.r₁ L.box.r₂ ×ˢ Set.Icc (min co oo) (max co oo))) := by
    have he4 := e.isLt
    have hcase : e = 2 ∨ e = 3 := by
      rcases e with ⟨e, hle⟩
      simp only [Fin.ext_iff, Fin.val_two]
      simp only at he
      omega
    rcases hcase with rfl | rfl
    · have hlev : faceLevel L 2 = L.box.z₁ := by simp [faceLevel]
      have hoth : L.sideOther 2 = L.box.z₂ := by
        simp only [CellLayout.sideOther, hlev]
        simp
      refine ⟨L.box.z₁, L.box.z₂, fun F dF => ?_, fun b => ?_, fun b => ?_⟩
      · simp [heightFaceMoment, CellLayout.sideHeightIndex]
      · simp [CellLayout.sideVelocityValue, CellLayout.sideHeightIndex]
      · have h := hI' b
        rw [hlev, hoth] at h
        exact h.1
    · have hlev : faceLevel L 3 = L.box.z₂ := by simp [faceLevel]
      have hoth : L.sideOther 3 = L.box.z₁ := by
        simp only [CellLayout.sideOther, hlev]
        simp
      refine ⟨L.box.z₂, L.box.z₁, fun F dF => ?_, fun b => ?_, fun b => ?_⟩
      · simp [heightFaceMoment, CellLayout.sideHeightIndex]
      · simp [CellLayout.sideVelocityValue, CellLayout.sideHeightIndex]
      · have h := hI' b
        rw [hlev, hoth] at h
        exact h.1
  rw [hface]
  obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
  · simp only [CellLayout.turnValue, ite_true]
    rw [hside, hside, sub_eq_add_neg, neg_eq_neg_one_mul]
    refine strip_turn co oo L.box.r₁ L.box.r₂ hlo _ _ _ _ _ _ _ _ t htc ?_ (hint 0) (hint 1)
    filter_upwards [hA', hS'] with p hp hq hr
    simp only [CellLayout.velMode, CellLayout.gradModeOf, CellLayout.secondModeOf]
    rw [(hp hr).1, (hq hr).1]
    constructor <;> ring
  · simp only [CellLayout.turnValue, show (1 : Fin 3) ≠ 0 by decide, ite_false, ite_true]
    rw [hside, hside, ← one_mul (heightStripMoment co oo _ _ (fun _ => 1) (L.velMode n x 0) _ t)]
    refine strip_turn co oo L.box.r₁ L.box.r₂ hlo _ _ _ _ _ _ _ _ t htc ?_ (hint 1) (hint 0)
    filter_upwards [hA', hS'] with p hp hq hr
    simp only [CellLayout.velMode, CellLayout.gradModeOf, CellLayout.secondModeOf]
    rw [(hp hr).2.1, (hq hr).2.1]
    constructor <;> ring
  · simp only [CellLayout.turnValue, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ite_false]
    rw [hside, ← add_zero (_ * heightStripMoment co oo _ _ (fun _ => 1) (L.velMode n x 2) _ t),
      ← zero_mul (heightStripMoment co oo L.box.r₁ L.box.r₂ (fun _ => 1) (L.velMode n x 0) (L.gradModeOf n x 0 2) t)]
    refine strip_turn co oo L.box.r₁ L.box.r₂ hlo _ _ _ _ _ _ _ _ t htc ?_ (hint 2) (hint 0)
    filter_upwards [hA', hS'] with p hp hq hr
    simp only [CellLayout.velMode, CellLayout.gradModeOf, CellLayout.secondModeOf]
    rw [(hp hr).2.2, (hq hr).2.2]
    constructor <;> ring

theorem heightTurn_of_circle (hI : SideStripIntegrableStatement) (hC : CellEnergy.CircleWeakStatement) :
    HeightTurnStatement :=
  heightTurn_of hI (angularMode hC) (angularHeightMode_of_circle hC)

end CellFormula

end CellCert

end Breakdown
