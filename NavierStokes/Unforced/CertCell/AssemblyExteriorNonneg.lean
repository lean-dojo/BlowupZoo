/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyStatements
public import NavierStokes.Unforced.CertCell.TailAngularPlane
import PDE.Analysis.MeasureTheory.Lintegral
import PDE.Analysis.Topology.Series

/-!
# The part of the half plane form outside the mesh is nonnegative

The form on the half plane is a sum over the cells of the mesh plus an exterior part, which no cell
form controls. `Breakdown.CertCell.Assembly.exteriorNonneg_of_sound_of_measurable` shows that this
part can be dropped: under `ExteriorStretchCharged` and three further propositions, for regular data
`D` with an exterior cover, `extNeg` is finite and `extNeg ≤ extPos`. This is `ExteriorNonneg D`,
for every parameter and perturbation, with measurable mode densities on the exterior, admissible
weights, a valid mesh and `FormNegFinite` among the hypotheses.
`NavierStokes.Unforced.CertCell.CellLayerPartProofs` supplies `ExteriorConditionSound` and
`LabelFlipEvenHolds` and keeps `OffModeConditionSound` as a hypothesis.

## Motivation

The form on the half plane is a sum over the cells of the mesh plus a part on the exterior of
the mesh. No cell form controls the exterior. This module shows that the exterior part can be
dropped: its negative part is finite and at most its positive part. It serves the cell layer
(question `unforced`), in the bound of the half plane form by the cell forms.

## The idea

On the exterior the density of a mode `ι` is the sum of two parts. The first is the off-mode
density `offModeDensity`, the quadratic form of the mode with its coefficients lowered by
charges. The second is the charge part `exteriorChargeDensity`, equal to `chargeGap`: the
charges times the squares of the curl, the gradient and the velocity of the mode, plus a
product term. For each mode the exterior is covered by finitely many regions that overlap in
null sets. On a region with an exterior condition the negative part of the off-mode density
has integral at most that of the positive part; on a region with an off-mode condition the
density is nonnegative almost everywhere. These are the soundness hypotheses `h₁` and `h₂`.
The hypothesis `ExteriorStretchCharged` is the same inequality for the sum over the modes of
the charge parts together with the mean stretch term. The two inequalities are added mode by
mode in `[0, ∞]`.

## Main results

* **all** `Breakdown.CertCell.Assembly.exteriorNonneg_of_sound_of_measurable`: assume the
  soundness of the exterior conditions and of the off-mode conditions and the flip symmetry
  of the modes (`ExteriorConditionSound`, `OffModeConditionSound`, `LabelFlipEvenHolds`). Let
  `D` be regular cell layer data (`FieldRegular`, `TrueFieldRegular`) with measurable mode
  densities on the exterior, admissible weights, a mode class as symmetry set, a valid mesh,
  `FormNegFinite`, coercivity of the pieces equal to `D.coercivity`, an exterior cover `X`
  (`IsExteriorCover`) and `ExteriorStretchCharged D X.charges`. Then `ExteriorNonneg D`: for
  every parameter of the certificate and every perturbation, `extNeg` is finite and
  `extNeg ≤ extPos`.
* **all** `Breakdown.CertCell.Assembly.exteriorOffMode_balance`: under the same soundness
  hypotheses and for an exterior cover, for each mode the integral over the exterior of the
  negative part of `offModeDensity * r` is at most that of the positive part.
* **definition** `Breakdown.CertCell.Assembly.Internal.ExteriorNonneg.chargeGap`: the charge
  part of the density of a mode at a point, as a function of the charges and of the mode.
* **all** `Breakdown.CertCell.Assembly.Internal.ExteriorNonneg.chargeDensity_eq`,
  `Breakdown.CertCell.Assembly.Internal.ExteriorNonneg.offMode_eq`: `exteriorChargeDensity`
  equals `chargeGap`, and the density of a mode minus its charge part is `offModeDensity`.

There are three further lemmas: `ofReal_balance`, `formNeg_eq_withCoercivity` and
`aemeasurable_chargeGap`.

## Relations

The statements are in `NavierStokes.Unforced.CertCell.AssemblyStatements`
(`Breakdown.CertCell.Assembly.ExteriorNonnegHolds`,
`Breakdown.CertCell.Assembly.ExteriorStretchCharged`) and
`NavierStokes.Unforced.CertCell.TailStatements`
(`Breakdown.CertCell.TailBand.ExteriorConditionSound`).
`NavierStokes.Unforced.CertCell.CellLayerPartProofs` supplies the three soundness hypotheses
and so proves `Breakdown.CertCell.Assembly.ExteriorNonnegHolds`. The conclusion is a
hypothesis of `Breakdown.CertCell.Assembly.initialStateBound_of_split`.

The module uses the shared lemmas `PDE.Analysis.lintegral_ofReal_neg_add_le_of_sub` of
`PDE.Analysis.MeasureTheory.Lintegral`, and `PDE.Analysis.tsum_add_le_tsum_add_of_le` of
`PDE.Analysis.Topology.Series`.

## What stays open

The inequality for the charge parts and the stretch term (`ExteriorStretchCharged`), the
cover of the exterior and the three soundness statements are hypotheses here. Other modules
prove the inequality and the soundness; the cover and its conditions come from a cell system.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

namespace Internal.ExteriorNonneg

open TailBand

/-- The charge part of the density of a mode `ι` at a point `p` of the half plane. It is a
combination, with coefficients made of the charges `mc` and `ec`, of the squared norms of the curl,
the gradient and the velocity of the mode and of the product of the norms of the gradient and the
velocity. -/
def chargeGap (mc : ModeCharges) (ec : EntryCharges) (mm : ℕ) (ι : ℤ × ℤ) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (p : ℝ × ℝ) : ℝ :=
  (mc.curl ι p + ec.curlCharge p) * Real.sqrt (cnormSq (curlOfGrad (labelGrad mm ι G p))) ^ 2
    + (ec.stretchConst / 2 * mc.gradient ι p * mc.length ι p + ec.gradCharge p)
      * Real.sqrt (cnormSq (labelGrad mm ι G p)) ^ 2
    + (ec.stretchConst / 2 * mc.gradient ι p / mc.length ι p + ec.velCharge p)
      * Real.sqrt (cnormSq (labelVel mm ι v p)) ^ 2
    + ec.stretchConst * mc.product ι p * Real.sqrt (cnormSq (labelGrad mm ι G p))
      * Real.sqrt (cnormSq (labelVel mm ι v p))

theorem chargeDensity_eq {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (ec : EntryCharges)
    (q : Fin k → ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (ι : ℤ × ℤ) (p : ℝ × ℝ) :
    exteriorChargeDensity D ec q v G H ι p = chargeGap (D.charges none) ec D.azimuthOrder ι v G p := by
  unfold exteriorChargeDensity CellLayerData.labelDensity
  rw [modeTerm_eq_labelQuad]
  simp only [offModeDensity, labelQuad, PointCoef.quad, PointCoef.withStretch, chargeGap]
  ring

theorem offMode_eq {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (ec : EntryCharges)
    (q : Fin k → ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (ι : ℤ × ℤ) (p : ℝ × ℝ) :
    D.labelDensity q v G H ι p * p.1 - exteriorChargeDensity D ec q v G H ι p * p.1
      = offModeDensity (D.pieces q) (D.cert.period q) (D.bounds q) D.cert.weightFn (D.charges none) ec
          D.azimuthOrder ι v G H p * p.1 := by
  unfold exteriorChargeDensity
  ring

theorem aemeasurable_chargeGap {Γ : Set Symmetry} {P : ℝ} {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {g : ℝ → Space → Space} (hv : IsPerturbation Γ P v G H g) (mc : ModeCharges) (ec : EntryCharges)
    (mm : ℕ) (ι : ℤ × ℤ) (Z : Set (ℝ × ℝ)) (hZ : Z ⊆ halfPlane)
    (hcc : Measurable ec.curlCharge) (hgc : Measurable ec.gradCharge) (hvc : Measurable ec.velCharge)
    (hc : Measurable (mc.curl ι)) (hp : Measurable (mc.product ι)) (hg : Measurable (mc.gradient ι))
    (hl : Measurable (mc.length ι)) :
    AEMeasurable (chargeGap mc ec mm ι v G) (volume.restrict Z) := by
  have hL := aestronglyMeasurable_labelFields hv mm ι
  have hmono : volume.restrict Z ≤ volume.restrict halfPlane := Measure.restrict_mono hZ le_rfl
  have hsq : ∀ {β : Type} [Fintype β], Continuous (fun x : β → ℂ => Real.sqrt (cnormSq x)) := by
    intro β _
    unfold cnormSq
    fun_prop
  have hcurl : Continuous (fun x : Fin 3 × Fin 3 → ℂ => Real.sqrt (cnormSq (curlOfGrad x))) := by
    unfold cnormSq curlOfGrad
    fun_prop
  have x1 : AEMeasurable (fun p => Real.sqrt (cnormSq (labelGrad mm ι G p))) (volume.restrict Z) :=
    (hsq.comp_aestronglyMeasurable (hL.2.1.mono_measure hmono)).aemeasurable
  have x0 : AEMeasurable (fun p => Real.sqrt (cnormSq (labelVel mm ι v p))) (volume.restrict Z) :=
    (hsq.comp_aestronglyMeasurable (hL.1.mono_measure hmono)).aemeasurable
  have xo : AEMeasurable (fun p => Real.sqrt (cnormSq (curlOfGrad (labelGrad mm ι G p))))
      (volume.restrict Z) :=
    (hcurl.comp_aestronglyMeasurable (hL.2.1.mono_measure hmono)).aemeasurable
  unfold chargeGap
  exact ((((hc.aemeasurable.add hcc.aemeasurable).mul (xo.pow_const 2)).add
    ((((hg.aemeasurable.const_mul (ec.stretchConst / 2)).mul hl.aemeasurable).add hgc.aemeasurable).mul
      (x1.pow_const 2))).add
    ((((hg.aemeasurable.const_mul (ec.stretchConst / 2)).div hl.aemeasurable).add hvc.aemeasurable).mul
      (x0.pow_const 2))).add
    (((hp.aemeasurable.const_mul ec.stretchConst).mul x1).mul x0)

end Internal.ExteriorNonneg

open TailBand Internal.ExteriorNonneg in
/-- If `ExteriorConditionSound`, `OffModeConditionSound` and `LabelFlipEvenHolds` hold, the off-mode
density of each mode is balanced on the exterior of the mesh. For cell layer data `D` with
admissible weights and a mode class as symmetry set, an exterior cover `X`, a parameter of the
certificate, a perturbation and a mode `ι`, the integral over `D.mesh.exterior ∩ halfPlane` of the
negative part of `offModeDensity * r` is at most that of the positive part. -/
theorem exteriorOffMode_balance (h₁ : ExteriorConditionSound) (h₂ : OffModeConditionSound) (h₃ : LabelFlipEvenHolds)
    {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (X : ExteriorCover C nE nM)
    (hadm : ∃ e₁ e₂ e₃ : ℝ, ∀ q ∈ D.cert.params, CoerciveWeak.IsAdmissibleWeak (D.pieces q) (D.cert.period q)
      (D.bounds q) D.cert.weightFn D.given D.givenHess D.cert.weight e₁ e₂ e₃)
    (hmc : Bridge.IsModeClass D.cert.symmetries D.azimuthOrder) (hX : IsExteriorCover D X)
    {q : Fin k → ℝ} (hq : q ∈ D.cert.params) {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)}
    {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {g : ℝ → Space → Space}
    (hv : IsPerturbation D.cert.symmetries (D.cert.period q) v G H g) (ι : ℤ × ℤ) :
    ∫⁻ p in D.mesh.exterior ∩ halfPlane, ENNReal.ofReal (-(offModeDensity (D.pieces q) (D.cert.period q)
        (D.bounds q) D.cert.weightFn (D.charges none) X.charges D.azimuthOrder ι v G H p * p.1))
      ≤ ∫⁻ p in D.mesh.exterior ∩ halfPlane, ENNReal.ofReal (offModeDensity (D.pieces q) (D.cert.period q)
        (D.bounds q) D.cert.weightFn (D.charges none) X.charges D.azimuthOrder ι v G H p * p.1) := by
  obtain ⟨e₁, e₂, e₃, he⟩ := hadm
  have hP : 0 < D.cert.period q := (he q hq).period_pos
  have hZ : D.mesh.exterior ∩ halfPlane = ⋃ a ∈ X.parts ι, X.region a :=
    Set.Subset.antisymm (hX.covers ι) (Set.iUnion₂_subset fun a ha => hX.in_exterior ι a ha)
  have hd : Set.Pairwise (↑(X.parts ι)) (Function.onFun (AEDisjoint volume) X.region) := by
    intro a ha b hb hab
    exact hX.apart ι a ha b hb hab
  have hm : ∀ a ∈ X.parts ι, NullMeasurableSet (X.region a) volume := fun a _ =>
    (hX.region_measurable a).nullMeasurableSet
  rw [hZ, lintegral_biUnion_finset₀ hd hm, lintegral_biUnion_finset₀ hd hm]
  refine Finset.sum_le_sum fun a ha => ?_
  have hmem := hX.mode_mem ι a ha
  rcases a with i | j
  · have key := h₁ _ _ _ _ _ _ _ _ _ _ (he q hq) D.azimuthOrder (X.rayConditions i) (D.charges none)
      (hX.ray_valid q hq i) D.cert.symmetries v G H g hv ι hmem
      (fun _ _ _ => h₃ D.cert.symmetries (D.cert.period q) v G H g hv hP hmc.flip D.azimuthOrder ι)
    rw [hX.ray_charges i] at key
    exact key
  · have hE := hX.point_valid q hq j
    have key := h₂ _ _ _ _ _ _ _ _ _ _ (he q hq) D.azimuthOrder (X.pointConditions j) (D.charges none)
      hE D.cert.symmetries v G H g hv ι hmem
    rw [hX.point_charges j] at key
    have hzero : ∫⁻ p in X.region (Sum.inr j), ENNReal.ofReal (-(offModeDensity (D.pieces q) (D.cert.period q)
        (D.bounds q) D.cert.weightFn (D.charges none) X.charges D.azimuthOrder ι v G H p * p.1)) = 0 := by
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [key, ae_restrict_mem hE.region_measurable] with p hp hpZ
      have hr : 0 < p.1 := (Set.mem_prod.mp (hE.region_sub hpZ)).1
      exact ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (mul_nonneg hp hr.le))
    rw [hzero]
    exact zero_le

open TailBand Internal.ExteriorNonneg in
/-- If the exterior and off-mode conditions are sound, the part of the half plane form outside the
mesh is nonnegative (`ExteriorNonneg D`). It assumes `ExteriorConditionSound`,
`OffModeConditionSound`, `LabelFlipEvenHolds`, and regular cell layer data `D` (`FieldRegular`,
`TrueFieldRegular`) with measurable mode densities on the exterior, admissible weights, a mode class
as symmetry set, a valid mesh, `FormNegFinite`, `(D.pieces q).c = D.coercivity` for the parameters
`q`, an exterior cover `X` (`IsExteriorCover`) and `ExteriorStretchCharged D X.charges`. The
conclusion says that for every parameter of the certificate and every perturbation, `extNeg` is
finite and `extNeg ≤ extPos`. -/
theorem exteriorNonneg_of_sound_of_measurable (h₁ : ExteriorConditionSound) (h₂ : OffModeConditionSound)
    (h₃ : LabelFlipEvenHolds) :
    ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (X : ExteriorCover C nE nM),
      (∀ q ∈ D.cert.params, ∀ v G H g, IsPerturbation D.cert.symmetries (D.cert.period q) v G H g →
        ∀ ι, AEStronglyMeasurable (D.labelDensity q v G H ι) (volume.restrict (D.mesh.exterior ∩ halfPlane))) →
      FieldRegular D → TrueFieldRegular D →
      (∃ e₁ e₂ e₃ : ℝ, ∀ q ∈ D.cert.params, CoerciveWeak.IsAdmissibleWeak (D.pieces q) (D.cert.period q)
        (D.bounds q) D.cert.weightFn D.given D.givenHess D.cert.weight e₁ e₂ e₃) →
      Bridge.IsModeClass D.cert.symmetries D.azimuthOrder → IsCellMesh D.mesh → FormNegFinite D D.coercivity →
      (∀ q ∈ D.cert.params, (D.pieces q).c = D.coercivity) →
      IsExteriorCover D X → ExteriorStretchCharged D X.charges → ExteriorNonneg D := by
  intro k C nE nM D X hmeas _ _ hadm hmc _ hN hc hX hS q hq v G H g hv
  have hsub : D.mesh.exterior ∩ halfPlane ⊆ halfPlane := Set.inter_subset_right
  refine ⟨?_, ?_⟩
  · have hNq := hN q hq v G H g hv
    rw [formNeg_withCoercivity D q (hc q hq)] at hNq
    refine lt_of_le_of_lt ?_ hNq
    unfold extNeg CellLayerData.formNeg
    exact add_le_add (tsum_le_tsum fun ι => lintegral_mono_set hsub) (lintegral_mono_set hsub)
  · obtain ⟨hfin, hle⟩ := hS q hq v G H g hv
    unfold extNeg extPos
    refine tsum_add_le_tsum_add_of_le ?_ hfin hle
    intro hb ι
    obtain ⟨hcc, hgc, hvc, hmcs⟩ := hX.charges_measurable
    obtain ⟨hcu, hpr, hgr, hln⟩ := hmcs ι
    have hg : AEMeasurable (fun p => exteriorChargeDensity D X.charges q v G H ι p * p.1)
        (volume.restrict (D.mesh.exterior ∩ halfPlane)) := by
      have e : (fun p => exteriorChargeDensity D X.charges q v G H ι p * p.1)
          = fun p => chargeGap (D.charges none) X.charges D.azimuthOrder ι v G p * p.1 :=
        funext fun p => by rw [chargeDensity_eq]
      rw [e]
      exact (aemeasurable_chargeGap hv (D.charges none) X.charges D.azimuthOrder ι _ hsub hcc hgc hvc
        hcu hpr hgr hln).mul measurable_fst.aemeasurable
    have hf : AEMeasurable (fun p => D.labelDensity q v G H ι p * p.1)
        (volume.restrict (D.mesh.exterior ∩ halfPlane)) :=
      (hmeas q hq v G H g hv ι).aemeasurable.mul measurable_fst.aemeasurable
    have ho := exteriorOffMode_balance h₁ h₂ h₃ D X hadm hmc hX hq hv ι
    have ho' : ∫⁻ p in D.mesh.exterior ∩ halfPlane, ENNReal.ofReal
          (-(D.labelDensity q v G H ι p * p.1 - exteriorChargeDensity D X.charges q v G H ι p * p.1))
        ≤ ∫⁻ p in D.mesh.exterior ∩ halfPlane, ENNReal.ofReal
          (D.labelDensity q v G H ι p * p.1 - exteriorChargeDensity D X.charges q v G H ι p * p.1) := by
      simp only [offMode_eq]
      exact ho
    have hbι : ∫⁻ p in D.mesh.exterior ∩ halfPlane, ENNReal.ofReal (D.labelDensity q v G H ι p * p.1) ≠ ⊤ :=
      ne_top_of_le_ne_top hb (le_tsum (f := fun ι => ∫⁻ p in D.mesh.exterior ∩ halfPlane,
        ENNReal.ofReal (D.labelDensity q v G H ι p * p.1)) ι)
    have ha'ι : ∫⁻ p in D.mesh.exterior ∩ halfPlane,
        ENNReal.ofReal (-(exteriorChargeDensity D X.charges q v G H ι p * p.1)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.add_lt_top.1 hfin).1.ne ?_
      exact le_tsum (f := fun ι => ∫⁻ p in D.mesh.exterior ∩ halfPlane,
        ENNReal.ofReal (-(exteriorChargeDensity D X.charges q v G H ι p * p.1))) ι
    exact lintegral_ofReal_neg_add_le_of_sub hf hg ho' hbι ha'ι

end Assembly

end CertCell

end Breakdown
