/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.PacketOps

import EulerBlowup.Layer.Recipe.RowsG1G4
public import EulerBlowup.Layer.Recipe.RowsG5O12
import EulerBlowup.Layer.Recipe.RowsO3O11
import CAS.CEGA

/-!
# The source bound and the tables from the rows

The rows give the source bound (`srcBound_of_rows_ring`): if every swirl and vorticity row of piece
`j` holds, its source satisfies `SrcBoundAt`, since the ring source tables are exhaustive
(`srcBound_of_rows_ring_s_unq_1_aux_exh`). Past a threshold in `N` the ring source tables hold
(`tables_rows_ring`, `tables_ring`), and the first piece of every recipe layer satisfies the
envelope bound (`base_ring`). We define the ring recipe as a `RingLayer` with the pieces `pieces`
(`recipeLayer`, `IsRecipeLayer`), and prove the base and the tables for recipe layers
(`baseHolds_of_seed`, `tablesHold_of_rows`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

variable {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}

/-- The ring layer hypotheses as `LayerKin.RecipeBounds`. -/
theorem RecipeHyp.recipeBounds {p : Layer.LayerParams} {κ : ℝ} {g : RingGeom} {B : NodeBackground g}
    {R : NodeRecipeKin κ p.M B} {K : Layer.S4Const} {Nprev Cg : ℝ} (hH : RecipeHyp p R K Nprev Cg) :
    R.layerKin.RecipeBounds p K Nprev Cg :=
  ⟨hH.gauge, hH.wf.tIn_lt, NodeBackground.WellFormed.continuousOn_D hH.wf, hH.deform, hH.propagator⟩

/-- Each piece `j + 1 ≥ 2` of the recipe is the Duhamel integral of the recipe source `recipeH j`.
-/
theorem recipe_duh (Pr : Layer.Profiles) (p : Layer.LayerParams) {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) :
    ∀ j, 1 ≤ j → pieces Pr p R Nprev (j + 1) = Layer.duhamel R p.N (recipeH Pr p R Nprev j) := by
  intro j hj
  have h1 : ¬ (j + 1 ≤ j) := by omega
  have h2 : j ≠ 0 := by omega
  change pieceFam Pr p R Nprev (j + 1) (j + 1) = _
  simp only [pieceFam, ite_eq_right h1, ite_true, ite_eq_right h2,
      Def46r.nextPiece, recipeH, Ftilde]

/-- The sum over the swirl rows written out, G1 to G7. -/
private theorem srcBound_of_rows_ring_s_unq_1_aux_sumG (f : RowGamma → ℝ) :
    ∑ r, f r = f .G1 + f .G2 + f .G3 + f .G4 + f .G5 + f .G6 + f .G7 := by
  have : (Finset.univ : Finset RowGamma) = {.G1, .G2, .G3, .G4, .G5, .G6, .G7} := by decide
  rw [this]
  simp [Finset.sum_insert, add_assoc]

/-- The sum over the vorticity rows written out, O1 to O16. -/
private theorem srcBound_of_rows_ring_s_unq_1_aux_sumO (f : RowOmega → ℝ) :
    ∑ r, f r = f .O1 + f .O2 + f .O3 + f .O4 + f .O5 + f .O6 + f .O7 + f .O8 + f .O9 +
      f .O10 + f .O11 +
      f .O12 + f .O13 + f .O14 + f .O15 + f .O16 := by
  have : (Finset.univ : Finset RowOmega) =
      {.O1, .O2, .O3, .O4, .O5, .O6, .O7, .O8, .O9, .O10, .O11, .O12,
        .O13, .O14, .O15, .O16} := by decide
  rw [this]
  simp [Finset.sum_insert, add_assoc]

/-- Presentation coefficients are additive. -/
theorem srcBound_of_rows_ring_s_unq_1_aux_coefAdd (P Q : Analysis.Pres) (l : ℕ) (s : Fin 2)
    (t : ℝ) (x : R2) :
    (Analysis.Pres.add P Q).coef l s t x = P.coef l s t x + Q.coef l s t x := by
  by_cases h : l ≤ max P.L Q.L
  · simp [Analysis.Pres.coef, Analysis.Pres.add, h]
  · have hP : ¬ l ≤ P.L := fun h' ↦ h (h'.trans (le_max_left _ _))
    have hQ : ¬ l ≤ Q.L := fun h' ↦ h (h'.trans (le_max_right _ _))
    simp [Analysis.Pres.coef, Analysis.Pres.add, h, hP, hQ]

/-- For a presentation clean beyond its band, the coefficients equal the envelopes. -/
private theorem srcBound_of_rows_ring_s_unq_1_aux_coefEq (P : Analysis.Pres)
    (hP : ∀ l, P.L < l → ∀ s t x, P.g l s t x = 0)
    (l : ℕ) (s : Fin 2) (t : ℝ) (x : R2) : P.coef l s t x = P.g l s t x := by
  by_cases h : l ≤ P.L
  · simp [Analysis.Pres.coef, h]
  · rw [hP l (lt_of_not_ge h) s t x]; simp [Analysis.Pres.coef, h]

/-- A sum of presentations is clean beyond its band. -/
private theorem srcBound_of_rows_ring_s_unq_1_aux_cleanAdd (P Q : Analysis.Pres) :
    ∀ l, (Analysis.Pres.add P Q).L < l → ∀ s t x, (Analysis.Pres.add P Q).g l s t x = 0 := by
  intro l hl s t x
  have hl' : max P.L Q.L < l := hl
  have hP : ¬ l ≤ P.L := fun h' ↦ (lt_irrefl _) (lt_of_le_of_lt (h'.trans (le_max_left _ _)) hl')
  have hQ : ¬ l ≤ Q.L := fun h' ↦ (lt_irrefl _) (lt_of_le_of_lt (h'.trans (le_max_right _ _)) hl')
  simp [Analysis.Pres.add, Analysis.Pres.coef, hP, hQ]

/-- The oscillating part of a clean presentation is clean. -/
private theorem srcBound_of_rows_ring_s_unq_1_aux_cleanPpos (P : Analysis.Pres)
    (hP : ∀ l, P.L < l → ∀ s t x, P.g l s t x = 0) :
    ∀ l, (Analysis.Pres.Ppos P).L < l → ∀ s t x, (Analysis.Pres.Ppos P).g l s t x = 0 := by
  intro l hl s t x
  have hl' : P.L < l := hl
  simp [Analysis.Pres.Ppos, hP l hl' s t x]

/-- Multiplying a clean presentation by a function keeps it clean. -/
private theorem srcBound_of_rows_ring_s_unq_1_aux_cleanSmul (a : ℝ → R2 → ℝ) (P : Analysis.Pres)
    (hP : ∀ l, P.L < l → ∀ s t x, P.g l s t x = 0) :
    ∀ l, (Analysis.Pres.smulFun a P).L < l →
    ∀ s t x, (Analysis.Pres.smulFun a P).g l s t x = 0 := by
  intro l hl s t x
  have hl' : P.L < l := hl
  simp [Analysis.Pres.smulFun, hP l hl' s t x]

/-- Conversion to trigonometric form keeps a presentation clean. -/
private theorem srcBound_of_rows_ring_s_unq_1_aux_cleanOmToTrig (P : Analysis.Pres)
    (hP : ∀ l, P.L < l → ∀ s t x, P.g l s t x = 0) :
    ∀ l, (Layer.omToTrig P).L < l → ∀ s t x, (Layer.omToTrig P).g l s t x = 0 := by
  intro l hl s t x
  have hl' : P.L < l := hl
  simp [Layer.omToTrig, hP l hl' 0 t x, hP l hl' 1 t x]

/-- Beyond the band, the envelopes of a clean presentation are the zero function. -/
private theorem srcBound_of_rows_ring_s_unq_1_aux_cleanFun (P : Analysis.Pres)
    (hP : ∀ l, P.L < l → ∀ s t x, P.g l s t x = 0)
    (l : ℕ) (hl : P.L < l) (s : Fin 2) (t : ℝ) : P.g l s t = fun _ ↦ 0 :=
  funext fun x ↦ hP l hl s t x

/-- The partial derivative of the zero function is zero. -/
theorem srcBound_of_rows_ring_s_unq_1_aux_pdZero (i : Fin 2) (x : R2) :
    pd i (fun _ : R2 ↦ (0 : ℝ)) x = 0 := by
  simp [pd]

/-- The gradient of a clean presentation is clean. -/
private theorem srcBound_of_rows_ring_s_unq_1_aux_cleanGrad (X : ℝ → R2 → ℝ) (N : ℝ) (i : Fin 2)
    (P : Analysis.Pres)
    (hP : ∀ l, P.L < l → ∀ s t x, P.g l s t x = 0) :
    ∀ l, (Layer.presGrad X N i P).L < l → ∀ s t x, (Layer.presGrad X N i P).g l s t x = 0 := by
  intro l hl s t x
  have hl' : P.L < l := hl
  have h0 := srcBound_of_rows_ring_s_unq_1_aux_cleanFun P hP l hl' 0 t
  have h1 := srcBound_of_rows_ring_s_unq_1_aux_cleanFun P hP l hl' 1 t
  simp only [Layer.presGrad, h0, h1, srcBound_of_rows_ring_s_unq_1_aux_pdZero]
  split_ifs <;> simp

/-- A product of presentations is clean beyond its band. -/
private theorem srcBound_of_rows_ring_s_unq_1_aux_cleanMul (P Q : Analysis.Pres) :
    ∀ l, (Analysis.Pres.mul P Q).L < l → ∀ s t x, (Analysis.Pres.mul P Q).g l s t x = 0 := by
  intro l hl s t x
  have hl' : P.L + Q.L < l := hl
  simp only [Analysis.Pres.mul]
  refine Finset.sum_eq_zero fun l₁ h₁ ↦ Finset.sum_eq_zero fun l₂ h₂ ↦ ?_
  have h₁' := Finset.mem_range.mp h₁
  have h₂' := Finset.mem_range.mp h₂
  have hne1 : l₁ + l₂ ≠ l := by omega
  have hne2 : ((l₁ : ℤ) - l₂).natAbs ≠ l := by omega
  simp [hne1, hne2]

/-- The complex partial derivative of zero is zero, pointwise. -/
private theorem srcBound_of_rows_ring_s_unq_1_aux_pdCZero (i : Fin 2) (x : R2) :
    Layer.pdC i (fun _ : R2 ↦ (0 : ℂ)) x = 0 := by
  simp [Layer.pdC]

/-- The complex partial derivative of zero is the zero function. -/
private theorem srcBound_of_rows_ring_s_unq_1_aux_pdCZeroFun (i : Fin 2) :
    Layer.pdC i (fun _ : R2 ↦ (0 : ℂ)) = fun _ ↦ 0 :=
  funext fun x ↦ srcBound_of_rows_ring_s_unq_1_aux_pdCZero i x

/-- The ring operator `TLop` sends the zero amplitude to zero. -/
private theorem srcBound_of_rows_ring_s_unq_1_aux_TLopZero (rg : RingGeom) (xc : R2) (N : ℝ)
    (φl : R2 → ℝ) (x : R2) :
    TLop rg xc N φl (fun _ : R2 ↦ (0 : ℂ)) x = 0 := by
  simp only [TLop, Layer.parT, Layer.lapC, srcBound_of_rows_ring_s_unq_1_aux_pdCZeroFun]
  simp

/-- The amplitude terms of the zero envelope vanish. -/
theorem srcBound_of_rows_ring_s_unq_1_aux_aRingZero (rg : RingGeom) (xc : R2) (N : ℝ)
    (φl : R2 → ℝ) :
    ∀ k, aRing rg xc N φl (fun _ ↦ 0) k = fun _ ↦ 0 := by
  intro k
  induction k with
  | zero => funext x; simp [aRing]
  | succ k ih =>
      funext x
      simp only [aRing, ih, srcBound_of_rows_ring_s_unq_1_aux_TLopZero, zero_div]

/-- The truncated amplitude of the zero envelope vanishes. -/
private theorem srcBound_of_rows_ring_s_unq_1_aux_ARingZero (rg : RingGeom) (xc : R2) (N : ℝ)
    (φl : R2 → ℝ) (K : ℕ) :
    (fun x ↦ ARing rg xc N φl (fun _ ↦ 0) K x) = fun _ ↦ 0 := by
  funext x
  unfold ARing
  exact Finset.sum_eq_zero fun k _ ↦ by rw [srcBound_of_rows_ring_s_unq_1_aux_aRingZero]

/-- The `sin` and `cos` velocity coefficients of the zero envelope vanish. -/
private theorem srcBound_of_rows_ring_s_unq_1_aux_vZero (rg : RingGeom) (xc : R2) (N : ℝ) (l : ℕ)
    (X : R2 → ℝ) (K : ℕ)
    (x : R2) (m : Fin 2) :
    vSRing rg xc N l X (fun _ ↦ 0) K x m = 0 ∧ vCRing rg xc N l X (fun _ ↦ 0) K x m = 0 := by
  have hA : ∀ y, ARing rg xc N (Layer.phiL l X) (fun _ ↦ 0) K y = 0 := fun y ↦
    congrFun (srcBound_of_rows_ring_s_unq_1_aux_ARingZero rg xc N (Layer.phiL l X) K) y
  have hre : (fun y ↦ (ARing rg xc N (Layer.phiL l X) (fun _ ↦ 0) K y).re) = fun _ ↦ 0 := by cas
  have him : (fun y ↦ (ARing rg xc N (Layer.phiL l X) (fun _ ↦ 0) K y).im) = fun _ ↦ 0 := by cas
  constructor
  · simp [vSRing, vParSRing, vPerpSRing, hA x, him, perpGrad_zero]
  · simp [vCRing, vParCRing, vPerpCRing, hA x, hre, perpGrad_zero]

/-- The model velocity vanishes in a mode whose envelopes vanish. -/
private theorem srcBound_of_rows_ring_s_unq_1_aux_vMpresZero (rg : RingGeom) (xc : ℝ → R2) (M : ℕ)
    (X : ℝ → R2 → ℝ) (N : ℝ)
    (P : Analysis.Pres) (m : Fin 2) (l : ℕ) (t : ℝ) (hP : ∀ q : Fin 2, P.g l q t = fun _ ↦ 0) :
    ∀ s x, (vMpres rg xc M X N P m).g l s t x = 0 := by
  intro s x
  simp only [vMpres]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  rw [hP q]
  obtain ⟨h1, h2⟩ := srcBound_of_rows_ring_s_unq_1_aux_vZero rg (xc t) N l (X t) M x m
  rw [h1, h2]
  simp [Layer.requad]

/-- The frozen packet velocity vanishes in a mode whose envelopes vanish. -/
private theorem srcBound_of_rows_ring_s_unq_1_aux_uFrZero (ξ : ℝ → R2)
    (P : Analysis.Pres) (m : Fin 2)
    (l : ℕ) (t : ℝ)
    (hP : ∀ q : Fin 2, P.g l q t = fun _ ↦ 0) :
    ∀ s x, (Layer.uFrPres ξ P m).g l s t x = 0 := by
  intro s x
  simp only [Layer.uFrPres]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  rw [hP q]
  simp [Layer.requad]

/-- The model velocity minus its frozen part vanishes in a mode whose envelopes vanish. -/
private theorem srcBound_of_rows_ring_s_unq_1_aux_wMpresZero (rg : RingGeom) (xc : ℝ → R2) (M : ℕ)
    (X : ℝ → R2 → ℝ) (N : ℝ)
    (ξ : ℝ → R2) (P : Analysis.Pres) (m : Fin 2) (l : ℕ) (t : ℝ)
    (hP : ∀ q : Fin 2, P.g l q t = fun _ ↦ 0) :
    ∀ s x, (wMpres rg xc M X N ξ P m).g l s t x = 0 := by
  intro s x
  change (vMpres rg xc M X N P m).coef l s t x +
      (Analysis.Pres.neg (Layer.uFrPres ξ P m)).coef l s t x = 0
  have h1 : (vMpres rg xc M X N P m).coef l s t x = 0 := by
    by_cases h : l ≤ (vMpres rg xc M X N P m).L
    · simp only [Analysis.Pres.coef, h, ite_true];
          exact srcBound_of_rows_ring_s_unq_1_aux_vMpresZero rg
          xc M X N P m l t hP s x
    · simp [Analysis.Pres.coef, h]
  have h2 : (Analysis.Pres.neg (Layer.uFrPres ξ P m)).coef l s t x = 0 := by
    by_cases h : l ≤ (Analysis.Pres.neg (Layer.uFrPres ξ P m)).L
    · simp only [Analysis.Pres.coef, Analysis.Pres.neg]
      rw [srcBound_of_rows_ring_s_unq_1_aux_uFrZero ξ P m l t hP s x]; simp
    · simp [Analysis.Pres.coef, h]
  rw [h1, h2, add_zero]

/-- In mode zero the coefficient is the envelope. -/
private theorem srcBound_of_rows_ring_s_unq_1_aux_coefZeroBand (P : Analysis.Pres) (s : Fin 2)
    (t : ℝ) (x : R2) :
    P.coef 0 s t x = P.g 0 s t x := by rfl

/-- A sum has no mode-zero part when the summands have none. -/
private theorem srcBound_of_rows_ring_s_unq_1_aux_b0Add (P Q : Analysis.Pres) (t : ℝ)
    (hP : ∀ s x, P.g 0 s t x = 0)
    (hQ : ∀ s x, Q.g 0 s t x = 0) : ∀ s x, (Analysis.Pres.add P Q).g 0 s t x = 0 := by
  intro s x
  change P.coef 0 s t x + Q.coef 0 s t x = 0
  rw [srcBound_of_rows_ring_s_unq_1_aux_coefZeroBand,
      srcBound_of_rows_ring_s_unq_1_aux_coefZeroBand, hP, hQ, add_zero]

/-- Multiplying by a function keeps the mode-zero part zero. -/
private theorem srcBound_of_rows_ring_s_unq_1_aux_b0Smul (a : ℝ → R2 → ℝ)
    (P : Analysis.Pres) (t : ℝ)
    (hP : ∀ s x, P.g 0 s t x = 0) :
    ∀ s x, (Analysis.Pres.smulFun a P).g 0 s t x = 0 := by
  intro s x; simp [Analysis.Pres.smulFun, hP s x]

/-- Negation keeps the mode-zero part zero. -/
private theorem srcBound_of_rows_ring_s_unq_1_aux_b0Neg (P : Analysis.Pres) (t : ℝ)
    (hP : ∀ s x, P.g 0 s t x = 0) :
    ∀ s x, (Analysis.Pres.neg P).g 0 s t x = 0 := by
  intro s x; simp [Analysis.Pres.neg, hP s x]

/-- The oscillating part of a presentation has no mode-zero part. -/
private theorem srcBound_of_rows_ring_s_unq_1_aux_b0Ppos (P : Analysis.Pres) (t : ℝ) :
    ∀ s x, (Analysis.Pres.Ppos P).g 0 s t x = 0 := by
  intro s x; simp [Analysis.Pres.Ppos]

/-- A vanishing mode-zero part is the zero function. -/
private theorem srcBound_of_rows_ring_s_unq_1_aux_b0Fun (P : Analysis.Pres) (t : ℝ)
    (hP : ∀ s x, P.g 0 s t x = 0) (s : Fin 2) :
    P.g 0 s t = fun _ ↦ 0 := funext fun x ↦ hP s x

/-- The coefficient gradient keeps the mode-zero part zero. -/
private theorem srcBound_of_rows_ring_s_unq_1_aux_b0GradCoeff (i : Fin 2)
    (P : Analysis.Pres) (t : ℝ)
    (hP : ∀ s x, P.g 0 s t x = 0) :
    ∀ s x, (Layer.presGradCoeff i P).g 0 s t x = 0 := by
  intro s x
  simp only [Layer.presGradCoeff]
  rw [srcBound_of_rows_ring_s_unq_1_aux_b0Fun P t hP s]
  exact srcBound_of_rows_ring_s_unq_1_aux_pdZero i x

/-- Conversion to trigonometric form keeps the mode-zero part zero. -/
private theorem srcBound_of_rows_ring_s_unq_1_aux_b0OmToTrig (P : Analysis.Pres) (t : ℝ)
    (hP : ∀ s x, P.g 0 s t x = 0) :
    ∀ s x, (Layer.omToTrig P).g 0 s t x = 0 := by
  intro s x; simp [Layer.omToTrig, hP 0 x, hP 1 x]

/-- The ring source tables are exhaustive: the swirl and vorticity forces of piece `j` are the sums
of their rows with no forced part, and no row has a mode-zero part, when the pieces are clean and
have none. -/
private theorem srcBound_of_rows_ring_s_unq_1_aux_exh {κ : ℝ} {M : ℕ} {g : RingGeom}
    (B : NodeBackground g)
    (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ)
    (hZth : ∀ l, (Z j).th.L < l → ∀ (q : Fin 2) (t : ℝ), (Z j).th.g l q t = fun _ ↦ 0)
    (hZom : ∀ l, (Z j).om.L < l → ∀ (q : Fin 2) (t : ℝ), (Z j).om.g l q t = fun _ ↦ 0)
    (h0th : ∀ (q : Fin 2) (t : ℝ), (Z j).th.g 0 q t = fun _ ↦ 0)
    (h0om : ∀ (q : Fin 2) (t : ℝ), (Z j).om.g 0 q t = fun _ ↦ 0) :
    Exhaustive (Def46r.FtG B R N Z j) (Def46r.FtOTrig B R N Z j) (Def46r.srcGamma B R N Z j)
      (Def46r.srcOmega B R N Z j) Analysis.Pres.zero Analysis.Pres.zero := by
  have hZth' : ∀ l, (Z j).th.L < l → ∀ s t x, (Z j).th.g l s t x = 0 := fun l hl s t x ↦
    congrFun (hZth l hl s t) x
  have hZom' : ∀ l, (Z j).om.L < l → ∀ s t x, (Z j).om.g l s t x = 0 := fun l hl s t x ↦
    congrFun (hZom l hl s t) x
  have h0th' : ∀ s t x, (Z j).th.g 0 s t x = 0 := fun s t x ↦ congrFun (h0th s t) x
  have h0om' : ∀ s t x, (Z j).om.g 0 s t x = 0 := fun s t x ↦ congrFun (h0om s t) x
  have eAdd := srcBound_of_rows_ring_s_unq_1_aux_coefAdd
  have eEq := srcBound_of_rows_ring_s_unq_1_aux_coefEq
  have cQuadG : ∀ l, (Def46r.FtG_quad B R N Z j).L < l →
      ∀ s t x, (Def46r.FtG_quad B R N Z j).g l s t x = 0 :=
    srcBound_of_rows_ring_s_unq_1_aux_cleanPpos _ (srcBound_of_rows_ring_s_unq_1_aux_cleanAdd _ _)
  have cTay : ∀ l, (Def46r.FtG_taylor B R N Z j).L < l →
      ∀ s t x, (Def46r.FtG_taylor B R N Z j).g l s t x = 0 :=
    srcBound_of_rows_ring_s_unq_1_aux_cleanAdd _ _
  have cFro : ∀ l, (Def46r.FtG_frozen B R N Z j).L < l →
      ∀ s t x, (Def46r.FtG_frozen B R N Z j).g l s t x = 0 :=
    srcBound_of_rows_ring_s_unq_1_aux_cleanAdd _ _
  have cTrG : ∀ l, (Def46r.FtG_transport B R N Z j).L < l → ∀ s t x,
      (Def46r.FtG_transport B R N Z j).g l s t x = 0 :=
    srcBound_of_rows_ring_s_unq_1_aux_cleanAdd _ _
  have cQuadO : ∀ l, (Def46r.FtO_quad B R N Z j).L < l →
      ∀ s t x, (Def46r.FtO_quad B R N Z j).g l s t x = 0 :=
    srcBound_of_rows_ring_s_unq_1_aux_cleanPpos _ (srcBound_of_rows_ring_s_unq_1_aux_cleanAdd _ _)
  have cSQ : ∀ l, (Def46r.FtO_stretchQuad B R N Z j).L < l → ∀ s t x,
      (Def46r.FtO_stretchQuad B R N Z j).g l s t x = 0 :=
    srcBound_of_rows_ring_s_unq_1_aux_cleanPpos _
      (srcBound_of_rows_ring_s_unq_1_aux_cleanSmul _ _
        (srcBound_of_rows_ring_s_unq_1_aux_cleanAdd _ _))
  have cHl : ∀ l, (Def46r.FtO_Hline B R N Z j).L < l →
      ∀ s t x, (Def46r.FtO_Hline B R N Z j).g l s t x = 0 :=
    srcBound_of_rows_ring_s_unq_1_aux_cleanAdd _ _
  have cAT : ∀ l, (Def46r.FtO_advTaylor B R N Z j).L < l → ∀ s t x,
      (Def46r.FtO_advTaylor B R N Z j).g l s t x = 0 :=
    srcBound_of_rows_ring_s_unq_1_aux_cleanAdd _ _
  have cTrO : ∀ l, (Def46r.FtO_transport B R N Z j).L < l → ∀ s t x,
      (Def46r.FtO_transport B R N Z j).g l s t x = 0 :=
    srcBound_of_rows_ring_s_unq_1_aux_cleanAdd _ _
  have cSV : ∀ l, (Def46r.FtO_stretchV B R N Z j).L < l → ∀ s t x,
      (Def46r.FtO_stretchV B R N Z j).g l s t x = 0 :=
    srcBound_of_rows_ring_s_unq_1_aux_cleanSmul _ _
      (srcBound_of_rows_ring_s_unq_1_aux_cleanOmToTrig _ hZom')
  have cTJ : ∀ l, (Def46r.FtO_torqueJet B R N Z j).L < l → ∀ s t x,
      (Def46r.FtO_torqueJet B R N Z j).g l s t x = 0 := by
    intro l hl s t x
    have hl' : (Z j).th.L < l := hl
    simp only [Def46r.FtO_torqueJet]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [hZth' l hl' q t x]; simp [Layer.requad]
  have cTC : ∀ l, (Def46r.FtO_torqueCurv B R N Z j).L < l → ∀ s t x,
      (Def46r.FtO_torqueCurv B R N Z j).g l s t x = 0 := by
    intro l hl s t x
    have hl' : (Z j).th.L < l := hl
    simp only [Def46r.FtO_torqueCurv]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [hZth' l hl' q t x]; simp [Layer.requad]
  have cTE : ∀ l, (Def46r.FtO_torqueEnv B R N Z j).L < l → ∀ s t x,
      (Def46r.FtO_torqueEnv B R N Z j).g l s t x = 0 := by
    intro l hl s t x
    have hl' : (Z j).th.L < l := hl
    simp only [Def46r.FtO_torqueEnv]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [hZth l hl' q t, srcBound_of_rows_ring_s_unq_1_aux_pdZero]; simp [Layer.requad]
  have cGN : ∀ l, (Def46r.FtO_gzNodal B R N Z j).L < l → ∀ s t x,
      (Def46r.FtO_gzNodal B R N Z j).g l s t x = 0 :=
    srcBound_of_rows_ring_s_unq_1_aux_cleanSmul _ _ hZth'
  have cGT : ∀ l, (Def46r.FtO_gzTaylor B R N Z j).L < l → ∀ s t x,
      (Def46r.FtO_gzTaylor B R N Z j).g l s t x = 0 :=
    srcBound_of_rows_ring_s_unq_1_aux_cleanSmul _ _ hZth'
  have cBL : ∀ l, (Def46r.FtO_bilinear B R N Z j).L < l → ∀ s t x,
      (Def46r.FtO_bilinear B R N Z j).g l s t x = 0 :=
    srcBound_of_rows_ring_s_unq_1_aux_cleanPpos _ (srcBound_of_rows_ring_s_unq_1_aux_cleanSmul _ _
      (srcBound_of_rows_ring_s_unq_1_aux_cleanGrad _ _ _ _
        (srcBound_of_rows_ring_s_unq_1_aux_cleanMul _ _)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l q t x
    rw [srcBound_of_rows_ring_s_unq_1_aux_sumG]
    simp only [Def46r.srcGamma]
    change (Analysis.Pres.add
        (Analysis.Pres.add (Def46r.FtG_quad B R N Z j) (Def46r.FtG_taylor B R N Z j))
        (Def46r.FtG_frozen B R N Z j)).coef l q t x +
          (Def46r.FtG_transport B R N Z j).coef l q t x = _
    rw [eAdd, eAdd, eEq _ cQuadG, eEq _ cTay, eEq _ cFro, eEq _ cTrG]
    simp [Analysis.Pres.zero]
    ring
  · intro l q t x
    rw [srcBound_of_rows_ring_s_unq_1_aux_sumO]
    simp only [Def46r.srcOmega]
    change (Analysis.Pres.add
        (Analysis.Pres.add (Analysis.Pres.add
          (Analysis.Pres.add (Analysis.Pres.add (Analysis.Pres.add
        (Analysis.Pres.add (Analysis.Pres.add (Analysis.Pres.add (Analysis.Pres.add
          (Def46r.FtO_quad B R N Z j) (Def46r.FtO_stretchQuad B R N Z j))
            (Def46r.FtO_Hline B R N Z j))
          (Def46r.FtO_advTaylor B R N Z j)) (Def46r.FtO_transport B R N Z j))
            (Def46r.FtO_stretchV B R N Z j))
          (Def46r.FtO_torqueJet B R N Z j)) (Def46r.FtO_torqueCurv B R N Z j))
            (Def46r.FtO_torqueEnv B R N Z j))
          (Def46r.FtO_gzNodal B R N Z j)) (Def46r.FtO_gzTaylor B R N Z j)).coef l q t x +
        (Def46r.FtO_bilinear B R N Z j).coef l q t x = _
    rw [eAdd, eAdd, eAdd, eAdd, eAdd, eAdd, eAdd, eAdd, eAdd, eAdd, eEq _ cQuadO, eEq _ cSQ,
        eEq _ cHl, eEq _ cAT,
      eEq _ cTrO, eEq _ cSV, eEq _ cTJ, eEq _ cTC, eEq _ cTE, eEq _ cGN, eEq _ cGT, eEq _ cBL]
    simp [Analysis.Pres.zero]
    ring
  · intro r q t x
    have hth0 : ∀ s x, (Z j).th.g 0 s t x = 0 := fun s x ↦ h0th' s t x
    have hom0 : ∀ q : Fin 2, (Z j).om.g 0 q t = fun _ ↦ 0 := fun q ↦ h0om q t
    cases r with
    | G1 =>
        exact srcBound_of_rows_ring_s_unq_1_aux_b0Add _ _ t
          (srcBound_of_rows_ring_s_unq_1_aux_b0Smul _ _ t
            (srcBound_of_rows_ring_s_unq_1_aux_b0GradCoeff 0 _ t hth0))
          (srcBound_of_rows_ring_s_unq_1_aux_b0Smul _ _ t
            (srcBound_of_rows_ring_s_unq_1_aux_b0GradCoeff 1 _ t hth0)) q x
    | G2 => rfl
    | G3 =>
        exact srcBound_of_rows_ring_s_unq_1_aux_b0Add _ _ t
          (srcBound_of_rows_ring_s_unq_1_aux_b0Smul _ _ t
            (srcBound_of_rows_ring_s_unq_1_aux_vMpresZero g B.xc M R.X N (Z j).om 0 0 t hom0))
          (srcBound_of_rows_ring_s_unq_1_aux_b0Smul _ _ t
            (srcBound_of_rows_ring_s_unq_1_aux_vMpresZero g B.xc M R.X N (Z j).om 1 0 t hom0)) q x
    | G4 =>
        exact srcBound_of_rows_ring_s_unq_1_aux_b0Add _ _ t
          (srcBound_of_rows_ring_s_unq_1_aux_b0Smul _ _ t
            (srcBound_of_rows_ring_s_unq_1_aux_wMpresZero g B.xc M R.X N
              (R.xi N) (Z j).om 0 0 t hom0))
          (srcBound_of_rows_ring_s_unq_1_aux_b0Smul _ _ t
            (srcBound_of_rows_ring_s_unq_1_aux_wMpresZero g B.xc M R.X N
              (R.xi N) (Z j).om 1 0 t hom0)) q x
    | G5 => exact srcBound_of_rows_ring_s_unq_1_aux_b0Ppos _ t q x
    | G6 => rfl
    | G7 => rfl
  · intro r q t x
    have hth0 : ∀ s x, (Z j).th.g 0 s t x = 0 := fun s x ↦ h0th' s t x
    have hom0' : ∀ s x, (Z j).om.g 0 s t x = 0 := fun s x ↦ h0om' s t x
    have hom0 : ∀ q : Fin 2, (Z j).om.g 0 q t = fun _ ↦ 0 := fun q ↦ h0om q t
    have bV : ∀ (m : Fin 2), ∀ s x, (vMpres g B.xc M R.X N (Z j).om m).g 0 s t x = 0 := fun m ↦
      srcBound_of_rows_ring_s_unq_1_aux_vMpresZero g B.xc M R.X N (Z j).om m 0 t hom0
    have bU : ∀ (m : Fin 2), ∀ s x, (Layer.uFrPres (R.xi N) (Z j).om m).g 0 s t x = 0 := fun m ↦
      srcBound_of_rows_ring_s_unq_1_aux_uFrZero (R.xi N) (Z j).om m 0 t hom0
    have bHl : ∀ s x, (Def46r.FtO_Hline B R N Z j).g 0 s t x = 0 :=
      srcBound_of_rows_ring_s_unq_1_aux_b0Add _ _ t
        (srcBound_of_rows_ring_s_unq_1_aux_b0Add _ _ t
          (srcBound_of_rows_ring_s_unq_1_aux_b0Smul _ _ t (bU 0))
          (srcBound_of_rows_ring_s_unq_1_aux_b0Smul _ _ t (bU 1)))
        (srcBound_of_rows_ring_s_unq_1_aux_b0Smul _ _ t (bU 1))
    cases r with
    | O1 =>
        exact srcBound_of_rows_ring_s_unq_1_aux_b0Add _ _ t
          (srcBound_of_rows_ring_s_unq_1_aux_b0Smul _ _ t
            (srcBound_of_rows_ring_s_unq_1_aux_b0GradCoeff 0 _ t
            (srcBound_of_rows_ring_s_unq_1_aux_b0OmToTrig _ t hom0')))
          (srcBound_of_rows_ring_s_unq_1_aux_b0Smul _ _ t
            (srcBound_of_rows_ring_s_unq_1_aux_b0GradCoeff 1 _ t
            (srcBound_of_rows_ring_s_unq_1_aux_b0OmToTrig _ t hom0'))) q x
    | O2 => rfl
    | O3 => exact bHl q x
    | O4 =>
        exact srcBound_of_rows_ring_s_unq_1_aux_b0Add _ _ t
          (srcBound_of_rows_ring_s_unq_1_aux_b0Add _ _ t
            (srcBound_of_rows_ring_s_unq_1_aux_b0Add _ _ t
              (srcBound_of_rows_ring_s_unq_1_aux_b0Smul _ _ t (bV 0))
              (srcBound_of_rows_ring_s_unq_1_aux_b0Smul _ _ t (bV 1)))
            (srcBound_of_rows_ring_s_unq_1_aux_b0Smul _ _ t (bV 1)))
          (srcBound_of_rows_ring_s_unq_1_aux_b0Neg _ t bHl) q x
    | O5 =>
        exact srcBound_of_rows_ring_s_unq_1_aux_b0Smul _ _ t
            (srcBound_of_rows_ring_s_unq_1_aux_b0OmToTrig _ t hom0') q x
    | O6 => rfl
    | O7 =>
        simp only [Def46r.srcOmega, Def46r.FtO_torqueJet]
        refine Finset.sum_eq_zero fun q' _ ↦ ?_
        rw [hth0 q' x]; simp [Layer.requad]
    | O8 =>
        simp only [Def46r.srcOmega, Def46r.FtO_torqueCurv]
        refine Finset.sum_eq_zero fun q' _ ↦ ?_
        rw [hth0 q' x]; simp [Layer.requad]
    | O9 =>
        simp only [Def46r.srcOmega, Def46r.FtO_torqueEnv]
        refine Finset.sum_eq_zero fun q' _ ↦ ?_
        rw [h0th q' t, srcBound_of_rows_ring_s_unq_1_aux_pdZero]; simp [Layer.requad]
    | O10 => exact srcBound_of_rows_ring_s_unq_1_aux_b0Smul _ _ t hth0 q x
    | O11 => exact srcBound_of_rows_ring_s_unq_1_aux_b0Smul _ _ t hth0 q x
    | O12 => exact srcBound_of_rows_ring_s_unq_1_aux_b0Ppos _ t q x
    | O13 => exact srcBound_of_rows_ring_s_unq_1_aux_b0Ppos _ t q x
    | O14 => exact srcBound_of_rows_ring_s_unq_1_aux_b0Ppos _ t q x
    | O15 => rfl
    | O16 => rfl

/-- Summing at most 16 row bounds costs at most a factor 17 in the constant and the exponent. -/
private theorem srcBound_of_rows_ring_s_unq_1_aux_scale (k C₁ L σ e lam Na : ℝ) (hk16 : k ≤ 16)
    (hC : 1 ≤ C₁) (hL : 1 ≤ L) (hσ : 0 ≤ σ) (he : 0 ≤ e) (hlam : 0 ≤ lam) (hNa : 0 ≤ Na) :
    k * (C₁ * L ^ C₁ * σ * e * lam * Na) ≤ 17 * C₁ * L ^ (17 * C₁) * σ * e * lam * Na := by
  have hL0 : 0 < L := by linarith
  have hG : 0 ≤ σ * e * lam * Na := by positivity
  have h1 : C₁ ≤ 17 * C₁ := by nlinarith
  have h2 : L ^ C₁ ≤ L ^ (17 * C₁) := Real.rpow_le_rpow_of_exponent_le hL h1
  have h3 : 0 ≤ L ^ C₁ := (Real.rpow_pos_of_pos hL0 _).le
  have h4 : k * C₁ ≤ 17 * C₁ := by nlinarith
  calc k * (C₁ * L ^ C₁ * σ * e * lam * Na) = (k * C₁) * L ^ C₁ * (σ * e * lam * Na) := by ring
    _ ≤ (17 * C₁) * L ^ (17 * C₁) * (σ * e * lam * Na) := by
        apply mul_le_mul_of_nonneg_right _ hG
        exact mul_le_mul h4 h2 h3 (by nlinarith)
    _ = 17 * C₁ * L ^ (17 * C₁) * σ * e * lam * Na := by ring

/-- A swirl row bound with constant `C` and exponent `a` holds with any larger constant and
exponent. -/
private theorem tables_ring_s_unq_1_aux_upG {κ : ℝ} {M : ℕ} {g : RingGeom}
    (src : RowGamma → Analysis.Pres)
    (p : Layer.LayerParams) (B : NodeBackground g) (R : NodeRecipeKin κ M B) (C C' : ℝ)
    (j m : ℕ) (t : ℝ)
    (r : RowGamma) (a a' : ℝ) (h : RowHoldsGamma src p κ B R C j m t r a)
    (hCC : C ≤ C') (hC' : 0 ≤ C')
    (haa : a ≤ a') (hN1 : 1 ≤ p.N) (hlog : 1 ≤ Real.log p.N) (hσ : 0 ≤ B.sigma κ)
    (henv : 0 ≤ envScale p R j t)
    (hlam : 0 ≤ Layer.lamPow p m) : RowHoldsGamma src p κ B R C' j m t r a' := by
  have hlog0 : 0 ≤ Real.log p.N := zero_le_one.trans hlog
  have hNpos : 0 < p.N := by linarith
  have hNa : 0 ≤ p.N ^ a := Real.rpow_nonneg hNpos.le _
  have hNaa : p.N ^ a ≤ p.N ^ a' := Real.rpow_le_rpow_of_exponent_le hN1 haa
  have hCC' : C * Real.log p.N ^ C ≤ C' * Real.log p.N ^ C' := by
    rcases le_or_gt C 0 with hc | _
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hc (Real.rpow_nonneg hlog0 _)) (by positivity)
    · exact mul_le_mul hCC (Real.rpow_le_rpow_of_exponent_le hlog hCC)
          (Real.rpow_nonneg hlog0 _) hC'
  have hF' : 0 ≤ C' * Real.log p.N ^ C' * B.sigma κ * envScale p R j t * Layer.lamPow p m := by
    positivity
  intro l' q
  refine (h l' q).trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 :=
    mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC' hσ) henv) hlam
  exact mul_le_mul h1 hNaa hNa hF'

/-- A vorticity row bound with constant `C` and exponent `a` holds with any larger constant and
exponent. -/
private theorem tables_ring_s_unq_1_aux_upO {κ : ℝ} {M : ℕ} {g : RingGeom}
    (src : RowOmega → Analysis.Pres)
    (p : Layer.LayerParams) (B : NodeBackground g) (R : NodeRecipeKin κ M B) (C C' : ℝ)
    (j m : ℕ) (t : ℝ)
    (r : RowOmega) (a a' : ℝ) (h : RowHoldsOmega src p κ B R C j m t r a)
    (hCC : C ≤ C') (hC' : 0 ≤ C')
    (haa : a ≤ a') (hN1 : 1 ≤ p.N) (hlog : 1 ≤ Real.log p.N) (hσ : 0 ≤ B.sigma κ)
    (henv : 0 ≤ envScale p R j t)
    (hlam : 0 ≤ Layer.lamPow p m) (hν : 0 ≤ B.nu κ p.N) :
      RowHoldsOmega src p κ B R C' j m t r a' := by
  have hlog0 : 0 ≤ Real.log p.N := zero_le_one.trans hlog
  have hNpos : 0 < p.N := by linarith
  have hNa : 0 ≤ p.N ^ a := Real.rpow_nonneg hNpos.le _
  have hNaa : p.N ^ a ≤ p.N ^ a' := Real.rpow_le_rpow_of_exponent_le hN1 haa
  have hCC' : C * Real.log p.N ^ C ≤ C' * Real.log p.N ^ C' := by
    rcases le_or_gt C 0 with hc | _
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hc (Real.rpow_nonneg hlog0 _)) (by positivity)
    · exact mul_le_mul hCC (Real.rpow_le_rpow_of_exponent_le hlog hCC)
          (Real.rpow_nonneg hlog0 _) hC'
  have hF' : 0 ≤ C' * Real.log p.N ^ C' * B.sigma κ * envScale p R j t * Layer.lamPow p m := by
    positivity
  intro l' q
  refine (h l' q).trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 :=
    mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC' hσ) henv) hlam
  exact mul_le_mul_of_nonneg_left (mul_le_mul h1 hNaa hNa hF') (mul_nonneg hν (Nat.cast_nonneg l'))

/-- A swirl row bound is monotone in its constant. -/
private theorem srcBound_of_rows_ring_s_unq_1_aux_monoG {κ : ℝ} {M : ℕ} {g : RingGeom}
    (src : RowGamma → Analysis.Pres)
    (p : Layer.LayerParams) (B : NodeBackground g) (R : NodeRecipeKin κ M B) (C C' : ℝ)
    (j m : ℕ) (t : ℝ)
    (r : RowGamma) (a : ℝ) (h : RowHoldsGamma src p κ B R C j m t r a) (hCC : C ≤ C') (hC' : 0 ≤ C')
    (hlog : 1 ≤ Real.log p.N) (hσ : 0 ≤ B.sigma κ) (henv : 0 ≤ envScale p R j t) :
    RowHoldsGamma src p κ B R C' j m t r a := by
  have hNpos : 0 < p.N := p.N_pos
  exact tables_ring_s_unq_1_aux_upG src p B R C C' j m t r a a h hCC hC' le_rfl
    (by linarith [Real.log_le_sub_one_of_pos hNpos]) hlog hσ henv
    (by positivity)

/-- A vorticity row bound is monotone in its constant. -/
private theorem srcBound_of_rows_ring_s_unq_1_aux_monoO {κ : ℝ} {M : ℕ} {g : RingGeom}
    (src : RowOmega → Analysis.Pres)
    (p : Layer.LayerParams) (B : NodeBackground g) (R : NodeRecipeKin κ M B) (C C' : ℝ)
    (j m : ℕ) (t : ℝ)
    (r : RowOmega) (a : ℝ) (h : RowHoldsOmega src p κ B R C j m t r a) (hCC : C ≤ C') (hC' : 0 ≤ C')
    (hlog : 1 ≤ Real.log p.N) (hσ : 0 ≤ B.sigma κ) (henv : 0 ≤ envScale p R j t)
    (hν : 0 ≤ B.nu κ p.N) :
    RowHoldsOmega src p κ B R C' j m t r a := by
  have hNpos : 0 < p.N := p.N_pos
  exact tables_ring_s_unq_1_aux_upO src p B R C C' j m t r a a h hCC hC' le_rfl
    (by linarith [Real.log_le_sub_one_of_pos hNpos]) hlog hσ henv
    (by positivity) hν

/-- From the rows to the source bound: if every swirl and vorticity row of piece `j` holds with
constant `C` and exponent `a`, every mode of the recipe source `recipeH j` satisfies the row right
side with a larger constant `C'`. -/
theorem srcBound_of_rows_ring (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∀ C : ℝ, ∃ C' : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Real.exp 1 ≤ p.N →
      ∀ {κ : ℝ} {g : RingGeom} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → ∀ (j m : ℕ), 1 ≤ j → ∀ t ∈ Icc B.tIn B.τ, ∀ a : ℝ, 0 ≤
        envScale p R j t →
      (∀ (r : RowGamma), RowHoldsGamma
        (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C j m t r a) →
      (∀ (r : RowOmega), RowHoldsOmega
        (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C j m t r a) →
      ∀ (l : ℕ) (q : Fin 2),
        Analysis.cnorm m ((recipeH Pr p R Nprev j).th.g l q t) ≤ rowRhsTh p κ B R C' j m t a ∧
        Analysis.cnorm m ((recipeH Pr p R Nprev j).om.g l q t) ≤ rowRhsOm p κ B R C' j m t l a := by
  intro C
  refine ⟨17 * max C 1, ?_⟩
  intro p hp hNe κ g B R K Nprev hH j m hj t ht a henv hΓ hΩ l q
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hlog : 1 ≤ Real.log p.N := by rw [Real.le_log_iff_exp_le hNpos]; exact hNe
  have hσ : 0 ≤ B.sigma κ := by
    show 0 ≤ Layer.Background.sigma B.toBackground κ
    unfold Layer.Background.sigma; exact Real.sqrt_nonneg _
  have hν : 0 ≤ B.nu κ p.N := by
    show 0 ≤ Layer.Background.nu B.toBackground κ p.N
    unfold Layer.Background.nu; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  have hlam : 0 ≤ Layer.lamPow p m := (Layer.lamPow_pos p m).le
  have hNa : 0 ≤ p.N ^ a := Real.rpow_nonneg hNpos.le _
  have hC1 : (1 : ℝ) ≤ max C 1 := le_max_right _ _
  have hC0 : (0 : ℝ) ≤ max C 1 := zero_le_one.trans hC1
  obtain ⟨hsΓ, hsΩ⟩ := src_rows_smooth_ring Pr β Cg p hp R K Nprev hH j hj t ht
  have hcl := piece_bands_clean_ring_s_unq_2_aux_clean Pr p R Nprev j hj
  have hbd := piece_bands_ring Pr p R Nprev j hj
  have hE := srcBound_of_rows_ring_s_unq_1_aux_exh B R p.N (pieceFam Pr p R Nprev j) j
    (fun l hl q t ↦ (hcl l).1 hl q t) (fun l hl q t ↦ (hcl l).2.1 hl q t) hbd.2.2.2.2.1
      hbd.2.2.2.2.2.1
  have hΓ' : ∀ r, RowHoldsGamma (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev j) j) p κ B R
      (max C 1) j m t r a :=
    fun r ↦ srcBound_of_rows_ring_s_unq_1_aux_monoG _ p B R C _ j m t r a (hΓ r) (le_max_left _ _)
      hC0 hlog hσ henv
  have hΩ' : ∀ r, RowHoldsOmega (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j) p κ B R
      (max C 1) j m t r a :=
    fun r ↦ srcBound_of_rows_ring_s_unq_1_aux_monoO _ p B R C _ j m t r a (hΩ r) (le_max_left _ _)
      hC0 hlog hσ henv hν
  have hcardG : (Finset.univ : Finset RowGamma).card = 7 := by decide
  have hcardO : (Finset.univ : Finset RowOmega).card = 16 := by decide
  have hXG : ∀ k : ℝ, 0 ≤ k → k ≤ 16 →
      ENNReal.ofReal k * rowRhsTh p κ B R (max C 1) j m t a ≤
        rowRhsTh p κ B R (17 * max C 1) j m t a := by
    intro k hk hk16
    unfold rowRhsTh
    rw [← ENNReal.ofReal_mul hk]
    exact ENNReal.ofReal_le_ofReal
      (srcBound_of_rows_ring_s_unq_1_aux_scale k (max C 1) (Real.log p.N) _ _ _ _ hk16 hC1
        hlog hσ henv hlam hNa)
  have hXO : ∀ k : ℝ, 0 ≤ k → k ≤ 16 →
      ENNReal.ofReal k * rowRhsOm p κ B R (max C 1) j m t l a ≤
        rowRhsOm p κ B R (17 * max C 1) j m t l a := by
    intro k hk hk16
    unfold rowRhsOm
    rw [← ENNReal.ofReal_mul hk]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := srcBound_of_rows_ring_s_unq_1_aux_scale k (max C 1) (Real.log p.N) _ _ _ _ hk16 hC1
        hlog hσ henv hlam hNa
    have hνl : 0 ≤ B.nu κ p.N * l := mul_nonneg hν (Nat.cast_nonneg l)
    calc k * (B.nu κ p.N * l * (max C 1 * Real.log p.N ^ max C 1 * B.sigma κ * envScale p R j t *
          Layer.lamPow p m * p.N ^ a))
        = B.nu κ p.N * l * (k * (max C 1 * Real.log p.N ^ max C 1 * B.sigma κ * envScale p R j t *
          Layer.lamPow p m * p.N ^ a)) := by ring
      _ ≤ B.nu κ p.N * l * (17 * max C 1 * Real.log p.N ^ (17 * max C 1) * B.sigma κ *
          envScale p R j t *
          Layer.lamPow p m * p.N ^ a) := mul_le_mul_of_nonneg_left h hνl
  constructor
  · have hfun : (recipeH Pr p R Nprev j).th.g l q t =
        fun x ↦ -((Def46r.FtG B R p.N (pieceFam Pr p R Nprev j) j).g l q t x) := by rfl
    have hsplit : (Def46r.FtG B R p.N (pieceFam Pr p R Nprev j) j).g l q t =
        fun x ↦ ∑ r ∈ (Finset.univ : Finset RowGamma),
          (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev j) j r).g l q t x := by
      funext x; rw [hE.splitGamma l q t x]; simp [Analysis.Pres.zero]
    rw [hfun, Evolution.reg_neg_size_aux, hsplit]
    calc Analysis.cnorm m (fun x ↦ ∑ r ∈ (Finset.univ : Finset RowGamma),
            (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev j) j r).g l q t x)
        ≤ ∑ r ∈ (Finset.univ : Finset RowGamma),
            Analysis.cnorm m ((Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev j) j r).g l q t) :=
          Analysis.cnorm_sum_le m _ _
            (fun r _ ↦ (hsΓ r l q).of_le (by exact_mod_cast le_top))
      _ ≤ ∑ _ ∈ (Finset.univ : Finset RowGamma), rowRhsTh p κ B R (max C 1) j m t a :=
          Finset.sum_le_sum fun r _ ↦ hΓ' r l q
      _ = ENNReal.ofReal 7 * rowRhsTh p κ B R (max C 1) j m t a := by cas
      _ ≤ rowRhsTh p κ B R (17 * max C 1) j m t a := hXG 7 (by norm_num) (by norm_num)
  · have hsplit : ∀ q' : Fin 2, (Def46r.FtOTrig B R p.N (pieceFam Pr p R Nprev j) j).g l q' t =
        fun x ↦ ∑ r ∈ (Finset.univ : Finset RowOmega),
          (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j r).g l q' t x := by
      intro q'; funext x; rw [hE.splitOmega l q' t x]; simp [Analysis.Pres.zero]
    have hbound : ∀ q' : Fin 2,
        Analysis.cnorm m ((Def46r.FtOTrig B R p.N (pieceFam Pr p R Nprev j) j).g l q' t) ≤
          rowRhsOm p κ B R (17 * max C 1) j m t l a := by
      intro q'
      rw [hsplit q']
      calc Analysis.cnorm m (fun x ↦ ∑ r ∈ (Finset.univ : Finset RowOmega),
              (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j r).g l q' t x)
          ≤ ∑ r ∈ (Finset.univ : Finset RowOmega),
              Analysis.cnorm m ((Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j r).g l q' t) :=
            Analysis.cnorm_sum_le m _ _
              (fun r _ ↦ (hsΩ r l q').of_le (by exact_mod_cast le_top))
        _ ≤ ∑ _ ∈ (Finset.univ : Finset RowOmega), rowRhsOm p κ B R (max C 1) j m t l a :=
            Finset.sum_le_sum fun r _ ↦ hΩ' r l q'
        _ = ENNReal.ofReal 16 * rowRhsOm p κ B R (max C 1) j m t l a := by cas
        _ ≤ rowRhsOm p κ B R (17 * max C 1) j m t l a := hXO 16 (by norm_num) (by norm_num)
    by_cases hq : q = 0
    · have hfun : (recipeH Pr p R Nprev j).om.g l q t =
          fun x ↦ -((Def46r.FtOTrig B R p.N (pieceFam Pr p R Nprev j) j).g l 1 t x) := by
        funext x; simp only [recipeH, Layer.Pres2.neg, Analysis.Pres.neg, Ftilde, Def46r.Ft,
            Layer.trigToOm, hq, ite_true]
      rw [hfun, Evolution.reg_neg_size_aux]
      exact hbound 1
    · have hfun : (recipeH Pr p R Nprev j).om.g l q t =
          fun x ↦ (Def46r.FtOTrig B R p.N (pieceFam Pr p R Nprev j) j).g l 0 t x := by
        funext x; simp only [recipeH, Layer.Pres2.neg, Analysis.Pres.neg, Ftilde, Def46r.Ft,
            Layer.trigToOm,
            hq, ite_false, neg_neg]
      rw [hfun]
      exact hbound 0

/-- The first piece of the recipe has a single mode `(1, 0)`, with envelopes the ramp times the seed
profile carried back along the linear flow, times growth and `ŵ`. -/
theorem base_ring_auxCoef (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (R : NodeRecipeKin κ M B) (Nprev : ℝ)
    (t : ℝ) (x : R2) :
    (piece Pr p R Nprev 1).th.g 1 0 t x =
        -(ramp Pr B Nprev t * (p.thetaSeed * Pr.f (p.ell⁻¹ • R.backLabel t B.tIn x) * R.growth t)) ∧
    (piece Pr p R Nprev 1).om.g 1 0 t x =
        -(ramp Pr B Nprev t *
          (B.nu κ p.N * 1 * (p.thetaSeed * Pr.f (p.ell⁻¹ • R.backLabel t B.tIn x) * R.whatD t))) ∧
    (∀ (l : ℕ) (q : Fin 2), (l, q) ≠ (1, (0 : Fin 2)) →
        (piece Pr p R Nprev 1).th.g l q t x = 0 ∧ (piece Pr p R Nprev 1).om.g l q t x = 0) := by
  have hp : piece Pr p R Nprev 1 = mainPiece Pr p R Nprev := by rfl
  rw [hp]
  obtain ⟨h1, h2, h3, -⟩ := R.layerKin.smulTime_solOp_seedMode_coef Pr p (ramp Pr B Nprev)
      (P := mainPiece Pr p R Nprev) rfl t x
  exact ⟨h1, h2, h3⟩

/-- The base of the iteration on the ring: for each order `m` the first piece of every recipe layer
satisfies the envelope bound on the whole stage. -/
private theorem base_ring (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∀ m : ℕ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β = β →
      ∀ {κ : ℝ} {g : RingGeom} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ, EnvBoundAt (pieces Pr p R Nprev) p κ B R C 1 m t := by
  intro m
  obtain ⟨C, hC⟩ := Layer.LayerKin.mainPiece_env Pr Cg m
  refine ⟨C, fun p _ κ g B R K Nprev hH hA t ht l q ↦ ?_⟩
  have henv : envScale p R 1 t = R.growth t * p.thetaSeed := by simp [envScale]
  simp only [pieces]
  rw [henv, show piece Pr p R Nprev 1 = mainPiece Pr p R Nprev by simp [piece, pieceFam]]
  exact hC p R.layerKin K Nprev hH.recipeBounds (fun s hs ↦ (hA s hs).1) t ht l q

/-- Under the recipe hypotheses the rate `σ` lies between 0 and the gauge `p.gauge Cg`. -/
theorem sigma_le_gauge (p : Layer.LayerParams) {κ : ℝ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ) (hCg : 0 ≤ Cg)
    (hH : RecipeHyp p R K Nprev Cg) :
    0 ≤ B.sigma κ ∧ B.sigma κ ≤ p.gauge Cg := by
  have hG := hH.gauge
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hP : 1 ≤ p.gauge Cg := Real.one_le_rpow hlog hCg
  have hP0 : 0 ≤ p.gauge Cg := le_trans zero_le_one hP
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  change Real.sqrt (κ * B.Aflat) ≤ p.gauge Cg
  have hκA : κ * B.Aflat ≤ p.gauge Cg * p.gauge Cg :=
    mul_le_mul hG.kappa.2.1 hG.Aflat.2 (le_trans zero_le_one hG.Aflat.1) hP0
  calc Real.sqrt (κ * B.Aflat) ≤ Real.sqrt (p.gauge Cg * p.gauge Cg) := Real.sqrt_le_sqrt hκA
    _ = p.gauge Cg := Real.sqrt_mul_self hP0

/-- Sign facts for the factors of the row bounds: `N > 0`, `N ≥ 1`, `log N ≥ 1`, `σ ≥ 0`,
`envScale ≥ 0`, `ν ≥ 0` and `λ ^ m ≥ 0`. -/
private theorem tables_ring_s_unq_1_aux_factors (p : Layer.LayerParams) {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ) (hH : RecipeHyp p R K Nprev Cg)
    (hA : AmpBound p R)
    (j m : ℕ) (s : ℝ) (hs : s ∈ Icc B.tIn B.τ) :
    0 < p.N ∧ 1 ≤ p.N ∧ 1 ≤ Real.log p.N ∧ 0 ≤ B.sigma κ ∧ 0 ≤ envScale p R j s ∧ 0 ≤ B.nu κ p.N ∧
      0 ≤ Layer.lamPow p m := by
  have hNe := hH.gauge.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hlog : 1 ≤ Real.log p.N := hH.gauge.one_le_log_N
  have hσ : 0 ≤ B.sigma κ := by
    show 0 ≤ Layer.Background.sigma B.toBackground κ
    unfold Layer.Background.sigma; exact Real.sqrt_nonneg _
  have henv : 0 ≤ envScale p R j s := by
    unfold envScale
    have h0 := (hA s hs).1
    have : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
    exact mul_nonneg (mul_nonneg h0 this) (Real.rpow_nonneg hNpos.le _)
  have hν : 0 ≤ B.nu κ p.N := by
    show 0 ≤ Layer.Background.nu B.toBackground κ p.N
    unfold Layer.Background.nu; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  have hlam : 0 ≤ Layer.lamPow p m := (Layer.lamPow_pos p m).le
  exact ⟨hNpos, hN1, hlog, hσ, henv, hν, hlam⟩

/-- A swirl row whose source is zero holds with any constant. -/
private theorem tables_ring_s_unq_1_aux_zeroG {κ : ℝ} {M : ℕ} {g : RingGeom}
    (src : RowGamma → Analysis.Pres)
    (p : Layer.LayerParams) (B : NodeBackground g) (R : NodeRecipeKin κ M B) (C : ℝ)
    (j m : ℕ) (t : ℝ)
    (r : RowGamma) (a : ℝ) (h : src r = Analysis.Pres.zero) :
      RowHoldsGamma src p κ B R C j m t r a := by
  intro l' q
  rw [h]
  change Analysis.cnorm m (fun _ : R2 ↦ (0 : ℝ)) ≤ _
  rw [Analysis.cnorm_zero]; exact bot_le

/-- A vorticity row whose source is zero holds with any constant. -/
private theorem tables_ring_s_unq_1_aux_zeroO {κ : ℝ} {M : ℕ} {g : RingGeom}
    (src : RowOmega → Analysis.Pres)
    (p : Layer.LayerParams) (B : NodeBackground g) (R : NodeRecipeKin κ M B) (C : ℝ)
    (j m : ℕ) (t : ℝ)
    (r : RowOmega) (a : ℝ) (h : src r = Analysis.Pres.zero) :
      RowHoldsOmega src p κ B R C j m t r a := by
  intro l' q
  rw [h]
  change Analysis.cnorm m (fun _ : R2 ↦ (0 : ℝ)) ≤ _
  rw [Analysis.cnorm_zero]; exact bot_le

/-- The ring source tables hold: past a threshold in `N`, envelope bounds on the pieces up to `j`
give `SourceTableGamma` and `SourceTableOmega` for piece `j` at every time, and the tables are
exhaustive. -/
theorem tables_rows_ring (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M →
      EnvBoundUpTo (pieces Pr p R Nprev) p κ B R C₀ j (m + 2 * p.M + 3) →
      ∀ s ∈ Icc B.tIn B.τ,
        SourceTableGamma (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C j m s ∧
        SourceTableOmega (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C j m s ∧
        Exhaustive (Def46r.FtG B R p.N (pieceFam Pr p R Nprev j) j)
          (Def46r.FtOTrig B R p.N (pieceFam Pr p R Nprev j) j)
          (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev j) j)
            (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j)
          Analysis.Pres.zero Analysis.Pres.zero := by
  obtain ⟨NG1, hG1⟩ := row_G1 g Pr β Cg
  obtain ⟨NG3, hG3⟩ := row_G3 g Pr β Cg
  obtain ⟨NG4, hG4⟩ := row_G4 g Pr β Cg
  obtain ⟨NG5, hG5⟩ := row_G5 g Pr β Cg
  obtain ⟨NO1, hO1⟩ := row_O1 g Pr β Cg
  obtain ⟨NO3, hO3⟩ := row_O3 g Pr β Cg
  obtain ⟨NO4, hO4⟩ := row_O4 g Pr β Cg
  obtain ⟨NO5, hO5⟩ := row_O5 g Pr β Cg
  obtain ⟨NO7, hO7⟩ := row_O7 g Pr β Cg
  obtain ⟨NO8, hO8⟩ := row_O8 g Pr β Cg
  obtain ⟨NO9, hO9⟩ := row_O9 g Pr β Cg
  obtain ⟨NO10, hO10⟩ := row_O10 g Pr β Cg
  obtain ⟨NO11, hO11⟩ := row_O11 g Pr β Cg
  obtain ⟨NO12, hO12⟩ := row_O12 g Pr β Cg
  obtain ⟨NO13, hO13⟩ := row_O13 g Pr β Cg
  obtain ⟨NO14, hO14⟩ := row_O14 g Pr β Cg
  refine ⟨|NG1| + |NG3| + |NG4| + |NG5| + |NO1| + |NO3| + |NO4| + |NO5| + |NO7| + |NO8| + |NO9| +
      |NO10| + |NO11| + |NO12| + |NO13| + |NO14|, fun m j hj C₀ ↦ ?_⟩
  obtain ⟨CG1, hCG1⟩ := hG1 m j hj C₀
  obtain ⟨CG3, hCG3⟩ := hG3 m j hj C₀
  obtain ⟨CG4, hCG4⟩ := hG4 m j hj C₀
  obtain ⟨CG5, hCG5⟩ := hG5 m j hj C₀
  obtain ⟨CO1, hCO1⟩ := hO1 m j hj C₀
  obtain ⟨CO3, hCO3⟩ := hO3 m j hj C₀
  obtain ⟨CO4, hCO4⟩ := hO4 m j hj C₀
  obtain ⟨CO5, hCO5⟩ := hO5 m j hj C₀
  obtain ⟨CO7, hCO7⟩ := hO7 m j hj C₀
  obtain ⟨CO8, hCO8⟩ := hO8 m j hj C₀
  obtain ⟨CO9, hCO9⟩ := hO9 m j hj C₀
  obtain ⟨CO10, hCO10⟩ := hO10 m j hj C₀
  obtain ⟨CO11, hCO11⟩ := hO11 m j hj C₀
  obtain ⟨CO12, hCO12⟩ := hO12 m j hj C₀
  obtain ⟨CO13, hCO13⟩ := hO13 m j hj C₀
  obtain ⟨CO14, hCO14⟩ := hO14 m j hj C₀
  refine ⟨|CG1| + |CG3| + |CG4| + |CG5| + |CO1| + |CO3| + |CO4| + |CO5| + |CO7| + |CO8| + |CO9| +
      |CO10| + |CO11| + |CO12| + |CO13| + |CO14|, fun p hp hN κ B R K Nprev hH hA hjM hUp s hs ↦ ?_⟩
  have habsN : ∀ x : ℝ, x ≤ |x| := fun x ↦ le_abs_self x
  have habs0 : ∀ x : ℝ, 0 ≤ |x| := fun x ↦ abs_nonneg x
  have hNG1 : NG1 ≤ p.N := by
    linarith [habsN NG1, habs0 NG3, habs0 NG4, habs0 NG5, habs0 NO1, habs0 NO3, habs0 NO4,
        habs0 NO5, habs0 NO7, habs0 NO8, habs0 NO9, habs0 NO10, habs0 NO11, habs0 NO12,
        habs0 NO13, habs0 NO14]
  have hNG3 : NG3 ≤ p.N := by
    linarith [habsN NG3, habs0 NG1, habs0 NG4, habs0 NG5, habs0 NO1, habs0 NO3, habs0 NO4,
        habs0 NO5, habs0 NO7, habs0 NO8, habs0 NO9, habs0 NO10, habs0 NO11, habs0 NO12,
        habs0 NO13, habs0 NO14]
  have hNG4 : NG4 ≤ p.N := by
    linarith [habsN NG4, habs0 NG1, habs0 NG3, habs0 NG5, habs0 NO1, habs0 NO3, habs0 NO4,
        habs0 NO5, habs0 NO7, habs0 NO8, habs0 NO9, habs0 NO10, habs0 NO11, habs0 NO12,
        habs0 NO13, habs0 NO14]
  have hNG5 : NG5 ≤ p.N := by
    linarith [habsN NG5, habs0 NG1, habs0 NG3, habs0 NG4, habs0 NO1, habs0 NO3, habs0 NO4,
        habs0 NO5, habs0 NO7, habs0 NO8, habs0 NO9, habs0 NO10, habs0 NO11, habs0 NO12,
        habs0 NO13, habs0 NO14]
  have hNO1 : NO1 ≤ p.N := by
    linarith [habsN NO1, habs0 NG1, habs0 NG3, habs0 NG4, habs0 NG5, habs0 NO3, habs0 NO4,
        habs0 NO5, habs0 NO7, habs0 NO8, habs0 NO9, habs0 NO10, habs0 NO11, habs0 NO12,
        habs0 NO13, habs0 NO14]
  have hNO3 : NO3 ≤ p.N := by
    linarith [habsN NO3, habs0 NG1, habs0 NG3, habs0 NG4, habs0 NG5, habs0 NO1, habs0 NO4,
        habs0 NO5, habs0 NO7, habs0 NO8, habs0 NO9, habs0 NO10, habs0 NO11, habs0 NO12,
        habs0 NO13, habs0 NO14]
  have hNO4 : NO4 ≤ p.N := by
    linarith [habsN NO4, habs0 NG1, habs0 NG3, habs0 NG4, habs0 NG5, habs0 NO1, habs0 NO3,
        habs0 NO5, habs0 NO7, habs0 NO8, habs0 NO9, habs0 NO10, habs0 NO11, habs0 NO12,
        habs0 NO13, habs0 NO14]
  have hNO5 : NO5 ≤ p.N := by
    linarith [habsN NO5, habs0 NG1, habs0 NG3, habs0 NG4, habs0 NG5, habs0 NO1, habs0 NO3,
        habs0 NO4, habs0 NO7, habs0 NO8, habs0 NO9, habs0 NO10, habs0 NO11, habs0 NO12,
        habs0 NO13, habs0 NO14]
  have hNO7 : NO7 ≤ p.N := by
    linarith [habsN NO7, habs0 NG1, habs0 NG3, habs0 NG4, habs0 NG5, habs0 NO1, habs0 NO3,
        habs0 NO4, habs0 NO5, habs0 NO8, habs0 NO9, habs0 NO10, habs0 NO11, habs0 NO12,
        habs0 NO13, habs0 NO14]
  have hNO8 : NO8 ≤ p.N := by
    linarith [habsN NO8, habs0 NG1, habs0 NG3, habs0 NG4, habs0 NG5, habs0 NO1, habs0 NO3,
        habs0 NO4, habs0 NO5, habs0 NO7, habs0 NO9, habs0 NO10, habs0 NO11, habs0 NO12,
        habs0 NO13, habs0 NO14]
  have hNO9 : NO9 ≤ p.N := by
    linarith [habsN NO9, habs0 NG1, habs0 NG3, habs0 NG4, habs0 NG5, habs0 NO1, habs0 NO3,
        habs0 NO4, habs0 NO5, habs0 NO7, habs0 NO8, habs0 NO10, habs0 NO11, habs0 NO12,
        habs0 NO13, habs0 NO14]
  have hNO10 : NO10 ≤ p.N := by
    linarith [habsN NO10, habs0 NG1, habs0 NG3, habs0 NG4, habs0 NG5, habs0 NO1, habs0 NO3,
        habs0 NO4, habs0 NO5, habs0 NO7, habs0 NO8, habs0 NO9, habs0 NO11, habs0 NO12,
        habs0 NO13, habs0 NO14]
  have hNO11 : NO11 ≤ p.N := by
    linarith [habsN NO11, habs0 NG1, habs0 NG3, habs0 NG4, habs0 NG5, habs0 NO1, habs0 NO3,
        habs0 NO4, habs0 NO5, habs0 NO7, habs0 NO8, habs0 NO9, habs0 NO10, habs0 NO12,
        habs0 NO13, habs0 NO14]
  have hNO12 : NO12 ≤ p.N := by
    linarith [habsN NO12, habs0 NG1, habs0 NG3, habs0 NG4, habs0 NG5, habs0 NO1, habs0 NO3,
        habs0 NO4, habs0 NO5, habs0 NO7, habs0 NO8, habs0 NO9, habs0 NO10, habs0 NO11,
        habs0 NO13, habs0 NO14]
  have hNO13 : NO13 ≤ p.N := by
    linarith [habsN NO13, habs0 NG1, habs0 NG3, habs0 NG4, habs0 NG5, habs0 NO1, habs0 NO3,
        habs0 NO4, habs0 NO5, habs0 NO7, habs0 NO8, habs0 NO9, habs0 NO10, habs0 NO11,
        habs0 NO12, habs0 NO14]
  have hNO14 : NO14 ≤ p.N := by
    linarith [habsN NO14, habs0 NG1, habs0 NG3, habs0 NG4, habs0 NG5, habs0 NO1, habs0 NO3,
        habs0 NO4, habs0 NO5, habs0 NO7, habs0 NO8, habs0 NO9, habs0 NO10, habs0 NO11,
        habs0 NO12, habs0 NO13]
  have hCbig : 0 ≤ |CG1| + |CG3| + |CG4| + |CG5| + |CO1| + |CO3| + |CO4| + |CO5| + |CO7| + |CO8| +
      |CO9| + |CO10| + |CO11| + |CO12| + |CO13| + |CO14| := by positivity
  have hcG1 : CG1 ≤ |CG1| + |CG3| + |CG4| + |CG5| + |CO1| + |CO3| + |CO4| + |CO5| + |CO7| + |CO8| +
      |CO9| + |CO10| + |CO11| + |CO12| + |CO13| + |CO14| := by
    linarith [habsN CG1, habs0 CG3, habs0 CG4, habs0 CG5, habs0 CO1, habs0 CO3, habs0 CO4,
        habs0 CO5, habs0 CO7, habs0 CO8, habs0 CO9, habs0 CO10, habs0 CO11, habs0 CO12,
        habs0 CO13, habs0 CO14]
  have hcG3 : CG3 ≤ |CG1| + |CG3| + |CG4| + |CG5| + |CO1| + |CO3| + |CO4| + |CO5| + |CO7| + |CO8| +
      |CO9| + |CO10| + |CO11| + |CO12| + |CO13| + |CO14| := by
    linarith [habsN CG3, habs0 CG1, habs0 CG4, habs0 CG5, habs0 CO1, habs0 CO3, habs0 CO4,
        habs0 CO5, habs0 CO7, habs0 CO8, habs0 CO9, habs0 CO10, habs0 CO11, habs0 CO12,
        habs0 CO13, habs0 CO14]
  have hcG4 : CG4 ≤ |CG1| + |CG3| + |CG4| + |CG5| + |CO1| + |CO3| + |CO4| + |CO5| + |CO7| + |CO8| +
      |CO9| + |CO10| + |CO11| + |CO12| + |CO13| + |CO14| := by
    linarith [habsN CG4, habs0 CG1, habs0 CG3, habs0 CG5, habs0 CO1, habs0 CO3, habs0 CO4,
        habs0 CO5, habs0 CO7, habs0 CO8, habs0 CO9, habs0 CO10, habs0 CO11, habs0 CO12,
        habs0 CO13, habs0 CO14]
  have hcG5 : CG5 ≤ |CG1| + |CG3| + |CG4| + |CG5| + |CO1| + |CO3| + |CO4| + |CO5| + |CO7| + |CO8| +
      |CO9| + |CO10| + |CO11| + |CO12| + |CO13| + |CO14| := by
    linarith [habsN CG5, habs0 CG1, habs0 CG3, habs0 CG4, habs0 CO1, habs0 CO3, habs0 CO4,
        habs0 CO5, habs0 CO7, habs0 CO8, habs0 CO9, habs0 CO10, habs0 CO11, habs0 CO12,
        habs0 CO13, habs0 CO14]
  have hcO1 : CO1 ≤ |CG1| + |CG3| + |CG4| + |CG5| + |CO1| + |CO3| + |CO4| + |CO5| + |CO7| + |CO8| +
      |CO9| + |CO10| + |CO11| + |CO12| + |CO13| + |CO14| := by
    linarith [habsN CO1, habs0 CG1, habs0 CG3, habs0 CG4, habs0 CG5, habs0 CO3, habs0 CO4,
        habs0 CO5, habs0 CO7, habs0 CO8, habs0 CO9, habs0 CO10, habs0 CO11, habs0 CO12,
        habs0 CO13, habs0 CO14]
  have hcO3 : CO3 ≤ |CG1| + |CG3| + |CG4| + |CG5| + |CO1| + |CO3| + |CO4| + |CO5| + |CO7| + |CO8| +
      |CO9| + |CO10| + |CO11| + |CO12| + |CO13| + |CO14| := by
    linarith [habsN CO3, habs0 CG1, habs0 CG3, habs0 CG4, habs0 CG5, habs0 CO1, habs0 CO4,
        habs0 CO5, habs0 CO7, habs0 CO8, habs0 CO9, habs0 CO10, habs0 CO11, habs0 CO12,
        habs0 CO13, habs0 CO14]
  have hcO4 : CO4 ≤ |CG1| + |CG3| + |CG4| + |CG5| + |CO1| + |CO3| + |CO4| + |CO5| + |CO7| + |CO8| +
      |CO9| + |CO10| + |CO11| + |CO12| + |CO13| + |CO14| := by
    linarith [habsN CO4, habs0 CG1, habs0 CG3, habs0 CG4, habs0 CG5, habs0 CO1, habs0 CO3,
        habs0 CO5, habs0 CO7, habs0 CO8, habs0 CO9, habs0 CO10, habs0 CO11, habs0 CO12,
        habs0 CO13, habs0 CO14]
  have hcO5 : CO5 ≤ |CG1| + |CG3| + |CG4| + |CG5| + |CO1| + |CO3| + |CO4| + |CO5| + |CO7| + |CO8| +
      |CO9| + |CO10| + |CO11| + |CO12| + |CO13| + |CO14| := by
    linarith [habsN CO5, habs0 CG1, habs0 CG3, habs0 CG4, habs0 CG5, habs0 CO1, habs0 CO3,
        habs0 CO4, habs0 CO7, habs0 CO8, habs0 CO9, habs0 CO10, habs0 CO11, habs0 CO12,
        habs0 CO13, habs0 CO14]
  have hcO7 : CO7 ≤ |CG1| + |CG3| + |CG4| + |CG5| + |CO1| + |CO3| + |CO4| + |CO5| + |CO7| + |CO8| +
      |CO9| + |CO10| + |CO11| + |CO12| + |CO13| + |CO14| := by
    linarith [habsN CO7, habs0 CG1, habs0 CG3, habs0 CG4, habs0 CG5, habs0 CO1, habs0 CO3,
        habs0 CO4, habs0 CO5, habs0 CO8, habs0 CO9, habs0 CO10, habs0 CO11, habs0 CO12,
        habs0 CO13, habs0 CO14]
  have hcO8 : CO8 ≤ |CG1| + |CG3| + |CG4| + |CG5| + |CO1| + |CO3| + |CO4| + |CO5| + |CO7| + |CO8| +
      |CO9| + |CO10| + |CO11| + |CO12| + |CO13| + |CO14| := by
    linarith [habsN CO8, habs0 CG1, habs0 CG3, habs0 CG4, habs0 CG5, habs0 CO1, habs0 CO3,
        habs0 CO4, habs0 CO5, habs0 CO7, habs0 CO9, habs0 CO10, habs0 CO11, habs0 CO12,
        habs0 CO13, habs0 CO14]
  have hcO9 : CO9 ≤ |CG1| + |CG3| + |CG4| + |CG5| + |CO1| + |CO3| + |CO4| + |CO5| + |CO7| + |CO8| +
      |CO9| + |CO10| + |CO11| + |CO12| + |CO13| + |CO14| := by
    linarith [habsN CO9, habs0 CG1, habs0 CG3, habs0 CG4, habs0 CG5, habs0 CO1, habs0 CO3,
        habs0 CO4, habs0 CO5, habs0 CO7, habs0 CO8, habs0 CO10, habs0 CO11, habs0 CO12,
        habs0 CO13, habs0 CO14]
  have hcO10 : CO10 ≤ |CG1| + |CG3| + |CG4| + |CG5| + |CO1| + |CO3| + |CO4| + |CO5| + |CO7| +
      |CO8| + |CO9| + |CO10| + |CO11| + |CO12| + |CO13| + |CO14| := by
    linarith [habsN CO10, habs0 CG1, habs0 CG3, habs0 CG4, habs0 CG5, habs0 CO1, habs0 CO3,
        habs0 CO4, habs0 CO5, habs0 CO7, habs0 CO8, habs0 CO9, habs0 CO11, habs0 CO12,
        habs0 CO13, habs0 CO14]
  have hcO11 : CO11 ≤ |CG1| + |CG3| + |CG4| + |CG5| + |CO1| + |CO3| + |CO4| + |CO5| + |CO7| +
      |CO8| + |CO9| + |CO10| + |CO11| + |CO12| + |CO13| + |CO14| := by
    linarith [habsN CO11, habs0 CG1, habs0 CG3, habs0 CG4, habs0 CG5, habs0 CO1, habs0 CO3,
        habs0 CO4, habs0 CO5, habs0 CO7, habs0 CO8, habs0 CO9, habs0 CO10, habs0 CO12,
        habs0 CO13, habs0 CO14]
  have hcO12 : CO12 ≤ |CG1| + |CG3| + |CG4| + |CG5| + |CO1| + |CO3| + |CO4| + |CO5| + |CO7| +
      |CO8| + |CO9| + |CO10| + |CO11| + |CO12| + |CO13| + |CO14| := by
    linarith [habsN CO12, habs0 CG1, habs0 CG3, habs0 CG4, habs0 CG5, habs0 CO1, habs0 CO3,
        habs0 CO4, habs0 CO5, habs0 CO7, habs0 CO8, habs0 CO9, habs0 CO10, habs0 CO11,
        habs0 CO13, habs0 CO14]
  have hcO13 : CO13 ≤ |CG1| + |CG3| + |CG4| + |CG5| + |CO1| + |CO3| + |CO4| + |CO5| + |CO7| +
      |CO8| + |CO9| + |CO10| + |CO11| + |CO12| + |CO13| + |CO14| := by
    linarith [habsN CO13, habs0 CG1, habs0 CG3, habs0 CG4, habs0 CG5, habs0 CO1, habs0 CO3,
        habs0 CO4, habs0 CO5, habs0 CO7, habs0 CO8, habs0 CO9, habs0 CO10, habs0 CO11,
        habs0 CO12, habs0 CO14]
  have hcO14 : CO14 ≤ |CG1| + |CG3| + |CG4| + |CG5| + |CO1| + |CO3| + |CO4| + |CO5| + |CO7| +
      |CO8| + |CO9| + |CO10| + |CO11| + |CO12| + |CO13| + |CO14| := by
    linarith [habsN CO14, habs0 CG1, habs0 CG3, habs0 CG4, habs0 CG5, habs0 CO1, habs0 CO3,
        habs0 CO4, habs0 CO5, habs0 CO7, habs0 CO8, habs0 CO9, habs0 CO10, habs0 CO11,
        habs0 CO12, habs0 CO13]
  have hNpos : 0 < p.N := p.N_pos
  have hlog : 1 ≤ Real.log p.N := hH.gauge.one_le_log_N
  have hσ : 0 ≤ B.sigma κ := by
    show 0 ≤ Layer.Background.sigma B.toBackground κ
    unfold Layer.Background.sigma; exact Real.sqrt_nonneg _
  have henv : 0 ≤ envScale p R j s := by
    unfold envScale
    have h0 := (hA s hs).1
    have : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
    exact mul_nonneg (mul_nonneg h0 this) (Real.rpow_nonneg hNpos.le _)
  have hν : 0 ≤ B.nu κ p.N := by
    show 0 ≤ Layer.Background.nu B.toBackground κ p.N
    unfold Layer.Background.nu; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  have rG1 := (hCG1 p hp hNG1 R K Nprev hH hA hjM hUp s hs).2
  have rG3 := (hCG3 p hp hNG3 R K Nprev hH hA hjM hUp s hs).2
  have rG4 := (hCG4 p hp hNG4 R K Nprev hH hA hjM hUp s hs).2
  have rG5 := (hCG5 p hp hNG5 R K Nprev hH hA hjM hUp s hs).2
  have rO1 := (hCO1 p hp hNO1 R K Nprev hH hA hjM hUp s hs).2
  have rO3 := (hCO3 p hp hNO3 R K Nprev hH hA hjM hUp s hs).2
  have rO4 := (hCO4 p hp hNO4 R K Nprev hH hA hjM hUp s hs).2
  have rO5 := (hCO5 p hp hNO5 R K Nprev hH hA hjM hUp s hs).2
  have rO7 := (hCO7 p hp hNO7 R K Nprev hH hA hjM hUp s hs).2
  have rO8 := (hCO8 p hp hNO8 R K Nprev hH hA hjM hUp s hs).2
  have rO9 := (hCO9 p hp hNO9 R K Nprev hH hA hjM hUp s hs).2
  have rO10 := (hCO10 p hp hNO10 R K Nprev hH hA hjM hUp s hs).2
  have rO11 := (hCO11 p hp hNO11 R K Nprev hH hA hjM hUp s hs).2
  have rO12 := (hCO12 p hp hNO12 R K Nprev hH hA hjM hUp s hs).2
  have rO13 := (hCO13 p hp hNO13 R K Nprev hH hA hUp s hs).2
  have rO14 := (hCO14 p hp hNO14 R K Nprev hH hA hjM hUp s hs).2
  have hTG : SourceTableGamma (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev j) j) p κ B R
      (|CG1| + |CG3| + |CG4| + |CG5| + |CO1| + |CO3| + |CO4| + |CO5| + |CO7| + |CO8| + |CO9| +
        |CO10| + |CO11| + |CO12| + |CO13| + |CO14|) j m s :=
    ⟨srcBound_of_rows_ring_s_unq_1_aux_monoG _ p B R _ _ j m s _ _ rG1 hcG1 hCbig hlog hσ henv,
      tables_ring_s_unq_1_aux_zeroG _ p B R _ j m s _ _ rfl,
      srcBound_of_rows_ring_s_unq_1_aux_monoG _ p B R _ _ j m s _ _ rG3 hcG3 hCbig hlog hσ henv,
      srcBound_of_rows_ring_s_unq_1_aux_monoG _ p B R _ _ j m s _ _ rG4 hcG4 hCbig hlog hσ henv,
      srcBound_of_rows_ring_s_unq_1_aux_monoG _ p B R _ _ j m s _ _ rG5 hcG5 hCbig hlog hσ henv,
      fun _ _ _ _ ↦ rfl,
      fun _ _ _ _ ↦ rfl⟩
  have hTO : SourceTableOmega (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j) p κ B R
      (|CG1| + |CG3| + |CG4| + |CG5| + |CO1| + |CO3| + |CO4| + |CO5| + |CO7| + |CO8| + |CO9| +
        |CO10| + |CO11| + |CO12| + |CO13| + |CO14|) j m s :=
    ⟨srcBound_of_rows_ring_s_unq_1_aux_monoO _ p B R _ _ j m s _ _ rO1 hcO1 hCbig hlog hσ henv hν,
      tables_ring_s_unq_1_aux_zeroO _ p B R _ j m s _ _ rfl,
      srcBound_of_rows_ring_s_unq_1_aux_monoO _ p B R _ _ j m s _ _ rO3 hcO3 hCbig hlog hσ henv hν,
      srcBound_of_rows_ring_s_unq_1_aux_monoO _ p B R _ _ j m s _ _ rO4 hcO4 hCbig hlog hσ henv hν,
      srcBound_of_rows_ring_s_unq_1_aux_monoO _ p B R _ _ j m s _ _ rO5 hcO5 hCbig hlog hσ henv hν,
      fun _ _ _ _ ↦ rfl,
      srcBound_of_rows_ring_s_unq_1_aux_monoO _ p B R _ _ j m s _ _ rO7 hcO7 hCbig hlog hσ henv hν,
      srcBound_of_rows_ring_s_unq_1_aux_monoO _ p B R _ _ j m s _ _ rO8 hcO8 hCbig hlog hσ henv hν,
      srcBound_of_rows_ring_s_unq_1_aux_monoO _ p B R _ _ j m s _ _ rO9 hcO9 hCbig hlog hσ henv hν,
      srcBound_of_rows_ring_s_unq_1_aux_monoO _ p B R _ _ j m s _ _ rO10 hcO10 hCbig
        hlog hσ henv hν,
      srcBound_of_rows_ring_s_unq_1_aux_monoO _ p B R _ _ j m s _ _ rO11 hcO11 hCbig
        hlog hσ henv hν,
      srcBound_of_rows_ring_s_unq_1_aux_monoO _ p B R _ _ j m s _ _ rO12 hcO12 hCbig
        hlog hσ henv hν,
      srcBound_of_rows_ring_s_unq_1_aux_monoO _ p B R _ _ j m s _ _ rO13 hcO13 hCbig
        hlog hσ henv hν,
      srcBound_of_rows_ring_s_unq_1_aux_monoO _ p B R _ _ j m s _ _ rO14 hcO14 hCbig
        hlog hσ henv hν,
      fun _ _ _ _ ↦ rfl,
      fun _ _ _ _ ↦ rfl⟩
  refine ⟨hTG, hTO, ?_⟩
  · have hcl := piece_bands_clean_ring_s_unq_2_aux_clean Pr p R Nprev j hj
    have hbd := piece_bands_ring Pr p R Nprev j hj
    exact srcBound_of_rows_ring_s_unq_1_aux_exh B R p.N (pieceFam Pr p R Nprev j) j
      (fun l hl q t ↦ (hcl l).1 hl q t) (fun l hl q t ↦ (hcl l).2.1 hl q t) hbd.2.2.2.2.1
        hbd.2.2.2.2.2.1

/-- The tables give the source bound: envelope bounds on the pieces up to `j` at order `m + 2 M + 3`
give `SrcBoundAt` for the recipe source `j` at order `m`. -/
private theorem tables_ring (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M →
      EnvBoundUpTo (pieces Pr p R Nprev) p κ B R C₀ j (m + 2 * p.M + 3) →
      ∀ s ∈ Icc B.tIn B.τ, SrcBoundAt (recipeH Pr p R Nprev) p κ B R C j m s := by
  obtain ⟨Nthr, hrows⟩ := tables_rows_ring g Pr β Cg
  refine ⟨Nthr, fun m j hj C₀ ↦ ?_⟩
  obtain ⟨C, hC⟩ := hrows m j hj C₀
  obtain ⟨C', hC'⟩ := srcBound_of_rows_ring Pr β Cg (max C 0)
  refine ⟨C', fun p hp hN κ B R K Nprev hH hA hjM hUp s hs ↦ ?_⟩
  obtain ⟨hTG, hTO, -⟩ := hC p hp hN R K Nprev hH hA hjM hUp s hs
  obtain ⟨_, hN1, hlog, hσ, henv, hν, hlam⟩ :=
    tables_ring_s_unq_1_aux_factors p R K Nprev Cg hH hA j m s hs
  have hβ0 : 0 < p.β := p.β_pos
  have hβ1 : p.β ≤ 1 / 80 := p.β_le
  have e1 : -(2 * p.β) ≤ -(3 * p.β / 2) := by linarith
  have e2 : -1 + 3 * p.β ≤ -(3 * p.β / 2) := by linarith
  have e3 : (-1 : ℝ) ≤ -(3 * p.β / 2) := by linarith
  have e4 : -1 + 2 * p.β ≤ -(3 * p.β / 2) := by linarith
  have e5 : -1 - 2 * p.β ≤ -(3 * p.β / 2) := by linarith
  have e6 : -1 + p.β ≤ -(3 * p.β / 2) := by linarith
  have hcC : C ≤ max C 0 := le_max_left _ _
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hΓ : ∀ r : RowGamma,
      RowHoldsGamma (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev j) j) p κ B R
      (max C 0) j m s r (-(3 * p.β / 2)) := by
    intro r
    cases r with
    | G1 => exact tables_ring_s_unq_1_aux_upG _ p B R _ _ j m s _ _ _ hTG.rowG1 hcC hC0 e1 hN1
             hlog hσ henv hlam
    | G2 => exact tables_ring_s_unq_1_aux_zeroG _ p B R _ j m s _ _ rfl
    | G3 => exact tables_ring_s_unq_1_aux_upG _ p B R _ _ j m s _ _ _ hTG.rowG3 hcC hC0 e1 hN1
             hlog hσ henv hlam
    | G4 => exact tables_ring_s_unq_1_aux_upG _ p B R _ _ j m s _ _ _ hTG.rowG4 hcC hC0 e1 hN1
             hlog hσ henv hlam
    | G5 => exact tables_ring_s_unq_1_aux_upG _ p B R _ _ j m s _ _ _ hTG.rowG5 hcC hC0 e2 hN1
             hlog hσ henv hlam
    | G6 => exact tables_ring_s_unq_1_aux_zeroG _ p B R _ j m s _ _ rfl
    | G7 => exact tables_ring_s_unq_1_aux_zeroG _ p B R _ j m s _ _ rfl
  have hΩ : ∀ r : RowOmega,
      RowHoldsOmega (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j) p κ B R
      (max C 0) j m s r (-(3 * p.β / 2)) := by
    intro r
    cases r with
    | O1 => exact tables_ring_s_unq_1_aux_upO _ p B R _ _ j m s _ _ _ hTO.rowO1 hcC hC0 e1 hN1 hlog
             hσ henv hlam hν
    | O3 => exact tables_ring_s_unq_1_aux_upO _ p B R _ _ j m s _ _ _ hTO.rowO3 hcC hC0 e3 hN1 hlog
             hσ henv hlam hν
    | O4 => exact tables_ring_s_unq_1_aux_upO _ p B R _ _ j m s _ _ _ hTO.rowO4 hcC hC0 e3 hN1 hlog
             hσ henv hlam hν
    | O5 => exact tables_ring_s_unq_1_aux_upO _ p B R _ _ j m s _ _ _ hTO.rowO5 hcC hC0 e1 hN1 hlog
             hσ henv hlam hν
    | O7 => exact tables_ring_s_unq_1_aux_upO _ p B R _ _ j m s _ _ _ hTO.rowO7 hcC hC0 e1 hN1 hlog
             hσ henv hlam hν
    | O8 => exact tables_ring_s_unq_1_aux_upO _ p B R _ _ j m s _ _ _ hTO.rowO8 hcC hC0 e1 hN1 hlog
             hσ henv hlam hν
    | O9 => exact tables_ring_s_unq_1_aux_upO _ p B R _ _ j m s _ _ _ hTO.rowO9 hcC hC0 e4 hN1 hlog
             hσ henv hlam hν
    | O10 => exact tables_ring_s_unq_1_aux_upO _ p B R _ _ j m s _ _ _ hTO.rowO10 hcC hC0 e3 hN1
              hlog hσ henv hlam hν
    | O11 => exact tables_ring_s_unq_1_aux_upO _ p B R _ _ j m s _ _ _ hTO.rowO11 hcC hC0 e5 hN1
              hlog hσ henv hlam hν
    | O12 => exact tables_ring_s_unq_1_aux_upO _ p B R _ _ j m s _ _ _ hTO.rowO12 hcC hC0 e2 hN1
              hlog hσ henv hlam hν
    | O13 => exact tables_ring_s_unq_1_aux_upO _ p B R _ _ j m s _ _ _ hTO.rowO13 hcC hC0 e6 hN1
              hlog hσ henv hlam hν
    | O14 => exact tables_ring_s_unq_1_aux_upO _ p B R _ _ j m s _ _ _ hTO.rowO14 hcC hC0 e6 hN1
              hlog hσ henv hlam hν
    | O2 => exact tables_ring_s_unq_1_aux_zeroO _ p B R _ j m s _ _ rfl
    | O6 => exact tables_ring_s_unq_1_aux_zeroO _ p B R _ j m s _ _ rfl
    | O15 => exact tables_ring_s_unq_1_aux_zeroO _ p B R _ j m s _ _ rfl
    | O16 => exact tables_ring_s_unq_1_aux_zeroO _ p B R _ j m s _ _ rfl
  exact hC' p hp hH.gauge.N_ge R K Nprev hH j m hj s hs (-(3 * p.β / 2)) henv hΓ hΩ

/-- The ring recipe as a `RingLayer`: its pieces, its sources `recipeH`, `γ = γ*` and the constants
`CR'` and `T`. -/
@[expose] def recipeLayer (Pr : Layer.Profiles) (p : Layer.LayerParams) {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (Nprev CR' T : ℝ) : RingLayer p :=
  { κ := κ, geom := g, B := B, R := R, Z := pieces Pr p R Nprev, H := recipeH Pr p R Nprev,
    γ := p.gammaStar, CR' := CR', T := T }

/-- A ring layer is a recipe layer when it is `recipeLayer` for some background, recipe and
constants satisfying the recipe hypotheses. -/
@[expose] def IsRecipeLayer (g : RingGeom) (Pr : Layer.Profiles) (Cg : ℝ) : ∀ p : Layer.LayerParams,
    RingLayer p → Prop :=
  fun p L ↦ ∃ (κ : ℝ) (B : NodeBackground g) (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const)
    (Nprev CR' T : ℝ), RecipeHyp p R K Nprev Cg ∧ L = recipeLayer Pr p R Nprev CR' T

/-- In a recipe layer each piece `j + 1 ≥ 2` is the Duhamel integral of the source `j`. -/
theorem recipeLayer_duh (Pr : Layer.Profiles) (p : Layer.LayerParams) {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (Nprev CR' T : ℝ) :
    ∀ j, 1 ≤ j → (recipeLayer Pr p R Nprev CR' T).Z (j + 1) =
      Layer.duhamel (recipeLayer Pr p R Nprev CR' T).R p.N
        ((recipeLayer Pr p R Nprev CR' T).H j) := by
  intro j hj
  exact recipe_duh Pr p R Nprev j hj

/-- The base of the iteration holds for recipe layers. -/
theorem baseHolds_of_seed (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    BaseHolds β Cg (IsRecipeLayer g Pr Cg) := by
  refine ⟨0, fun m ↦ ?_⟩
  obtain ⟨C, hC⟩ := base_ring Pr β Cg m
  refine ⟨C, fun p hpβ _ L hgood hI t ht ↦ ?_⟩
  obtain ⟨κ, B, R, K, Nprev, CR', T, hRH, rfl⟩ := hgood
  exact hC p hpβ R K Nprev hRH hI.amp t ht

/-- The source tables hold for recipe layers. -/
theorem tablesHold_of_rows (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    TablesHold β Cg (IsRecipeLayer g Pr Cg) := by
  obtain ⟨Nthr, hN⟩ := tables_ring g Pr β Cg
  refine ⟨Nthr, fun m j hj C₀ ↦ ?_⟩
  obtain ⟨C, hC⟩ := hN m j hj C₀
  refine ⟨C, fun p hpβ hNp L hgood hI hjM hEnv s hs ↦ ?_⟩
  obtain ⟨κ, B, R, K, Nprev, CR', T, hRH, rfl⟩ := hgood
  exact hC p hpβ hNp R K Nprev hRH hI.amp hjM hEnv s hs

end Layer
end Ring
end EulerBlowup
