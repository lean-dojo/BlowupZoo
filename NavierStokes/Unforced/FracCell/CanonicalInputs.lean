/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StFormulaProof
public import NavierStokes.Unforced.FracCell.StEnergyProof
public import NavierStokes.Unforced.FracCell.CellDataDefsLemmas
public import NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellFormula
import PDE.Analysis.MeasureTheory.Integral

/-!
# The canonical inputs of the cell formula are valid

## Motivation

The exact formula of a cell computes a lower bound of the cell form from finitely many real
coordinates. It is stated for abstract inputs (`CellFormulaInputs`): a finite type of data, a
map from coordinates to data, the true data of a tuple, row values and a local form, with five
validity conditions (`IsFormulaInputs`). The inputs that are used are the canonical ones, built
from a layout of the cell, a parametrization of its data and a gauge shift of the pressure.
This module proves that they are valid. It serves the analogue with fractional dissipation
(question `unforced`).

## The idea

For the canonical inputs the data are the data of the layout `L`, the true data of a tuple `x`
are the shifted data `L.shiftedData g x`, and a vector of coordinates `w` is sent to
`P.param (L.realCoord (embedCoords L P w))`. The five conditions are checked one by one. The
map from coordinates to data is linear, because `P.param`, `L.realCoord` and `embedCoords` are.
The coordinates of the true data give back the true data, because the shifted data satisfy the
relations of the parametrization (`ShiftedParamStatement`). The low entries of the data are the
low coefficients of the field (`LowEntryStatement`), since the pressure shift vanishes on them.
The row values agree with the row formula of the layout (`LayoutRowValueStatement`), which does
not change under the pressure shift (`GaugeInvarianceStatement`). The local form at the true
data is at most the local cell form (`LocalFormBoundStatement`), because the shifted data
represent the field in the sense of the energy forms: the rows that enter do not see the
pressure data, and the strain moments on the faces are linear in the data
(`StrainFaceStatement`).

## Main results

* **all** `Breakdown.CellCert.CellFormula.canonicalInputsValid_of`: if the seven statements
  `LayoutRowValueStatement`, `GaugeInvarianceStatement`, `LocalFormBoundStatement`,
  `LowEntryStatement`, `ShiftedParamStatement`, `ShiftedRealReductionStatement` and
  `StrainFaceStatement` hold, then `CanonicalInputsValidStatement` holds: for `1 < α < 5/4`,
  form data, cell data, rows of the row shape, a pressure layout `L` with a cell
  parametrization `P`, a gauge shift `g`, and rows whose mode traces on the segments of the
  layout are polynomials in the span of the test functions of the segment, the inputs
  `canonicalInputs c K S B Cl R L P α g` satisfy `IsFormulaInputs`. The proof does not use
  `ShiftedRealReductionStatement`.
* **all** `Breakdown.CellCert.CellFormula.CanonicalInputs.Internal.represents_of`: given
  `StrainFaceStatement`, for a cell layout, a gauge shift and an admissible tuple `x`, the
  shifted data represent the field: `CellEnergy.Represents K B (layoutIndex L) c.order` holds
  for the three fields of `x` and `L.shiftedData g x`.
* **all** `Breakdown.CellCert.CellFormula.CanonicalInputs.Internal.lowEntry_agree_of`: given
  `LowEntryStatement`, the low entries of the shifted data are the low coefficients `lowCoef`.
* **general lemma** `Breakdown.CellCert.CellFormula.CanonicalInputs.Internal.coord_linear_of`: the
  map `w ↦ P.param (L.realCoord (embedCoords L P w))` is linear over `ℝ`.
* **general lemma** `Breakdown.CellCert.CellFormula.CanonicalInputs.Internal.data_represents_of`: if
  `P.param` fixes the shifted data, then the coordinates of the shifted data are sent back to
  the shifted data.
* **general lemma** `Breakdown.CellCert.CellFormula.CanonicalInputs.Internal.rowApply_shifted`: a
  row that vanishes on the pressure data has the same value on the shifted and on the true data.
* **general lemma** `Breakdown.CellCert.CellFormula.CanonicalInputs.Internal.coef_poly_zero`: the
  coefficient `B.coef K P j l` of a polynomial of degree at most `d` in each variable vanishes
  if `j > d` or `l > d`.

The other 22 public declarations are steps: linearity of the single maps, continuity of the
basis polynomials, and the vanishing of six kinds of rows on the pressure data.

## Relations

The statement `Breakdown.CellCert.CellFormula.CanonicalInputsValidStatement` and
`Breakdown.CellCert.CellFormula.IsFormulaInputs` are in
`NavierStokes.Unforced.FracCell.FormulaDefs`; `Breakdown.CellCert.CellFormula.canonicalInputs`
is in `NavierStokes.Unforced.FracCell.StatementDefs`. The module imports
`NavierStokes.Unforced.FracCell.StFormulaProof` and `NavierStokes.Unforced.FracCell.StEnergyProof`.
The theorem is used by `NavierStokes.Unforced.FracCell.CellAnalysisAssembly`.

The module uses the shared lemma `PDE.Analysis.setIntegral_Icc_pow_mul_orthonormal_eq_zero` of
`PDE.Analysis.MeasureTheory.Integral`.

## What stays open

The seven statements are hypotheses here; `NavierStokes.Unforced.FracCell.CellAnalysisAssembly`
supplies them. The validity is for a layout, a parametrization and a gauge shift that satisfy
`IsPressureLayout`, `IsCellParam` and `IsGaugeShift`, which are hypotheses.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellFormula

namespace CanonicalInputs.Internal

open SteadyCert Assembly CellAnalysis CellAnalysis.CellScalars

theorem coef_poly_zero (K : CellBox) (B : CellBases) (hB : IsCellBases K B) (d : ℕ) (P : ℝ × ℝ → ℂ)
    (hP : P ∈ polyFn d d) (j l : ℕ) (h : d < j ∨ d < l) : B.coef K P j l = 0 := by
  obtain ⟨c, hc⟩ := hP
  have hrad : ∀ a, a < j → ∫ r in Set.Icc K.r₁ K.r₂, K.lineWeight r * r ^ a * B.radialPoly j r = 0 :=
    setIntegral_Icc_pow_mul_orthonormal_eq_zero K.r₁ K.r₂ K.lineWeight (CellAnalysis.lineWeight_cont K) B.radialCoef
      (fun j => (hB.radial_leading j).ne') hB.radial_orthonormal j
  have hhei : ∀ a, a < l → ∫ z in Set.Icc K.z₁ K.z₂, z ^ a * B.heightPoly l z = 0 := by
    intro a ha
    have := setIntegral_Icc_pow_mul_orthonormal_eq_zero K.z₁ K.z₂ (fun _ => 1) continuous_const B.heightCoef
      (fun j => (hB.height_leading j).ne') (fun j j' => by
        have h := hB.height_orthonormal j j'
        simp only [CellBases.heightPoly] at h
        simpa only [one_mul] using h) l a ha
    simp only [one_mul] at this
    exact this
  have hpt : ∀ p : ℝ × ℝ, (K.lineWeight p.1 : ℂ) * P p * ((B.radialPoly j p.1 * B.heightPoly l p.2 : ℝ) : ℂ) =
      ∑ j' : Fin (d + 1), ∑ l' : Fin (d + 1), c j' l' *
        (((K.lineWeight p.1 * p.1 ^ (j' : ℕ) * B.radialPoly j p.1 : ℝ) : ℂ) *
          ((p.2 ^ (l' : ℕ) * B.heightPoly l p.2 : ℝ) : ℂ)) := by
    intro p
    rw [hc p]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j' _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l' _
    ring
  have hcomp : IsCompact K.rect := isCompact_Icc.prod isCompact_Icc
  have hw := CellAnalysis.lineWeight_cont K
  have hr := CellAnalysis.radialPoly_continuous B j
  have hh := CellAnalysis.heightPoly_continuous B l
  have hint : ∀ f : ℝ × ℝ → ℂ, Continuous f → Integrable f (volume.restrict K.rect) :=
    fun f hf => hf.continuousOn.integrableOn_compact hcomp
  unfold CellBases.coef
  simp_rw [hpt]
  rw [integral_finsetSum _ (fun j' _ => hint _ (by fun_prop))]
  apply Finset.sum_eq_zero
  intro j' _
  rw [integral_finsetSum _ (fun l' _ => hint _ (by fun_prop))]
  apply Finset.sum_eq_zero
  intro l' _
  rw [integral_const_mul]
  unfold CellBox.rect
  rw [Measure.volume_eq_prod, setIntegral_prod_mul
    (fun r : ℝ => ((K.lineWeight r * r ^ (j' : ℕ) * B.radialPoly j r : ℝ) : ℂ))
    (fun z : ℝ => ((z ^ (l' : ℕ) * B.heightPoly l z : ℝ) : ℂ))]
  rw [integral_complex_ofReal, integral_complex_ofReal]
  rcases h with h | h
  · rw [hrad j' (by omega)]
    simp
  · rw [hhei l' (by omega)]
    simp


theorem pressureShift_low (L : CellLayout) {k : ℕ} (g : GaugeShift k) (x : FieldTuple k)
    (i : ℤ × Fin 3 × Fin 4 × ℕ × ℕ) (d : L.Datum) (h : L.lowEntry i = some d) : L.pressureShift g x d = 0 := by
  unfold CellLayout.lowEntry at h
  split_ifs at h
  · obtain rfl := Option.some.inj h
    rfl
  · obtain rfl := Option.some.inj h
    rfl

theorem lowEntry_agree_of (hLow : LowEntryStatement) {k N : ℕ} (c : FracCellData k N) (K : CellBox)
    (S : CellScalars) (B : CellBases) (L : CellLayout) (hL : IsCellLayout c K S B L) (g : GaugeShift k)
    (x : FieldTuple k) (hx : IsAdmissible c x) (i : LowSupp S) :
    (L.lowEntry i.1).elim 0 (L.shiftedData g x) = lowCoef c K S B x i.1 := by
  cases h : L.lowEntry i.1 with
  | some d =>
    simp only [Option.elim]
    rw [CellLayout.shiftedData, pressureShift_low L g x i.1 d h, add_zero]
    exact hLow c K S B L hL x hx i.1 d h
  | none =>
    simp only [Option.elim]
    obtain ⟨⟨n, a, b, j, l⟩, hi⟩ := i
    simp only [lowSupport, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and] at hi
    obtain ⟨hn, hj, hl⟩ := hi
    have hn' : n ∈ L.modes := hL.modes_eq ▸ hn
    have hQ := hL.degCoef_eq
    have h1 := hL.degSide_pos
    have h2 := hL.degSide_le
    unfold CellLayout.lowEntry at h
    rw [dite_eq_left hn'] at h
    by_cases hb : b.val < 3
    · rw [dite_eq_left hb, dite_eq_left (by constructor <;> simp <;> omega)] at h
      exact absurd h (by simp)
    · rw [dite_eq_right hb] at h
      split_ifs at h with hjl
      simp only at hjl
      show _ = lowCoef c K S B x (n, a, b, j, l)
      unfold lowCoef
      rw [dite_eq_right hb]
      symm
      apply coef_poly_zero K B hL.bases_valid (S.degHigh - 1)
      · exact CellAnalysis.proj_mem K _ _ _
      · show S.degHigh - 1 < j ∨ S.degHigh - 1 < l
        omega

theorem param_congr {D : Type} [Fintype D] [DecidableEq D] (P : ParamData D) (u v : D → ℂ)
    (h : ∀ d, d ∉ P.solvedSet → u d = v d) : P.param u = P.param v := by
  have hf : P.freePart u = P.freePart v := by
    funext d
    unfold ParamData.freePart
    split_ifs with hd
    · rfl
    · exact h d hd
  unfold ParamData.param
  rw [hf]

theorem freePart_smul {D : Type} [Fintype D] [DecidableEq D] (P : ParamData D) (r : ℝ) (u : D → ℂ) :
    P.freePart (r • u) = r • P.freePart u := by
  funext d
  simp only [ParamData.freePart, Pi.smul_apply]
  split_ifs <;> simp

theorem param_smul {D : Type} [Fintype D] [DecidableEq D] (P : ParamData D) (r : ℝ) (u : D → ℂ) :
    P.param (r • u) = r • P.param u := by
  unfold ParamData.param
  rw [freePart_smul, Matrix.mulVec_smul, Matrix.mulVec_smul]
  simp only [Pi.smul_apply, smul_sub, Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Pi.single_smul']

theorem realCoord_add (L : CellLayout) (w w' : L.Datum × Fin 2 → ℝ) :
    L.realCoord (w + w') = L.realCoord w + L.realCoord w' := by
  funext d
  simp only [CellLayout.realCoord, Pi.add_apply]
  push_cast
  ring

theorem realCoord_smul (L : CellLayout) (r : ℝ) (w : L.Datum × Fin 2 → ℝ) :
    L.realCoord (r • w) = r • L.realCoord w := by
  funext d
  simp only [CellLayout.realCoord, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  push_cast
  ring

theorem embed_add (L : CellLayout) (P : ParamData L.Datum)
    (w w' : Fin (skeletonCoords L P).card ⊕ Fin (interiorCoords L P).card → ℝ) :
    embedCoords L P (w + w') = embedCoords L P w + embedCoords L P w' := by
  funext p
  simp only [embedCoords, Pi.add_apply]
  split_ifs <;> simp

theorem embed_smul (L : CellLayout) (P : ParamData L.Datum) (r : ℝ)
    (w : Fin (skeletonCoords L P).card ⊕ Fin (interiorCoords L P).card → ℝ) :
    embedCoords L P (r • w) = r • embedCoords L P w := by
  funext p
  simp only [embedCoords, Pi.smul_apply]
  split_ifs <;> simp

theorem coord_linear_of (L : CellLayout) (P : ParamData L.Datum) :
    IsLinearMap ℝ (fun w => P.param (L.realCoord (embedCoords L P w))) := by
  refine ⟨fun w w' => ?_, fun r w => ?_⟩
  · simp only [embed_add, realCoord_add, param_add]
  · simp only [embed_smul, realCoord_smul, param_smul]

theorem data_represents_of {k : ℕ} (L : CellLayout) (P : ParamData L.Datum) (g : GaugeShift k)
    (x : FieldTuple k) (hP : P.param (L.shiftedData g x) = L.shiftedData g x) :
    P.param (L.realCoord (embedCoords L P (Sum.elim
      (fun i => L.realPart (L.shiftedData g x) ((skeletonCoords L P).equivFin.symm i).1)
      (fun i => L.realPart (L.shiftedData g x) ((interiorCoords L P).equivFin.symm i).1)))) =
      L.shiftedData g x := by
  conv_rhs => rw [← hP]
  apply param_congr
  intro d hd
  have he : ∀ i : Fin 2, embedCoords L P (Sum.elim
      (fun i => L.realPart (L.shiftedData g x) ((skeletonCoords L P).equivFin.symm i).1)
      (fun i => L.realPart (L.shiftedData g x) ((interiorCoords L P).equivFin.symm i).1)) (d, i) =
      L.realPart (L.shiftedData g x) (d, i) := by
    intro i
    unfold embedCoords
    split_ifs with h1 h2
    · simp
    · simp
    · exfalso
      simp only [skeletonCoords, interiorCoords, ParamData.interiorSet, ParamData.freeSet,
        Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h2 ⟨hd, h1⟩
  simp only [CellLayout.realCoord]
  rw [he 0, he 1]
  simp only [CellLayout.realPart]
  simp

theorem rowApply_shifted (L : CellLayout) {k : ℕ} (g : GaugeShift k) (x : FieldTuple k) (r : L.Datum → ℂ)
    (hr : ∀ d, r (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl d))))) = 0) :
    linForm r (L.shiftedData g x) = linForm r (L.trueData x) := by
  have h0 : ∑ d, r d * L.pressureShift g x d = 0 := by
    apply Finset.sum_eq_zero
    intro d _
    rcases d with d | d | d | d | d | d | d | d
    · simp [CellLayout.pressureShift]
    · simp [CellLayout.pressureShift]
    · simp [CellLayout.pressureShift]
    · simp [CellLayout.pressureShift]
    · simp [hr]
    · simp [CellLayout.pressureShift]
    · simp [CellLayout.pressureShift]
    · simp [CellLayout.pressureShift]
  unfold linForm CellLayout.shiftedData
  simp only [mul_add, Finset.sum_add_distrib, h0, add_zero]

theorem sideRadialIndex_eq (e : Fin 2) : CellLayout.sideRadialIndex ⟨e.val, by omega⟩ = e := by
  unfold CellLayout.sideRadialIndex
  fin_cases e <;> simp

theorem sideHeightIndex_eq (e : Fin 2) : CellLayout.sideHeightIndex ⟨e.val + 2, by omega⟩ = e := by
  unfold CellLayout.sideHeightIndex
  fin_cases e <;> simp

theorem represents_of (hSF : StrainFaceStatement) {k N : ℕ} (c : FracCellData k N) (K : CellBox)
    (S : CellScalars) (B : CellBases) (L : CellLayout) (hL : IsCellLayout c K S B L) (g : GaugeShift k)
    (x : FieldTuple k) (hx : IsAdmissible c x) :
    CellEnergy.Represents K B (CellEnergy.layoutIndex L) c.order x.1 x.2.1 x.2.2.1 (L.shiftedData g x) := by
  have ho := hL.order_eq
  have hb := hL.box_eq
  have hbs := hL.bases_eq
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n a b j l
    show L.trueData x (CellDatum.lowStrain n a b j l) + L.pressureShift g x (CellDatum.lowStrain n a b j l) = _
    simp only [CellLayout.pressureShift, CellDatum.lowStrain, CellLayout.trueData, Sum.elim_inl, add_zero,
      CellLayout.gradModeOf]
    rw [ho, hb, hbs]
  · intro n a j l
    show L.trueData x (CellDatum.lowVelocity n a j l) + L.pressureShift g x (CellDatum.lowVelocity n a j l) = _
    simp only [CellLayout.pressureShift, CellDatum.lowVelocity, CellLayout.trueData, Sum.elim_inl,
      Sum.elim_inr, add_zero]
    unfold CellLayout.velMode
    rw [ho, hb, hbs]
  · intro n e a b l he
    show linForm (L.strainFaceRow n ⟨e.val, by omega⟩ a b l) (L.shiftedData g x) = _
    rw [rowApply_shifted L g x _ (strainFaceRow_pres L n _ a b l)]
    have hl : (l : ℕ) ≤ L.degSide := by have := l.isLt; omega
    have := hSF c K S B L hL x hx n ⟨e.val, by omega⟩ a b l hl (fun h => he (Fin.ext h))
    rw [linForm, ← this]
    simp only [CellLayout.strainFaceValue, CellLayout.gradModeOf, CellLayout.secondModeOf]
    rw [ite_eq_left (show e.val < 2 by omega), sideRadialIndex_eq, ho, hb, hbs]
    rfl
  · intro n e a b j
    show linForm (L.strainFaceRow n ⟨e.val + 2, by omega⟩ a b j) (L.shiftedData g x) = _
    rw [rowApply_shifted L g x _ (strainFaceRow_pres L n _ a b j)]
    have hl : (j : ℕ) ≤ L.degSide := by have := j.isLt; omega
    have := hSF c K S B L hL x hx n ⟨e.val + 2, by omega⟩ a b j hl (fun h => by simp at h)
    rw [linForm, ← this]
    simp only [CellLayout.strainFaceValue, CellLayout.gradModeOf, CellLayout.secondModeOf]
    rw [ite_eq_right (show ¬ (e.val + 2 < 2) by omega), sideHeightIndex_eq, ho, hb, hbs]
    rfl

end CanonicalInputs.Internal

open SteadyCert Assembly CellAnalysis CellAnalysis.CellScalars CanonicalInputs.Internal in
theorem canonicalInputsValid_of (hL : LayoutRowValueStatement) (hG : GaugeInvarianceStatement)
    (hLF : CellEnergy.LocalFormBoundStatement) (hLow : LowEntryStatement) (hSP : ShiftedParamStatement)
    (_hSR : ShiftedRealReductionStatement) (hSF : StrainFaceStatement) : CanonicalInputsValidStatement := by
  intro α hα₁ hα₂ k N slots c hc K S B Cl R hD hRS L P sel hPL hCP g hg htr hptr
  have hLay := hPL.layout
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact coord_linear_of L P
  · intro x hx
    exact data_represents_of L P g x (hSP c K S B L hLay P sel hCP g x hx)
  · intro x hx i
    exact lowEntry_agree_of hLow c K S B L hLay g x hx i
  · intro x hx a ha
    change lowRowValue c K S α x a = layoutRowValue c α L R a (L.shiftedData g x) x.2.2.2.1
    rw [hL α hα₁ hα₂ c hc K S B Cl R hD hRS L hPL htr hptr x hx a ha]
    exact (hG α hα₁ hα₂ c hc K S B Cl R hD hRS L hPL hptr g hg x hx a ha (L.trueData x) x.2.2.2.1).symm
  · intro x hx ζ
    exact hLF α c K B S Cl (CellEnergy.layoutIndex L) hLay.modes_eq hLay.degCoef_eq hLay.degSide_eq hD.box
      hD.bases hD.scalars hc hD.class_regular x.1 x.2.1 x.2.2.1 hx.1 (L.shiftedData g x)
      (represents_of hSF c K S B L hLay g x hx) x.2.2.2.1 ζ


end CellFormula

end CellCert

end Breakdown
