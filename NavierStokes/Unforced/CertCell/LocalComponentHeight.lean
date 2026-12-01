/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.LocalFieldDefs2
public import NavierStokes.Unforced.FracCell.EnergyHeight
import PDE.Analysis.MeasureTheory.Integral

/-!
# The height energy of a mode on a cell is a quadratic form in the cell data

The height energy of a combination `∑ C_{ab} F_{ab}` of modes on a cell, with its weak derivative in
`z`, is defined by a projection and by suprema over polynomial test functions. By
`Breakdown.CertCell.LocalField.localComponentHeight`, for mode data `IsModeData m K B I F T u` it is
the value at `u` of `heightProjForm + heightInnerForm + heightOuterForm`, the inner form only if
`r₁ ≠ 0`. `NavierStokes.Unforced.CertCell.HarmonicEnergyValueClosed` uses it.

## Motivation

The height energy of a function `F` on a cell, with its weak derivative `dF` in `z`, is
defined by a weighted norm of the derivative of a projection and by suprema over polynomial
test functions. The cell form needs it as an explicit matrix applied to the vector of cell
data. The module proves that the three matrices of the library add up to this energy, the
proposition `LocalComponentHeightStatement`. It serves the energy value of a cell in the
cell calculus of the cell layer (question `unforced`).

## The idea

For mode data `(F, T, u)` and coefficients `C`, the combination `∑ C_{ab} F_{ab}` with
`∑ C_{ab} T_{ab2}` is again a weak pair in `z`. The data vector gives the coefficients of
the combination in the basis of the cell and its moments on the two height faces. The
energy has three parts. The projection part is computed from the coefficients. The inner
part, present when the cell does not touch the axis, and the outer part are suprema over
polynomials; each pairing with a test monomial is rewritten, by the weak pair identity, as
a combination of coefficients and face moments, and so as a row applied to `u`. The
lemmas on such suprema of the library for fractional dissipation then give the values.

## Main results

* **all** `Breakdown.CertCell.LocalField.localComponentHeight`: the proposition
  `LocalComponentHeightStatement`. For a valid cell box with valid bases, `1 ≤ q`,
  `q + 1 ≤ Q` and mode data `IsModeData m K B I F T u`: the value at `u` of
  `heightProjForm + heightInnerForm + heightOuterForm` (the inner form only if `r₁ ≠ 0`)
  equals `K.heightEnergy Q q (∑ C_{ab} F_{ab}) (∑ C_{ab} T_{ab2})`.
* **all** `Breakdown.CertCell.LocalField.Internal.heightLowRowValue`: the row `lowRow`
  applied to `u` is the coefficient of `∑ C_{ab} F_{ab}` in the basis.
* **all** `Breakdown.CertCell.LocalField.Internal.heightFaceCompValue`: the row
  `heightFaceComp` applied to `u` is the height face moment of the combination against a
  radial basis polynomial.

## Relations

The module uses the parts of the height energy from
`NavierStokes.Unforced.FracCell.EnergyHeight`. The statement and
`Breakdown.CertCell.LocalField.IsModeData` are defined in
`NavierStokes.Unforced.CertCell.LocalFieldDefs2`. The theorem is used in
`NavierStokes.Unforced.CertCell.HarmonicEnergyValueClosed`.

## What stays open

Nothing: the proposition is proved for all mode data.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CertCell

namespace LocalField

open SteadyCert CellCert CellCert.Assembly CellCert.CellAnalysis CellCert.CellFormula CellCert.CellEnergy

namespace Internal

open CellCert.CellEnergy.EnergyHeightInternal

variable {D : Type} [Fintype D] [DecidableEq D] {modes : Finset ℤ} {Q q : ℕ}

/-- For mode data `IsModeData m K B I F T u` on a valid cell box, the row `lowRow I n C j l` applied
to `u` is the coefficient `B.coef K (modeSum C (F n)) j l`. Here `modeSum C (F n)` is the
combination `∑ C_{ab} F_{ab}` of the entries of the mode `n`, and the coefficient is taken in the
basis of the cell. -/
theorem heightLowRowValue (K : CellBox) (B : CellBases) (I : LowIndex D modes Q q) (hK : IsCellBox K)
    (m : ℕ) (F : modes → Fin 3 → Fin 3 → ℝ × ℝ → ℂ) (T : modes → Fin 3 → Fin 3 → Fin 3 → ℝ × ℝ → ℂ)
    (u : D → ℂ) (hd : IsModeData m K B I F T u) (n : modes) (C : Fin 3 → Fin 3 → ℂ) (j l : Fin (Q + 1)) :
    CellCert.CellFormula.linForm (lowRow I n C j l) u = B.coef K (modeSum C (F n)) j l := by
  have h1 : CellCert.CellFormula.linForm (lowRow I n C j l) u = ∑ a, ∑ b, C a b * u (I.strainSlot n a b j l) := by
    simp only [CellCert.CellFormula.linForm, lowRow, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    simp [mul_ite, ite_mul]
  rw [h1]
  simp only [hd.strain]
  unfold CellBases.coef modeSum
  have hint : ∀ a b, IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * F n a b p *
      ((B.radialPoly j p.1 * B.heightPoly l p.2 : ℝ) : ℂ)) K.rect := by
    intro a b
    have h := (hd.height_weak n a b (fun r => K.lineWeight r * B.radialPoly j r) (B.heightPoly l)
      ((CellCert.CellAnalysis.lineWeight_cont K).mul (CellCert.CellAnalysis.radialPoly_continuous B j)) (CellCert.CellAnalysis.heightPoly_continuous B l)
      (side_lw K hK _ (CellCert.CellAnalysis.radialPoly_continuous B j))).1
    refine h.congr_fun (fun p _ => ?_) (measurableSet_Icc.prod measurableSet_Icc)
    push_cast; ring
  have e : (fun p : ℝ × ℝ => (K.lineWeight p.1 : ℂ) * (∑ a, ∑ b, C a b * F n a b p) *
      ((B.radialPoly j p.1 * B.heightPoly l p.2 : ℝ) : ℂ)) = fun p => ∑ a, ∑ b, C a b *
      ((K.lineWeight p.1 : ℂ) * F n a b p * ((B.radialPoly j p.1 * B.heightPoly l p.2 : ℝ) : ℂ)) := by
    funext p
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  rw [e, setIntegral_sum_sum_const_mul _ C _ hint]

/-- For mode data `IsModeData m K B I F T u` on a valid cell box, the row `heightFaceComp I n C e j`
applied to `u` is a height face moment of `∑ C_{ab} F_{ab}`. It is `heightFaceMoment K (modeSum C (F
n)) (modeSum C (fun a b => T n a b 2)) e (B.radialPoly j)`, the moment on the face `e` against the
radial basis polynomial `j`. -/
theorem heightFaceCompValue (K : CellBox) (B : CellBases) (I : LowIndex D modes Q q) (hK : IsCellBox K)
    (m : ℕ) (F : modes → Fin 3 → Fin 3 → ℝ × ℝ → ℂ) (T : modes → Fin 3 → Fin 3 → Fin 3 → ℝ × ℝ → ℂ)
    (u : D → ℂ) (hd : IsModeData m K B I F T u) (n : modes) (C : Fin 3 → Fin 3 → ℂ)
    (e : Fin 2) (j : Fin (q + 1)) :
    CellCert.CellFormula.linForm (heightFaceComp I n C e j) u =
      heightFaceMoment K (modeSum C (F n)) (modeSum C (fun a b => T n a b 2)) e (B.radialPoly j) := by
  have h1 : CellCert.CellFormula.linForm (heightFaceComp I n C e j) u = ∑ a, ∑ b, C a b * CellCert.CellFormula.linForm (I.heightFaceRow n e a b j) u := by
    simp only [CellCert.CellFormula.linForm, heightFaceComp, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun _ _ => by ring))
  rw [h1]
  simp only [hd.height_face]
  exact face_comb K hK C _ _ (fun a b => hd.height_weak n a b) e _ (CellCert.CellAnalysis.radialPoly_continuous B j)

end Internal

open Breakdown.CertCell.LocalField.Internal CellCert.CellEnergy.EnergyHeightInternal in
/-- For mode data, the three height forms of a cell at `u` add up to the height energy of
`∑ C_{ab} F_{ab}`. The forms are `heightProjForm`, `heightInnerForm` (only if `r₁ ≠ 0`) and
`heightOuterForm`, and the hypotheses are a valid cell box with valid bases, `1 ≤ q`, `q + 1 ≤ Q`
and `IsModeData m K B I F T u`. The proof shows by `pair_comb` that the combination with
`∑ C_{ab} T_{ab2}` is a height weak pair, reads its coefficients and face moments off `u` by
`heightLowRowValue` and `heightFaceCompValue`, and evaluates the projection part by `proj_value` and
the two suprema by `HeightParts.testSup_polyFn`. -/
theorem localComponentHeight : LocalComponentHeightStatement := by
  intro D _ _ modes Q q m K B I F T u hK hB hq1 hqQ hd n C
  have hpair : HeightWeakPair K (modeSum C (F n)) (modeSum C (fun a b => T n a b 2)) :=
    pair_comb K C _ _ (fun a b => hd.height_weak n a b)
  have hrow := heightLowRowValue K B I hK m F T u hd n C
  have hface := heightFaceCompValue K B I hK m F T u hd n C
  have hrect : ∀ p ∈ K.rect, K.r₁ ≤ p.1 ∧ K.refZ p.2 ^ 2 ≤ 1 := fun p hp =>
    ⟨hp.1.1, refZ_sq_le K hK hp.2⟩
  have h3 : quadFormValue (heightOuterForm K B I n C) u =
      K.testSupremum (fun p => p.1) (polyFn q Q)
        (fun p => (K.refZ p.2 : ℂ) * modeSum C (fun a b => T n a b 2) p) := by
    symm
    unfold heightOuterForm
    refine HeightParts.testSup_polyFn K hK (fun p => p.1) continuous_fst
      (fun p hp => le_trans hK.r_order.1 (hrect p hp).1)
      (fun p hp => lt_of_le_of_lt hK.r_order.1 hp.1.1) q Q _ _ u (fun i => ?_) (fun i => ?_)
    · have h := (hpair (fun r => r * r ^ (i.1 : ℕ)) (fun z => K.refZ z * z ^ (i.2 : ℕ)) (by fun_prop)
        ((CellCert.CellAnalysis.refZ_cont K).mul (continuous_pow _)) (Or.inr ⟨fun r => r ^ (i.1 : ℕ), by fun_prop, fun r => rfl⟩)).2.1
      refine h.congr_fun (fun p _ => ?_) (measurableSet_Icc.prod measurableSet_Icc)
      simp only [monomial]; push_cast; ring
    · exact HeightRows.outer_rows K B I hK hB hqQ n C _ _ hpair u hrow hface i
  have h2 : quadFormValue (if K.r₁ = 0 then 0 else heightInnerForm K B I n C) u =
      (if K.r₁ = 0 then 0 else
        K.testSupremum (fun p => (p.1 - K.r₁) * (1 - K.refZ p.2 ^ 2)) (polyFn (Q - 1) (Q - 1))
          (modeSum C (fun a b => T n a b 2))) := by
    split_ifs with h0
    · exact RadialForm.value_zero u
    · have hr : 0 < K.r₁ := lt_of_le_of_ne hK.r_order.1 (Ne.symm h0)
      obtain ⟨Q', rfl⟩ : ∃ Q', Q = Q' + 1 := ⟨Q - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      symm
      unfold heightInnerForm
      refine HeightParts.testSup_polyFn K hK (heightInnerWeight K) ?_ ?_ ?_ Q' Q' _ _ u (fun i => ?_) (fun i => ?_)
      · unfold heightInnerWeight; exact (continuous_fst.sub continuous_const).mul
          (continuous_const.sub (((CellCert.CellAnalysis.refZ_cont K).comp continuous_snd).pow 2))
      · intro p hp
        unfold heightInnerWeight
        exact mul_nonneg (by linarith [(hrect p hp).1]) (by linarith [(hrect p hp).2])
      · intro p hp
        unfold heightInnerWeight
        exact mul_pos (by linarith [hp.1.1]) (by linarith [refZ_sq_lt K hK hp.2])
      · have h := (hpair (fun r => (r - K.r₁) * r ^ (i.1 : ℕ)) (fun z => (1 - K.refZ z ^ 2) * z ^ (i.2 : ℕ))
          (by fun_prop) ((continuous_const.sub ((CellCert.CellAnalysis.refZ_cont K).pow 2)).mul (continuous_pow _))
          (Or.inl hr)).2.1
        refine h.congr_fun (fun p _ => ?_) (measurableSet_Icc.prod measurableSet_Icc)
        simp only [monomial, heightInnerWeight]; push_cast; ring
      · exact HeightRows.inner_rows K B I hK hB hr n C _ _ hpair u hrow i
  rw [CellCert.CellFormula.value_add, CellCert.CellFormula.value_add, proj_value K B I hK hB n C _ _ hpair u hrow, h2, h3]
  rfl

end LocalField

end CertCell

end Breakdown
