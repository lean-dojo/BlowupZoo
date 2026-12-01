/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyRowExpansionLowOrbit
public import NavierStokes.Unforced.CertCell.AssemblyStatements
public import NavierStokes.Unforced.CertCell.RowCouplingLow
public import NavierStokes.Unforced.CertCell.RowLowPartLift
public import NavierStokes.Unforced.CertCell.HarmonicProfiles
public import NavierStokes.Unforced.CertCell.CellRowFormula
public import NavierStokes.Unforced.FracCell.EnergyHeightProj
public import NavierStokes.Unforced.FracCell.ResolvedEnergyCore
public import NavierStokes.Unforced.FracCell.SharpYDensityRegular
import PDE.Analysis.MeasureTheory.AlmostEverywhere
import PDE.Analysis.Scalar.Sums

/-!
# The pairing of a resolved mode with a cross test: low part and tail

On a cell, each component of a resolved mode is its projection on polynomials plus a tail, and the
data of a layout contain the projection but not the tail.
`Breakdown.CertCell.Assembly.Internal.RowIdentity.resolved_model_pairing` splits the pairing of the
mode with a cross test: a linear function of these data plus an integral of the tail against the
tail of `r̂` times the test. `Breakdown.CertCell.Assembly.rowIdentity_entry` of
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLow` applies it to the model velocity and
vorticity.

## Motivation

In the row identity a resolved source mode is paired with a test built from the polynomial
model of the given profile. The cell state stores only the polynomial part of the mode. This
module splits the pairing into a linear function of the stored data and a term with the tail
of the mode. It serves the cell calculus of the chain from a cell system (question
`unforced`): the row identity of the row moment expansion.

## The idea

On the cell each component of the mode is its projection on polynomials plus the tail; the
projection has degree `degCoef` for the gradient components and `degCoef - 1` for the
velocity components, in the weight `lineWeight`. The pairing of the low part with the cross
test is the coupling row vector applied to the harmonic data of the layout (the statement on
the low coupling of a row). The tail is orthogonal to the polynomials. With
`r = lineWeight · r̂`, it pairs only with the tail of `r̂` times the cross test.

## Main results

* **all** `Breakdown.CertCell.Assembly.Internal.RowIdentity.resolved_model_pairing`: for a
  harmonic layout `L` of the mode `ι'` on a cell box, a periodic field of second order with a
  periodic pressure, velocity and vorticity `Wα`, `Ωα` that agree with continuous functions on
  the rectangle, and a polynomial test `φ`: the integral over the rectangle of
  `r ∑_j profile_j conj(crossTest Wα Ωα φ j)` equals
  `∑_d couplingRowVector L Wα Ωα φ d · harmonicData d` plus the integral of `lineWeight` times
  the tail of the profile against the tail of `r̂ · crossTest Wα Ωα φ`.

This is the only public declaration. The module has 8 private lemmas for the split of the
weight, the orthogonality of the tail and the low part.

## Relations

The module uses the low coupling of a row from `NavierStokes.Unforced.CertCell.RowCouplingLow`
and `NavierStokes.Unforced.CertCell.RowLowPartLift`, the harmonic profiles of
`NavierStokes.Unforced.CertCell.HarmonicProfiles`, and the projection of
`NavierStokes.Unforced.FracCell.EnergyHeightProj`.
`Breakdown.CertCell.Assembly.rowIdentity_entry` of
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLow` applies the theorem to the model
velocity and vorticity; the two terms become the coupling part of the row map and `tailRow`.

## What stays open

Nothing is assumed beyond the hypotheses of the statement: a harmonic layout, a periodic
field of second order and continuous model fields.
-/

open PDE.Analysis

@[expose] public section

open scoped ENNReal NNReal
open MeasureTheory Set

noncomputable section

namespace Breakdown.CertCell.Assembly.Internal.RowIdentity

open Breakdown Breakdown.CertCell CellCalculus CellCert CellCert.CellAnalysis CellCert.CellFormula

private theorem cross_pair (x : Fin 3 → Fin 3 → ℂ) (y W Ω φ : Fin 3 → ℂ) :
    ∑ j : Fin 12, pairVec x y j * (starRingEnd ℂ) (crossTest W Ω φ j)
      = ∑ i : Fin 3, (∑ j : Fin 3, ∑ l : Fin 3, (alternatingSymbol i j l : ℂ) *
          (curlComp x j * W l + Ω j * y l)) * (starRingEnd ℂ) (φ i) := by
  simp only [crossTest, pairVec, Fin.sum_univ_succ, Fin.sum_univ_zero, curlComp, alternatingSymbol, permSign]
  norm_num
  ring

private theorem pairVec_split (x x' : Fin 3 → Fin 3 → ℂ) (y y' : Fin 3 → ℂ) (j : Fin 12) :
    pairVec x y j = pairVec x' y' j + pairVec (fun a b => x a b - x' a b) (fun a => y a - y' a) j := by
  unfold pairVec
  split_ifs <;> ring

private theorem pairVec_int {S : Set (ℝ × ℝ)} (x : Fin 3 → Fin 3 → ℝ × ℝ → ℂ) (y : Fin 3 → ℝ × ℝ → ℂ)
    (hx : ∀ a b, IntegrableOn (x a b) S) (hy : ∀ a, IntegrableOn (y a) S) (j : Fin 12) :
    IntegrableOn (fun p => pairVec (fun a b => x a b p) (fun a => y a p) j) S := by
  by_cases h : j.val < 9
  · simp only [pairVec, dite_eq_left h]
    exact hx _ _
  · simp only [pairVec, dite_eq_right h]
    exact hy _

private theorem crossTest_cont (W Ω : ℝ × ℝ → Fin 3 → ℂ) (hW : ∀ a, Continuous fun p => W p a)
    (hΩ : ∀ a, Continuous fun p => Ω p a) (K : CellBox) (φ : Fin 3 → CellPoly) (j : Fin 12) :
    Continuous (fun p => crossTest (W p) (Ω p) (testValue K φ p) j) := by
  have hT := CellCalculus.Internal.RowForm.testValue_cont K φ
  have hT' : ∀ a, Continuous fun p => testValue K φ p a := fun a => continuous_pi_iff.1 hT a
  have hc := Complex.continuous_conj
  by_cases h : j.val < 9
  · simp only [crossTest, pairVec, dite_eq_left h]
    refine hc.comp ?_
    refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
    refine continuous_finsetSum _ fun j' _ => continuous_finsetSum _ fun l' _ => ?_
    exact (continuous_const.mul (hW j')).mul (hc.comp (hT' l'))
  · simp only [crossTest, pairVec, dite_eq_right h]
    refine hc.comp ?_
    refine continuous_finsetSum _ fun j' _ => continuous_finsetSum _ fun l' _ => ?_
    exact (continuous_const.mul (hc.comp (hT' j'))).mul (hΩ l')

private theorem weight_split (K : CellBox) (p : ℝ × ℝ) (hp : p.1 ≠ 0) :
    (p.1 : ℂ) = (K.lineWeight p.1 : ℂ) * ((CellScalars.rHat K p : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul]
  congr 1
  unfold CellScalars.rHat CellBox.lineWeight
  split_ifs
  · rw [mul_div_cancel₀ _ hp]
  · rw [div_one, one_mul]

private theorem orth_zero (K : CellBox) (B : CellBases) (hB : IsCellBases K B) (Q : ℕ) (F : ℝ × ℝ → ℂ)
    (hF : IntegrableOn F K.rect) (T : ℝ × ℝ → ℂ) (hT : T ∈ polyFn Q Q) :
    ∫ p in K.rect, (K.lineWeight p.1 : ℂ) * (F p - K.proj Q Q F p) * (starRingEnd ℂ) (T p) = 0 := by
  have hF' : ∀ t s : ℝ → ℝ, Continuous t → Continuous s →
      IntegrableOn (fun p => ((K.lineWeight p.1 * t p.1 * s p.2 : ℝ) : ℂ) * F p) K.rect := by
    intro t s ht hs
    have hl := CellCert.CellAnalysis.lineWeight_cont K
    have hg : Continuous (fun p : ℝ × ℝ => ((K.lineWeight p.1 * t p.1 * s p.2 : ℝ) : ℂ)) := by
      refine Complex.continuous_ofReal.comp ?_
      exact ((hl.comp continuous_fst).mul (ht.comp continuous_fst)).mul (hs.comp continuous_snd)
    exact hF.continuousOn_mul hg.continuousOn (CellCert.CellAnalysis.rect_compact K)
  have e := CellEnergy.HeightProj.proj_eq_basis K B hB Q F hF'
  have o := CellEnergy.HeightProj.proj_orth K B hB Q F hF' T hT
  unfold CellBox.pairOn CellBox.lineWeightFn at o
  rw [e]
  exact o


private theorem low_part (m : ℕ) (K : CellBox) (Bs : CellBases) (L : CellLayout) (ι' : ℤ × ℤ)
    (hL : IsHarmonicLayout m K Bs {ι'.1} L) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (Pg : ℝ → Space → Space)
    (hv : IsPeriodicSecondOrder v G H) (W Ω : ℝ × ℝ → Fin 3 → ℂ)
    (hWc : ∀ a, Continuous fun p => W p a) (hΩc : ∀ a, Continuous fun p => Ω p a) (φ : Fin 3 → CellPoly) :
    rowPairing K (lowCoupling K L.degCoef W Ω (fun a b p => gradAt m ι' G a b p) (fun a p => velAt m ι' v a p)) φ
      = ∑ d, couplingRowVector L W Ω φ d * harmonicData L (labelTime ι') v G H Pg d := by
  obtain ⟨c, S, hco, hres, hcl⟩ := hL
  have hmodes : L.modes = {ι'.1} := hcl.modes_eq.trans hres
  have hK := hcl.box_valid
  have hB := hcl.bases_valid
  have hQ : 1 ≤ L.degCoef := by
    have := hcl.degSide_pos
    have := hcl.degSide_le
    omega
  have hord : L.order = m := hcl.order_eq.trans hco
  have hmode : harmonicMode (labelTime ι') ι'.1 = ι' := CellCalculus.harmonicMode_label ι'
  have heven : Even (ι'.1 + labelTime ι') := ⟨ι'.2, by unfold labelTime; ring⟩
  obtain ⟨hcF, hsF, hae⟩ := harmonicLift_holds m v G H hv (labelTime ι')
  have hae' := hae ι'.1 heven
  rw [hmode] at hae'
  have hr := ae_restrict_of_ae (μ := (volume : Measure (ℝ × ℝ))) (s := K.rect) hae'
  have hIc := fun a => LocalField.localModeIntegrable m _ _ _ hcF K hK ι'.1 a
  have hIs := fun a => LocalField.localModeIntegrable m _ _ _ hsF K hK ι'.1 a
  have hS := fun a b => CellCalculus.Internal.RowCouplingLow.coef_lift K Bs (F := fun p => gradAt m ι' G a b p)
    ((hIc a).2 b) ((hIs a).2 b)
    (by filter_upwards [hr, CellCert.CellAnalysis.ae_rect_pos K hK] with p hp hp'
          using (hp hp').2.1 a b)
  have hV := fun a => CellCalculus.Internal.RowCouplingLow.coef_lift K Bs (F := fun p => velAt m ι' v a p)
    (Fc := fun p => modeVec m ι'.1 (harmonicCos (labelTime ι') v) p.1 p.2 a)
    (Fs := fun p => modeVec m ι'.1 (harmonicSin (labelTime ι') v) p.1 p.2 a) (hIc a).1 (hIs a).1
    (by filter_upwards [hr, CellCert.CellAnalysis.ae_rect_pos K hK] with p hp hp'
          using (hp hp').1 a)
  have hΩv : Continuous (fun p => Ω p) := continuous_pi hΩc
  obtain ⟨C, hC⟩ := (CellCert.CellAnalysis.rect_compact K).exists_bound_of_continuousOn
    hΩv.continuousOn
  have hb : ∃ C : ℝ, ∀ p ∈ K.rect, ∀ a, ‖Ω p a‖ ≤ C :=
    ⟨C, fun p hp a => (norm_le_pi_norm (Ω p) a).trans (hC p hp)⟩
  have hg : ∀ a, Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) * W p a) := fun a =>
    (Complex.continuous_ofReal.comp continuous_fst).mul (hWc a)
  rw [CellCalculus.Internal.RowCouplingLow.pairing_expand K hK Bs hB L.degCoef hQ _ _ (fun a b => (hS a b).2)
    (fun a => (hV a).2) W Ω (fun a p => (p.1 : ℂ) * W p a) hg (fun a p _ => rfl)
    (fun a => (hΩc a).aestronglyMeasurable) hb φ]
  obtain ⟨hbox, hbas⟩ := And.intro hcl.box_eq hcl.bases_eq
  subst hbox hbas hord
  simp only [Fintype.sum_sum_type, couplingRowVector, Sum.elim_inl, Sum.elim_inr, zero_mul,
    Finset.sum_const_zero, add_zero, Fintype.sum_prod_type, harmonicData, CellLayout.trueData,
    CellLayout.gradModeOf, cosTuple, sinTuple]
  congr 1
  · symm
    refine sum_subtype_eq_of_eq_singleton hmodes _ _ fun x hx => ?_
    rw [hx]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => ?_
    exact (mul_comm _ _).trans (congrArg (· * _) ((hS a b).1 j l))
  · symm
    refine sum_subtype_eq_of_eq_singleton hmodes _ _ fun x hx => ?_
    rw [hx]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    exact (mul_comm _ _).trans (congrArg (· * _) ((hV a).1 j l))

private theorem tail_split (K : CellBox) (B : CellBases) (hB : IsCellBases K B) (Q : ℕ)
    (s : Fin 3 → Fin 3 → ℝ × ℝ → ℂ) (u : Fin 3 → ℝ × ℝ → ℂ)
    (hs : ∀ a b, IntegrableOn (s a b) K.rect) (hu : ∀ a, IntegrableOn (u a) K.rect)
    (c : Fin 12 → ℝ × ℝ → ℂ) (hc : ∀ j, Continuous (c j)) (T : Fin 12 → ℝ × ℝ → ℂ)
    (hTc : ∀ j, Continuous (T j))
    (hT : ∀ j, T j ∈ polyFn (if j.val < 9 then Q else Q - 1) (if j.val < 9 then Q else Q - 1)) :
    (∫ p in K.rect, (p.1 : ℂ) * ∑ j : Fin 12, pairVec (fun a b => s a b p) (fun a => u a p) j
        * (starRingEnd ℂ) (c j p))
      = (∫ p in K.rect, (p.1 : ℂ) * ∑ j : Fin 12, pairVec (fun a b => K.proj Q Q (s a b) p)
            (fun a => K.proj (Q - 1) (Q - 1) (u a) p) j * (starRingEnd ℂ) (c j p))
        + ∫ p in K.rect, (K.lineWeight p.1 : ℂ) * ∑ j : Fin 12,
            pairVec (fun a b => s a b p - K.proj Q Q (s a b) p) (fun a => u a p - K.proj (Q - 1) (Q - 1) (u a) p) j
            * (starRingEnd ℂ) (((CellScalars.rHat K p : ℝ) : ℂ) * c j p - T j p) := by
  have hcomp := CellCert.CellAnalysis.rect_compact K
  have hmeas := CellCert.CellAnalysis.rect_meas K
  have hPs : ∀ a b, IntegrableOn (K.proj Q Q (s a b)) K.rect := fun a b =>
    (CellCert.CellAnalysis.proj_cont K Q Q (s a b)).continuousOn.integrableOn_compact hcomp
  have hPu : ∀ a, IntegrableOn (K.proj (Q - 1) (Q - 1) (u a)) K.rect := fun a =>
    (CellCert.CellAnalysis.proj_cont K (Q - 1) (Q - 1) (u a)).continuousOn.integrableOn_compact hcomp
  have hts : ∀ a b, IntegrableOn (fun p => s a b p - K.proj Q Q (s a b) p) K.rect := fun a b =>
    (hs a b).sub (hPs a b)
  have htu : ∀ a, IntegrableOn (fun p => u a p - K.proj (Q - 1) (Q - 1) (u a) p) K.rect := fun a =>
    (hu a).sub (hPu a)
  have hl := CellCert.CellAnalysis.lineWeight_cont K
  have hw : ∀ j, Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) * (starRingEnd ℂ) (c j p)) := fun j =>
    (Complex.continuous_ofReal.comp continuous_fst).mul (Complex.continuous_conj.comp (hc j))
  have iLow : IntegrableOn (fun p => ∑ j : Fin 12, pairVec (fun a b => K.proj Q Q (s a b) p)
      (fun a => K.proj (Q - 1) (Q - 1) (u a) p) j * ((p.1 : ℂ) * (starRingEnd ℂ) (c j p))) K.rect :=
    integrable_finsetSum _ fun j _ =>
      (pairVec_int (fun a b => K.proj Q Q (s a b)) (fun a => K.proj (Q - 1) (Q - 1) (u a)) hPs hPu j).mul_continuousOn
        (hw j).continuousOn hcomp
  have iTail : IntegrableOn (fun p => ∑ j : Fin 12, pairVec (fun a b => s a b p - K.proj Q Q (s a b) p)
      (fun a => u a p - K.proj (Q - 1) (Q - 1) (u a) p) j * ((p.1 : ℂ) * (starRingEnd ℂ) (c j p))) K.rect :=
    integrable_finsetSum _ fun j _ =>
      (pairVec_int (fun a b p => s a b p - K.proj Q Q (s a b) p) (fun a p => u a p - K.proj (Q - 1) (Q - 1) (u a) p)
        hts htu j).mul_continuousOn (hw j).continuousOn hcomp
  have iOrth : ∀ j : Fin 12, IntegrableOn (fun p => (K.lineWeight p.1 : ℂ)
      * pairVec (fun a b => s a b p - K.proj Q Q (s a b) p) (fun a => u a p - K.proj (Q - 1) (Q - 1) (u a) p) j
      * (starRingEnd ℂ) (T j p)) K.rect := by
    intro j
    have hg : Continuous (fun p : ℝ × ℝ => (K.lineWeight p.1 : ℂ) * (starRingEnd ℂ) (T j p)) :=
      (Complex.continuous_ofReal.comp (hl.comp continuous_fst)).mul (Complex.continuous_conj.comp (hTc j))
    refine ((pairVec_int (fun a b p => s a b p - K.proj Q Q (s a b) p)
      (fun a p => u a p - K.proj (Q - 1) (Q - 1) (u a) p) hts htu j).mul_continuousOn
        hg.continuousOn hcomp).congr_fun (fun p _ => ?_) hmeas
    dsimp only
    ring
  have hzero : ∀ j : Fin 12, ∫ p in K.rect, (K.lineWeight p.1 : ℂ)
      * pairVec (fun a b => s a b p - K.proj Q Q (s a b) p) (fun a => u a p - K.proj (Q - 1) (Q - 1) (u a) p) j
      * (starRingEnd ℂ) (T j p) = 0 := by
    intro j
    have hTj := hT j
    by_cases h : j.val < 9
    · rw [ite_eq_left h] at hTj
      simp only [pairVec, dite_eq_left h]
      exact orth_zero K B hB Q _ (hs _ _) _ hTj
    · rw [ite_eq_right h] at hTj
      simp only [pairVec, dite_eq_right h]
      exact orth_zero K B hB (Q - 1) _ (hu _) _ hTj
  have e1 : (fun p : ℝ × ℝ => (p.1 : ℂ) * ∑ j : Fin 12, pairVec (fun a b => s a b p) (fun a => u a p) j
        * (starRingEnd ℂ) (c j p))
      = fun p => (∑ j : Fin 12, pairVec (fun a b => K.proj Q Q (s a b) p)
          (fun a => K.proj (Q - 1) (Q - 1) (u a) p) j * ((p.1 : ℂ) * (starRingEnd ℂ) (c j p)))
        + ∑ j : Fin 12, pairVec (fun a b => s a b p - K.proj Q Q (s a b) p)
          (fun a => u a p - K.proj (Q - 1) (Q - 1) (u a) p) j * ((p.1 : ℂ) * (starRingEnd ℂ) (c j p)) := by
    funext p
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pairVec_split _ (fun a b => K.proj Q Q (s a b) p) _ (fun a => K.proj (Q - 1) (Q - 1) (u a) p) j]
    ring
  have e2 : (fun p : ℝ × ℝ => (p.1 : ℂ) * ∑ j : Fin 12, pairVec (fun a b => K.proj Q Q (s a b) p)
        (fun a => K.proj (Q - 1) (Q - 1) (u a) p) j * (starRingEnd ℂ) (c j p))
      = fun p => ∑ j : Fin 12, pairVec (fun a b => K.proj Q Q (s a b) p)
          (fun a => K.proj (Q - 1) (Q - 1) (u a) p) j * ((p.1 : ℂ) * (starRingEnd ℂ) (c j p)) := by
    funext p
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have e3 : (fun p : ℝ × ℝ => (K.lineWeight p.1 : ℂ) * ∑ j : Fin 12,
            pairVec (fun a b => s a b p - K.proj Q Q (s a b) p) (fun a => u a p - K.proj (Q - 1) (Q - 1) (u a) p) j
            * (starRingEnd ℂ) (((CellScalars.rHat K p : ℝ) : ℂ) * c j p - T j p))
      =ᵐ[volume.restrict K.rect] fun p => (∑ j : Fin 12, pairVec (fun a b => s a b p - K.proj Q Q (s a b) p)
          (fun a => u a p - K.proj (Q - 1) (Q - 1) (u a) p) j * ((p.1 : ℂ) * (starRingEnd ℂ) (c j p)))
        - ∑ j : Fin 12, (K.lineWeight p.1 : ℂ)
          * pairVec (fun a b => s a b p - K.proj Q Q (s a b) p) (fun a => u a p - K.proj (Q - 1) (Q - 1) (u a) p) j
          * (starRingEnd ℂ) (T j p) := by
    filter_upwards [ae_restrict_of_ae ae_fst_ne_zero] with p hp
    rw [weight_split K p hp, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_sub, map_mul, Complex.conj_ofReal]
    ring
  rw [e1, e2, integral_add iLow iTail, integral_congr_ae e3,
    integral_sub iTail (integrable_finsetSum _ fun j _ => iOrth j), integral_finsetSum _ fun j _ => iOrth j,
    Finset.sum_eq_zero fun j _ => hzero j, sub_zero]


/-- The pairing of a resolved mode with a cross test splits into a stored part and a tail term. For
a harmonic layout `L` of `ι'`, a periodic field of second order and model fields `Wα`, `Ωα` that
agree on the rectangle with continuous functions, it equals `∑ d, couplingRowVector L Wα Ωα φ d *
harmonicData L (labelTime ι') v G H Pg d` plus the integral of `lineWeight` times the tail of the
mode against the tail of `r̂ · crossTest Wα Ωα φ`. The proof splits off the tails with `tail_split`,
by orthogonality to polynomials, and identifies the low part with the coupling row in `low_part`. -/
theorem resolved_model_pairing (m : ℕ) (K : CellBox) (Bs : CellBases) (L : CellLayout) (ι' : ℤ × ℤ)
    (hL : IsHarmonicLayout m K Bs {ι'.1} L) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (Pg : ℝ → Space → Space)
    (hv : IsPeriodicSecondOrder v G H) (_hp : IsPeriodicPressure Pg) (_hax : K.IsAxis → ι'.1 = 0)
    (Wα Ωα : ℝ × ℝ → Fin 3 → ℂ)
    (hW : ∃ W' : ℝ × ℝ → Fin 3 → ℂ, (∀ a, Continuous fun p => W' p a) ∧ ∀ p ∈ K.rect, Wα p = W' p)
    (hΩ : ∃ Ω' : ℝ × ℝ → Fin 3 → ℂ, (∀ a, Continuous fun p => Ω' p a) ∧ ∀ p ∈ K.rect, Ωα p = Ω' p)
    (φ : Fin 3 → CellPoly) :
    (∫ p in K.rect, (p.1 : ℂ) * ∑ j : Fin 12, pairVec (gradArray m ι' G p) (velArray m ι' v p) j
        * (starRingEnd ℂ) (crossTest (Wα p) (Ωα p) (testValue K φ p) j))
      = ∑ d, couplingRowVector L Wα Ωα φ d * harmonicData L (labelTime ι') v G H Pg d
        + ∫ p in K.rect, (K.lineWeight p.1 : ℂ) * ∑ j : Fin 12,
            pairVec (fun a b => gradAt m ι' G a b p - K.proj L.degCoef L.degCoef (fun p' => gradAt m ι' G a b p') p)
              (fun a => velAt m ι' v a p - K.proj (L.degCoef - 1) (L.degCoef - 1) (fun p' => velAt m ι' v a p') p) j
            * (starRingEnd ℂ) (((CellScalars.rHat K p : ℝ) : ℂ) * crossTest (Wα p) (Ωα p) (testValue K φ p) j
                - K.proj (if j.val < 9 then L.degCoef else L.degCoef - 1)
                    (if j.val < 9 then L.degCoef else L.degCoef - 1)
                    (fun p' => ((CellScalars.rHat K p' : ℝ) : ℂ) * crossTest (Wα p') (Ωα p') (testValue K φ p') j) p) := by
  have hL' := hL
  obtain ⟨c, S, -, -, hcl⟩ := hL'
  have hK := hcl.box_valid
  have hB := hcl.bases_valid
  obtain ⟨W', hW'c, hW'e⟩ := hW
  obtain ⟨Ω', hΩ'c, hΩ'e⟩ := hΩ
  have hmeas := CellCert.CellAnalysis.rect_meas K
  have hsI : ∀ a b, IntegrableOn (fun p => gradAt m ι' G a b p) K.rect := fun a b =>
    RowLow.Internal.gradAt_int harmonicLift_holds hv m ι' hK a b
  have huI : ∀ a, IntegrableOn (fun p => velAt m ι' v a p) K.rect := fun a =>
    RowLow.Internal.velAt_int harmonicLift_holds hv m ι' hK a
  have hlow := low_part m K Bs L ι' hL v G H Pg hv W' Ω' hW'c hΩ'c φ
  have hcore := tail_split K Bs hB L.degCoef (fun a b p => gradAt m ι' G a b p) (fun a p => velAt m ι' v a p) hsI huI
    (fun j p => crossTest (W' p) (Ω' p) (testValue K φ p) j) (fun j => crossTest_cont W' Ω' hW'c hΩ'c K φ j)
    (fun j => K.proj (if j.val < 9 then L.degCoef else L.degCoef - 1) (if j.val < 9 then L.degCoef else L.degCoef - 1)
      (fun p' => ((CellScalars.rHat K p' : ℝ) : ℂ) * crossTest (Wα p') (Ωα p') (testValue K φ p') j))
    (fun j => CellCert.CellAnalysis.proj_cont K _ _ _)
    (fun j => CellCert.CellAnalysis.proj_mem K _ _ _)
  have hrow : couplingRowVector L Wα Ωα φ = couplingRowVector L W' Ω' φ := by
    have hbox := hcl.box_eq
    funext d
    rcases d with i | i | i
    · simp only [couplingRowVector, Sum.elim_inl]
      unfold couplingStrainRow
      rw [hbox]
      refine setIntegral_congr_fun hmeas fun p hp => ?_
      simp only [hW'e p hp]
    · simp only [couplingRowVector, Sum.elim_inr, Sum.elim_inl]
      unfold couplingVelocityRow
      rw [hbox]
      refine setIntegral_congr_fun hmeas fun p hp => ?_
      simp only [hΩ'e p hp]
    -- not `rfl`: the kernel would first compare the two rows that hold `Wα`, `Ωα` and `W'`, `Ω'`, which
    -- are not equal, and unfold the integrals in them
    · simp only [couplingRowVector, Sum.elim_inr]
  have hLHS : (∫ p in K.rect, (p.1 : ℂ) * ∑ j : Fin 12, pairVec (gradArray m ι' G p) (velArray m ι' v p) j
        * (starRingEnd ℂ) (crossTest (Wα p) (Ωα p) (testValue K φ p) j))
      = ∫ p in K.rect, (p.1 : ℂ) * ∑ j : Fin 12, pairVec (gradArray m ι' G p) (velArray m ι' v p) j
        * (starRingEnd ℂ) (crossTest (W' p) (Ω' p) (testValue K φ p) j) :=
    setIntegral_congr_fun hmeas fun p hp => by simp only [hW'e p hp, hΩ'e p hp]
  have hTail : (∫ p in K.rect, (K.lineWeight p.1 : ℂ) * ∑ j : Fin 12,
            pairVec (fun a b => gradAt m ι' G a b p - K.proj L.degCoef L.degCoef (fun p' => gradAt m ι' G a b p') p)
              (fun a => velAt m ι' v a p - K.proj (L.degCoef - 1) (L.degCoef - 1) (fun p' => velAt m ι' v a p') p) j
            * (starRingEnd ℂ) (((CellScalars.rHat K p : ℝ) : ℂ) * crossTest (Wα p) (Ωα p) (testValue K φ p) j
                - K.proj (if j.val < 9 then L.degCoef else L.degCoef - 1)
                    (if j.val < 9 then L.degCoef else L.degCoef - 1)
                    (fun p' => ((CellScalars.rHat K p' : ℝ) : ℂ) * crossTest (Wα p') (Ωα p') (testValue K φ p') j) p))
      = ∫ p in K.rect, (K.lineWeight p.1 : ℂ) * ∑ j : Fin 12,
            pairVec (fun a b => gradAt m ι' G a b p - K.proj L.degCoef L.degCoef (fun p' => gradAt m ι' G a b p') p)
              (fun a => velAt m ι' v a p - K.proj (L.degCoef - 1) (L.degCoef - 1) (fun p' => velAt m ι' v a p') p) j
            * (starRingEnd ℂ) (((CellScalars.rHat K p : ℝ) : ℂ) * crossTest (W' p) (Ω' p) (testValue K φ p) j
                - K.proj (if j.val < 9 then L.degCoef else L.degCoef - 1)
                    (if j.val < 9 then L.degCoef else L.degCoef - 1)
                    (fun p' => ((CellScalars.rHat K p' : ℝ) : ℂ) * crossTest (Wα p') (Ωα p') (testValue K φ p') j) p) :=
    setIntegral_congr_fun hmeas fun p hp => by rw [hW'e p hp, hΩ'e p hp]
  have hlowint : (∫ p in K.rect, (p.1 : ℂ) * ∑ j : Fin 12, pairVec (fun a b => K.proj L.degCoef L.degCoef
          (fun p' => gradAt m ι' G a b p') p)
        (fun a => K.proj (L.degCoef - 1) (L.degCoef - 1) (fun p' => velAt m ι' v a p') p) j
        * (starRingEnd ℂ) (crossTest (W' p) (Ω' p) (testValue K φ p) j))
      = rowPairing K (lowCoupling K L.degCoef W' Ω' (fun a b p => gradAt m ι' G a b p)
          (fun a p => velAt m ι' v a p)) φ := by
    unfold rowPairing
    congr 1
    funext p
    rw [cross_pair]
    rfl
  rw [hrow, hTail]
  refine hLHS.trans (hcore.trans ?_)
  congr 1
  exact hlowint.trans hlow

end Breakdown.CertCell.Assembly.Internal.RowIdentity
