/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.LocalFieldDefs2
import PDE.Analysis.MeasureTheory.Integral
import PDE.Analysis.Scalar.Discrete

/-!
# The data of a complex combination of two local fields are mode data

A harmonic in time of a real periodic field is a cosine part plus `i` times a sine part, each a real
field with its own true data `u₁`, `u₂` in a cell.
`Breakdown.CertCell.LocalField.localModeDataPair_of` shows that `u₁ + i u₂` is mode data for
`gradMode m n G₁ a b + i gradMode m n G₂ a b`, given three statements about one local field. The
three are `LocalRadialTraceStatement`, `LocalHeightModeWeakStatement` and
`LocalAngularFrameStatement`, and `NavierStokes.Unforced.CertCell.HarmonicEnergyValueClosed` applies
the theorem to their proofs.

## Motivation

A harmonic in time of a real periodic field is a complex function: a cosine part plus `i`
times a sine part. Each part is a real field with its own true data in a cell. Do the data
`u₁ + i u₂` describe the complex function `F₁ + i F₂` in the sense that the energy identities
of the cell need? This module proves it. It serves the cell calculus of the cell layer
(question `unforced`).

## The idea

Every clause of `IsModeData` is linear over the complex numbers in the pair (function, data).
The coefficients `B.coef K F j l` are integrals of `F`, so they are additive once the two
functions are integrable. The face moments are integrals over the cell of `F` and of its
derivative, so they are additive too. A radial trace pair and a height weak pair stay such
pairs under `F₁ + i F₂`. The angular identity is linear. The inputs for the two real fields
are the radial trace statement, the weak derivative in height and the angular frame identity
for a local field of second order.

## Main results

* **all** `Breakdown.CertCell.LocalField.localModeDataPair_of`: the proposition
  `LocalModeDataPairStatement` follows from `LocalRadialTraceStatement`,
  `LocalHeightModeWeakStatement` and `LocalAngularFrameStatement`. If `u₁`, `u₂` represent two
  local fields of second order on a cell box with valid bases, then `u₁ + i u₂` is mode data
  for `gradMode m n G₁ a b + i gradMode m n G₂ a b` and
  `modeThird m n H₁ a b c + i modeThird m n H₂ a b c`.
* **general lemma** `Breakdown.CertCell.LocalField.Internal.radialTracePair_pair` and
  `Breakdown.CertCell.LocalField.Internal.heightWeakPair_pair`: if `(F₁, dF₁)` and `(F₂, dF₂)`
  are radial trace pairs, or height weak pairs, on a box, so is `(F₁ + i F₂, dF₁ + i dF₂)`.
* **general lemma** `Breakdown.CertCell.LocalField.Internal.radialFaceMoment_pair` and
  `Breakdown.CertCell.LocalField.Internal.heightFaceMoment_pair`: the face moments of
  `F₁ + i F₂` are the moments of `F₁` plus `i` times the moments of `F₂`.
* **general lemma** `Breakdown.CertCell.LocalField.Internal.coef_pair`: the same for the
  coefficients `B.coef K` of two functions that are integrable on the rectangle.
* **general lemma** `Breakdown.CertCell.LocalField.Internal.row_pair`: `rowApply` is additive in
  this sense.

There are 11 further lemmas on compactness and measurability of the rectangle, continuity of
the basis polynomials and integrability of the integrands.

## Relations

The module imports only `NavierStokes.Unforced.CertCell.LocalFieldDefs2`, which defines
`Breakdown.CertCell.LocalField.IsModeData`, `Breakdown.CertCell.LocalField.RadialTracePair`
and the statement. `NavierStokes.Unforced.CertCell.HarmonicEnergyValueClosed` applies the
theorem to `Breakdown.CertCell.LocalField.localRadialTrace`,
`Breakdown.CertCell.LocalField.localHeightModeWeak` and the angular frame identity.

## What stays open

The theorem is an implication from three statements about one local field. They are proved
in other modules of the folder and supplied where the theorem is used.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff
open MeasureTheory Matrix Set

noncomputable section

namespace Breakdown

namespace CertCell

namespace LocalField

open SteadyCert CellCert CellCert.Assembly CellCert.CellAnalysis CellCert.CellFormula CellCert.CellEnergy

namespace Internal

theorem integrableOn_continuous_mul {K : CellBox} {g f : ℝ × ℝ → ℂ} (hg : Continuous g)
    (hf : IntegrableOn f K.rect) : IntegrableOn (fun p => g p * f p) K.rect :=
  IntegrableOn.continuousOn_mul hg.continuousOn hf (CellCert.CellAnalysis.rect_compact K)

/-- The coefficients `B.coef K` respect the combination `F₁ + i F₂` of two functions that are
integrable on `K.rect`. That is, `B.coef K (fun p => F₁ p + Complex.I * F₂ p) j l = B.coef K F₁ j l
+ Complex.I * B.coef K F₂ j l`. -/
theorem coef_pair (B : CellBases) (K : CellBox) {F₁ F₂ : ℝ × ℝ → ℂ} (h₁ : IntegrableOn F₁ K.rect)
    (h₂ : IntegrableOn F₂ K.rect) (j l : ℕ) :
    B.coef K (fun p => F₁ p + Complex.I * F₂ p) j l = B.coef K F₁ j l + Complex.I * B.coef K F₂ j l := by
  have hb : Continuous (fun p : ℝ × ℝ => ((B.radialPoly j p.1 * B.heightPoly l p.2 : ℝ) : ℂ)) := by
    have := CellCert.CellAnalysis.radialPoly_continuous B j
    have := CellCert.CellAnalysis.heightPoly_continuous B l
    fun_prop
  have i₁ := (integrableOn_continuous_mul (CellCert.CellAnalysis.weight_cont K) h₁).mul_continuousOn hb.continuousOn
    (CellCert.CellAnalysis.rect_compact K)
  have i₂ := (integrableOn_continuous_mul (CellCert.CellAnalysis.weight_cont K) h₂).mul_continuousOn hb.continuousOn
    (CellCert.CellAnalysis.rect_compact K)
  unfold CellBases.coef
  exact integral_pair_of i₁ i₂ (fun p => by push_cast; ring)

theorem radial_term_integrable {K : CellBox} {F dF : ℝ × ℝ → ℂ} (h : RadialTracePair K F dF) (c o : ℝ)
    (hco : K.r₁ ≠ 0 ∨ o = 0) {t : ℝ → ℝ} (ht : Continuous t) :
    IntegrableOn (fun p : ℝ × ℝ => ((((1 / (c - o) : ℝ)) : ℂ) * F p + (((p.1 - o) / (c - o) : ℝ) : ℂ) * dF p)
      * ((t p.2 : ℝ) : ℂ)) K.rect := by
  have hA : IntegrableOn (fun p : ℝ × ℝ => (((1 / (c - o)) * t p.2 : ℝ) : ℂ) * F p) K.rect :=
    integrableOn_continuous_mul (by fun_prop) h.1
  have hB : IntegrableOn (fun p : ℝ × ℝ => (((p.1 - o) / (c - o) * t p.2 : ℝ) : ℂ) * dF p) K.rect := by
    rcases hco with h0 | h0
    · exact integrableOn_continuous_mul (by fun_prop) (h.2.2.1 h0)
    · have := integrableOn_continuous_mul (g := fun p : ℝ × ℝ => (((1 / (c - o)) * t p.2 : ℝ) : ℂ))
        (by fun_prop) h.2.1
      refine this.congr_fun (fun p _ => ?_) (CellCert.CellAnalysis.rect_meas K)
      simp only [h0]
      push_cast
      ring
  refine (hA.add hB).congr_fun (fun p _ => ?_) (CellCert.CellAnalysis.rect_meas K)
  simp only [Pi.add_apply]
  push_cast
  ring

theorem height_term_integrable {K : CellBox} {F dF : ℝ × ℝ → ℂ} (h : HeightWeakPair K F dF) (c o : ℝ)
    {t : ℝ → ℝ} (ht : Continuous t) :
    IntegrableOn (fun p : ℝ × ℝ => ((((1 / (c - o) : ℝ)) : ℂ) * F p + (((p.2 - o) / (c - o) : ℝ) : ℂ) * dF p)
      * ((p.1 * t p.1 : ℝ) : ℂ)) K.rect := by
  have hw : Continuous (fun r : ℝ => r * t r) := by fun_prop
  have hd : 0 < K.r₁ ∨ ∃ t₀ : ℝ → ℝ, Continuous t₀ ∧ ∀ r, r * t r = r * t₀ r := Or.inr ⟨t, ht, fun _ => rfl⟩
  have hA := (h (fun r => r * t r) (fun _ => 1 / (c - o)) hw continuous_const hd).1
  have hB := (h (fun r => r * t r) (fun z => (z - o) / (c - o)) hw (by fun_prop) hd).2.1
  refine (hA.add hB).congr_fun (fun p _ => ?_) (CellCert.CellAnalysis.rect_meas K)
  simp only [Pi.add_apply]
  push_cast
  ring

theorem radialFaceMoment_pair {K : CellBox} (hK : IsCellBox K) {F₁ dF₁ F₂ dF₂ : ℝ × ℝ → ℂ}
    (h₁ : RadialTracePair K F₁ dF₁) (h₂ : RadialTracePair K F₂ dF₂) (e : Fin 2) (he : e = 0 → K.r₁ ≠ 0)
    {t : ℝ → ℝ} (ht : Continuous t) :
    radialFaceMoment K (fun p => F₁ p + Complex.I * F₂ p) (fun p => dF₁ p + Complex.I * dF₂ p) e t =
      radialFaceMoment K F₁ dF₁ e t + Complex.I * radialFaceMoment K F₂ dF₂ e t := by
  have hlt := hK.r_order.2
  unfold radialFaceMoment radialStripMoment
  split_ifs with h1
  · have hS : Set.Icc (min K.r₂ K.r₁) (max K.r₂ K.r₁) ×ˢ Set.Icc K.z₁ K.z₂ = K.rect := by
      rw [min_eq_right hlt.le, max_eq_left hlt.le]
      rfl
    have hco : K.r₁ ≠ 0 ∨ K.r₁ = 0 := ne_or_eq _ _
    rw [hS, mul_left_comm Complex.I, ← mul_add]
    congr 1
    exact integral_pair_of (radial_term_integrable h₁ K.r₂ K.r₁ hco ht)
      (radial_term_integrable h₂ K.r₂ K.r₁ hco ht) (fun p => by push_cast; ring)
  · have hS : Set.Icc (min K.r₁ K.r₂) (max K.r₁ K.r₂) ×ˢ Set.Icc K.z₁ K.z₂ = K.rect := by
      rw [min_eq_left hlt.le, max_eq_right hlt.le]
      rfl
    have hco : K.r₁ ≠ 0 ∨ K.r₂ = 0 := Or.inl (he (fin_two_eq_zero_of_ne_one h1))
    rw [hS, mul_left_comm Complex.I, ← mul_add]
    congr 1
    exact integral_pair_of (radial_term_integrable h₁ K.r₁ K.r₂ hco ht)
      (radial_term_integrable h₂ K.r₁ K.r₂ hco ht) (fun p => by push_cast; ring)

theorem heightFaceMoment_pair {K : CellBox} (hK : IsCellBox K) {F₁ dF₁ F₂ dF₂ : ℝ × ℝ → ℂ}
    (h₁ : HeightWeakPair K F₁ dF₁) (h₂ : HeightWeakPair K F₂ dF₂) (e : Fin 2)
    {t : ℝ → ℝ} (ht : Continuous t) :
    heightFaceMoment K (fun p => F₁ p + Complex.I * F₂ p) (fun p => dF₁ p + Complex.I * dF₂ p) e t =
      heightFaceMoment K F₁ dF₁ e t + Complex.I * heightFaceMoment K F₂ dF₂ e t := by
  have hlt := hK.z_order.2
  unfold heightFaceMoment heightStripMoment
  split_ifs with h1
  · have hS : Set.Icc K.r₁ K.r₂ ×ˢ Set.Icc (min K.z₂ K.z₁) (max K.z₂ K.z₁) = K.rect := by
      rw [min_eq_right hlt.le, max_eq_left hlt.le]
      rfl
    rw [hS, mul_left_comm Complex.I, ← mul_add]
    congr 1
    exact integral_pair_of (height_term_integrable h₁ K.z₂ K.z₁ ht)
      (height_term_integrable h₂ K.z₂ K.z₁ ht) (fun p => by push_cast; ring)
  · have hS : Set.Icc K.r₁ K.r₂ ×ˢ Set.Icc (min K.z₁ K.z₂) (max K.z₁ K.z₂) = K.rect := by
      rw [min_eq_left hlt.le, max_eq_right hlt.le]
      rfl
    rw [hS, mul_left_comm Complex.I, ← mul_add]
    congr 1
    exact integral_pair_of (height_term_integrable h₁ K.z₁ K.z₂ ht)
      (height_term_integrable h₂ K.z₁ K.z₂ ht) (fun p => by push_cast; ring)

theorem trace_term_integrable {K : CellBox} {F dF : ℝ × ℝ → ℂ} (h : RadialTracePair K F dF)
    {ψ t : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (ht : Continuous t) (hd : K.r₁ ≠ 0 ∨ ψ 0 = 0) :
    IntegrableOn (fun p : ℝ × ℝ => dF p * ((ψ p.1 * t p.2 : ℝ) : ℂ)
      + F p * ((deriv ψ p.1 * t p.2 : ℝ) : ℂ)) K.rect := by
  have hψ' : Continuous (deriv ψ) := hψ.continuous_deriv le_rfl
  have hψc : Continuous ψ := hψ.continuous
  have hB : IntegrableOn (fun p : ℝ × ℝ => F p * ((deriv ψ p.1 * t p.2 : ℝ) : ℂ)) K.rect :=
    h.1.mul_continuousOn (by fun_prop : Continuous (fun p : ℝ × ℝ => ((deriv ψ p.1 * t p.2 : ℝ) : ℂ))).continuousOn
      (CellCert.CellAnalysis.rect_compact K)
  have hA : IntegrableOn (fun p : ℝ × ℝ => dF p * ((ψ p.1 * t p.2 : ℝ) : ℂ)) K.rect := by
    by_cases h0 : K.r₁ = 0
    · have hψ0 : ψ 0 = 0 := hd.resolve_left (not_not.mpr h0)
      have hχ : Continuous (dslope ψ 0) :=
        continuousOn_univ.mp ((continuousOn_dslope Filter.univ_mem).mpr
          ⟨hψc.continuousOn, hψ.differentiable one_ne_zero 0⟩)
      have hfac : ∀ r, ψ r = r * dslope ψ 0 r := fun r => by
        have := sub_smul_dslope ψ 0 r
        simp only [sub_zero, smul_eq_mul, hψ0] at this
        exact this.symm
      have := integrableOn_continuous_mul (g := fun p : ℝ × ℝ => ((dslope ψ 0 p.1 * t p.2 : ℝ) : ℂ))
        (by fun_prop) h.2.1
      refine this.congr_fun (fun p _ => ?_) (CellCert.CellAnalysis.rect_meas K)
      simp only
      rw [hfac p.1]
      push_cast
      ring
    · exact (h.2.2.1 h0).mul_continuousOn
        (by fun_prop : Continuous (fun p : ℝ × ℝ => ((ψ p.1 * t p.2 : ℝ) : ℂ))).continuousOn (CellCert.CellAnalysis.rect_compact K)
  exact hA.add hB

theorem radialTracePair_pair {K : CellBox} (hK : IsCellBox K) {F₁ dF₁ F₂ dF₂ : ℝ × ℝ → ℂ}
    (h₁ : RadialTracePair K F₁ dF₁) (h₂ : RadialTracePair K F₂ dF₂) :
    RadialTracePair K (fun p => F₁ p + Complex.I * F₂ p) (fun p => dF₁ p + Complex.I * dF₂ p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact h₁.1.add (h₂.1.const_mul Complex.I)
  · refine (h₁.2.1.add (h₂.2.1.const_mul Complex.I)).congr_fun (fun p _ => ?_) (CellCert.CellAnalysis.rect_meas K)
    simp only [Pi.add_apply]
    ring
  · intro h0
    exact (h₁.2.2.1 h0).add ((h₂.2.2.1 h0).const_mul Complex.I)
  · intro ψ t hψ ht hd
    have i₁ := trace_term_integrable h₁ hψ ht hd
    have i₂ := trace_term_integrable h₂ hψ ht hd
    have hStrain := radialFaceMoment_pair hK h₁ h₂ 1 (fun h => absurd h (by decide)) ht
    have hM0 : ((ψ K.r₁ : ℝ) : ℂ) * radialFaceMoment K (fun p => F₁ p + Complex.I * F₂ p)
          (fun p => dF₁ p + Complex.I * dF₂ p) 0 t =
        ((ψ K.r₁ : ℝ) : ℂ) * radialFaceMoment K F₁ dF₁ 0 t
          + Complex.I * (((ψ K.r₁ : ℝ) : ℂ) * radialFaceMoment K F₂ dF₂ 0 t) := by
      by_cases h0 : K.r₁ = 0
      · have hψ0 : ψ K.r₁ = 0 := by rw [h0]; exact hd.resolve_left (not_not.mpr h0)
        simp [hψ0]
      · rw [radialFaceMoment_pair hK h₁ h₂ 0 (fun _ => h0) ht]
        ring
    refine (integral_pair_of i₁ i₂ fun p => ?_).trans ?_
    · ring
    rw [h₁.2.2.2 ψ t hψ ht hd, h₂.2.2.2 ψ t hψ ht hd]
    linear_combination hM0 - ((ψ K.r₂ : ℝ) : ℂ) * hStrain

theorem heightWeakPair_pair {K : CellBox} {F₁ dF₁ F₂ dF₂ : ℝ × ℝ → ℂ}
    (h₁ : HeightWeakPair K F₁ dF₁) (h₂ : HeightWeakPair K F₂ dF₂) :
    HeightWeakPair K (fun p => F₁ p + Complex.I * F₂ p) (fun p => dF₁ p + Complex.I * dF₂ p) := by
  intro t s ht hs hd
  obtain ⟨a₁, b₁, c₁⟩ := h₁ t s ht hs hd
  obtain ⟨a₂, b₂, c₂⟩ := h₂ t s ht hs hd
  refine ⟨?_, ?_, ?_⟩
  · refine (a₁.add (a₂.const_mul Complex.I)).congr_fun (fun p _ => ?_) (CellCert.CellAnalysis.rect_meas K)
    simp only [Pi.add_apply]
    ring
  · refine (b₁.add (b₂.const_mul Complex.I)).congr_fun (fun p _ => ?_) (CellCert.CellAnalysis.rect_meas K)
    simp only [Pi.add_apply]
    ring
  · intro hs1 hs0 hs2
    have hs' : Continuous (deriv s) := hs1.continuous_deriv le_rfl
    have a₁' := (h₁ t (deriv s) ht hs' hd).1
    have a₂' := (h₂ t (deriv s) ht hs' hd).1
    refine (integral_pair_of b₁ b₂ fun p => ?_).trans ?_
    · ring
    rw [c₁ hs1 hs0 hs2, c₂ hs1 hs0 hs2,
      integral_pair_of a₁' a₂' (h := fun p => ((t p.1 * deriv s p.2 : ℝ) : ℂ) * (F₁ p + Complex.I * F₂ p))
        (fun p => by ring)]
    ring

/-- The linear form of a row respects the combination `u₁ + i u₂`. That is, `linForm row (fun d =>
u₁ d + Complex.I * u₂ d) = linForm row u₁ + Complex.I * linForm row u₂`, where `linForm row u` is
the sum `∑ e, row e * u e`. -/
theorem row_pair {D : Type} [Fintype D] (row u₁ u₂ : D → ℂ) :
    CellCert.CellFormula.linForm row (fun d => u₁ d + Complex.I * u₂ d) = CellCert.CellFormula.linForm row u₁ + Complex.I * CellCert.CellFormula.linForm row u₂ := by
  unfold CellCert.CellFormula.linForm
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d _ => by ring

end Internal

open _root_.Breakdown.CertCell.LocalField.Internal in
/-- If `u₁` and `u₂` represent two local fields of second order on a cell, then `u₁ + i u₂` is mode
data for the complex modes. The hypotheses are `LocalRadialTraceStatement`,
`LocalHeightModeWeakStatement` and `LocalAngularFrameStatement`, and the functions are
`gradMode m n G₁ a b + i gradMode m n G₂ a b` with
`modeThird m n H₁ a b c + i modeThird m n H₂ a b c`. The proof checks the seven clauses of
`IsModeData` by linearity: `coef_pair`, `row_pair` and the two face moment lemmas for the data,
`radialTracePair_pair` and `heightWeakPair_pair` for the pairs, and the angular identity of each
field for the last clause. -/
theorem localModeDataPair_of (hT : LocalRadialTraceStatement) (hW : LocalHeightModeWeakStatement)
    (hA : LocalAngularFrameStatement) : LocalModeDataPairStatement := by
  intro D _ _ modes Q q m K B I v₁ G₁ H₁ v₂ G₂ H₂ u₁ u₂ hK hB hv₁ hv₂ hR₁ hR₂
  have hT₁ : ∀ (n : ℤ) (a b : Fin 3), RadialTracePair K (gradMode m n G₁ a b) (modeThird m n H₁ a b 0) :=
    fun n a b => hT K hK m v₁ G₁ H₁ hv₁ n a b
  have hT₂ : ∀ (n : ℤ) (a b : Fin 3), RadialTracePair K (gradMode m n G₂ a b) (modeThird m n H₂ a b 0) :=
    fun n a b => hT K hK m v₂ G₂ H₂ hv₂ n a b
  have hW₁ : ∀ (n : ℤ) (a b : Fin 3), HeightWeakPair K (gradMode m n G₁ a b) (modeThird m n H₁ a b 2) :=
    fun n a b => hW m v₁ G₁ H₁ hv₁ K hK n a b
  have hW₂ : ∀ (n : ℤ) (a b : Fin 3), HeightWeakPair K (gradMode m n G₂ a b) (modeThird m n H₂ a b 2) :=
    fun n a b => hW m v₂ G₂ H₂ hv₂ K hK n a b
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n a b j l
    rw [hR₁.strain, hR₂.strain]
    exact (coef_pair B K (hT₁ n a b).1 (hT₂ n a b).1 j l).symm
  · intro n e a b l he
    rw [row_pair, hR₁.radial_face n e a b l he, hR₂.radial_face n e a b l he]
    exact (radialFaceMoment_pair hK (hT₁ n a b) (hT₂ n a b) e he (CellCert.CellAnalysis.heightPoly_continuous B l)).symm
  · intro n e a b j
    rw [row_pair, hR₁.height_face, hR₂.height_face]
    exact (heightFaceMoment_pair hK (hW₁ n a b) (hW₂ n a b) e (CellCert.CellAnalysis.radialPoly_continuous B j)).symm
  · intro n a b
    exact radialTracePair_pair hK (hT₁ n a b) (hT₂ n a b)
  · intro n a b
    exact heightWeakPair_pair (hW₁ n a b) (hW₂ n a b)
  · intro n a b
    exact integrableOn_continuous_mul (CellCert.CellAnalysis.weight_cont K) ((hT₁ n a b).1.add ((hT₂ n a b).1.const_mul Complex.I))
  · intro n a b
    filter_upwards [hA m v₁ G₁ H₁ hv₁ K hK n a b, hA m v₂ G₂ H₂ hv₂ K hK n a b] with p h1 h2
    calc (p.1 : ℂ) * (modeThird m n H₁ a b 1 p + Complex.I * modeThird m n H₂ a b 1 p)
        = angularGradMode m n H₁ a b p + Complex.I * angularGradMode m n H₂ a b p := by
          unfold angularGradMode
          ring
      _ = _ := by
          rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun b' _ => by ring

end LocalField

end CertCell

end Breakdown
