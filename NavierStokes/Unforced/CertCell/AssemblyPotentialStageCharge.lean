/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyPotentialStage
import PDE.Analysis.MeasureTheory.Integral
import PDE.Analysis.Scalar.Inequalities
import PDE.Analysis.Scalar.Inequalities.Basic

/-!
# The charge of the unresolved modes splits into a stretch part and a surplus

On a cell every unresolved mode is charged, and the potential stage spends this charge in two
places, the sharp stage and the charge stage. The main result is
`Breakdown.CertCell.Assembly.Internal.offCharge_split`: if the mode profiles are square integrable
with the weight `r`, summably over the modes, then
`offChargeAmount = stretchChargeAmount + chargeSurplus` on the cell. It holds for a valid mesh and
regular entry charges, and `NavierStokes.Unforced.CertCell.AssemblyPotentialStageLeaf` uses it for
the first split identity.

## Motivation

On a cell, every mode that the cell does not resolve is charged: the charge is the density of
the mode minus its off-mode density. The potential stage spends this charge in two places. One
part goes to the sharp stage, which treats the stretch term of the mode. The other part, the
extra charges of the entry, goes to the charge stage, which pays the band terms, the leaks,
the partner charges of the couplings, the credits and the slacks. This module proves that the
charge is the sum of the two parts. It serves the cell calculus of the chain from a cell
system (question `unforced`): the first of the split identities of the potential stage.

## The idea

For a mode `ι` outside the resolved set the integrand of `offChargeAmount` is the label density
minus the off-mode density. The entry of the cell calculus gives three extra charges for the
squared curl, gradient and velocity of the mode (`extraChargeDensity`). `chargeDiff` is the
integrand minus the extra charges, written out in the charges of the data on the cell (`curl`,
`gradient`, `product`, `length`) and the constant `stretchConst` of the entry. The identity
`offChargeAmount = stretchChargeAmount + chargeSurplus` is `a = (a - e) + e` under the sum over
the modes and the integral over the cell, so it needs the convergence of both series. Each
term is at most `14 (|c| + |c⁻¹| + 1)³ r |profile_ι|²` when the charges are bounded by `c` and
the length charge lies between `c⁻¹` and `c`. The profiles are square integrable with the
weight `r`, summably over `ι`.

## Main results

* **all** `Breakdown.CertCell.Assembly.Internal.offCharge_split`: for a valid mesh and regular
  entry charges, if every mode profile of `(v, G)` is measurable, `r |profile_ι|²` is integrable
  on the cell and the integrals are summable over `ι`, then
  `offChargeAmount = stretchChargeAmount + chargeSurplus` on that cell.
* **definition** `Breakdown.CertCell.Assembly.Internal.chargeDiff`: the integrand of
  `stretchChargeAmount` for one mode, without the factor `r`;
  `Breakdown.CertCell.Assembly.Internal.chargeDiff_eq` states that it equals the label density
  minus the off-mode density minus the extra charges.
* **all** `Breakdown.CertCell.Assembly.Internal.chargeDiff_bound`: if at a point the charges
  are bounded by `c` in absolute value and the length charge lies in `[c⁻¹, c]`, then
  `|chargeDiff|` and `|extraChargeDensity|` are at most `14 (|c| + |c⁻¹| + 1)³ |profile_ι|²`.
* **all** `Breakdown.CertCell.Assembly.Internal.chargeDiff_aemeasurable`: for regular entry
  charges and a measurable mode profile, `chargeDiff · r` is measurable on the cell.
* **definition** `Breakdown.CertCell.Assembly.Internal.profileSq`: the squared norm of the
  twelve amplitudes of a mode at a point.

And 38 further lemmas and definitions: the parts `curlPart`, `gradPart`, `velPart`,
`crossPart` of a vector of `ℂ¹²` with their continuity and bounds, and rewritings of the mode
amplitudes through `bandProfile`.

## Relations

The amounts `offChargeAmount`, `stretchChargeAmount`, `chargeSurplus` and `extraChargeDensity`
are defined in `NavierStokes.Unforced.CertCell.AssemblyStatements` and
`NavierStokes.Unforced.CertCell.AssemblyPotentialParts`. The module imports
`NavierStokes.Unforced.CertCell.AssemblyPotentialStage`.
`Breakdown.CertCell.Assembly.splitIdentities_of_tail` of
`NavierStokes.Unforced.CertCell.AssemblyPotentialStageLeaf` uses `offCharge_split`, and
`NavierStokes.Unforced.CertCell.AssemblyPotentialSharpRegular` uses `chargeDiff_bound` and the
measurability lemma.

The module uses the shared lemmas `Breakdown.CellCert.CellAnalysis.curlSq_le_two` and
`Breakdown.CellCert.CellAnalysis.norms_pairVec` of
`NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis`.

The module uses the shared lemmas `PDE.Analysis.integrableOn_and_norm_setIntegral_le_of_le` of
`PDE.Analysis.MeasureTheory.Integral`.

## What stays open

The bounds of the charges on the cell (`EntryChargesRegular`) and the square integrability of
the mode profiles are hypotheses. The first is a condition on the entries of a cell system;
the second is part of `TrueFieldRegular`, which another module derives from `FieldRegular`.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ComplexOrder

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

open CellCert.CellAnalysis CellCert.CellFormula CellCalculus

namespace Internal

end Internal

namespace Internal

variable {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D)

theorem abs_mul_term {a y A L S : ℝ} (ha : |a| ≤ A) (hy : |y| ≤ L * S) : |a * y| ≤ A * (L * S) := by
  rw [abs_mul]
  exact mul_le_mul ha hy (abs_nonneg y) ((abs_nonneg a).trans ha)

/-- The squared norm of the twelve amplitudes of a mode at a point. -/
def profileSq (ι : ℤ × ℤ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space)) (p : ℝ × ℝ) : ℝ :=
  ∑ j, ‖bandProfile D ι v G p j‖ ^ 2

theorem gradAt_eq_profile (ι : ℤ × ℤ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (a b : Fin 3) (p : ℝ × ℝ) :
    gradAt D.azimuthOrder ι G a b p = gradOf (bandProfile D ι v G p) (a, b) := by
  unfold bandProfile
  rw [gradOf_pairVec]
  rfl

theorem velAt_eq_profile (ι : ℤ × ℤ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (a : Fin 3) (p : ℝ × ℝ) :
    velAt D.azimuthOrder ι v a p = velOf (bandProfile D ι v G p) a := by
  unfold bandProfile
  rw [velOf_pairVec]
  rfl

/-- The integrand of `stretchChargeAmount` for one mode, without the factor `r`. By
`Breakdown.CertCell.Assembly.Internal.chargeDiff_eq` it equals the label density minus the off-mode
density minus the extra charges. -/
def chargeDiff (K : Fin D.mesh.count) (ι : ℤ × ℤ) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (p : ℝ × ℝ) : ℝ :=
  (D.charges (some K)).curl ι p * Real.sqrt (cnormSq (curlOfGrad (labelGrad D.azimuthOrder ι G p))) ^ 2
    + (R.entryCharges K ι).stretchConst * (D.charges (some K)).gradient ι p * (D.charges (some K)).length ι p / 2
      * Real.sqrt (cnormSq (labelGrad D.azimuthOrder ι G p)) ^ 2
    + (R.entryCharges K ι).stretchConst * (D.charges (some K)).gradient ι p * ((D.charges (some K)).length ι p)⁻¹ / 2
      * Real.sqrt (cnormSq (labelVel D.azimuthOrder ι v p)) ^ 2
    + (R.entryCharges K ι).stretchConst * (D.charges (some K)).product ι p
      * (Real.sqrt (cnormSq (labelGrad D.azimuthOrder ι G p)) * Real.sqrt (cnormSq (labelVel D.azimuthOrder ι v p)))
    + (R.entryCharges K ι).curlCharge p
      * (Real.sqrt (cnormSq (curlOfGrad (labelGrad D.azimuthOrder ι G p))) ^ 2 - modeCurlSq D ι G p)
    + (R.entryCharges K ι).gradCharge p * (Real.sqrt (cnormSq (labelGrad D.azimuthOrder ι G p)) ^ 2 - modeStrainSq D ι G p)
    + (R.entryCharges K ι).velCharge p * (Real.sqrt (cnormSq (labelVel D.azimuthOrder ι v p)) ^ 2 - modeVelSq D ι v p)

theorem chargeDiff_eq (K : Fin D.mesh.count) (q : Fin k → ℝ) (ι : ℤ × ℤ) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (p : ℝ × ℝ) :
    D.labelDensity q v G H ι p
        - TailBand.offModeDensity (D.pieces q) (D.cert.period q) (D.bounds q) D.cert.weightFn (D.charges (some K))
          (R.entryCharges K ι) D.azimuthOrder ι v G H p
        - extraChargeDensity D R K ι v G p
      = chargeDiff D R K ι v G p := by
  simp only [CellLayerData.labelDensity, TailBand.modeTerm_eq_labelQuad, TailBand.offModeDensity, TailBand.labelQuad,
    TailBand.PointCoef.quad, TailBand.PointCoef.withStretch, extraChargeDensity, chargeDiff]
  ring

end Internal

namespace Internal

variable {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D)

def curlPart (U : Fin 12 → ℂ) : ℝ := Real.sqrt (cnormSq (curlOfGrad (gradOf U))) ^ 2

def gradPart (U : Fin 12 → ℂ) : ℝ := Real.sqrt (cnormSq (gradOf U)) ^ 2

def velPart (U : Fin 12 → ℂ) : ℝ := Real.sqrt (cnormSq (velOf U)) ^ 2

def crossPart (U : Fin 12 → ℂ) : ℝ := Real.sqrt (cnormSq (gradOf U)) * Real.sqrt (cnormSq (velOf U))

theorem continuous_curlPart : Continuous curlPart := by
  unfold curlPart cnormSq curlOfGrad gradOf
  fun_prop

theorem continuous_gradPart : Continuous gradPart := by
  unfold gradPart cnormSq gradOf
  fun_prop

theorem continuous_velPart : Continuous velPart := by
  unfold velPart cnormSq velOf
  fun_prop

theorem continuous_crossPart : Continuous crossPart := by
  unfold crossPart cnormSq gradOf velOf
  fun_prop

theorem continuous_curlSqPart : Continuous (fun U : Fin 12 → ℂ => curlSq (strainOfVec U)) := by
  unfold curlSq curlComp strainOfVec gradOf
  fun_prop

theorem continuous_sumSqPart : Continuous (fun U : Fin 12 → ℂ => sumSq (strainOfVec U)) := by
  unfold sumSq strainOfVec gradOf
  fun_prop

theorem continuous_vecSqPart : Continuous (fun U : Fin 12 → ℂ => vecSq (velOf U)) := by
  unfold vecSq velOf
  fun_prop

theorem labelGrad_eq_profile (ι : ℤ × ℤ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (p : ℝ × ℝ) : labelGrad D.azimuthOrder ι G p = gradOf (bandProfile D ι v G p) := by
  unfold bandProfile
  rw [gradOf_pairVec]
  rfl

theorem labelVel_eq_profile (ι : ℤ × ℤ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (p : ℝ × ℝ) : labelVel D.azimuthOrder ι v p = velOf (bandProfile D ι v G p) := by
  unfold bandProfile
  rw [velOf_pairVec]
  rfl

theorem gradArray_eq_profile (ι : ℤ × ℤ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (p : ℝ × ℝ) : gradArray D.azimuthOrder ι G p = strainOfVec (bandProfile D ι v G p) := by
  unfold bandProfile
  rw [strainOfVec_pairVec]

theorem velArray_eq_profile (ι : ℤ × ℤ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (p : ℝ × ℝ) : velArray D.azimuthOrder ι v p = velOf (bandProfile D ι v G p) := by
  unfold bandProfile
  rw [velOf_pairVec]

theorem chargeDiff_profile (K : Fin D.mesh.count) (ι : ℤ × ℤ) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (p : ℝ × ℝ) :
    chargeDiff D R K ι v G p
      = (D.charges (some K)).curl ι p * curlPart (bandProfile D ι v G p)
        + (R.entryCharges K ι).stretchConst * (D.charges (some K)).gradient ι p * (D.charges (some K)).length ι p / 2
          * gradPart (bandProfile D ι v G p)
        + (R.entryCharges K ι).stretchConst * (D.charges (some K)).gradient ι p * ((D.charges (some K)).length ι p)⁻¹ / 2
          * velPart (bandProfile D ι v G p)
        + (R.entryCharges K ι).stretchConst * (D.charges (some K)).product ι p * crossPart (bandProfile D ι v G p)
        + (R.entryCharges K ι).curlCharge p
          * (curlPart (bandProfile D ι v G p) - curlSq (strainOfVec (bandProfile D ι v G p)))
        + (R.entryCharges K ι).gradCharge p
          * (gradPart (bandProfile D ι v G p) - sumSq (strainOfVec (bandProfile D ι v G p)))
        + (R.entryCharges K ι).velCharge p
          * (velPart (bandProfile D ι v G p) - vecSq (velOf (bandProfile D ι v G p))) := by
  have e5 : modeCurlSq D ι G p = curlSq (strainOfVec (bandProfile D ι v G p)) := by
    rw [← gradArray_eq_profile D ι v G p]
    rfl
  have e6 : modeStrainSq D ι G p = sumSq (strainOfVec (bandProfile D ι v G p)) := by
    rw [← gradArray_eq_profile D ι v G p]
    rfl
  have e7 : modeVelSq D ι v p = vecSq (velOf (bandProfile D ι v G p)) := by
    rw [← velArray_eq_profile D ι v G p]
    rfl
  unfold chargeDiff curlPart gradPart velPart crossPart
  rw [labelGrad_eq_profile D ι v G p, labelVel_eq_profile D ι v G p, e5, e6, e7]

theorem extraCharge_profile (K : Fin D.mesh.count) (ι : ℤ × ℤ) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (p : ℝ × ℝ) :
    extraChargeDensity D R K ι v G p
      = (R.entryCharges K ι).curlCharge p * curlSq (strainOfVec (bandProfile D ι v G p))
        + (R.entryCharges K ι).gradCharge p * sumSq (strainOfVec (bandProfile D ι v G p))
        + (R.entryCharges K ι).velCharge p * vecSq (velOf (bandProfile D ι v G p)) := by
  unfold extraChargeDensity
  rw [← gradArray_eq_profile D ι v G p, ← velArray_eq_profile D ι v G p]
  rfl

theorem profile_aemeasurable {μ : Measure (ℝ × ℝ)} (ι : ℤ × ℤ) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (h : ∀ j, AEStronglyMeasurable (fun p => bandProfile D ι v G p j) μ)
    (Φ : (Fin 12 → ℂ) → ℝ) (hΦ : Continuous Φ) : AEMeasurable (fun p => Φ (bandProfile D ι v G p)) μ :=
  hΦ.measurable.comp_aemeasurable (aemeasurable_pi_iff.2 (fun j => (h j).aemeasurable))

/-- For regular entry charges and a measurable mode profile, `chargeDiff · r` is measurable on the
cell. -/
theorem chargeDiff_aemeasurable (hE : EntryChargesRegular D R) (K : Fin D.mesh.count) (ι : ℤ × ℤ)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (h : ∀ j, AEStronglyMeasurable (fun p => bandProfile D ι v G p j) (volume.restrict (D.mesh.box K).rect)) :
    AEStronglyMeasurable (fun p => chargeDiff D R K ι v G p * p.1) (volume.restrict (D.mesh.box K).rect) := by
  obtain ⟨hcc, hgc, hvc, hmc, hmp, hmg, hml⟩ := hE.measurable K ι
  have a1 := profile_aemeasurable D ι v G h _ continuous_curlPart
  have a2 := profile_aemeasurable D ι v G h _ continuous_gradPart
  have a3 := profile_aemeasurable D ι v G h _ continuous_velPart
  have a4 := profile_aemeasurable D ι v G h _ continuous_crossPart
  have a5 := profile_aemeasurable D ι v G h _ continuous_curlSqPart
  have a6 := profile_aemeasurable D ι v G h _ continuous_sumSqPart
  have a7 := profile_aemeasurable D ι v G h _ continuous_vecSqPart
  have hcc' := hcc.aemeasurable
  have hgc' := hgc.aemeasurable
  have hvc' := hvc.aemeasurable
  have hmc' := hmc.aemeasurable
  have hmp' := hmp.aemeasurable
  have hmg' := hmg.aemeasurable
  have hml' := hml.aemeasurable
  have hmli : AEMeasurable (fun p => ((D.charges (some K)).length ι p)⁻¹) (volume.restrict (D.mesh.box K).rect) :=
    hml'.inv
  simp only [chargeDiff_profile]
  refine AEMeasurable.aestronglyMeasurable ?_
  fun_prop

theorem extraCharge_aemeasurable (hE : EntryChargesRegular D R) (K : Fin D.mesh.count) (ι : ℤ × ℤ)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (h : ∀ j, AEStronglyMeasurable (fun p => bandProfile D ι v G p j) (volume.restrict (D.mesh.box K).rect)) :
    AEStronglyMeasurable (fun p => extraChargeDensity D R K ι v G p * p.1) (volume.restrict (D.mesh.box K).rect) := by
  obtain ⟨hcc, hgc, hvc, -, -, -, -⟩ := hE.measurable K ι
  have a5 := profile_aemeasurable D ι v G h _ continuous_curlSqPart
  have a6 := profile_aemeasurable D ι v G h _ continuous_sumSqPart
  have a7 := profile_aemeasurable D ι v G h _ continuous_vecSqPart
  have hcc' := hcc.aemeasurable
  have hgc' := hgc.aemeasurable
  have hvc' := hvc.aemeasurable
  simp only [extraCharge_profile]
  refine AEMeasurable.aestronglyMeasurable ?_
  fun_prop

end Internal

namespace Internal

variable {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D)

theorem part_bounds (U : Fin 12 → ℂ) :
    0 ≤ curlPart U ∧ curlPart U ≤ 2 * ∑ j, ‖U j‖ ^ 2 ∧ 0 ≤ gradPart U ∧ gradPart U ≤ ∑ j, ‖U j‖ ^ 2 ∧
    0 ≤ velPart U ∧ velPart U ≤ ∑ j, ‖U j‖ ^ 2 ∧ 0 ≤ crossPart U ∧ crossPart U ≤ ∑ j, ‖U j‖ ^ 2 ∧
    0 ≤ curlSq (strainOfVec U) ∧ curlSq (strainOfVec U) ≤ 2 * ∑ j, ‖U j‖ ^ 2 ∧
    0 ≤ sumSq (strainOfVec U) ∧ sumSq (strainOfVec U) ≤ ∑ j, ‖U j‖ ^ 2 ∧
    0 ≤ vecSq (velOf U) ∧ vecSq (velOf U) ≤ ∑ j, ‖U j‖ ^ 2 := by
  have hU : U = pairVec (strainOfVec U) (velOf U) := by
    funext j
    fin_cases j <;> rfl
  have hsum : ∑ j, ‖U j‖ ^ 2 = sumSq (strainOfVec U) + vecSq (velOf U) := by
    conv_lhs => rw [hU]
    exact CellCert.CellAnalysis.norms_pairVec _ _
  have hg : cnormSq (gradOf U) = sumSq (strainOfVec U) := by
    unfold cnormSq sumSq
    rw [Fintype.sum_prod_type]
    rfl
  have hv : cnormSq (velOf U) = vecSq (velOf U) := rfl
  have hs0 := CellCert.CellAnalysis.sumSq_nonneg (strainOfVec U)
  have hv0 := CellCert.CellAnalysis.vecSq_nonneg (velOf U)
  have hgn := cnorm_nonneg (gradOf U)
  have hvn := cnorm_nonneg (velOf U)
  have hc0 := cnorm_nonneg (curlOfGrad (gradOf U))
  have hcl := Coercive.Internal.FieldModes.cnormSq_curlOfGrad_le (gradOf U)
  have hcs := CellCert.CellAnalysis.curlSq_le_two (strainOfVec U)
  have hcs0 : 0 ≤ curlSq (strainOfVec U) := by
    unfold curlSq
    positivity
  have hcp : curlPart U = cnormSq (curlOfGrad (gradOf U)) := Real.sq_sqrt hc0
  have hgp : gradPart U = sumSq (strainOfVec U) := by rw [gradPart, Real.sq_sqrt hgn, hg]
  have hvp : velPart U = vecSq (velOf U) := by rw [velPart, Real.sq_sqrt hvn, hv]
  have hxp : crossPart U ≤ ∑ j, ‖U j‖ ^ 2 := by
    unfold crossPart
    have h1 := Real.sq_sqrt hgn
    have h2 := Real.sq_sqrt hvn
    nlinarith [sq_nonneg (Real.sqrt (cnormSq (gradOf U)) - Real.sqrt (cnormSq (velOf U))),
      Real.sqrt_nonneg (cnormSq (gradOf U)), Real.sqrt_nonneg (cnormSq (velOf U))]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcs0, ?_, hs0, ?_, hv0, ?_⟩
  · rw [hcp]; exact hc0
  · rw [hcp, hsum]; rw [hg] at hcl; linarith
  · rw [hgp]; exact hs0
  · rw [hgp, hsum]; linarith
  · rw [hvp]; exact hv0
  · rw [hvp, hsum]; linarith
  · exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · exact hxp
  · rw [hsum]; linarith
  · rw [hsum]; linarith
  · rw [hsum]; linarith

/-- If at a point the charges are at most `c` in absolute value and the length charge is in
`[c⁻¹, c]`, `chargeDiff` and `extraChargeDensity` are bounded there. At that point `p`, both
`|chargeDiff D R K ι v G p|` and `|extraChargeDensity D R K ι v G p|` are at most
`14 * (|c| + |c⁻¹| + 1) ^ 3 * profileSq D ι v G p`. The charges are the three entry charges,
`stretchConst`, and the charges `curl`, `product` and `gradient` of the cell. -/
theorem chargeDiff_bound (K : Fin D.mesh.count) (ι : ℤ × ℤ) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (p : ℝ × ℝ) {c : ℝ}
    (hc : |(R.entryCharges K ι).curlCharge p| ≤ c ∧ |(R.entryCharges K ι).gradCharge p| ≤ c ∧
      |(R.entryCharges K ι).velCharge p| ≤ c ∧ |(R.entryCharges K ι).stretchConst| ≤ c ∧
      |(D.charges (some K)).curl ι p| ≤ c ∧ |(D.charges (some K)).product ι p| ≤ c ∧
      |(D.charges (some K)).gradient ι p| ≤ c ∧ c⁻¹ ≤ (D.charges (some K)).length ι p ∧
      (D.charges (some K)).length ι p ≤ c) :
    |chargeDiff D R K ι v G p| ≤ 14 * (|c| + |c⁻¹| + 1) ^ 3 * profileSq D ι v G p ∧
      |extraChargeDensity D R K ι v G p| ≤ 14 * (|c| + |c⁻¹| + 1) ^ 3 * profileSq D ι v G p := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hc
  set B := |c| + |c⁻¹| + 1 with hBdef
  have hB1 : 1 ≤ B := by have := abs_nonneg c; have := abs_nonneg c⁻¹; linarith
  have hcB : c ≤ B := by have := le_abs_self c; have := abs_nonneg c⁻¹; linarith
  have hlen : |(D.charges (some K)).length ι p| ≤ B := (abs_le_abs_add_abs_inv h8 h9).trans (by linarith)
  have hleni : |((D.charges (some K)).length ι p)⁻¹| ≤ B := (abs_inv_le_abs_add_abs_inv h8 h9).trans (by linarith)
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14⟩ := part_bounds (bandProfile D ι v G p)
  set S := profileSq D ι v G p with hSdef
  have hS : ∑ j, ‖bandProfile D ι v G p j‖ ^ 2 = S := rfl
  rw [hS] at p2 p4 p6 p8 p10 p12 p14
  have hA := pow_nonneg (zero_le_one.trans hB1) 3
  have t1 := abs_mul_term (L := 2) (S := S) (abs_le_pow_three_of_abs_le hB1 (h5.trans hcB))
    (y := curlPart (bandProfile D ι v G p)) (by rw [abs_of_nonneg p1]; linarith)
  have t2 := abs_mul_term (L := 1) (S := S) (abs_mul_mul_div_two_le_pow (h4.trans hcB) (h7.trans hcB) hlen)
    (y := gradPart (bandProfile D ι v G p)) (by rw [abs_of_nonneg p3]; linarith)
  have t3 := abs_mul_term (L := 1) (S := S) (abs_mul_mul_div_two_le_pow (h4.trans hcB) (h7.trans hcB) hleni)
    (y := velPart (bandProfile D ι v G p)) (by rw [abs_of_nonneg p5]; linarith)
  have t4 := abs_mul_term (L := 1) (S := S) (abs_mul_le_pow_three hB1 (h4.trans hcB) (h6.trans hcB))
    (y := crossPart (bandProfile D ι v G p)) (by rw [abs_of_nonneg p7]; linarith)
  have t5 := abs_mul_term (L := 4) (S := S) (abs_le_pow_three_of_abs_le hB1 (h1.trans hcB))
    (y := curlPart (bandProfile D ι v G p) - curlSq (strainOfVec (bandProfile D ι v G p)))
    (by rw [abs_le]; constructor <;> linarith)
  have t6 := abs_mul_term (L := 2) (S := S) (abs_le_pow_three_of_abs_le hB1 (h2.trans hcB))
    (y := gradPart (bandProfile D ι v G p) - sumSq (strainOfVec (bandProfile D ι v G p)))
    (by rw [abs_le]; constructor <;> linarith)
  have t7 := abs_mul_term (L := 2) (S := S) (abs_le_pow_three_of_abs_le hB1 (h3.trans hcB))
    (y := velPart (bandProfile D ι v G p) - vecSq (velOf (bandProfile D ι v G p)))
    (by rw [abs_le]; constructor <;> linarith)
  have u5 := abs_mul_term (L := 2) (S := S) (abs_le_pow_three_of_abs_le hB1 (h1.trans hcB))
    (y := curlSq (strainOfVec (bandProfile D ι v G p))) (by rw [abs_of_nonneg p9]; linarith)
  have u6 := abs_mul_term (L := 1) (S := S) (abs_le_pow_three_of_abs_le hB1 (h2.trans hcB))
    (y := sumSq (strainOfVec (bandProfile D ι v G p))) (by rw [abs_of_nonneg p11]; linarith)
  have u7 := abs_mul_term (L := 1) (S := S) (abs_le_pow_three_of_abs_le hB1 (h3.trans hcB))
    (y := vecSq (velOf (bandProfile D ι v G p))) (by rw [abs_of_nonneg p13]; linarith)
  have hS0 : 0 ≤ S := by linarith
  have hAS : 0 ≤ B ^ 3 * S := mul_nonneg hA hS0
  rw [abs_le] at t1 t2 t3 t4 t5 t6 t7 u5 u6 u7
  constructor
  · rw [chargeDiff_profile, abs_le]
    constructor <;> linarith
  · rw [extraCharge_profile, abs_le]
    constructor <;> linarith

end Internal

namespace Internal

variable {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D)

/-- For a valid mesh and regular entry charges,
`offChargeAmount = stretchChargeAmount + chargeSurplus` on a cell `K`, if the mode profiles of
`(v, G)` are regular. The hypotheses are that every mode profile `bandProfile D ι v G` is measurable
on the cell, that `r |profile_ι|²` is integrable there, and that these integrals are summable over
`ι`. -/
theorem offCharge_split (hM : IsCellMesh D.mesh) (hE : EntryChargesRegular D R) (K : Fin D.mesh.count)
    (q : Fin k → ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (hreg : (∀ ι, (∀ j, AEStronglyMeasurable (fun p => bandProfile D ι v G p j) (volume.restrict (D.mesh.box K).rect)) ∧
      IntegrableOn (fun p => p.1 * ∑ j, ‖bandProfile D ι v G p j‖ ^ 2) (D.mesh.box K).rect) ∧
      Summable (fun ι : ℤ × ℤ => ∫ p in (D.mesh.box K).rect, p.1 * ∑ j, ‖bandProfile D ι v G p j‖ ^ 2)) :
    offChargeAmount D R K q v G H = stretchChargeAmount D R K q v G H + chargeSurplus D R K v G := by
  obtain ⟨c, hc⟩ := hE.bounded K
  set M := 14 * (|c| + |c⁻¹| + 1) ^ 3 with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hmeas := CellCert.CellAnalysis.rect_meas (D.mesh.box K)
  have hpos : ∀ p ∈ (D.mesh.box K).rect, 0 ≤ p.1 := fun p hp => CellCert.CellAnalysis.fst_nonneg _ (hM.box_valid K) hp
  have hpiece : ∀ ι, (IntegrableOn (fun p => chargeDiff D R K ι v G p * p.1) (D.mesh.box K).rect ∧
        ‖∫ p in (D.mesh.box K).rect, chargeDiff D R K ι v G p * p.1‖
          ≤ M * ∫ p in (D.mesh.box K).rect, p.1 * profileSq D ι v G p) ∧
      (IntegrableOn (fun p => extraChargeDensity D R K ι v G p * p.1) (D.mesh.box K).rect ∧
        ‖∫ p in (D.mesh.box K).rect, extraChargeDensity D R K ι v G p * p.1‖
          ≤ M * ∫ p in (D.mesh.box K).rect, p.1 * profileSq D ι v G p) := by
    intro ι
    refine ⟨integrableOn_and_norm_setIntegral_le_of_le hmeas (hreg.1 ι).2 (chargeDiff_aemeasurable D R hE K ι v G (hreg.1 ι).1) (fun p hp => ?_),
      integrableOn_and_norm_setIntegral_le_of_le hmeas (hreg.1 ι).2 (extraCharge_aemeasurable D R hE K ι v G (hreg.1 ι).1) (fun p hp => ?_)⟩
    · have hb := (chargeDiff_bound D R K ι v G p (hc ι p hp)).1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpos p hp)]
      calc |chargeDiff D R K ι v G p| * p.1 ≤ (M * profileSq D ι v G p) * p.1 :=
            mul_le_mul_of_nonneg_right hb (hpos p hp)
        _ = M * (p.1 * profileSq D ι v G p) := by ring
    · have hb := (chargeDiff_bound D R K ι v G p (hc ι p hp)).2
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpos p hp)]
      calc |extraChargeDensity D R K ι v G p| * p.1 ≤ (M * profileSq D ι v G p) * p.1 :=
            mul_le_mul_of_nonneg_right hb (hpos p hp)
        _ = M * (p.1 * profileSq D ι v G p) := by ring
  have hsumm : Summable (fun ι => M * ∫ p in (D.mesh.box K).rect, p.1 * profileSq D ι v G p) :=
    hreg.2.mul_left M
  have hnn : ∀ ι, 0 ≤ M * ∫ p in (D.mesh.box K).rect, p.1 * profileSq D ι v G p := fun ι =>
    mul_nonneg hM0 (setIntegral_nonneg hmeas (fun p hp => mul_nonneg (hpos p hp) (by unfold profileSq; positivity)))
  have hfun : ∀ ι, (fun p => (D.labelDensity q v G H ι p
      - TailBand.offModeDensity (D.pieces q) (D.cert.period q) (D.bounds q) D.cert.weightFn (D.charges (some K))
          (R.entryCharges K ι) D.azimuthOrder ι v G H p
      - extraChargeDensity D R K ι v G p) * p.1) = fun p => chargeDiff D R K ι v G p * p.1 := fun ι =>
    funext fun p => by rw [chargeDiff_eq]
  have sA : Summable (fun ι : ℤ × ℤ => if ι ∈ D.mesh.resolved K then (0 : ℝ) else ∫ p in (D.mesh.box K).rect,
      (D.labelDensity q v G H ι p
        - TailBand.offModeDensity (D.pieces q) (D.cert.period q) (D.bounds q) D.cert.weightFn (D.charges (some K))
            (R.entryCharges K ι) D.azimuthOrder ι v G H p
        - extraChargeDensity D R K ι v G p) * p.1) := by
    refine Summable.of_norm_bounded hsumm (fun ι => ?_)
    split_ifs
    · simpa using hnn ι
    · rw [hfun ι]
      exact (hpiece ι).1.2
  have sB : Summable (fun ι : ℤ × ℤ => if ι ∈ D.mesh.resolved K then (0 : ℝ) else
      ∫ p in (D.mesh.box K).rect, extraChargeDensity D R K ι v G p * p.1) := by
    refine Summable.of_norm_bounded hsumm (fun ι => ?_)
    split_ifs
    · simpa using hnn ι
    · exact (hpiece ι).2.2
  unfold offChargeAmount stretchChargeAmount chargeSurplus
  rw [← sA.tsum_add sB]
  refine tsum_congr (fun ι => ?_)
  split_ifs
  · simp
  · have hi : IntegrableOn (fun p => (D.labelDensity q v G H ι p
        - TailBand.offModeDensity (D.pieces q) (D.cert.period q) (D.bounds q) D.cert.weightFn (D.charges (some K))
            (R.entryCharges K ι) D.azimuthOrder ι v G H p
        - extraChargeDensity D R K ι v G p) * p.1) (D.mesh.box K).rect := by
      rw [hfun ι]
      exact (hpiece ι).1.1
    rw [← integral_add hi (hpiece ι).2.1]
    congr 1
    funext p
    ring

end Internal

end Assembly

end CertCell

end Breakdown
