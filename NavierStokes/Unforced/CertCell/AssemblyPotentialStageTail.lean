/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyPotentialStageLeaf
public import NavierStokes.Unforced.FracCell.LowVelocityExpansion
import PDE.Analysis.Complex.NormSq

/-!
# The absorption amount of the tails equals the weighted tail norms

The leaf of a cell absorbs the tails of the resolved modes with three constants, for curl, gradient
and velocity. The main result is `Breakdown.CertCell.Assembly.tailAbsorbIdentity_holds`: under
`CellCalculusConditions` and `TrueFieldRegular`, the absorbed amount is the sum over the resolved
modes of these constants times the tail norms `tailCurlSq`, `tailStrainSq` and `tailVelSq`. With it
`Breakdown.CertCell.Assembly.splitIdentities_holds` proves `SplitIdentitiesHolds`, which
`NavierStokes.Unforced.CertCell.AssemblyPotentialLink` passes to
`Breakdown.CertCell.Assembly.potentialStage_of_parts`.

## Motivation

The tail of a resolved mode is the mode minus its projection on the polynomials of the cell.
The leaf of a cell absorbs the tails with three constants, for the curl, the gradient and the
velocity. This module proves that the absorbed amount is the sum of these constants times the
tail norms, which is the third split identity of the potential stage. It serves the cell
calculus of the chain from a cell system (question `unforced`).

## The idea

`tailProfile` is defined component by component: each of the nine gradient amplitudes minus its
projection of degree `degCoef`, and each of the three velocity amplitudes minus its projection
of degree `degCoef - 1`. The projection is orthogonal in the weight `lineWeight`, which is `r`
on a cell that touches the axis and `1` otherwise. So the integral of `lineWeight` times the
squares of the gradient and velocity components of the tail is `tailStrainSq` and `tailVelSq`.
For the curl, the projection is linear on the functions that are measurable with `r |F|²`
integrable (`ScalarReg`): the curl of the tail is the tail of the curl, and the integral is
`tailCurlSq`.

## Main results

* **all** `Breakdown.CertCell.Assembly.tailAbsorbIdentity_holds`: the proposition
  `TailAbsorbIdentityHolds`. For a valid mesh, under `CellCalculusConditions` and
  `TrueFieldRegular`, for every cell and cell tuple, `alAmount` of the tails equals the sum over
  the resolved modes of `curlAbsorb · tailCurlSq + strainAbsorb · tailStrainSq +
  velocityAbsorb · tailVelSq`.
* **all** `Breakdown.CertCell.Assembly.splitIdentities_holds`: the proposition
  `SplitIdentitiesHolds`, the three split identities of the potential stage.
* **all** `Breakdown.CertCell.Assembly.Internal.tail_absorb_mode`: the identity for one
  resolved mode whose profile satisfies `ProfileReg` on the cell.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.proj_sub`: on a valid cell box with valid
  bases, the projection of a difference of two functions with `ScalarReg` is the difference of
  the projections.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.tail_sq_integrable`: for such a function
  `lineWeight |F - proj F|²` is integrable on the rectangle.

And 11 further lemmas: bounds and continuity of the line weight, compactness of the rectangle,
`ScalarReg` for continuous functions, differences and components of profiles, the expansion of
the projection in the basis of the cell and its continuity.

## Relations

`Breakdown.CertCell.Assembly.TailAbsorbIdentityHolds` and
`Breakdown.CertCell.Assembly.splitIdentities_of_tail` are in
`NavierStokes.Unforced.CertCell.AssemblyPotentialStageLeaf`. The expansion of the projection
in the basis of the cell comes from `NavierStokes.Unforced.FracCell.LowVelocityExpansion`.
`NavierStokes.Unforced.CertCell.AssemblyPotentialLink` passes `splitIdentities_holds` to
`Breakdown.CertCell.Assembly.potentialStage_of_parts`.

The module uses the shared lemmas `Breakdown.CellCert.CellAnalysis.RectSquare` of
`NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis`.

## What stays open

`TrueFieldRegular`, `LowTailSplit` and `PotentialConditions` remain hypotheses of
`SplitIdentitiesHolds`. Inside the module nothing is left open.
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

theorem scalarReg_lw_sq {B : CellBox} (hB : IsCellBox B) {F : ℝ × ℝ → ℂ} (hF : CellCert.CellAnalysis.RectSquare B F) :
    IntegrableOn (fun p => B.lineWeight p.1 * ‖F p‖ ^ 2) B.rect := by
  obtain ⟨κ, hκ, hw⟩ := CellCert.CellAnalysis.weight_le B hB
  have hm : AEStronglyMeasurable (fun p => B.lineWeight p.1 * ‖F p‖ ^ 2) (volume.restrict B.rect) :=
    ((CellCert.CellAnalysis.lineWeight_cont B).comp continuous_fst).aestronglyMeasurable.mul (hF.1.norm.pow 2)
  refine (hF.2.const_mul κ).mono' hm ((ae_restrict_iff' (CellCert.CellAnalysis.rect_meas B)).2 (Filter.Eventually.of_forall fun p hp => ?_))
  obtain ⟨h0, h1⟩ := hw p hp
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (sq_nonneg _))]
  have := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖F p‖)
  linarith

theorem scalarReg_lw_mul {B : CellBox} (hB : IsCellBox B) {F : ℝ × ℝ → ℂ} (hF : CellCert.CellAnalysis.RectSquare B F) :
    IntegrableOn (fun p => (B.lineWeight p.1 : ℂ) * F p) B.rect := by
  have h1 : IntegrableOn (fun p => B.lineWeight p.1) B.rect :=
    ((CellCert.CellAnalysis.lineWeight_cont B).comp continuous_fst).continuousOn.integrableOn_compact (CellCert.CellAnalysis.rect_compact B)
  have h2 := scalarReg_lw_sq hB hF
  obtain ⟨κ, hκ, hw⟩ := CellCert.CellAnalysis.weight_le B hB
  have hm : AEStronglyMeasurable (fun p => (B.lineWeight p.1 : ℂ) * F p) (volume.restrict B.rect) :=
    (Complex.continuous_ofReal.comp ((CellCert.CellAnalysis.lineWeight_cont B).comp continuous_fst)).aestronglyMeasurable.mul hF.1
  refine (h1.add h2).mono' hm ((ae_restrict_iff' (CellCert.CellAnalysis.rect_meas B)).2 (Filter.Eventually.of_forall fun p hp => ?_))
  obtain ⟨h0, -⟩ := hw p hp
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
  have : ‖F p‖ ≤ 1 + ‖F p‖ ^ 2 := by nlinarith [sq_nonneg (‖F p‖ - 1), norm_nonneg (F p)]
  have := mul_le_mul_of_nonneg_left this h0
  simp only [Pi.add_apply]
  linarith

theorem scalarReg_sub {B : CellBox} (hB : IsCellBox B) {F G : ℝ × ℝ → ℂ} (hF : CellCert.CellAnalysis.RectSquare B F) (hG : CellCert.CellAnalysis.RectSquare B G) :
    CellCert.CellAnalysis.RectSquare B (fun p => F p - G p) := by
  refine ⟨hF.1.sub hG.1, ?_⟩
  have hm : AEStronglyMeasurable (fun p => p.1 * ‖F p - G p‖ ^ 2) (volume.restrict B.rect) :=
    continuous_fst.aestronglyMeasurable.mul ((hF.1.sub hG.1).norm.pow 2)
  refine ((hF.2.const_mul 2).add (hG.2.const_mul 2)).mono' hm
    ((ae_restrict_iff' (CellCert.CellAnalysis.rect_meas B)).2 (Filter.Eventually.of_forall fun p hp => ?_))
  have h0 := CellCert.CellAnalysis.fst_nonneg B hB hp
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (sq_nonneg _))]
  have := mul_le_mul_of_nonneg_left (norm_sub_sq_le_two_mul (F p) (G p)) h0
  simp only [Pi.add_apply]
  linarith

theorem scalarReg_of_continuous {B : CellBox} {F : ℝ × ℝ → ℂ} (hF : Continuous F) : CellCert.CellAnalysis.RectSquare B F := by
  refine ⟨hF.aestronglyMeasurable, ?_⟩
  have : Continuous (fun p : ℝ × ℝ => p.1 * ‖F p‖ ^ 2) := by fun_prop
  exact this.continuousOn.integrableOn_compact (CellCert.CellAnalysis.rect_compact B)

theorem proj_expand' {B : CellBox} (hB : IsCellBox B) {Bs : CellBases} (hBs : IsCellBases B Bs)
    {F : ℝ × ℝ → ℂ} (hF : CellCert.CellAnalysis.RectSquare B F) (Q : ℕ) (p : ℝ × ℝ) :
    B.proj Q Q F p = ∑ i ∈ Finset.range (Q + 1), ∑ l ∈ Finset.range (Q + 1),
      Bs.coef B F i l * CellCert.CellEnergy.basisC Bs i l p :=
  CellCert.CellEnergy.LowVelocityExpansion.Internal.proj_expand B hBs (scalarReg_lw_mul hB hF) Q Q p

theorem proj_continuous {B : CellBox} (hB : IsCellBox B) {Bs : CellBases} (hBs : IsCellBases B Bs)
    {F : ℝ × ℝ → ℂ} (hF : CellCert.CellAnalysis.RectSquare B F) (Q : ℕ) : Continuous (B.proj Q Q F) := by
  have e : B.proj Q Q F = fun p => ∑ i ∈ Finset.range (Q + 1), ∑ l ∈ Finset.range (Q + 1),
      Bs.coef B F i l * CellCert.CellEnergy.basisC Bs i l p :=
    funext (proj_expand' hB hBs hF Q)
  rw [e]
  unfold CellCert.CellEnergy.basisC CellCert.CellEnergy.basisFn CellBases.radialPoly
    CellBases.heightPoly
  fun_prop

theorem coef_sub {B : CellBox} (hB : IsCellBox B) (Bs : CellBases) {F G : ℝ × ℝ → ℂ} (hF : CellCert.CellAnalysis.RectSquare B F)
    (hG : CellCert.CellAnalysis.RectSquare B G) (i l : ℕ) :
    Bs.coef B (fun p => F p - G p) i l = Bs.coef B F i l - Bs.coef B G i l := by
  unfold CellBases.coef
  have hc : ContinuousOn (fun p : ℝ × ℝ => ((Bs.radialPoly i p.1 * Bs.heightPoly l p.2 : ℝ) : ℂ)) B.rect := by
    unfold CellBases.radialPoly CellBases.heightPoly
    fun_prop
  have i1 := (scalarReg_lw_mul hB hF).mul_continuousOn hc (CellCert.CellAnalysis.rect_compact B)
  have i2 := (scalarReg_lw_mul hB hG).mul_continuousOn hc (CellCert.CellAnalysis.rect_compact B)
  rw [← integral_sub i1 i2]
  congr 1
  funext p
  ring

/-- On a valid cell box `B` with valid bases, the projection `B.proj Q Q` of a difference of two
functions is the difference of their projections. The functions satisfy
`CellCert.CellAnalysis.RectSquare B`: each `F` is almost everywhere strongly measurable on the
rectangle and `r |F|²` is integrable there. -/
theorem proj_sub {B : CellBox} (hB : IsCellBox B) {Bs : CellBases} (hBs : IsCellBases B Bs)
    {F G : ℝ × ℝ → ℂ} (hF : CellCert.CellAnalysis.RectSquare B F) (hG : CellCert.CellAnalysis.RectSquare B G) (Q : ℕ) :
    B.proj Q Q (fun p => F p - G p) = fun p => B.proj Q Q F p - B.proj Q Q G p := by
  funext p
  rw [proj_expand' hB hBs (scalarReg_sub hB hF hG), proj_expand' hB hBs hF, proj_expand' hB hBs hG,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [coef_sub hB Bs hF hG]
  ring

/-- On a valid cell box `B` with valid bases, the weighted square of a function minus its projection
is integrable on the rectangle. That is, `B.lineWeight p.1 * ‖F p - B.proj Q Q F p‖ ^ 2` is
integrable on the rectangle of `B` for every `F` with `CellCert.CellAnalysis.RectSquare B F` and
every `Q`. -/
theorem tail_sq_integrable {B : CellBox} (hB : IsCellBox B) {Bs : CellBases} (hBs : IsCellBases B Bs)
    {F : ℝ × ℝ → ℂ} (hF : CellCert.CellAnalysis.RectSquare B F) (Q : ℕ) :
    IntegrableOn (fun p => B.lineWeight p.1 * ‖F p - B.proj Q Q F p‖ ^ 2) B.rect :=
  scalarReg_lw_sq hB (scalarReg_sub hB hF (scalarReg_of_continuous (proj_continuous hB hBs hF Q)))

end Internal

namespace Internal

theorem scalarReg_component {B : CellBox} (hB : IsCellBox B) {U : ℝ × ℝ → Fin 12 → ℂ} (hU : ProfileReg B.rect U)
    (j : Fin 12) : CellCert.CellAnalysis.RectSquare B (fun p => U p j) := by
  refine ⟨hU.1 j, ?_⟩
  have hm : AEStronglyMeasurable (fun p => p.1 * ‖U p j‖ ^ 2) (volume.restrict B.rect) :=
    continuous_fst.aestronglyMeasurable.mul ((hU.1 j).norm.pow 2)
  refine hU.2.mono' hm ((ae_restrict_iff' (CellCert.CellAnalysis.rect_meas B)).2 (Filter.Eventually.of_forall fun p hp => ?_))
  have h0 := CellCert.CellAnalysis.fst_nonneg B hB hp
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (sq_nonneg _))]
  have hs : ‖U p j‖ ^ 2 ≤ ∑ i, ‖U p i‖ ^ 2 :=
    Finset.single_le_sum (f := fun i => ‖U p i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  exact mul_le_mul_of_nonneg_left hs h0

variable {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D)

/-- For one resolved mode, the absorbed amount of its tail is the three constants times the tail
norms. On a valid mesh, under `CellCalculusConditions`, if the profile of the mode satisfies
`ProfileReg` on the cell, the integral of the line weight times the absorb density of the tail
equals `curlAbsorb * tailCurlSq + strainAbsorb * tailStrainSq + velocityAbsorb * tailVelSq`. The
proof unfolds the tail component by component, uses `proj_sub` to see that the curl of the tail is
the tail of the curl, and integrates the three sums with `tail_sq_integrable`. -/
theorem tail_absorb_mode (hM : IsCellMesh D.mesh) (hcc : CellCalculusConditions D R) (K : Fin D.mesh.count)
    (ι : ℤ × ℤ) (hι : ι ∈ D.mesh.resolved K) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (hP : ProfileReg (D.mesh.box K).rect (fun p => bandProfile D ι v G p)) :
    ∫ p in (D.mesh.box K).rect, (D.mesh.box K).lineWeight p.1 *
        ((R.leaves K).curlAbsorb ι * curlSq (strainOfVec (tailProfiles D R K v G ι p))
          + (R.leaves K).strainAbsorb ι * sumSq (strainOfVec (tailProfiles D R K v G ι p))
          + (R.leaves K).velocityAbsorb ι * vecSq (velOf (tailProfiles D R K v G ι p)))
      = (R.leaves K).curlAbsorb ι * tailCurlSq D R K ι G + (R.leaves K).strainAbsorb ι * tailStrainSq D R K ι G
          + (R.leaves K).velocityAbsorb ι * tailVelSq D R K ι v := by
  have hB := hM.box_valid K
  have hsm := CellCert.CellAnalysis.rect_meas (D.mesh.box K)
  obtain ⟨_, _, _, _, hL⟩ := (hcc.layouts_valid K).layout_valid ι hι
  have hBs := hL.bases_valid
  set Q := ((R.layouts K).layout ι).degCoef with hQ
  set B := D.mesh.box K with hBdef
  have hg : ∀ a b : Fin 3, CellCert.CellAnalysis.RectSquare B (fun p => gradAt D.azimuthOrder ι G a b p) := by
    intro a b
    have h := scalarReg_component hB hP ⟨3 * a.val + b.val, by omega⟩
    have e : (fun p => gradAt D.azimuthOrder ι G a b p) = fun p => bandProfile D ι v G p ⟨3 * a.val + b.val, by omega⟩ :=
      funext fun p => gradAt_eq_profile D ι v G a b p
    rw [e]
    exact h
  have hw : ∀ a : Fin 3, CellCert.CellAnalysis.RectSquare B (fun p => velAt D.azimuthOrder ι v a p) := by
    intro a
    have h := scalarReg_component hB hP ⟨9 + a.val, by omega⟩
    have e : (fun p => velAt D.azimuthOrder ι v a p) = fun p => bandProfile D ι v G p ⟨9 + a.val, by omega⟩ :=
      funext fun p => velAt_eq_profile D ι v G a p
    rw [e]
    exact h
  have hcurlfun : ∀ i : Fin 3, ∃ a b a' b' : Fin 3, (fun p => curlComp (gradArray D.azimuthOrder ι G p) i)
      = (fun p => gradAt D.azimuthOrder ι G a b p - gradAt D.azimuthOrder ι G a' b' p) ∧
      ∀ s : Fin 3 → Fin 3 → ℂ, curlComp s i = s a b - s a' b' := by
    intro i
    fin_cases i
    · exact ⟨2, 1, 1, 2, funext fun p => (CellCert.CellAnalysis.curlComp_eq _).1, fun s => (CellCert.CellAnalysis.curlComp_eq s).1⟩
    · exact ⟨0, 2, 2, 0, funext fun p => (CellCert.CellAnalysis.curlComp_eq _).2.1, fun s => (CellCert.CellAnalysis.curlComp_eq s).2.1⟩
    · exact ⟨1, 0, 0, 1, funext fun p => (CellCert.CellAnalysis.curlComp_eq _).2.2, fun s => (CellCert.CellAnalysis.curlComp_eq s).2.2⟩
  have hc : ∀ i : Fin 3, CellCert.CellAnalysis.RectSquare B (fun p => curlComp (gradArray D.azimuthOrder ι G p) i) := by
    intro i
    obtain ⟨a, b, a', b', e, -⟩ := hcurlfun i
    rw [e]
    exact scalarReg_sub hB (hg a b) (hg a' b')
  have hcurl : ∀ (i : Fin 3) (p : ℝ × ℝ),
      curlComp (fun a b => gradAt D.azimuthOrder ι G a b p - B.proj Q Q (fun p' => gradAt D.azimuthOrder ι G a b p') p) i
        = curlComp (gradArray D.azimuthOrder ι G p) i
          - B.proj Q Q (fun p' => curlComp (gradArray D.azimuthOrder ι G p') i) p := by
    intro i p
    obtain ⟨a, b, a', b', e, hs⟩ := hcurlfun i
    rw [e, proj_sub hB hBs (hg a b) (hg a' b'), hs, hs]
    simp only [gradArray]
    ring
  have htl : ∀ p, tailProfiles D R K v G ι p = tailProfile D R K ι v G p := by
    intro p
    unfold tailProfiles restrictTo
    rw [ite_eq_left (Finset.mem_coe.2 hι)]
  have iC : ∀ i : Fin 3, Integrable (fun p => B.lineWeight p.1 *
      ‖curlComp (gradArray D.azimuthOrder ι G p) i - B.proj Q Q (fun p' => curlComp (gradArray D.azimuthOrder ι G p') i) p‖ ^ 2)
      (volume.restrict B.rect) := fun i => tail_sq_integrable hB hBs (hc i) Q
  have iS : ∀ a b : Fin 3, Integrable (fun p => B.lineWeight p.1 *
      ‖gradAt D.azimuthOrder ι G a b p - B.proj Q Q (fun p' => gradAt D.azimuthOrder ι G a b p') p‖ ^ 2)
      (volume.restrict B.rect) := fun a b => tail_sq_integrable hB hBs (hg a b) Q
  have iV : ∀ a : Fin 3, Integrable (fun p => B.lineWeight p.1 *
      ‖velAt D.azimuthOrder ι v a p - B.proj (Q - 1) (Q - 1) (fun p' => velAt D.azimuthOrder ι v a p') p‖ ^ 2)
      (volume.restrict B.rect) := fun a => tail_sq_integrable hB hBs (hw a) (Q - 1)
  have sC := integral_finsetSum (μ := volume.restrict B.rect) Finset.univ (fun i _ => iC i)
  have sV := integral_finsetSum (μ := volume.restrict B.rect) Finset.univ (fun a _ => iV a)
  have sS : ∫ p in B.rect, ∑ a : Fin 3, ∑ b : Fin 3, B.lineWeight p.1 *
        ‖gradAt D.azimuthOrder ι G a b p - B.proj Q Q (fun p' => gradAt D.azimuthOrder ι G a b p') p‖ ^ 2
      = ∑ a : Fin 3, ∑ b : Fin 3, ∫ p in B.rect, B.lineWeight p.1 *
        ‖gradAt D.azimuthOrder ι G a b p - B.proj Q Q (fun p' => gradAt D.azimuthOrder ι G a b p') p‖ ^ 2 := by
    rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => iS a b))]
    exact Finset.sum_congr rfl (fun a _ => integral_finsetSum _ (fun b _ => iS a b))
  have iCs := integrable_finsetSum (μ := volume.restrict B.rect) Finset.univ (fun i _ => iC i)
  have iVs := integrable_finsetSum (μ := volume.restrict B.rect) Finset.univ (fun a _ => iV a)
  have iSs : Integrable (fun p => ∑ a : Fin 3, ∑ b : Fin 3, B.lineWeight p.1 *
      ‖gradAt D.azimuthOrder ι G a b p - B.proj Q Q (fun p' => gradAt D.azimuthOrder ι G a b p') p‖ ^ 2)
      (volume.restrict B.rect) := integrable_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => iS a b))
  calc ∫ p in B.rect, B.lineWeight p.1 *
        ((R.leaves K).curlAbsorb ι * curlSq (strainOfVec (tailProfiles D R K v G ι p))
          + (R.leaves K).strainAbsorb ι * sumSq (strainOfVec (tailProfiles D R K v G ι p))
          + (R.leaves K).velocityAbsorb ι * vecSq (velOf (tailProfiles D R K v G ι p)))
      = ∫ p in B.rect, ((R.leaves K).curlAbsorb ι * ∑ i : Fin 3, B.lineWeight p.1 *
            ‖curlComp (gradArray D.azimuthOrder ι G p) i
              - B.proj Q Q (fun p' => curlComp (gradArray D.azimuthOrder ι G p') i) p‖ ^ 2
          + (R.leaves K).strainAbsorb ι * ∑ a : Fin 3, ∑ b : Fin 3, B.lineWeight p.1 *
            ‖gradAt D.azimuthOrder ι G a b p - B.proj Q Q (fun p' => gradAt D.azimuthOrder ι G a b p') p‖ ^ 2
          + (R.leaves K).velocityAbsorb ι * ∑ a : Fin 3, B.lineWeight p.1 *
            ‖velAt D.azimuthOrder ι v a p - B.proj (Q - 1) (Q - 1) (fun p' => velAt D.azimuthOrder ι v a p') p‖ ^ 2) := by
        refine setIntegral_congr_fun hsm (fun p _ => ?_)
        simp only [htl, tailProfile, strainOfVec_pairVec, velOf_pairVec]
        simp only [← hQ, ← hBdef]
        simp only [curlSq, sumSq, vecSq, hcurl]
        simp only [Fin.sum_univ_three]
        ring
    _ = (R.leaves K).curlAbsorb ι * tailCurlSq D R K ι G + (R.leaves K).strainAbsorb ι * tailStrainSq D R K ι G
          + (R.leaves K).velocityAbsorb ι * tailVelSq D R K ι v := by
        rw [integral_add, integral_add, integral_const_mul, integral_const_mul, integral_const_mul, sC, sS, sV]
        all_goals first
          | rfl
          | exact iCs.const_mul _
          | exact iSs.const_mul _
          | exact iVs.const_mul _
          | exact (iCs.const_mul _).add (iSs.const_mul _)

end Internal

open _root_.Breakdown.CertCell.Assembly.Internal in
/-- The absorb amount of the tails is the sum of the absorb constants times the tail norms. This is
the proposition `TailAbsorbIdentityHolds`: for a valid mesh, under `CellCalculusConditions` and
`TrueFieldRegular`, for every cell tuple, `alAmount` of `tailProfiles` equals the sum over the
resolved modes of `curlAbsorb * tailCurlSq + strainAbsorb * tailStrainSq + velocityAbsorb *
tailVelSq`. The proof applies `tail_absorb_mode` to each resolved mode, with the regularity of its
profile from `TrueFieldRegular`. -/
theorem tailAbsorbIdentity_holds : TailAbsorbIdentityHolds := by
  intro k C nE nM D R hM hcc htf K q v G H g κ F Pg ht
  have hprof := (htf.1 K q v G H g κ F Pg ht).1
  unfold alAmount
  refine Finset.sum_congr rfl (fun ι hι => ?_)
  exact tail_absorb_mode D R hM hcc K ι hι v G (hprof ι)

/-- The three split identities of the potential stage hold: the proposition `SplitIdentitiesHolds`.
They are the split of the charge of the unresolved modes into `stretchChargeAmount` and
`chargeSurplus`, the split of the leaf pairing of the true profiles, and the identity for the absorb
amount of the tails, under `PotentialConditions`, `LowTailSplit` and regular data. The proof is
`splitIdentities_of_tail` applied to `tailAbsorbIdentity_holds`. -/
theorem splitIdentities_holds : SplitIdentitiesHolds :=
  splitIdentities_of_tail tailAbsorbIdentity_holds

end Assembly

end CertCell

end Breakdown
