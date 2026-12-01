/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyPotentialSharp
public import NavierStokes.Unforced.CertCell.AssemblyPotentialExpand
public import NavierStokes.Unforced.CertCell.AssemblyPotentialStageCharge
import PDE.Analysis.MeasureTheory.Integral
import PDE.Analysis.MeasureTheory.Measurability

/-!
# Sums over the modes and integrals over a cell commute in the sharp stage

The sharp stage adds pointwise inequalities over infinitely many modes and integrates over the cell,
so the series must converge and sum and integral must commute. The main result is
`Breakdown.CertCell.Assembly.Internal.Sharp.sharpRegular`: the proposition `SharpRegularStatement`
holds, under `AssemblyRegular`, `TrueFieldRegular`, `PotentialConditions` and `LowTailSplit`.
`NavierStokes.Unforced.CertCell.AssemblyPotentialSharpLink` feeds it into
`Breakdown.CertCell.Assembly.Internal.Sharp.sharpStageHolds_of`.

## Motivation

The sharp stage of the bound for one cell adds pointwise inequalities over infinitely many
modes and integrates the result over the cell. Do the series converge, are the terms
integrable, and may the sum and the integral be exchanged? This module proves that they do. It
serves the cell calculus of the chain from a cell system (question `unforced`): the potential
stage of the assembly of the form of one cell.

## The idea

Fix a cell and a perturbation with its right side and pressure (a cell tuple, `IsCellTuple`).
Each mode in time and angle has a profile on the cell: twelve complex amplitudes, nine of the
gradient and three of the velocity, as functions of `(r, z)`. Let `X_ι` be the profile of the
mode `ι` minus the polynomial part that the upper part of the cell state assigns to it
(`otherAt`). The hypothesis `TrueFieldRegular` gives that `r |profile_ι|²` is integrable on the
cell and that the integrals are summable over `ι`; the same holds for `X`. Every term of the
sharp stage is bounded by a constant times `r |X_ι|²` or `r |profile_ι|²`, and the constant does
not depend on `ι`, because the charges and the leaf matrices are bounded on the cell. A general
lemma finishes: if `∑_ι ∫ |f_ι|` is finite, then `∑_ι f_ι` converges almost everywhere, is
integrable, and `∫ ∑_ι f_ι = ∑_ι ∫ f_ι`.

## Main results

* **all** `Breakdown.CertCell.Assembly.Internal.Sharp.sharpRegular`: the proposition
  `SharpRegularStatement`. For all data, every cell and every cell tuple, under
  `AssemblyRegular`, `TrueFieldRegular`, `PotentialConditions` and `LowTailSplit`: at almost
  every point of the cell the series over the modes of `|X_ι|²`, of the charge terms and of the
  stretch terms converge; for each resolved mode the leaf, box and absorption terms of `X` are
  integrable; the sum of the charge terms is integrable with integral `stretchChargeAmount`; the
  sum of the stretch terms is integrable with integral `trueStretch` of `X` with itself.
* **all** `Breakdown.CertCell.Assembly.Internal.SharpRegularity.charge_piece`: for a valid mesh
  and regular entry charges, if every mode profile is measurable and `r |profile_ι|²` is
  integrable on the cell, there is one constant `Mc` such that every charge term is integrable
  and `∫ |chargeTerm_ι| ≤ Mc ∫ r |profile_ι|²`.
* **all** `Breakdown.CertCell.Assembly.Internal.SharpRegularity.leaf_coupling`: under
  `AssemblyRegular` the leaf matrix of a mode on a valid cell is measurable and bounded, in the
  form `CouplingOK` that the lemmas on pair terms ask for.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.SharpRegularity.weighted_quad_integrable`:
  if `|w(r)| ≤ κ r` on a measurable set and `r |X|²` is integrable there, then
  `w(r) (a |curl X|² + b |∇X|² + c |v_X|²)` is integrable there.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.SharpRegularity.quad_abs_le`:
  `|a |curl U|² + b |∇U|² + c |v_U|²| ≤ (2|a| + |b| + |c|) |U|²` for `U` in `ℂ¹²`.

And 4 further lemmas: `|curl s|² ≥ 0`, the measurability of a continuous function of a
measurable profile, and a bound and the measurability of the line weight of a cell box.

## Relations

The proposition `Breakdown.CertCell.Assembly.Internal.Sharp.SharpRegularStatement` and the terms
`chargeTerm`, `stretchTerm`, `leafCore`, `boxCore`, `absorbCore` are defined in
`NavierStokes.Unforced.CertCell.AssemblyPotentialSharp`. The module uses the integrability of
pair terms of `NavierStokes.Unforced.CertCell.AssemblyPotentialExpandPairs` and the bound
`Breakdown.CertCell.Assembly.Internal.chargeDiff_bound` of
`NavierStokes.Unforced.CertCell.AssemblyPotentialStageCharge`.
`NavierStokes.Unforced.CertCell.AssemblyPotentialSharpLink` feeds `sharpRegular` into
`Breakdown.CertCell.Assembly.Internal.Sharp.sharpStageHolds_of`, which gives
`Breakdown.CertCell.Assembly.sharpStageHolds`.

The module uses the shared lemmas `PDE.Analysis.ae_summable_integrable_integral_tsum` of
`PDE.Analysis.MeasureTheory.Integral`.

## What stays open

The regularity of the true profiles (`TrueFieldRegular`), the bounds of the charges and of the
leaf matrices (`AssemblyRegular`) and `PotentialConditions` are hypotheses. Other modules of
the cell layer derive them from the conditions of a cell system.
-/

open PDE.Analysis

@[expose] public section

open Filter Topology Matrix MeasureTheory
open scoped ENNReal

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

namespace Internal

namespace SharpRegularity

open CellCert.CellAnalysis CellCalculus Internal.StretchPairs

/-- `|a |curl U|² + b |∇U|² + c |v_U|²| ≤ (2|a| + |b| + |c|) |U|²` for `U` in `ℂ¹²`. Here `∇U` is
the gradient part of `U` (nine entries), `v_U` its velocity part (three entries), and `a`, `b`, `c`
are real. -/
theorem quad_abs_le (a b c : ℝ) (U : Fin 12 → ℂ) :
    |a * curlSq (strainOfVec U) + b * sumSq (strainOfVec U) + c * vecSq (velOf U)|
      ≤ (2 * |a| + |b| + |c|) * ∑ j, ‖U j‖ ^ 2 := by
  have h1 := CellCert.CellAnalysis.curlSq_le_two (strainOfVec U)
  have h2 := CellCert.CellAnalysis.curlSq_nonneg (strainOfVec U)
  have h3 := CellCert.CellAnalysis.sumSq_nonneg (strainOfVec U)
  have h4 := CellCert.CellAnalysis.vecSq_nonneg (velOf U)
  have h5 : sumSq (strainOfVec U) + vecSq (velOf U) = ∑ j, ‖U j‖ ^ 2 := by
    have e := CellCert.CellAnalysis.norms_pairVec (strainOfVec U) (velOf U)
    rw [Sharp.pairVec_strainOfVec] at e
    exact e.symm
  have ta : |a * curlSq (strainOfVec U)| ≤ |a| * (2 * sumSq (strainOfVec U)) := by
    rw [abs_mul, abs_of_nonneg h2]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg a)
  have tb : |b * sumSq (strainOfVec U)| = |b| * sumSq (strainOfVec U) := by
    rw [abs_mul, abs_of_nonneg h3]
  have tc : |c * vecSq (velOf U)| = |c| * vecSq (velOf U) := by
    rw [abs_mul, abs_of_nonneg h4]
  calc |a * curlSq (strainOfVec U) + b * sumSq (strainOfVec U) + c * vecSq (velOf U)|
      ≤ |a * curlSq (strainOfVec U)| + |b * sumSq (strainOfVec U)| + |c * vecSq (velOf U)| :=
        (abs_add_le _ _).trans (by linarith [abs_add_le (a * curlSq (strainOfVec U)) (b * sumSq (strainOfVec U))])
    _ ≤ (2 * |a| + |b| + |c|) * (sumSq (strainOfVec U) + vecSq (velOf U)) := by
        rw [tb, tc]
        nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c, mul_nonneg (abs_nonneg a) h4,
          mul_nonneg (abs_nonneg b) h4, mul_nonneg (abs_nonneg c) h3]
    _ = (2 * |a| + |b| + |c|) * ∑ j, ‖U j‖ ^ 2 := by rw [h5]

/-- Let `w` be measurable with `|w(r)| ≤ κ r` on a measurable set `S`, and let `X` have measurable
entries with `r |X|²` integrable on `S`. Then `w(r) (a |curl X|² + b |∇X|² + c |v_X|²)` is
integrable on `S`. Here `X` has values in `ℂ¹²`, with the gradient part `∇X` and the velocity part
`v_X`. -/
theorem weighted_quad_integrable {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {X : ℝ × ℝ → Fin 12 → ℂ}
    (hm : ∀ j, AEStronglyMeasurable (fun p => X p j) (volume.restrict S))
    (hi : IntegrableOn (fun p => p.1 * ∑ j, ‖X p j‖ ^ 2) S) {w : ℝ → ℝ} (hw : Measurable w) {κ : ℝ}
    (hwb : ∀ p ∈ S, |w p.1| ≤ κ * p.1) (a b c : ℝ) :
    IntegrableOn (fun p => w p.1 * (a * curlSq (strainOfVec (X p)) + b * sumSq (strainOfVec (X p))
      + c * vecSq (velOf (X p)))) S := by
  refine Integrable.mono' (hi.const_mul (κ * (2 * |a| + |b| + |c|))) ?_ ?_
  · have hc : Continuous (fun U : Fin 12 → ℂ => a * curlSq (strainOfVec U) + b * sumSq (strainOfVec U)
        + c * vecSq (velOf U)) :=
      ((continuous_const.mul Internal.continuous_curlSqPart).add
        (continuous_const.mul Internal.continuous_sumSqPart)).add (continuous_const.mul Internal.continuous_vecSqPart)
    exact (hw.comp measurable_fst).aestronglyMeasurable.mul (aestronglyMeasurable_continuous_comp_pi_of_forall hm hc)
  · filter_upwards [ae_restrict_mem hS] with p hp
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := hwb p hp
    have h2 := quad_abs_le a b c (X p)
    calc |w p.1| * |a * curlSq (strainOfVec (X p)) + b * sumSq (strainOfVec (X p)) + c * vecSq (velOf (X p))|
        ≤ (κ * p.1) * ((2 * |a| + |b| + |c|) * ∑ j, ‖X p j‖ ^ 2) :=
          mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
      _ = κ * (2 * |a| + |b| + |c|) * (p.1 * ∑ j, ‖X p j‖ ^ 2) := by ring

end SharpRegularity

end Internal

end Assembly

end CertCell

end Breakdown

namespace Breakdown

namespace CertCell

namespace Assembly

namespace Internal

namespace SharpRegularity

open CellCert.CellAnalysis CellCalculus Internal.StretchPairs

variable {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D)

theorem lineWeight_abs_le (B : CellBox) (hB : IsCellBox B) :
    ∃ κ : ℝ, ∀ p ∈ B.rect, |B.lineWeight p.1| ≤ κ * p.1 := by
  by_cases h : B.r₁ = 0
  · refine ⟨1, fun p hp => ?_⟩
    simp only [CellBox.lineWeight, ite_eq_left h, one_mul]
    exact (abs_of_nonneg (hB.r_order.1.trans hp.1.1)).le
  · have hr : 0 < B.r₁ := lt_of_le_of_ne hB.r_order.1 (Ne.symm h)
    refine ⟨B.r₁⁻¹, fun p hp => ?_⟩
    simp only [CellBox.lineWeight, ite_eq_right h, abs_one]
    rw [← div_eq_inv_mul, le_div_iff₀ hr, one_mul]
    exact hp.1.1

/-- Under `AssemblyRegular` the leaf matrix of a mode on a valid cell is measurable and bounded, in
the form `CouplingOK` that the lemmas on pair terms ask for. -/
theorem leaf_coupling (hAR : AssemblyRegular D R) (K : Fin D.mesh.count) (hK : IsCellBox (D.mesh.box K))
    (ι : ℤ × ℤ) :
    CouplingOK (D.mesh.box K).rect {0} (fun _ p => (R.leaves K).localMatrix ι p) := by
  choose c hc using fun (i j : Fin 12) => (hAR.leaves K ι i j).2
  refine ⟨measurableSet_Icc.prod measurableSet_Icc, fun p hp => hK.r_order.1.trans hp.1.1,
    fun _ _ i j => (hAR.leaves K ι i j).1, fun _ _ => ⟨∑ i, ∑ j, |c i j|, fun p hp i j => ?_⟩⟩
  refine ((hc i j p hp).trans (le_abs_self _)).trans ?_
  refine le_trans ?_ (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg (c i j))
    (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun j => |c i j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)

/-- If every mode profile is measurable with `r |profile_ι|²` integrable on the cell, one `Mc` gives
`∫ |chargeTerm_ι| ≤ Mc ∫ r |profile_ι|²` for all `ι`. Each charge term
`Sharp.chargeTerm D R K q v G H ι` is then integrable on the cell. Here the mesh is valid, the entry
charges are regular (`EntryChargesRegular D R`), and `profile_ι` is `bandProfile D ι v G`. -/
theorem charge_piece (hM : IsCellMesh D.mesh) (hE : EntryChargesRegular D R) (K : Fin D.mesh.count)
    (q : Fin k → ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (hreg : ∀ ι, (∀ j, AEStronglyMeasurable (fun p => bandProfile D ι v G p j) (volume.restrict (D.mesh.box K).rect)) ∧
      IntegrableOn (fun p => p.1 * ∑ j, ‖bandProfile D ι v G p j‖ ^ 2) (D.mesh.box K).rect) :
    ∃ Mc : ℝ, ∀ ι, IntegrableOn (Sharp.chargeTerm D R K q v G H ι) (D.mesh.box K).rect ∧
      ∫ p in (D.mesh.box K).rect, ‖Sharp.chargeTerm D R K q v G H ι p‖
        ≤ Mc * ∫ p in (D.mesh.box K).rect, p.1 * ∑ j, ‖bandProfile D ι v G p j‖ ^ 2 := by
  obtain ⟨c, hc⟩ := hE.bounded K
  set Mc := 14 * (|c| + |c⁻¹| + 1) ^ 3 with hMcdef
  have hMc0 : 0 ≤ Mc := by positivity
  have hS := CellCert.CellAnalysis.rect_meas (D.mesh.box K)
  have hpos : ∀ p ∈ (D.mesh.box K).rect, 0 ≤ p.1 := fun p hp => CellCert.CellAnalysis.fst_nonneg _ (hM.box_valid K) hp
  have hnn : ∀ ι, 0 ≤ ∫ p in (D.mesh.box K).rect, p.1 * ∑ j, ‖bandProfile D ι v G p j‖ ^ 2 := fun ι =>
    setIntegral_nonneg hS fun p hp => mul_nonneg (hpos p hp) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨Mc, fun ι => ?_⟩
  by_cases hι : ι ∈ D.mesh.resolved K
  · have e : Sharp.chargeTerm D R K q v G H ι = fun _ => 0 := funext fun p => by simp [Sharp.chargeTerm, hι]
    rw [e]
    refine ⟨integrableOn_zero, ?_⟩
    simp only [norm_zero, integral_zero]
    exact mul_nonneg hMc0 (hnn ι)
  · have e : Sharp.chargeTerm D R K q v G H ι = fun p => Internal.chargeDiff D R K ι v G p * p.1 :=
      funext fun p => by simp only [Sharp.chargeTerm, hι, ite_false, Internal.chargeDiff_eq]
    rw [e]
    have hb : ∀ p ∈ (D.mesh.box K).rect, ‖Internal.chargeDiff D R K ι v G p * p.1‖
        ≤ Mc * (p.1 * ∑ j, ‖bandProfile D ι v G p j‖ ^ 2) := by
      intro p hp
      have h1 := (Internal.chargeDiff_bound D R K ι v G p (hc ι p hp)).1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpos p hp)]
      calc |Internal.chargeDiff D R K ι v G p| * p.1 ≤ (Mc * Internal.profileSq D ι v G p) * p.1 :=
            mul_le_mul_of_nonneg_right h1 (hpos p hp)
        _ = Mc * (p.1 * ∑ j, ‖bandProfile D ι v G p j‖ ^ 2) := by
            unfold Internal.profileSq
            ring
    have hint : IntegrableOn (fun p => Internal.chargeDiff D R K ι v G p * p.1) (D.mesh.box K).rect := by
      refine Integrable.mono' ((hreg ι).2.const_mul Mc)
        (Internal.chargeDiff_aemeasurable D R hE K ι v G (hreg ι).1) ?_
      filter_upwards [ae_restrict_mem hS] with p hp
      exact hb p hp
    refine ⟨hint, ?_⟩
    rw [← integral_const_mul]
    exact setIntegral_mono_on hint.norm ((hreg ι).2.const_mul Mc) hS hb

end SharpRegularity

namespace Sharp

open CellCert.CellAnalysis CellCalculus Internal.StretchPairs Internal.SharpRegularity

/-- The proposition `SharpRegularStatement`. Under `AssemblyRegular`, `TrueFieldRegular`,
`PotentialConditions` and `LowTailSplit`, for every cell, every cell tuple and
`X = otherAt D R P K v G H Pg κ ζ η`: at almost every point of the cell the series over the modes of
`|X_ι|²`, of the charge terms and of the stretch terms converge, and for each resolved mode the
leaf, box and absorption terms of `X` are integrable. The sum of the charge terms is integrable with
integral `stretchChargeAmount`, and the sum of the stretch terms is integrable with integral
`trueStretch` of `X` with itself. -/
theorem sharpRegular : SharpRegularStatement := by
  intro k C nE nM D R A P states hAR hTF hchk hLT K q v G H g κ F Pg ht ζ η
  have hK : IsCellBox (D.mesh.box K) := hchk.mesh_valid.box_valid K
  have hS : MeasurableSet (D.mesh.box K).rect := measurableSet_Icc.prod measurableSet_Icc
  have h0 : ∀ p ∈ (D.mesh.box K).rect, 0 ≤ p.1 := fun p hp => hK.r_order.1.trans hp.1.1
  have hreg := hTF.1 K q v G H g κ F Pg ht
  have hGT := good_true D hTF.1 ht
  have hGU := good_upper D R K (P.potential K) (cellState D.mesh K (R.layouts K) v G H Pg κ ζ η)
  set X := otherAt D R P K v G H Pg κ ζ η with hXdef
  have hGX : Good (D.mesh.box K).rect X := good_sub h0 hS hGT hGU
  have hMc := couplingOK_rect D K hK hAR.field.model_state (P.potential K).harmonicLabels
  have hnormX : ∀ ι, ∫ p in (D.mesh.box K).rect, ‖p.1 * ∑ j, ‖X ι p j‖ ^ 2‖
      = ∫ p in (D.mesh.box K).rect, p.1 * ∑ j, ‖X ι p j‖ ^ 2 := fun ι =>
    setIntegral_congr_fun hS fun p hp => Real.norm_of_nonneg
      (mul_nonneg (h0 p hp) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  obtain ⟨hX1, -, -⟩ := ae_summable_integrable_integral_tsum (μ := volume.restrict (D.mesh.box K).rect)
    (f := fun ι p => p.1 * ∑ j, ‖X ι p j‖ ^ 2) hGX.integ (by simpa only [hnormX] using hGX.summ)
  have hXsum : ∀ᵐ p ∂(volume.restrict (D.mesh.box K).rect), Summable fun ι => cnormSq (X ι p) := by
    filter_upwards [hX1, CellCert.CellAnalysis.fst_ne_ae (D.mesh.box K)] with p hp hp1
    refine (hp.mul_left p.1⁻¹).congr fun ι => ?_
    show p.1⁻¹ * (p.1 * ∑ j, ‖X ι p j‖ ^ 2) = ∑ j, ‖X ι p j‖ ^ 2
    rw [← mul_assoc, inv_mul_cancel₀ hp1, one_mul]
  obtain ⟨Mc, hMcb⟩ := charge_piece D R hchk.mesh_valid hAR.charges K q v G H hreg.1
  have hcs : Summable fun ι => ∫ p in (D.mesh.box K).rect, ‖chargeTerm D R K q v G H ι p‖ :=
    Summable.of_nonneg_of_le (fun ι => integral_nonneg fun p => norm_nonneg _) (fun ι => (hMcb ι).2)
      (hreg.2.mul_left Mc)
  obtain ⟨hC1, hC2, hC3⟩ := ae_summable_integrable_integral_tsum (μ := volume.restrict (D.mesh.box K).rect)
    (f := fun ι => chargeTerm D R K q v G H ι) (fun ι => (hMcb ι).1) hcs
  have hsi : ∀ ι, IntegrableOn (stretchTerm D (P.potential K).harmonicLabels X ι) (D.mesh.box K).rect := fun ι =>
    integrable_finsetSum _ fun α hα => pairTerm_integrable hMc hGX hGX hα ι
  have hss : Summable fun ι => ∫ p in (D.mesh.box K).rect, ‖stretchTerm D (P.potential K).harmonicLabels X ι p‖ := by
    refine Summable.of_nonneg_of_le (fun ι => integral_nonneg fun p => norm_nonneg _) (fun ι => ?_)
      (summable_sum fun α hα => pairTerm_normSummable hMc hGX hGX hα)
    rw [← integral_finsetSum _ fun α hα => (pairTerm_integrable hMc hGX hGX hα ι).norm]
    exact integral_mono (hsi ι).norm (integrable_finsetSum _ fun α hα => (pairTerm_integrable hMc hGX hGX hα ι).norm)
      fun p => norm_sum_le _ _
  obtain ⟨hT1, hT2, -⟩ := ae_summable_integrable_integral_tsum (μ := volume.restrict (D.mesh.box K).rect)
    (f := fun ι => stretchTerm D (P.potential K).harmonicLabels X ι) hsi hss
  refine ⟨?_, ?_, hC2, ?_, hT2, pairSum_integral hMc hGX hGX⟩
  · filter_upwards [hXsum, hC1, hT1] with p h1 h2 h3
    exact ⟨h1, h2, h3⟩
  · intro ι hι
    have hlc := pairTerm_integrable (leaf_coupling D R hAR K hK ι) hGX hGX (Finset.mem_singleton_self 0) ι
    have eL : leafCore D R K X ι = pairTerm (fun _ p => (R.leaves K).localMatrix ι p) X X 0 ι := by
      funext p
      simp only [leafCore, pairTerm, sub_zero]
    refine ⟨eL ▸ hlc, ?_, ?_⟩
    · have h := weighted_quad_integrable hS (hGX.meas ι) (hGX.integ ι) (w := id) measurable_id (κ := 1)
        (fun p hp => by rw [id, one_mul, abs_of_nonneg (h0 p hp)])
        ((R.leaves K).boxPairCurl ι) ((R.leaves K).boxPairStrain ι) ((R.leaves K).boxPairVelocity ι)
      exact h
    · obtain ⟨κw, hκw⟩ := lineWeight_abs_le (D.mesh.box K) hK
      have h := weighted_quad_integrable hS (hGX.meas ι) (hGX.integ ι) (w := (D.mesh.box K).lineWeight)
        (CellCert.CellAnalysis.lw_meas _) (κ := κw) hκw
        ((R.leaves K).curlAbsorb ι) ((R.leaves K).strainAbsorb ι) ((R.leaves K).velocityAbsorb ι)
      exact h
  · rw [hC3]
    unfold stretchChargeAmount
    refine tsum_congr fun ι => ?_
    by_cases hι : ι ∈ D.mesh.resolved K
    · simp [chargeTerm, hι]
    · simp [chargeTerm, hι]

end Sharp

end Internal

end Assembly

end CertCell

end Breakdown
