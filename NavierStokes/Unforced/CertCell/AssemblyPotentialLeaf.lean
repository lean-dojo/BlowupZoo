/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyPotentialLeafParts

/-!
# Resolved modes: the split into polynomial part and tail, and the leaf inequality

Each resolved mode of a cell splits into a polynomial part, given by finitely many data in the state
of the cell, and a tail. The main result is `Breakdown.CertCell.Assembly.leafSplit_holds`, the leaf
inequality: under `CellCalculusConditions`, `leafPair(true, true) + boxAmount - leafPair(low, low)`
is at most `resolvedAmount - (energyBudget + tailCredit)`.
`Breakdown.CertCell.Assembly.lowTailSplit_holds` is the split itself, and
`Breakdown.CertCell.Assembly.potentialStageHolds_of` uses both.

## Motivation

The state of a cell stores finitely many data of each resolved mode. The potential stage
needs two facts about them: that the profile built from the state is the polynomial part of
the true mode, and that the density of the mode on the cell pays for the leaf terms. This
module proves both, two of the thirteen parts of the potential stage. It serves the cell
layer (question `unforced`), in the assembly of the form of one cell.

## The idea

For a resolved mode the gradient profile built from the state is the projection of the true
gradient mode onto polynomials of the degree of the layout, and the velocity profile is the
projection of the true velocity mode onto polynomials of one degree less. The tail is the
difference. So the true profile is the low profile plus the tail profile almost everywhere
on the cell. The leaf values of a cell are constants and a local matrix `L_ι(p)` such that,
at each point, `r Re ⟨U, L_ι U⟩` plus `r` times the box penalty plus the two floors times
`r |∇²u_ι|²` and `r |∇ curl u_ι|²` is at most `r` times the density of the mode. Integration
over the cell and the sum over the resolved modes give the leaf inequality: the leaf pairing
of the true profiles plus the box amount, minus the leaf pairing of the low profiles, is at
most the resolved amount minus the energy budget and the tail credit.

## Main results

* **all** `Breakdown.CertCell.Assembly.lowTailSplit_holds`: the proposition
  `LowTailSplitHolds`. For regular data with `CellCalculusConditions`, for every cell tuple
  and every resolved mode, almost everywhere on the cell the true profile equals the low
  profile of the cell state plus the tail profile.
* **all** `Breakdown.CertCell.Assembly.leafSplit_holds`: the proposition `LeafSplitHolds`.
  For regular data with finite pieces and `CellCalculusConditions`, for every cell tuple,
  `leafPair(true, true) + boxAmount - leafPair(low, low)` is at most
  `resolvedAmount - (energyBudget + tailCredit)`.
* **all** `Breakdown.CertCell.Assembly.Internal.PotentialLeaf.leaf_point`: the pointwise
  inequality for a resolved mode, from `IsLeafValues`.
* **all** `Breakdown.CertCell.Assembly.Internal.PotentialLeaf.leaf_key`: its integral over
  the cell, for a cell tuple.
* **all** `Breakdown.CertCell.Assembly.Internal.PotentialLeaf.leaf_low`: the term of the
  energy budget with the local matrix equals the leaf pairing of the low profile of the
  state.

## Relations

The two propositions are stated in `NavierStokes.Unforced.CertCell.AssemblyPotentialParts`.
The proofs use the projection identities and the integrability lemmas of
`NavierStokes.Unforced.CertCell.AssemblyPotentialLeafParts`.
`NavierStokes.Unforced.CertCell.AssemblyPotentialLink` passes both theorems to
`Breakdown.CertCell.Assembly.potentialStage_of_parts`.
`NavierStokes.Unforced.CertCell.CellLayerClosed` passes
`Breakdown.CertCell.Assembly.lowTailSplit_holds` to the pairing stage, and
`NavierStokes.Unforced.CertCell.CellLayerResidualClosed` imports the module.

## What stays open

That the leaf values bound the densities of the resolved modes from below (`IsLeafValues`,
a field of `CellCalculusConditions`) is a hypothesis. It is a condition of a cell system.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ComplexOrder

noncomputable section

namespace Breakdown.CertCell.Assembly

open CellCert CellCert.CellAnalysis CellCert.CellFormula CellCert.CellEnergy CellCalculus

namespace Internal.PotentialLeaf

section Leaf

variable {k : ℕ} {C : Type} {nE nM : ℕ} {D : CellLayerData k C nE nM} {R : CellCalculusEntry D}
  {K : Fin D.mesh.count} {q : Fin k → ℝ} {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)}
  {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {g : ℝ → Space → Space} {κ : Fin k → ℝ}
  {Fs Pg : ℝ → Space → Space}

/-- For a resolved mode `ι` and a point `p` of a valid cell, `r` times the leaf terms of `ι` is at
most `r` times `D.labelDensity q v G H ι p`, with `r = p.1`. The leaf terms are the real part of
`sesq12` of `(R.leaves K).localMatrix ι p` at the true profile, the box penalty, and the floors
`hessFloor ι` and `curlHessFloor ι` times `slopeSq` and `curlSlopeSq`. The hypothesis is
`IsLeafValues` for the leaf values `R.leaves K`. -/
theorem leaf_point (hK : IsCellBox (D.mesh.box K))
    (hLT : IsLeafValues (D.mesh.box K) (D.mesh.resolved K)
      (fun ι p => ModeCoefficients.ofPieces (D.pieces q) (D.cert.period q) (D.bounds q) D.cert.weightFn
        D.azimuthOrder ι p) (D.charges (some K)) (R.leaves K))
    {ι : ℤ × ℤ} (hι : ι ∈ D.mesh.resolved K) (p : ℝ × ℝ) (hp : p ∈ (D.mesh.box K).rect) :
    p.1 * (sesq12 ((R.leaves K).localMatrix ι p) (trueProfiles D v G ι p) (trueProfiles D v G ι p)).re
        + p.1 * (R.leaves K).boxPenalty ι (gradArray D.azimuthOrder ι G p) (velArray D.azimuthOrder ι v p)
        + (R.leaves K).hessFloor ι * (p.1 * slopeSq D.azimuthOrder ι H p)
        + (R.leaves K).curlHessFloor ι * (p.1 * curlSlopeSq D.azimuthOrder ι H p)
      ≤ D.labelDensity q v G H ι p * p.1 := by
  rcases (hK.r_order.1.trans hp.1.1).eq_or_lt with h | h
  · rw [← h]
    simp
  · obtain ⟨n1, n2, n3, n4, n5⟩ := leafNorms_holds D.azimuthOrder ι v G H p h
    have hd := leafDensityLower_holds _ hK _ _ _ _ hLT ι hι p hp (Real.sqrt (slopeSq D.azimuthOrder ι H p))
      (Real.sqrt (curlSlopeSq D.azimuthOrder ι H p)) (gradArray D.azimuthOrder ι G p) (velArray D.azimuthOrder ι v p)
    have hden : D.labelDensity q v G H ι p
        = (ModeCoefficients.ofPieces (D.pieces q) (D.cert.period q) (D.bounds q) D.cert.weightFn D.azimuthOrder ι p).value
          (Real.sqrt (slopeSq D.azimuthOrder ι H p)) (Real.sqrt (curlSlopeSq D.azimuthOrder ι H p))
          (Real.sqrt (sumSq (gradArray D.azimuthOrder ι G p))) (Real.sqrt (curlSq (gradArray D.azimuthOrder ι G p)))
          (Real.sqrt (vecSq (velArray D.azimuthOrder ι v p))) := by
      rw [← n1, ← n2, ← n3, ← n4, ← n5]
      exact ModeCoefficients.modeDensity_eq_value _ _ _ _ _ _ _ _ _ _ _ _
    have s1 : 0 ≤ slopeSq D.azimuthOrder ι H p := Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    have s2 : 0 ≤ curlSlopeSq D.azimuthOrder ι H p := Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => by positivity
    rw [Real.sq_sqrt s1, Real.sq_sqrt s2] at hd
    rw [hden]
    have hs : (sesq12 ((R.leaves K).localMatrix ι p) (trueProfiles D v G ι p) (trueProfiles D v G ι p)).re
        = sesqValue ((R.leaves K).localMatrix ι p)
          (pairVec (gradArray D.azimuthOrder ι G p) (velArray D.azimuthOrder ι v p)) := rfl
    rw [hs]
    nlinarith [mul_le_mul_of_nonneg_left hd h.le]

/-- For a resolved mode of a cell tuple, the leaf terms integrate to at most the density of the
mode. For regular data with finite pieces and `CellCalculusConditions`, the integrals over the cell
of `r Re ⟨U_ι, L_ι U_ι⟩` with the local matrix `L_ι` of the leaf and of `r` times the box penalty,
plus the two floors times the integrals of `r slopeSq` and `r curlSlopeSq`, are together at most the
integral of `labelDensity` of the mode times `r`. The proof integrates the pointwise inequality
`Breakdown.CertCell.Assembly.Internal.PotentialLeaf.leaf_point` over the cell, after checking that
every term is integrable. -/
theorem leaf_key (hA : AssemblyRegular D R) (hT : TrueFieldRegular D) (hF : CellPiecesFinite D R)
    (hC : CellCalculusConditions D R) (ht : IsCellTuple D K q v G H g κ Fs Pg) {ι : ℤ × ℤ}
    (hι : ι ∈ D.mesh.resolved K) :
    (∫ p in (D.mesh.box K).rect, p.1 * (sesq12 ((R.leaves K).localMatrix ι p)
        (trueProfiles D v G ι p) (trueProfiles D v G ι p)).re)
      + (∫ p in (D.mesh.box K).rect, p.1 *
        (R.leaves K).boxPenalty ι (gradArray D.azimuthOrder ι G p) (velArray D.azimuthOrder ι v p))
      + ((R.leaves K).hessFloor ι * ∫ p in (D.mesh.box K).rect, p.1 * slopeSq D.azimuthOrder ι H p)
      + ((R.leaves K).curlHessFloor ι * ∫ p in (D.mesh.box K).rect, p.1 * curlSlopeSq D.azimuthOrder ι H p)
    ≤ ∫ p in (D.mesh.box K).rect, D.labelDensity q v G H ι p * p.1 := by
  have hv : IsPeriodicSecondOrder v G H :=
    periodicSecondOrder_of_perturbation (Bridge.velocitySixthIntegral ⟨_, sixthPowerGradientBound_four_thirds⟩)
      Bridge.secondDerivEnergyIdentity _ _ v G H g ht.perturbation
  have hK : IsCellBox (D.mesh.box K) := hA.field.mesh_valid.box_valid K
  have hLT := hC.leaves_valid K q ht.param
  obtain ⟨hMm, c, hc⟩ := hLT.matrix_regular ι hι
  have I1 := pair_integrable hK hT ht ι hMm hc
  have I2 := box_integrable hK hT ht ι (R.leaves K)
  obtain ⟨I3, I4⟩ := slope_integrable hK D.azimuthOrder hv ι
  have I5 := density_integrable hT hF ht ι
  have e : (∫ p in (D.mesh.box K).rect, (p.1 * (sesq12 ((R.leaves K).localMatrix ι p)
        (trueProfiles D v G ι p) (trueProfiles D v G ι p)).re
      + p.1 * (R.leaves K).boxPenalty ι (gradArray D.azimuthOrder ι G p) (velArray D.azimuthOrder ι v p)
      + (R.leaves K).hessFloor ι * (p.1 * slopeSq D.azimuthOrder ι H p)
      + (R.leaves K).curlHessFloor ι * (p.1 * curlSlopeSq D.azimuthOrder ι H p)))
      = (∫ p in (D.mesh.box K).rect, p.1 * (sesq12 ((R.leaves K).localMatrix ι p)
        (trueProfiles D v G ι p) (trueProfiles D v G ι p)).re)
      + (∫ p in (D.mesh.box K).rect, p.1 *
        (R.leaves K).boxPenalty ι (gradArray D.azimuthOrder ι G p) (velArray D.azimuthOrder ι v p))
      + ((R.leaves K).hessFloor ι * ∫ p in (D.mesh.box K).rect, p.1 * slopeSq D.azimuthOrder ι H p)
      + ((R.leaves K).curlHessFloor ι * ∫ p in (D.mesh.box K).rect, p.1 * curlSlopeSq D.azimuthOrder ι H p) := by
    rw [integral_add, integral_add, integral_add, integral_const_mul, integral_const_mul]
    · exact I1
    · exact I2
    · exact I1.add I2
    · exact I3.const_mul _
    · exact (I1.add I2).add (I3.const_mul _)
    · exact I4.const_mul _
  rw [← e]
  exact setIntegral_mono_on (((I1.add I2).add (I3.const_mul _)).add (I4.const_mul _)) I5
    (CellCert.CellAnalysis.rect_meas _) (fun p hp => leaf_point hK hLT hι p hp)

/-- For a resolved mode `ι`, the term of `energyBudget` with the local matrix equals the leaf
pairing of the low profile of the cell state. The term is the sum over the modes `n` of the layout
of the real part of `∫ r matrixSesq` of `(R.leaves K).localMatrix ι p` at the pair vector of
`lowStrainOf` and `lowVelocityOf` of the mode data, and the pairing is `∫ r Re sesq12` of the same
matrix at `lowAt D R K` of the cell state, both over the cell. The hypotheses are
`CellCalculusConditions D R` and a parameter `q` of the certificate. -/
theorem leaf_low (hC : CellCalculusConditions D R) (hq : q ∈ D.cert.params) (η : Fin (R.portCount K) → ℂ)
    (ζ : Fin k → ℝ) {ι : ℤ × ℤ} (hι : ι ∈ D.mesh.resolved K) :
    (∑ n : ((R.layouts K).layout ι).modes,
        (∫ p in (D.mesh.box K).rect, (p.1 : ℂ) *
          matrixSesq ((R.leaves K).localMatrix ι p)
            (pairVec (lowStrainOf ((R.layouts K).layout ι) (modeData (R.layouts K) ι v G H Pg) n · · p)
              (lowVelocityOf ((R.layouts K).layout ι) (modeData (R.layouts K) ι v G H Pg) n · p))
            (pairVec (lowStrainOf ((R.layouts K).layout ι) (modeData (R.layouts K) ι v G H Pg) n · · p)
              (lowVelocityOf ((R.layouts K).layout ι) (modeData (R.layouts K) ι v G H Pg) n · p))).re)
      = ∫ p in (D.mesh.box K).rect, p.1 * (sesq12 ((R.leaves K).localMatrix ι p)
          (lowAt D R K (cellState D.mesh K (R.layouts K) v G H Pg κ ζ η) ι p)
          (lowAt D R K (cellState D.mesh K (R.layouts K) v G H Pg κ ζ η) ι p)).re := by
  obtain ⟨c₀, S₀, -, hres, hL⟩ := (hC.layouts_valid K).layout_valid ι hι
  have hK : IsCellBox (D.mesh.box K) := hL.box_valid
  have hmodes : ((R.layouts K).layout ι).modes = {ι.1} := hL.modes_eq.trans hres
  obtain ⟨hMm, c, hc⟩ := (hC.leaves_valid K q hq).matrix_regular ι hι
  rw [sum_single _ hmodes]
  set W : ℝ × ℝ → Fin 12 → ℂ := fun p =>
    pairVec (lowStrainOf ((R.layouts K).layout ι) (modeData (R.layouts K) ι v G H Pg)
        ⟨ι.1, by rw [hmodes]; exact Finset.mem_singleton_self _⟩ · · p)
      (lowVelocityOf ((R.layouts K).layout ι) (modeData (R.layouts K) ι v G H Pg)
        ⟨ι.1, by rw [hmodes]; exact Finset.mem_singleton_self _⟩ · p) with hW
  have hlow : ∀ p, lowAt D R K (cellState D.mesh K (R.layouts K) v G H Pg κ ζ η) ι p = W p := by
    intro p
    simp only [lowAt, dite_eq_left hι, lowProfile]
    unfold lowGrad lowVel
    simp only [sum_single _ hmodes]
    rfl
  have hWc : Continuous W := by
    refine continuous_pi fun j => ?_
    simp only [hW, pairVec]
    split_ifs
    · exact continuous_finsetSum _ fun j' _ => continuous_finsetSum _ fun l _ =>
        continuous_const.mul (CellCert.CellEnergy.continuous_basisC _ _ _)
    · exact continuous_finsetSum _ fun j' _ => continuous_finsetSum _ fun l _ =>
        continuous_const.mul (CellCert.CellEnergy.continuous_basisC _ _ _)
  have hWI : IntegrableOn (fun p => p.1 * ∑ j, ‖W p j‖ ^ 2) (D.mesh.box K).rect :=
    (continuous_fst.mul (continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp hWc).norm.pow 2)).continuousOn.integrableOn_compact
        (CellCert.CellAnalysis.rect_compact _)
  have hint := sesq_integrable (U := W) (CellCert.CellAnalysis.rect_meas _) (fun p hp => hK.r_order.1.trans hp.1.1)
    (fun j => ((continuous_apply j).comp hWc).aestronglyMeasurable) hWI
    (fun i j => (hMm i j).aestronglyMeasurable) hc
  have hre := integral_re hint
  simp only [RCLike.re_to_complex] at hre
  simp only [hlow]
  refine (congrArg Complex.re (?_ : _ = ∫ p in (D.mesh.box K).rect,
    (p.1 : ℂ) * sesq12 ((R.leaves K).localMatrix ι p) (W p) (W p))).trans (hre.symm.trans ?_)
  · rfl
  · refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only [Complex.re_ofReal_mul]

end Leaf

end Internal.PotentialLeaf

open Internal.PotentialLeaf in
/-- The proposition `LowTailSplitHolds`. For regular data with `CellCalculusConditions`, for every
cell tuple and every resolved mode, almost everywhere on the cell the true profile equals the low
profile of the cell state plus the tail profile. -/
theorem lowTailSplit_holds : LowTailSplitHolds := by
  intro k C nE nM D R _ _ hC K q v G H g κ F Pg ht ζ η ι hι
  have hv : IsPeriodicSecondOrder v G H :=
    periodicSecondOrder_of_perturbation (Bridge.velocitySixthIntegral ⟨_, sixthPowerGradientBound_four_thirds⟩)
      Bridge.secondDerivEnergyIdentity _ _ v G H g ht.perturbation
  refine Filter.Eventually.of_forall (fun p => ?_)
  have eG : lowGrad D R K ⟨ι, hι⟩ (cellState D.mesh K (R.layouts K) v G H Pg κ ζ η) p
      = fun a b => (D.mesh.box K).proj ((R.layouts K).layout ι).degCoef ((R.layouts K).layout ι).degCoef
          (fun p' => gradAt D.azimuthOrder ι G a b p') p :=
    funext fun a => funext fun b => low_grad_eq D R hC hv Pg κ ζ η hι p a b
  have eV : lowVel D R K ⟨ι, hι⟩ (cellState D.mesh K (R.layouts K) v G H Pg κ ζ η) p
      = fun a => (D.mesh.box K).proj (((R.layouts K).layout ι).degCoef - 1)
          (((R.layouts K).layout ι).degCoef - 1) (fun p' => velAt D.azimuthOrder ι v a p') p :=
    funext fun a => low_vel_eq D R hC hv Pg κ ζ η hι p a
  simp only [trueProfiles, lowAt, dite_eq_left hι, lowProfile]
  rw [eG, eV]
  exact pairVec_split _ _ _ _


open Internal.PotentialLeaf in
/-- The leaf inequality: the density of the resolved modes of a cell pays for the leaf terms. This
is `Breakdown.CertCell.Assembly.LeafSplitHolds`: for regular data with finite pieces and
`CellCalculusConditions`, for every cell tuple, the leaf pairing of the true profiles plus the box
amount, minus the leaf pairing of the low profiles of the cell state, is at most the resolved amount
minus the energy budget and the tail credit. The proof sums
`Breakdown.CertCell.Assembly.Internal.PotentialLeaf.leaf_key` over the resolved modes and rewrites
the energy budget with `Breakdown.CertCell.Assembly.Internal.PotentialLeaf.leaf_low`. -/
theorem leafSplit_holds : LeafSplitHolds := by
  intro k C nE nM D R hA hT hF hC K q v G H g κ Fs Pg ht ζ η
  have key : ∀ ι ∈ D.mesh.resolved K, _ := fun ι hι => leaf_key hA hT hF hC ht hι
  have hE : energyBudget D R K v G H Pg + tailCredit D R K G H
      = ∑ ι ∈ D.mesh.resolved K, (((R.leaves K).hessFloor ι * ∫ p in (D.mesh.box K).rect,
            p.1 * slopeSq D.azimuthOrder ι H p)
          + ((R.leaves K).curlHessFloor ι * ∫ p in (D.mesh.box K).rect, p.1 * curlSlopeSq D.azimuthOrder ι H p)
          + ∫ p in (D.mesh.box K).rect, p.1 * (sesq12 ((R.leaves K).localMatrix ι p)
            (lowAt D R K (cellState D.mesh K (R.layouts K) v G H Pg κ ζ η) ι p)
            (lowAt D R K (cellState D.mesh K (R.layouts K) v G H Pg κ ζ η) ι p)).re) := by
    unfold energyBudget tailCredit
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun ι hι => ?_)
    rw [leaf_low hC ht.param η ζ hι]
    ring
  unfold leafPair boxAmount resolvedAmount
  rw [hE]
  have hs := Finset.sum_le_sum key
  simp only [Finset.sum_add_distrib] at hs ⊢
  linarith

end Breakdown.CertCell.Assembly
