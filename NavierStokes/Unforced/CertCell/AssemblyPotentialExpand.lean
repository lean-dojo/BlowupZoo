/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyPotentialExpandLattice
public import NavierStokes.Unforced.CertCell.AssemblyPotentialModelFrameFactsGiven
public import NavierStokes.Unforced.CertCell.PairingModeIdentity
public import NavierStokes.Unforced.CertCell.ClassSupportLinks
public import NavierStokes.Unforced.CertCell.ModeOffLattice
public import NavierStokes.Unforced.CertCell.ModeShiftRotate
public import NavierStokes.Unforced.CertCell.ModeShiftRotateTensor

/-!
# The stretch term of a cell as a double sum over modes, and its split

For the potential stage we write the stretch term of a cell as a double sum over modes and harmonics
of the given field, and split it along the parts of the modes. The split is
`Breakdown.CertCell.Assembly.stretchSplit`: under `PotentialConditions`, at the true profiles of a
cell tuple, `trueStretch` splits into five terms along the part of the modes given by the state of
the cell and the rest. `Breakdown.CertCell.Assembly.stretchExpansion_of_modeClass` gives the double
sum `stretchAmount = trueStretch` when the symmetry set is a mode class, and
`Breakdown.CertCell.Assembly.potentialStageHolds_of` uses the split.

## Motivation

The stretch term couples each mode of the perturbation to the modes shifted by a harmonic of
the given field. The potential stage needs this term on a cell as an explicit double sum, and
split along the parts of the modes: the part given by the state of the cell and the rest.
This module proves both, two of the thirteen parts of the potential stage. It serves the cell
layer (question `unforced`), in the assembly of the form of one cell.

## The idea

For a perturbation of the mode class, at almost every point of the half plane the mean
stretch is `∑_κ ∑_α Re ⟨U_κ, C_α U_{κ-α}⟩`. Here `U_κ` is the vector of gradient and velocity
of the mode `κ`, `α` runs over the labels of the harmonics of the given field, and `C_α` is
the matrix `trueCoupling D α p`. Integration over the cell with the weight `r`, and the
exchange of the integral with the sum over the modes, give the expansion
`stretchAmount = trueStretch`. The expression `trueStretch` is bilinear in the two families
of profiles, and symmetric because `C_{-α}` is the conjugate transpose of `C_α`. Write the
true profiles as `t = U + (t - U)`, where the upper profiles `U` come from the state and
vanish outside the resolved modes. Then `S(t, t)` is `S(U, U)`, plus twice `S` of `U` with
the three parts of the rest (the remainders of the resolved modes, the band modes, all other
modes), plus `S(t - U, t - U)`.

## Main results

* **all** `Breakdown.CertCell.Assembly.stretchSplit`: the proposition `StretchSplitHolds`:
  the five-term split of `trueStretch` at the true profiles of a cell tuple.
* **all** `Breakdown.CertCell.Assembly.stretchExpansion_of_modeClass`: for regular data with
  `PotentialConditions` whose symmetry set is a mode class, `StretchExpansion D R P`: for
  every cell tuple, `stretchAmount` equals `trueStretch` over the harmonic labels at the true
  profiles.
* **all** `Breakdown.CertCell.Assembly.stretchExpansion_of_class`: the same from the two
  propositions `Bridge.MeanStretchModeSumHolds` and `Bridge.ClassSupportHolds`.
* **all** `Breakdown.CertCell.Assembly.meanStretch_eq_labelSum_of_modeClass`: for a given
  field with a weak second derivative and a finite harmonic expansion, and a perturbation of
  the mode class, almost everywhere in the half plane the sums over `κ` are summable and the
  mean stretch equals the double sum above.
* **all** `Breakdown.CertCell.Assembly.Internal.StretchPairs.good_true`,
  `Breakdown.CertCell.Assembly.Internal.StretchPairs.good_upper`,
  `Breakdown.CertCell.Assembly.Internal.StretchPairs.couplingOK_rect`: on the rectangle of a
  cell, the true profiles of a cell tuple and the upper profiles of a state are square
  summable families (`Good`), and the matrices `C_α` are measurable and bounded.
* **all** `Breakdown.CertCell.Assembly.Internal.StretchPairs.trueCoupling_sym`,
  `Breakdown.CertCell.Assembly.Internal.StretchPairs.harmonicLabels_neg`:
  `Re ⟨V, C_{-α} U⟩ = Re ⟨U, C_α V⟩`, and the set of harmonic labels is closed under `α ↦ -α`.

There are two further lemmas on continuity, `continuous_basis` and `continuous_lowProfile`.

## Relations

The propositions are stated in `NavierStokes.Unforced.CertCell.AssemblyPotentialParts`. The
bilinear algebra is `Breakdown.CertCell.Assembly.Internal.StretchPairs.split_core` of
`NavierStokes.Unforced.CertCell.AssemblyPotentialExpandPairs`, the pointwise expansion is
`Breakdown.CertCell.Assembly.meanStretch_eq_labelSum` of
`NavierStokes.Unforced.CertCell.AssemblyPotentialExpandLattice`.
`NavierStokes.Unforced.CertCell.AssemblyPotentialLink` uses
`Breakdown.CertCell.Assembly.stretchSplit`,
`NavierStokes.Unforced.CertCell.AssemblyPotentialExpandLink` the expansion, and
`NavierStokes.Unforced.CertCell.AssemblyExteriorStretch` the pointwise statement.

## What stays open

Nothing new: the expansion needs that the symmetry set of the certificate data is a mode
class and that the given field has finitely many harmonics, which are hypotheses on the data.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ComplexOrder

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

open CellCert.CellAnalysis CellCert.CellFormula CellCalculus

namespace Internal.StretchPairs

section Main

variable {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D)

theorem good_upper (K : Fin D.mesh.count) (P : PotentialData (CellVars D R K))
    (x : CellVars D R K → ℂ) : Good (D.mesh.box K).rect (upperProfiles D R K P x) := by
  have hcomp : IsCompact (D.mesh.box K).rect := isCompact_Icc.prod isCompact_Icc
  refine good_finite hcomp (fun ι j => ?_) (D.mesh.resolved K) (fun ι h p j => ?_)
  · by_cases h : ι ∈ D.mesh.resolved K
    · simp only [upperProfiles, lowAt, dite_eq_left h]
      exact lowProfile_continuous (R := R) K ⟨ι, h⟩ _ j
    · simp only [upperProfiles, lowAt, dite_eq_right h]
      exact continuous_const
  · simp [upperProfiles, lowAt, dite_eq_right h]

theorem couplingOK_rect (K : Fin D.mesh.count) (hK : IsCellBox (D.mesh.box K))
    (hW : ∃ B, CoerciveWeak.IsWeakSecondDerivState D.given D.givenHess B) (Hs : Finset (ℤ × ℤ)) :
    CouplingOK (D.mesh.box K).rect Hs (trueCoupling D) := by
  refine ⟨measurableSet_Icc.prod measurableSet_Icc, fun p hp => hK.r_order.1.trans hp.1.1,
    fun α _ i j => (trueCoupling_meas D hW α i j).mono_ac (Internal.rect_ac_halfPlane _ hK), fun α _ => ?_⟩
  obtain ⟨c, hc⟩ := trueCoupling_bound D hW α
  exact ⟨c, fun p _ i j => hc p i j⟩

theorem good_true {K : Fin D.mesh.count} (hreg : CellProfileRegular D) {q : Fin k → ℝ} {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {g : ℝ → Space → Space} {κ : Fin k → ℝ} {F Pg : ℝ → Space → Space} (ht : IsCellTuple D K q v G H g κ F Pg) :
    Good (D.mesh.box K).rect (trueProfiles D v G) := by
  obtain ⟨h1, h2⟩ := hreg K q v G H g κ F Pg ht
  exact ⟨fun ι j => (h1 ι).1 j, fun ι => (h1 ι).2, h2⟩

theorem harmonicLabels_neg {A : AssemblyEntry D R} {P : CouplingEntries D R} {states : ∀ K : Fin D.mesh.count, (CellVars D R K → ℂ) → Prop} (hc : PotentialConditions D R A P states)
    (K : Fin D.mesh.count) : ∀ α ∈ (P.potential K).harmonicLabels, -α ∈ (P.potential K).harmonicLabels := by
  intro α hα
  refine (hc.labels_iff K (-α)).2 ?_
  rw [labelHarmonic_neg]
  exact hc.model_harmonics.symmetric _ ((hc.labels_iff K α).1 hα)

theorem trueCoupling_sym (α : ℤ × ℤ) (p : ℝ × ℝ) (U V : Fin 12 → ℂ) :
    (sesq12 (trueCoupling D (-α) p) V U).re = (sesq12 (trueCoupling D α p) U V).re := by
  rw [sesq12_trueCoupling_neg, Complex.conj_re]

end Main

end Internal.StretchPairs

open Internal.StretchPairs in
/-- The stretch sum of a cell at the true profiles splits into five terms. This is
`Breakdown.CertCell.Assembly.StretchSplitHolds`: for regular data under `PotentialConditions`, with
`t` the true profiles of a cell tuple and `U` the upper profiles of the cell state, `trueStretch` at
`(t, t)` is its value at `(U, U)`, plus twice its values at `U` with the remainders of the resolved
modes, with the band modes and with all other modes, plus its value at `(t - U, t - U)`. The proof
is the bilinear algebra `Breakdown.CertCell.Assembly.Internal.StretchPairs.split_core`, applied with
the symmetry `Breakdown.CertCell.Assembly.Internal.StretchPairs.trueCoupling_sym` of the coupling
matrices and the fact that `U` vanishes outside the resolved modes. -/
theorem stretchSplit : StretchSplitHolds := by
  intro k C nE nM D R A P states hstates _ htf hc _ K q v G H g κ F Pg ht ζ η
  have hK : IsCellBox (D.mesh.box K) := hc.mesh_valid.box_valid K
  have hU0 : ∀ ι, ι ∉ D.mesh.resolved K → ∀ p,
      upperProfiles D R K (P.potential K) (cellState D.mesh K (R.layouts K) v G H Pg κ ζ η) ι p = 0 := by
    intro ι h p
    simp [upperProfiles, lowAt, dite_eq_right h]
  exact split_core (couplingOK_rect D K hK hc.model_state _) (harmonicLabels_neg D R hc K) (trueCoupling_sym D)
    (trueProfiles D v G) (upperProfiles D R K (P.potential K) (cellState D.mesh K (R.layouts K) v G H Pg κ ζ η))
    (D.mesh.resolved K) (D.mesh.band K) hU0 (hc.mesh_valid.band_apart K) (good_true D htf.1 ht)
    (good_upper D R K _ _)

open Internal.StretchPairs in
/-- If `Bridge.MeanStretchModeSumHolds` and `Bridge.ClassSupportHolds`, then
`StretchExpansion D R P` whenever the symmetry set is a mode class. This is for regular data with
`PotentialConditions`, and `StretchExpansion D R P` says that for every cell tuple
`stretchAmount D K v G` equals `trueStretch` over the harmonic labels at the true profiles. The
first hypothesis writes the mean stretch as a sum over the harmonics of the given field and the
modes of the perturbation; the second says that the modes of a perturbation of a mode class vanish
outside the lattice harmonics. -/
theorem stretchExpansion_of_class (hMS : Bridge.MeanStretchModeSumHolds) (hC : Bridge.ClassSupportHolds) :
    ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D)
      (A : AssemblyEntry D R) (P : CouplingEntries D R) (states : ∀ K : Fin D.mesh.count, (CellVars D R K → ℂ) → Prop), AssemblyRegular D R → TrueFieldRegular D →
      PotentialConditions D R A P states → Bridge.IsModeClass D.cert.symmetries D.azimuthOrder → StretchExpansion D R P := by
  intro k C nE nM D R A P states _ htf hc hclass K q v G H g κ F Pg ht
  have hK : IsCellBox (D.mesh.box K) := hc.mesh_valid.box_valid K
  have hM := couplingOK_rect D K hK hc.model_state (P.potential K).harmonicLabels
  have hgood := good_true D htf.1 ht
  have hpt := meanStretch_eq_labelSum D hMS hC hc.model_state hc.model_harmonics hc.azimuth_pos hclass
    (P.potential K).harmonicLabels (hc.labels_iff K) ht.perturbation
  have hpt' := (Internal.rect_ac_halfPlane _ hK).ae_le hpt
  show ∫ p in (D.mesh.box K).rect, D.meanStretch v G p * p.1
    = pairSum (D.mesh.box K).rect (P.potential K).harmonicLabels (trueCoupling D) (trueProfiles D v G) (trueProfiles D v G)
  rw [← pairSum_integral hM hgood hgood]
  refine integral_congr_ae ?_
  filter_upwards [hpt'] with p hp
  rw [hp.2, ← tsum_mul_right]
  refine tsum_congr fun ι => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  unfold pairTerm
  rw [mul_comm]
  rfl

/-- For regular data with `PotentialConditions` whose symmetry set is a mode class,
`StretchExpansion D R P` holds. That is, for every cell tuple, `stretchAmount D K v G` equals
`trueStretch` over the harmonic labels `(P.potential K).harmonicLabels` at the true profiles
`trueProfiles D v G`. Regular means `AssemblyRegular D R` and `TrueFieldRegular D`. -/
theorem stretchExpansion_of_modeClass :
    ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D)
      (A : AssemblyEntry D R) (P : CouplingEntries D R) (states : ∀ K : Fin D.mesh.count, (CellVars D R K → ℂ) → Prop), AssemblyRegular D R → TrueFieldRegular D →
      PotentialConditions D R A P states → Bridge.IsModeClass D.cert.symmetries D.azimuthOrder → StretchExpansion D R P :=
  stretchExpansion_of_class (Bridge.meanStretchModeSum Bridge.pairingModeIdentity)
    (Bridge.classSupport (Bridge.modeOffLattice Bridge.modeShiftRotate Bridge.modeShiftRotateTensor)
      Bridge.labelArithmetic)

/-- At almost every point `p` of the half plane, the mean stretch `D.meanStretch v G p` is `∑' κ, ∑
α ∈ Hs, (sesq12 (trueCoupling D α p) U_κ U_{κ-α}).re`. Here `U_κ = bandProfile D κ v G p`, `Hs` is
the set of labels `α` with `labelHarmonic D.azimuthOrder α` in `D.givenLabels`, and for each `α` in
`Hs` the terms are summable over `κ`. The hypotheses are that the given field has a weak second
derivative (`IsWeakSecondDerivState`) and a finite harmonic expansion, that `D.azimuthOrder ≥ 1`,
and that `(v, G, H, g)` is a perturbation for a mode class `Γ` of that order. -/
theorem meanStretch_eq_labelSum_of_modeClass {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (hW : ∃ B, CoerciveWeak.IsWeakSecondDerivState D.given D.givenHess B)
    (hE : Bridge.IsHarmonicExpansion D.givenLabels D.given D.givenHess) (hm : 1 ≤ D.azimuthOrder)
    {Γ : Set Symmetry} (hclass : Bridge.IsModeClass Γ D.azimuthOrder) (Hs : Finset (ℤ × ℤ))
    (hHs : ∀ α, α ∈ Hs ↔ labelHarmonic D.azimuthOrder α ∈ D.givenLabels)
    {P : ℝ} {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)}
    {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {g : ℝ → Space → Space} (hv : IsPerturbation Γ P v G H g) :
    ∀ᵐ p ∂(volume.restrict halfPlane),
      (∀ α ∈ Hs, Summable (fun κ : ℤ × ℤ =>
        (sesq12 (trueCoupling D α p) (bandProfile D κ v G p) (bandProfile D (κ - α) v G p)).re)) ∧
      D.meanStretch v G p = ∑' κ : ℤ × ℤ, ∑ α ∈ Hs,
        (sesq12 (trueCoupling D α p) (bandProfile D κ v G p) (bandProfile D (κ - α) v G p)).re :=
  meanStretch_eq_labelSum D (Bridge.meanStretchModeSum Bridge.pairingModeIdentity)
    (Bridge.classSupport (Bridge.modeOffLattice Bridge.modeShiftRotate Bridge.modeShiftRotateTensor)
      Bridge.labelArithmetic) hW hE hm hclass Hs hHs hv

end Assembly

end CertCell

end Breakdown
