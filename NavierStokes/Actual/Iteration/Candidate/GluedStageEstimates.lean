/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Iteration.StageEstimates
import NavierStokes.Actual.Particular.Data.CycleData
import NavierStokes.Actual.Waves.ValidBands
import NavierStokes.Actual.Stage.InitialData
import NavierStokes.Actual.Current.ParticularLabelBounds
import NavierStokes.Actual.Current.Particular.Bounds

/-!
# Stage estimates with the current-band particular fields

The stage bounds of Lemma 9.8, in Section 9.4, are assembled for the potentials and pressures of
each correction stage. The signed waves and mean increments keep their native inputs. The particular
contribution is a separately constructed physical field, the glued current-band field, and no
copy-family representation is imposed on it. Every bound has the form `‖D^m f‖ ≤ C q^(g_j - ℓ_m)` on
the physical sublevel, with the loss `ℓ_m` independent of the stage.

## Main definitions

* `Bound`: the form of the stage estimates.
* `SignedInputs`: the signed-wave data of every stage.
* `potential`, `pressure`: the stage potential and pressure.
* `Representations`: the represented sequences.
* `gluedStageEstimates`: the stage estimates of the mixed construction.

## Main results

* `represented_raw_bounds`: raw stage bounds for the represented sequences.
* `current_potential_bound`, `current_pressure_bound`: bounds for the current fields.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 9.8: the bounds (9.17) for the representatives `Z_j` of (9.15), with losses `ℓ_m`
  independent of `j`.
-/

noncomputable section

namespace NavierStokes.GluedStageEstimates

open Set Function Filter ProblemStatement CorrectionState CorrectionStep
open CorrectionInitialization CorrectionInitialization.SelectedPrimary
open SelectedPhysicalStageBounds
open scoped ContDiff Topology BigOperators


/-- The bound `‖D^m f‖ ≤ C q^r` on the part of the physical sublevel where `q ≤ 1`, the form of the
stage estimates of Lemma 9.8. -/
abbrev Bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (qbig : ℝ) (f : SpaceTime → E) (m : ℕ) (r : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ CutStageEstimates.physicalSublevel h qbig,
    PhysicalWaveSum.physicalQ h w ≤ 1 →
    ‖iteratedFDeriv ℝ m f w‖ ≤ C * PhysicalWaveSum.physicalQ h w ^ r

/-- The native signed-wave data of every stage: a vector potential wave and a scalar pressure
wave, with the exponents and shifts required by Lemma 9.8. -/
structure SignedInputs (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    (I K : Type*) where
  /-- The signed potential wave of stage `j`. -/
  potential : ℕ → PhysicalStageBounds.WaveData h D (Fin 3 × I) K (Fin 3)
  /-- The signed pressure wave of stage `j`. -/
  pressure : ℕ → PhysicalStageBounds.WaveData h D I K Unit
  /-- The signed potential gain exceeds the required stage gain after the radial loss. -/
  potential_exponent : ∀ j, 1 / 2 + SelectedIterationLedger.sigma j - ChartScales.kappa ≤
    (potential j).alpha
  /-- The signed pressure gain exceeds the required stage gain after the radial loss. -/
  pressure_exponent : ∀ j, 1 + SelectedIterationLedger.sigma j - ChartScales.kappa ≤
    (pressure j).alpha
  /-- The common-chart potential amplitude shift is minus the scaling exponent. -/
  potential_shift : ∀ j, (potential j).shift = -h
  /-- The common-chart pressure amplitude shift is minus twice the axial scaling exponent. -/
  pressure_shift : ∀ j, (pressure j).shift = -(2 * CoordinateAlgebra.A h)

section FixedRun

variable {B N0 N : ℕ} {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {I K : Type*}
  (R : SelectedStageEstimates.RunData B N0)
  (M : SelectedMeanPhysicalData.InitialCycleInput B N0 N
    (fun _ ↦ SelectedCycleParameters.fixedParameters B N0))
  (hN : 4 ≤ N) (W : SignedInputs D I K)

/-- The signed wave potential plus the temporal and rank mean potentials of stage `j`. -/
noncomputable def signedMeanPotential (j : ℕ) : VelocityField := fun w ↦
  (W.potential j).vector w +
    (SelectedStageEstimates.temporalInput R M hN j).family.angularField w +
    (SelectedStageEstimates.rankInput R M hN j).family.angularField w

/-- The signed wave pressure plus the mean pressure of stage `j`. -/
noncomputable def signedMeanPressure (j : ℕ) : PressureField := fun w ↦
  (W.pressure j).pressure w +
    (SelectedStageEstimates.pressureInput R M hN j).family.field w

/-- The direct angular field of stage `j`. -/
noncomputable def direct (j : ℕ) : VelocityField :=
  (SelectedStageEstimates.angularInput R M hN j).family.angularField

/-- The signed and mean potential of each stage is smooth on the physical sublevel. -/
private theorem signedMeanPotential_smooth {qbig : ℝ} (hq : qbig ≤ ChartScales.Q N) (j : ℕ) :
    ContDiffOn ℝ ∞ (signedMeanPotential R M hN W j)
      (CutStageEstimates.physicalSublevel h qbig) :=
  (((W.potential j).vector_smooth outgoing.data.h_pos outgoing.data.h_lt_half).mono
    inter_subset_left).add
      ((SelectedStageEstimates.temporalInput R M hN j).angular_smooth
        outgoing.data.h_pos outgoing.data.h_lt_half hq) |>.add
      ((SelectedStageEstimates.rankInput R M hN j).angular_smooth
        outgoing.data.h_pos outgoing.data.h_lt_half hq)

/-- The signed and mean pressure of each stage is smooth on the physical sublevel. -/
private theorem signedMeanPressure_smooth {qbig : ℝ} (hq : qbig ≤ ChartScales.Q N) (j : ℕ) :
    ContDiffOn ℝ ∞ (signedMeanPressure R M hN W j)
      (CutStageEstimates.physicalSublevel h qbig) :=
  (((W.pressure j).pressure_smooth outgoing.data.h_pos outgoing.data.h_lt_half).mono
    inter_subset_left).add
      ((SelectedStageEstimates.pressureInput R M hN j).field_smooth
        outgoing.data.h_pos outgoing.data.h_lt_half hq)

/-- The stage gain is at most the exponent of the signed wave potential. -/
private theorem potential_gain (j : ℕ) :
    SelectedIterationLedger.gain h (j + 1) ≤
      h * (W.potential j).alpha + (W.potential j).shift + h := by
  have hg := SelectedIterationLedger.gain_le_wave outgoing.data.h_pos.le
    (ChartScales.kappa_small.trans (by norm_num)) (Nat.succ_pos j)
  rw [← SelectedStageEstimates.nativePotential_eq_ledger j] at hg
  have ha := mul_le_mul_of_nonneg_left (W.potential_exponent j) outgoing.data.h_pos.le
  rw [W.potential_shift]
  linarith

/-- The stage gain is at most the exponent of the signed wave pressure. -/
private theorem pressure_gain (j : ℕ) :
    SelectedIterationLedger.gain h (j + 1) ≤
      h * (W.pressure j).alpha + (W.pressure j).shift + 2 * CoordinateAlgebra.A h := by
  have hg := SelectedIterationLedger.gain_le_wavePressure outgoing.data.h_pos.le
    (ChartScales.kappa_small.trans (by norm_num)) (Nat.succ_pos j)
  rw [← SelectedStageEstimates.nativePressure_eq_ledger j] at hg
  have ha := mul_le_mul_of_nonneg_left (W.pressure_exponent j) outgoing.data.h_pos.le
  rw [W.pressure_shift]
  linarith

/-- The stage gain is at most the exponent of the mean fields. -/
private theorem mean_gain (j : ℕ) :
    SelectedIterationLedger.gain h (j + 1) ≤
      h * (1 + SelectedIterationLedger.sigma j - 2 * ChartScales.kappa) + 0 := by
  simpa only [← SelectedStageEstimates.nativeMean_eq_ledger, add_zero] using
    SelectedIterationLedger.gain_le_mean outgoing.data.h_pos.le
      (ChartScales.kappa_small.trans (by norm_num)) (Nat.succ_pos j)

/-- Derivative bound for the signed and mean potential of stage `j`. -/
private theorem signedMeanPotential_bound {qbig : ℝ} (hq : qbig ≤ ChartScales.Q N) (j m : ℕ) :
    Bound qbig (signedMeanPotential R M hN W j) m
      (SelectedIterationLedger.gain h (j + 1) - PhysicalStageBounds.potentialLoss h h 0 m) := by
  have hs0 := (W.potential j).vector_bound_with_gain
    outgoing.data.h_pos outgoing.data.h_lt_half (potential_gain W j) m
  have hs := weaken_bound (qbig := qbig)
    (s := SelectedIterationLedger.gain h (j + 1) - PhysicalStageBounds.potentialLoss h h 0 m)
    outgoing.data.h_pos outgoing.data.h_lt_half
    (sub_le_sub_left (le_max_left _ _) _) (by
      obtain ⟨C, hC, hb⟩ := hs0
      exact ⟨C, hC, fun w hw hqw ↦ hb w hw.1 hqw⟩)
  have ht := weaken_bound
    (s := SelectedIterationLedger.gain h (j + 1) - PhysicalStageBounds.potentialLoss h h 0 m)
    outgoing.data.h_pos outgoing.data.h_lt_half (sub_le_sub_left (le_max_right _ _) _)
    ((SelectedStageEstimates.temporalInput R M hN j).angular_bound_with_gain
      outgoing.data.h_pos outgoing.data.h_lt_half hq (mean_gain j) m)
  have hr := weaken_bound
    (s := SelectedIterationLedger.gain h (j + 1) - PhysicalStageBounds.potentialLoss h h 0 m)
    outgoing.data.h_pos outgoing.data.h_lt_half (sub_le_sub_left (le_max_right _ _) _)
    ((SelectedStageEstimates.rankInput R M hN j).angular_bound_with_gain
      outgoing.data.h_pos outgoing.data.h_lt_half hq (mean_gain j) m)
  have ss : ContDiffOn ℝ ∞ (W.potential j).vector
      (CutStageEstimates.physicalSublevel h qbig) :=
    ((W.potential j).vector_smooth outgoing.data.h_pos outgoing.data.h_lt_half).mono
      inter_subset_left
  have st := (SelectedStageEstimates.temporalInput R M hN j).angular_smooth
    outgoing.data.h_pos outgoing.data.h_lt_half hq
  exact add_bounds outgoing.data.h_pos outgoing.data.h_lt_half (ss.add st)
    ((SelectedStageEstimates.rankInput R M hN j).angular_smooth
      outgoing.data.h_pos outgoing.data.h_lt_half hq)
    (add_bounds outgoing.data.h_pos outgoing.data.h_lt_half ss st hs ht) hr

/-- Derivative bound for the signed and mean pressure of stage `j`. -/
private theorem signedMeanPressure_bound {qbig : ℝ} (hq : qbig ≤ ChartScales.Q N) (j m : ℕ) :
    Bound qbig (signedMeanPressure R M hN W j) m
      (SelectedIterationLedger.gain h (j + 1) -
        PhysicalStageBounds.pressureLoss h (2 * CoordinateAlgebra.A h) 0 m) := by
  have hs0 := (W.pressure j).pressure_bound_with_gain
    outgoing.data.h_pos outgoing.data.h_lt_half (pressure_gain W j) m
  have hs := weaken_bound (qbig := qbig)
    (s := SelectedIterationLedger.gain h (j + 1) -
      PhysicalStageBounds.pressureLoss h (2 * CoordinateAlgebra.A h) 0 m)
    outgoing.data.h_pos outgoing.data.h_lt_half
    (sub_le_sub_left (le_max_left _ _) _) (by
      obtain ⟨C, hC, hb⟩ := hs0
      exact ⟨C, hC, fun w hw hqw ↦ hb w hw.1 hqw⟩)
  have hm := weaken_bound
    (s := SelectedIterationLedger.gain h (j + 1) -
      PhysicalStageBounds.pressureLoss h (2 * CoordinateAlgebra.A h) 0 m)
    outgoing.data.h_pos outgoing.data.h_lt_half (sub_le_sub_left (le_max_right _ _) _)
    ((SelectedStageEstimates.pressureInput R M hN j).field_bound_with_gain
      outgoing.data.h_pos outgoing.data.h_lt_half hq (mean_gain j) m)
  exact add_bounds outgoing.data.h_pos outgoing.data.h_lt_half
    (((W.pressure j).pressure_smooth outgoing.data.h_pos outgoing.data.h_lt_half).mono
      inter_subset_left)
    ((SelectedStageEstimates.pressureInput R M hN j).field_smooth
      outgoing.data.h_pos outgoing.data.h_lt_half hq) hs hm

end FixedRun

/-! ## A physical particular contribution and the same mixed sequence -/

/-- The larger of the particular potential loss `L m` and the signed potential loss. -/
noncomputable def potentialLoss (L : ℕ → ℝ) (m : ℕ) : ℝ :=
  max (L m) (PhysicalStageBounds.potentialLoss h h 0 m)

/-- The larger of the particular pressure loss `L m` and the signed pressure loss. -/
noncomputable def pressureLoss (L : ℕ → ℝ) (m : ℕ) : ℝ :=
  max (L m) (PhysicalStageBounds.pressureLoss h (2 * CoordinateAlgebra.A h) 0 m)

/-- The derivative loss of the initialized background built from these potential losses. -/
noncomputable def backgroundLoss (L : ℕ → ℝ) (waveAlpha waveShift : ℝ) : ℕ → ℝ :=
  MixedFiniteBackground.initialBackgroundLoss
    (InitializedPhysicalBackground.initialLoss h waveAlpha waveShift
      (1 - ChartScales.kappa) (9 / 10))
    (potentialLoss L) (PhysicalStageBounds.directLoss h 0)

section MixedSequence

variable {B N0 N : ℕ} {D DA0 DP0 : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup DA0] [NormedSpace ℝ DA0]
  [NormedAddCommGroup DP0] [NormedSpace ℝ DP0]
  {I K IA0 KA0 IP0 KP0 : Type*}
  (R : SelectedStageEstimates.RunData B N0)
  (M : SelectedMeanPhysicalData.InitialCycleInput B N0 N
    (fun _ ↦ SelectedCycleParameters.fixedParameters B N0))
  (hN : 4 ≤ N) (W : SignedInputs D I K)
  (particularA : ℕ → VelocityField) (particularP : ℕ → PressureField)

/-- The potential of stage `j`: the particular potential, the signed wave potential and the
temporal and rank mean potentials, in the order of the physical sequence construction. -/
noncomputable def potential (j : ℕ) : VelocityField := fun w ↦
  particularA j w + (W.potential j).vector w +
    (SelectedStageEstimates.temporalInput R M hN j).family.angularField w +
    (SelectedStageEstimates.rankInput R M hN j).family.angularField w

/-- The particular, signed wave and mean pressures of stage `j`. -/
noncomputable def pressure (j : ℕ) : PressureField := fun w ↦
  particularP j w + (W.pressure j).pressure w +
    (SelectedStageEstimates.pressureInput R M hN j).family.field w

/-- The stage potential is the particular potential plus the signed and mean potential. -/
private theorem potential_eq (j : ℕ) :
    potential R M hN W particularA j =
      fun w ↦ particularA j w + signedMeanPotential R M hN W j w := by
  funext w
  simp only [potential, signedMeanPotential, add_assoc]

/-- The stage pressure is the particular pressure plus the signed and mean pressure. -/
private theorem pressure_eq (j : ℕ) :
    pressure R M hN W particularP j =
      fun w ↦ particularP j w + signedMeanPressure R M hN W j w := by cas

variable {qbig : ℝ} (hq : qbig ≤ ChartScales.Q N)

include hq in
/-- Derivative bound for the stage potential, given bounds for the particular potentials. -/
private theorem potential_bound {L : ℕ → ℝ}
    (hs : ∀ j, ContDiffOn ℝ ∞ (particularA j) (CutStageEstimates.physicalSublevel h qbig))
    (hb : ∀ j m, Bound qbig (particularA j) m (SelectedIterationLedger.gain h (j + 1) - L m))
    (j m : ℕ) :
    Bound qbig (potential R M hN W particularA j) m
      (SelectedIterationLedger.gain h (j + 1) - potentialLoss L m) := by
  rw [potential_eq]
  apply add_bounds outgoing.data.h_pos outgoing.data.h_lt_half (hs j)
    (signedMeanPotential_smooth R M hN W hq j)
  · exact weaken_bound outgoing.data.h_pos outgoing.data.h_lt_half
      (sub_le_sub_left (le_max_left _ _) _) (hb j m)
  · exact weaken_bound outgoing.data.h_pos outgoing.data.h_lt_half
      (sub_le_sub_left (le_max_right _ _) _) (signedMeanPotential_bound R M hN W hq j m)

include hq in
/-- Derivative bound for the stage pressure, given bounds for the particular pressures. -/
private theorem pressure_bound {L : ℕ → ℝ}
    (hs : ∀ j, ContDiffOn ℝ ∞ (particularP j) (CutStageEstimates.physicalSublevel h qbig))
    (hb : ∀ j m, Bound qbig (particularP j) m (SelectedIterationLedger.gain h (j + 1) - L m))
    (j m : ℕ) :
    Bound qbig (pressure R M hN W particularP j) m
      (SelectedIterationLedger.gain h (j + 1) - pressureLoss L m) := by
  rw [pressure_eq]
  apply add_bounds outgoing.data.h_pos outgoing.data.h_lt_half (hs j)
    (signedMeanPressure_smooth R M hN W hq j)
  · exact weaken_bound outgoing.data.h_pos outgoing.data.h_lt_half
      (sub_le_sub_left (le_max_left _ _) _) (hb j m)
  · exact weaken_bound outgoing.data.h_pos outgoing.data.h_lt_half
      (sub_le_sub_left (le_max_right _ _) _) (signedMeanPressure_bound R M hN W hq j m)

variable
  (WA : PhysicalStageBounds.WaveData h DA0 IA0 KA0 (Fin 3))
  (WP : PhysicalStageBounds.WaveData h DP0 IP0 KP0 Unit)
  (A Bdirect : ℕ → VelocityField) (P : ℕ → PressureField)

/-- The sequences `A`, `Bdirect` and `P` agree on the physical sublevel with the initial fields at
stage zero and with the stage fields `potential`, `direct` and `pressure` afterwards. -/
structure Representations : Prop where
  /-- The initial potential family agrees with the constructed initial potential on the
  sublevel. -/
  potential_zero : EqOn (A 0)
    (initialPotential certificate modulation upper B WA
      (initialTemporalInput B N0 N hN) (initialRankInput B N0 N hN))
    (CutStageEstimates.physicalSublevel h qbig)
  /-- The initial direct family agrees with the initialized angular field on the sublevel. -/
  direct_zero : EqOn (Bdirect 0) (SelectedMeanPhysicalData.initialAngularFamily B N0 N).angularField
    (CutStageEstimates.physicalSublevel h qbig)
  /-- The initial pressure is the annular base pressure plus the initial pressure increment. -/
  pressure_zero : EqOn (P 0)
    (fun w ↦ AnnularSlowBase.pressure certificate modulation upper B w +
      initialPressureIncrement WP (initialPressureInput B N0 N hN) w)
    (CutStageEstimates.physicalSublevel h qbig)
  /-- The constructed stage potential agrees with the next potential family on the sublevel. -/
  potential_succ : ∀ j, EqOn (potential R M hN W particularA j) (A (j + 1))
    (CutStageEstimates.physicalSublevel h qbig)
  /-- The constructed stage direct field agrees with the next direct family on the sublevel. -/
  direct_succ : ∀ j, EqOn (direct R M hN j) (Bdirect (j + 1))
    (CutStageEstimates.physicalSublevel h qbig)
  /-- The constructed stage pressure agrees with the next pressure family on the sublevel. -/
  pressure_succ : ∀ j, EqOn (pressure R M hN W particularP j) (P (j + 1))
    (CutStageEstimates.physicalSublevel h qbig)

variable {A Bdirect P}
  (e : Representations R M hN W particularA particularP WA WP A Bdirect P (qbig := qbig))

include e hq

/-- Every represented potential is smooth on the physical sublevel. -/
theorem Representations.potential_smooth
    (hs : ∀ j, ContDiffOn ℝ ∞ (particularA j) (CutStageEstimates.physicalSublevel h qbig))
    (j : ℕ) : ContDiffOn ℝ ∞ (A j) (CutStageEstimates.physicalSublevel h qbig) := by
  cases j with
  | zero =>
    exact (initialPotential_smooth certificate modulation upper B WA
      (initialTemporalInput B N0 N hN) (initialRankInput B N0 N hN) hq hq).congr
      (fun _ hw ↦ e.potential_zero hw)
  | succ j =>
    refine ((hs j).add (signedMeanPotential_smooth R M hN W hq j)).congr fun w hw ↦ ?_
    rw [← e.potential_succ j hw, potential_eq]

/-- Every represented direct field is smooth on the physical sublevel. -/
theorem Representations.direct_smooth (j : ℕ) :
    ContDiffOn ℝ ∞ (Bdirect j) (CutStageEstimates.physicalSublevel h qbig) := by
  cases j with
  | zero =>
    exact ((initialAngularInput B N0 N hN).angular_smooth
      outgoing.data.h_pos outgoing.data.h_lt_half hq).congr (fun _ hw ↦ e.direct_zero hw)
  | succ j =>
    exact ((SelectedStageEstimates.angularInput R M hN j).angular_smooth
      outgoing.data.h_pos outgoing.data.h_lt_half hq).congr
      (fun _ hw ↦ (e.direct_succ j hw).symm)

/-- Every represented pressure is smooth on the physical sublevel. -/
theorem Representations.pressure_smooth
    (hs : ∀ j, ContDiffOn ℝ ∞ (particularP j) (CutStageEstimates.physicalSublevel h qbig))
    (j : ℕ) : ContDiffOn ℝ ∞ (P j) (CutStageEstimates.physicalSublevel h qbig) := by
  cases j with
  | zero =>
    have hb : ContDiffOn ℝ ∞ (AnnularSlowBase.pressure certificate modulation upper B)
        (CutStageEstimates.physicalSublevel h qbig) :=
      (AnnularSlowBase.pressure_smooth certificate modulation upper B).mono
        (fun _ hw ↦ ⟨hw.1, mem_univ _⟩)
    exact (hb.add (initialPressureIncrement_smooth WP (initialPressureInput B N0 N hN)
      outgoing.data.h_pos outgoing.data.h_lt_half hq)).congr (fun _ hw ↦ e.pressure_zero hw)
  | succ j =>
    refine ((hs j).add (signedMeanPressure_smooth R M hN W hq j)).congr fun w hw ↦ ?_
    rw [← e.pressure_succ j hw, pressure_eq]

/-- Raw stage bounds for the represented potential, direct field and pressure, given smoothness
and bounds of the particular potentials and pressures. The signed and mean bounds come from the
native inputs of the fixed run. -/
theorem represented_raw_bounds {LA LP : ℕ → ℝ}
    (hsA : ∀ j, ContDiffOn ℝ ∞ (particularA j) (CutStageEstimates.physicalSublevel h qbig))
    (hsP : ∀ j, ContDiffOn ℝ ∞ (particularP j) (CutStageEstimates.physicalSublevel h qbig))
    (hbA : ∀ j m, Bound qbig (particularA j) m (SelectedIterationLedger.gain h (j + 1) - LA m))
    (hbP : ∀ j m, Bound qbig (particularP j) m (SelectedIterationLedger.gain h (j + 1) - LP m)) :
    ∃ CA CB CP : ℕ → ℕ → ℝ,
      (∀ j m, 0 ≤ CA j m ∧ 0 ≤ CB j m ∧ 0 ≤ CP j m) ∧
      CutStageEstimates.RawStageBounds (PhysicalWaveSum.physicalQ h) A
        (SelectedIterationLedger.gain h)
        (potentialLoss LA) CA (fun _ _ ↦ 0)
        (PhysicalWaveSum.preterminal ∩ CutStageEstimates.physicalSublevel h qbig) ∧
      CutStageEstimates.RawStageBounds (PhysicalWaveSum.physicalQ h) Bdirect
        (SelectedIterationLedger.gain h)
        (PhysicalStageBounds.directLoss h 0) CB (fun _ _ ↦ 0)
        (PhysicalWaveSum.preterminal ∩ CutStageEstimates.physicalSublevel h qbig) ∧
      CutStageEstimates.RawStageBounds (PhysicalWaveSum.physicalQ h) P
        (SelectedIterationLedger.gain h)
        (pressureLoss LP) CP (fun _ _ ↦ 0)
        (PhysicalWaveSum.preterminal ∩ CutStageEstimates.physicalSublevel h qbig) := by
  obtain ⟨CA, hCA, ha⟩ := exists_rawStageBounds_of_positive (fun j m ↦
    bound_congr outgoing.data.h_pos outgoing.data.h_lt_half (e.potential_succ j)
      (potential_bound R M hN W particularA hq hsA hbA j m))
  obtain ⟨CB, hCB, hb⟩ := exists_rawStageBounds_of_positive (fun j m ↦
    bound_congr outgoing.data.h_pos outgoing.data.h_lt_half (e.direct_succ j)
      ((SelectedStageEstimates.angularInput R M hN j).angular_bound_with_gain
        outgoing.data.h_pos outgoing.data.h_lt_half hq (mean_gain j) m))
  obtain ⟨CP, hCP, hp⟩ := exists_rawStageBounds_of_positive (fun j m ↦
    bound_congr outgoing.data.h_pos outgoing.data.h_lt_half (e.pressure_succ j)
      (pressure_bound R M hN W particularP hq hsP hbP j m))
  exact ⟨CA, CB, CP, fun j m ↦ ⟨hCA j m, hCB j m, hCP j m⟩, ha, hb, hp⟩

/-- The stage estimates of the mixed construction for the represented sequences, given bounds of
the particular fields and physical residual data for every finite prefix. The residual loss is
the fixed loss of band `N + 1`. -/
noncomputable def stageEstimatesOfComponentBounds {LA LP : ℕ → ℝ}
    (hsA : ∀ j, ContDiffOn ℝ ∞ (particularA j) (CutStageEstimates.physicalSublevel h qbig))
    (hsP : ∀ j, ContDiffOn ℝ ∞ (particularP j) (CutStageEstimates.physicalSublevel h qbig))
    (hbA : ∀ j m, Bound qbig (particularA j) m (SelectedIterationLedger.gain h (j + 1) - LA m))
    (hbP : ∀ j m, Bound qbig (particularP j) m (SelectedIterationLedger.gain h (j + 1) - LP m))
    (hqbig : 0 < qbig) (hGeom : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (d : ∀ J, SelectedCycleResidualBounds.PhysicalData B (N + 1)
      (SelectedCyclePreservation.state B N0 J).state
      (MixedDiagonalResidual.uncutVelocity A Bdirect J)
      (DiagonalJetBounds.uncutPrefix P (J + 1))) :
    MixedCandidateAssembly.StageEstimates h qbig A Bdirect P := by
  let hr := represented_raw_bounds R M hN W particularA particularP hq WA WP e hsA hsP hbA hbP
  let CA := hr.choose
  let CB := hr.choose_spec.choose
  let CP := hr.choose_spec.choose_spec.choose
  have hc := hr.choose_spec.choose_spec.choose_spec
  have hsa := e.potential_smooth R M hN W particularA particularP hq WA WP hsA
  have hsb := e.direct_smooth R M hN W particularA particularP hq WA WP
  have hsp := e.pressure_smooth R M hN W particularA particularP hq WA WP hsP
  refine {
    smooth := Fin.cases hsa (Fin.cases hsb (Fin.cases hsp (fun i ↦ Fin.elim0 i)))
    gain := SelectedIterationLedger.gain h
    gain_zero := SelectedIterationLedger.gain_nonneg outgoing.data.h_pos.le 0
    gain_pos := fun _ hj ↦ SelectedIterationLedger.gain_pos outgoing.data.h_pos hj
    gain_mono := SelectedIterationLedger.gain_monotone outgoing.data.h_pos.le
    gain_top := SelectedIterationLedger.gain_tendsto_atTop outgoing.data.h_pos
    loss := ![potentialLoss LA, PhysicalStageBounds.directLoss h 0, pressureLoss LP]
    constant := ![CA, CB, CP]
    logPower := fun _ _ _ ↦ 0
    raw_bound := Fin.cases hc.2.1
      (Fin.cases hc.2.2.1 (Fin.cases hc.2.2.2 (fun i ↦ Fin.elim0 i)))
    backgroundLoss := backgroundLoss LA WA.alpha WA.shift
    residualLoss := SelectedCycleResidualBounds.fixedLoss
    finite_background := ?_
    finite_residual := ?_ }
  · have hU :=
      CutStageEstimates.physicalSublevel_open outgoing.data.h_pos outgoing.data.h_lt_half qbig
    have hlU := InitializedPhysicalBackground.endpoint_sublevel
      outgoing.data.h_pos outgoing.data.h_lt_half hqbig
    apply MixedFiniteBackground.mixed_background_from_initial hU hlU
      (GlobalBaseError.originPast_before.and hlU)
      (SelectedBaseVelocityBounds.endpoint_q_small outgoing.data.h_pos outgoing.data.h_lt_half)
      hsa hsb hc.2.1 hc.2.2.1 (fun j _ ↦ SelectedIterationLedger.gain_nonneg
        outgoing.data.h_pos.le j)
    intro m
    simpa only [initialTemporalInput, initialRankInput,
      initialAngularInput, MeanInput.ofMoving, min_self] using
      represented_initial_rate certificate modulation upper B WA
        (initialTemporalInput B N0 N hN) (initialRankInput B N0 N hN)
        (initialAngularInput B N0 N hN) hU hlU e.potential_zero e.direct_zero m
  · exact SelectedCycleResidualBounds.finite_residual_rates hGeom (by omega)
      (fun _ ↦ SelectedCycleParameters.fixedParameters B N0)
      (fun J ↦ MixedDiagonalResidual.uncutVelocity A Bdirect J)
      (fun J ↦ DiagonalJetBounds.uncutPrefix P (J + 1))
      (fun J ↦ SelectedCyclePreservation.broad_invariant (R.invariant J)) d

end MixedSequence

/-! ## The fields and native source data of the fixed run -/

/-- The glued current-band potential of stage `j` of the fixed run. -/
noncomputable def currentPotential (B N0 N : ℕ) (j : ℕ) : VelocityField :=
  SelectedValidBandWaves.potential (SelectedCyclePreservation.state B N0 j) N

/-- The glued current-band pressure of stage `j` of the fixed run. -/
noncomputable def currentPressure (B N0 N : ℕ) (j : ℕ) : PressureField :=
  SelectedValidBandWaves.pressure (SelectedCyclePreservation.state B N0 j) N

/-- Transfer a uniform estimate on comparable current bands to their
glued representative.  The bound has no factor counting charts. -/
private theorem glued_bound_of_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {f : ℕ → SpaceTime → E} {qbig r : ℝ} (m : ℕ)
    (hf : ValidDyadicBandCover.Compatible h N f) (hq : qbig ≤ ChartScales.Q N)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, N ≤ n → ∀ w ∈ ValidDyadicBandCover.band h n,
      PhysicalWaveSum.physicalQ h w ≤ ChartScales.Q n → PhysicalWaveSum.physicalQ h w ≤ 1 →
      ‖iteratedFDeriv ℝ m (f n) w‖ ≤ C * PhysicalWaveSum.physicalQ h w ^ r) :
    Bound qbig (ValidDyadicBandCover.field h N f) m r := by
  obtain ⟨C, hC, hb⟩ := hb
  refine ⟨C, hC, fun w hw hqw ↦ ?_⟩
  exact ValidDyadicBandCover.field_jet_bound_at outgoing.data.h_pos outgoing.data.h_lt_half
    hf hw.1 (hw.2.le.trans hq) m
    (fun n hn hband hcomp ↦ hb n hn w hband hcomp hqw)

/-- Choice of a nonnegative constant for every nonzero mode. -/
private theorem choose_mode_constants {P : ℤ → ℝ → Prop}
    (hP : ∀ k, k ≠ 0 → ∃ C : ℝ, 0 ≤ C ∧ P k C) :
    ∃ C : ℤ → ℝ, (∀ k, 0 ≤ C k) ∧ ∀ k, k ≠ 0 → P k (C k) := by
  classical
  have hs (k : ℤ) : ∃ C : ℝ, 0 ≤ C ∧ (k ≠ 0 → P k C) := by
    by_cases hk : k = 0
    · exact ⟨0, le_rfl, fun hn ↦ (hn hk).elim⟩
    · obtain ⟨C, hC, hc⟩ := hP k hk
      exact ⟨C, hC, fun _ ↦ hc⟩
  choose C hC hc using hs
  exact ⟨C, hC, hc⟩

/-- A bound `C_k Q^r` on every nonzero mode, uniform over labels and bands, bounds a band field
whose `m`-jet is at most 2250 times the sum of its mode bounds. The mode constants are summed
before the band and the point are chosen. -/
private theorem bound_of_modes {L E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ)
    {r : ℝ} (J : Finset ℤ) (f : L → ℤ → ℕ → SpaceTime → E) (F : ℕ → SpaceTime → E)
    (hF : ∀ (n : ℕ) (w : SpaceTime), w ∈ ValidDyadicBandCover.band h n → ∀ C : ℤ → ℝ,
      (∀ k, 0 ≤ C k) → (∀ l k, k ≠ 0 → ‖iteratedFDeriv ℝ m (f l k n) w‖ ≤ C k) →
      ‖iteratedFDeriv ℝ m (F n) w‖ ≤ 2250 * ∑ k ∈ J, C k)
    (hb : ∀ k : ℤ, k ≠ 0 → ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : L) (n : ℕ), 4 ≤ n →
      ∀ w ∈ ValidDyadicBandCover.band h n, PhysicalWaveSum.physicalQ h w ≤ 1 →
      ‖iteratedFDeriv ℝ m (f l k n) w‖ ≤ C * PhysicalWaveSum.physicalQ h w ^ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 4 ≤ n → ∀ w ∈ ValidDyadicBandCover.band h n,
      PhysicalWaveSum.physicalQ h w ≤ 1 →
      ‖iteratedFDeriv ℝ m (F n) w‖ ≤ C * PhysicalWaveSum.physicalQ h w ^ r := by
  classical
  obtain ⟨C, hC, hc⟩ := choose_mode_constants hb
  refine ⟨2250 * ∑ k ∈ J, C k,
    mul_nonneg (by norm_num) (Finset.sum_nonneg (fun k _ ↦ hC k)), ?_⟩
  intro n hn w hw hq
  have hq0 := (PhysicalWaveSum.physicalQ_pos outgoing.data.h_pos outgoing.data.h_lt_half hw.1).le
  exact (hF n w hw (fun k ↦ C k * PhysicalWaveSum.physicalQ h w ^ r)
    (fun k ↦ mul_nonneg (hC k) (Real.rpow_nonneg hq0 r))
    (fun l k hk ↦ hc k hk l n hn w hw hq)).trans_eq (by rw [← Finset.sum_mul, mul_assoc])

section HarmonicSums

variable {B N0 : ℕ} {σ : ℝ} {x : CycleState (SelectedInitialization.Index B N0)}
  (H : SelectedParticularCycleData.Invariant σ x)
  (hGeom : SelectedCarrierGeometry.geometricThreshold ≤ N0)

include H hGeom

/-- A bound on every nonzero local potential mode, uniform over labels and bands, bounds the local
potential. -/
private theorem localPotential_bound_of_modes (m : ℕ) {r : ℝ}
    (hb : ∀ k : ℤ, k ≠ 0 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (l : SelectedParticularStageControls.Label B N0) (n : ℕ), 4 ≤ n →
      ∀ w ∈ ValidDyadicBandCover.band h n, PhysicalWaveSum.physicalQ h w ≤ 1 →
      ‖iteratedFDeriv ℝ m (SelectedCurrentParticularPhysical.localPotentialMode
        (SelectedCycleParameters.particularState x) l k n) w‖ ≤
          C * PhysicalWaveSum.physicalQ h w ^ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 4 ≤ n → ∀ w ∈ ValidDyadicBandCover.band h n,
      PhysicalWaveSum.physicalQ h w ≤ 1 →
      ‖iteratedFDeriv ℝ m (SelectedValidBandWaves.localPotential x n) w‖ ≤
        C * PhysicalWaveSum.physicalQ h w ^ r :=
  bound_of_modes m (ParticularWaveAssembly.modes x.coefficients.residualBand)
    (SelectedCurrentParticularPhysical.localPotentialMode
      (SelectedCycleParameters.particularState x))
    (SelectedValidBandWaves.localPotential x)
    (fun n _ hw C hC hc ↦ CurrentParticularLabelBounds.localPotential_jet_bound_of_invariant H
      hGeom n m hw C (fun k _ ↦ hC k)
      (fun l _ k hk _ ↦ hc l k ((ParticularWaveAssembly.mem_modes _ _).mp hk).1)) hb

/-- A bound on every nonzero local pressure mode, uniform over labels and bands, bounds the local
pressure. -/
private theorem localPressure_bound_of_modes (m : ℕ) {r : ℝ}
    (hb : ∀ k : ℤ, k ≠ 0 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (l : SelectedParticularStageControls.Label B N0) (n : ℕ), 4 ≤ n →
      ∀ w ∈ ValidDyadicBandCover.band h n, PhysicalWaveSum.physicalQ h w ≤ 1 →
      ‖iteratedFDeriv ℝ m (SelectedCurrentParticularPhysical.localPressureMode
        (SelectedCycleParameters.particularState x) l k n) w‖ ≤
          C * PhysicalWaveSum.physicalQ h w ^ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 4 ≤ n → ∀ w ∈ ValidDyadicBandCover.band h n,
      PhysicalWaveSum.physicalQ h w ≤ 1 →
      ‖iteratedFDeriv ℝ m (SelectedValidBandWaves.localPressure x n) w‖ ≤
        C * PhysicalWaveSum.physicalQ h w ^ r :=
  bound_of_modes m (ParticularWaveAssembly.modes x.coefficients.residualBand)
    (SelectedCurrentParticularPhysical.localPressureMode
      (SelectedCycleParameters.particularState x))
    (SelectedValidBandWaves.localPressure x)
    (fun n _ hw C hC hc ↦ CurrentParticularLabelBounds.localPressure_jet_bound_of_invariant H
      hGeom n m hw C (fun k _ ↦ hC k)
      (fun l _ k hk _ ↦ hc l k ((ParticularWaveAssembly.mem_modes _ _).mp hk).1)) hb

end HarmonicSums

section Run

variable {B N0 N : ℕ} (R : SelectedStageEstimates.RunData B N0)

include R

omit R in
/-- The stage gain is at most the exponent of the current fields. -/
private theorem gain_le_current_exponent (j : ℕ) :
    SelectedIterationLedger.gain h (j + 1) ≤ h *
      ((1 / 2 + SelectedIterationLedger.sigma j) + 1 / 2) := by
  have hg := SelectedIterationLedger.gain_le_wave outgoing.data.h_pos.le
    (ChartScales.kappa_small.trans (by norm_num)) (Nat.succ_pos j)
  rw [← SelectedStageEstimates.nativePotential_eq_ledger j] at hg
  apply hg.trans
  apply mul_le_mul_of_nonneg_left _ outgoing.data.h_pos.le
  have hk : 0 ≤ ChartScales.kappa := by norm_num [ChartScales.kappa]
  linarith

omit R in
/-- The current-phase loss is at most the physical wave loss. -/
private theorem current_loss_le_wave (degree : ℝ) (m : ℕ) :
    degree + (2 * h) * (m : ℝ) + PhysicalGraphBounds.graphLoss m + 1 ≤
      PhysicalGraphBounds.waveLoss h m + degree := by
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hh : 0 ≤ 2 - 3 * h := by linarith [outgoing.data.h_lt_half]
  have hb := mul_nonneg hh hm
  unfold PhysicalGraphBounds.waveLoss
  nlinarith

/-- Derivative bound for the current potential of stage `j`. -/
theorem current_potential_bound
    (C : ∀ j, SelectedCycleCoherence.Coherent (SelectedCyclePreservation.state B N0 j))
    (hGeom : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (hN : 4 ≤ N) {qbig : ℝ} (hq : qbig ≤ ChartScales.Q N) (j m : ℕ) :
    Bound qbig (currentPotential B N0 N j) m
      (SelectedIterationLedger.gain h (j + 1) - PhysicalStageBounds.potentialLoss h h 0 m) := by
  obtain ⟨K, hK, hb⟩ := localPotential_bound_of_modes (R.invariant j) hGeom m
    (fun k hk ↦ SelectedCurrentParticularBounds.current_potential_mode_bound
      (R.invariant j) hGeom k hk m)
  have hg : Bound qbig (currentPotential B N0 N j) m
      (h * ((1 / 2 + SelectedIterationLedger.sigma j) + 1 / 2) -
        SelectedCurrentParticularBounds.currentLoss h (2 * h) m) :=
    glued_bound_of_local m (SelectedValidBandWaves.compatible (R.invariant j) (C j) hGeom
      SelectedCoreSupport.refinedCarrier_closed (fun _ _ ↦ subset_rfl) N).1 hq
      ⟨K, hK, fun n hn w hw _ hqw ↦ hb n (hN.trans hn) w hw hqw⟩
  apply weaken_bound outgoing.data.h_pos outgoing.data.h_lt_half _ hg
  have hgain := gain_le_current_exponent j
  have hloss : _ ≤ PhysicalStageBounds.potentialLoss h h 0 m :=
    (current_loss_le_wave h m).trans (le_max_left _ _)
  unfold SelectedCurrentParticularBounds.currentLoss
  linarith

/-- Derivative bound for the current pressure of stage `j`. -/
theorem current_pressure_bound
    (C : ∀ j, SelectedCycleCoherence.Coherent (SelectedCyclePreservation.state B N0 j))
    (hGeom : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (hN : 4 ≤ N) {qbig : ℝ} (hq : qbig ≤ ChartScales.Q N) (j m : ℕ) :
    Bound qbig (currentPressure B N0 N j) m
      (SelectedIterationLedger.gain h (j + 1) -
        PhysicalStageBounds.pressureLoss h (2 * CoordinateAlgebra.A h) 0 m) := by
  obtain ⟨K, hK, hb⟩ := localPressure_bound_of_modes (R.invariant j) hGeom m
    (fun k hk ↦ SelectedCurrentParticularBounds.current_pressure_mode_bound
      (R.invariant j) hGeom k hk m)
  have hg : Bound qbig (currentPressure B N0 N j) m
      (h * ((1 / 2 + SelectedIterationLedger.sigma j) + 1 / 2) -
        SelectedCurrentParticularBounds.currentLoss (2 * CoordinateAlgebra.A h) (2 * h) m) :=
    glued_bound_of_local m (SelectedValidBandWaves.compatible (R.invariant j) (C j) hGeom
      SelectedCoreSupport.refinedCarrier_closed (fun _ _ ↦ subset_rfl) N).2 hq
      ⟨K, hK, fun n hn w hw _ hqw ↦ hb n (hN.trans hn) w hw hqw⟩
  apply weaken_bound outgoing.data.h_pos outgoing.data.h_lt_half _ hg
  have hgain := gain_le_current_exponent j
  have hloss : _ ≤ PhysicalStageBounds.pressureLoss h (2 * CoordinateAlgebra.A h) 0 m :=
    (current_loss_le_wave (2 * CoordinateAlgebra.A h) m).trans (le_max_left _ _)
  unfold SelectedCurrentParticularBounds.currentLoss
  linarith

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {I K : Type*}
  (M : SelectedMeanPhysicalData.InitialCycleInput B N0 N
    (fun _ ↦ SelectedCycleParameters.fixedParameters B N0))
  (hN : 4 ≤ N) (W : SignedInputs D I K)

/-- The representation record for the glued particular fields and the initial primary wave
data. -/
abbrev GluedRepresentations (qbig : ℝ)
    (A Bdirect : ℕ → VelocityField) (P : ℕ → PressureField) : Prop :=
  Representations R M hN W (currentPotential B N0 N) (currentPressure B N0 N)
    (InitialPhysicalData.potentialWaveData B N0) (InitialPhysicalData.pressureWaveData B N0)
    A Bdirect P (qbig := qbig)

/-- The stage estimates of the mixed construction, built from the glued current-band rates, the
signed and mean data and the finite-prefix residual data. -/
noncomputable def gluedStageEstimates
    (C : ∀ j, SelectedCycleCoherence.Coherent (SelectedCyclePreservation.state B N0 j))
    {qbig : ℝ} (hq : qbig ≤ ChartScales.Q N) (hqbig : 0 < qbig)
    (hGeom : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (A Bdirect : ℕ → VelocityField) (P : ℕ → PressureField)
    (e : GluedRepresentations R M hN W qbig A Bdirect P)
    (d : ∀ J, SelectedCycleResidualBounds.PhysicalData B (N + 1)
      (SelectedCyclePreservation.state B N0 J).state
      (MixedDiagonalResidual.uncutVelocity A Bdirect J)
      (DiagonalJetBounds.uncutPrefix P (J + 1))) :
    MixedCandidateAssembly.StageEstimates h qbig A Bdirect P := by
  have fields j := SelectedValidBandWaves.fields_smooth (R.invariant j) (C j) hGeom
    SelectedCoreSupport.refinedCarrier_closed (fun _ _ ↦ subset_rfl) hq
  let E := stageEstimatesOfComponentBounds R M hN W
    (currentPotential B N0 N) (currentPressure B N0 N) hq
    (InitialPhysicalData.potentialWaveData B N0) (InitialPhysicalData.pressureWaveData B N0) e
    (fun j ↦ (fields j).1) (fun j ↦ (fields j).2)
    (current_potential_bound R C hGeom hN hq)
    (current_pressure_bound R C hGeom hN hq) hqbig hGeom d
  have hA : (E.loss 0) = PhysicalStageBounds.potentialLoss h h 0 := by
    funext m
    exact max_self _
  have hP : (E.loss 2) = PhysicalStageBounds.pressureLoss h (2 * CoordinateAlgebra.A h) 0 := by
    funext m
    exact max_self _
  have hBg : E.backgroundLoss = SelectedStageEstimates.backgroundLoss 1 (-h) := by
    change backgroundLoss (PhysicalStageBounds.potentialLoss h h 0) 1 (-h) = _
    funext m
    simp only [backgroundLoss, SelectedStageEstimates.backgroundLoss,
      MixedFiniteBackground.initialBackgroundLoss, potentialLoss, max_self]
  refine { E with
    loss := ![PhysicalStageBounds.potentialLoss h h 0, E.loss 1,
      PhysicalStageBounds.pressureLoss h (2 * CoordinateAlgebra.A h) 0]
    backgroundLoss := SelectedStageEstimates.backgroundLoss 1 (-h)
    raw_bound := ?_
    finite_background := ?_ }
  · intro c
    fin_cases c
    · change CutStageEstimates.RawStageBounds _ _ _ (PhysicalStageBounds.potentialLoss h h 0) _ _ _
      rw [← hA]
      exact E.raw_bound 0
    · exact E.raw_bound 1
    · change CutStageEstimates.RawStageBounds _ _ _
        (PhysicalStageBounds.pressureLoss h (2 * CoordinateAlgebra.A h) 0) _ _ _
      rw [← hP]
      exact E.raw_bound 2
  · rw [← hBg]
    exact E.finite_background

end Run

end NavierStokes.GluedStageEstimates
