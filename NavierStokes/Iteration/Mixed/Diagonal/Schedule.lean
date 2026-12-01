/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Iteration.Diagonal.CutStageEstimates

/-!
# One physical diagonal schedule for a finite family of fields

The summation lemma (Lemma 5.4) uses one scale sequence for all fields. Here
a single integer schedule controls finitely many sequences whose values may
lie in different normed spaces, and the initial stage is kept in every full
sum. For the mixed Navier–Stokes field, the three components are the
potential, the direct velocity and the pressure, and their losses are
combined into one loss function.

## Main definitions

* `Component`, `family`: the three components and their sequences.
* `commonLoss`: the cut loss built from the largest raw loss.

## Main results

* `family_raw_bounds`: raw bounds for all components with one common loss.
* `exists_gapped_local_schedule`: one cutoff schedule for a finite family of fields, with
  `G j (a j) ≤ a (j + 1)` for a prescribed gap function `G`.
* `exists_local_schedule`: the same schedule without gaps.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 5.4: one sequence of cutoff scales for all components of the tuples (5.29) in the sum
  (5.34).
-/

noncomputable section

namespace NavierStokes.MixedDiagonalSchedule

open Set Function Filter ProblemStatement
open scoped Topology ContDiff BigOperators


/-- The three components: potential, direct velocity and pressure. -/
abbrev Component := Fin 3

namespace Component

/-- The potential component. -/
noncomputable def potential : Component := 0
/-- The direct velocity component. -/
noncomputable def direct : Component := 1
/-- The pressure component. -/
noncomputable def pressure : Component := 2

end Component

/-- The value space of a component: `ℝ³` for the two velocities and `ℝ` for the pressure. -/
@[reducible] noncomputable def ComponentSpace (c : Component) : Type :=
  if c = 2 then ℝ else ℝ^3

/-- Normed group structure on each component space. -/
noncomputable instance (c : Component) : NormedAddCommGroup (ComponentSpace c) :=
  Fin.cases (inferInstance : NormedAddCommGroup ℝ^3)
    (Fin.cases (inferInstance : NormedAddCommGroup ℝ^3)
      (Fin.cases (inferInstance : NormedAddCommGroup ℝ) (fun i ↦ Fin.elim0 i))) c

/-- Normed space structure on each component space. -/
noncomputable instance (c : Component) : NormedSpace ℝ (ComponentSpace c) :=
  Fin.cases (inferInstance : NormedSpace ℝ ℝ^3)
    (Fin.cases (inferInstance : NormedSpace ℝ ℝ^3)
      (Fin.cases (inferInstance : NormedSpace ℝ ℝ) (fun i ↦ Fin.elim0 i))) c

/-- The potential, direct velocity and pressure sequences as one family indexed by component. -/
noncomputable def family (A B : ℕ → VelocityField) (P : ℕ → PressureField) :
    (c : Component) → ℕ → SpaceTime → ComponentSpace c :=
  Fin.cases A (Fin.cases B (Fin.cases P (fun i ↦ Fin.elim0 i)))

/-- Component selection for scalar data indexed by stage and order. -/
noncomputable def scalarFamily (A B P : ℕ → ℕ → ℝ) : Component → ℕ → ℕ → ℝ :=
  Fin.cases A (Fin.cases B (Fin.cases P (fun i ↦ Fin.elim0 i)))

/-- The largest of the three raw losses at order `m`. -/
noncomputable def commonRawLoss (LA LB LP : ℕ → ℝ) (m : ℕ) : ℝ :=
  max (LA m) (max (LB m) (LP m))

/-- The cut loss built from the largest raw loss. -/
noncomputable def commonLoss (LA LB LP : ℕ → ℝ) : ℕ → ℝ :=
  CutStageEstimates.cutLoss (commonRawLoss LA LB LP)

/-- The potential loss is at most the common raw loss. -/
private theorem potential_loss_le (LA LB LP : ℕ → ℝ) (m : ℕ) :
    LA m ≤ commonRawLoss LA LB LP m := le_max_left _ _

/-- The direct velocity loss is at most the common raw loss. -/
private theorem direct_loss_le (LA LB LP : ℕ → ℝ) (m : ℕ) :
    LB m ≤ commonRawLoss LA LB LP m := (le_max_left _ _).trans (le_max_right _ _)

/-- The pressure loss is at most the common raw loss. -/
private theorem pressure_loss_le (LA LB LP : ℕ → ℝ) (m : ℕ) :
    LP m ≤ commonRawLoss LA LB LP m := (le_max_right _ _).trans (le_max_right _ _)

section RawLoss

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Raw stage bounds persist when the loss is enlarged and the constants replaced by their
absolute values. -/
private theorem raw_bounds_mono_loss {q : E → ℝ} {A : ℕ → E → V}
    {g L L' : ℕ → ℝ} {C p : ℕ → ℕ → ℝ} {S : Set E}
    (hpos : ∀ x ∈ S, 0 < q x) (hL : ∀ m, L m ≤ L' m)
    (hb : CutStageEstimates.RawStageBounds q A g L C p S) :
    CutStageEstimates.RawStageBounds q A g L' (fun j m ↦ |C j m|) p S := by
  intro j hj m x hx hq1
  have hqx := hpos x hx
  have hl : 0 ≤ (1 + |Real.log (q x)|) ^ p j m := Real.rpow_nonneg (by positivity) _
  calc
    _ ≤ C j m * (1 + |Real.log (q x)|) ^ p j m * q x ^ (g j - L m) := hb j hj m x hx hq1
    _ ≤ |C j m| * (1 + |Real.log (q x)|) ^ p j m * q x ^ (g j - L m) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hl)
        (Real.rpow_nonneg hqx.le _)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hqx hq1 (sub_le_sub_left (hL m) _))
      (mul_nonneg (abs_nonneg _) hl)

/-- Suppressing stage zero does not change any positive-stage estimate. -/
private theorem cut_bounds_of_positiveStages {a : ℕ → ℝ} {q : E → ℝ}
    {A : ℕ → E → V} {g L : ℕ → ℝ} {S : Set E}
    (hb : DiagonalJetBounds.CutStageBounds a q (CutStageEstimates.positiveStages A) g L S) :
    DiagonalJetBounds.CutStageBounds a q A g L S := by
  intro j hj m hm x hx
  have he : SolenoidalDiagonal.cutStage a q (CutStageEstimates.positiveStages A) j =
      SolenoidalDiagonal.cutStage a q A j := by
    funext y
    simp only [SolenoidalDiagonal.cutStage, CutStageEstimates.positiveStages_of_pos hj]
  have hjb := hb j hj m hm x hx
  rwa [he] at hjb

end RawLoss

/-- Combine the three derivative losses before choosing a common schedule.
On `0 < q ≤ 1`, a larger loss gives a weaker power bound, so each component
keeps its own coefficient and logarithmic factor while sharing one exponent. -/
theorem family_raw_bounds {h : ℝ} {S : Set SpaceTime}
    (hpos : ∀ x ∈ S, 0 < PhysicalWaveSum.physicalQ h x)
    {A B : ℕ → VelocityField} {P : ℕ → PressureField}
    {g LA LB LP : ℕ → ℝ} {CA CB CP pA pB pP : ℕ → ℕ → ℝ}
    (hA : CutStageEstimates.RawStageBounds (PhysicalWaveSum.physicalQ h) A g LA CA pA S)
    (hB : CutStageEstimates.RawStageBounds (PhysicalWaveSum.physicalQ h) B g LB CB pB S)
    (hP : CutStageEstimates.RawStageBounds (PhysicalWaveSum.physicalQ h) P g LP CP pP S) :
    ∀ c, CutStageEstimates.RawStageBounds (PhysicalWaveSum.physicalQ h) (family A B P c) g
      (commonRawLoss LA LB LP)
      (scalarFamily (fun j m ↦ |CA j m|) (fun j m ↦ |CB j m|) (fun j m ↦ |CP j m|) c)
      (scalarFamily pA pB pP c) S := by
  intro c
  fin_cases c
  · exact raw_bounds_mono_loss hpos (potential_loss_le LA LB LP) hA
  · exact raw_bounds_mono_loss hpos (direct_loss_le LA LB LP) hB
  · exact raw_bounds_mono_loss hpos (pressure_loss_le LA LB LP) hP

section InitialStage

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ E] in
/-- The full sum is the cut initial stage plus the sum of the positive stages. -/
private theorem full_sum_eq_initial_add_positive {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    {q : E → ℝ} {x : E} (hq : ContinuousAt q x) (hpos : 0 < q x) (A : ℕ → E → V) :
    SolenoidalDiagonal.potentialSum a q A x = SolenoidalDiagonal.cutStage a q A 0 x +
      SolenoidalDiagonal.potentialSum a q (CutStageEstimates.positiveStages A) x := by
  have hs := SolenoidalDiagonal.summable_cutStage ha hq hpos A
  have hp := SolenoidalDiagonal.summable_cutStage ha hq hpos (CutStageEstimates.positiveStages A)
  have ht : ∀ n, SolenoidalDiagonal.cutStage a q (CutStageEstimates.positiveStages A) (n + 1) x =
      SolenoidalDiagonal.cutStage a q A (n + 1) x := by
    intro n
    simp only [SolenoidalDiagonal.cutStage, CutStageEstimates.positiveStages_of_pos
      (Nat.succ_pos n)]
  rw [SolenoidalDiagonal.potentialSum, hs.tsum_eq_zero_add]
  rw [SolenoidalDiagonal.potentialSum, hp.tsum_eq_zero_add]
  simp only [SolenoidalDiagonal.cutStage, CutStageEstimates.positiveStages_zero, Pi.zero_apply,
    smul_zero, zero_add] at *
  simp only [← ht]

end InitialStage

/-- Before the terminal time the cut sum splits into the cut stage zero and the cut sum of the
positive stages. -/
private theorem physical_initial_split {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {a : ℕ → ℕ} (ha : StrictMono a) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (A : ℕ → SpaceTime → V) :
    EqOn (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ)) (PhysicalWaveSum.physicalQ h) A)
      (fun w ↦ SolenoidalDiagonal.cutStage (fun j ↦ (a j : ℝ))
        (PhysicalWaveSum.physicalQ h) A 0 w +
        SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ)) (PhysicalWaveSum.physicalQ h)
          (CutStageEstimates.positiveStages A) w)
      PhysicalWaveSum.preterminal := by
  intro w hw
  exact full_sum_eq_initial_add_positive (SolenoidalDiagonal.realScales_tendsto ha)
    (PhysicalWaveSum.physicalQ_smoothAt hh hh1 hw).continuousAt
      (PhysicalWaveSum.physicalQ_pos hh hh1 hw) A

section LocalStages

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The full sum is smooth on the preterminal region if the positive sum is and stage zero is
smooth where `q < qbig`. -/
private theorem full_sum_smooth_of_initial {h qbig : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {a : ℕ → ℕ} (ha : StrictMono a) (ha0 : 0 < a 0) (hrecip : 1 / (a 0 : ℝ) < qbig)
    {A : ℕ → SpaceTime → V}
    (hA0 : ContDiffOn ℝ ∞ (A 0) (CutStageEstimates.physicalSublevel h qbig))
    (hp : ContDiffOn ℝ ∞
      (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ)) (PhysicalWaveSum.physicalQ h)
        (CutStageEstimates.positiveStages A)) PhysicalWaveSum.preterminal) :
    ContDiffOn ℝ ∞
      (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ)) (PhysicalWaveSum.physicalQ h) A)
      PhysicalWaveSum.preterminal := by
  have hq : ContDiffOn ℝ ∞ (PhysicalWaveSum.physicalQ h) PhysicalWaveSum.preterminal :=
    fun w hw ↦ (PhysicalWaveSum.physicalQ_smoothAt hh hh1 hw).contDiffWithinAt
  have ha0' : (0 : ℝ) < a 0 := by exact_mod_cast ha0
  have hgap : 1 < (a 0 : ℝ) * qbig := by
    simpa only [mul_comm] using (div_lt_iff₀ ha0').mp hrecip
  have hzero := CutStageEstimates.cut_product_smooth_of_sublevel
    PhysicalWaveSum.preterminal_open hq hA0 ha0' hgap
  exact (hzero.add hp).congr (fun w hw ↦ physical_initial_split hh hh1 ha A hw)

end LocalStages

/-- One cutoff schedule works for a finite family of fields with values in different normed spaces:
it gives cut-stage bounds, `1/a_j < qbig`, a first scale `a 0 ≥ lower` and `G j (a j) ≤ a (j + 1)`
for a prescribed lower bound `lower` and gap function `G`, and full sums, stage zero included,
smooth on the preterminal region. -/
theorem exists_gapped_local_schedule {ι : Type*} [Finite ι] {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {h qbig : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (hqbig : 0 < qbig)
    {S : Set SpaceTime} (hS : S ⊆ PhysicalWaveSum.preterminal)
    {A : ∀ i, ℕ → SpaceTime → V i}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) (CutStageEstimates.physicalSublevel h qbig))
    (g L : ℕ → ℝ) (C p : ι → ℕ → ℕ → ℝ)
    (hraw : ∀ i, CutStageEstimates.RawStageBounds (PhysicalWaveSum.physicalQ h)
      (A i) g L (C i) (p i) (S ∩ CutStageEstimates.physicalSublevel h qbig))
    (hg : ∀ j, 1 ≤ j → 0 < g j) (lower : ℕ) (G : ℕ → ℕ → ℕ) :
    ∃ a : ℕ → ℕ, lower ≤ a 0 ∧ (∀ j, 0 < a j) ∧
      (∀ j, 2 * a j ≤ a (j + 1)) ∧ (∀ j, G j (a j) ≤ a (j + 1)) ∧ StrictMono a ∧
      Tendsto (fun j ↦ (a j : ℝ)) atTop atTop ∧
      (∀ j, 1 / (a j : ℝ) < qbig) ∧
      (∀ i, DiagonalJetBounds.CutStageBounds (fun j ↦ (a j : ℝ))
        (PhysicalWaveSum.physicalQ h) (A i) (fun j ↦ g j / 2)
        (CutStageEstimates.cutLoss L) S) ∧
      (∀ i, ContDiffOn ℝ ∞
        (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
          (PhysicalWaveSum.physicalQ h) (A i)) PhysicalWaveSum.preterminal) := by
  obtain ⟨a, hal, hap, had, hag, ham, hat, hrecip, hb⟩ :=
    CutStageEstimates.exists_physical_gapped_cut_bounds hh hh1 hqbig hS
      (fun i j _ ↦ hA i j) g L C p hraw hg lower G
  exact ⟨a, hal, hap, had, hag, ham, hat, hrecip,
    fun i ↦ cut_bounds_of_positiveStages (hb i).1,
    fun i ↦ full_sum_smooth_of_initial hh hh1 ham (hap 0) (hrecip 0) (hA i 0) (hb i).2⟩

/-- One cutoff schedule works for a finite family of fields with values in different normed spaces:
it gives cut-stage bounds, `1/a_j < qbig`, and full sums, stage zero included, smooth on the
preterminal region. -/
theorem exists_local_schedule {ι : Type*} [Finite ι] {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {h qbig : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (hqbig : 0 < qbig)
    {S : Set SpaceTime} (hS : S ⊆ PhysicalWaveSum.preterminal)
    {A : ∀ i, ℕ → SpaceTime → V i}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) (CutStageEstimates.physicalSublevel h qbig))
    (g L : ℕ → ℝ) (C p : ι → ℕ → ℕ → ℝ)
    (hraw : ∀ i, CutStageEstimates.RawStageBounds (PhysicalWaveSum.physicalQ h)
      (A i) g L (C i) (p i) (S ∩ CutStageEstimates.physicalSublevel h qbig))
    (hg : ∀ j, 1 ≤ j → 0 < g j) (lower : ℕ) :
    ∃ a : ℕ → ℕ, lower ≤ a 0 ∧ (∀ j, 0 < a j) ∧
      (∀ j, 2 * a j ≤ a (j + 1)) ∧ StrictMono a ∧
      Tendsto (fun j ↦ (a j : ℝ)) atTop atTop ∧
      (∀ j, 1 / (a j : ℝ) < qbig) ∧
      (∀ i, DiagonalJetBounds.CutStageBounds (fun j ↦ (a j : ℝ))
        (PhysicalWaveSum.physicalQ h) (A i) (fun j ↦ g j / 2)
        (CutStageEstimates.cutLoss L) S) ∧
      (∀ i, ContDiffOn ℝ ∞
        (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
          (PhysicalWaveSum.physicalQ h) (A i)) PhysicalWaveSum.preterminal) := by
  obtain ⟨a, hal, hap, had, -, ham, hat, hrecip, hb, hs⟩ :=
    exists_gapped_local_schedule hh hh1 hqbig hS hA g L C p hraw hg lower fun _ _ ↦ 0
  exact ⟨a, hal, hap, had, ham, hat, hrecip, hb, hs⟩

end NavierStokes.MixedDiagonalSchedule
