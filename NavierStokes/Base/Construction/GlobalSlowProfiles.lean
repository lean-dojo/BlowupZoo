/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Base.Construction.GlobalSlowProfiles.Corrections
import CAS.ExactTactic
import CAS.CEGA
-- Makes ℝ's operations and other definitions irreducible outside modules; proofs here need it.
import CAS.Irreducible

/-!
# Globalization of the positive slow profiles

This is the coefficient induction of Section 5.3, with the extension of Section 5.2 at each
step. The positive-order slow profiles are built by one well-founded recursion over a `Scheme`:
each order starts from a localized seed of the local hierarchy, repairs the five total rows with
the moment corrections of `NavierStokes.Base.Construction.GlobalSlowProfiles.Corrections`, and
recomputes `β` and the pressure from the earlier orders. The last sections relate the resulting
profiles, in the squared radius `X = R ^ 2 / 2`, to the same local hierarchy near the axis.
The derivative of `√(2X)` comes from SymLean's `cas`, and the vanishing of the first
derivative of an even profile at the axis from LeanPDE's parity lemmas.

## Main definitions

* `Coefficient`: the four radial profiles of one slow order.
* `Scheme`: the order-zero data, the cutoff radii and the localized seeds.
* `Admissible`: a coefficient of order `n` with compact radial support and the seed values
  away from the repair patch.
* `profiles`: the coefficients produced by the recursion.
* `schemeFromHierarchy`: the scheme whose seeds are cutoff lifts of a local hierarchy.
* `xProfile`: an even profile written in the squared radius.

## Main results

* `profiles_moments`: all five total rows hold at every positive order.
* `profiles_beta_eq`: at positive order `β` is recomputed from the axial profile.
* `profiles_pressureCoefficient`: the exact global pressure row, with the preceding radial
  residual.
* `localizationFromHierarchy`: a scheme built from a local hierarchy localizes it.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 5.3: the coefficient induction of Proposition 5.3, each order constructed by Lemma 5.1 and
  extended by Lemma 5.2.
-/

noncomputable section

open Set Filter Function MeasureTheory
open scoped ContDiff Topology BigOperators

namespace NavierStokes.GlobalSlowProfiles

open SlowStressSupport (Exterior Field)

/-- The four radial profiles of one slow order: `φ`, the axial profile `U`, `β` and the pressure. -/
structure Coefficient (S : Set ℝ) where
  /-- The profile `φ` of the azimuthal field. -/
  phi : EvenProfile S
  /-- The axial profile `U`. -/
  axial : EvenProfile S
  /-- The profile `β`, recomputed from the axial profile. -/
  beta : EvenProfile S
  /-- The pressure profile. -/
  pressure : EvenProfile S

/-- The finite order-zero data and a sequence of localized seeds. The
constructor `schemeFromHierarchy` supplies the seeds from one
local hierarchy and one common cutoff. -/
structure Scheme (S : Set ℝ) (h C : ℝ) where
  /-- The parameter set and height satisfy the slow-profile domain conditions. -/
  domain : Domain S h
  /-- The angular normalization scale is nonzero. -/
  nonzero_scale : C ≠ 0
  /-- The exponent `λ` of the power-law angular mean `R ^ (-1 - 2 * λ)` on the repair patch. -/
  lam : ℝ
  /-- The power-law exponent is positive. -/
  lam_pos : 0 < lam
  /-- The inner radius of the repair patch; the seeds are kept for `|R| ≤ a`. -/
  a : ℝ
  /-- The outer radius of the repair patch; the seeds are kept for `R ≥ b`. -/
  b : ℝ
  /-- The support radius: every profile vanishes for `R ≥ B`. -/
  B : ℝ
  /-- The inner repair radius is positive. -/
  a_pos : 0 < a
  /-- The inner repair radius is strictly smaller than the outer repair radius. -/
  a_lt_b : a < b
  /-- The repair patch ends no later than the support radius. -/
  b_le_B : b ≤ B
  /-- The coefficient of the power-law angular mean on the repair patch, as a function
  of `η`. -/
  amplitude : ℝ → ℝ
  /-- The power-law amplitude is smooth on the parameter set. -/
  amplitude_smooth : ContDiffOn ℝ ∞ amplitude S
  /-- The power-law amplitude is nonzero throughout the parameter set. -/
  amplitude_ne : ∀ eta ∈ S, amplitude eta ≠ 0
  /-- The finite order-zero coefficient. -/
  base : Coefficient S
  /-- The base axial profile vanishes beyond the support radius. -/
  base_axial_exterior : Exterior B S base.axial
  /-- The base beta profile vanishes beyond the support radius. -/
  base_beta_exterior : Exterior B S base.beta
  /-- The base axial profile vanishes on the open repair patch. -/
  base_axial_patch : ∀ eta ∈ S, ∀ R ∈ Ioo a b, base.axial (R, eta) = 0
  /-- The base angular field equals the power-law background on the open repair patch. -/
  base_angular_patch : ∀ eta ∈ S, ∀ R ∈ Ioo a b,
    angularField C base.phi (R, eta) = FiveRowRank.background lam (amplitude eta) R
  /-- The localized axial seed of each order. -/
  seedAxial : ℕ → EvenProfile S
  /-- The localized `φ` seed of each order. -/
  seedPhi : ℕ → EvenProfile S
  /-- Each axial seed vanishes beyond the common support radius. -/
  seedAxial_exterior : ∀ n, Exterior B S (seedAxial n)
  /-- Each angular seed vanishes beyond the common support radius. -/
  seedPhi_exterior : ∀ n, Exterior B S (seedPhi n)

/-- The outer radius of a scheme is positive. -/
theorem Scheme.B_pos {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) : 0 < s.B :=
  s.a_pos.trans (s.a_lt_b.trans_le s.b_le_B)

/-- A coefficient of order `n` that vanishes outside radius `B`; `φ` and the pressure
are required only for `n > 0`. -/
structure Admissible {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) (n : ℕ) where
  /-- The coefficient of order `n`. -/
  data : Coefficient S
  /-- The axial coefficient vanishes beyond the support radius. -/
  axial_exterior : Exterior s.B S data.axial
  /-- The beta coefficient vanishes beyond the support radius. -/
  beta_exterior : Exterior s.B S data.beta
  /-- At positive order, the angular profile vanishes beyond the support radius. -/
  phi_exterior : 0 < n → Exterior s.B S data.phi
  /-- At positive order, the pressure coefficient vanishes beyond the support radius. -/
  pressure_exterior : 0 < n → Exterior s.B S data.pressure
  /-- The order-zero coefficient is the prescribed base coefficient. -/
  zero_data : n = 0 → data = s.base
  /-- At positive order, the axial coefficient agrees with its seed inside the inner radius. -/
  inner_axial : 0 < n → ∀ eta R, |R| ≤ s.a → data.axial (R, eta) = s.seedAxial n (R, eta)
  /-- At positive order, the angular profile agrees with its seed inside the inner radius. -/
  inner_phi : 0 < n → ∀ eta R, |R| ≤ s.a → data.phi (R, eta) = s.seedPhi n (R, eta)
  /-- At positive order, the axial coefficient agrees with its seed beyond the repair patch. -/
  outer_axial : 0 < n → ∀ eta R, s.b ≤ R → data.axial (R, eta) = s.seedAxial n (R, eta)
  /-- At positive order, the angular profile agrees with its seed beyond the repair patch. -/
  outer_phi : 0 < n → ∀ eta R, s.b ≤ R → data.phi (R, eta) = s.seedPhi n (R, eta)

/-- The axial profiles of the orders below `n`, with the seed at the other orders. -/
noncomputable def previousAxial {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) (n : ℕ)
    (previous : (j : ℕ) → j < n → Admissible s j) (j : ℕ) : EvenProfile S :=
  if hj : j < n then (previous j hj).data.axial else s.seedAxial n

/-- The `φ` profiles of the orders below `n`, with the seed at the other orders. -/
noncomputable def previousPhi {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) (n : ℕ)
    (previous : (j : ℕ) → j < n → Admissible s j) (j : ℕ) : EvenProfile S :=
  if hj : j < n then (previous j hj).data.phi else s.seedPhi n

/-- The `β` profiles of the orders below `n`, and zero elsewhere. -/
noncomputable def previousBeta {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) (n : ℕ)
    (previous : (j : ℕ) → j < n → Admissible s j) (j : ℕ) : EvenProfile S :=
  if hj : j < n then (previous j hj).data.beta else 0

/-- The radial source `ω / X` of the orders below `n`. -/
noncomputable def previousSource {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) (n : ℕ)
    (previous : (j : ℕ) → j < n → Admissible s j) : EvenProfile S :=
  previousOmegaDivX s.domain (previousAxial s n previous) (previousBeta s n previous) n

/-- The step at order `n`: `β` comes from `U`, the pressure from its source, and the
five radial moments of (5.10) and (5.11) vanish. -/
def StepProperties {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) (n : ℕ)
    (previous : (j : ℕ) → j < n → Admissible s j) (out : Admissible s n) : Prop :=
  out.data.beta = betaFromU s.domain (AxisSourceRegularity.slowOrder h n) out.data.axial ∧
  out.data.pressure = pressureFromSource s.domain.isOpen
    (pressureSource C (Function.update (previousPhi s n previous) n out.data.phi)
      (previousSource s n previous) n) ∧
  ∀ eta ∈ S, PositiveOrderMoments.moments n
    (PositiveOrderMoments.slice (fun j ↦
      (Function.update (previousAxial s n previous) n out.data.axial j : Field)) eta)
    (PositiveOrderMoments.slice (fun j ↦
      angularField C (Function.update (previousPhi s n previous) n out.data.phi j)) eta)
    (fun R ↦ R ^ 2 / 2 * previousSource s n previous (R, eta)) = 0

/-- Every positive order has an admissible step. -/
theorem exists_stepProperties {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) {n : ℕ} (hn : 0 < n)
    (previous : (j : ℕ) → j < n → Admissible s j) :
    ∃ out : Admissible s n, StepProperties s n previous out := by
  classical
  let u := previousAxial s n previous
  let p := previousPhi s n previous
  let o := previousSource s n previous
  have hu : ∀ j ≤ n, Exterior s.B S (u j) := by
    intro j _
    dsimp [u, previousAxial]
    split_ifs with hj
    · exact (previous j hj).axial_exterior
    · exact s.seedAxial_exterior n
  have hp : ∀ j, 0 < j → j ≤ n → Exterior s.B S (p j) := by
    intro j hj0 _
    dsimp [p, previousPhi]
    split_ifs with hj
    · exact (previous j hj).phi_exterior hj0
    · exact s.seedPhi_exterior n
  have ho : Exterior s.B S o := by
    apply exterior_previousOmegaDivX s.domain _ _ n s.B_pos
    intro j hj
    simpa only [previousBeta, dite_eq_left hj] using (previous j hj).beta_exterior
  have hu0 : u 0 = s.base.axial := by
    dsimp [u, previousAxial]
    rw [dite_eq_left hn, (previous 0 hn).zero_data rfl]
  have hp0 : p 0 = s.base.phi := by
    dsimp [p, previousPhi]
    rw [dite_eq_left hn, (previous 0 hn).zero_data rfl]
  obtain ⟨un, pn, hui, hpi, hue, hpe, huo, hpo, hm⟩ := exists_repaired_order s.domain.isOpen
    s.nonzero_scale s.lam_pos s.a_pos s.a_lt_b s.b_le_B hn u p o s.amplitude
    s.amplitude_smooth s.amplitude_ne
    (by simpa only [hu0] using s.base_axial_patch)
    (by simpa only [hp0] using s.base_angular_patch) hu hp ho
  let b := betaFromU s.domain (AxisSourceRegularity.slowOrder h n) un
  let pressure := pressureFromSource s.domain.isOpen (pressureSource C (Function.update p n pn) o n)
  have hmass : ∀ eta ∈ S,
      PositiveOrderMoments.positiveIntegral (fun R ↦ R * un (R, eta)) = 0 := by
    intro eta heta
    have hm0 := congrFun (hm eta heta) 0
    simpa only [PositiveOrderMoments.moments, PositiveOrderMoments.rowDensity,
      PositiveOrderMoments.slice, Function.update_self, Matrix.cons_val_zero, Pi.zero_apply] using
          hm0
  have hbe : Exterior s.B S b := reconstructed_beta_exterior s.domain _ un s.B_pos hue hmass
  have hpu : ∀ j, 0 < j → j ≤ n → Exterior s.B S (Function.update p n pn j) := by grind
  have hpre : Exterior s.B S pressure :=
    reconstructed_pressure_exterior s.domain.isOpen C (Function.update u n un)
      (Function.update p n pn) o hn s.B_pos.le hpu ho hm
  let out : Admissible s n := {
    data := ⟨pn, un, b, pressure⟩
    axial_exterior := hue
    beta_exterior := hbe
    phi_exterior := fun _ ↦ hpe
    pressure_exterior := fun _ ↦ hpre
    zero_data := fun hz ↦ (Nat.ne_of_gt hn hz).elim
    inner_axial _ eta R hR := by
      simpa only [u, previousAxial, dite_eq_right (lt_irrefl n)] using hui eta R hR
    inner_phi _ eta R hR := by
      simpa only [p, previousPhi, dite_eq_right (lt_irrefl n)] using hpi eta R hR
    outer_axial _ eta R hR := by
      simpa only [u, previousAxial, dite_eq_right (lt_irrefl n)] using huo eta R hR
    outer_phi _ eta R hR := by
      simpa only [p, previousPhi, dite_eq_right (lt_irrefl n)] using hpo eta R hR }
  exact ⟨out, rfl, rfl, hm⟩

/-- The chosen step at a positive order. -/
noncomputable def step {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) {n : ℕ} (hn : 0 < n)
    (previous : (j : ℕ) → j < n → Admissible s j) : Admissible s n :=
  Classical.choose (exists_stepProperties s hn previous)

/-- The chosen step has the step properties. -/
private theorem step_spec {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) {n : ℕ} (hn : 0 < n)
    (previous : (j : ℕ) → j < n → Admissible s j) :
    StepProperties s n previous (step s hn previous) :=
  Classical.choose_spec (exists_stepProperties s hn previous)

/-- One step of the recursion: the base at order `0` and the chosen step after it. -/
noncomputable def recursionStep {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) :
    (n : ℕ) → ((j : ℕ) → j < n → Admissible s j) → Admissible s n
  | 0, _ => {
      data := s.base
      axial_exterior := s.base_axial_exterior
      beta_exterior := s.base_beta_exterior
      phi_exterior := fun hn ↦ (Nat.lt_irrefl 0 hn).elim
      pressure_exterior := fun hn ↦ (Nat.lt_irrefl 0 hn).elim
      zero_data := fun _ ↦ rfl
      inner_axial := fun hn ↦ (Nat.lt_irrefl 0 hn).elim
      inner_phi := fun hn ↦ (Nat.lt_irrefl 0 hn).elim
      outer_axial := fun hn ↦ (Nat.lt_irrefl 0 hn).elim
      outer_phi := fun hn ↦ (Nat.lt_irrefl 0 hn).elim }
  | n + 1, previous => step s (Nat.succ_pos n) previous

/-- A single coherent infinite sequence, constructed by well-founded
recursion; all coefficient indices used in the radial source are smaller. -/
noncomputable def sequence {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) (n : ℕ) :
    Admissible s n := Nat.lt_wfRel.wf.fix (recursionStep s) n

/-- The profiles of order `n`. -/
noncomputable def profiles {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) (n : ℕ) : Coefficient S :=
  (sequence s n).data

/-- The recursion at `n + 1` is the step applied to the earlier orders. -/
private theorem sequence_succ {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) (n : ℕ) :
    sequence s (n + 1) = step s (Nat.succ_pos n) (fun j _ ↦ sequence s j) := by
  unfold sequence
  rw [WellFounded.fix_eq]
  rfl

/-- The order-zero profiles are the base. -/
theorem profiles_zero {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) : profiles s 0 = s.base :=
  (sequence s 0).zero_data rfl

/-- Every axial profile vanishes past `B`. -/
theorem profiles_axial_exterior {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) (n : ℕ) :
    Exterior s.B S (profiles s n).axial := (sequence s n).axial_exterior

/-- Every `β` profile vanishes past `B`. -/
theorem profiles_beta_exterior {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) (n : ℕ) :
    Exterior s.B S (profiles s n).beta := (sequence s n).beta_exterior

/-- Every positive-order `φ` profile vanishes past `B`. -/
theorem profiles_phi_exterior {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) {n : ℕ} (hn : 0 < n) :
    Exterior s.B S (profiles s n).phi := (sequence s n).phi_exterior hn

/-- Every positive-order pressure vanishes past `B`. -/
theorem profiles_pressure_exterior {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) {n : ℕ} (hn : 0 < n) :
    Exterior s.B S (profiles s n).pressure := (sequence s n).pressure_exterior hn

/-- Positive-order repairs preserve the seed beyond the repair patch.
This property is retained in the predicate used to select each step. -/
theorem profiles_outer_axial {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) {n : ℕ} (hn : 0 < n)
    {R eta : ℝ} (hR : s.b ≤ R) : (profiles s n).axial (R, eta) = s.seedAxial n (R, eta) :=
  (sequence s n).outer_axial hn eta R hR

/-- Past radius `b` the positive-order `φ` profile is its seed. -/
theorem profiles_outer_phi {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) {n : ℕ} (hn : 0 < n)
    {R eta : ℝ} (hR : s.b ≤ R) : (profiles s n).phi (R, eta) = s.seedPhi n (R, eta) :=
  (sequence s n).outer_phi hn eta R hR

/-- The source `ω / X` at order `k` depends only on orders up to `k`. -/
private theorem omegaDivX_congr_prefix {S : Set ℝ} {h : ℝ} (d : Domain S h)
    {u beta u' beta' : ℕ → EvenProfile S} (k : ℕ)
    (hu : ∀ j ≤ k, u j = u' j) (hb : ∀ j ≤ k, beta j = beta' j) :
    omegaDivX d u beta k = omegaDivX d u' beta' k := by
  have hs : shiftedAxial d beta k = shiftedAxial d beta' k := by
    cases k with
    | zero => rfl
    | succ k => simp only [shiftedAxial, hb k (Nat.le_succ k)]
  have hsum : (∑ ij ∈ Finset.antidiagonal k,
      (beta ij.1 *
          (constant S (1 / 2) * beta ij.2 + radiusSquared S * xDerivative d.isOpen (beta ij.2)) +
       u ij.1 * axialOp d (AxisSourceRegularity.slowOrder h ij.2 - 1) (beta ij.2))) =
      (∑ ij ∈ Finset.antidiagonal k,
      (beta' ij.1 *
          (constant S (1 / 2) * beta' ij.2 + radiusSquared S * xDerivative d.isOpen (beta' ij.2)) +
       u' ij.1 * axialOp d (AxisSourceRegularity.slowOrder h ij.2 - 1) (beta' ij.2))) := by
    apply Finset.sum_congr rfl
    intro ij hij
    have hi := AxisSourceRegularity.antidiagonal_indices_le hij
    rw [hb _ hi.1, hb _ hi.2, hu _ hi.1]
  simp only [omegaDivX, hsum, hs, hb k le_rfl]

/-- The previous source at order `n` depends only on orders below `n`. -/
private theorem previousOmegaDivX_congr_prefix {S : Set ℝ} {h : ℝ} (d : Domain S h)
    {u beta u' beta' : ℕ → EvenProfile S} (n : ℕ)
    (hu : ∀ j < n, u j = u' j) (hb : ∀ j < n, beta j = beta' j) :
    previousOmegaDivX d u beta n = previousOmegaDivX d u' beta' n := by
  cases n with
  | zero => rfl
  | succ n =>
    exact omegaDivX_congr_prefix d n (fun j hj ↦ hu j (Nat.lt_succ_iff.mpr hj))
      (fun j hj ↦ hb j (Nat.lt_succ_iff.mpr hj))

/-- The pressure source at order `n` depends only on `φ` up to order `n`. -/
private theorem pressureSource_congr_prefix {S : Set ℝ} (C : ℝ) {phi phi' : ℕ → EvenProfile S}
    (omega : EvenProfile S) (n : ℕ) (hp : ∀ j ≤ n, phi j = phi' j) :
    pressureSource C phi omega n = pressureSource C phi' omega n := by
  have he : (∑ i ∈ Finset.range (n + 1), phi i * phi (n - i)) =
      ∑ i ∈ Finset.range (n + 1), phi' i * phi' (n - i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hp i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), hp (n - i) (Nat.sub_le _ _)]
  simp only [pressureSource, he]

/-- Each positive order of the sequence satisfies the step properties. -/
private theorem sequence_step_spec {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) {n : ℕ} (hn : 0 < n) :
    StepProperties s n (fun j _ ↦ sequence s j) (sequence s n) := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n => rw [sequence_succ]; exact step_spec s _ _

/-- The previous source along the sequence is the source of the earlier profiles. -/
private theorem previousSource_sequence {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) (n : ℕ) :
    previousSource s n (fun j _ ↦ sequence s j) =
      previousOmegaDivX s.domain (fun j ↦ (profiles s j).axial) (fun j ↦ (profiles s j).beta)
          n := by
  apply previousOmegaDivX_congr_prefix
  · intro j hj
    simp only [previousAxial, dite_eq_left hj, profiles]
  · intro j hj
    simp only [previousBeta, dite_eq_left hj, profiles]

/-- Updating the earlier axial profiles at `n` gives the sequence's axial profiles up to `n`. -/
private theorem updated_sequence_axial {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) (n : ℕ)
    {j : ℕ} (hj : j ≤ n) :
    Function.update (previousAxial s n (fun k _ ↦ sequence s k)) n (profiles s n).axial j =
      (profiles s j).axial := by
  by_cases he : j = n
  · subst j; rw [Function.update_self]
  · rw [Function.update_of_ne he]
    have hjn : j < n := lt_of_le_of_ne hj he
    simp only [previousAxial, dite_eq_left hjn, profiles]

/-- Updating the earlier `φ` profiles at `n` gives the sequence's `φ` profiles up to `n`. -/
private theorem updated_sequence_phi {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) (n : ℕ)
    {j : ℕ} (hj : j ≤ n) :
    Function.update (previousPhi s n (fun k _ ↦ sequence s k)) n (profiles s n).phi j =
      (profiles s j).phi := by
  by_cases he : j = n
  · subst j; rw [Function.update_self]
  · rw [Function.update_of_ne he]
    have hjn : j < n := lt_of_le_of_ne hj he
    simp only [previousPhi, dite_eq_left hjn, profiles]

/-- All five total rows hold at every positive order of the same
infinite sequence. The source is recomputed from that sequence's lower fields. -/
theorem profiles_moments {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) {n : ℕ} (hn : 0 < n)
    {eta : ℝ} (heta : eta ∈ S) :
    PositiveOrderMoments.moments n
      (PositiveOrderMoments.slice (fun j ↦ ((profiles s j).axial : Field)) eta)
      (PositiveOrderMoments.slice (fun j ↦ angularField C (profiles s j).phi) eta)
      (fun R ↦ R ^ 2 / 2 * previousOmegaDivX s.domain
        (fun j ↦ (profiles s j).axial) (fun j ↦ (profiles s j).beta) n (R, eta)) = 0 := by
  have hm := (sequence_step_spec s hn).2.2 eta heta
  rw [← hm]
  apply moments_congr_prefix
  · intro R _ j hj
    exact congrArg (fun f : EvenProfile S ↦ f (R, eta)) (updated_sequence_axial s n hj).symm
  · intro R _ j hj
    exact congrArg (fun f : EvenProfile S ↦ angularField C f (R, eta))
        (updated_sequence_phi s n hj).symm
  · intro R _
    rw [previousSource_sequence]

/-- At positive order `β` is computed from the axial profile. -/
theorem profiles_beta_eq {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) {n : ℕ} (hn : 0 < n) :
    (profiles s n).beta =
        betaFromU s.domain (AxisSourceRegularity.slowOrder h n) (profiles s n).axial :=
  (sequence_step_spec s hn).1

/-- At positive order the pressure is computed from its source. -/
private theorem profiles_pressure_eq {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) {n : ℕ} (hn : 0 < n) :
    (profiles s n).pressure = pressureFromSource s.domain.isOpen
      (pressureSource C (fun j ↦ (profiles s j).phi)
        (previousOmegaDivX s.domain (fun j ↦ (profiles s j).axial)
          (fun j ↦ (profiles s j).beta) n) n) := by
  have hp := (sequence_step_spec s hn).2.1
  change (profiles s n).pressure = _ at hp
  rw [previousSource_sequence] at hp
  exact hp.trans (congrArg (pressureFromSource s.domain.isOpen)
    (pressureSource_congr_prefix C _ n (fun j hj ↦ updated_sequence_phi s n hj)))

/-- Data required from the order-zero construction. No positive-order
equations, moments, or extension properties are assumed here. -/
structure BaseData (S : Set ℝ) (C lam a b B : ℝ) where
  /-- The order-zero coefficient. -/
  fields : Coefficient S
  /-- The base axial profile vanishes beyond the support radius. -/
  axial_exterior : Exterior B S fields.axial
  /-- The base beta profile vanishes beyond the support radius. -/
  beta_exterior : Exterior B S fields.beta
  /-- The coefficient of the power-law angular mean on the repair patch. -/
  amplitude : ℝ → ℝ
  /-- The power-law amplitude is smooth on the parameter set. -/
  amplitude_smooth : ContDiffOn ℝ ∞ amplitude S
  /-- The power-law amplitude is nonzero throughout the parameter set. -/
  amplitude_ne : ∀ eta ∈ S, amplitude eta ≠ 0
  /-- The base axial profile vanishes on the repair patch. -/
  axial_patch : ∀ eta ∈ S, ∀ R ∈ Ioo a b, fields.axial (R, eta) = 0
  /-- The base angular field equals the prescribed power-law background on the repair patch. -/
  angular_patch : ∀ eta ∈ S, ∀ R ∈ Ioo a b,
    angularField C fields.phi (R, eta) = FiveRowRank.background lam (amplitude eta) R

/-- The common cutoff is chosen strictly inside the hierarchy's proved
radius; the moment patch begins beyond that cutoff. -/
noncomputable def schemeFromHierarchy {rho : ℝ} {U : Set ℂ} {S : Set ℝ}
    {h C lam inner stop a b B : ℝ} {base : Fin 5 → SimilarityProfile.InnerProfile}
    (A : SlowRecursion.LocalHierarchy rho U h C base)
    (hrho : 0 < rho) (hU : IsOpen U) (d : Domain S h)
    (hSU : ∀ eta ∈ S, (eta : ℂ) ∈ U) (hC : C ≠ 0) (hlam : 0 < lam)
    (his : inner < stop) (hsrho : stop < rho ^ 2) (hsa : stop < a ^ 2 / 2)
    (ha : 0 < a) (hab : a < b) (hbB : b ≤ B) (B0 : BaseData S C lam a b B) : Scheme S h C where
  domain := d
  nonzero_scale := hC
  lam := lam
  lam_pos := hlam
  a := a
  b := b
  B := B
  a_pos := ha
  a_lt_b := hab
  b_le_B := hbB
  amplitude := B0.amplitude
  amplitude_smooth := B0.amplitude_smooth
  amplitude_ne := B0.amplitude_ne
  base := B0.fields
  base_axial_exterior := B0.axial_exterior
  base_beta_exterior := B0.beta_exterior
  base_axial_patch := B0.axial_patch
  base_angular_patch := B0.angular_patch
  seedAxial n := cutoffLift hrho hU d.isOpen hSU his hsrho (A.coefficients n 1)
  seedPhi n := cutoffLift hrho hU d.isOpen hSU his hsrho (A.coefficients n 0)
  seedAxial_exterior n _ _ R hR := cutoffLift_zero _ _ _ _ _ _ _ <| by nlinarith
  seedPhi_exterior n _ _ R hR := cutoffLift_zero _ _ _ _ _ _ _ <| by nlinarith

/-- The squared-radius profile. Ordinary derivatives are taken only
at positive X; the axis jets are the right jets of this descent. -/
noncomputable def xProfile {S : Set ℝ} (f : EvenProfile S) (w : ℝ × ℝ) : ℝ :=
  f (Real.sqrt (2 * w.1), w.2)

/-- At `X = R² / 2` the `X`-profile is the radial profile. -/
theorem xProfile_radius {S : Set ℝ} (f : EvenProfile S) {R : ℝ} (hR : 0 ≤ R) (eta : ℝ) :
    xProfile f (R ^ 2 / 2, eta) = f (R, eta) := by cas

/-- The `X`-profile of an even profile is smooth off the axis. -/
theorem xProfile_contDiffAt {S : Set ℝ} (hS : IsOpen S) (f : EvenProfile S)
    {w : ℝ × ℝ} (hX : 0 < w.1) (heta : w.2 ∈ S) : ContDiffAt ℝ ∞ (xProfile f) w := by
  have hf := f.smooth.contDiffAt (x := (Real.sqrt (2 * w.1), w.2))
    ((isOpen_univ.prod hS).mem_nhds ⟨mem_univ _, heta⟩)
  exact hf.comp w (((Real.contDiffAt_sqrt (ne_of_gt (mul_pos (by norm_num) hX))).comp w
    (contDiffAt_const.mul contDiffAt_fst)).prodMk contDiffAt_snd)

/-- The `X`-partial is the derivative along `X`. -/
theorem partialX_hasDerivAt {f : Field} {w : ℝ × ℝ} (hf : DifferentiableAt ℝ f w) :
    HasDerivAt (fun X ↦ f (X, w.2)) (SimilarityProfile.partialX f w) w.1 := by
  simpa only [SimilarityProfile.partialX, Function.comp_def, id_eq, Prod.eta] using
    hf.hasFDerivAt.comp_hasDerivAt w.1 ((hasDerivAt_id w.1).prodMk (hasDerivAt_const w.1 w.2))

/-- The `η`-partial is the derivative along `η`. -/
private theorem partialEta_hasDerivAt {f : Field} {w : ℝ × ℝ} (hf : DifferentiableAt ℝ f w) :
    HasDerivAt (fun eta ↦ f (w.1, eta)) (SimilarityProfile.partialEta f w) w.2 := by
  simpa only [SimilarityProfile.partialEta, Function.comp_def, id_eq, Prod.eta] using
    hf.hasFDerivAt.comp_hasDerivAt w.2 ((hasDerivAt_const w.2 w.1).prodMk (hasDerivAt_id w.2))

/-- The `η`-partial of an `X`-profile is the `X`-profile of the `η`-derivative. -/
private theorem xProfile_partialEta {S : Set ℝ} (hS : IsOpen S) (f : EvenProfile S)
    {w : ℝ × ℝ} (hX : 0 < w.1) (heta : w.2 ∈ S) :
    SimilarityProfile.partialEta (xProfile f) w = xProfile (etaDerivative hS f) w :=
  (partialEta_hasDerivAt ((xProfile_contDiffAt hS f hX heta).differentiableAt (by simp))).unique
    (parameter_derivative hS f.smooth heta (Real.sqrt (2 * w.1)))

/-- The `X`-partial of an `X`-profile is the `X`-profile of the `X`-derivative. -/
private theorem xProfile_partialX {S : Set ℝ} (hS : IsOpen S) (f : EvenProfile S)
    {w : ℝ × ℝ} (hX : 0 < w.1) (heta : w.2 ∈ S) :
    SimilarityProfile.partialX (xProfile f) w = xProfile (xDerivative hS f) w := by
  let R := Real.sqrt (2 * w.1)
  have hR : R ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (mul_pos (by norm_num) hX))
  have hd := ProfileHistories.radialPartial_hasDerivAt (PositiveOrderMoments.parameterDomain S hS)
    f.smooth (p := (R, w.2)) ⟨mem_univ _, heta⟩
  have hs : HasDerivAt (fun X : ℝ ↦ Real.sqrt (2 * X)) (1 / Real.sqrt (2 * w.1)) w.1 := by
    cas using hX
  have hc := hd.scomp w.1 hs
  have hx := radius_mul_xDerivative hS f heta R
  change R * xDerivative hS f (R, w.2) = ProfileHistories.radialPartial f (R, w.2) at hx
  rw [← hx] at hc
  have he : (1 / R) • (R * xDerivative hS f (R, w.2)) = xDerivative hS f (R, w.2) := by
    rw [smul_eq_mul]
    field_simp
  rw [he] at hc
  exact (partialX_hasDerivAt ((xProfile_contDiffAt hS f hX heta).differentiableAt (by simp))).unique
      hc

/-- The germ form of `xProfile_partialX`. -/
private theorem xProfile_partialX_germ {S : Set ℝ} (hS : IsOpen S) (f : EvenProfile S)
    {w : ℝ × ℝ} (hX : 0 < w.1) (heta : w.2 ∈ S) :
    SimilarityProfile.partialX (xProfile f) =ᶠ[𝓝 w] xProfile (xDerivative hS f) := by
  filter_upwards [(isOpen_Ioi.prod hS).mem_nhds ⟨hX, heta⟩] with p hp
  exact xProfile_partialX hS f hp.1 hp.2

/-- The second `X`-partial of an `X`-profile. -/
private theorem xProfile_partialXX {S : Set ℝ} (hS : IsOpen S) (f : EvenProfile S)
    {w : ℝ × ℝ} (hX : 0 < w.1) (heta : w.2 ∈ S) :
    SimilarityProfile.partialX (SimilarityProfile.partialX (xProfile f)) w =
      xProfile (xDerivative hS (xDerivative hS f)) w := by
  have he := (xProfile_partialX_germ hS f hX heta).fderiv_eq (𝕜 := ℝ)
  change (fderiv ℝ _ w) (1, 0) = _
  rw [he]
  exact xProfile_partialX hS (xDerivative hS f) hX heta

/-- `xProfile` is additive. -/
@[simp] theorem xProfile_add {S : Set ℝ} (f g : EvenProfile S) (w : ℝ × ℝ) :
    xProfile (f + g) w = xProfile f w + xProfile g w := rfl
/-- `xProfile` commutes with subtraction. -/
@[simp] theorem xProfile_sub {S : Set ℝ} (f g : EvenProfile S) (w : ℝ × ℝ) :
    xProfile (f - g) w = xProfile f w - xProfile g w := rfl
/-- `xProfile` is multiplicative. -/
@[simp] theorem xProfile_mul {S : Set ℝ} (f g : EvenProfile S) (w : ℝ × ℝ) :
    xProfile (f * g) w = xProfile f w * xProfile g w := rfl
/-- The `X`-profile of a constant is the constant. -/
@[simp] theorem xProfile_constant (S : Set ℝ) (c : ℝ) (w : ℝ × ℝ) :
    xProfile (constant S c) w = c := rfl

/-- The `X`-profile of `R² / 2` is `X`. -/
private theorem xProfile_radiusSquared (S : Set ℝ) {w : ℝ × ℝ} (hX : 0 ≤ w.1) :
    xProfile (radiusSquared S) w = w.1 := by
  change (Real.sqrt (2 * w.1)) ^ 2 / 2 = w.1
  rw [Real.sq_sqrt (mul_nonneg (by norm_num) hX)]
  ring

/-- The `X`-profile of the time operator is the similarity time operator `T`. -/
private theorem xProfile_timeOp {S : Set ℝ} {h : ℝ} (d : Domain S h) (b : ℝ) (f : EvenProfile S)
    {w : ℝ × ℝ} (hX : 0 < w.1) (heta : w.2 ∈ S) :
    xProfile (timeOp d b f) w = SimilarityProfile.T h b (xProfile f) w := by
  simp only [timeOp, xProfile_mul, xProfile_add, xProfile_constant,
    SimilarityProfile.T, CoordinateAlgebra.timeCoeff,
    xProfile_partialEta d.isOpen f hX heta, xProfile_partialX d.isOpen f hX heta,
    xProfile_radiusSquared S hX.le]
  change (-b * xProfile f w + CoordinateAlgebra.D h * w.2 * xProfile (etaDerivative d.isOpen f) w +
    w.1 * xProfile (xDerivative d.isOpen f) w) * (PositiveAxisSystem.ell h w.2)⁻¹ = _
  rfl

/-- The `X`-profile of the axial operator is the similarity axial operator `Z`. -/
private theorem xProfile_axialOp {S : Set ℝ} {h : ℝ} (d : Domain S h) (b : ℝ) (f : EvenProfile S)
    {w : ℝ × ℝ} (hX : 0 < w.1) (heta : w.2 ∈ S) :
    xProfile (axialOp d b f) w = SimilarityProfile.Z h b (xProfile f) w := by
  simp only [axialOp, xProfile_mul, xProfile_add, xProfile_sub, xProfile_constant,
    SimilarityProfile.Z, CoordinateAlgebra.axialCoeff,
    xProfile_partialEta d.isOpen f hX heta, xProfile_partialX d.isOpen f hX heta,
    xProfile_radiusSquared S hX.le]
  change (2 * b * w.2 * xProfile f w + (1 - w.2 ^ 2) * xProfile (etaDerivative d.isOpen f) w -
    2 * w.2 * w.1 * xProfile (xDerivative d.isOpen f) w) * (PositiveAxisSystem.ell h w.2)⁻¹ = _
  simp only [PositiveAxisSystem.ell, CoordinateAlgebra.L, CoordinateAlgebra.d, div_eq_mul_inv]
  ring

/-- The germ form of `xProfile_axialOp`. -/
private theorem xProfile_axialOp_germ {S : Set ℝ} {h : ℝ} (d : Domain S h) (b : ℝ)
    (f : EvenProfile S) {w : ℝ × ℝ} (hX : 0 < w.1) (heta : w.2 ∈ S) :
    xProfile (axialOp d b f) =ᶠ[𝓝 w] SimilarityProfile.Z h b (xProfile f) := by
  filter_upwards [(isOpen_Ioi.prod d.isOpen).mem_nhds ⟨hX, heta⟩] with p hp
  exact xProfile_axialOp d b f hp.1 hp.2

/-- The `X`-profile of the second axial operator is `Z²`. -/
private theorem xProfile_axialOp2 {S : Set ℝ} {h : ℝ} (d : Domain S h) (b : ℝ) (f : EvenProfile S)
    {w : ℝ × ℝ} (hX : 0 < w.1) (heta : w.2 ∈ S) :
    xProfile (axialOp2 d b f) w = SlowExpansionResidual.Z2 h b (xProfile f) w := by
  rw [axialOp2, xProfile_axialOp d _ _ hX heta]
  exact AxisSourceRegularity.Z_congr_germ h _ (xProfile_axialOp_germ d b f hX heta)

/-- The `X`-profile of the previous source is the regular previous source. -/
private theorem xProfile_previousOmegaDivX {S : Set ℝ} {h : ℝ} (d : Domain S h)
    (u beta : ℕ → EvenProfile S) (n : ℕ) {w : ℝ × ℝ} (hX : 0 < w.1) (heta : w.2 ∈ S) :
    xProfile (previousOmegaDivX d u beta n) w =
      AxisSourceRegularity.previousOmegaDivX h (fun j ↦ xProfile (u j))
        (fun j ↦ xProfile (beta j)) n w := by
  cases n with
  | zero => rfl
  | succ k =>
    have hsum (q : ℕ × ℕ → EvenProfile S) : xProfile (∑ ij ∈ Finset.antidiagonal k, q ij) w =
        ∑ ij ∈ Finset.antidiagonal k, xProfile (q ij) w := sum_apply _ q _
    have hs : xProfile (shiftedAxial d beta k) w =
        AxisSourceRegularity.shiftedAxialFactor h (fun j ↦ xProfile (beta j)) k w := by
      cases k with
      | zero => rfl
      | succ k => exact xProfile_axialOp2 d _ _ hX heta
    simp only [previousOmegaDivX, AxisSourceRegularity.previousOmegaDivX, omegaDivX,
      AxisSourceRegularity.omegaDivX, xProfile_sub, xProfile_add, xProfile_mul,
      xProfile_constant, hsum, hs, xProfile_timeOp d _ _ hX heta,
      xProfile_radiusSquared S hX.le]
    simp only [
      xProfile_axialOp d _ _ hX heta, xProfile_partialX d.isOpen _ hX heta,
      xProfile_partialXX d.isOpen _ hX heta]
    congr 3
    apply Finset.sum_congr rfl
    intro ij _
    ring

/-- Inside the inner radius the cutoff lift of a local profile is the local profile. -/
private theorem cutoffLift_xProfile {rho : ℝ} {U : Set ℂ} {S : Set ℝ}
    (hrho : 0 < rho) (hU : IsOpen U) (hS : IsOpen S) (hSU : ∀ eta ∈ S, (eta : ℂ) ∈ U)
    {inner stop : ℝ} (his : inner < stop) (hsrho : stop < rho ^ 2)
    (f : SlowRecursion.AxisFunction rho U) {w : ℝ × ℝ}
    (hX : 0 ≤ w.1) (hi : w.1 ≤ inner) :
    xProfile (cutoffLift hrho hU hS hSU his hsrho f) w = SlowRecursion.profile f w := by
  have hs : (Real.sqrt (2 * w.1)) ^ 2 / 2 = w.1 := by grind
  unfold xProfile
  rw [cutoffLift_eq hrho hU hS hSU his hsrho f (by simpa only [hs] using hi)]
  change (f (Real.sqrt (2 * w.1) / Real.sqrt 2, (w.2 : ℂ))).re =
    (f (Real.sqrt w.1, (w.2 : ℂ))).re
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hz : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [mul_div_cancel_left₀ _ hz]

/-- Two even profiles that agree for `0 < R` and `R^2/2 < r` agree on the axis, by
continuity. -/
theorem axis_eq_of_radial_eq {S : Set ℝ} {f g : EvenProfile S} {r eta : ℝ} (hr : 0 < r)
    (heta : eta ∈ S) (hfg : ∀ R, 0 < R → R ^ 2 / 2 < r → f (R, eta) = g (R, eta)) :
    f (0, eta) = g (0, eta) := by
  have hs : 0 < Real.sqrt (2 * r) := by positivity
  have he : EqOn (fun R ↦ f (R, eta)) (fun R ↦ g (R, eta)) (Ioo 0 (Real.sqrt (2 * r))) := by
    intro R hR
    have hh := (sq_lt_sq₀ hR.1.le hs.le).2 hR.2
    rw [Real.sq_sqrt (by positivity)] at hh
    exact hfg R hR.1 (by linarith)
  exact he.closure (slice_smooth f.smooth heta).continuous (slice_smooth g.smooth heta).continuous
    (by rw [closure_Ioo hs.ne]; exact ⟨le_rfl, hs.le⟩)

/-- A transparent interface supplied by the common cutoff constructor. -/
structure Localization {S : Set ℝ} {h C rho : ℝ} {U : Set ℂ}
    {base : Fin 5 → SimilarityProfile.InnerProfile} (s : Scheme S h C)
    (A : SlowRecursion.LocalHierarchy rho U h C base) (inner : ℝ) : Prop where
  /-- The radius of the local analytic hierarchy is positive. -/
  radius_pos : 0 < rho
  /-- The complex parameter domain is open. -/
  parameter_open : IsOpen U
  /-- Each real parameter belongs to the complex parameter domain. -/
  parameter_embedding : ∀ eta ∈ S, (eta : ℂ) ∈ U
  /-- The squared-radius comparison interval has positive length. -/
  inner_pos : 0 < inner
  /-- The squared-radius comparison interval lies inside the local hierarchy radius squared. -/
  inner_radius : inner < rho ^ 2
  /-- The squared-radius comparison interval stays inside the unmodified seed region. -/
  inner_patch : inner < s.a ^ 2 / 2
  /-- At every order, the axial seed agrees with the local hierarchy in squared radius. -/
  axial_seed : ∀ n w, 0 ≤ w.1 → w.1 ≤ inner →
    xProfile (s.seedAxial n) w = SlowRecursion.profile (A.coefficients n 1) w
  /-- At every order, the angular seed agrees with the local hierarchy in squared radius. -/
  phi_seed : ∀ n w, 0 ≤ w.1 → w.1 ≤ inner →
    xProfile (s.seedPhi n) w = SlowRecursion.profile (A.coefficients n 0) w

/-- A scheme built from a local hierarchy localizes that hierarchy. -/
theorem localizationFromHierarchy {rho : ℝ} {U : Set ℂ} {S : Set ℝ}
    {h C lam inner stop a b B : ℝ} {base : Fin 5 → SimilarityProfile.InnerProfile}
    (A : SlowRecursion.LocalHierarchy rho U h C base)
    (hrho : 0 < rho) (hU : IsOpen U) (d : Domain S h)
    (hSU : ∀ eta ∈ S, (eta : ℂ) ∈ U) (hC : C ≠ 0) (hlam : 0 < lam)
    (hi : 0 < inner) (his : inner < stop) (hsrho : stop < rho ^ 2) (hsa : stop < a ^ 2 / 2)
    (ha : 0 < a) (hab : a < b) (hbB : b ≤ B) (B0 : BaseData S C lam a b B) :
    Localization (schemeFromHierarchy A hrho hU d hSU hC hlam his hsrho hsa ha hab hbB B0) A
        inner := by
  refine ⟨hrho, hU, hSU, hi, his.trans hsrho, his.trans hsa, ?_, ?_⟩
  · intro n w hX hwi
    exact cutoffLift_xProfile hrho hU d.isOpen hSU his hsrho (A.coefficients n 1) hX hwi
  · intro n w hX hwi
    exact cutoffLift_xProfile hrho hU d.isOpen hSU his hsrho (A.coefficients n 0) hX hwi

/-- The regular previous source at `w` depends only on the germs of the earlier profiles at `w`. -/
private theorem regular_previousOmega_congr_germ (h : ℝ) {u beta u' beta' : ℕ → Field}
    (n : ℕ) {w : ℝ × ℝ}
    (hu : ∀ j < n, u j =ᶠ[𝓝 w] u' j) (hb : ∀ j < n, beta j =ᶠ[𝓝 w] beta' j) :
    AxisSourceRegularity.previousOmegaDivX h u beta n w =
      AxisSourceRegularity.previousOmegaDivX h u' beta' n w := by
  cases n with
  | zero => rfl
  | succ k =>
    have hbk := hb k (Nat.lt_succ_self k)
    have ht := SlowResidualMatching.T_congr_germ h (AxisSourceRegularity.slowOrder h k - 1) hbk
    have hx := (SlowResidualMatching.partialX_congr_germ hbk).eq_of_nhds
    have hxx := (SlowResidualMatching.partialX_congr_germ
      (SlowResidualMatching.partialX_congr_germ hbk)).eq_of_nhds
    have hshift : AxisSourceRegularity.shiftedAxialFactor h beta k w =
        AxisSourceRegularity.shiftedAxialFactor h beta' k w := by
      cases k with
      | zero => rfl
      | succ k =>
        exact AxisSourceRegularity.Z_congr_germ h _
          (SlowResidualMatching.Z_congr_germ h _ (hb k (by omega)))
    have hsum : (∑ ij ∈ Finset.antidiagonal k,
        (beta ij.1 w * (beta ij.2 w / 2 + w.1 * SimilarityProfile.partialX (beta ij.2) w) +
          u ij.1 w *
              SimilarityProfile.Z h (AxisSourceRegularity.slowOrder h ij.2 - 1) (beta ij.2) w)) =
        (∑ ij ∈ Finset.antidiagonal k,
        (beta' ij.1 w * (beta' ij.2 w / 2 + w.1 * SimilarityProfile.partialX (beta' ij.2) w) +
          u' ij.1 w *
              SimilarityProfile.Z h (AxisSourceRegularity.slowOrder h ij.2 - 1) (beta' ij.2)
              w)) := by
      apply Finset.sum_congr rfl
      intro ij hij
      have hi := AxisSourceRegularity.antidiagonal_indices_le hij
      have hi' : ij.1 < k + 1 := Nat.lt_succ_iff.mpr hi.1
      have hj' : ij.2 < k + 1 := Nat.lt_succ_iff.mpr hi.2
      rw [(hb _ hi').eq_of_nhds, (hb _ hj').eq_of_nhds, (hu _ hi').eq_of_nhds,
        (SlowResidualMatching.partialX_congr_germ (hb _ hj')).eq_of_nhds,
        AxisSourceRegularity.Z_congr_germ h _ (hb _ hj')]
    simp only [AxisSourceRegularity.previousOmegaDivX, AxisSourceRegularity.omegaDivX,
      ht, hx, hxx, hshift, hsum]

/-- Agreement of the finite order-zero input with the same local hierarchy.
These are identities on an inner region, not positive-order hypotheses. -/
structure BaseAgreement {S : Set ℝ} {h C rho : ℝ} {U : Set ℂ}
    {base : Fin 5 → SimilarityProfile.InnerProfile} (s : Scheme S h C)
    (A : SlowRecursion.LocalHierarchy rho U h C base) (inner : ℝ) : Prop where
  /-- The base angular profile agrees with the local hierarchy near the axis in squared radius. -/
  phi : ∀ w : ℝ × ℝ, 0 ≤ w.1 → w.1 < inner → w.2 ∈ S →
    xProfile s.base.phi w = SlowRecursion.profile (A.coefficients 0 0) w
  /-- The base axial profile agrees with the local hierarchy near the axis in squared radius. -/
  axial : ∀ w : ℝ × ℝ, 0 ≤ w.1 → w.1 < inner → w.2 ∈ S →
    xProfile s.base.axial w = SlowRecursion.profile (A.coefficients 0 1) w
  /-- The base beta profile agrees with the local hierarchy near the axis in squared radius. -/
  beta : ∀ w : ℝ × ℝ, 0 ≤ w.1 → w.1 < inner → w.2 ∈ S →
    xProfile s.base.beta w = SlowRecursion.profile (A.coefficients 0 4) w

section LocalAgreement

variable {S : Set ℝ} {h C rho inner : ℝ} {U : Set ℂ}
  {base : Fin 5 → SimilarityProfile.InnerProfile}
  {s : Scheme S h C} {A : SlowRecursion.LocalHierarchy rho U h C base}
  (L : Localization s A inner)

include L

/-- Inside the inner radius the radius `√(2X)` lies in the seed region `|R| ≤ a`. -/
private theorem sqrt_le_a {w : ℝ × ℝ} (hX : 0 ≤ w.1) (hi : w.1 ≤ inner) :
    |Real.sqrt (2 * w.1)| ≤ s.a := by
  have hs : Real.sqrt (2 * w.1) ^ 2 = 2 * w.1 := Real.sq_sqrt (by positivity)
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) s.a_pos.le).mp (by linarith [L.inner_patch])

/-- Inside the inner radius the positive-order axial profile is the local one. -/
private theorem profiles_x_inner_axial {n : ℕ} (hn : 0 < n) {w : ℝ × ℝ}
    (hX : 0 ≤ w.1) (hi : w.1 ≤ inner) :
    xProfile (profiles s n).axial w = SlowRecursion.profile (A.coefficients n 1) w :=
  ((sequence s n).inner_axial hn _ _ (sqrt_le_a L hX hi)).trans (L.axial_seed n w hX hi)

/-- Inside the inner radius the positive-order `φ` profile is the local one. -/
private theorem profiles_x_inner_phi {n : ℕ} (hn : 0 < n) {w : ℝ × ℝ}
    (hX : 0 ≤ w.1) (hi : w.1 ≤ inner) :
    xProfile (profiles s n).phi w = SlowRecursion.profile (A.coefficients n 0) w :=
  ((sequence s n).inner_phi hn _ _ (sqrt_le_a L hX hi)).trans (L.phi_seed n w hX hi)

/-- Local hierarchy profiles are smooth off the axis inside `ρ²`. -/
private theorem local_profile_smoothAt (n : ℕ) (i : Fin 5) {w : ℝ × ℝ}
    (hX : 0 < w.1) (hi : w.1 < rho ^ 2) (heta : w.2 ∈ S) :
    ContDiffAt ℝ ∞ (SlowRecursion.profile (A.coefficients n i)) w := by
  have hs : ContDiffOn ℝ ∞ (SlowRecursion.profile (A.coefficients n i))
      (Ioo (0 : ℝ) (rho ^ 2) ×ˢ PositiveAxisExistence.realParameterDomain U) :=
    (A.profiles_smooth L.radius_pos L.parameter_open n i).mono
      (Set.prod_mono Ioo_subset_Ico_self Subset.rfl)
  exact hs.contDiffAt
      ((isOpen_Ioo.prod
        (PositiveAxisExistence.realParameterDomain_isOpen L.parameter_open)).mem_nhds
    ⟨⟨hX, hi⟩, L.parameter_embedding w.2 heta⟩)

omit L in
/-- A substitution in the mass integral, with no axis differentiability
assumption on the squared-radius function. -/
theorem massHistory_of_composition (u : EvenProfile S) (g : Field) {R eta : ℝ}
    (hR : 0 ≤ R) (hg : ContinuousOn (fun X ↦ g (X, eta)) (Icc 0 (R ^ 2 / 2)))
    (hu : ∀ r ∈ Icc 0 R, u (r, eta) = g (r ^ 2 / 2, eta)) :
    PositiveOrderMoments.massHistory u (R, eta) =
        ProfileHistories.primitive g (R ^ 2 / 2, eta) := by
  have hder (r : ℝ) : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) r r := by cas
  have him : (fun r : ℝ ↦ r ^ 2 / 2) '' uIcc 0 R ⊆ Icc 0 (R ^ 2 / 2) := by
    rintro _ ⟨r, hr, rfl⟩
    rw [uIcc_of_le hR] at hr
    constructor
    · positivity
    · have hs := (sq_le_sq₀ hr.1 hR).2 hr.2
      linarith
  have hint := intervalIntegral.integral_comp_mul_deriv'
    (f := fun r : ℝ ↦ r ^ 2 / 2) (f' := fun r ↦ r) (g := fun X ↦ g (X, eta))
    (fun r _ ↦ hder r) continuousOn_id (hg.mono him)
  simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, Function.comp_apply] at hint
  change (∫ r in (0 : ℝ)..R, r * u (r, eta)) = ∫ X in (0 : ℝ)..(R ^ 2 / 2), g (X, eta)
  rw [← hint]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hR] at hr
  change r * u (r, eta) = g (r ^ 2 / 2, eta) * r
  rw [hu r hr, mul_comm]

/-- Inside the inner radius the mass history is given by the local axial profile. -/
private theorem local_mass {n : ℕ} (hn : 0 < n) {R eta : ℝ} (hR : 0 ≤ R)
    (hi : R ^ 2 / 2 ≤ inner) (heta : eta ∈ S) :
    PositiveOrderMoments.massHistory (profiles s n).axial (R, eta) = R ^ 2 / 2 *
      (SlowRecursion.profile (A.coefficients n 1) (R ^ 2 / 2, eta) +
       SlowRecursion.profile (A.coefficients n 2) (R ^ 2 / 2, eta)) := by
  have hX : 0 ≤ R ^ 2 / 2 := by positivity
  have hxrho : R ^ 2 / 2 < rho ^ 2 := hi.trans_lt L.inner_radius
  have hg : ContinuousOn (fun X ↦ SlowRecursion.profile (A.coefficients n 1) (X, eta))
      (Icc 0 (R ^ 2 / 2)) :=
    (A.profiles_smooth L.radius_pos L.parameter_open n 1).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun X hXX ↦ ⟨⟨hXX.1, hXX.2.trans_lt hxrho⟩, L.parameter_embedding eta heta⟩)
  rw [massHistory_of_composition (profiles s n).axial _ hR hg]
  · rw [ProfileHistories.primitive_eq_mul_average, A.average n hn _ ⟨hX, hxrho⟩ eta
      (L.parameter_embedding eta heta)]
  · intro r hr
    have hs : r ^ 2 / 2 ≤ inner := by cas
    rw [← xProfile_radius (profiles s n).axial hr.1 eta]
    exact profiles_x_inner_axial L hn (by positivity) hs

/-- Inside the inner radius the parameter mass history is given by the local axial profile. -/
private theorem local_parameterMass {n : ℕ} (hn : 0 < n) {R eta : ℝ} (hR : 0 < R)
    (hi : R ^ 2 / 2 ≤ inner) (heta : eta ∈ S) :
    PositiveOrderMoments.parameterMassHistory (profiles s n).axial (R, eta) = R ^ 2 / 2 *
      (SimilarityProfile.partialEta (SlowRecursion.profile (A.coefficients n 1)) (R ^ 2 / 2, eta) +
       SimilarityProfile.partialEta (SlowRecursion.profile (A.coefficients n 2))
           (R ^ 2 / 2, eta)) := by
  have hX : 0 < R ^ 2 / 2 := div_pos (sq_pos_of_pos hR) (by norm_num)
  have hxr : R ^ 2 / 2 < rho ^ 2 := hi.trans_lt L.inner_radius
  have hd := massHistory_hasDerivAt s.domain.isOpen (profiles s n).axial heta R
  have hu :=
      partialEta_hasDerivAt
        ((local_profile_smoothAt L n 1 (w := (R ^ 2 / 2, eta)) hX hxr heta).differentiableAt
        (by simp))
  have hk :=
      partialEta_hasDerivAt
        ((local_profile_smoothAt L n 2 (w := (R ^ 2 / 2, eta)) hX hxr heta).differentiableAt
        (by simp))
  have he : (fun t ↦ PositiveOrderMoments.massHistory (profiles s n).axial (R, t)) =ᶠ[𝓝 eta]
      fun t ↦ R ^ 2 / 2 * (SlowRecursion.profile (A.coefficients n 1) (R ^ 2 / 2, t) +
        SlowRecursion.profile (A.coefficients n 2) (R ^ 2 / 2, t)) := by
    filter_upwards [s.domain.isOpen.mem_nhds heta] with t ht
    exact local_mass L hn hR.le hi ht
  exact hd.unique (((hu.add hk).const_mul (R ^ 2 / 2)).congr_of_eventuallyEq he)

/-- Off the axis inside the inner radius the positive-order `β` is the local one. -/
private theorem profiles_radial_inner_beta_pos {n : ℕ} (hn : 0 < n) {R eta : ℝ} (hR : 0 < R)
    (hi : R ^ 2 / 2 ≤ inner) (heta : eta ∈ S) :
    (profiles s n).beta (R, eta) = SlowRecursion.profile (A.coefficients n 4) (R ^ 2 / 2, eta) := by
  have hX : 0 < R ^ 2 / 2 := div_pos (sq_pos_of_pos hR) (by norm_num)
  have hu : (profiles s n).axial (R, eta) =
      SlowRecursion.profile (A.coefficients n 1) (R ^ 2 / 2, eta) := by
    rw [← xProfile_radius (profiles s n).axial hR.le eta]
    exact profiles_x_inner_axial L hn hX.le hi
  have hb := A.beta n hn _ ⟨hX, hi.trans_lt L.inner_radius⟩ eta (L.parameter_embedding eta heta)
  rw [PositiveAxisExistence.newBeta, PositiveAxisSystem.betaValue_eq_average_formula] at hb
  have hf := betaFromU_eq_fluxHistory s.domain (AxisSourceRegularity.slowOrder h n)
    (profiles s n).axial (w := (R, eta)) heta
  rw [← profiles_beta_eq s hn] at hf
  apply mul_left_cancel₀ hX.ne'
  rw [hf, PositiveOrderMoments.fluxHistory, hu, local_mass L hn hR.le hi heta,
    local_parameterMass L hn hR hi heta, hb]
  simp only [PositiveAxisSystem.profileJet, AxisSourceRegularity.slowOrder,
      PositiveAxisSystem.slowPower]
  ring

/-- The cutoff extension of a local hierarchy profile to an even profile. -/
noncomputable def localExtension (n : ℕ) (i : Fin 5) : EvenProfile S :=
  cutoffLift L.radius_pos L.parameter_open s.domain.isOpen L.parameter_embedding
    (inner := inner) (stop := (inner + rho ^ 2) / 2)
    (by linarith [L.inner_radius]) (by linarith [L.inner_radius]) (A.coefficients n i)

/-- Inside the inner radius the `X`-profile of the local extension is the local profile. -/
private theorem localExtension_xProfile (n : ℕ) (i : Fin 5) {w : ℝ × ℝ}
    (hX : 0 ≤ w.1) (hi : w.1 ≤ inner) :
    xProfile (localExtension L n i) w = SlowRecursion.profile (A.coefficients n i) w :=
  cutoffLift_xProfile L.radius_pos L.parameter_open s.domain.isOpen L.parameter_embedding _ _ _ hX
      hi

/-- Inside the inner radius the local extension is the local profile at `R² / 2`. -/
theorem localExtension_radial (n : ℕ) (i : Fin 5) {R eta : ℝ} (hR : 0 ≤ R)
    (hi : R ^ 2 / 2 ≤ inner) :
    localExtension L n i (R, eta) =
        SlowRecursion.profile (A.coefficients n i) (R ^ 2 / 2, eta) := by
  rw [← xProfile_radius (localExtension L n i) hR eta]
  exact localExtension_xProfile L n i (by positivity) hi

/-- The germ form of `localExtension_xProfile`. -/
private theorem localExtension_germ (n : ℕ) (i : Fin 5) {w : ℝ × ℝ}
    (hX : 0 < w.1) (hi : w.1 < inner) :
    xProfile (localExtension L n i) =ᶠ[𝓝 w] SlowRecursion.profile (A.coefficients n i) := by
  filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨hX, hi⟩, mem_univ w.2⟩] with p hp
  exact localExtension_xProfile L n i hp.1.1.le hp.1.2.le

/-- At positive order the local extension vanishes on the axis. -/
private theorem localExtension_axis {n : ℕ} (hn : 0 < n) (i : Fin 5) {eta : ℝ} (heta : eta ∈ S) :
    localExtension L n i (0, eta) = 0 := by
  rw [localExtension_radial L n i le_rfl (by simpa using L.inner_pos.le)]
  simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, SlowRecursion.profile, Real.sqrt_zero]
  rw [A.zero_axis n hn i _ (L.parameter_embedding eta heta)]
  rfl

/-- On the axis the positive-order `β` is the local extension. -/
private theorem profiles_radial_inner_beta_axis {n : ℕ} (hn : 0 < n) {eta : ℝ} (heta : eta ∈ S) :
    (profiles s n).beta (0, eta) = localExtension L n 4 (0, eta) :=
  axis_eq_of_radial_eq L.inner_pos heta fun _ hR hi ↦ by
    rw [profiles_radial_inner_beta_pos L hn hR hi.le heta, localExtension_radial L n 4 hR.le hi.le]

/-- Inside the inner radius the positive-order `β` `X`-profile is the local one. -/
private theorem profiles_x_inner_beta {n : ℕ} (hn : 0 < n) {w : ℝ × ℝ}
    (hX : 0 ≤ w.1) (hi : w.1 ≤ inner) (heta : w.2 ∈ S) :
    xProfile (profiles s n).beta w = SlowRecursion.profile (A.coefficients n 4) w := by
  have hs : (Real.sqrt (2 * w.1)) ^ 2 / 2 = w.1 := by grind
  by_cases h0 : w.1 = 0
  · have he := profiles_radial_inner_beta_axis L hn heta
    have hw : w = (0, w.2) := Prod.ext h0 rfl
    rw [hw]
    simpa only [xProfile, mul_zero, Real.sqrt_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div] using
      he.trans (localExtension_radial L n 4 le_rfl (by simpa using L.inner_pos.le))
  · have hp : 0 < w.1 := lt_of_le_of_ne hX (Ne.symm h0)
    have hr : 0 < Real.sqrt (2 * w.1) := Real.sqrt_pos.mpr (mul_pos (by norm_num) hp)
    change (profiles s n).beta (Real.sqrt (2 * w.1), w.2) = _
    simpa only [hs, Prod.eta] using profiles_radial_inner_beta_pos L hn hr
        (by simpa only [hs] using hi) heta

variable (B0 : BaseAgreement s A inner)

include B0

/-- Inside the inner radius the `φ` `X`-profile agrees with the local profile near `w`. -/
theorem profiles_x_phi_germ (n : ℕ) {w : ℝ × ℝ}
    (hX : 0 < w.1) (hi : w.1 < inner) (heta : w.2 ∈ S) :
    xProfile (profiles s n).phi =ᶠ[𝓝 w] SlowRecursion.profile (A.coefficients n 0) := by
  filter_upwards [(isOpen_Ioo.prod s.domain.isOpen).mem_nhds ⟨⟨hX, hi⟩, heta⟩] with p hp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [profiles_zero]
    exact B0.phi p hp.1.1.le hp.1.2 hp.2
  · exact profiles_x_inner_phi L hn hp.1.1.le hp.1.2.le

/-- Inside the inner radius the axial `X`-profile agrees with the local profile near `w`. -/
theorem profiles_x_axial_germ (n : ℕ) {w : ℝ × ℝ}
    (hX : 0 < w.1) (hi : w.1 < inner) (heta : w.2 ∈ S) :
    xProfile (profiles s n).axial =ᶠ[𝓝 w] SlowRecursion.profile (A.coefficients n 1) := by
  filter_upwards [(isOpen_Ioo.prod s.domain.isOpen).mem_nhds ⟨⟨hX, hi⟩, heta⟩] with p hp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [profiles_zero]
    exact B0.axial p hp.1.1.le hp.1.2 hp.2
  · exact profiles_x_inner_axial L hn hp.1.1.le hp.1.2.le

/-- Inside the inner radius the `β` `X`-profile agrees with the local profile near `w`. -/
theorem profiles_x_beta_germ (n : ℕ) {w : ℝ × ℝ}
    (hX : 0 < w.1) (hi : w.1 < inner) (heta : w.2 ∈ S) :
    xProfile (profiles s n).beta =ᶠ[𝓝 w] SlowRecursion.profile (A.coefficients n 4) := by
  filter_upwards [(isOpen_Ioo.prod s.domain.isOpen).mem_nhds ⟨⟨hX, hi⟩, heta⟩] with p hp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [profiles_zero]
    exact B0.beta p hp.1.1.le hp.1.2 hp.2
  · exact profiles_x_inner_beta L hn hp.1.1.le hp.1.2.le hp.2

/-- Inside the inner radius the previous source is the local one. -/
private theorem profiles_source_local (n : ℕ) {w : ℝ × ℝ}
    (hX : 0 < w.1) (hi : w.1 < inner) (heta : w.2 ∈ S) :
    xProfile (previousOmegaDivX s.domain (fun j ↦ (profiles s j).axial)
      (fun j ↦ (profiles s j).beta) n) w =
    AxisSourceRegularity.previousOmegaDivX h (fun j ↦ SlowRecursion.profile (A.coefficients j 1))
      (fun j ↦ SlowRecursion.profile (A.coefficients j 4)) n w := by
  rw [xProfile_previousOmegaDivX s.domain _ _ _ hX heta]
  exact regular_previousOmega_congr_germ h n
    (fun j _ ↦ profiles_x_axial_germ L B0 j hX hi heta)
    (fun j _ ↦ profiles_x_beta_germ L B0 j hX hi heta)

/-- Inside the inner radius the pressure source is the local one. -/
private theorem profiles_pressureSource_local {n : ℕ} (hn : 0 < n) {R eta : ℝ} (hR : 0 < R)
    (hi : R ^ 2 / 2 < inner) (heta : eta ∈ S) :
    pressureSource C (fun j ↦ (profiles s j).phi)
      (previousOmegaDivX s.domain (fun j ↦ (profiles s j).axial) (fun j ↦ (profiles s j).beta) n)
          n (R, eta) =
      SimilarityProfile.partialX (SlowRecursion.profile (A.coefficients n 3)) (R ^ 2 / 2, eta) := by
  have hX : 0 < R ^ 2 / 2 := div_pos (sq_pos_of_pos hR) (by norm_num)
  have ho := profiles_source_local L B0 n (w := (R ^ 2 / 2, eta)) hX hi heta
  rw [xProfile_radius _ hR.le eta] at ho
  have hphi (j : ℕ) : (profiles s j).phi (R, eta) =
      SlowRecursion.profile (A.coefficients j 0) (R ^ 2 / 2, eta) := by
    have he := (profiles_x_phi_germ L B0 j (w := (R ^ 2 / 2, eta)) hX hi heta).eq_of_nhds
    rw [xProfile_radius _ hR.le eta] at he
    exact he
  have hp := (A.equations n hn _ ⟨hX, hi.trans L.inner_radius⟩ eta
    (L.parameter_embedding eta heta)).2.1
  simp only [pressureSource, sub_apply, mul_apply, constant_apply, sum_apply, hphi, ho]
  simpa only [PositiveAxisSystem.profileJet, PositiveAxisSystem.convolution,
    PositiveAxisSystem.inverseSquare, inv_pow, div_eq_mul_inv, one_mul, mul_comm] using hp.symm

omit B0 in
/-- The radial derivative of the local extension is `R` times the `X`-partial of the
local profile. -/
private theorem localExtension_radial_derivative (n : ℕ) (i : Fin 5) {R eta : ℝ} (hR : 0 < R)
    (hi : R ^ 2 / 2 < inner) (heta : eta ∈ S) :
    ProfileHistories.radialPartial (localExtension L n i) (R, eta) =
      R *
          SimilarityProfile.partialX (SlowRecursion.profile (A.coefficients n i))
          (R ^ 2 / 2, eta) := by
  have hX : 0 < R ^ 2 / 2 := div_pos (sq_pos_of_pos hR) (by norm_num)
  have he := (localExtension_germ L n i (w := (R ^ 2 / 2, eta)) hX hi).fderiv_eq (𝕜 := ℝ)
  have hh := radius_mul_xDerivative s.domain.isOpen (localExtension L n i) heta R
  change R * xDerivative s.domain.isOpen (localExtension L n i) (R, eta) =
    ProfileHistories.radialPartial (localExtension L n i) (R, eta) at hh
  rw [← hh, ← xProfile_radius _ hR.le eta, ← xProfile_partialX s.domain.isOpen _ hX heta]
  unfold SimilarityProfile.partialX
  rw [he]

/-- Inside the inner radius the positive-order pressure is the local one. -/
private theorem profiles_radial_inner_pressure {n : ℕ} (hn : 0 < n) {R eta : ℝ} (hR : 0 ≤ R)
    (hi : R ^ 2 / 2 < inner) (heta : eta ∈ S) :
    (profiles s n).pressure (R, eta) =
      SlowRecursion.profile (A.coefficients n 3) (R ^ 2 / 2, eta) := by
  let q := pressureSource C (fun j ↦ (profiles s j).phi)
    (previousOmegaDivX s.domain (fun j ↦ (profiles s j).axial) (fun j ↦ (profiles s j).beta) n) n
  let P := localExtension L n 3
  have hd : ∀ r ∈ uIcc (0 : ℝ) R,
      HasDerivAt (fun t ↦ P (t, eta)) (r * q (r, eta)) r := by
    intro r hr
    rw [uIcc_of_le hR] at hr
    have hir : r ^ 2 / 2 < inner := by cas
    have hp := ProfileHistories.radialPartial_hasDerivAt
      (PositiveOrderMoments.parameterDomain S s.domain.isOpen) P.smooth (p := (r, eta))
          ⟨mem_univ _, heta⟩
    apply hp.congr_deriv
    by_cases hz : r = 0
    · subst r
      have he := (PDE.Analysis.odd_deriv_of_even (f := fun t : ℝ ↦ P (t, eta))
        (fun t ↦ P.even heta t)).map_zero
      rw [hp.deriv] at he
      simpa only [zero_mul] using he
    · have hrp : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hz)
      rw [localExtension_radial_derivative L n 3 hrp hir heta]
      rw [profiles_pressureSource_local L B0 hn hrp hir heta]
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((slice_smooth (contDiffOn_fst.mul q.smooth) heta).continuous.intervalIntegrable 0 R)
  have hz : P (0, eta) = 0 := localExtension_axis L hn 3 heta
  rw [hz, sub_zero] at hint
  rw [profiles_pressure_eq s hn, pressureFromSource_eq_primitive]
  change (∫ r in (0 : ℝ)..R, r * q (r, eta)) = _
  rw [hint]
  exact localExtension_radial L n 3 hR hi.le

/-- Inside the inner radius the positive-order pressure `X`-profile is the local one. -/
private theorem profiles_x_inner_pressure {n : ℕ} (hn : 0 < n) {w : ℝ × ℝ}
    (hX : 0 ≤ w.1) (hi : w.1 < inner) (heta : w.2 ∈ S) :
    xProfile (profiles s n).pressure w = SlowRecursion.profile (A.coefficients n 3) w := by
  have hs : (Real.sqrt (2 * w.1)) ^ 2 / 2 = w.1 := by grind
  change (profiles s n).pressure (Real.sqrt (2 * w.1), w.2) = _
  simpa only [hs, Prod.eta] using profiles_radial_inner_pressure L B0 hn
      (Real.sqrt_nonneg (2 * w.1))
    (by simpa only [hs] using hi) heta

end LocalAgreement

/-- The radial derivative of the pressure from a source `q` is `R q`. -/
private theorem pressureFromSource_hasDerivAt {S : Set ℝ} (hS : IsOpen S) (q : EvenProfile S)
    {R eta : ℝ} (heta : eta ∈ S) :
    HasDerivAt (fun r ↦ pressureFromSource hS q (r, eta)) (R * q (R, eta)) R := by
  have he : (fun r ↦ pressureFromSource hS q (r, eta)) =
      fun r ↦ ProfileHistories.primitive (fun p ↦ p.1 * q p) (r, eta) :=
    funext (fun r ↦ pressureFromSource_eq_primitive hS q (r, eta))
  rw [he]
  exact ProfileHistories.primitive_hasDerivAt (PositiveOrderMoments.parameterDomain S hS)
    (contDiffOn_fst.mul q.smooth) (p := (R, eta)) ⟨mem_univ _, heta⟩

/-- The `X`-partial of the positive-order pressure is the `X`-profile of its source. -/
private theorem profiles_x_pressure_derivative {S : Set ℝ} {h C : ℝ} (s : Scheme S h C)
    {n : ℕ} (hn : 0 < n) {w : ℝ × ℝ} (hX : 0 < w.1) (heta : w.2 ∈ S) :
    SimilarityProfile.partialX (xProfile (profiles s n).pressure) w =
      xProfile (pressureSource C (fun j ↦ (profiles s j).phi)
        (previousOmegaDivX s.domain (fun j ↦ (profiles s j).axial) (fun j ↦ (profiles s j).beta)
            n) n) w := by
  let q := pressureSource C (fun j ↦ (profiles s j).phi)
    (previousOmegaDivX s.domain (fun j ↦ (profiles s j).axial) (fun j ↦ (profiles s j).beta) n) n
  let R := Real.sqrt (2 * w.1)
  have hR : R ≠ 0 := (Real.sqrt_pos.mpr (mul_pos (by norm_num) hX)).ne'
  rw [xProfile_partialX s.domain.isOpen _ hX heta]
  change xDerivative s.domain.isOpen (profiles s n).pressure (R, w.2) = q (R, w.2)
  apply mul_left_cancel₀ hR
  rw [radius_mul_xDerivative s.domain.isOpen _ heta R]
  have hp :=
      ProfileHistories.radialPartial_hasDerivAt
        (PositiveOrderMoments.parameterDomain S s.domain.isOpen)
    (profiles s n).pressure.smooth (p := (R, w.2)) ⟨mem_univ _, heta⟩
  change ProfileHistories.radialPartial (profiles s n).pressure (R, w.2) = _
  have hd := pressureFromSource_hasDerivAt s.domain.isOpen q (R := R) heta
  rw [← profiles_pressure_eq s hn] at hd
  exact hp.unique hd

/-- The slow profile sequence of a scheme, in `X` coordinates. -/
noncomputable def asSlowProfiles {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) :
    SlowExpansionResidual.SlowProfiles :=
  SlowResidualMatching.ofBeta (fun j ↦ xProfile (profiles s j).phi)
    (fun j ↦ xProfile (profiles s j).axial) (fun j ↦ xProfile (profiles s j).beta)
    (fun j ↦ xProfile (profiles s j).pressure)

/-- Exact global pressure row, with the preceding radial residual. -/
theorem profiles_pressureCoefficient {S : Set ℝ} {h C : ℝ} (s : Scheme S h C)
    {n : ℕ} (hn : 0 < n) {w : ℝ × ℝ} (hX : 0 < w.1) (heta : w.2 ∈ S) :
    SlowExpansionResidual.pressureCoefficient h C (asSlowProfiles s) n w = 0 := by
  have ho := SlowResidualMatching.previousOmega_ofBeta h
    (fun j ↦ xProfile (profiles s j).phi) (fun j ↦ xProfile (profiles s j).axial)
    (fun j ↦ xProfile (profiles s j).beta) (fun j ↦ xProfile (profiles s j).pressure)
    n w hX.ne' (s.domain.denominator w.2 heta)
    (fun j _ ↦ (xProfile_contDiffAt s.domain.isOpen (profiles s j).beta hX heta).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
  rw [← xProfile_previousOmegaDivX s.domain _ _ n hX heta] at ho
  have hdiv : SlowExpansionResidual.previous
      (fun j ↦ SlowExpansionResidual.omegaCoefficient h (asSlowProfiles s) j w) n / (2 * w.1) =
      xProfile (previousOmegaDivX s.domain (fun j ↦ (profiles s j).axial)
        (fun j ↦ (profiles s j).beta) n) w / 2 := by
    rw [← ho]
    unfold asSlowProfiles
    ring
  unfold SlowExpansionResidual.pressureCoefficient
  rw [hdiv]
  change SimilarityProfile.partialX (xProfile (profiles s n).pressure) w -
    C⁻¹ ^ 2 * SlowExpansionResidual.convolution
      (fun i j ↦ xProfile (profiles s i).phi w * xProfile (profiles s j).phi w) n + _ = 0
  rw [profiles_x_pressure_derivative s hn hX heta, SlowResidualMatching.convolution_eq_positiveAxis]
  simp only [pressureSource,
    xProfile, sum_apply, mul_apply, sub_apply, constant_apply,
    PositiveAxisSystem.convolution, inv_pow, div_eq_mul_inv]
  ring

/-- The `i`-th of the four profiles `φ`, `U`, `β`, pressure. -/
noncomputable def component {S : Set ℝ} (q : Coefficient S) (i : Fin 4) : EvenProfile S :=
  ![q.phi, q.axial, q.beta, q.pressure] i

/-- The index of each of the four profiles in the five-row local hierarchy. -/
noncomputable def localIndex (i : Fin 4) : Fin 5 := ![0, 1, 4, 3] i

/-- Every repaired coefficient agrees with the original local hierarchy on
one common inner domain, including the axis. -/
private theorem profiles_inner_eq {S : Set ℝ} {h C rho inner : ℝ} {U : Set ℂ}
    {base : Fin 5 → SimilarityProfile.InnerProfile} {s : Scheme S h C}
    {A : SlowRecursion.LocalHierarchy rho U h C base}
    (L : Localization s A inner) (B0 : BaseAgreement s A inner)
    {n : ℕ} (hn : 0 < n) (i : Fin 4) {w : ℝ × ℝ}
    (hX : 0 ≤ w.1) (hi : w.1 < inner) (heta : w.2 ∈ S) :
    xProfile (component (profiles s n) i) w =
        SlowRecursion.profile (A.coefficients n (localIndex i)) w := by
  fin_cases i
  · simpa [component, localIndex] using profiles_x_inner_phi L hn hX hi.le
  · simpa [component, localIndex] using profiles_x_inner_axial L hn hX hi.le
  · simpa [component, localIndex] using profiles_x_inner_beta L hn hX hi.le heta
  · simpa [component, localIndex] using profiles_x_inner_pressure L B0 hn hX hi heta

/-- At positive order every profile vanishes on the axis. -/
theorem profiles_axis_zero {S : Set ℝ} {h C rho inner : ℝ} {U : Set ℂ}
    {base : Fin 5 → SimilarityProfile.InnerProfile} {s : Scheme S h C}
    {A : SlowRecursion.LocalHierarchy rho U h C base}
    (L : Localization s A inner) (B0 : BaseAgreement s A inner)
    {n : ℕ} (hn : 0 < n) (i : Fin 4) {eta : ℝ} (heta : eta ∈ S) :
    component (profiles s n) i (0, eta) = 0 := by
  have he := profiles_inner_eq L B0 hn i (w := (0, eta)) le_rfl L.inner_pos heta
  simp only [xProfile, mul_zero, Real.sqrt_zero, SlowRecursion.profile] at he
  rw [he, A.zero_axis n hn (localIndex i) _ (L.parameter_embedding eta heta)]
  rfl

/-- Germ locality transfers the two solved tangential equations. No
agreement outside the fixed inner region is required. -/
theorem profiles_inner_tangential {S : Set ℝ} {h C rho inner : ℝ} {U : Set ℂ}
    {base : Fin 5 → SimilarityProfile.InnerProfile} {s : Scheme S h C}
    {A : SlowRecursion.LocalHierarchy rho U h C base}
    (L : Localization s A inner) (B0 : BaseAgreement s A inner)
    {n : ℕ} (hn : 0 < n) {w : ℝ × ℝ} (hX : 0 < w.1) (hi : w.1 < inner) (heta : w.2 ∈ S) :
    SlowExpansionResidual.angularCoefficient h (asSlowProfiles s) n w = 0 ∧
      SlowExpansionResidual.axialCoefficient h (asSlowProfiles s) n w = 0 := by
  have hv : ∀ j ≤
      n, (asSlowProfiles s).flux j =ᶠ[𝓝 w] (SlowResidualMatching.hierarchyProfiles A).flux j := by
    intro j _
    filter_upwards [profiles_x_beta_germ L B0 j hX hi heta] with p hp
    exact congrArg (p.1 * ·) hp
  have hu : ∀ j ≤
      n, (asSlowProfiles s).axial j =ᶠ[𝓝 w] (SlowResidualMatching.hierarchyProfiles A).axial j :=
    fun j _ ↦ profiles_x_axial_germ L B0 j hX hi heta
  have hphi : ∀ j ≤
      n, (asSlowProfiles s).phi j =ᶠ[𝓝 w] (SlowResidualMatching.hierarchyProfiles A).phi j :=
    fun j _ ↦ profiles_x_phi_germ L B0 j hX hi heta
  have hp :
      (asSlowProfiles s).pressure n =ᶠ[𝓝 w] (SlowResidualMatching.hierarchyProfiles A).pressure
      n := by
    filter_upwards [(isOpen_Ioo.prod s.domain.isOpen).mem_nhds ⟨⟨hX, hi⟩, heta⟩] with p hp
    exact profiles_x_inner_pressure L B0 hn hp.1.1.le hp.1.2 hp.2
  rw [SlowResidualMatching.angularCoefficient_congr_germ h n hv hu hphi,
    SlowResidualMatching.axialCoefficient_congr_germ h n hv hu hp]
  exact SlowResidualMatching.hierarchy_tangential_coefficients A hn
    ⟨hX, hi.trans L.inner_radius⟩ (L.parameter_embedding w.2 heta)

/-- The radial pressure is the forward primitive used by the
moment module, with the preceding radial source retained. -/
theorem profiles_pressureHistory {S : Set ℝ} {h C : ℝ} (s : Scheme S h C)
    {n : ℕ} (hn : 0 < n) :
    ((profiles s n).pressure : Field) = PositiveOrderMoments.pressureHistory n
      (fun j ↦ angularField C (profiles s j).phi)
      (fun w ↦ w.1 ^ 2 / 2 * previousOmegaDivX s.domain
        (fun j ↦ (profiles s j).axial) (fun j ↦ (profiles s j).beta) n w) := by
  rw [profiles_pressure_eq s hn]
  exact pressureFromSource_eq_pressureHistory s.domain.isOpen C _ _ n

end NavierStokes.GlobalSlowProfiles
