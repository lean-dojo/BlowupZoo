/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Waves.ValidDyadicBandCover
import NavierStokes.Waves.Native.Copies.CartesianCopySource
import NavierStokes.Actual.Particular.PaddedBackground
import NavierStokes.Actual.Particular.Coherence.StageControls
import NavierStokes.Actual.Current.CarrierJets
import NavierStokes.Actual.Current.Particular.Physical
import NavierStokes.Actual.Current.Physical.ChartJets
import NavierStokes.Actual.Current.Physical.ModeGerms
import NavierStokes.Actual.Current.ParticularLabelBounds
import NavierStokes.Actual.Current.ModeGeometry

/-!
# Jet bounds for the current-band particular modes

Each current particular mode is a coefficient times the oscillation
`character j (weightedPhase l n)`. The potential coefficient is the inverse-carrier normal
coefficient `potentialCoefficient`, which gains a factor `Q n ^ (h / 2)` over the source
(`potential_coefficient_class`). Local jets of the oscillation are bounded on the control
patches of the phase, and the coefficient has a zero germ elsewhere, which gives uniform
native jet bounds (`native_modulated_bound`). Composing with the polar chart and the
physical graph turns these into physical jet bounds with the loss `currentLoss`.

## Main results

* `current_potential_mode_bound`: physical jet bounds for the potential modes.
* `current_pressure_mode_bound`: physical jet bounds for the pressure modes.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 9.6, Step 1: the velocity increment of class `W_B` and its pressure of
  class `W_{B+1/2}`; Lemma 7.7: `Cm ∈ W_{α+1/2}`.
-/

open NavierStokes.SelectedParticularStageControls (Native)

noncomputable section

namespace NavierStokes.SelectedCurrentParticularBounds

open SelectedParticularGaussian (nativeStrip)

open Set Function Filter ProblemStatement WeightedClasses HarmonicCalculus LinearWaveBounds
open scoped Topology ContDiff BigOperators

/-! ## The native potential coefficient -/

section CommonPotential

variable {E L I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The inverse-carrier normal coefficient of the common amplitude of a copy family. -/
noncomputable def strippedPotential (a : PeriodizedWaveBounds.CopyData E I)
    (s : StripData E) (d : GraphDirections E) (n : ℕ) (x : E) : ComplexVector :=
  CurlClassBounds.inverseCarrier (a.background.frequency n) •
    CurlClassBounds.normalCoefficient (a.background.normal s d n x) (a.common.amplitude n x)

/-- The common potential coefficient inherits the inverse-carrier gain `1 / 2`. The native
normal estimates are used on the control cells; elsewhere the amplitude has a zero
germ. -/
private theorem common_potential_class
    (a : L → PeriodizedWaveBounds.CopyData E I) (K : L → PeriodizedWaveBounds.Cells E I)
    (hs : ∀ l n i, support ((a l).cutoff n i) ⊆ (K l).carrier n i)
    (C : L → ℕ → I → Set E) {s : StripData E} {d : GraphDirections E}
    {W : L → ℕ → E → ℝ} {α κ : ℝ}
    (hW : ∀ l n x, x ∈ s.domain → 0 ≤ W l n x)
    (hin : LocalizedWaveBounds.InputBounds s (fun n (i : L × I) ↦ C i.1 n i.2)
      (fun n i x ↦ W i.1 n x) α κ d (LocalizedWaveBounds.jointNativeFamily a))
    {b M : ℝ} (hb : 0 < b)
    (hlower : ∀ l n i x, x ∈ s.domain → x ∈ C l n i → b ≤ ‖(a l).background.normal s d n x‖)
    (hupper : ∀ l n i x, x ∈ s.domain → x ∈ C l n i → ‖(a l).background.normal s d n x‖ ≤ M)
    (hfreq : LocalizedWaveBounds.LocalUnweighted s (fun n (i : L × I) ↦ C i.1 n i.2)
      (1 / 2) (fun n i _ ↦ 1 / (a i.1).background.frequency n))
    (hcover : ∀ l n i x, x ∈ s.domain → x ∈ (K l).carrier n i → x ∈ C l n i ∨
      (((a l).localized i).amplitude n =ᶠ[𝓝 x] fun _ ↦ 0)) :
    LabelSumBounds.UniformWaveClass s W (α + 1 / 2)
      (fun l ↦ strippedPotential (a l) s d) := by
  -- On the cells the inverse-carrier normal coefficient is a local wave of order `α + 1 / 2`.
  have hp : LocalizedWaveBounds.LocalWave s (fun n (i : L × I) ↦ C i.1 n i.2)
      (fun n i x ↦ W i.1 n x) (α + 1 / 2) (fun n i x ↦
        CurlClassBounds.inverseCarrier ((a i.1).background.frequency n) •
        CurlClassBounds.normalCoefficient
          ((LocalizedWaveBounds.jointNativeFamily a).normal s d n i x)
          ((LocalizedWaveBounds.jointNativeFamily a).amplitude n i x)) := by
    have hc := hin.normalCoefficient_class hb
      (fun n i x hx hi ↦ hlower i.1 n i.2 x hx hi) (fun n i x hx hi ↦ hupper i.1 n i.2 x hx hi)
    have hi := (LocalizedWaveBounds.unweighted_smul hfreq hc).map
      (Complex.I • ContinuousLinearMap.id ℝ ComplexVector)
    rw [show (1 / 2 : ℝ) + α = α + 1 / 2 by ring] at hi
    refine hi.congr fun n i x ↦ ?_
    ext j
    simp only [_root_.smul_apply, ContinuousLinearMap.id_apply,
      Pi.smul_apply, Complex.real_smul, smul_eq_mul, CurlClassBounds.inverseCarrier]
    push_cast
    ring
  have hp' := hp.enlarge (K := fun n (i : L × I) ↦ (K i.1).carrier n i.2) (by
    intro n i x hx hi
    rcases hcover i.1 n i.2 x hx hi with h | hz
    · exact Or.inl h
    · right
      filter_upwards [hz] with y hy
      change CurlClassBounds.inverseCarrier _ •
        CurlClassBounds.normalCoefficient _ (((a i.1).localized i.2).amplitude n y) = 0
      rw [hy]
      simp [CurlClassBounds.normalCoefficient, CurlClassBounds.normalCross])
  have hpj : PeriodizedWaveBounds.UniformLocalJets s
      (fun l n x ↦ Real.sqrt (s.zeta x) * W l n x) (α + 1 / 2)
      (fun l n i ↦ (K l).carrier n i)
      (fun l n i x ↦ CurlClassBounds.inverseCarrier ((a l).background.frequency n) •
        CurlClassBounds.normalCoefficient ((a l).background.normal s d n x)
          (((a l).localized i).amplitude n x)) :=
    hp'.to_uniformLocalJets
  refine PeriodizedWaveBounds.uniformClass_of_local_germs
    (fun l n x hx ↦ mul_nonneg (Real.sqrt_nonneg _) (hW l n x hx)) hpj fun l n x _ ↦ ?_
  classical
  by_cases hi : ∃ i, x ∈ (K l).carrier n i
  · obtain ⟨i, hi⟩ := hi
    refine Or.inl ⟨i, hi, ?_⟩
    filter_upwards [(a l).common_amplitude_germ (K l) (hs l) n hi] with y hy
    change CurlClassBounds.inverseCarrier _ •
      CurlClassBounds.normalCoefficient _ ((a l).common.amplitude n y) = _
    rw [hy]
  · right
    filter_upwards [((a l).common_zero_germs (K l) (hs l) (not_exists.mp hi)).1] with y hy
    change CurlClassBounds.inverseCarrier _ •
      CurlClassBounds.normalCoefficient _ ((a l).common.amplitude n y) = 0
    rw [hy]
    simp [CurlClassBounds.normalCoefficient, CurlClassBounds.normalCross]

end CommonPotential

/-! ## The current harmonic residual as source -/

section CurrentNative

open CorrectionStep

variable {B N0 : ℕ}

/-- Labels of the particular stage. -/
abbrev Label (B N0 : ℕ) := SelectedParticularStageControls.Label B N0

/-- The potential coefficient of label `l` and mode `j`. -/
noncomputable def potentialCoefficient (x : CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) : ℕ → Native → ComplexVector :=
  strippedPotential (SelectedParticularStageControls.data x l j) nativeStrip
    (SelectedParticularStageControls.directions (B := B))

/-- The potential coefficients form a uniform wave class of order `α + 1 / 2` when the
current source has order `α`. -/
private theorem potential_coefficient_class (x : CycleState (Label B N0))
    (hx : SelectedParticularStageControls.PreservesCarriers x)
    (hs : SelectedParticularStageControls.InputSupport x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    {α : ℝ} (j : ℤ) (hj : j ≠ 0)
    (H : LabelSumBounds.UniformWaveClass nativeStrip SelectedParticularStageControls.nativeEnvelope
      α (SelectedParticularStageControls.currentSource x j)) :
    LabelSumBounds.UniformWaveClass nativeStrip SelectedParticularStageControls.nativeEnvelope
      (α + 1 / 2) (fun l ↦ potentialCoefficient x l j) := by
  have hr := SelectedParticularStageControls.raw_jets x
    (SelectedParticularStageControls.preserves_frequency hx) j hj H
  have hi := CorrectionStep.uniform_localInput_of_coefficients
    (fun l ↦ SelectedParticularStageControls.data x l j)
    (SelectedParticularStageControls.patch_background_inputs x hx hN j)
    (fun l n z _ ↦ SelectedParticularStageControls.envelope_nonneg l n (z.1.1, z.2)) hr.1 hr.2
  have hin := hi.with_cutoff
    (LocalizedWaveBounds.LocalClass.of_uniformLocalJets (fun _ _ _ _ ↦ zero_le_one)
      (SelectedParticularStageControls.cutoff_jets x j))
  exact common_potential_class (fun l ↦ SelectedParticularStageControls.data x l j)
    SelectedParticularStageControls.carrierCells
    (fun l n k ↦ SelectedParticularStageControls.data_cutoff_support x l j n k)
    SelectedParticularStageControls.controlPatch
    (fun l n z _ ↦ SelectedParticularStageControls.envelope_nonneg l n (z.1.1, z.2)) hin
    (SelectedPrimaryBounds.normalFloor_pos B N0)
    (fun l n k z hz hk ↦ (SelectedParticularStageControls.patch_normal_range x hx l j n k hz hk).1)
    (fun l n k z hz hk ↦ (SelectedParticularStageControls.patch_normal_range x hx l j n k hz hk).2)
    (SelectedParticularStageControls.patch_inverse_frequency x hx j)
    (fun l n k z hz hk ↦
      (SelectedParticularStageControls.data_control_cover x hs hN l j n k hz hk).imp_right And.left)

/-- Each point of the native strip lies in a control patch, or both the potential and
pressure coefficients have zero germs there. -/
private theorem common_control_or_zero (x : CycleState (Label B N0))
    (hs : SelectedParticularStageControls.InputSupport x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (l : Label B N0) (j : ℤ) (n : ℕ) {z : Native} (hz : z ∈ nativeStrip.domain) :
    (∃ k, z ∈ SelectedParticularStageControls.controlPatch l n k) ∨
      (potentialCoefficient x l j n =ᶠ[𝓝 z] fun _ ↦ 0) ∧
      ((SelectedParticularStageControls.data x l j).common.pressure n =ᶠ[𝓝 z] fun _ ↦ 0) := by
  classical
  let a := SelectedParticularStageControls.data x l j
  let K := SelectedParticularStageControls.carrierCells l
  have hcut := SelectedParticularStageControls.data_cutoff_support x l j
  have hzero (ha : a.common.amplitude n =ᶠ[𝓝 z] fun _ ↦ 0)
      (hp : a.common.pressure n =ᶠ[𝓝 z] fun _ ↦ 0) :
      (potentialCoefficient x l j n =ᶠ[𝓝 z] fun _ ↦ 0) ∧
      (a.common.pressure n =ᶠ[𝓝 z] fun _ ↦ 0) := by
    refine ⟨?_, hp⟩
    filter_upwards [ha] with y hy
    change CurlClassBounds.inverseCarrier _ •
      CurlClassBounds.normalCoefficient _ (a.common.amplitude n y) = 0
    rw [hy]
    simp [CurlClassBounds.normalCoefficient, CurlClassBounds.normalCross]
  by_cases hi : ∃ k, z ∈ K.carrier n k
  · obtain ⟨k, hk⟩ := hi
    rcases SelectedParticularStageControls.data_control_cover x hs hN l j n k hz hk with hc | h0
    · exact Or.inl ⟨k, hc⟩
    · right
      exact hzero ((a.common_amplitude_germ K hcut n hk).trans h0.1)
        ((a.common_pressure_germ K hcut n hk).trans h0.2)
  · exact Or.inr (hzero (a.common_zero_germs K hcut (not_exists.mp hi)).1
      (a.common_zero_germs K hcut (not_exists.mp hi)).2)

end CurrentNative

/-! ## Local jets of the oscillatory exponential -/

section Carrier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [FiniteDimensional ℝ E]

/-- Local jets of `character c (Φ) • a` from local jets of `a` and positive jets of `Φ`. -/
private theorem smul_mode_jet_bound_local {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedSpace ℂ V]
    {a : E → V} {Φ : E → ℝ} {x : E}
    (ha : LocalPhysicalCopyBounds.SmoothNear a x)
    (hΦ : LocalPhysicalCopyBounds.SmoothNear Φ x)
    (m : ℕ) {c A B M : ℝ} (hB : 1 ≤ B) (hM : 1 ≤ M) (hc : |c| ≤ M)
    (hab : ∀ i ≤ m, ‖iteratedFDeriv ℝ i a x‖ ≤ A)
    (hΦb : ∀ i, 1 ≤ i → i ≤ m → ‖iteratedFDeriv ℝ i Φ x‖ ≤ B) :
    ∀ k ≤ m, ‖iteratedFDeriv ℝ k
      (fun y ↦ PhysicalGraphBounds.character c (Φ y) • a y) x‖ ≤
        (2 : ℝ) ^ m * A * ((m.factorial : ℝ) * M ^ m * B ^ m) := by
  obtain ⟨a', ha', hea⟩ := ha.exists_global_germ
  obtain ⟨Φ', hΦ', heΦ⟩ := hΦ.exists_global_germ
  have hprod : (fun y ↦ PhysicalGraphBounds.character c (Φ y) • a y) =ᶠ[𝓝 x]
      (fun y ↦ PhysicalGraphBounds.character c (Φ' y) • a' y) := by
    filter_upwards [hea, heΦ] with y hay hφy
    rw [hay, hφy]
  have hφbound : ∀ k ≤ m, ‖iteratedFDeriv ℝ k (PhysicalGraphBounds.character c ∘ Φ') x‖ ≤
      (m.factorial : ℝ) * M ^ m * B ^ m := fun k hk ↦ by
    have he := norm_iteratedFDeriv_comp_le (PhysicalGraphBounds.character_smooth c) hΦ'
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl k) x (C := M ^ m) (D := B)
      (fun i hi ↦ by
        rw [PhysicalGraphBounds.norm_character_jet]
        exact (pow_le_pow_left₀ (abs_nonneg _) hc i).trans
          (pow_le_pow_right₀ hM (hi.trans hk)))
      (fun i hi hik ↦ by
        rw [← (heΦ.iteratedFDeriv ℝ i).eq_of_nhds]
        exact (hΦb i hi (hik.trans hk)).trans
          (by simpa only [pow_one] using pow_le_pow_right₀ hB hi))
    exact he.trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hk) (by positivity))
      (pow_le_pow_right₀ hB hk) (by positivity) (by positivity))
  have haBound : ∀ i ≤ m, ‖iteratedFDeriv ℝ i a' x‖ ≤ A :=
    fun i hi ↦ (hea.iteratedFDeriv ℝ i).eq_of_nhds ▸ hab i hi
  intro k hk
  rw [(hprod.iteratedFDeriv ℝ k).eq_of_nhds]
  have h := Core.norm_iteratedFDeriv_smul_le_of_bounds
    ((PhysicalGraphBounds.character_smooth c).comp hΦ').contDiffAt ha'.contDiffAt
    (Core.natCast_le_infty k) hk hφbound haBound
  exact h.trans_eq (by ring)

end Carrier

/-! ## Native jets of the current modes -/

/-- The exponent loss `degree + ρ m + graphLoss m + 1` of an `m`-th physical jet. -/
noncomputable def currentLoss (degree ρ : ℝ) (m : ℕ) : ℝ :=
  degree + ρ * m + PhysicalGraphBounds.graphLoss m + 1

section NativeModes

variable {B N0 : ℕ} {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]

/-- A nonnegative constant times `Q n ^ e * S n ^ p` is nonnegative. -/
private theorem Q_rpow_mul_S_pow_nonneg {A : ℝ} (hA : 0 ≤ A) (e : ℝ) (p : ℕ) {n : ℕ}
    (hn : 4 ≤ n) : 0 ≤ A * ChartScales.Q n ^ e * ChartScales.S n ^ p :=
  mul_nonneg (mul_nonneg hA (Real.rpow_pos_of_pos (ChartScales.Q_pos n) _).le)
    (pow_nonneg (zero_le_one.trans (PhysicalGraphBounds.S_ge_one (by omega))) _)

omit [IsScalarTower ℝ ℂ V] in
/-- Uniform native jets of a modulated coefficient `character j (weightedPhase l n) • f l n`.
The phase jets are used on the control patches; outside them `f l n` has a zero germ. -/
private theorem native_modulated_bound {α : ℝ}
    {f : Label B N0 → ℕ → Native → V}
    (hf : LabelSumBounds.UniformWaveClass nativeStrip
      SelectedParticularStageControls.nativeEnvelope α f)
    (hzero : ∀ l n z, z ∈ nativeStrip.domain →
      (∃ k, z ∈ SelectedParticularStageControls.controlPatch l n k) ∨
      (f l n =ᶠ[𝓝 z] fun _ ↦ 0)) (j : ℤ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ p : ℕ, ∀ l n, 4 ≤ n → ∀ z ∈ nativeStrip.domain, ∀ i ≤ m,
      ‖iteratedFDeriv ℝ i (fun y ↦ PhysicalGraphBounds.character (j : ℝ)
        (SelectedCurrentCarrierJets.weightedPhase l n y) • f l n y) z‖ ≤
      C * ChartScales.Q n ^ (CorrectionInitialization.SelectedPrimary.h * α -
        2 * CorrectionInitialization.SelectedPrimary.h * m) * ChartScales.S n ^ p := by
  let h := CorrectionInitialization.SelectedPrimary.h
  have hflat : ∃ cL cR L : ℝ, ∃ ρ : Native → ℝ,
      PhysicalClassBounds.FlatGeometry nativeStrip cL cR L ρ := by
    let W := CorrectionInitialization.SelectedPrimary.nominal
    let U := CorrectionInitialization.SelectedPrimary.standardRegion
    have hg :=
      PhysicalClassBounds.movingStrip_flatGeometry (b := PrimaryTargetBounds.rightRadius W) U
      (PrimaryTargetBounds.leftRadius_pos W)
      (div_pos (AnnularSlowBase.edgeExponent_pos W) (by norm_num : (0 : ℝ) < 4))
      zero_lt_one (ChartScales.epsilon CorrectionInitialization.SelectedPrimary.h)
      BaseContextAssembly.slowScale (ChartScales.epsilon_pos _)
      (ChartScales.epsilon_le_one _ CorrectionInitialization.SelectedPrimary.outgoing.data.h_pos.le)
      BaseContextAssembly.one_le_slowScale
    refine ⟨_, _, WeightedRadialPrimitive.logLength
      (PrimaryTargetBounds.leftRadius W) (PrimaryTargetBounds.rightRadius W),
      fun z ↦ WeightedRadialPrimitive.logPosition
      (PrimaryTargetBounds.leftRadius W)
      (LocalSignedRequest.profileMap (2 * CorrectionInitialization.SelectedPrimary.h)
        (SelectedParticularStageControls.slowInsert z.1.1)).1,
      hg.left_pos, hg.right_pos, fun z hz ↦ hg.position _ hz, fun z hz ↦ hg.delta_eq _ hz,
      fun z hz ↦ hg.zeta_eq _ hz⟩
  have hsrc : LocalPhysicalCopyBounds.LocalSourceBounds nativeStrip
      CorrectionInitialization.SelectedPrimary.h α
      (fun l n z ↦ Real.sqrt (nativeStrip.zeta z) *
        SelectedParticularStageControls.nativeEnvelope l n z) f := by
    refine ⟨hf, hflat, ⟨1 / 2, by norm_num, ?_⟩, fun _ ↦ rfl,
      ⟨1, le_rfl, 1, ?_⟩⟩
    · exact fun l n z _ ↦ (mul_le_of_le_one_right (Real.sqrt_nonneg _)
        (SelectedPrimaryBounds.envelope_le_one l n
          (SelectedSignedGeometry.swapParameter z.1.1, z.2))).trans_eq (Real.sqrt_eq_rpow _)
    · intro n hn
      have hS := PhysicalGraphBounds.S_ge_one (show 1 ≤ n by omega)
      change max 1 (ChartScales.S n) ≤ 1 * ChartScales.S n ^ 1
      simp only [max_eq_right hS, pow_one, one_mul, le_refl]
  obtain ⟨A, hA, p, ha⟩ := hsrc.chart_bound m
  obtain ⟨D, hD, r, hd⟩ := SelectedCurrentCarrierJets.weightedPhase_positive_jets_controlPatch
    (B := B) (N0 := N0) m
  let C := (2 : ℝ) ^ m * A * (m.factorial : ℝ) * (1 + |(j : ℝ)|) ^ m * D ^ m
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, p + r * m, fun l n hn z hz i him ↦ ?_⟩
  rcases hzero l n z hz with ⟨k, hk⟩ | h0
  · have hQ := ChartScales.Q_pos n
    have hS : 1 ≤ ChartScales.S n := PhysicalGraphBounds.S_ge_one (by omega)
    have hρ : 0 ≤ 2 * h :=
      mul_nonneg (by norm_num) CorrectionInitialization.SelectedPrimary.outgoing.data.h_pos.le
    have hQR : 1 ≤ ChartScales.Q n ^ (-(2 * h)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hQ (ChartScales.Q_le_one n) (neg_nonpos.mpr hρ)
    have hD' : 1 ≤ D * ChartScales.Q n ^ (-(2 * h)) * ChartScales.S n ^ r :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hD hQR) (one_le_pow₀ hS)
    have hh := smul_mode_jet_bound_local
      (show LocalPhysicalCopyBounds.SmoothNear (f l n) z from
        ⟨nativeStrip.domain, nativeStrip.isOpen_domain, hz, hf.smooth l n⟩)
      (SelectedCurrentCarrierJets.weightedPhase_smoothNear_controlPatch l n k hk) m
      hD' (le_add_of_nonneg_right (abs_nonneg (j : ℝ)))
      (by linarith : |(j : ℝ)| ≤ 1 + |(j : ℝ)|)
      (ha l n hn z hz) (fun a h1 h2 ↦ by grind) i him
    apply hh.trans_eq
    -- Collect the powers of `Q n` and `S n` in the majorant.
    have he : ChartScales.Q n ^ (h * α) * (ChartScales.Q n ^ (-(2 * h))) ^ m =
        ChartScales.Q n ^ (h * α - 2 * h * m) := by
      rw [← Real.rpow_mul_natCast hQ.le, ← Real.rpow_add hQ]
      congr 1
      ring
    calc
      _ = C * (ChartScales.Q n ^ (h * α) * (ChartScales.Q n ^ (-(2 * h))) ^ m) *
          (ChartScales.S n ^ p * (ChartScales.S n ^ r) ^ m) := by ring
      _ = _ := by rw [he, ← pow_mul, ← pow_add]
  · have hg : (fun y ↦ PhysicalGraphBounds.character (j : ℝ)
        (SelectedCurrentCarrierJets.weightedPhase l n y) • f l n y) =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [h0] with y hy
      rw [hy, smul_zero]
    rw [(hg.iteratedFDeriv ℝ i).eq_of_nhds]
    simp only [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    exact Q_rpow_mul_S_pow_nonneg hC _ _ hn

end NativeModes

section CurrentModes

open CorrectionStep

variable {B N0 : ℕ}

/-- The native potential and pressure modes are the potential coefficient and the common
pressure times the oscillation. -/
private theorem native_eq_character (x : CycleState (Label B N0))
    (hx : SelectedParticularStageControls.PreservesCarriers x)
    (l : Label B N0) (j : ℤ) (n : ℕ) :
    (SelectedCurrentParticularPhysical.nativePotential x l j n = fun y ↦
      PhysicalGraphBounds.character (j : ℝ) (SelectedCurrentCarrierJets.weightedPhase l n y) •
        potentialCoefficient x l j n y) ∧
    SelectedCurrentParticularPhysical.nativePressure x l j n = fun y ↦
      PhysicalGraphBounds.character (j : ℝ) (SelectedCurrentCarrierJets.weightedPhase l n y) •
        (SelectedParticularStageControls.data x l j).common.pressure n y := by
  have hf := SelectedParticularStageControls.preserves_frequency hx l
  have hcar := SelectedCurrentCarrierJets.residualCarrier_character
    (fun l ↦ x.coefficients.blocks l) hx j l n
  unfold SelectedCurrentParticularPhysical.nativePotential
    SelectedCurrentParticularPhysical.nativePressure
  rw [SelectedCurrentParticularPhysical.copyData_eq_coherence x l j hf]
  constructor
  · ext y i
    change (potentialCoefficient x l j n y i) *
      (HarmonicCalculus.carrier ((SelectedParticularBackground.carrier
        (fun l ↦ x.coefficients.blocks l) j l).frequency n)
        ((SelectedParticularBackground.carrier
          (fun l ↦ x.coefficients.blocks l) j l).phase n) y) = _
    rw [hcar]
    exact mul_comm _ _
  · ext y
    change (SelectedParticularStageControls.data x l j).common.pressure n y *
      (HarmonicCalculus.carrier ((SelectedParticularBackground.carrier
        (fun l ↦ x.coefficients.blocks l) j l).frequency n)
        ((SelectedParticularBackground.carrier
          (fun l ↦ x.coefficients.blocks l) j l).phase n) y) = _
    rw [hcar]
    exact mul_comm _ _

/-- Uniform native jet bound for the real part of the pressure modes. -/
private theorem native_pressure_re_bound (x : CycleState (Label B N0))
    (hx : SelectedParticularStageControls.PreservesCarriers x)
    (hs : SelectedParticularStageControls.InputSupport x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    {α : ℝ} (j : ℤ) (hj : j ≠ 0)
    (H : LabelSumBounds.UniformWaveClass nativeStrip SelectedParticularStageControls.nativeEnvelope
      α (SelectedParticularStageControls.currentSource x j)) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ p : ℕ, ∀ l n, 4 ≤ n → ∀ z ∈ nativeStrip.domain, ∀ i ≤ m,
      ‖iteratedFDeriv ℝ i
        (fun y ↦ (SelectedCurrentParticularPhysical.nativePressure x l j n y).re) z‖ ≤
      C * ChartScales.Q n ^ (CorrectionInitialization.SelectedPrimary.h * (α + 1 / 2) -
        2 * CorrectionInitialization.SelectedPrimary.h * m) * ChartScales.S n ^ p := by
  have hP := (SelectedParticularStageControls.common_bounds x hx hs hN j hj H).2.2.1
  have hzero l n z (hz : z ∈ nativeStrip.domain) :=
    (common_control_or_zero x hs hN l j n hz).imp_right And.right
  obtain ⟨C, hC, p, hb⟩ := native_modulated_bound hP hzero j m
  simp only [← fun l n ↦ (native_eq_character x hx l j n).2] at hb
  refine ⟨C, hC, p, fun l n hn z hz i him ↦ ?_⟩
  have hc := (show LocalPhysicalCopyBounds.SmoothNear
    (SelectedCurrentParticularPhysical.nativePressure x l j n) z by
      rw [(native_eq_character x hx l j n).2]
      rcases hzero l n z hz with ⟨k, hk⟩ | h0
      · obtain ⟨U, hU, hzU, hPhi⟩ :=
          SelectedCurrentCarrierJets.weightedPhase_smoothNear_controlPatch l n k hk
        have hc : ContDiffOn ℝ ∞ (fun y ↦ PhysicalGraphBounds.character (j : ℝ)
            (SelectedCurrentCarrierJets.weightedPhase l n y)) (nativeStrip.domain ∩ U) :=
          (PhysicalGraphBounds.character_smooth (j : ℝ)).comp_contDiffOn
            (hPhi.mono inter_subset_right)
        exact ⟨nativeStrip.domain ∩ U, nativeStrip.isOpen_domain.inter hU, ⟨hz, hzU⟩,
          (hc.continuousLinearMap_comp (ContinuousLinearMap.lsmul ℝ ℂ :
            ℂ →L[ℝ] ℂ →L[ℝ] ℂ)).clm_apply ((hP.smooth l n).mono inter_subset_left)⟩
      · have hg : (fun y ↦ PhysicalGraphBounds.character (j : ℝ)
            (SelectedCurrentCarrierJets.weightedPhase l n y) •
              (SelectedParticularStageControls.data x l j).common.pressure n y) =ᶠ[𝓝 z]
            fun _ ↦ 0 := by
          filter_upwards [h0] with y hy
          rw [hy, smul_zero]
        obtain ⟨U, he, hU, hzU⟩ := mem_nhds_iff.mp hg
        exact ⟨U, hU, hzU, contDiffOn_const.congr (fun y hy ↦ he hy)⟩).contDiffAt
  rw [show (fun y ↦ (SelectedCurrentParticularPhysical.nativePressure x l j n y).re) =
    Complex.reCLM ∘ SelectedCurrentParticularPhysical.nativePressure x l j n from rfl,
    Complex.reCLM.iteratedFDeriv_comp_left (hc.of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl i)) le_rfl]
  have hr : ‖Complex.reCLM‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  exact (Complex.reCLM.norm_compContinuousMultilinearMap_le _).trans
    ((mul_le_mul_of_nonneg_right hr (norm_nonneg _)).trans
      (by simpa only [one_mul] using hb l n hn z hz i him))

/-- A jet bound on the open native strip extends to the native domain. -/
private theorem native_bound_on_closed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Native → E} (hf : ContDiffOn ℝ ∞ f SelectedCurrentParticularPhysical.nativeDomain)
    {C : ℝ} (m : ℕ) (hb : ∀ z ∈ nativeStrip.domain, ‖iteratedFDeriv ℝ m f z‖ ≤ C)
    {z : Native} (hz : z ∈ SelectedCurrentParticularPhysical.nativeDomain)
    (hr : SelectedWaveRegularityData.radius (SelectedWaveRegularity.particularChart.symm z) ∈
      Icc (PrimaryTargetBounds.leftRadius CorrectionInitialization.SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius CorrectionInitialization.SelectedPrimary.nominal)) :
    ‖iteratedFDeriv ℝ m f z‖ ≤ C := by
  refine LocalPhysicalCopyBounds.jet_bound_at_closure
    (hf.contDiffAt (SelectedCurrentParticularPhysical.isOpen_nativeDomain.mem_nhds hz)) ?_ m hb
  let ell := VariableGaugeMean.qLength (2 * CorrectionInitialization.SelectedPrimary.h) z.1.1.2
  have hslow : z.1.1.2 ∈ CorrectionInitialization.SelectedPrimary.standardRegion.carrier := hz.1
  have hell : 0 < ell := VariableGaugeMean.qLength_pos
    CorrectionInitialization.SelectedPrimary.standardRegion.coord_pos
    CorrectionInitialization.SelectedPrimary.standardRegion.coord_lt_one
    (CorrectionInitialization.SelectedPrimary.standardRegion.time_pos _ hslow)
  let g : ℝ → Native := fun r ↦ (((ell * r, z.1.1.2), z.1.2), z.2)
  have hg : Continuous g :=
    (((continuous_const.mul continuous_id).prodMk continuous_const).prodMk
      continuous_const).prodMk continuous_const
  have he : g
      (SelectedWaveRegularityData.radius (SelectedWaveRegularity.particularChart.symm z)) = z := by
    change (((ell * (z.1.1.1 / ell), z.1.1.2), z.1.2), z.2) = z
    rw [show ell * (z.1.1.1 / ell) = z.1.1.1 by field_simp]
  have hmap : MapsTo g
      (Ioo (PrimaryTargetBounds.leftRadius CorrectionInitialization.SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius CorrectionInitialization.SelectedPrimary.nominal))
          nativeStrip.domain := by
    intro r hrr
    apply SelectedCurrentParticularPhysical.nativeStrip_mem (show g r ∈
      SelectedCurrentParticularPhysical.nativeDomain from hz)
    change ell * r / ell ∈ Ioo _ _
    rwa [mul_div_cancel_left₀ _ hell.ne']
  have hcl : g (SelectedWaveRegularityData.radius (SelectedWaveRegularity.particularChart.symm z)) ∈
      closure
        (g '' Ioo (PrimaryTargetBounds.leftRadius CorrectionInitialization.SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius CorrectionInitialization.SelectedPrimary.nominal)) := by
    refine mem_closure_image hg.continuousAt ?_
    rwa [closure_Ioo (PrimaryTargetBounds.radii_ordered
      CorrectionInitialization.SelectedPrimary.nominal).ne]
  rw [he] at hcl
  exact closure_mono hmap.image_subset hcl

end CurrentModes

section PhysicalComposition

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Jets of `Q n ^ (-degree) • F` along the common lift, from jets of `F` of size
`A * Q n ^ gain * S n ^ p`, in powers of a comparable scale `q`. -/
private theorem scaled_common_bound {h a b : ℝ}
    (hh : 0 ≤ h) (hh1 : h ≤ 1 / 2) (ha : 0 < a)
    (Δ m : ℕ) (gain degree A : ℝ) (p : ℕ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 4 ≤ n → ∀ d : ℕ, d ≤ Δ →
      ∀ w : SpaceTime, PhysicalGraphBounds.scaledRadial n w ∈ PhysicalGraphBounds.annulus a b →
      |w.1| ≤ 1 → ∀ q : ℝ, 0 < q → q / 2 ≤ ChartScales.Q n → ChartScales.Q n ≤ 2 * q →
      ∀ F : PhysicalGraphBounds.LiftPoint → E,
      LocalPhysicalCopyBounds.SmoothNear F (PhysicalWaveSum.commonLift h n d w) →
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i F (PhysicalWaveSum.commonLift h n d w)‖ ≤
        A * ChartScales.Q n ^ gain * ChartScales.S n ^ p) →
      ‖iteratedFDeriv ℝ m (fun y ↦ ChartScales.Q n ^ (-degree) •
        F (PhysicalWaveSum.commonLift h n d y)) w‖ ≤
      C * q ^ (gain - degree - (PhysicalGraphBounds.graphLoss m + 1)) := by
  obtain ⟨C, hC, hb⟩ := PhysicalMeanJetBounds.common_stripped_physical_bound_local (E := E)
    (b := b) hh hh1 ha Δ m (gain - degree) p A hA
  refine ⟨C, hC, fun n hn d hd w hann ht q hq hlo hhi F hF hFb ↦ ?_⟩
  let G : PhysicalGraphBounds.LiftPoint → E := fun y ↦ ChartScales.Q n ^ (-degree) • F y
  have hG : LocalPhysicalCopyBounds.SmoothNear G (PhysicalWaveSum.commonLift h n d w) := by
    obtain ⟨U, hU, hxU, hs⟩ := hF
    exact ⟨U, hU, hxU, hs.const_smul _⟩
  refine hb n hn d hd w hann ht q hq hlo hhi G hG fun i hi ↦ ?_
  change ‖iteratedFDeriv ℝ i (fun y ↦ ChartScales.Q n ^ (-degree) • F y) _‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hF.contDiffAt.of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl i)),
    norm_smul (ChartScales.Q n ^ (-degree) : ℝ)
      (iteratedFDeriv ℝ i F (PhysicalWaveSum.commonLift h n d w)),
    Real.norm_of_nonneg (Real.rpow_pos_of_pos (ChartScales.Q_pos n) (-degree)).le,
    Real.rpow_natCast]
  apply (mul_le_mul_of_nonneg_left (hFb i hi)
    (Real.rpow_pos_of_pos (ChartScales.Q_pos n) (-degree)).le).trans_eq
  have he : ChartScales.Q n ^ (-degree) * ChartScales.Q n ^ gain =
      ChartScales.Q n ^ (gain - degree) := by cas using ChartScales.Q_pos n
  rw [← he]
  ring

end PhysicalComposition

section PhysicalRates

open CorrectionStep CorrectionInitialization CorrectionInitialization.SelectedPrimary

variable {B N0 : ℕ} {σ : ℝ}
  {x : CycleState (SelectedInitialization.Index B N0)}

/-- The common gap of every band is at most the window gap. -/
private theorem commonGap_bound (n : ℕ) :
    CurrentPhysicalModeGerms.commonGap n ≤ CommonWindow.gap h := by
  have hn := CommonWindow.native_le_index_add h outgoing.data.h_pos.le n
  unfold CurrentPhysicalModeGerms.commonGap
  omega

/-- A physical jet bound for a current mode from native jet bounds of a field `f`: on the
annulus the mode agrees near `w` with the chart composite `Φ n chart (f l n)`, whose jets the
chart estimate `hb` controls, and off the annulus the mode has a zero germ. -/
private theorem mode_bound_of_native {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (mode : Label B N0 → ℕ → SpaceTime → F) (f : Label B N0 → ℕ → Native → E)
    (Φ : ℕ → PolarCharts.Index → (Native → E) → SpaceTime → F) {m p : ℕ} {A C e e' gain : ℝ}
    (hf : ∀ l n, ContDiffOn ℝ ∞ (f l n) SelectedCurrentParticularPhysical.nativeDomain)
    (hab : ∀ l n, 4 ≤ n → ∀ z ∈ nativeStrip.domain, ∀ i ≤ m,
      ‖iteratedFDeriv ℝ i (f l n) z‖ ≤ A * ChartScales.Q n ^ gain * ChartScales.S n ^ p)
    (hC : 0 ≤ C)
    (hb : ∀ n : ℕ, 4 ≤ n → ∀ w : SpaceTime, PhysicalGraphBounds.scaledRadial n w ∈
      PhysicalGraphBounds.annulus SelectedPolarCoverage.inner SelectedPolarCoverage.outer →
      |w.1| ≤ 1 → ∀ q : ℝ, 0 < q → q / 2 ≤ ChartScales.Q n → ChartScales.Q n ≤ 2 * q →
      ∀ chart g, LocalPhysicalCopyBounds.SmoothNear g
        (CurrentPhysicalChartJets.chartMap SelectedPolarCoverage.inner chart
          (PhysicalWaveSum.commonLift h n (CurrentPhysicalModeGerms.commonGap n) w)) →
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i g (CurrentPhysicalChartJets.chartMap
        SelectedPolarCoverage.inner chart
          (PhysicalWaveSum.commonLift h n (CurrentPhysicalModeGerms.commonGap n) w))‖ ≤
        A * ChartScales.Q n ^ gain * ChartScales.S n ^ p) →
      ‖iteratedFDeriv ℝ m (Φ n chart g) w‖ ≤ C * q ^ e)
    (hgerm : ∀ l n chart w, PhysicalGraphBounds.scaledRadial n w ∈
      PolarCharts.chartDomain SelectedPolarCoverage.inner chart →
      mode l n =ᶠ[𝓝 w] Φ n chart (f l n))
    (hzero : ∀ l, SelectedCurrentWaveSupport.BandAnnulus h
      (PrimaryTargetBounds.leftRadius nominal) (PrimaryTargetBounds.rightRadius nominal) 0 (mode l))
    (he : e = e') :
    ∀ l n, 4 ≤ n → ∀ w ∈ ValidDyadicBandCover.band h n, PhysicalWaveSum.physicalQ h w ≤ 1 →
      ‖iteratedFDeriv ℝ m (mode l n) w‖ ≤ C * PhysicalWaveSum.physicalQ h w ^ e' := by
  subst he
  intro l n hn w hw hq
  have hqpos := PhysicalWaveSum.physicalQ_pos outgoing.data.h_pos outgoing.data.h_lt_half hw.1
  by_cases hr : SelectedCurrentWaveSupport.profileRadius h w ∈
      Icc (PrimaryTargetBounds.leftRadius nominal) (PrimaryTargetBounds.rightRadius nominal)
  · have hann := CurrentModeGeometry.scaledRadial_mem_annulus n hw hr
    let chart := PhysicalWaveSum.chooseChart SelectedPolarCoverage.inner
      (PhysicalGraphBounds.scaledRadial n w)
    have hchart : PhysicalGraphBounds.scaledRadial n w ∈
        PolarCharts.chartDomain SelectedPolarCoverage.inner chart :=
      PhysicalWaveSum.chooseChart_valid SelectedPolarCoverage.inner_pos hann
    have hz := CurrentModeGeometry.point_mem_nativeDomain n SelectedPolarCoverage.inner_pos
      chart hw hchart
    have hzrad := CurrentModeGeometry.point_profileRadius n SelectedPolarCoverage.inner_pos
      chart hw.1 hchart
    rw [((hgerm l n chart w hchart).iteratedFDeriv ℝ m).eq_of_nhds]
    refine hb n hn w hann
      (PhysicalStageBounds.abs_time_le_one outgoing.data.h_pos outgoing.data.h_lt_half hw.1 hq)
      _ hqpos (by linarith [hw.2.2]) (by linarith [hw.2.1]) chart (f l n)
      ⟨_, SelectedCurrentParticularPhysical.isOpen_nativeDomain, hz, hf l n⟩ fun i hi ↦ ?_
    apply native_bound_on_closed (hf l n) i (fun z hz ↦ hab l n hn z hz i hi) hz
    rwa [hzrad]
  · rw [(((hzero l).zero_germ outgoing.data.h_pos outgoing.data.h_lt_half (Nat.zero_le n)
      hw hr).iteratedFDeriv ℝ m).eq_of_nhds]
    simp only [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    exact mul_nonneg hC (Real.rpow_pos_of_pos hqpos _).le

/-- Physical jet bound for a current particular potential mode, with the exponent
`h * (σ + 1) - currentLoss h (2h) m`. The constant is uniform in the label, the band and
the point, and only the cycle invariant is assumed. -/
theorem current_potential_mode_bound (H : SelectedParticularCycleData.Invariant σ x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (j : ℤ) (hj : j ≠ 0) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : Label B N0) (n : ℕ), 4 ≤ n →
      ∀ w ∈ ValidDyadicBandCover.band h n, PhysicalWaveSum.physicalQ h w ≤ 1 →
      ‖iteratedFDeriv ℝ m (SelectedCurrentParticularPhysical.localPotentialMode
        (SelectedCycleParameters.particularState x) l j n) w‖ ≤
      C * PhysicalWaveSum.physicalQ h w ^
        (h * ((1 / 2 + σ) + 1 / 2) - currentLoss h (2 * h) m) := by
  let y := SelectedCycleParameters.particularState x
  have hcar := SelectedParticularCycleData.preservesCarriers H
  have hin := SelectedParticularCycleData.native_inputSupport H
  have hsrc := SelectedParticularCycleData.native_source_class H j hj
  obtain ⟨A, hA, p, hab⟩ :=
    native_modulated_bound (potential_coefficient_class y hcar hin hN j hj hsrc)
    (fun l n z hz ↦ (common_control_or_zero y hin hN l j n hz).imp_right And.left) j m
  simp only [← fun l n ↦ (native_eq_character y hcar l j n).1] at hab
  obtain ⟨M, hM, hm⟩ := CurrentPhysicalChartJets.rotated_composition_jets
    (b := SelectedPolarCoverage.outer) SelectedPolarCoverage.inner_pos m
  obtain ⟨C, hC, hc⟩ := scaled_common_bound (E := ℝ^3) (b := SelectedPolarCoverage.outer)
    outgoing.data.h_pos.le outgoing.data.h_lt_half.le SelectedPolarCoverage.inner_pos
    (CommonWindow.gap h) m (h * ((1 / 2 + σ) + 1 / 2) - 2 * h * m) h (Real.sqrt 3 * M * A) p
    (by positivity)
  refine ⟨C, hC, mode_bound_of_native
    (e := h * ((1 / 2 + σ) + 1 / 2) - 2 * h * m - h - (PhysicalGraphBounds.graphLoss m + 1))
    _ _ (fun n chart g y ↦ ChartScales.Q n ^ (-h) •
      PhysicalCurlCovariance.realVector (CurrentPhysicalChartJets.rotated
        SelectedPolarCoverage.inner chart g
        (PhysicalWaveSum.commonLift h n (CurrentPhysicalModeGerms.commonGap n) y)))
    (fun l n ↦ (SelectedCurrentParticularPhysical.native_smooth_of_invariant H hN
      (l.2,l.1) j hj n).1)
    hab hC (fun n hn w hann ht q hq hlo hhi chart f hf hfb ↦ ?_)
    (fun l n chart w hw ↦ CurrentPhysicalModeGerms.localPotentialMode_germ y l j
      (SelectedParticularStageControls.preserves_frequency hcar l) n
      SelectedPolarCoverage.inner_pos chart hw)
    (fun l ↦ (SelectedCurrentWaveSupport.current_mode_annulus hN y l
      (H.inputSupport (l.2,l.1)) j 0).1) (by unfold currentLoss; ring)⟩
  -- Rotate into the Cartesian frame and compose with the chart and the common lift.
  have hdoma := PhysicalClassBounds.commonLift_mem_cylindricalDomain
    SelectedPolarCoverage.inner_pos h n (CurrentPhysicalModeGerms.commonGap n) w hann
  have hrot := CurrentPhysicalChartJets.rotated_smoothNear SelectedPolarCoverage.inner_pos
    hdoma hf
  let G : PhysicalGraphBounds.LiftPoint → ℝ^3 := CurrentPhysicalChartJets.realVectorCLM ∘
    CurrentPhysicalChartJets.rotated SelectedPolarCoverage.inner chart f
  have hG : LocalPhysicalCopyBounds.SmoothNear G
      (PhysicalWaveSum.commonLift h n (CurrentPhysicalModeGerms.commonGap n) w) := by
    obtain ⟨U, hU, hxU, hs⟩ := hrot
    exact ⟨U, hU, hxU, hs.continuousLinearMap_comp CurrentPhysicalChartJets.realVectorCLM⟩
  refine hc n hn (CurrentPhysicalModeGerms.commonGap n) (commonGap_bound n) w hann ht q hq hlo
    hhi G hG fun i hi ↦ ?_
  change ‖iteratedFDeriv ℝ i (CurrentPhysicalChartJets.realVectorCLM ∘ _) _‖ ≤ _
  rw [CurrentPhysicalChartJets.realVectorCLM.iteratedFDeriv_comp_left
    (hrot.contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl i)) le_rfl]
  apply (CurrentPhysicalChartJets.realVectorCLM.norm_compContinuousMultilinearMap_le _).trans
  simpa only [mul_assoc] using mul_le_mul CurrentPhysicalChartJets.norm_realVectorCLM_le
    (hm chart _ hdoma f hf _ (Q_rpow_mul_S_pow_nonneg hA _ p hn) hfb i hi) (norm_nonneg _)
      (Real.sqrt_nonneg 3)

/-- Physical jet bound for a current particular pressure mode, with the squared velocity
scale `2A` in the loss. -/
theorem current_pressure_mode_bound (H : SelectedParticularCycleData.Invariant σ x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (j : ℤ) (hj : j ≠ 0) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : Label B N0) (n : ℕ), 4 ≤ n →
      ∀ w ∈ ValidDyadicBandCover.band h n, PhysicalWaveSum.physicalQ h w ≤ 1 →
      ‖iteratedFDeriv ℝ m (SelectedCurrentParticularPhysical.localPressureMode
        (SelectedCycleParameters.particularState x) l j n) w‖ ≤
      C * PhysicalWaveSum.physicalQ h w ^
        (h * ((1 / 2 + σ) + 1 / 2) - currentLoss (2 * CoordinateAlgebra.A h) (2 * h) m) := by
  let y := SelectedCycleParameters.particularState x
  have hcar := SelectedParticularCycleData.preservesCarriers H
  have hin := SelectedParticularCycleData.native_inputSupport H
  have hsrc := SelectedParticularCycleData.native_source_class H j hj
  obtain ⟨A, hA, p, hab⟩ := native_pressure_re_bound y hcar hin hN j hj hsrc m
  obtain ⟨M, hM, hm⟩ := CurrentPhysicalChartJets.composition_jets (E := ℝ)
    (b := SelectedPolarCoverage.outer) SelectedPolarCoverage.inner_pos m
  obtain ⟨C, hC, hc⟩ := scaled_common_bound (E := ℝ) (b := SelectedPolarCoverage.outer)
    outgoing.data.h_pos.le outgoing.data.h_lt_half.le SelectedPolarCoverage.inner_pos
    (CommonWindow.gap h) m (h * ((1 / 2 + σ) + 1 / 2) - 2 * h * m)
    (2 * CoordinateAlgebra.A h) (M * A) p (mul_nonneg (zero_le_one.trans hM) hA)
  have hgerm (l : Label B N0) n chart w (hw : PhysicalGraphBounds.scaledRadial n w ∈
      PolarCharts.chartDomain SelectedPolarCoverage.inner chart) :
      SelectedCurrentParticularPhysical.localPressureMode y l j n =ᶠ[𝓝 w]
        fun v ↦ ChartScales.Q n ^ (-(2 * CoordinateAlgebra.A h)) •
          (SelectedCurrentParticularPhysical.nativePressure y l j n
            (CurrentPhysicalChartJets.chartMap SelectedPolarCoverage.inner chart
              (PhysicalWaveSum.commonLift h n (CurrentPhysicalModeGerms.commonGap n) v))).re := by
    filter_upwards [CurrentPhysicalModeGerms.localPressureMode_germ y l j
      (SelectedParticularStageControls.preserves_frequency hcar l) n
      SelectedPolarCoverage.inner_pos chart hw] with z hz
    rw [hz, neg_mul, smul_eq_mul]
    rfl
  refine ⟨C, hC, mode_bound_of_native (e := h * ((1 / 2 + σ) + 1 / 2) - 2 * h * m -
      2 * CoordinateAlgebra.A h - (PhysicalGraphBounds.graphLoss m + 1)) _ (fun l n z ↦
      (SelectedCurrentParticularPhysical.nativePressure y l j n z).re)
    (fun n chart g y ↦ ChartScales.Q n ^ (-(2 * CoordinateAlgebra.A h)) •
      g (CurrentPhysicalChartJets.chartMap SelectedPolarCoverage.inner chart
        (PhysicalWaveSum.commonLift h n (CurrentPhysicalModeGerms.commonGap n) y)))
    (fun l n ↦ (SelectedCurrentParticularPhysical.native_smooth_of_invariant H hN
      (l.2,l.1) j hj n).2)
    hab hC (fun n hn w hann ht q hq hlo hhi chart f hf hfb ↦ ?_) hgerm
    (fun l ↦ (SelectedCurrentWaveSupport.current_mode_annulus hN y l
      (H.inputSupport (l.2,l.1)) j 0).2) (by unfold currentLoss; ring)⟩
  -- Compose with the chart and the common lift.
  apply hc n hn (CurrentPhysicalModeGerms.commonGap n) (commonGap_bound n) w hann ht q hq hlo hhi
    (f ∘ CurrentPhysicalChartJets.chartMap SelectedPolarCoverage.inner chart)
    (CurrentPhysicalChartJets.composition_smoothNear SelectedPolarCoverage.inner_pos hf)
  intro i hi
  simpa only [mul_assoc] using hm chart _
    (PhysicalClassBounds.commonLift_mem_cylindricalDomain SelectedPolarCoverage.inner_pos h n
      (CurrentPhysicalModeGerms.commonGap n) w hann) f hf _ (Q_rpow_mul_S_pow_nonneg hA _ p hn)
        hfb i hi

end PhysicalRates

end NavierStokes.SelectedCurrentParticularBounds
