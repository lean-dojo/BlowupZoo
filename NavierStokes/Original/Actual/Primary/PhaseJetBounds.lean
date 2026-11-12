/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Actual.Primary.Bounds
import NavierStokes.Original.Iteration.Localization.GaussianCoverage
import NavierStokes.Original.Actual.Primary.Coherence

/-!
# Ordinary jets of the selected primary phase

The ordinary derivatives of the primary phase of Lemma 7.1 of the paper are bounded on the
native copy cells of Section 6.3. The angle and axial coordinate enter the phase affinely, so
their values need not be bounded, but every positive jet is bounded by the linear part. The
remaining expression has polynomial slow jets on the same native phase cells used to build the
primary waves.

## Main definitions

* `nativeRemainder`: the nonaffine part of the native phase.
* `localPhase`: the local phase of a copy in band `n`.
* `weightedPhase`: the frequency-weighted phase with the chosen carrier.

## Main results

* `localPhase_decomposition`: the local phase is its linear part plus an offset plus the native
  remainder.
* `localPhase_positive_jets`: every positive jet is bounded by `C * S n ^ p * ε⁻¹`.
* `weightedPhase_positive_jets`, `harmonicPhase_positive_jets`: the frequency-weighted form for
  the chart phase of Section 7.1, uniform over a bounded set of harmonics.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 7.1: every fixed derivative of `nΦ` and of the frames has polynomial bounds in `S∗`.
-/

open NavierStokes.SelectedPrimaryBounds (SignedLabel)

noncomputable section

namespace NavierStokes.SelectedPhaseJetBounds

open Set Function Filter PhaseJetBounds
open CorrectionInitialization
open scoped Topology ContDiff

variable {B N0 : ℕ}

/-- Both signs share the unmodified analytic phase cells. -/
noncomputable def slowDomain : Domain (SignedLabel B N0) PhaseCalculus.Slow where
  scale l := ChartScales.S (BaseChartJets.cellBand l.2)
  carrier l :=
    (PrimaryGeometryAssembly.domain SelectedPrimary.nominal
      (SelectedPrimary.choice B N0).prepared.N).carrier l.2
  isOpen l :=
    (PrimaryGeometryAssembly.domain SelectedPrimary.nominal
      (SelectedPrimary.choice B N0).prepared.N).isOpen l.2
  one_le_scale l :=
    (PrimaryGeometryAssembly.domain SelectedPrimary.nominal
      (SelectedPrimary.choice B N0).prepared.N).one_le_scale l.2

/-- Phase domain on signed labels, in slow variables and time. -/
noncomputable def jetDomain : Domain (SignedLabel B N0) (PhaseCalculus.Slow × ℝ) :=
  slowDomain.slot (fun l ↦ (SelectedPrimary.phases B N0 l.1).V l.2)
    (fun l ↦ (SelectedPrimary.phases B N0 l.1).openV l.2)

/-- A common bound for the phase constants of both signs, at least one. -/
noncomputable def phaseSize (B N0 : ℕ) : ℝ :=
  (SelectedPrimary.phases B N0 0).M + (SelectedPrimary.phases B N0 1).M

/-- `1 ≤ phaseSize`. -/
theorem one_le_phaseSize : 1 ≤ phaseSize B N0 := by
  have h0 := (SelectedPrimary.phases B N0 0).one_le_M
  have h1 := (SelectedPrimary.phases B N0 1).one_le_M
  dsimp [phaseSize]
  linarith

/-- The constant `M` of each sign is at most `phaseSize`. -/
private theorem signSize_le (j : Fin 2) : (SelectedPrimary.phases B N0 j).M ≤ phaseSize B N0 := by
  have h0 := (SelectedPrimary.phases B N0 0).one_le_M
  have h1 := (SelectedPrimary.phases B N0 1).one_le_M
  fin_cases j <;> dsimp [phaseSize] <;> linarith

/-- The phase constants `p`, `pz` and `x0` are bounded by `phaseSize`. -/
theorem phase_constants_bound (l : SignedLabel B N0) :
    |(SelectedPrimary.phases B N0 l.1).phase.p l.2| ≤ phaseSize B N0 ∧
    |(SelectedPrimary.phases B N0 l.1).phase.pz l.2| ≤ phaseSize B N0 ∧
    |(SelectedPrimary.phases B N0 l.1).phase.x0 l.2| ≤ phaseSize B N0 :=
  ⟨((SelectedPrimary.phases B N0 l.1).constants l.2).2.1.trans (signSize_le l.1),
   ((SelectedPrimary.phases B N0 l.1).constants l.2).2.2.1.trans (signSize_le l.1),
   ((SelectedPrimary.phases B N0 l.1).constants l.2).2.2.2.trans (signSize_le l.1)⟩

/-- The nonaffine part of the native phase. -/
noncomputable def nativeRemainder (l : SignedLabel B N0) (z : PhaseCalculus.Slow × ℝ) : ℝ :=
  (SelectedPrimary.phases B N0 l.1).phase.x0 l.2 * z.1.1 -
    z.2 * ((SelectedPrimary.phases B N0 l.1).phase.p l.2 *
        (SelectedPrimary.phases B N0 l.1).phase.F l.2 z.1 +
      (SelectedPrimary.phases B N0 l.1).phase.pz l.2 *
        (SelectedPrimary.phases B N0 l.1).phase.G l.2 z.1)

/-- All orders follow from the constructed F/G jets and bounded
native constants; this contains no phase-jet hypothesis. -/
theorem nativeRemainder_polynomial :
    PolynomialJets (jetDomain (B := B) (N0 := N0)) nativeRemainder := by
  let D := slowDomain (B := B) (N0 := N0)
  let V : SignedLabel B N0 → Set ℝ := fun l ↦ (SelectedPrimary.phases B N0 l.1).V l.2
  have hV : ∀ l, IsOpen (V l) := fun l ↦ (SelectedPrimary.phases B N0 l.1).openV l.2
  have hF : PolynomialJets D (fun l ↦ (SelectedPrimary.phases B N0 l.1).phase.F l.2) :=
    PrimaryGeometryAssembly.polynomial_restrict_reindex (SelectedPrimary.phases B N0 0).baseF
      Prod.snd
      (fun _ ↦ rfl) (fun _ _ hp ↦ hp)
  have hG : PolynomialJets D (fun l ↦ (SelectedPrimary.phases B N0 l.1).phase.G l.2) :=
    PrimaryGeometryAssembly.polynomial_restrict_reindex (SelectedPrimary.phases B N0 0).baseG
      Prod.snd
      (fun _ ↦ rfl) (fun _ _ hp ↦ hp)
  have hp : PolynomialJets (D.slot V hV)
      (fun l _ ↦ (SelectedPrimary.phases B N0 l.1).phase.p l.2) :=
    PolynomialJets.const_uniform _ one_le_phaseSize
      (fun l ↦ by simpa only [Real.norm_eq_abs] using (phase_constants_bound l).1)
  have hpz : PolynomialJets (D.slot V hV)
      (fun l _ ↦ (SelectedPrimary.phases B N0 l.1).phase.pz l.2) :=
    PolynomialJets.const_uniform _ one_le_phaseSize
      (fun l ↦ by simpa only [Real.norm_eq_abs] using (phase_constants_bound l).2.1)
  have hx0 : PolynomialJets (D.slot V hV)
      (fun l _ ↦ (SelectedPrimary.phases B N0 l.1).phase.x0 l.2) :=
    PolynomialJets.const_uniform _ one_le_phaseSize
      (fun l ↦ by simpa only [Real.norm_eq_abs] using (phase_constants_bound l).2.2)
  have hR : PolynomialJets D (fun _ (p : PhaseCalculus.Slow) ↦ p.1) := by
    simpa only [ContinuousLinearMap.coe_fst', add_zero] using
      (PolynomialJets.affine (D := D) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
        (fun _ ↦ 0) (m := 0) (one_le_phaseSize (B := B) (N0 := N0))
        (fun l p hp ↦ by
          simpa only [ContinuousLinearMap.coe_fst', add_zero, pow_zero, mul_one,
            Real.norm_eq_abs] using
            ((SelectedPrimary.phases B N0 l.1).radius l.2 p hp).2.trans (signSize_le l.1)))
  have ht : PolynomialJets (D.slot V hV) (fun _ (z : PhaseCalculus.Slow × ℝ) ↦ z.2) := by
    simpa only [ContinuousLinearMap.coe_snd', add_zero] using
      (PolynomialJets.affine (D := D.slot V hV) (ContinuousLinearMap.snd ℝ PhaseCalculus.Slow ℝ)
        (fun _ ↦ 0) (m := 1) (one_le_phaseSize (B := B) (N0 := N0))
        (fun l z hz ↦ by
          simp only [ContinuousLinearMap.coe_snd', add_zero, Real.norm_eq_abs, pow_one]
          exact
            ((SelectedPrimary.phases B N0 l.1).slot l.2 z.2 hz.2).trans
              (mul_le_mul_of_nonneg_right (signSize_le l.1)
                (zero_le_one.trans (D.one_le_scale l)))))
  exact (hx0.mul (hR.lift_slot V hV)).sub
    (ht.mul ((hp.mul (hF.lift_slot V hV)).add (hpz.mul (hG.lift_slot V hV))))

/-! ## Ordinary pullback jets on the native copy -/

/-- A signed label with a lattice copy. -/
abbrev CopyIndex (B N0 : ℕ) := SignedLabel B N0 × TorusInverse.Frequency

/-- Only the analytic cell and clock core are required.  In
particular, this also allows the larger geometric source window. -/
noncomputable def phaseCell (n : ℕ) (i : CopyIndex B N0) : Set SelectedPrimary.FullPoint :=
  {x | SelectedPrimaryBounds.Near i.1 n ∧
    (SelectedPrimaryBounds.fullCopy i.1 n i.2 x).1 ∈
      (PrimaryGeometryAssembly.domain SelectedPrimary.nominal
        (SelectedPrimary.choice B N0).prepared.N).carrier i.1.2 ∧
    (SelectedPrimaryBounds.fullCopy i.1 n i.2 x).2 ∈ (SelectedPrimary.clockWindow i.1.2).core}

/-- The full copy maps a phase cell into the jet domain. -/
theorem phaseCell_maps {n : ℕ} {i : CopyIndex B N0} {x : SelectedPrimary.FullPoint}
    (hx : x ∈ phaseCell n i) :
    ((SelectedPrimaryBounds.fullCopy i.1 n i.2 x).1,
      (SelectedPrimaryBounds.fullCopy i.1 n i.2 x).2.2) ∈ jetDomain.carrier i.1 := by
  refine ⟨hx.2.1, (SelectedPrimary.phases B N0 i.1.1).interval i.1.2 ?_⟩
  simp only [SelectedPrimary.length_sign i.1.1 i.1.2]
  exact hx.2.2.2

/-- For `1 ≤ n` the slow scale of the full strip is `S n`. -/
private theorem slow_eq_S {n : ℕ} (hn : 1 ≤ n) :
    SelectedPrimaryBounds.fullStrip.slow n = ChartScales.S n := by
  change max 1 (ChartScales.S n) = ChartScales.S n
  exact max_eq_right (PhysicalGraphBounds.S_ge_one hn)

/-- A function with polynomial jets is smooth after composing with the full copy on a phase cell. -/
private theorem polynomial_copy_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : SignedLabel B N0 → PhaseCalculus.Slow × ℝ → E}
    (hf : PolynomialJets jetDomain f) {n : ℕ} {i : CopyIndex B N0}
    {x : SelectedPrimary.FullPoint} (hx : x ∈ phaseCell n i) :
    ContDiffAt ℝ ∞ (fun y ↦ f i.1 ((SelectedPrimaryBounds.fullCopy i.1 n i.2 y).1,
      (SelectedPrimaryBounds.fullCopy i.1 n i.2 y).2.2)) x := by
  have hm := phaseCell_maps hx
  rw [SelectedPrimaryBounds.slotCopy_affine] at hm
  have hh := ((hf.smooth i.1).contDiffAt (jetDomain.isOpen i.1 |>.mem_nhds hm)).comp x
    (((SelectedPrimaryBounds.slotLinear i.1 n).contDiff.add
      (contDiff_const (c := SelectedPrimaryBounds.slotOfNative
        (SelectedPrimaryBounds.copyPoint i.1 n i.2 0)))).contDiffAt)
  simpa only [← SelectedPrimaryBounds.slotCopy_affine, Function.comp_def] using hh

/-- The estimate uses only the slow scale S, with no inverse distance to
the boundary hidden in the bound. -/
private theorem polynomial_copy_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : SignedLabel B N0 → PhaseCalculus.Slow × ℝ → E}
    (hf : PolynomialJets jetDomain f) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ p : ℕ, ∀ n (i : CopyIndex B N0) x,
      x ∈ phaseCell n i → ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (fun y ↦ f i.1
        ((SelectedPrimaryBounds.fullCopy i.1 n i.2 y).1,
          (SelectedPrimaryBounds.fullCopy i.1 n i.2 y).2.2)) x‖ ≤ C * ChartScales.S n ^ p := by
  obtain ⟨C, hC, p, hb⟩ := hf.bound m
  have hcost := SelectedPrimaryBounds.copyCost_one
  refine ⟨C * 25 ^ p * SelectedPrimaryBounds.copyCost ^ m, ?_, p + m, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by norm_num))) (one_le_pow₀ hcost)
  intro n i x hx j hj
  have hS := PhysicalGraphBounds.S_ge_one hx.1.1
  have hm := phaseCell_maps hx
  have hscale : jetDomain.scale i.1 ≤ 25 * ChartScales.S n :=
    SelectedSignedGeometry.S_window_le hx.1.1 (SelectedPrimaryBounds.near_distance hx.1).2
  have hlin0 : ‖SelectedPrimaryBounds.slotLinear i.1 n‖ ≤
      SelectedPrimaryBounds.copyCost * ChartScales.S n := by
    simpa only [slow_eq_S hx.1.1] using SelectedPrimaryBounds.slotLinear_bound hx.1
  have hlin : ‖SelectedPrimaryBounds.slotLinear i.1 n‖ ^ j ≤
      SelectedPrimaryBounds.copyCost ^ m * ChartScales.S n ^ m := by
    calc
      _ ≤ (SelectedPrimaryBounds.copyCost * ChartScales.S n) ^ m :=
        (pow_le_pow_left₀ (norm_nonneg _) hlin0 j).trans
          (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hcost hS) hj)
      _ = _ := mul_pow _ _ _
  have hu := norm_jet_comp_affine (jetDomain.isOpen i.1) (hf.smooth i.1)
    (SelectedPrimaryBounds.slotLinear i.1 n)
    (SelectedPrimaryBounds.slotOfNative (SelectedPrimaryBounds.copyPoint i.1 n i.2 0))
    (by simpa only [← SelectedPrimaryBounds.slotCopy_affine] using hm) j
  simp only [← SelectedPrimaryBounds.slotCopy_affine] at hu
  calc
    _ ≤ ‖iteratedFDeriv ℝ j (f i.1)
        ((SelectedPrimaryBounds.fullCopy i.1 n i.2 x).1,
          (SelectedPrimaryBounds.fullCopy i.1 n i.2 x).2.2)‖ *
        ‖SelectedPrimaryBounds.slotLinear i.1 n‖ ^ j := hu
    _ ≤ (C * (25 * ChartScales.S n) ^ p) *
        (SelectedPrimaryBounds.copyCost ^ m * ChartScales.S n ^ m) := by
      have hfb := (hb i.1 j hj _ hm).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans (jetDomain.one_le_scale i.1)) hscale p)
        (zero_le_one.trans hC))
      exact mul_le_mul hfb hlin (pow_nonneg (norm_nonneg _) _) ((norm_nonneg _).trans hfb)
    _ = _ := by rw [mul_pow, pow_add]; ring

/-- The axial coordinate on the native slow/clock product. -/
noncomputable def nativeZ : (PhaseCalculus.Slow × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
      (ContinuousLinearMap.fst ℝ PhaseCalculus.Slow ℝ))

/-- `‖nativeZ‖ ≤ 1`. -/
private theorem nativeZ_norm : ‖nativeZ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa [nativeZ] using (norm_fst_le x.1.2).trans ((norm_snd_le x.1).trans (norm_fst_le x))

/-- Linear part of the local phase of label `l` in band `n`. -/
noncomputable def phaseLinear (l : SignedLabel B N0) (n : ℕ) :
    SelectedPrimary.FullPoint →L[ℝ] ℝ :=
  (SelectedPrimary.phases B N0 l.1).phase.p l.2 •
      (ContinuousLinearMap.snd ℝ LocalSignedRequest.Point ℝ) +
    ((SelectedPrimary.phases B N0 l.1).phase.pz l.2 /
      ChartScales.epsilon SelectedPrimary.h (BaseChartJets.cellBand l.2)) •
      (nativeZ.comp (SelectedPrimaryBounds.slotLinear l n))

/-- Constant part of the local phase of copy `i` in band `n`. -/
noncomputable def phaseOffset (n : ℕ) (i : CopyIndex B N0) : ℝ :=
  ((SelectedPrimary.phases B N0 i.1.1).phase.pz i.1.2 /
      ChartScales.epsilon SelectedPrimary.h (BaseChartJets.cellBand i.1.2)) *
    nativeZ (SelectedPrimaryBounds.slotOfNative (SelectedPrimaryBounds.copyPoint i.1 n i.2 0))

/-- Local phase of copy `i` in band `n`. -/
noncomputable def localPhase (n : ℕ) (i : CopyIndex B N0) (x : SelectedPrimary.FullPoint) : ℝ :=
  PhaseCalculus.phase (ChartScales.epsilon SelectedPrimary.h (BaseChartJets.cellBand i.1.2))
    ((SelectedPrimary.phases B N0 i.1.1).phase.p i.1.2)
    ((SelectedPrimary.phases B N0 i.1.1).phase.pz i.1.2)
    ((SelectedPrimary.phases B N0 i.1.1).phase.x0 i.1.2)
    ((SelectedPrimary.phases B N0 i.1.1).phase.F i.1.2)
    ((SelectedPrimary.phases B N0 i.1.1).phase.G i.1.2)
    ((SelectedPrimaryBounds.fullCopy i.1 n i.2 x).1,
      (x.2, (SelectedPrimaryBounds.fullCopy i.1 n i.2 x).2.2))

/-- The local phase is linear part plus offset plus the native remainder. -/
theorem localPhase_decomposition (n : ℕ) (i : CopyIndex B N0) (x : SelectedPrimary.FullPoint) :
    localPhase n i x = phaseLinear i.1 n x + phaseOffset n i +
      nativeRemainder i.1 ((SelectedPrimaryBounds.fullCopy i.1 n i.2 x).1,
        (SelectedPrimaryBounds.fullCopy i.1 n i.2 x).2.2) := by
  have hz := congrArg nativeZ (SelectedPrimaryBounds.slotCopy_affine i.1 n i.2 x)
  rw [map_add] at hz
  change (SelectedPrimaryBounds.fullCopy i.1 n i.2 x).1.2.1 =
    nativeZ (SelectedPrimaryBounds.slotLinear i.1 n x) +
      nativeZ (SelectedPrimaryBounds.slotOfNative (SelectedPrimaryBounds.copyPoint i.1 n i.2 0))
        at hz
  simp only [localPhase, PhaseCalculus.phase, nativeRemainder, phaseLinear, phaseOffset,
    _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply, smul_eq_mul]
  rw [hz]
  ring

/-- The local phase is smooth on a phase cell. -/
private theorem localPhase_smooth {n : ℕ} {i : CopyIndex B N0} {x : SelectedPrimary.FullPoint}
    (hx : x ∈ phaseCell n i) : ContDiffAt ℝ ∞ (localPhase n i) x := by
  have he : localPhase n i = fun y ↦ phaseLinear i.1 n y + phaseOffset n i +
      nativeRemainder i.1 ((SelectedPrimaryBounds.fullCopy i.1 n i.2 y).1,
        (SelectedPrimaryBounds.fullCopy i.1 n i.2 y).2.2) := funext (localPhase_decomposition n i)
  rw [he]
  exact (((phaseLinear i.1 n).contDiff.contDiffAt).add contDiffAt_const).add
    (polynomial_copy_smooth nativeRemainder_polynomial hx)

/-- `1 ≤ ε⁻¹`. -/
private theorem one_le_inverse_epsilon (n : ℕ) :
    1 ≤ (ChartScales.epsilon SelectedPrimary.h n)⁻¹ := by
  have he := ChartScales.epsilon_pos SelectedPrimary.h n
  have hle := ChartScales.epsilon_le_one SelectedPrimary.h SelectedPrimary.outgoing.data.h_pos.le n
  simpa only [one_div] using (one_le_div he).mpr hle

/-- Norm bound on the linear part for nearby bands. -/
private theorem phaseLinear_bound {l : SignedLabel B N0} {n : ℕ}
    (hn : SelectedPrimaryBounds.Near l n) :
    ‖phaseLinear l n‖ ≤
      (2 * phaseSize B N0 * SelectedPrimaryBounds.copyCost) * ChartScales.S n *
        (ChartScales.epsilon SelectedPrimary.h (BaseChartJets.cellBand l.2))⁻¹ := by
  have hM := one_le_phaseSize (B := B) (N0 := N0)
  have hM0 := zero_le_one.trans hM
  have hK := SelectedPrimaryBounds.copyCost_one
  have hS := PhysicalGraphBounds.S_ge_one hn.1
  have he := ChartScales.epsilon_pos SelectedPrimary.h (BaseChartJets.cellBand l.2)
  have hei := one_le_inverse_epsilon (BaseChartJets.cellBand l.2)
  have hangle : ‖ContinuousLinearMap.snd ℝ LocalSignedRequest.Point ℝ‖ ≤ 1 := by norm_num
  have hz : ‖nativeZ.comp (SelectedPrimaryBounds.slotLinear l n)‖ ≤
      SelectedPrimaryBounds.copyCost * ChartScales.S n := by
    calc
      _ ≤ ‖nativeZ‖ * ‖SelectedPrimaryBounds.slotLinear l n‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (SelectedPrimaryBounds.copyCost * ChartScales.S n) := by
        gcongr
        · exact nativeZ_norm
        · simpa only [slow_eq_S hn.1] using SelectedPrimaryBounds.slotLinear_bound hn
      _ = _ := one_mul _
  have hd : |(SelectedPrimary.phases B N0 l.1).phase.pz l.2 /
      ChartScales.epsilon SelectedPrimary.h (BaseChartJets.cellBand l.2)| ≤
      phaseSize B N0 * (ChartScales.epsilon SelectedPrimary.h (BaseChartJets.cellBand l.2))⁻¹ := by
    rw [abs_div, abs_of_pos he, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (phase_constants_bound l).2.1 (inv_nonneg.mpr he.le)
  have hprod : 1 ≤ SelectedPrimaryBounds.copyCost * ChartScales.S n *
      (ChartScales.epsilon SelectedPrimary.h (BaseChartJets.cellBand l.2))⁻¹ :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK hS) hei
  calc
    _ ≤ ‖(SelectedPrimary.phases B N0 l.1).phase.p l.2 •
        ContinuousLinearMap.snd ℝ LocalSignedRequest.Point ℝ‖ +
      ‖((SelectedPrimary.phases B N0 l.1).phase.pz l.2 /
        ChartScales.epsilon SelectedPrimary.h (BaseChartJets.cellBand l.2)) •
        (nativeZ.comp (SelectedPrimaryBounds.slotLinear l n))‖ := norm_add_le _ _
    _ ≤ phaseSize B N0 * 1 +
        (phaseSize B N0 * (ChartScales.epsilon SelectedPrimary.h (BaseChartJets.cellBand l.2))⁻¹) *
          (SelectedPrimaryBounds.copyCost * ChartScales.S n) := by
      apply add_le_add
      · exact (norm_smul_le _ _).trans
          (mul_le_mul (by simpa only [Real.norm_eq_abs] using (phase_constants_bound l).1)
            hangle (norm_nonneg _) hM0)
      · exact (norm_smul_le _ _).trans
          (mul_le_mul (by simpa only [Real.norm_eq_abs] using hd) hz
            (norm_nonneg _) (mul_nonneg hM0 (inv_nonneg.mpr he.le)))
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hprod hM0]

/-- Every positive jet of the local phase up to order `m` is bounded by `C * S n ^ p * ε⁻¹`. -/
private theorem localPhase_positive_jets (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ p : ℕ, ∀ n (i : CopyIndex B N0) x,
      x ∈ phaseCell n i → ∀ j, 1 ≤ j → j ≤ m →
      ‖iteratedFDeriv ℝ j (localPhase n i) x‖ ≤ C * ChartScales.S n ^ p *
        (ChartScales.epsilon SelectedPrimary.h (BaseChartJets.cellBand i.1.2))⁻¹ := by
  obtain ⟨C, hC, p, hb⟩ := polynomial_copy_bound
    (nativeRemainder_polynomial (B := B) (N0 := N0)) m
  let A := 2 * phaseSize B N0 * SelectedPrimaryBounds.copyCost
  have hM := one_le_phaseSize (B := B) (N0 := N0)
  have hK := SelectedPrimaryBounds.copyCost_one
  have hA : 1 ≤ A :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hM) hK
  refine ⟨A + C, by linarith, p + 1, ?_⟩
  intro n i x hx j hj hjm
  have hS := PhysicalGraphBounds.S_ge_one hx.1.1
  have hei := one_le_inverse_epsilon (BaseChartJets.cellBand i.1.2)
  have hs0 : ChartScales.S n ^ p ≤ ChartScales.S n ^ (p + 1) :=
    pow_le_pow_right₀ hS (Nat.le_add_right _ _)
  have hs1 : ChartScales.S n ≤ ChartScales.S n ^ (p + 1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hS (by omega : 1 ≤ p + 1)
  have ha :=
    PhysicalGraphBounds.positive_jet_affine_bound (phaseLinear i.1 n) (phaseOffset n i) x hj
  have hr := polynomial_copy_smooth nativeRemainder_polynomial hx
  have he : localPhase n i = fun y ↦ phaseLinear i.1 n y + phaseOffset n i +
      nativeRemainder i.1 ((SelectedPrimaryBounds.fullCopy i.1 n i.2 y).1,
        (SelectedPrimaryBounds.fullCopy i.1 n i.2 y).2.2) := funext (localPhase_decomposition n i)
  rw [he, fun_iteratedFDeriv_add_apply
    ((((phaseLinear i.1 n).contDiff.contDiffAt).add contDiffAt_const).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl j))
    (hr.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl j))]
  calc
    _ ≤ ‖iteratedFDeriv ℝ j (fun y ↦ phaseLinear i.1 n y + phaseOffset n i) x‖ +
        ‖iteratedFDeriv ℝ j (fun y ↦ nativeRemainder i.1
          ((SelectedPrimaryBounds.fullCopy i.1 n i.2 y).1,
            (SelectedPrimaryBounds.fullCopy i.1 n i.2 y).2.2)) x‖ := norm_add_le _ _
    _ ≤ A * ChartScales.S n *
          (ChartScales.epsilon SelectedPrimary.h (BaseChartJets.cellBand i.1.2))⁻¹ +
        C * ChartScales.S n ^ p :=
      add_le_add (ha.trans (phaseLinear_bound hx.1)) (hb n i x hx j hjm)
    _ ≤ A * ChartScales.S n ^ (p + 1) *
          (ChartScales.epsilon SelectedPrimary.h (BaseChartJets.cellBand i.1.2))⁻¹ +
        C * ChartScales.S n ^ (p + 1) *
          (ChartScales.epsilon SelectedPrimary.h (BaseChartJets.cellBand i.1.2))⁻¹ := by
      apply add_le_add
      · gcongr
      · exact (mul_le_mul_of_nonneg_left hs0 (zero_le_one.trans hC)).trans
          (le_mul_of_one_le_right (by positivity) hei)
    _ = _ := by ring

/-- The full frequency-weighted phase, with the chosen carrier. -/
noncomputable def weightedPhase (l : SignedLabel B N0) (n : ℕ)
    (x : SelectedPrimary.FullPoint) : ℝ :=
  (SelectedPrimary.chartCoefficients l.1 l.2).frequency n *
    (SelectedPrimary.chartCoefficients l.1 l.2).phase n x

/-- Near a phase-cell point, the weighted phase is the carrier times the local phase. -/
theorem weightedPhase_germ {n : ℕ} {i : CopyIndex B N0} {x : SelectedPrimary.FullPoint}
    (hx : x ∈ phaseCell n i) :
    weightedPhase i.1 n =ᶠ[𝓝 x] fun y ↦
      (ChartScales.carrier SelectedPrimary.h (BaseChartJets.cellBand i.1.2) : ℝ) *
        localPhase n i y := by
  have hcore : (SelectedPhaseDefect.nativeCopy i.1.1 i.1.2 n i.2 x).2 ∈
      (SelectedSignedGeometry.clockWindow SelectedPrimary.slots
          (BaseChartJets.cellBand i.1.2)).core := by
    simp only [← SelectedPrimaryBounds.clock_eq i.1]
    exact hx.2.2
  have he := SelectedPhaseDefect.chart_phase_germ i.1.1 i.1.2 n
    (CommonWindow.index_le hx.1.2) i.2 hcore
  have hk := (SelectedPrimary.chartCoefficients_frequency_pos i.1.1 i.1.2 n).ne'
  filter_upwards [he] with y hy
  unfold weightedPhase
  rw [hy]
  change (ChartScales.carrier SelectedPrimary.h n : ℝ) *
    ((ChartScales.carrier SelectedPrimary.h (BaseChartJets.cellBand i.1.2) : ℝ) /
      (ChartScales.carrier SelectedPrimary.h n : ℝ) * localPhase n i y) = _
  change (ChartScales.carrier SelectedPrimary.h n : ℝ) ≠ 0 at hk
  field_simp [hk]

/-- One fixed loss `Q^(-2h)` controls every positive ordinary phase
derivative. Only the constant and the slow power depend on its order. -/
theorem weightedPhase_positive_jets (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ p : ℕ, ∀ n (i : CopyIndex B N0) x,
      x ∈ phaseCell n i → ∀ j, 1 ≤ j → j ≤ m →
      ‖iteratedFDeriv ℝ j (weightedPhase i.1 n) x‖ ≤
        C * ChartScales.S n ^ p * ChartScales.Q n ^ (-(2 * SelectedPrimary.h)) := by
  have inverse_sq_eq_rpow (n : ℕ) :
      (ChartScales.epsilon SelectedPrimary.h n)⁻¹ ^ 2 =
        ChartScales.epsilon SelectedPrimary.h n ^ (-2 : ℝ) := by norm_num
  have carrier_le_inverse_epsilon (n : ℕ) :
      (ChartScales.carrier SelectedPrimary.h n : ℝ) ≤
        2 * (ChartScales.epsilon SelectedPrimary.h n)⁻¹ := by
    have he := ChartScales.epsilon_pos SelectedPrimary.h n
    have he1 :=
      ChartScales.epsilon_le_one SelectedPrimary.h SelectedPrimary.outgoing.data.h_pos.le n
    have hupper := (Scaling.carrier_frequency_sqrt_bounds he).2
    change (ChartScales.carrier SelectedPrimary.h n : ℝ) *
      Real.sqrt (ChartScales.epsilon SelectedPrimary.h n) ≤
        1 + Real.sqrt (ChartScales.epsilon SelectedPrimary.h n) at hupper
    have hmul : (ChartScales.carrier SelectedPrimary.h n : ℝ) *
        ChartScales.epsilon SelectedPrimary.h n ≤ 2 :=
      (mul_le_mul_of_nonneg_left (Real.le_sqrt_self_iff.mpr he1) (Nat.cast_nonneg _)).trans
        (by linarith [Real.sqrt_le_one.mpr he1])
    simpa only [div_eq_mul_inv] using (le_div_iff₀ he).mpr hmul
  have inverse_epsilon_sq_window {l : SignedLabel B N0} {n : ℕ}
      (hn : SelectedPrimaryBounds.Near l n) :
      (ChartScales.epsilon SelectedPrimary.h (BaseChartJets.cellBand l.2))⁻¹ ^ 2 ≤
        SelectedSignedGeometry.powerBound (2 * SelectedPrimary.h) *
          (ChartScales.epsilon SelectedPrimary.h n)⁻¹ ^ 2 := by
    rw [inverse_sq_eq_rpow, inverse_sq_eq_rpow]
    convert! SelectedPrimaryBounds.epsilon_power_window
      (SelectedPrimaryBounds.near_distance hn).1 (SelectedPrimaryBounds.near_distance hn).2 (-2)
        using 2
    ring_nf
  have inverse_epsilon_sq (n : ℕ) :
      (ChartScales.epsilon SelectedPrimary.h n)⁻¹ ^ 2 =
        ChartScales.Q n ^ (-(2 * SelectedPrimary.h)) := by
    rw [inverse_sq_eq_rpow, ChartScales.epsilon, ← Real.rpow_mul (ChartScales.Q_pos n).le]
    congr 1
    ring
  obtain ⟨C, hC, p, hb⟩ := localPhase_positive_jets (B := B) (N0 := N0) m
  let W := SelectedSignedGeometry.powerBound (2 * SelectedPrimary.h)
  have hW : 1 ≤ W := SelectedSignedGeometry.powerBound_one _
  refine ⟨2 * C * W, one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hC) hW, p, ?_⟩
  intro n i x hx j hj hjm
  rw [((weightedPhase_germ hx).iteratedFDeriv ℝ j).eq_of_nhds]
  have hd :
      ‖iteratedFDeriv ℝ j (fun y ↦
        (ChartScales.carrier SelectedPrimary.h (BaseChartJets.cellBand i.1.2) : ℝ) *
          localPhase n i y) x‖ ≤
      (ChartScales.carrier SelectedPrimary.h (BaseChartJets.cellBand i.1.2) : ℝ) *
        ‖iteratedFDeriv ℝ j (localPhase n i) x‖ := by
    change ‖iteratedFDeriv ℝ j
      ((ChartScales.carrier SelectedPrimary.h (BaseChartJets.cellBand i.1.2) : ℝ) •
        localPhase n i) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply ((localPhase_smooth hx).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl j))]
    have hk0 : 0 ≤ (ChartScales.carrier SelectedPrimary.h (BaseChartJets.cellBand i.1.2) : ℝ) :=
      Nat.cast_nonneg _
    simpa only [Real.norm_eq_abs, abs_of_nonneg hk0] using
      norm_smul_le (ChartScales.carrier SelectedPrimary.h (BaseChartJets.cellBand i.1.2) : ℝ)
        (iteratedFDeriv ℝ j (localPhase n i) x)
  have hS := PhysicalGraphBounds.S_ge_one hx.1.1
  calc
    _ ≤ (ChartScales.carrier SelectedPrimary.h (BaseChartJets.cellBand i.1.2) : ℝ) *
        ‖iteratedFDeriv ℝ j (localPhase n i) x‖ := hd
    _ ≤ (2 * (ChartScales.epsilon SelectedPrimary.h (BaseChartJets.cellBand i.1.2))⁻¹) *
        (C * ChartScales.S n ^ p *
          (ChartScales.epsilon SelectedPrimary.h (BaseChartJets.cellBand i.1.2))⁻¹) := by
      exact mul_le_mul (carrier_le_inverse_epsilon _) (hb n i x hx j hj hjm)
        (norm_nonneg _) (mul_nonneg (by norm_num)
          (inv_nonneg.mpr (ChartScales.epsilon_pos _ _).le))
    _ = (2 * C * ChartScales.S n ^ p) *
        (ChartScales.epsilon SelectedPrimary.h (BaseChartJets.cellBand i.1.2))⁻¹ ^ 2 := by ring
    _ ≤ (2 * C * ChartScales.S n ^ p) *
        (W * (ChartScales.epsilon SelectedPrimary.h n)⁻¹ ^ 2) :=
      mul_le_mul_of_nonneg_left (inverse_epsilon_sq_window hx.1) (by positivity)
    _ = _ := by rw [inverse_epsilon_sq]; ring

/-- The weighted phase is smooth on the full strip. -/
theorem weightedPhase_contDiffOn (l : SignedLabel B N0) (n : ℕ) :
    ContDiffOn ℝ ∞ (weightedPhase l n) SelectedPrimaryBounds.fullStrip.domain :=
  contDiffOn_const.mul
    (SelectedPrimaryCoherence.piece_phase_smooth SelectedPrimaryBounds.region l.1 l.2 n)

/-- The full phase is the zero-angle section plus the fixed
integer angular frequency. -/
theorem weightedPhase_eq_section (l : SignedLabel B N0) (n : ℕ) (x : SelectedPrimary.FullPoint) :
    weightedPhase l n x =
      (SelectedPrimary.chartCoefficients l.1 l.2).frequency n *
        SelectedPrimaryBounds.phase l n x.1 +
          (SelectedPrimaryBounds.angularFrequency l n : ℝ) * x.2 := by
  unfold weightedPhase SelectedPrimaryBounds.phase
  rw [SelectedPrimary.chartCoefficients_phase, SelectedPrimary.chartCoefficients_phase]
  simp only [SelectedPrimary.absolutePhase, mul_zero, zero_add,
    SelectedPrimaryBounds.angularFrequency]
  ring

/-- A bounded set of harmonic multiples changes only the constant.
The power of Q is independent of both harmonic and derivative order. -/
theorem harmonicPhase_positive_jets (H : ℝ) (hH : 1 ≤ H) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ p : ℕ, ∀ a : ℝ, |a| ≤ H →
      ∀ n (i : CopyIndex B N0) x, x ∈ phaseCell n i → ∀ j, 1 ≤ j → j ≤ m →
      ‖iteratedFDeriv ℝ j (fun y ↦ a * weightedPhase i.1 n y) x‖ ≤
        C * ChartScales.S n ^ p * ChartScales.Q n ^ (-(2 * SelectedPrimary.h)) := by
  have weightedPhase_smooth {n : ℕ} {i : CopyIndex B N0} {x : SelectedPrimary.FullPoint}
      (hx : x ∈ phaseCell n i) : ContDiffAt ℝ ∞ (weightedPhase i.1 n) x :=
    (contDiffAt_const.mul (localPhase_smooth hx)).congr_of_eventuallyEq (weightedPhase_germ hx)
  obtain ⟨C, hC, p, hb⟩ := weightedPhase_positive_jets (B := B) (N0 := N0) m
  refine ⟨H * C, one_le_mul_of_one_le_of_one_le hH hC, p, ?_⟩
  intro a ha n i x hx j hj hjm
  have hn : ‖a‖ ≤ H := by simpa only [Real.norm_eq_abs] using ha
  change ‖iteratedFDeriv ℝ j (fun y ↦ a • weightedPhase i.1 n y) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' ((weightedPhase_smooth hx).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl j))]
  calc
    _ ≤ ‖a‖ * ‖iteratedFDeriv ℝ j (weightedPhase i.1 n) x‖ := norm_smul_le _ _
    _ ≤ H * (C * ChartScales.S n ^ p * ChartScales.Q n ^ (-(2 * SelectedPrimary.h))) :=
      mul_le_mul hn (hb n i x hx j hj hjm) (norm_nonneg _) (zero_le_one.trans hH)
    _ = _ := by ring

end NavierStokes.SelectedPhaseJetBounds
