/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Evolution.MemberRuns
import BoussinesqBlowup.Original.Layer.Propagator
import BoussinesqBlowup.Original.StageStep.Landing.Selection
import BoussinesqBlowup.Original.StageStep.StepRecords.Suppliers
import BoussinesqBlowup.Original.StageStep.NextStage.ChildLayer
import BoussinesqBlowup.Original.StageStep.NextStage.LeverBudget
import BoussinesqBlowup.Original.StageStep.NextStage.StageFamily
import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Order.Monotone.Union

public import BoussinesqBlowup.Original.StageStep.NextStage.Statement.Landing
public import BoussinesqBlowup.Original.StageStep.Landing.PreCrossing

/-!
# Theorem H

Theorem H, one stage of the staircase (`theoremH`). On the free window of the selected run the
child's feed coefficient lies in `(0, 1.32]`, its growth and `whatD` stay positive, and after the
ramp `whatD ≥ 0.619 growth`; with the selection, the landing in the window and the state at the
next stage this proves the theorem. The dressing of the runs, the selection of the hump length and
the landing `theoremH_landing_in_W` are in `BoussinesqBlowup.StageStep.NextStage.Statement.Landing`.

## How it works

One stage is a shooting argument in the hump length `D` of the control. `lemmaH0` builds a stage
run for every `D ∈ [0.2, 1.60]` and shows that the landing function `TowerData.landingFn`, the
child's `whatD` at the end of the run, is continuous in `D`. The windows give its signs: it is
positive for `D ∈ [0.2, 1.47)` (`landing_positive_below`) and changes sign in `[1.47, 1.60]`
(`hii_of_W`). So it has a first zero, which `theoremH_select` takes as the hump length, and the
child of that run parks. The rest of the proof checks that the selected run lands in the windows
(`theoremH_landing_in_W`) and leaves the tower in the state of the next stage
(`theoremH_state_next`), with the bounds the next application of Theorem H needs.

## The step: the stage step

The seventh step of the construction runs one stage: from a tower in the state at stage `k` it
builds a tower in the state at stage `k + 1`, whose newest layer has grown on the free window and
then parked. This is Theorem H.

### Main results of the step

* `BoussinesqBlowup.Tower.theoremH`: Theorem H. From a tower in the state at stage `k`, the
  analytic rows, the thresholds, a new `β` with its escalation condition and the windows, it builds
  the family of stage runs, proves the landing function continuous, and selects the first hump
  length `D ∈ [1.47, 1.60]` at which the child parks. The landed run is in the state at stage
  `k + 1` with `Λ_{k+1} ≥ 0.634 rho k ^ (1/2)`, a frequency above `NStar βnext` and every record the
  next stage needs.
* `BoussinesqBlowup.Tower.lemmaH0` and `BoussinesqBlowup.Tower.landing_continuous`: there is a
  stage run for every hump length in `[0.2, 1.60]`, and the landing function of the family is
  continuous there.
* `BoussinesqBlowup.Tower.theoremH_select`: a continuous landing function that is positive below
  `1.47` and changes sign in `[1.47, 1.60]` has a least zero there and is positive below it.
* `BoussinesqBlowup.Tower.window_gain_lower`: on the free window the child gains
  `log growth ≥ 0.634 rho k ^ (1/2)` by the start of its manoeuvre.
* `BoussinesqBlowup.Tower.hii_of_W` and `BoussinesqBlowup.Tower.dressed_run_is_flatManoeuvre`: the
  dressed prefix of a stage is a flat manoeuvre of the reduced system, and the windows make the
  landing function change sign on `[1.47, 1.60]`.
* `BoussinesqBlowup.Tower.theoremH_bootstrap` and `BoussinesqBlowup.Tower.stepFacts_suppliers`:
  the records of a stage hold on the whole stage, by a bootstrap over its interval, and every
  partial run supplies the step facts of the local step with constants uniform in the era length.

### Place in the proof

The step uses the tower data (`BoussinesqBlowup/TowerData/`), the tower estimates
(`BoussinesqBlowup/TowerEstimates/`), the evolution (`BoussinesqBlowup/Evolution/`), the layers
(`BoussinesqBlowup/Layer/`), the reduced system (`BoussinesqBlowup/ReducedSystem/`) and the
background `BoussinesqBlowup.Fan`. The tower applies Theorem H once per stage.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace BoussinesqBlowup
namespace Tower
open Layer

/-- `e^(-1e-6) ≥ 0.99` and `e^0.123 ≤ 1.131`. -/
private theorem theoremH_aux_win_aux_exp : (0.99 : ℝ) ≤ Real.exp (-(1e-6 : ℝ)) ∧
    Real.exp (0.123 : ℝ) ≤ 1.131 := by
  cega

/-- The child's feed coefficient on the free window lies in `(0, 1.32]`. -/
private theorem theoremH_aux_win_aux_coef (num Ag ξ0 nrm Af A4 : ℝ)
    (hG1 : Ag * ξ0 - nrm * (3.8e-9 * Af) ≤ num) (hG2 : num ≤ Ag * ξ0 + nrm * (3.8e-9 * Af))
    (hA4lo : Af * (1 - 3.8e-9) ≤ A4) (hAf : 0 < Af)
    (hAg_lo : 0.99 * Af ≤ Ag) (hAg_hi : Ag ≤ 1.131 * Af)
    (hξ0lo : 0.993 ≤ ξ0) (hn_lo : ξ0 ≤ nrm) (hn_hi : nrm ≤ 1.415) :
    0 < num / (nrm ^ 2 * A4) ∧ num / (nrm ^ 2 * A4) ≤ 1.32 := by
  have hξ0 : 0 < ξ0 := by linarith
  have hnrm : 0 < nrm := by linarith
  have hA4pos : 0 < A4 := lt_of_lt_of_le (by nlinarith) hA4lo
  have hden : 0 < nrm ^ 2 * A4 := by positivity
  have hnum_pos : 0 < num := by nlinarith
  refine ⟨div_pos hnum_pos hden, ?_⟩
  rw [div_le_iff₀ hden]
  have h2 : Ag * ξ0 ≤ 1.131 * Af * nrm := mul_le_mul hAg_hi hn_lo hξ0.le (by positivity)
  have hAf4 : Af ≤ A4 / (1 - 3.8e-9) := by rw [le_div_iff₀ (by norm_num)]; exact hA4lo
  calc num ≤ Ag * ξ0 + nrm * (3.8e-9 * Af) := hG2
    _ ≤ 1.131 * Af * nrm + nrm * (3.8e-9 * Af) := by linarith
    _ = (1.131 + 3.8e-9) * Af * nrm := by ring
    _ ≤ (1.131 + 3.8e-9) * Af * nrm * (nrm / 0.993) :=
        le_mul_of_one_le_right (by positivity) (by rw [le_div_iff₀ (by norm_num)]; linarith)
    _ = ((1.131 + 3.8e-9) / 0.993) * nrm ^ 2 * Af := by ring
    _ ≤ ((1.131 + 3.8e-9) / 0.993) * nrm ^ 2 * (A4 / (1 - 3.8e-9)) := by gcongr
    _ = ((1.131 + 3.8e-9) / (0.993 * (1 - 3.8e-9))) * (nrm ^ 2 * A4) := by ring
    _ ≤ 1.32 * (nrm ^ 2 * A4) := by gcongr; norm_num

/-- On the free window the child's growth and `whatD` stay positive, `whatD` stays below the eigen
slope plus `1/50` times the growth, and after rescaled time `1.15` it is at least `0.619` times the
growth. -/
private theorem theoremH_aux_win_aux_pair {κ : ℝ} {Pr : Profiles}
    (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (hwf : (T'.bg (k + 1) ts).WellFormed) (hms : T'.manStart (k + 1) ≤ ts)
    (hpos : ∀ u ∈ Icc (T.t k) (min ts (T'.manStart (k + 1))), 0 < T'.xiN (k + 1) u 0) :
    ∀ u ∈ Icc (T.t k) (T'.manStart (k + 1)),
      0 < T'.growth (k + 1) u ∧ 0 ≤ T'.whatD (k + 1) u ∧
      T'.whatD (k + 1) u ≤ (Fan.eigenSlope (T'.childZ k u) + 1 / 50) * T'.growth (k + 1) u ∧
      (1.15 ≤ T'.sigmaFlat k * (u - T.t k) → 0.619 * T'.growth (k + 1) u ≤ T'.whatD (k + 1) u) := by
  intro u hu
  obtain ⟨hκ, hk, _, ht0D, htks, htst, htInk1, _, _, hlay, -, -, -, hψ0, hσpos, -, -⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  have hSR := hD.state.1
  set ms := T'.manStart (k + 1)
  have hmin : min ts ms = ms := min_eq_right hms
  have hmst1 : ms ≤ t₁ := hms.trans htst
  obtain ⟨R₁, hR₁, -⟩ := hrun.2.2.2.2.2.2.2.2.2.2.2.2.2 (k + 1) (by omega) le_rfl
  obtain ⟨R, hR, -, -, -⟩ :=
    isKinOn_restrict T' (k + 1) t₁ ts ⟨by rw [htInk1]; exact htks, htst⟩ R₁ hR₁
  have hode := WindowKit.lever_shear_zero_on_window_aux_ode T' (k + 1) ts R hR
      (by rw [htInk1]; exact htks)
  rw [htInk1] at hode
  set σ := (T'.bg (k + 1) ts).sigma κ
  have hcG : ContinuousOn (T'.growth (k + 1)) (Icc (T.t k) ms) :=
    fun t ht ↦ ((hode t ⟨ht.1, ht.2.trans hms⟩).1.continuousWithinAt).mono
      (Icc_subset_Icc le_rfl hms)
  have hcW : ContinuousOn (T'.whatD (k + 1)) (Icc (T.t k) ms) :=
    fun t ht ↦ ((hode t ⟨ht.1, ht.2.trans hms⟩).2.continuousWithinAt).mono
      (Icc_subset_Icc le_rfl hms)
  have hint : ∀ t ∈ Ioo (T.t k) ms, Icc (T.t k) ts ∈ nhds t := fun t ht ↦
    Icc_mem_nhds ht.1 (lt_of_lt_of_le ht.2 hms)
  have hdG : ∀ t ∈ Ioo (T.t k) ms,
      HasDerivAt (T'.growth (k + 1)) ((σ * R.a t) * T'.whatD (k + 1) t) t :=
    fun t ht ↦ (hode t ⟨ht.1.le, ht.2.le.trans hms⟩).1.hasDerivAt (hint t ht)
  have hdW : ∀ t ∈ Ioo (T.t k) ms,
      HasDerivAt (T'.whatD (k + 1)) ((σ * R.b t) * T'.growth (k + 1) t) t :=
    fun t ht ↦ (hode t ⟨ht.1.le, ht.2.le.trans hms⟩).2.hasDerivAt (hint t ht)
  obtain ⟨-, -, -, -, hζ, hzc⟩ :=
    chain_drive_window_aux_interval NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun
    ts hts hrec hwf ms (by rw [hmin]; exact ⟨ht0D.le, le_rfl⟩) (fun v hv ↦
      hpos v (by rw [hmin]; exact hv))
  have hdZ : ∀ t ∈ Ioo (T.t k) ms, HasDerivAt (T'.childZ k) (deriv (T'.childZ k) t) t :=
    fun t ht ↦ by obtain ⟨ζt, hd, -, -⟩ := hζ t ht; exact hd.differentiableAt.hasDerivAt
  have hρpos : 0 < T.rho k := lt_of_lt_of_le (by norm_num) (hSR.S7_rho k hk le_rfl)
  have hsρ : 0 < Real.sqrt (T.rho k) := Real.sqrt_pos.2 hρpos
  have hσk_eq : T'.sigmaFlat k = T'.sigmaFlat (k - 1) * Real.sqrt (T.rho k) := by
    rw [TowerData.sigmaFlat, TowerData.sigmaFlat, Real.sqrt_mul hκ.le, Real.sqrt_mul hκ.le,
      mul_assoc, ← Real.sqrt_mul (hlay (k - 1) (by omega)).1.le]
    congr 2
    rw [(hlay k le_rfl).2.1, (hlay (k - 1) (by omega)).2.1]
    unfold TowerData.rho
    field_simp [(hSR.Aflat_pos (k - 1) (by omega)).ne']
  have hc : ∀ a : ℝ, a / Real.sqrt (T.rho k) * (T'.sigmaFlat (k - 1) * Real.sqrt (T.rho k)) =
      a * T'.sigmaFlat (k - 1) := fun a ↦ by field_simp
  have hband : ∀ t ∈ Ioo (T.t k) ms, 2.0987 / Real.sqrt (T.rho k) * T'.sigmaFlat k ≤
      deriv (T'.childZ k) t ∧
      deriv (T'.childZ k) t ≤ 2.6664 / Real.sqrt (T.rho k) * T'.sigmaFlat k := by
    intro t ht
    obtain ⟨ζt, hd, h1, h2⟩ := hζ t ht
    rw [hd.deriv, hσk_eq, hc, hc]
    exact ⟨h1, h2⟩
  have hbands := fun t (ht : t ∈ Ioo (T.t k) ms) ↦
    chain_drive_window_aux_bands NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
      hwf R hR hpos t
      (by rw [hmin]; exact ht)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hz0, -⟩ :=
    chain_drive_window_aux_facts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts
      hts hrec (T.t k)
      ⟨le_rfl, le_min htks ht0D.le⟩
  have hX : TowerData.entryXOf (k + 1) = 1 := by
    unfold TowerData.entryXOf; rw [ite_eq_right (by omega)]
  have hz1 : T'.childZ k ms = 1 := by
    have h := hrun.2.2.2.2.2.2.2.1 hmst1
    rw [hX, one_mul] at h
    unfold TowerData.childZ; rw [h, div_self hψ0.ne']
  have hJ : T.t k ∈ Icc (T'.bg (k + 1) ts).tIn (T'.bg (k + 1) ts).τ := by
    change T.t k ∈ Icc (T'.tIn (k + 1)) ts; rw [htInk1]; exact ⟨le_rfl, htks⟩
  have hinit : T'.Rhat (k + 1) (T.t k) (T'.tIn (k + 1)) = ContinuousLinearMap.id ℝ R2 := by
    have h := R.prop.init (T.t k) hJ
    have h2 := hR.Rhat_eq (T'.tIn (k + 1)) (by rw [htInk1]; exact ⟨le_rfl, htks⟩) (T.t k)
      (by rw [htInk1]; exact ⟨le_rfl, htks⟩)
    rw [← h2, htInk1]; exact h
  have hG0 : T'.growth (k + 1) (T.t k) = 1 := by
    unfold TowerData.growth; rw [hinit]; simp [e]
  have hW0 : T'.whatD (k + 1) (T.t k) = 0 := by
    unfold TowerData.whatD; rw [hinit]; simp [e]
  have hσk : 0 < T'.sigmaFlat k := Real.sqrt_pos.2 (mul_pos hκ (hlay k le_rfl).1)
  have hw := window_gain_lower_of_bands_aux1 (T'.growth (k + 1)) (T'.whatD (k + 1)) (T'.childZ k)
    (fun t ↦ σ * R.a t) (fun t ↦ σ * R.b t) (deriv (T'.childZ k)) (T.t k) ms (T'.sigmaFlat k)
    (2.0987 / Real.sqrt (T.rho k)) (2.6664 / Real.sqrt (T.rho k)) (1 / 1000) (3 / 200)
      (1 / 125) (1 / 1000)
    hσk ht0D hcG hcW hzc hdZ hdG hdW hband
    (fun t ht ↦ by obtain ⟨h1, h2, -, -⟩ := hbands t ht; exact ⟨by linarith, by linarith⟩)
    (fun t ht ↦ by obtain ⟨-, -, h3, h4⟩ := hbands t ht; exact ⟨by linarith, by linarith⟩)
    (div_pos (by norm_num) hsρ) ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
      (by norm_num) hz0 hz1
  have hs5 : (1e5 : ℝ) ≤ Real.sqrt (T.rho k) := (Real.le_sqrt' (by norm_num)).2
    ((by norm_num : (1e5 : ℝ) ^ 2 = 1e10).trans_le (hSR.S7_rho k hk le_rfl))
  have hωp1 : 2.6664 / Real.sqrt (T.rho k) ≤ 1 / 1000 := by
    rw [div_le_iff₀ hsρ]; linarith
  obtain ⟨htrap, hclimb⟩ :=
    Fan.pert_constants (2.6664 / Real.sqrt (T.rho k)) (1 / 1000) (3 / 200) (1 / 125) (1 / 1000)
    hωp1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hclimb0 : 0 < Fan.pertClimb 1 (3 / 200) (1 / 125) (1 / 50) :=
    lt_of_lt_of_le (by norm_num) hclimb
  have hΘ0 : 0 < T'.growth (k + 1) (T.t k + 0 / T'.sigmaFlat k) := by
    rw [zero_div, add_zero, hG0]; norm_num
  have hW0' : 0 ≤ T'.whatD (k + 1) (T.t k + 0 / T'.sigmaFlat k) := by rw [zero_div, add_zero, hW0]
  have hbelow : T'.whatD (k + 1) (T.t k + 0 / T'.sigmaFlat k) /
      T'.growth (k + 1) (T.t k + 0 / T'.sigmaFlat k) ≤
      Fan.eigenSlope (T'.childZ k (T.t k + 0 / T'.sigmaFlat k)) + 1 / 50 := by
    rw [zero_div, add_zero, hW0, zero_div]; unfold Fan.eigenSlope; positivity
  obtain ⟨hposτ, hupper, -⟩ := Fan.pert_capture _ _ _ _ _ _ 1 (2.0987 / Real.sqrt (T.rho k))
    (2.6664 / Real.sqrt (T.rho k)) (1 / 1000) (3 / 200) (1 / 125) (1 / 1000) _ hw (1 / 50)
      (by norm_num) (by norm_num)
    htrap hclimb0 hΘ0 hW0' hbelow
  have hfloor := theoremH_aux_win_aux_floor _ _ _ _ _ _ (1 / 1000) (3 / 200) (1 / 125) (1 / 1000) _
      hw.solves hw.feed hw.torque hw.μm_lt_one hposτ (by norm_num)
    (by norm_num)
  have hσk0 : T'.sigmaFlat k ≠ 0 := hσk.ne'
  have hτu : T'.sigmaFlat k * (u - T.t k) ∈ Icc 0 (T'.sigmaFlat k * (ms - T.t k)) :=
    ⟨mul_nonneg hσk.le (by linarith [hu.1]), mul_le_mul_of_nonneg_left (by linarith [hu.2]) hσk.le⟩
  have hu_eq : T.t k + T'.sigmaFlat k * (u - T.t k) / T'.sigmaFlat k = u := by field_simp; ring
  obtain ⟨hGu, hWu⟩ := hposτ _ hτu
  have hup := hupper _ hτu
  have hfl := fun h115 ↦ hfloor _ hτu h115
  simp only [hu_eq] at hGu hWu hup hfl
  refine ⟨hGu, hWu, (div_le_iff₀ hGu).1 hup, fun h115 ↦ (le_div_iff₀ hGu).1 (hfl h115)⟩

/-- On the free window of the selected run `whatD ≤ (0.32 / psi0) growth`, and after the ramp
`whatD ≥ 0.619 growth`. -/
private theorem theoremH_aux_win {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext)
    (run : ControlMember flatScheme → TowerData κ Pr)
    (hrun : ∀ c, T.IsStageRun flatScheme (run c) k c βnext) (cstar : ControlMember flatScheme)
    (hrec : ∀ s ∈ Icc (T.t k) ((run cstar).t (k + 1)), StageRecords Cg Cε T (run cstar) k s)
    (hwf : ((run cstar).bg (k + 1) ((run cstar).t (k + 1))).WellFormed) :
    ∀ u ∈ Icc (T.t k) ((run cstar).manStart (k + 1)),
      0 < (run cstar).xiN (k + 1) u 0 ∧
      0 < (-(inner ℝ (perp ((run cstar).xiN (k + 1) u)) ((run cstar).Glt (k + 1) u)) /
            (‖(run cstar).xiN (k + 1) u‖ ^ 2 * (run cstar).Aflat4 (k + 1))) ∧
      (-(inner ℝ (perp ((run cstar).xiN (k + 1) u)) ((run cstar).Glt (k + 1) u)) /
          (‖(run cstar).xiN (k + 1) u‖ ^ 2 * (run cstar).Aflat4 (k + 1))) ≤ 1.32 ∧
      (u ≤ T.t k + 2 / Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) →
        (-(inner ℝ (perp ((run cstar).xiN (k + 1) u)) ((run cstar).Glt (k + 1) u)) /
            (‖(run cstar).xiN (k + 1) u‖ ^ 2 * (run cstar).Aflat4 (k + 1))) ≤ 3 / 2 ∧
            |(run cstar).xiN (k + 1) u 0| ≤ 3 / 2) ∧
      (run cstar).whatD (k + 1) u ≤
        (0.32 / (run cstar).psi0 (k + 1)) * (run cstar).growth (k + 1) u ∧
      (T.t k + 2 / Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) ≤ u →
        0.619 * (run cstar).growth (k + 1) u ≤ (run cstar).whatD (k + 1) u) := by
  intro u hu
  have hSR := hD.state.1
  have hκ := hD.kpos
  have ht0 : 0 ≤ T.t k := by
    rw [← hSR.t_zero]; exact hSR.t_mono.monotoneOn (by simp) (by simp) (Nat.zero_le _)
  obtain ⟨htkm, hmt⟩ := (hrun cstar).tD_gt
  have hPR : IsPartialRun T (run cstar) k cstar βnext ((run cstar).t (k + 1)) :=
    isPartialRun_of_isStageRun T (run cstar) k cstar βnext (hrun cstar) ht0 _ ⟨by linarith, le_rfl⟩
  have hts : (run cstar).t (k + 1) ∈ Icc (T.t k) ((run cstar).t (k + 1)) := ⟨by linarith, le_rfl⟩
  have htk : T.t k < (run cstar).t (k + 1) := by linarith
  have hms : (run cstar).manStart (k + 1) ≤ (run cstar).t (k + 1) := hmt.le
  have hmin : min ((run cstar).t (k + 1)) ((run cstar).manStart (k + 1)) =
      (run cstar).manStart (k + 1) := min_eq_right hms
  have hrec' : ∀ s ∈ Icc (T.t k) ((run cstar).t (k + 1)),
      StageCond T (run cstar) k s ∧ StagePDE Cg (run cstar) k s ∧ StageJets Cε (run cstar) k s :=
    fun s hs ↦ ⟨(hrec s hs).1, (hrec s hs).2.2.1, (hrec s hs).2.2.2.2⟩
  obtain ⟨hwin, -, -, hexit⟩ :=
    chain_drive_window NStar Cg Cε Nrow Kexp T k βnext hD cstar (run cstar) _ hPR _ hts hrec' hwf
  have hψ100 : (run cstar).psi0 (k + 1) ≤ 1 / 100 := (hexit hms).2.2.2.1
  have huI : u ∈ Icc (T.t k) (min ((run cstar).t (k + 1)) ((run cstar).manStart (k + 1))) := by
    rw [hmin]; exact hu
  have hposAll : ∀ v ∈ Icc (T.t k) (min ((run cstar).t (k + 1)) ((run cstar).manStart (k + 1))),
      0 < (run cstar).xiN (k + 1) v 0 := by
    intro v hv
    obtain ⟨-, -, hvert', hy', hinner', -⟩ := hwin v hv
    rw [hvert', inner_smul_right,
        (WindowKit.child_sweep_band_aux_frame ((run cstar).xiN (k + 1) v)).1] at hinner'
    exact pos_of_mul_pos_right hinner' hy'.le
  obtain ⟨-, -, hvert, hy, -, hz1, hz2, hk1, hk2⟩ := hwin u huI
  have hfr := WindowKit.child_sweep_band_aux_frame ((run cstar).xiN (k + 1) u)
  have hξ0 : 0 < (run cstar).xiN (k + 1) u 0 := hposAll u huI
  have hkhat : (run cstar).khat k u = (run cstar).xiN (k + 1) u 0 := by
    unfold TowerData.khat
    rw [hvert, norm_smul, Real.norm_eq_abs, abs_of_pos hy]
    have : ‖(e 1 : R2)‖ = 1 := by simp [e]
    rw [this, mul_one, smul_smul, inv_mul_cancel₀ hy.ne', one_smul, hfr.1]
  have hξ0lo : 0.993 ≤ (run cstar).xiN (k + 1) u 0 := by rw [← hkhat]; exact hk1
  have hξ0hi : (run cstar).xiN (k + 1) u 0 ≤ 1.0001 := by rw [← hkhat]; exact hk2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hzq⟩ :=
    chain_drive_window_aux_facts0 NStar Cg Cε Nrow Kexp T k βnext hD cstar (run cstar) _ hPR _
      hts hrec' u huI
  have hξ1 : |(run cstar).xiN (k + 1) u 1| ≤ (run cstar).xiN (k + 1) u 0 := by
    have h : |(run cstar).childZ k u| ≤ 1 := abs_le.2 ⟨hz1, hz2⟩
    rw [hzq hξ0, abs_div, abs_of_pos hξ0, div_le_iff₀ hξ0, one_mul] at h
    exact h
  have hnrm0 : 0 ≤ ‖(run cstar).xiN (k + 1) u‖ := norm_nonneg _
  have hn_lo : (run cstar).xiN (k + 1) u 0 ≤ ‖(run cstar).xiN (k + 1) u‖ := by
    have h : (run cstar).xiN (k + 1) u 0 ^ 2 ≤ ‖(run cstar).xiN (k + 1) u‖ ^ 2 := by cas
    exact le_trans (le_abs_self _) (abs_le_of_sq_le_sq h hnrm0)
  have hn_hi : ‖(run cstar).xiN (k + 1) u‖ ≤ 1.415 := by
    have h1 : (run cstar).xiN (k + 1) u 1 ^ 2 ≤ (run cstar).xiN (k + 1) u 0 ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hξ1 2
    have h2 : ‖(run cstar).xiN (k + 1) u‖ ^ 2 ≤ (1.415 : ℝ) ^ 2 := by
      rw [hfr.2.2.2.2]; have := pow_le_pow_left₀ hξ0.le hξ0hi 2; norm_num at this ⊢; linarith
    have := abs_le_of_sq_le_sq h2 (by norm_num)
    rwa [abs_of_nonneg hnrm0] at this
  obtain ⟨hGa, hA4, hAlo, hAhi, hAf⟩ :=
    chain_drive_window_aux_G NStar Cg Cε Nrow Kexp T k βnext hD cstar (run cstar) _ hPR _
      hts hrec' u huI
  obtain ⟨he1, he2⟩ := theoremH_aux_win_aux_exp
  obtain ⟨hG1, hG2⟩ := abs_le.1 hGa
  obtain ⟨hA41, hA42⟩ := abs_le.1 hA4
  obtain ⟨hacoef_pos, hacoef_le⟩ := theoremH_aux_win_aux_coef
    (-(inner ℝ (perp ((run cstar).xiN (k + 1) u)) ((run cstar).Glt (k + 1) u)))
      ((run cstar).Agrad k u)
    ((run cstar).xiN (k + 1) u 0) ‖(run cstar).xiN (k + 1) u‖ ((run cstar).Aflat k)
      ((run cstar).Aflat4 (k + 1))
    (by linarith) (by linarith) (by linarith) hAf
      (le_trans (mul_le_mul_of_nonneg_right he1 hAf.le) hAlo)
    (le_trans hAhi (mul_le_mul_of_nonneg_right he2 hAf.le)) hξ0lo hn_lo hn_hi
  refine ⟨hξ0, hacoef_pos, hacoef_le, fun _ ↦ ⟨by linarith, by rw [abs_of_pos hξ0]; linarith⟩, ?_⟩
  obtain ⟨hGu, -, hup, hfl⟩ :=
    theoremH_aux_win_aux_pair NStar Cg Cε Nrow Kexp T k βnext hD cstar (run cstar) _ hPR _
    hts hrec' hwf hms hposAll u hu
  have hes : Fan.eigenSlope ((run cstar).childZ k u) ≤ 1.4143 := by
    have hz : (run cstar).childZ k u ^ 2 ≤ 1 := by cega
    unfold Fan.eigenSlope; rw [Real.sqrt_le_left (by norm_num)]; norm_num; linarith
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hψ0, -, -, -⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD cstar (run cstar) _
      hPR _ hts hrec'
  refine ⟨?_, fun hburn ↦ ?_⟩
  · have h32 : (32 : ℝ) ≤ 0.32 / (run cstar).psi0 (k + 1) := by
      rw [le_div_iff₀ hψ0]; linarith
    linarith [mul_le_mul_of_nonneg_right h32 hGu.le, mul_le_mul_of_nonneg_right hes hGu.le]
  · have hA4pos : 0 < (run cstar).Aflat4 (k + 1) :=
      lt_of_lt_of_le (mul_pos hAf (by norm_num : (0 : ℝ) < 1 - 3.8e-9)) (by linarith)
    have hσk : 0 < (run cstar).sigmaFlat k := Real.sqrt_pos.2 (mul_pos hκ hAf)
    have hσc : 0 < Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) := Real.sqrt_pos.2 (mul_pos hκ hA4pos)
    have hσc2 : Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) ≤ 1.5 * (run cstar).sigmaFlat k := by
      rw [Real.sqrt_le_left (by positivity), mul_pow,
        show (run cstar).sigmaFlat k = Real.sqrt (κ * (run cstar).Aflat k) from rfl,
        Real.sq_sqrt (mul_pos hκ hAf).le]
      have := mul_le_mul_of_nonneg_left
        (show (run cstar).Aflat4 (k + 1) ≤ 2 * (run cstar).Aflat k by linarith) hκ.le
      linarith [(mul_pos hκ hAf).le]
    have h1 : 2 / (1.5 * (run cstar).sigmaFlat k) ≤
        2 / Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) :=
      div_le_div_of_nonneg_left (by norm_num) hσc hσc2
    have h2 : 2 / (1.5 * (run cstar).sigmaFlat k) ≤ u - T.t k := by linarith [hburn]
    have hσk0 : (run cstar).sigmaFlat k ≠ 0 := hσk.ne'
    have h3 : (1.15 : ℝ) ≤ (run cstar).sigmaFlat k * (u - T.t k) := by
      have := mul_le_mul_of_nonneg_left h2 hσk.le
      rw [show (run cstar).sigmaFlat k * (2 / (1.5 * (run cstar).sigmaFlat k)) = 4 / 3 by
        field_simp; ring] at this
      linarith
    exact hfl h3

/-- Theorem H, one stage of the staircase. From a tower in the state at stage `k`, the analytic
rows, the thresholds, a new `β` with its escalation condition and the windows, it builds the family
of stage runs, proves the landing function continuous and dressed, and selects the first hump length
`D ∈ [1.47, 1.60]` at which the child parks. The landed run is in the state at stage `k + 1` with
`Λ_{k+1} ≥ 0.634 rho k^(1/2)`, a frequency above `NStar βnext` and every record the next stage
needs. -/
theorem theoremH {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (hNdom : ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (hNrow : ∀ β : ℝ, 0 < β → Nrow β ≤ NStar β)
    (hNabs : ∀ β : ℝ, 0 < β → Tower.NthrAbs β (Cε β) ≤ NStar β)
    (hCross : CrossRow (Pr := Pr) Cg NStar)
    (hCg : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 8 / β + 4 ≤ Cg β) (hCε : ∀ β : ℝ, Cg β ≤ Cε β)
    (hRows : BackgroundGaugeRows (κ := κ) (Pr := Pr) Cg Nrow ∧ R1primeRow (κ := κ)
      (Pr := Pr) Cg Cε Nrow)
    (hTaylor : ∃ Ct : ℝ → ℝ, (∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 0 ≤ Ct β ∧ Tower.CgLower Ct β ≤ Cg β) ∧
      Tower.TaylorRows (κ := κ) (Pr := Pr) Cg Ct Nrow)
    (hP : PotentialTheoryR2) (hB : BogovskiiAnnulusR2)
    (hBump : tsupport Pr.χc ⊆ Metric.closedBall (0 : R2) 1)
    (hlogκ : |Real.log κ| ≤ 30)
    (T : TowerData κ Pr) (k : ℕ) (hk : 1 ≤ k) (hS : T.State Cg k) (hbase : T.BaseOK)
    (hfree : T.base.firstFreeLength / Real.sqrt (κ * T.base.A0) ≤ Real.log (T.N 1))
    (hbasesmall : T.base.N0 ≤ Real.log (T.N 1) ∧ T.base.A0 ≤ Real.log (T.N 1) ∧
      Real.sqrt (κ * T.base.A0) ≤ Real.log (T.N 1))
    (βnext : ℝ) (hβ : βnext = (T.P k).β ∨ βnext = (T.P k).β / 2)
    (hβfloor : (2 : ℝ) ^ (-((k : ℝ) - 1)) / 80 ≤ βnext)
    (hEsc : SolutionConstruction.Escalation.Esc NStar κ T.frakA T.rho k βnext)
    (hN : ∀ m, 1 ≤ m → m ≤ k → NStar (T.P m).β ≤ T.N m)
    (hbuilt : ∀ m, 1 ≤ m → m ≤ k → T.ChildBuiltAt Cg m)
    (hself : T.SelfRun k)
    (hjets : ∀ i, i ≤ k → ∀ s ∈ Icc (T.t i) (T.t k), SiteJetBounds T (T.epsJ Cε) i s)
    (habs : T.Abs10Sched Cε (k + 1)) (hW : LandingWindowsW) :
    ∃ run : ControlMember flatScheme → TowerData κ Pr,
      (∀ c, T.IsStageRun flatScheme (run c) k c βnext) ∧ (∀ c, (run c).BaseOK) ∧
      RunDressed T k run ∧
      (∀ c, ∀ t' ∈ Ico (T.t k) ((run c).t (k + 1)), ∀ m, m + 1 ≤ k →
        (run c).WindowsB m ((run c).tIn m) t') ∧
      (∀ c, ∀ t' ∈ Ico (T.t k) ((run c).t (k + 1)), ∀ m, 1 ≤ m → m ≤ k →
        (run c).IntervalL m ((run c).tIn m) t' ∧
        (m + 1 ≤ k → (run c).Abandoned m ((run c).t (m + 1)) t') ∧
        (∃ R : RecipeKin κ ((run c).P m).M ((run c).bg m t'), (run c).IsKinOn m t' R ∧
          ∃ K : S4Const, S4Hyp R ((run c).P m) K ∧
            GaugeHyp κ ((run c).P m) ((run c).bg m t') K ((run c).N (m - 1)) (Cg ((run c).P m).β) ∧
            Layer.S4GlobalHyp ((run c).bg m t') ((run c).P m) K) ∧
        (run c).ForceOKAt m t') ∧
      (∀ c, ∀ t' ∈ Icc (T.t k) ((run c).t (k + 1)), StageRecords Cg Cε T (run c) k t') ∧
      (∀ c, ∀ s ∈ Icc 0 ((run c).slow k ((run c).t (k + 1))),
        |(run c).realEps1 k s| ≤ 0.0015 ∧ |(run c).realEps2 k s| ≤ 0.0015 ∧
            |(run c).realEps3 k s| ≤ 0.0015 ∧
        |(run c).realLam k s| ≤ 3.2e-4 ∧ |(run c).realEta k s| ≤ 1e-10) ∧
      (∀ c, ∃ d : ReducedSystem.Dressing, d.IsC1 ∧ (k = 1 → d.InRealizedBigBox) ∧
            (2 ≤ k → d.InRealizedSmallBox) ∧
        ReducedSystem.SolvesDressedRs ((run c).psi0 (k + 1)) d (fun s ↦
            (run c).tauTilt k ((run c).ofSlow k s) / (run c).psi0 (k + 1)) ((run c).zOf k) 0
            ((run c).slow k ((run c).t (k + 1)))) ∧
      (∀ c, ∀ T'' : TowerData κ Pr, T.IsStageRun flatScheme T'' k c βnext → T''.BaseOK →
        ∀ t' ∈ Icc (T.t k) (min ((run c).t (k + 1)) (T''.t (k + 1))), T''.ψ t' = (run c).ψ t') ∧
      ContinuousOn (TowerData.landingFn flatScheme k run) (Icc flatScheme.u0 flatScheme.Dhi) ∧
      ∃ cstar : ControlMember flatScheme, cstar.D ∈ Icc (1.47 : ℝ) 1.60 ∧
        TowerData.landingFn flatScheme k run cstar.D = 0 ∧
        (∀ D, flatScheme.u0 ≤ D → D < cstar.D → 0 < TowerData.landingFn flatScheme k run D) ∧
        NStar βnext ≤ (run cstar).N (k + 1) ∧
        ((run cstar).P (k + 1)).Λ = Real.log ((run cstar).growth (k + 1) ((run cstar).t (k + 1))) ∧
        0 < (run cstar).growth (k + 1) ((run cstar).t (k + 1)) ∧
        0.634 * T.rho k ^ (1 / 2 : ℝ) ≤ ((run cstar).P (k + 1)).Λ ∧
        (run cstar).t (k + 1) - T.t k ≤ T.varsigma k ∧
        (∀ m, 1 ≤ m → m ≤ k + 1 → (run cstar).ChildBuiltAt Cg m) ∧
        StagePDE Cg (run cstar) k ((run cstar).t (k + 1)) ∧
            StageSizes Cg (run cstar) k ((run cstar).t (k + 1)) ∧
        (run cstar).State Cg (k + 1) ∧
        (run cstar).IsStageRun flatScheme (run cstar) k cstar βnext ∧ (run cstar).SelfRun (k + 1) ∧
        (∀ i, i ≤ k + 1 → ∀ s ∈ Icc ((run cstar).t i) ((run cstar).t (k + 1)),
            SiteJetBounds (run cstar) ((run cstar).epsJ Cε) i s) ∧
        SolutionConstruction.Escalation.Esc NStar κ (run cstar).frakA (run cstar).rho
            (k + 1) βnext ∧
        (run cstar).clock k ((run cstar).t (k + 1)) ∈ Icc (2.12 : ℝ) 2.42 ∧
        (run cstar).delta k ((run cstar).t (k + 1)) ∈
          Icc (0.175 * (run cstar).psi0 (k + 1)) (0.311 * (run cstar).psi0 (k + 1)) ∧
        (run cstar).psi0 (k + 1) * ‖(run cstar).xiN (k + 1) ((run cstar).t (k + 1))‖ ∈
            Icc (3.2 : ℝ) 5.7 ∧
        (run cstar).slow k ((run cstar).t (k + 1)) ≤ 3.8 := by
  have hκ : 0 < κ := hS.1.toStateCore.kappa_pos
  have hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext :=
    ⟨hNdom, hNuni, hNabs, hCross, hCg, hCε, hRows, hTaylor, hNrow, hP, hB, hBump, hW, hκ, hlogκ, hk,
      hS, hbase, hfree,
      hbasesmall, hβ, hβfloor, hEsc, hN, hbuilt, hself, hjets, habs⟩
  have hSR : T.StateRed k := hS.1
  have ht0 : 0 ≤ T.t k := by
    rw [← hSR.t_zero]; exact (hSR.t_mono.le_iff_le (by simp) (by simp)).2 (Nat.zero_le _)
  obtain ⟨run, hrun, hBrun, huniq, hext, hcont⟩ := lemmaH0 NStar Cg Cε Nrow Kexp T k βnext hD
  have hboot' := fun c ↦ theoremH_bootstrap NStar Cg Cε Nrow Kexp T k βnext hD c (run c)
      (hrun c) (hBrun c)
  have hboot := fun c ↦ And.intro (hboot' c).1 (hboot' c).2.1
  have hcar : ∀ c, ∀ s ∈ Icc (T.t k) ((run c).t (k + 1)), StageCarried Cg T (run c) k s :=
    fun c ↦ (hboot' c).2.2
  have hrec : ∀ c, ∀ s ∈ Icc (T.t k) ((run c).t (k + 1)), StageRecords Cg Cε T (run c) k s :=
    fun c ↦ (hboot c).1
  have htk1 : ∀ c, T.t k ≤ (run c).t (k + 1) := fun c ↦ ((hrun c).tD_gt.1.trans (hrun c).tD_gt.2).le
  have htk1' : ∀ c, T.t k < (run c).t (k + 1) := fun c ↦ (hrun c).tD_gt.1.trans (hrun c).tD_gt.2
  have hms : ∀ c, (run c).manStart (k + 1) ≤ (run c).t (k + 1) := fun c ↦ (hrun c).tD_gt.2.le
  have hpr : ∀ c, IsPartialRun T (run c) k c βnext ((run c).t (k + 1)) := fun c ↦
    isPartialRun_of_isStageRun T (run c) k c βnext (hrun c) ht0 _ ⟨htk1 c, le_rfl⟩
  have hslowE : ∀ c u, (run c).slow k u = (run c).varpiS k * (u - (run c).manStart (k + 1)) :=
    fun c u ↦ by unfold TowerData.slow TowerData.varpiS; ring
  have hϖ : ∀ c, 0 < (run c).varpiS k := fun c ↦ by
    obtain ⟨-, -, -, sv, σv, hsv, -, -, -, -, h5⟩ := (hrun c).manoeuvre
    have hpos : 0 < (run c).slow k ((run c).t (k + 1)) := by rw [h5]; linarith [c.pos]
    rw [hslowE] at hpos
    exact pos_of_mul_pos_left hpos (by linarith [(hrun c).tD_gt.2])
  have helapsed : ∀ c, (run c).manStart (k + 1) ≤ (run c).t (k + 1) →
      ((run c).t (k + 1) - (run c).manStart (k + 1)) *
        ((run c).psi0 (k + 1) * (run c).sigmaFlat k) ≤ 3.8 :=
    fun c hms' ↦
      (theoremH_bootstrap_aux_elapsed NStar Cg Cε Nrow Kexp T k βnext hD c (run c) (hrun c) (hpr c)
        _ ⟨htk1 c, le_rfl⟩
      (fun s hs ↦ hrec c s ⟨hs.1, hs.2.le⟩) hms').trans
        (by linarith [theoremH_bootstrap_aux_exp_small])
  have hov : ∀ c, ∀ sv : ℝ, Evolution.Tower.Crossed (run c) k sv →
      (run c).slow k ((run c).t (k + 1)) ≤
      sv + c.D + 1 / 20 := by
    intro c sv hx
    have hland : (run c).t (k + 1) ≤ (run c).ofSlow k (sv + c.D) :=
      Evolution.Tower.notLandedBefore_of_isStageRun T (run c) k c βnext (hrun c) sv hx
    have h3 : (run c).slow k ((run c).t (k + 1)) ≤
        (run c).slow k ((run c).ofSlow k (sv + c.D)) := by
      rw [hslowE, hslowE]; exact mul_le_mul_of_nonneg_left (by linarith) (hϖ c).le
    have h4 : (run c).slow k ((run c).ofSlow k (sv + c.D)) = sv + c.D := by
      rw [hslowE]; unfold TowerData.ofSlow
      rw [add_sub_cancel_left, mul_div_assoc', mul_div_cancel_left₀ _ (hϖ c).ne']
    linarith
  have hrec3 : ∀ c, ∀ s ∈ Icc (T.t k) ((run c).t (k + 1)),
      StageCond T (run c) k s ∧ StagePDE Cg (run c) k s ∧ StageJets Cε (run c) k s :=
    fun c s hs ↦ ⟨(hrec c s hs).1, (hrec c s hs).2.2.1, (hrec c s hs).2.2.2.2⟩
  have hwf : ∀ c, ((run c).bg (k + 1) ((run c).t (k + 1))).WellFormed := fun c ↦
    (wf_of_records NStar Cg Cε Nrow Kexp T k βnext hD c (run c) _ (hpr c) _ ⟨htk1' c, le_rfl⟩
      (fun s hs ↦ (hrec c s hs).2.2.1)).1
  have hcross : ∀ c, ∀ s ∈ Icc (T.t k) ((run c).t (k + 1)),
      (run c).LeverCross ((run c).epsJ Cε) k s :=
    fun c s hs ↦ chain_cross NStar Cg Cε Nrow Kexp T k βnext hD c (run c) _ (hpr c) s hs
      ⟨(hrec c s hs).2.2.1, (hrec c s hs).2.2.2.1⟩
  have hlevel0 : ∀ c, 0 < inner ℝ (perp ((run c).xiN (k + 1) ((run c).manStart (k + 1))))
      ((run c).xiN k ((run c).manStart (k + 1))) :=
    fun c ↦ ((hrec c ((run c).manStart (k + 1)) ⟨(hrun c).tD_gt.1.le, hms c⟩).2.1).2.2.2.1
  have hcd := fun c ↦ chain_drive_manoeuvre NStar Cg Cε Nrow Kexp T k βnext hD c (run c) _ (hpr c) _
    ⟨htk1 c, le_rfl⟩ (helapsed c) (hov c) (hrec3 c) (hwf c) (hcross c) (hms c)
  have hcw := fun c ↦ chain_drive_window NStar Cg Cε Nrow Kexp T k βnext hD c (run c) _ (hpr c) _
    ⟨htk1 c, le_rfl⟩ (hrec3 c) (hwf c)
  have hwfk : ∀ c, ((run c).bg k ((run c).t (k + 1))).WellFormed := by
    intro c
    obtain ⟨⟨R₀, -, -, K₀, hs4, -, -⟩, -⟩ :=
      (hrec c ((run c).t (k + 1)) ⟨htk1 c, le_rfl⟩).2.2.1 k hk le_rfl
    exact hs4.wf
  have hψsched : ∀ c, 0 < (run c).psi0 (k + 1) ∧
      Real.exp (-0.042) * (run c).psi0Sched (k + 1) ≤ (run c).psi0 (k + 1) ∧
      (run c).psi0 (k + 1) ≤ Real.exp 4e-7 * (run c).psi0Sched (k + 1) := by
    intro c
    obtain ⟨hsc1, hsc2, -, -⟩ :=
      TowerEstimates.TowerData.agrees_scalars T (run c) k (hrun c).agrees hSR.t_mono
    obtain ⟨-, -, -, hsz4, -⟩ := TowerEstimates.TowerData.schedule_sizes (run c) k Cg
      (state_transport Cg T (run c) k (hrun c).agrees hS)
    have hwin := stepFacts_suppliers_aux_sc_window
      (hrec c ((run c).t (k + 1)) ⟨htk1 c, le_rfl⟩).1 ((run c).manStart (k + 1))
      ⟨(hrun c).tD_gt.1.le, hms c⟩
    have hAf : 0 < (run c).Aflat k := by
      rw [(hsc1 k le_rfl).2.2.2.2.1]; exact hSR.Aflat_pos k le_rfl
    refine hsz4 (by rw [(hsc2 (k + 1) le_rfl).1]; exact (hrun c).sched.1) (hrun c).sched.2 ?_ ?_ <;>
      unfold TowerData.frakA TowerData.frakAman
    · linarith [mul_le_mul_of_nonneg_left ((le_div_iff₀ hAf).1 hwin.1) hκ.le]
    · linarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ hAf).1 hwin.2) hκ.le]
  have hψ800 : ∀ c, (run c).psi0 (k + 1) ≤ 1 / 800 := by
    intro c
    obtain ⟨-, hsz2, hsz3, -, -⟩ := TowerEstimates.TowerData.schedule_sizes (run c) k Cg
      (state_transport Cg T (run c) k (hrun c).agrees hS)
    have hup := (hψsched c).2.2
    have hS1 := hsz3 k hk le_rfl
    have hS0 := (hsz2 k hk (by omega)).2
    have hS0' := (hsz2 (k + 1) (by omega) le_rfl).1
    have hexp : Real.exp (4e-7 : ℝ) ≤ 3 := by cega
    have hA : (run c).psi0Sched (k + 1) ≤ 4.65e-4 * 0.0069 :=
      hS1.trans (mul_le_mul_of_nonneg_left hS0 (by norm_num))
    calc (run c).psi0 (k + 1) ≤ Real.exp 4e-7 * (run c).psi0Sched (k + 1) := hup
      _ ≤ 3 * (4.65e-4 * 0.0069) := mul_le_mul hexp hA hS0'.le (by norm_num)
      _ ≤ 1 / 800 := by norm_num
  have hψ₀ : ∀ c, 0 < (run c).psi0 (k + 1) := fun c ↦ (hψsched c).1
  have hwg := fun c ↦ window_gain_lower Cg Cε T k hk hS βnext c (run c) (hrun c)
    (fun s hs ↦ hrec c s ⟨hs.1, hs.2.trans (hms c)⟩) (hwf c) (hboot c).2.2.2.2.1
  have hρ0 : 0 ≤ T.rho k := by
    unfold TowerData.rho
    exact div_nonneg (hSR.Aflat_pos k le_rfl).le (hSR.Aflat_pos (k - 1) (by omega)).le
  have hexit : ∀ c, 1 ≤ (run c).growth (k + 1) ((run c).manStart (k + 1)) ∧
      0 ≤ (run c).levelScale k * (run c).whatD (k + 1) ((run c).manStart (k + 1)) /
          (run c).growth (k + 1) ((run c).manStart (k + 1)) ∧
      (run c).levelScale k * (run c).whatD (k + 1) ((run c).manStart (k + 1)) /
          (run c).growth (k + 1) ((run c).manStart (k + 1)) ≤ 3 / 2 := by
    intro c
    obtain ⟨-, -, -, hx⟩ := hcw c
    obtain ⟨hg, -, -, -, -, hls⟩ := hx (hms c)
    refine ⟨?_, hls.1, hls.2⟩
    have h0 : 0 ≤ Real.log ((run c).growth (k + 1) ((run c).manStart (k + 1))) :=
      le_trans (mul_nonneg (by norm_num) (Real.rpow_nonneg hρ0 _)) (hwg c).1
    exact (Real.log_nonneg_iff (hwg c).2.1).1 h0
  have hsvc : ∀ c, ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt ((run c).psi0 (k + 1)) (flatControl s)
        ((run c).childC k ((run c).ofSlow k s)) < 1) →
      overTilt ((run c).psi0 (k + 1)) (flatControl sv)
        ((run c).childC k ((run c).ofSlow k sv)) = 1 →
      (run c).ofSlow k sv ≤ (run c).t (k + 1) → 1 ≤ sv := by
    intro c sv hsv hpre hat hle
    obtain ⟨ε, hε, hprε, -, hrecε⟩ := hext c
    have hmono : T.t (k - 1) ≤ T.t k := hSR.t_mono.monotoneOn (by simp) (by simp) (Nat.sub_le k 1)
    have hψ1 : (run c).psi0 (k + 1) < Real.pi / 2 := by linarith only [hψ800 c, Real.pi_gt_three]
    exact Evolution.Tower.sv_ge_one T (run c) k hk c βnext _ sv hprε hmono ht0 (hψ₀ c) hψ1 (hϖ c)
        ⟨hsv, hpre, hat⟩
      (by linarith only [hle, hε]) (fun t' ht' ↦ ((hrecε t' ht').2.1).2.2.2.1.ne')
  have hdp := fun c ↦ (hcd c).2.2.2.2.2.2.2.2.2.1
  have hfloor : ∀ c, ∀ u ∈ Icc ((run c).manStart (k + 1)) ((run c).t (k + 1)),
      (∃ s' ∈ Icc 0 ((run c).slow k u),
        overTilt ((run c).psi0 (k + 1)) (flatControl s')
          ((run c).childC k ((run c).ofSlow k s')) = 1) →
      0 < (run c).childC k u := by
    intro c u hu hx
    have h := (hcd c).2.1 u hu hx
    have hψ := hψ₀ c
    have hψ1 : (run c).psi0 (k + 1) < Real.pi / 2 := by linarith [hψ800 c, Real.pi_gt_three]
    have htan : 0 < Real.tan ((run c).psi0 (k + 1)) := Real.tan_pos_of_pos_of_lt_pi_div_two hψ hψ1
    exact lt_of_lt_of_le (div_pos hψ htan) h
  have hΦ : ∀ c, 1 ≤ ((run c).zOf k ((run c).slow k ((run c).t (k + 1)))).Φ := by
    intro c
    obtain ⟨ψref, hinit, -, hexc⟩ := (hrun c).manoeuvre
    obtain ⟨sv, σv, hsv, -, h2, -, -, h5⟩ := hexc
    exact (hcd c).2.2.2.2.2.2.2.2.2.2 _ ⟨hms c, le_rfl⟩ ⟨sv,
        ⟨hsv.le, by rw [h5]; linarith [c.pos]⟩, h2⟩
  have hcdAt := fun c u (huI : u ∈ Icc ((run c).manStart (k + 1)) ((run c).t (k + 1))) ↦
    chain_drive_manoeuvre NStar Cg Cε Nrow Kexp T k βnext hD c (run c) _ (hpr c) u
      ⟨(hrun c).tD_gt.1.le.trans huI.1, huI.2⟩
      (fun _ ↦ by
        have h1 := helapsed c (hms c)
        have hσ0 : 0 ≤ (run c).psi0 (k + 1) * (run c).sigmaFlat k :=
          mul_nonneg (hψ₀ c).le (Real.sqrt_nonneg _)
        exact (mul_le_mul_of_nonneg_right (sub_le_sub_right huI.2 _) hσ0).trans h1)
      (fun sv hx ↦ by
        have hmono : (run c).slow k u ≤ (run c).slow k ((run c).t (k + 1)) := by
          rw [hslowE, hslowE]; exact mul_le_mul_of_nonneg_left (by linarith [huI.2]) (hϖ c).le
        exact hmono.trans (hov c sv hx))
      (fun s hs ↦ hrec3 c s ⟨hs.1, hs.2.trans huI.2⟩)
      (wf_of_records NStar Cg Cε Nrow Kexp T k βnext hD c (run c) _ (hpr c) u
        ⟨(hrun c).tD_gt.1.trans_le huI.1, huI.2⟩ (fun s hs ↦
            (hrec c s ⟨hs.1, hs.2.trans huI.2⟩).2.2.1)).1
      (fun s hs ↦ hcross c s ⟨hs.1, hs.2.trans huI.2⟩) huI.1
  have hcap7 : ∀ c, ∀ u ∈ Icc ((run c).manStart (k + 1)) ((run c).t (k + 1)), |(run c).childC k u| ≤
      7 := fun c u hu ↦
    abs_le.2 ⟨by linarith [(hcdAt c u hu).2.2.2.2.2.2.2.2.1 u ⟨hu.1, le_rfl⟩], (hcdAt c u hu).2.2.1⟩
  have hlevAll : ∀ c, ∀ u ∈ Icc (T.t k) ((run c).t (k + 1)), 0 <
      inner ℝ (perp ((run c).xiN (k + 1) u)) ((run c).xiN k u) := by
    intro c u hu
    rcases le_or_gt u ((run c).manStart (k + 1)) with h | h
    · exact ((hcw c).1 u ⟨hu.1, le_min hu.2 h⟩).2.2.2.2.1
    · exact (hcd c).2.2.2.1 u ⟨h.le, hu.2⟩
  have hkhatHalf : ∀ c, ∀ u ∈ Icc ((run c).manStart (k + 1)) ((run c).t (k + 1)), 1 / 2 ≤
      (run c).khat k u :=
    fun c u hu ↦ by linarith [((hcd c).2.2.2.2.2.2.1 u hu).1]
  have hMB := fun c ↦ chain_drive_man_budget NStar Cg Cε Nrow Kexp T k βnext hD c
      (run c) _ (hpr c) _
    ⟨htk1 c, le_rfl⟩ (helapsed c) (hrec3 c) (hms c) _ ⟨hms c, le_rfl⟩
    (hcap7 c) (hkhatHalf c)
  have hcrossM : ∀ c, ∀ u ∈ Icc ((run c).manStart (k + 1)) ((run c).t (k + 1)),
      (run c).LeverCross ((run c).epsJ Cε) k u :=
    fun c u hu ↦ hcross c u ⟨(hrun c).tD_gt.1.le.trans hu.1, hu.2⟩
  have hslot : ∀ c, ∀ s ∈ Icc 0 ((run c).slow k ((run c).t (k + 1))),
      |(run c).realEps1 k s| ≤ 0.0015 ∧ |(run c).realEps2 k s| ≤ 0.0015 ∧
          |(run c).realEps3 k s| ≤ 0.0015 ∧
      |(run c).realLam k s| ≤ 3.2e-4 ∧ |(run c).realEta k s| ≤ 1e-10 := by
    intro c s hs
    obtain ⟨hbud, hfan, hlvl, hτ, hA4c⟩ := hMB c
    have heps1 := reduced_dressed_prefix_aux_eps1 Cg Cε T (run c) k hk hS c βnext _ (hpr c)
        (hms c) (hrec3 c) (hlevAll c) (hwf c) hA4c hτ hfan
    have heps23 := reduced_dressed_prefix_aux_eps23 Cg Cε T (run c) k hk hS c βnext _ (hpr c)
        (hms c) (hrec3 c)
      (hψ₀ c) (hlevAll c) (hwf c) hA4c hτ hfan hlvl (hcrossM c)
    have hψ1 : (run c).psi0 (k + 1) < Real.pi / 2 := by linarith only [hψ800 c, Real.pi_gt_three]
    have hsweep := reduced_dressed_prefix_aux_sweep Cg Cε T (run c) k hk hS c βnext _ (hpr c)
        (hms c) (hrec3 c)
      (hψ₀ c) hψ1 (hlevAll c) (hwf c) hA4c hτ hbud (hcrossM c)
    have huI : (run c).ofSlow k s ∈ Icc ((run c).manStart (k + 1)) ((run c).t (k + 1)) := by
      unfold TowerData.ofSlow
      constructor
      · linarith [div_nonneg hs.1 (hϖ c).le]
      · have h2 : s / (run c).varpiS k ≤ (run c).slow k ((run c).t (k + 1)) / (run c).varpiS k :=
          div_le_div_of_nonneg_right hs.2 (hϖ c).le
        rw [hslowE c, mul_div_cancel_left₀ _ (hϖ c).ne'] at h2; linarith
    have hsu : (run c).slow k ((run c).ofSlow k s) = s := by
      rw [hslowE c]
      unfold TowerData.ofSlow
      rw [add_sub_cancel_left, mul_div_assoc', mul_div_cancel_left₀ _ (hϖ c).ne']
    have htin : (run c).tIn (k + 1) ≤ (run c).t (k + 1) := by
      unfold TowerData.tIn
      rw [Nat.add_sub_cancel, ((hrun c).agrees.times k le_rfl).1]
      exact htk1 c
    have hσ : ((run c).bg (k + 1) ((run c).t (k + 1))).sigma κ =
        Real.sqrt (κ * (run c).Aflat4 (k + 1)) := by
      have hAf : ((run c).bg (k + 1) ((run c).t (k + 1))).Aflat = (run c).Aflat4 (k + 1) := by
        simp only [TowerData.Aflat4, TowerData.Glt, Background.Aflat, Background.G, TowerData.bg,
            min_self, min_eq_left htin]
      unfold Background.sigma; rw [hAf]
    have h1 := heps1 _ huI
    have h23 := heps23 _ huI
    dsimp only at h23
    rw [hσ] at h23
    obtain ⟨-, Λf, ηf, -, -, -, hbnd, hid⟩ := hsweep
    obtain ⟨hΛ, hη⟩ := hid _ huI
    rw [hsu] at hΛ hη
    have hb := hbnd _ huI
    change |(run c).Agrad k ((run c).ofSlow k s) / (run c).Agrad k ((run c).manStart (k + 1)) - 1| ≤
        0.0015 ∧ _ ∧ _ ∧ _ ∧ _
    rw [← hΛ, ← hη]
    rcases Nat.lt_or_ge k 2 with hk1 | hk2
    · have hk1' : k = 1 := by omega
      exact ⟨(h1.1 hk1').trans (by norm_num), (h23.1 hk1').1.trans (by norm_num),
        (h23.1 hk1').2.trans (by norm_num), (hb.1 hk1').1.trans (by norm_num),
        (hb.1 hk1').2.trans (by norm_num)⟩
    · exact ⟨(h1.2 hk2).trans (by norm_num), (h23.2 hk2).1.trans (by norm_num),
        (h23.2 hk2).2.trans (by norm_num), (hb.2 hk2).1.trans (by norm_num),
        (hb.2 hk2).2.trans (by norm_num)⟩
  have hdress : RunDressed T k run :=
    runDressed_of_bootstrap Cg T k hk hS βnext run hrun hwfk hψ₀ hψ800 hexit hsvc hdp hfloor hΦ
  have hsign := hii_of_W hW Cg T k βnext hk hS run hrun hdress hlevel0
  have hposb := landing_positive_below hW T k hk Cg Cε βnext run hrun hdress hrec
  obtain ⟨cstar, hD', hzero, hfirst⟩ := theoremH_select k run hcont hsign hposb
  have hr := hrun cstar
  have hlam : ((run cstar).P (k + 1)).Λ =
      Real.log ((run cstar).growth (k + 1) ((run cstar).t (k + 1))) := hr.lam
  obtain ⟨ε, hε, hover, hsmooth, hrecε⟩ := hext cstar
  have habs10 := (hboot cstar).2.2.2.2.1
  have hΩ0 : (run cstar).Omega k ((run cstar).manStart (k + 1)) = 0 :=
    (lever_shear_zero_on_window Cg Cε T k hk hS βnext cstar (run cstar) hr
      (fun s hs ↦ hrec cstar s ⟨hs.1, hs.2.trans (hms cstar)⟩) _ ⟨hr.tD_gt.1.le, le_rfl⟩).2.2.1
  have hman : |(run cstar).Agrad k ((run cstar).t (k + 1)) / (run cstar).Agrad k
      ((run cstar).manStart (k + 1)) - 1| ≤ 0.0014 ∧
      (run cstar).khat k ((run cstar).t (k + 1)) ∈ Icc (0.991 : ℝ) 1.002 ∧
      (run cstar).Omega k ((run cstar).manStart (k + 1)) = 0 :=
    ⟨(hcd cstar).2.2.2.2.2.1 _ ⟨hms cstar, le_rfl⟩,
      (hcd cstar).2.2.2.2.2.2.1 _ ⟨hms cstar, le_rfl⟩, hΩ0⟩
  have htauland : (run cstar).tauTilt k ((run cstar).t (k + 1)) =
      Real.arctan ((run cstar).psi0 (k + 1) / (run cstar).childC k ((run cstar).t (k + 1))) := by
    obtain ⟨ψref, href0, hrefd, hexc⟩ := hr.manoeuvre
    obtain ⟨-, c₀, Θ₀, w, hbox, d, hd, -, -, M, hMD, htraj⟩ := hdress cstar
    obtain ⟨hϖc, hSD, hof, -⟩ :=
      landing_positive_below_aux_dict T (run cstar) k cstar βnext hr M hMD htraj
    have hψ : 0 < (run cstar).psi0 (k + 1) := hbox.1.ψ₀_pos
    obtain ⟨sv, σv, hsv, -, -, -, h4, h5⟩ := hexc
    obtain ⟨⟨R₀, -, -, K₀, hs4, -, -⟩, -⟩ :=
      (hrec cstar ((run cstar).t (k + 1)) ⟨htk1 cstar, le_rfl⟩).2.2.1 k hk le_rfl
    obtain ⟨ψref₂, pe₂, h21, h22, h23, h24, -⟩ := (hcd cstar).2.2.2.2.1
    have hpe : ∃ ψref' : ℝ → ℝ, ψref' ((run cstar).manStart (k + 1)) =
        (run cstar).ψ ((run cstar).manStart (k + 1)) ∧
        (∀ t' ∈ Icc ((run cstar).manStart (k + 1)) ((run cstar).t (k + 1)),
          HasDerivWithinAt ψref' (-((run cstar).Strue k t'))
            (Icc ((run cstar).manStart (k + 1)) ((run cstar).t (k + 1))) t') ∧
        ∀ t' ∈ Icc ((run cstar).manStart (k + 1)) ((run cstar).t (k + 1)), |(run cstar).ψ t' -
          ψref' t'| < Real.pi / 2 := by
      refine ⟨ψref₂, h21, h22, fun t' ht' ↦ ?_⟩
      have hsl : (run cstar).slow k t' ∈ Icc 0 ((run cstar).slow k ((run cstar).t (k + 1))) := by
        rw [hslowE, hslowE]
        exact ⟨mul_nonneg hϖc.le (by linarith [ht'.1]),
            mul_le_mul_of_nonneg_left (by linarith [ht'.2]) hϖc.le⟩
      obtain ⟨hp0, hp1⟩ := h24 _ hsl
      have hψle : (run cstar).psi0 (k + 1) ≤ 1 / 800 := (hdress cstar).1
      rw [h23 t' ht', add_sub_cancel_left, abs_of_nonneg hp0]
      linarith [Real.pi_gt_three]
    have htilt :=
      (lever_tilt_eq_excursion T (run cstar) k hk cstar βnext ((run cstar).t (k + 1))
          (hpr cstar) Cg hS
      hs4.wf hpe).2.2.2 (hms cstar) ψref href0 hrefd _ ⟨hms cstar, le_rfl⟩
    have hSD0 : 0 ≤ (run cstar).slow k ((run cstar).t (k + 1)) := by rw [h5]; linarith [cstar.pos]
    have hpe1 := h4 _ hSD0
    beta_reduce at hpe1
    rw [← hSD, hof] at hpe1
    rw [htilt, hpe1, hSD, h5]
    unfold ReducedSystem.flatRealizedControl
    rw [ite_eq_right (by linarith [cstar.pos]), ite_eq_left le_rfl]
    unfold ReducedSystem.flatOverTiltControl ReducedSystem.flatBeta ReducedSystem.flatHump
    have hDu : 1 ≤ (sv + cstar.D - sv) / ReducedSystem.u0 := by
      unfold ReducedSystem.u0; rw [le_div_iff₀ (by norm_num)]; have := hD'.1; linarith
    rw [ReducedSystem.flatStep_of_one_le _ hDu,
        show (sv + cstar.D - sv - cstar.D + ReducedSystem.u0) / ReducedSystem.u0 = 1 by
      unfold ReducedSystem.u0; field_simp; ring, ReducedSystem.flatStep_of_one_le 1 le_rfl]
    have hC : (run cstar).childC k ((run cstar).ofSlow k (sv + cstar.D)) =
        (run cstar).childC k ((run cstar).t (k + 1)) := by
      rw [← h5, ← hSD, hof]
    beta_reduce
    rw [hC]
    have hψne : (run cstar).psi0 (k + 1) ≠ 0 := hψ.ne'
    field_simp
    ring_nf
  obtain ⟨hwhat0, hclock, hdeltaW, hstretchW, hslowW, hdur, hvert, hDstar, hstretch42, hDsmall⟩ :=
    theoremH_landing_in_W hW T k hk Cg Cε hS βnext run hrun hdress cstar hzero hfirst
      hrec hman htauland
  have hvert0 : (run cstar).xiN (k + 1) ((run cstar).t (k + 1)) 0 = 0 := by
    rw [hvert.1]; simp [e]
  have hA4 : 0 < (run cstar).Aflat4 (k + 1) :=
    chain_drive_man_budget_aux_aflat4 NStar Cg Cε Nrow Kexp T k βnext hD cstar
      (run cstar) _ (hpr cstar)
  have hsig : Real.exp (-0.0033) * ((run cstar).varpiS k / (run cstar).psi0 (k + 1)) ≤
      Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) ∧
      Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) ≤
        Real.exp 1e-6 * ((run cstar).varpiS k / (run cstar).psi0 (k + 1)) := by
    obtain ⟨-, h4, hlo, -, hAf⟩ := chain_drive_window_aux_G NStar Cg Cε Nrow Kexp T k βnext hD
      cstar (run cstar) _ (hpr cstar) _ ⟨htk1 cstar, le_rfl⟩ (hrec3 cstar)
      ((run cstar).manStart (k + 1)) ⟨hr.tD_gt.1.le, le_min (hms cstar) le_rfl⟩
    obtain ⟨-, -, -, -, hup, -⟩ := (hcw cstar).2.2.2 (hms cstar)
    obtain ⟨hsc1, -, -, -⟩ :=
      TowerEstimates.TowerData.agrees_scalars T (run cstar) k hr.agrees hSR.t_mono
    rw [← (hsc1 k le_rfl).2.2.2.2.1] at hup
    set Ag := (run cstar).Agrad k ((run cstar).manStart (k + 1))
    have hs : (run cstar).varpiS k / (run cstar).psi0 (k + 1) = Real.sqrt (κ * Ag) := by
      unfold TowerData.varpiS; rw [mul_div_cancel_left₀ _ (hψ₀ cstar).ne']
    obtain ⟨h4lo, h4hi⟩ := abs_le.1 h4
    have hκAg : 0 ≤ κ * Ag := mul_nonneg hκ.le ((mul_pos (Real.exp_pos _) hAf).le.trans hlo)
    have hAfl : Real.exp (-0.0064) * Ag ≤ (run cstar).Aflat k := by
      have := mul_le_mul_of_nonneg_left hup (Real.exp_pos (-0.0064)).le
      rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
    have hAfu : (run cstar).Aflat k ≤ Real.exp 1e-6 * Ag := by
      have := mul_le_mul_of_nonneg_left hlo (Real.exp_pos 1e-6).le
      rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
    have e1 : Real.exp (-0.0033) ^ 2 ≤ (1 - 3.8e-9) * Real.exp (-0.0064) := by cega
    have e2 : (1 + 3.8e-9 : ℝ) ≤ Real.exp 1e-6 := by cega
    rw [hs]
    constructor
    · rw [Real.le_sqrt (by positivity) (mul_nonneg hκ.le (by linarith)), mul_pow, Real.sq_sqrt hκAg]
      calc Real.exp (-0.0033) ^ 2 * (κ * Ag) ≤ (1 - 3.8e-9) * Real.exp (-0.0064) * (κ * Ag) :=
            mul_le_mul_of_nonneg_right e1 hκAg
        _ = κ * ((1 - 3.8e-9) * (Real.exp (-0.0064) * Ag)) := by ring
        _ ≤ κ * (run cstar).Aflat4 (k + 1) := mul_le_mul_of_nonneg_left (by
            linarith [mul_le_mul_of_nonneg_left hAfl (by norm_num : (0 : ℝ) ≤ 1 - 3.8e-9)]) hκ.le
    · have h := mul_le_mul e2 hAfu hAf.le (Real.exp_pos 1e-6).le
      calc Real.sqrt (κ * (run cstar).Aflat4 (k + 1))
          ≤ Real.sqrt (Real.exp 1e-6 ^ 2 * (κ * Ag)) := Real.sqrt_le_sqrt (by
            calc κ * (run cstar).Aflat4 (k + 1) ≤ κ * (Real.exp 1e-6 * (Real.exp 1e-6 * Ag)) :=
                  mul_le_mul_of_nonneg_left (by linarith) hκ.le
              _ = Real.exp 1e-6 ^ 2 * (κ * Ag) := by ring)
        _ = Real.exp 1e-6 * Real.sqrt (κ * Ag) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
  obtain ⟨tv, htv1, htv2, hhab⟩ :=
    hab_of_selected_run Cg Cε T k hk hS βnext run hrun hdress cstar hW (hrec cstar)
    hvert0 hDstar hDsmall hwhat0 hA4 hsig (hwf cstar) (fun u hu ↦ (hcd cstar).2.2.2.2.2.2.1 u hu)
    (theoremH_aux_betaex NStar Cg Cε Nrow Kexp T k βnext hD run hrun hdress cstar (hrec cstar))
    (theoremH_aux_win NStar Cg Cε Nrow Kexp T k βnext hD run hrun cstar (hrec cstar) (hwf cstar))
  have hamp := child_amp_of_hab (run cstar) k _ _ tv hhab (hr.kin (k + 1) (by omega) le_rfl) hlam
  obtain ⟨Rc, hKc⟩ := hr.kin (k + 1) (by omega) le_rfl
  have htIn : (run cstar).tIn (k + 1) = T.t k := by
    unfold TowerData.tIn; rw [Nat.add_sub_cancel]; exact (hr.agrees.times k le_rfl).1
  have hgrR : ∀ s ∈ Icc ((run cstar).tIn (k + 1)) ((run cstar).t (k + 1)), Rc.growth s =
      (run cstar).growth (k + 1) s :=
    fun s hs ↦ by
      change Rc.Rhat s ((run cstar).tIn (k + 1)) (e 0) 0 =
          (run cstar).Rhat (k + 1) s ((run cstar).tIn (k + 1)) (e 0) 0
      rw [hKc.Rhat_eq ((run cstar).tIn (k + 1)) ⟨le_rfl, hs.1.trans hs.2⟩ s hs]
  have hGmonoR : MonotoneOn Rc.growth (Icc ((run cstar).tIn (k + 1)) ((run cstar).t (k + 1))) := by
    obtain ⟨hab, hsel⟩ := hhab Rc hKc
    have h1 : (run cstar).tIn (k + 1) ≤ tv := hab.times.1.le
    have h2 : tv ≤ (run cstar).t (k + 1) := hab.times.2.1.le
    rw [← Icc_union_Icc_eq_Icc h1 h2]
    exact (Layer.propagator_growth_le_before_tv Rc _ _ tv _ _ hab).2.1.union_right hsel.mono
      (isGreatest_Icc h1) (isLeast_Icc h2)
  have hGmono : MonotoneOn ((run cstar).growth (k + 1))
      (Icc ((run cstar).tIn (k + 1)) ((run cstar).t (k + 1))) :=
    fun a ha b hb hab' ↦ by rw [← hgrR a ha, ← hgrR b hb]; exact hGmonoR ha hb hab'
  have hgain : 0.634 * T.rho k ^ (1 / 2 : ℝ) ≤ ((run cstar).P (k + 1)).Λ := by
    rw [hlam]
    have hmono : MonotoneOn ((run cstar).growth (k + 1))
        (Icc ((run cstar).manStart (k + 1)) ((run cstar).t (k + 1))) :=
      hGmono.mono (Icc_subset_Icc (by rw [htIn]; exact hr.tD_gt.1.le) le_rfl)
    exact window_gain_lower_parked (run cstar) k (T.rho k) (hwg cstar).1 (hwg cstar).2.1
        hmono (hms cstar)
  have hsc := child_gauge_scalars NStar Cg Cε Nrow Kexp T k βnext hD run hrun cstar
      hgain (hboot cstar)
  have hCR : 0 < Real.exp 3 * (30 / (run cstar).psi0 (k + 1) ^ 2) ∧
      2 * (Real.exp 3 * (30 / (run cstar).psi0 (k + 1) ^ 2)) ≤
        ((run cstar).P (k + 1)).gauge (Cg βnext) ∧
      (run cstar).H1m (k + 1) (Real.exp 3 * (30 / (run cstar).psi0 (k + 1) ^ 2))
        ((run cstar).t (k + 1)) := by
    have hψ2 : 0 < (run cstar).psi0 (k + 1) ^ 2 := pow_pos (hψ₀ cstar) 2
    have h30 : 0 < 30 / (run cstar).psi0 (k + 1) ^ 2 := div_pos (by norm_num) hψ2
    have he3 : Real.exp 3 ≤ 21 := by cega
    have h1le : 1 ≤ 30 / (run cstar).psi0 (k + 1) ^ 2 := by
      rw [le_div_iff₀ hψ2]
      have := hsc.2.1.2
      nlinarith only [this, hψ₀ cstar]
    have h30ge : Real.exp 3 ≤ Real.exp 3 * (30 / (run cstar).psi0 (k + 1) ^ 2) :=
      le_mul_of_one_le_right (Real.exp_pos 3).le h1le
    have h30le : 30 / (run cstar).psi0 (k + 1) ^ 2 ≤
        Real.exp 3 * (30 / (run cstar).psi0 (k + 1) ^ 2) :=
      le_mul_of_one_le_left h30.le (Real.one_le_exp (by norm_num))
    refine ⟨mul_pos (Real.exp_pos 3) h30, ?_, ?_⟩
    · have hg : 2500 / (run cstar).psi0 (k + 1) ^ 2 ≤ ((run cstar).P (k + 1)).gauge (Cg βnext) :=
        hsc.2.2.1
      refine le_trans ?_ hg
      rw [show 2 * (Real.exp 3 * (30 / (run cstar).psi0 (k + 1) ^ 2)) =
          (60 * Real.exp 3) / (run cstar).psi0 (k + 1) ^ 2 by ring]
      exact div_le_div_of_nonneg_right (by linarith only [he3]) hψ2.le
    · intro s hs u hu
      obtain ⟨hab, hsel⟩ := hhab Rc hKc
      have hs' : s ∈ Icc ((run cstar).tIn (k + 1)) ((run cstar).t (k + 1)) := ⟨hs.1, hs.2⟩
      have hu' : u ∈ Icc ((run cstar).tIn (k + 1)) ((run cstar).t (k + 1)) :=
        ⟨hs.1.trans hu.1, hu.2⟩
      rw [← hKc.Rhat_eq s hs' u hu', ← hgrR s hs', ← hgrR u hu']
      have hgu := hab.growth_pos u hu'
      have hgs := hab.growth_pos s hs'
      have hσ := hab.sigma_pos
      set s₂ := (run cstar).tIn (k + 1) +
          2 / ((run cstar).bg (k + 1) ((run cstar).t (k + 1))).sigma κ with hs₂def
      rcases le_or_gt s₂ s with h2s | hs2
      · exact (Layer.propagator_growth_le Rc _ _ tv _ _ hab hsel s u h2s hu.1 hu.2).1.trans
            (mul_le_mul_of_nonneg_right h30le hgu.le)
      · rcases le_or_gt u s₂ with hu2 | h2u
        · have hR := Layer.norm_rhat_le_burnin Rc _ _ tv _ _ hab s u hs.1 hu.1 hu2 hu.2
          have hg : Rc.growth s ≤ Rc.growth u := hGmonoR hs' hu' hu.1
          calc ‖Rc.Rhat u s‖ * Rc.growth s ≤
                Real.exp 3 * Rc.growth u := mul_le_mul hR hg hgs.le (Real.exp_pos 3).le
            _ ≤ Real.exp 3 * (30 / (run cstar).psi0 (k + 1) ^ 2) * Rc.growth u :=
              mul_le_mul_of_nonneg_right h30ge hgu.le
        · have hs₂' : s₂ ∈ Icc ((run cstar).tIn (k + 1)) ((run cstar).t (k + 1)) :=
            ⟨le_add_of_nonneg_right (div_nonneg (by norm_num) hσ.le), h2u.le.trans hu.2⟩
          have hcoc :=
            Layer.linPropagator_cocycle _ _ _
              (Layer.continuousOn_sigma_ampGen Rc hab.cont.1 hab.cont.2)
                Rc.Rhat Rc.prop
            s hs' s₂ hs₂' u hu'
          have hR1 := Layer.norm_rhat_le_burnin Rc _ _ tv _ _ hab s s₂ hs.1 hs2.le le_rfl hs₂'.2
          have hR2 := (Layer.propagator_growth_le Rc _ _ tv _ _ hab hsel s₂ u le_rfl h2u.le hu.2).1
          have hg : Rc.growth s ≤ Rc.growth s₂ := hGmonoR hs' hs₂' hs2.le
          have hn := norm_nonneg (Rc.Rhat u s₂)
          rw [← hcoc]
          calc ‖(Rc.Rhat u s₂).comp (Rc.Rhat s₂ s)‖ * Rc.growth s
              ≤ ‖Rc.Rhat u s₂‖ * ‖Rc.Rhat s₂ s‖ * Rc.growth s :=
                mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) hgs.le
            _ = ‖Rc.Rhat u s₂‖ * (‖Rc.Rhat s₂ s‖ * Rc.growth s) := by ring
            _ ≤ ‖Rc.Rhat u s₂‖ * (Real.exp 3 * Rc.growth s₂) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hR1 hg hgs.le (Real.exp_pos 3).le) hn
            _ = Real.exp 3 * (‖Rc.Rhat u s₂‖ * Rc.growth s₂) := by ring
            _ ≤ Real.exp 3 * (30 / (run cstar).psi0 (k + 1) ^ 2 * Rc.growth u) :=
              mul_le_mul_of_nonneg_left hR2 (Real.exp_pos 3).le
            _ = Real.exp 3 * (30 / (run cstar).psi0 (k + 1) ^ 2) * Rc.growth u := by ring
  obtain ⟨hbudS, -, -, hτS, -⟩ := hMB cstar
  have hstrain := stage_strain_bound NStar Cg Cε Nrow Kexp T k βnext hD cstar (run cstar) _ hover _
    ⟨htk1 cstar, by linarith⟩ (hrec cstar) (hstretch42.trans (by norm_num))
      (helapsed cstar) (hwf cstar)
    (hcross cstar) (fun _ ↦ hbudS) hτS (fun u hu ↦ ((hcd cstar).2.2.2.2.2.2.1 u hu).1)
      (hboot cstar).2.2.2.2.2.1
  have hkhat_all : ∀ u ∈ Icc (T.t k) ((run cstar).t (k + 1)), (run cstar).khat k u ∈
      Icc (0.991 : ℝ) 1.002 := by
    intro u hu
    rcases le_or_gt u ((run cstar).manStart (k + 1)) with h1 | h1
    · obtain ⟨-, -, -, -, -, -, -, hk1, hk2⟩ := (hcw cstar).1 u ⟨hu.1, le_min hu.2 h1⟩
      exact ⟨by linarith, by linarith⟩
    · exact (hcd cstar).2.2.2.2.2.2.1 u ⟨h1.le, hu.2⟩
  have hcap : ∀ u ∈ Icc (T.t k) ((run cstar).t (k + 1)), |(run cstar).childC k u| ≤ 6.4 := by
    have hcapM : ∀ u ∈ Icc ((run cstar).manStart (k + 1)) ((run cstar).t (k + 1)),
        (run cstar).childC k u ≤ 32 / 5 :=
      chain_drive_man_cap NStar Cg Cε Nrow Kexp T k βnext hD cstar (run cstar) _ (hpr cstar) _
        ⟨htk1 cstar, le_rfl⟩ (helapsed cstar) (hov cstar) (hrec3 cstar) (hwf cstar)
          (hcross cstar) (hms cstar)
    intro u hu
    rcases le_or_gt u ((run cstar).manStart (k + 1)) with h1 | h1
    · obtain ⟨-, -, -, -, -, hz1, hz2, -, -⟩ := (hcw cstar).1 u ⟨hu.1, le_min hu.2 h1⟩
      have hC : (run cstar).childC k u = (run cstar).psi0 (k + 1) * (run cstar).childZ k u := by
        unfold TowerData.childZ; rw [mul_div_cancel₀ _ (hψ₀ cstar).ne']
      rw [hC, abs_le]
      constructor <;> nlinarith only [hz1, hz2, hψ₀ cstar, hψ800 cstar]
    · have hfl := (hcd cstar).2.2.2.2.2.2.2.2.1 u ⟨h1.le, hu.2⟩
      rw [abs_le]
      exact ⟨by linarith only [hfl], by linarith only [hcapM u ⟨h1.le, hu.2⟩]⟩
  have hr_lev : ∀ u ∈ Icc (T.t k) ((run cstar).t (k + 1)),
      ∀ v ∈ Icc (T.t k) ((run cstar).t (k + 1)),
      ‖(run cstar).xiN k u‖ ≤ Real.exp 0.01 * ‖(run cstar).xiN k v‖ := by
    have hws : ∀ s ∈ Icc (T.t k) (min ((run cstar).t (k + 1)) ((run cstar).manStart (k + 1))),
        Real.exp (-1.4e-5) * ‖(run cstar).xiN k (T.t k)‖ ≤ ‖(run cstar).xiN k s‖ ∧
          ‖(run cstar).xiN k s‖ ≤ Real.exp 0.00634 * ‖(run cstar).xiN k (T.t k)‖ :=
      chain_drive_window_stretch NStar Cg Cε Nrow Kexp T k βnext hD cstar (run cstar)
        _ (hpr cstar) _
        ⟨htk1 cstar, le_rfl⟩ (hrec3 cstar) (hwf cstar)
    have hwlo : (0.999986 : ℝ) ≤ Real.exp (-1.4e-5) := by cega
    have hwhi : Real.exp (0.00634 : ℝ) ≤ 1.0063802 := by cega
    have hwsN : ∀ s ∈ Icc (T.t k) (min ((run cstar).t (k + 1)) ((run cstar).manStart (k + 1))),
        0.999986 * ‖(run cstar).xiN k (T.t k)‖ ≤ ‖(run cstar).xiN k s‖ ∧
          ‖(run cstar).xiN k s‖ ≤ 1.0063802 * ‖(run cstar).xiN k (T.t k)‖ := fun s hs ↦
      ⟨(mul_le_mul_of_nonneg_right hwlo (norm_nonneg _)).trans (hws s hs).1,
        (hws s hs).2.trans (mul_le_mul_of_nonneg_right hwhi (norm_nonneg _))⟩
    have hN : 0 < (run cstar).N k := by
      unfold TowerData.N; rw [ite_eq_right (by omega)]; exact Real.exp_pos _
    have hA : ∀ w, (run cstar).Agrad k w =
        |(run cstar).Theta k w| * ((run cstar).N k * ‖(run cstar).xiN k w‖) := by
      intro w; unfold TowerData.Agrad TowerData.xi; rw [norm_smul, Real.norm_of_nonneg hN.le]
    have hamp := (hcar cstar _ ⟨htk1 cstar, le_rfl⟩).2.2.2.2.1 k hk le_rfl
    have hΘtk : 0 < |(run cstar).Theta k ((run cstar).t k)| := by
      rw [abs_pos]; intro h0
      have h := (hamp ((run cstar).t (k + 1)) ⟨htk1 cstar, le_rfl⟩).1
      rw [h0, div_zero] at h
      exact absurd h (not_le.2 (Real.exp_pos _))
    have helo : (1 : ℝ) - 2e-8 ≤ Real.exp (-2e-8) := by cega
    have hehi : Real.exp (2e-8 : ℝ) ≤ 1 + 3e-8 := by cega
    have hΘr : ∀ w ∈ Icc (T.t k) ((run cstar).t (k + 1)),
        (1 - 2e-8) * |(run cstar).Theta k ((run cstar).t k)| ≤ |(run cstar).Theta k w| ∧
          |(run cstar).Theta k w| ≤ (1 + 3e-8) * |(run cstar).Theta k ((run cstar).t k)| := by
      intro w hw
      obtain ⟨h1, h2⟩ := hamp w hw
      have hq : (run cstar).Theta k w =
          ((run cstar).Theta k w / (run cstar).Theta k ((run cstar).t k)) *
          (run cstar).Theta k ((run cstar).t k) := by rw [div_mul_cancel₀ _ (abs_pos.1 hΘtk)]
      rw [hq, abs_mul, abs_of_pos (lt_of_lt_of_le (Real.exp_pos _) h1)]
      exact ⟨mul_le_mul_of_nonneg_right (helo.trans h1) hΘtk.le,
          mul_le_mul_of_nonneg_right (h2.trans hehi) hΘtk.le⟩
    have hcond1 := (hrec cstar _ ⟨htk1 cstar, le_rfl⟩).1
    have hwinA := stepFacts_suppliers_aux_sc_window hcond1 ((run cstar).manStart (k + 1))
        ⟨hr.tD_gt.1.le, hms cstar⟩
    obtain ⟨hsc1, -, -, -⟩ :=
      TowerEstimates.TowerData.agrees_scalars T (run cstar) k hr.agrees hSR.t_mono
    have hAf : 0 < (run cstar).Aflat k := by
      rw [(hsc1 k le_rfl).2.2.2.2.1]; exact hSR.Aflat_pos k le_rfl
    have hAms : 0 < (run cstar).Agrad k ((run cstar).manStart (k + 1)) :=
      (div_pos_iff_of_pos_right hAf).1 (lt_of_lt_of_le (Real.exp_pos _) hwinA.1)
    have hζ := (hcd cstar).2.2.2.2.2.1
    have htk' : (run cstar).t k = T.t k := (hr.agrees.times k le_rfl).1
    rw [htk'] at hΘr hΘtk
    have hmsW : (run cstar).manStart (k + 1) ∈
        Icc (T.t k) (min ((run cstar).t (k + 1)) ((run cstar).manStart (k + 1))) :=
      ⟨hr.tD_gt.1.le, le_min (hms cstar) le_rfl⟩
    obtain ⟨hms1, hms2⟩ := hwsN _ hmsW
    have hbound : ∀ w ∈ Icc (T.t k) ((run cstar).t (k + 1)),
        0.9986 * 0.999986 * (1 - 2e-8) / (1 + 3e-8) * ‖(run cstar).xiN k (T.t k)‖ ≤
          ‖(run cstar).xiN k w‖ ∧
          ‖(run cstar).xiN k w‖ ≤ 1.0014 * 1.0063802 * (1 + 3e-8) / (1 - 2e-8) *
            ‖(run cstar).xiN k (T.t k)‖ := by
      intro w hw
      have hn0 := norm_nonneg ((run cstar).xiN k (T.t k))
      rcases le_or_gt w ((run cstar).manStart (k + 1)) with hwm | hwm
      · obtain ⟨h1, h2⟩ := hwsN w ⟨hw.1, le_min hw.2 hwm⟩
        constructor
        · exact le_trans (mul_le_mul_of_nonneg_right (by norm_num) hn0) h1
        · exact h2.trans (mul_le_mul_of_nonneg_right (by norm_num) hn0)
      · have hwI : w ∈ Icc ((run cstar).manStart (k + 1)) ((run cstar).t (k + 1)) := ⟨hwm.le, hw.2⟩
        obtain ⟨hz1, hz2⟩ := abs_le.1 (hζ w hwI)
        have hlo := (le_div_iff₀ hAms).1 (by linarith only [hz1] : (0.9986 : ℝ) ≤
          (run cstar).Agrad k w / (run cstar).Agrad k ((run cstar).manStart (k + 1)))
        have hhi := (div_le_iff₀ hAms).1 (by linarith only [hz2] : (run cstar).Agrad k w /
          (run cstar).Agrad k ((run cstar).manStart (k + 1)) ≤ 1.0014)
        rw [hA w, hA ((run cstar).manStart (k + 1))] at hlo hhi
        obtain ⟨hrw1, hrw2⟩ := hΘr w hw
        obtain ⟨hrm1, hrm2⟩ := hΘr _ ⟨hr.tD_gt.1.le, hms cstar⟩
        set Θ0 := |(run cstar).Theta k (T.t k)| with hΘ0def
        set nw := ‖(run cstar).xiN k w‖
        set nm := ‖(run cstar).xiN k ((run cstar).manStart (k + 1))‖
        set n0 := ‖(run cstar).xiN k (T.t k)‖
        set N := (run cstar).N k
        have hnw := norm_nonneg ((run cstar).xiN k w)
        have hNΘ : 0 < N * Θ0 := mul_pos hN hΘtk
        constructor
        · rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 1 + 3e-8)]
          refine le_of_mul_le_mul_left ?_ hNΘ
          calc N * Θ0 * (0.9986 * 0.999986 * (1 - 2e-8) * n0)
              = 0.9986 * ((1 - 2e-8) * Θ0 * (N * (0.999986 * n0))) := by ring
            _ ≤ 0.9986 * (|(run cstar).Theta k ((run cstar).manStart (k + 1))| * (N * nm)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hrm1 (mul_le_mul_of_nonneg_left hms1 hN.le)
                (by positivity) (abs_nonneg _)) (by norm_num)
            _ ≤ |(run cstar).Theta k w| * (N * nw) := hlo
            _ ≤ (1 + 3e-8) * Θ0 * (N * nw) := mul_le_mul_of_nonneg_right hrw2 (by positivity)
            _ = N * Θ0 * (nw * (1 + 3e-8)) := by ring
        · rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 1 - 2e-8)]
          refine le_of_mul_le_mul_left ?_ hNΘ
          calc N * Θ0 * (nw * (1 - 2e-8)) = (1 - 2e-8) * Θ0 * (N * nw) := by ring
            _ ≤ |(run cstar).Theta k w| * (N * nw) :=
              mul_le_mul_of_nonneg_right hrw1 (by positivity)
            _ ≤ 1.0014 * (|(run cstar).Theta k ((run cstar).manStart (k + 1))| * (N * nm)) := hhi
            _ ≤ 1.0014 * ((1 + 3e-8) * Θ0 * (N * (1.0063802 * n0))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hrm2 (mul_le_mul_of_nonneg_left hms2 hN.le)
                (by positivity) (by positivity)) (by norm_num)
            _ = N * Θ0 * (1.0014 * 1.0063802 * (1 + 3e-8) * n0) := by ring
    intro u hu v hv
    obtain ⟨-, hU⟩ := hbound u hu
    obtain ⟨hL, -⟩ := hbound v hv
    have he : (1.0014 * 1.0063802 * (1 + 3e-8) / (1 - 2e-8)) /
        (0.9986 * 0.999986 * (1 - 2e-8) / (1 + 3e-8)) ≤ Real.exp 0.01 := by cega
    calc ‖(run cstar).xiN k u‖ ≤ 1.0014 * 1.0063802 * (1 + 3e-8) / (1 - 2e-8) *
          ‖(run cstar).xiN k (T.t k)‖ := hU
      _ = (1.0014 * 1.0063802 * (1 + 3e-8) / (1 - 2e-8)) /
          (0.9986 * 0.999986 * (1 - 2e-8) / (1 + 3e-8)) *
            (0.9986 * 0.999986 * (1 - 2e-8) / (1 + 3e-8) * ‖(run cstar).xiN k (T.t k)‖) := by ring
      _ ≤ Real.exp 0.01 * ‖(run cstar).xiN k v‖ :=
        mul_le_mul he hL (by positivity) (Real.exp_pos _).le
  have hlin : (run cstar).epsJ Cε k * (run cstar).sigmaFlat k * ((run cstar).t (k + 1) - T.t k) ≤
      1e-3 * (run cstar).psi0 (k + 1) := by
    have hbud := lever_cross_budget NStar Cg Cε Nrow Kexp T k βnext hD
    obtain ⟨hsc1, hsc2, -, -⟩ :=
      TowerEstimates.TowerData.agrees_scalars T (run cstar) k hr.agrees hSR.t_mono
    have hε : (run cstar).epsJ Cε k = T.epsJ Cε k := by
      obtain ⟨-, -, hP, hN, -⟩ := hsc1 k le_rfl
      unfold TowerData.epsJ TowerData.gaugeJ; rw [hP, hN]
    have hσ : (run cstar).sigmaFlat k = T.sigmaFlat k := (hsc1 k le_rfl).2.2.2.2.2.2.2.1
    have hε0 : 0 ≤ (run cstar).epsJ Cε k := (habs10.2.1 k le_rfl).1
    obtain ⟨-, hsz2, -, -, -⟩ := TowerEstimates.TowerData.schedule_sizes (run cstar) k Cg
      (state_transport Cg T (run cstar) k hr.agrees hS)
    have hS0 : 0 ≤ (run cstar).psi0Sched (k + 1) := (hsz2 (k + 1) (by omega) le_rfl).1.le
    have hψlo : Real.exp (-0.05) * T.psi0Sched (k + 1) ≤ (run cstar).psi0 (k + 1) := by
      rw [← (hsc2 (k + 1) le_rfl).2]
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by norm_num)) hS0).trans
        (hψsched cstar).2.1
    have hεσ0 : 0 ≤ T.epsJ Cε k * T.sigmaFlat k := by
      rw [← hε, ← hσ]; exact mul_nonneg hε0 (Real.sqrt_nonneg _)
    rw [hε, hσ]
    calc T.epsJ Cε k * T.sigmaFlat k * ((run cstar).t (k + 1) - T.t k)
        ≤ T.epsJ Cε k * T.sigmaFlat k * T.varsigma k := mul_le_mul_of_nonneg_left hdur hεσ0
      _ ≤ 1e-3 * (Real.exp (-0.05) * T.psi0Sched (k + 1)) := hbud
      _ ≤ 1e-3 * (run cstar).psi0 (k + 1) := mul_le_mul_of_nonneg_left hψlo (by norm_num)
  have hjet : (∑ i ∈ Finset.range (k + 1), (run cstar).epsJ Cε i * (run cstar).sigmaFlat i) *
      ((run cstar).t (k + 1) - T.t k) ≤ 1e-3 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hlay, -, hεk, -, -, -, hεi, -⟩ :=
      chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD cstar (run cstar)
        _ (hpr cstar) _
        ⟨htk1 cstar, le_rfl⟩ (hrec3 cstar)
    have hσeq : ∀ i ≤ k, (run cstar).sigmaFlat i = T.sigmaFlat i := fun i hi ↦ (hlay i hi).2.2.2.1
    obtain ⟨-, -, hσsum⟩ := TowerEstimates.TowerData.aflat_chain T k hSR.toStateCore
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hlast⟩ :=
      TowerEstimates.TowerData.schedule_sizes T k Cg hS
    have h12 := (hlast k hk le_rfl).2.1
    have hσk1 : 0 ≤ T.sigmaFlat (k - 1) := Real.sqrt_nonneg _
    have hS : ∑ i ∈ Finset.range (k + 1), (run cstar).epsJ Cε i * (run cstar).sigmaFlat i ≤
        (2.7e-8 * (1 + 2e-5) + 1e-5) * T.sigmaFlat (k - 1) := by
      rw [Finset.sum_range_succ]
      have h1 : ∑ i ∈ Finset.range k, (run cstar).epsJ Cε i * (run cstar).sigmaFlat i ≤
          2.7e-8 * ∑ i ∈ Finset.range k, T.sigmaFlat i := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hik : i < k := Finset.mem_range.1 hi
        rw [hσeq i hik.le]
        exact mul_le_mul_of_nonneg_right (hεi i hik).2 (Real.sqrt_nonneg _)
      have h2 := hσsum k hk (by omega)
      have h3 : (run cstar).epsJ Cε k * (run cstar).sigmaFlat k ≤ 1e-5 * T.sigmaFlat (k - 1) := by
        rw [← hσeq (k - 1) (Nat.sub_le k 1)]; exact hεk
      linarith only [h1, h2, h3]
    have hdur0 : 0 ≤ (run cstar).t (k + 1) - T.t k := by linarith only [htk1 cstar]
    calc (∑ i ∈ Finset.range (k + 1), (run cstar).epsJ Cε i * (run cstar).sigmaFlat i) *
          ((run cstar).t (k + 1) - T.t k)
        ≤ (2.7e-8 * (1 + 2e-5) + 1e-5) * T.sigmaFlat (k - 1) * T.varsigma k :=
          mul_le_mul hS hdur hdur0 (mul_nonneg (by norm_num) hσk1)
      _ = (2.7e-8 * (1 + 2e-5) + 1e-5) * (T.sigmaFlat (k - 1) * T.varsigma k) := by ring
      _ ≤ (2.7e-8 * (1 + 2e-5) + 1e-5) * 1.2 := mul_le_mul_of_nonneg_left h12 (by norm_num)
      _ ≤ 1e-3 := by norm_num
  obtain ⟨hH2, hL⟩ := child_records NStar Cg Cε Nrow Kexp T k βnext hD cstar (run cstar) _ hover _
    ⟨htk1 cstar, by linarith⟩ (hrec cstar) hstrain hkhat_all hcap (fun _ ↦ hwhat0) le_rfl
      ⟨hψ₀ cstar, hsc.2.1.2.trans (by norm_num)⟩ (hwf cstar)
    hr_lev hlin hjet
  obtain ⟨hgpos, hgain', hNc, hchild, hampR, hjetk1, hkin1, hH1own1, hbirth⟩ :=
    theoremH_child NStar Cg Cε Nrow Kexp T k βnext hD run hrun hBrun cstar hlam
      (hboot cstar) hstretchW
      hgain _ hCR.1 hCR.2.1 hCR.2.2 hH2 hL ⟨tv, htv1, htv2, hhab⟩ hamp ⟨hsc.1, hsc.2.1, hsc.2.2.2⟩
  have hnext := theoremH_state_next NStar Cg Cε Nrow Kexp T k βnext hD run hrun hBrun
      hdress cstar hD' hlam
    ε hε hover ⟨hrecε, (hboot cstar).2⟩ hchild hNc hampR hjetk1 hkin1 hH1own1
    ⟨hwhat0, hclock, hdeltaW, hstretchW, hslowW, hdur, hvert⟩ hstrain hbirth ⟨hgpos, hgain'⟩ hsmooth
  obtain ⟨hstate, hesc, hselfrun, hself1, hjetsH⟩ := hnext
  refine ⟨run, hrun, hBrun, hdress, ?_, ?_, hrec, hslot, hdp, huniq, hcont, cstar, hD', hzero,
      hfirst, hNc, hlam, hgpos, hgain', hdur,
    ?_, (hboot cstar).2.1, (hboot cstar).2.2.1, hstate, hselfrun, hself1, hjetsH, hesc, hclock,
      hdeltaW, hstretchW, hslowW⟩
  · intro c t' ht' m hmk
    obtain ⟨hwB, hwC, -⟩ := (hrec c t' ⟨ht'.1, ht'.2.le⟩).1
    rcases Nat.lt_or_ge (m + 1) k with hlt | hge
    · exact hwB m (by omega)
    · have hmk' : m + 1 = k := by omega
      have hcore := hwC m hmk'
      refine ⟨hcore, fun u hu hle ↦ ?_⟩
      exfalso
      have : (run c).t (m + 2) = (run c).t (k + 1) := by rw [show m + 2 = k + 1 by omega]
      linarith [hu.2, ht'.2]
  · intro c t' ht' m hm1 hm2
    obtain ⟨hC, -, hP, -, -⟩ := hrec c t' ⟨ht'.1, ht'.2.le⟩
    obtain ⟨hL', hAb⟩ := hC.2.2.1 m hm1 hm2
    obtain ⟨⟨R, hR, -, K', hs4, hg, hgl⟩, hF⟩ := hP m hm1 hm2
    have htm : ∀ hmk : m + 1 ≤ k, (run c).t (m + 1) = T.t (m + 1) :=
      fun hmk ↦ ((hrun c).agrees.times (m + 1) hmk).1
    exact ⟨hL', fun hmk ↦ by rw [htm hmk]; exact hAb hmk, ⟨R, hR, K', hs4, hg, hgl⟩, hF⟩
  · intro m hm1 hm2
    rcases Nat.lt_or_ge m (k + 1) with hlt | hge
    · have hmono : ∀ i, i ≤ k → T.t i ≤ T.t k :=
        fun i hi ↦ hSR.t_mono.monotoneOn (by simpa using hi) (by simp) hi
      exact childBuiltAt_transport Cg T (run cstar) k hr.agrees m hm1 (by omega) hmono
          (hbuilt m hm1 (by omega))
    · have : m = k + 1 := by omega
      subst this; exact hchild

end Tower
end BoussinesqBlowup
