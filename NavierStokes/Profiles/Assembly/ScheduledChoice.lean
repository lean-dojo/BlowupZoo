/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Profiles.Heat.Extended.HeatedOutgoing
import NavierStokes.Profiles.Terminal.Cone

/-!
# A common scheduled profile below caller-supplied parameter bounds

The construction fixes its parameters in order: the reset constant `K`, then `λ`, then the core
outgoing schedule, then the terminal exponent `h`. `exists_scheduled_core_below` chooses `λ` below
the caller's cap and the reset and rate thresholds, so one core serves every later `h`.
`heightCap` then bounds `h` by `λ/4`, a caller bound, `1/1000` and the terminal release budget.
`exists_scheduled_family_below` gives, for each admissible `h`, a scheduled outgoing profile with
the small terminal tail.
-/

noncomputable section

namespace NavierStokes.ScheduledProfileChoice

open OutgoingProfile (Profile)
open ExtendedHeatedOutgoing (ScheduleBounds)

/-- The reset constant `K` and the core, with `λ` below the caller's cap, are fixed before every
height choice. -/
private theorem exists_scheduled_core_below (P m : ℝ) (hP : 0 < P) (hm : 0 < m)
    (cap : ℝ → ℝ) (hcap : ∀ K : ℝ, 0 < K → 0 < cap K) :
    ∃ (K : ℝ) (core : OutgoingSchedule.Parameters),
      0 < K ∧ core.P = P ∧ core.m = m ∧
      core.wait = 60 * Real.log (1 / core.lam) ∧
      core.lam < cap K ∧ core.lam < 1 / 120 ∧
      ∀ h : ℝ, 0 < h → 2 * h < core.lam →
        ∃ F : Profile, F.data.core = core ∧ F.data.h = h ∧ F.coefficientBound = K ∧
          ScheduleBounds F := by
  obtain ⟨resetLam, K, hresetLam, hK, hreset⟩ := UniformAngularReset.exists_scheduled_reset
  obtain ⟨delta, hdelta, hrate⟩ := PulseAmplitude.exists_rate_threshold
    (CorrectedPulseAmplitude.combinedConstant P m K)
  let lam₀ := min (cap K) (min resetLam (min delta (1 / 120 : ℝ)))
  have hlam₀ : 0 < lam₀ := lt_min (hcap K hK) (lt_min hresetLam (lt_min hdelta (by norm_num)))
  let lam := lam₀ / 2
  have hlam : 0 < lam := half_pos hlam₀
  obtain ⟨hcaller, hreset', hdelta', hsmall⟩ :
      lam < cap K ∧ lam < resetLam ∧ lam < delta ∧ lam < 1 / 120 := by
    simpa only [lam₀, lt_min_iff] using half_lt_self hlam₀
  let core := OutgoingSchedule.paperParameters P m lam hP hm hlam (by linarith)
  refine ⟨K, core, hK, rfl, rfl, rfl, hcaller, hsmall, ?_⟩
  intro h hh htail
  let d : OutgoingTail.TailData := ⟨core, h, hh, htail⟩
  obtain ⟨r⟩ := hreset d hreset'
  let F : Profile := ⟨d, K, r⟩
  exact ⟨F, rfl, rfl, rfl, hK, hsmall.le, rfl, hrate lam hlam hdelta'⟩

/-- The cap on the terminal exponent `h`, fixed by the core and a caller bound before `h` is chosen.
-/
noncomputable def heightCap (core : OutgoingSchedule.Parameters) (extra : ℝ) : ℝ :=
  min (core.lam / 4)
    (min extra (min (1 / 1000) (1 / (1 + TerminalCone.releaseBudget core))))

/-- For any caller caps on `λ` and on the height, one core and one reset constant serve every `h`
below the height cap. -/
theorem exists_scheduled_family_below (P m : ℝ) (hP : 0 < P) (hm : 0 < m)
    (cap : ℝ → ℝ) (hcap : ∀ K : ℝ, 0 < K → 0 < cap K)
    (extraHeight : OutgoingSchedule.Parameters → ℝ)
    (hextra : ∀ core : OutgoingSchedule.Parameters, 0 < extraHeight core) :
    ∃ (K H : ℝ) (core : OutgoingSchedule.Parameters),
      0 < K ∧ 0 < H ∧ core.P = P ∧ core.m = m ∧
      core.wait = 60 * Real.log (1 / core.lam) ∧
      core.lam < cap K ∧ core.lam < 1 / 120 ∧
      2 * H < core.lam ∧ H ≤ extraHeight core ∧ H ≤ 1 / 1000 ∧
      ∀ h : ℝ, 0 < h → h ≤ H →
        ∃ F : Profile, F.data.core = core ∧ F.data.h = h ∧ F.coefficientBound = K ∧
          ScheduleBounds F ∧ TerminalCone.SmallTail F.data := by
  have heightCap_bounds (core : OutgoingSchedule.Parameters) (extra : ℝ) :
      2 * heightCap core extra < core.lam ∧ heightCap core extra ≤ extra ∧
        heightCap core extra ≤ 1 / 1000 ∧ heightCap core extra ≤ 1 / 4 ∧
        heightCap core extra ≤ 1 / (1 + TerminalCone.releaseBudget core) := by
    obtain ⟨hl, he, hk, hr⟩ : heightCap core extra ≤ core.lam / 4 ∧ heightCap core extra ≤ extra ∧
        heightCap core extra ≤ 1 / 1000 ∧
          heightCap core extra ≤ 1 / (1 + TerminalCone.releaseBudget core) := by
      simpa only [heightCap, le_min_iff] using le_refl (heightCap core extra)
    exact ⟨by linarith [core.lam_pos], he, hk, hk.trans (by norm_num), hr⟩
  have heightCap_pos (core : OutgoingSchedule.Parameters) {extra : ℝ} (he : 0 < extra) :
      0 < heightCap core extra := by
    have hb := TerminalCone.releaseBudget_nonneg core
    exact lt_min (div_pos core.lam_pos (by norm_num))
      (lt_min he (lt_min (by norm_num) (by positivity)))
  obtain ⟨K, core, hK, hcP, hcm, hwait, hcaller, hsmall, hf⟩ :=
    exists_scheduled_core_below P m hP hm cap hcap
  have hb := heightCap_bounds core (extraHeight core)
  refine ⟨K, heightCap core (extraHeight core), core, hK,
    heightCap_pos core (hextra core), hcP, hcm, hwait, hcaller, hsmall,
    hb.1, hb.2.1, hb.2.2.1, ?_⟩
  intro h hh hH
  have ht : 2 * h < core.lam := (mul_le_mul_of_nonneg_left hH (by norm_num)).trans_lt hb.1
  obtain ⟨F, hcore, hh', hK', hs⟩ := hf h hh ht
  refine ⟨F, hcore, hh', hK', hs, ?_⟩
  unfold TerminalCone.SmallTail
  rw [hcore, hh']
  exact ⟨hH.trans hb.2.2.2.1, hH.trans hb.2.2.2.2⟩

end NavierStokes.ScheduledProfileChoice
