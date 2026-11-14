/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.SteerBoxesState

/-!
# The covector length and shear windows of the steer

`chiW_bounds` applies the comparison chain of `RecoverS` to the actual steer run of a later stage:
under the dominations `Dominations` of the steer box constants, the normalised shear
`Omega_prev / sigma` and the newest covector length stay in their windows over the whole steer. The
entry value of the shear comes from the recovered blend boxes (`entry_W_abs_le`), and the horizontal
component of the newest covector from the prescribed steer (`abs_zeta1_le_along`).
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace RecoverSChiW

open Protocol Protocol.StageSetup BoxesGeneric SteerBoxesState SteerAlong

/-- The inequalities between the steer box constants and the run bounds that close the chi and W
bootstrap of a stage. -/
structure Dominations (cS : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) (κ₀ l E2hi Zhi a₁ w₀ wT WT
    χTlo χThi χlod Whid : ℝ) : Prop where
  /-- The relative-error term fits the normalized coefficient lower bound. -/
  rel : (1 + cS.carried.aPrevTolA) * (Zhi * (thetaA cS pd j ^ 2 / 2) +
      (1 + dKap cS) * κ₀ *
          ((cS.phiTopVarpiA * varpiAt pd j + cS.phiTopSA * tiltScaleAt pd j) ^ 2 / 2)) /
      (κ₀ * (cS.chiRatLoA * steerChi1 pd j)) ≤ c2Lo cS / (cS.chiRatHiA * steerChi1 pd j)
  /-- The normalized shear estimate on the first unit interval fits `wT`. -/
  wT_le : w₀ + ((1 + dC2 cS) * (a₁ + dC3 cS + a₁ * dC3 cS) / (cS.chiRatLoA * steerChi1 pd j) +
      (1 + cS.carried.aPrevTolA) * (Zhi * (thetaA cS pd j ^ 2 / 2) +
        (1 + dKap cS) * κ₀ *
          ((cS.phiTopVarpiA * varpiAt pd j + cS.phiTopSA * tiltScaleAt pd j) ^ 2 / 2)) /
        (κ₀ * (cS.chiRatLoA * steerChi1 pd j))) * 1 ≤ wT
  /-- The absolute normalized shear on the first unit interval fits `WT`. -/
  WT_le : w₀ + ((1 + dC2 cS) * (1 + (a₁ + dC3 cS + a₁ * dC3 cS)) / χTlo +
      (1 + cS.carried.aPrevTolA) * (Zhi * (thetaA cS pd j ^ 2 / 2) +
        (1 + dKap cS) * κ₀ *
          ((cS.phiTopVarpiA * varpiAt pd j + cS.phiTopSA * tiltScaleAt pd j) ^ 2 / 2)) /
        (κ₀ * (cS.chiRatLoA * steerChi1 pd j))) * 1 ≤ WT
  /-- The length lower estimate on the first unit interval dominates `χTlo`. -/
  chiTlo_le : χTlo ≤ steerChi1 pd j -
    ((1 + dC1 cS pd j) * wT + cS.chiRatHiA * steerChi1 pd j * E2hi / (setupAt pd j).inp.Gam) * 1
  /-- The length floor on the first unit interval is positive. -/
  chiTlo_pos : 0 < χTlo
  /-- The length upper estimate on the first unit interval fits `χThi`. -/
  chiThi_le : steerChi1 pd j +
      ((1 + dC1 cS pd j) * w₀ +
        cS.chiRatHiA * steerChi1 pd j * E2hi / (setupAt pd j).inp.Gam) * 1 +
      (1 + dC1 cS pd j) * ((1 + dC2 cS) * (1 + (a₁ + dC3 cS + a₁ * dC3 cS)) / χTlo +
        (1 + cS.carried.aPrevTolA) * (Zhi * (thetaA cS pd j ^ 2 / 2) +
          (1 + dKap cS) * κ₀ *
          ((cS.phiTopVarpiA * varpiAt pd j + cS.phiTopSA * tiltScaleAt pd j) ^ 2 / 2)) /
          (κ₀ * (cS.chiRatLoA * steerChi1 pd j))) * 1 ^ 2 / 2 ≤ χThi
  /-- The later-time covector-length floor is positive. -/
  chilod_pos : 0 < χlod
  /-- The length lower estimate after the remaining steering time dominates `χlod`. -/
  chilod_le : χlod ≤ χTlo - ((1 + dC1 cS pd j) * wT +
    cS.chiRatHiA * steerChi1 pd j * E2hi / (setupAt pd j).inp.Gam) *
      ((setupAt pd j).inp.steerLen - 1)
  /-- The later-time absolute shear estimate fits the bound `Whid`. -/
  Whid_le : WT + ((1 + dC2 cS) / χlod +
      (1 + cS.carried.aPrevTolA) * (Zhi * (thetaA cS pd j ^ 2 / 2) +
        (1 + dKap cS) * κ₀ *
          ((cS.phiTopVarpiA * varpiAt pd j + cS.phiTopSA * tiltScaleAt pd j) ^ 2 / 2)) /
        (κ₀ * (cS.chiRatLoA * steerChi1 pd j))) * ((setupAt pd j).inp.steerLen - 1) +
      (1 + dC2 cS) * (1 + dC3 cS) * (l / ((setupAt pd j).inp.Lam * κ₀)) * steerChi1 pd j /
        χlod * 1 ≤
      Whid

/-- Along a steer run in the assumed boxes, under the dominations, the normalised shear and the
newest covector length stay in the windows of `steer_chiW_chain`. -/
theorem chiW_bounds (cS : SteerBoxConsts) (pd : ProtocolData) {j : ℕ} (hj : 1 ≤ j)
    (hpf : Stage1SteerMass.ProfileFacts pd.pr) (hpr : Regularity.ProfileFacts pd.pr)
    (hz2 : 0 ≤ pd.th.z2Lo) (hlen : 0 ≤ pd.th.lenLo)
    (hΓ : 0 < (setupAt pd j).inp.Gam) (hΛ : 0 < (setupAt pd j).inp.Lam)
    (hblend : (setupAt pd j).ta pd.pr pd.th + 1 / (setupAt pd j).inp.Gam ≤
      (setupAt pd j).t1 pd.pr pd.th)
    (hsl : 1 ≤ (setupAt pd j).inp.steerLen)
    (hσ : 0 < sigAt pd (j - 1)) {κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hΓσ : (setupAt pd j).inp.Gam = sigAt pd (j - 1) * κ₀) (hχ₁ : 0 < steerChi1 pd j)
    {l c : ℝ} (hl : 0 ≤ l) (hct : (setupAt pd j).t1 pd.pr pd.th ≤ c)
    (hc : c ≤ (setupAt pd j).tb pd.pr pd.th) {x : ℝ → StageState (j + 1)}
    (hx : ODE.SolvesOn ((setupAt pd j).fieldAt pd.pr pd.th l) ((setupAt pd j).U pd.th)
      ((setupAt pd j).t1 pd.pr pd.th) c x)
    (h0 : x ((setupAt pd j).t1 pd.pr pd.th) =
      (setupAt pd j).preSteer pd.pr pd.th ((setupAt pd j).t1 pd.pr pd.th))
    (hIn : ∀ t ∈ Icc ((setupAt pd j).t1 pd.pr pd.th) c, (steerBoxes cS pd j).InAssumed (x t))
    (hζ0 : 0 < ‖Readings.zeta (setupAt pd j).P (setupAt pd j).x0 (prevIdx j)‖)
    (hwedge : ∀ t ∈ Icc ((setupAt pd j).t1 pd.pr pd.th) c,
      kapSt hj (setupAt pd j).P (x t) * ‖Readings.zeta (setupAt pd j).P (x t) (prevIdx j)‖ =
        κ₀ * ‖Readings.zeta (setupAt pd j).P (setupAt pd j).x0 (prevIdx j)‖)
    (hch : ∀ t ∈ Ioo ((setupAt pd j).t1 pd.pr pd.th) c, ∀ k : Fin (j + 1),
      0 < Readings.zeta (setupAt pd j).P (x t) k 1)
    (hramp : ∀ t ∈ Icc ((setupAt pd j).t1 pd.pr pd.th) c,
      Readings.ramp pd.pr.eta (setupAt pd j).P t ⟨j - 1, by omega⟩ = 1)
    {E2hi Zhi a₁ : ℝ}
    (hE2 : ∀ t ∈ Icc ((setupAt pd j).t1 pd.pr pd.th) c,
      |oldE2 pd.pr.eta (setupAt pd j).P t (x t)| ≤ E2hi)
    (hZ : ∀ t ∈ Icc ((setupAt pd j).t1 pd.pr pd.th) c,
      |Readings.zeta (setupAt pd j).P (x t) (Fin.last j) 0| ≤ Zhi)
    (hz1 : |(setupAt pd j).z1 pd.pr pd.th / κ₀ - 1| ≤ a₁) (ha₁ : 0 ≤ a₁)
    (hθ : thetaA cS pd j ≤ Real.pi / 2) (haA : cS.carried.aPrevTolA ≤ 1) (hlo : 0 < cS.chiRatLoA)
    {w₀ wT WT χTlo χThi χlod Whid : ℝ}
    (hWa : |(x ((setupAt pd j).t1 pd.pr pd.th)).Omega (prevIdx j) / sigAt pd (j - 1)| ≤ w₀)
    (hD : Dominations cS pd j κ₀ l E2hi Zhi a₁ w₀ wT WT χTlo χThi χlod Whid) :
    ∀ t ∈ Icc ((setupAt pd j).t1 pd.pr pd.th) c,
      -wT ≤ (x t).Omega (prevIdx j) / sigAt pd (j - 1) ∧
      χlod ≤ ‖Readings.zeta (setupAt pd j).P (x t) (Fin.last j)‖ ∧
      (x t).Omega (prevIdx j) / sigAt pd (j - 1) ≤ Whid ∧
      ‖Readings.zeta (setupAt pd j).P (x t) (Fin.last j)‖ ≤
        χThi + ((1 + dC1 cS pd j) * Whid +
          cS.chiRatHiA * steerChi1 pd j * E2hi / (setupAt pd j).inp.Gam) *
          ((setupAt pd j).inp.steerLen - 1) := by
  have ⟨hrel, hwT, hWT, hχTlo, hχTlo0, hχThi, hχlod, hχlod_le, hWhid⟩ := hD
  set S := setupAt pd j
  set P := S.P
  set t₁ := S.t1 pd.pr pd.th
  set Γ := S.inp.Gam
  set χ₁ := steerChi1 pd j
  have hIoo : ∀ t ∈ Ioo t₁ c, t ∈ Icc t₁ c := fun t ht ↦ Ioo_subset_Icc_self ht
  have hζp : ∀ t ∈ Icc t₁ c, 0 < ‖Readings.zeta P (x t) (prevIdx j)‖ := fun t ht ↦
    hlen.trans_lt (hx.mem t ht (prevIdx j)).2.1
  have hCB : ∀ t ∈ Icc t₁ c, _ := fun t ht ↦
    coefBoxes_state (c := cS) hj (hIn t ht) (eta := pd.pr.eta) (t := t) hκ₀ hζ0
      (hwedge t ht) (hramp t ht) hθ haA
  have hχbox : ∀ t ∈ Icc t₁ c, cS.chiRatLoA * χ₁ ≤ ‖Readings.zeta P (x t) (Fin.last j)‖ ∧
      ‖Readings.zeta P (x t) (Fin.last j)‖ ≤ cS.chiRatHiA * χ₁ := by
    intro t ht
    obtain ⟨h1, h2⟩ := chiRatio_box (hIn t ht)
    exact ⟨by rwa [le_div_iff₀ hχ₁] at h1, by rwa [div_le_iff₀ hχ₁] at h2⟩
  have hdC3 : 0 ≤ dC3 cS := by
    have := (hCB t₁ ⟨le_rfl, hct⟩).2.2.2.2.1
    exact (abs_nonneg _).trans this
  have hδ₃ : 0 ≤ a₁ + dC3 cS + a₁ * dC3 cS := by positivity
  have hχlo : 0 < cS.chiRatLoA * χ₁ := mul_pos hlo hχ₁
  refine steer_chiW_along hj hpf hpr hz2 hΓ hΛ hblend hσ hκ₀ hΓσ hx h0 (E := fun t ↦
      dipPrim pd.pr.eta2 S.inp.Lam (Γ * (t - t₁)))
    (ℓ := S.inp.steerLen - 1) (μ := l / (S.inp.Lam * κ₀))
    (C₁ := 1 + dC1 cS pd j) (C₂ := 1 + dC2 cS) (C₃ := 1 + dC3 cS) (c₂lo := c2Lo cS)
    (δ₁ := cS.chiRatHiA * χ₁ * E2hi / Γ)
    (δ₂ := (1 + cS.carried.aPrevTolA) * (Zhi * (thetaA cS pd j ^ 2 / 2) +
        (1 + dKap cS) * κ₀ *
            ((cS.phiTopVarpiA * varpiAt pd j + cS.phiTopSA * tiltScaleAt pd j) ^ 2 / 2)) /
        (κ₀ * (cS.chiRatLoA * χ₁)))
    (δ₃ := a₁ + dC3 cS + a₁ * dC3 cS) (χloA := cS.chiRatLoA * χ₁) (χhiA := cS.chiRatHiA * χ₁)
    (Etot := 1) ?_ (by positivity) (by field_simp) ?_ ?_ ?_ ?_ ?_ hδ₃ ?_ hch ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ zero_le_one hχlo ?_ hrel hχ₁.le ?_ hWa hwT hWT hχTlo hχTlo0 hχThi hχlod
    (by linarith) hχlod_le hWhid
  · have : c - t₁ ≤ S.inp.steerLen / Γ := by
      have : c ≤ t₁ + S.inp.steerLen / Γ := hc
      linarith
    have := mul_le_mul_of_nonneg_left this hΓ.le
    rw [mul_div_cancel₀ _ hΓ.ne'] at this
    linarith
  · have := (hCB t₁ ⟨le_rfl, hct⟩).1
    linarith [abs_nonneg (c1St pd.pr.eta hj S.P t₁ (x t₁) κ₀ - 1)]
  · have := (hCB t₁ ⟨le_rfl, hct⟩).2.2.1
    linarith [abs_nonneg (c2St hj S.P (x t₁) (sigAt pd (j - 1)) κ₀ - 1)]
  · linarith
  · have hE0 : 0 ≤ E2hi := (abs_nonneg _).trans (hE2 t₁ ⟨le_rfl, hct⟩)
    have hhi : 0 ≤ cS.chiRatHiA := by
      have := (hχbox t₁ ⟨le_rfl, hct⟩).2
      have := (hχbox t₁ ⟨le_rfl, hct⟩).1
      nlinarith
    positivity
  · have haA0 : 0 ≤ 1 + cS.carried.aPrevTolA := by
      obtain ⟨h1, h2⟩ := Aratio_box (hIn t₁ ⟨le_rfl, hct⟩); linarith
    have hZ0 : 0 ≤ Zhi := (abs_nonneg _).trans (hZ t₁ ⟨le_rfl, hct⟩)
    have hdK : 0 ≤ dKap cS := (kapSt_le_of_inAssumed hj (hIn t₁ ⟨le_rfl, hct⟩) hκ₀
      hζ0 (hwedge t₁ ⟨le_rfl, hct⟩)).2
    have : 0 ≤ 1 + dKap cS := by linarith
    positivity
  · unfold c2Lo
    have : 0 ≤ 1 - cS.carried.aPrevTolA := by linarith
    positivity
  · intro t ht
    have := (hCB t (hIoo t ht)).2.2.2.2.2.2
    unfold kapSt chiSt at this
    exact this
  · intro t ht
    obtain ⟨h1, h2, -⟩ := hCB t (hIoo t ht)
    unfold c1St kapSt chiSt at h1 h2
    exact ⟨h2, by linarith [(abs_le.1 h1).2]⟩
  · intro t ht
    have := d1St_box (hIn t (hIoo t ht)) (eta := pd.pr.eta) (t := t) hΓ hχ₁ (hE2 t (hIoo t ht))
    unfold d1St chiSt at this
    exact this
  · intro t ht
    obtain ⟨-, -, h1, h2, -⟩ := hCB t (hIoo t ht)
    have hlo0 : 0 ≤ c2Lo cS := by
      unfold c2Lo; have : 0 ≤ 1 - cS.carried.aPrevTolA := by linarith
      positivity
    unfold c2St epsASt kapSt chiSt at h1 h2
    exact ⟨hlo0.trans h2, by linarith [(abs_le.1 h1).2]⟩
  · intro t ht _
    obtain ⟨-, -, -, h2, -⟩ := hCB t (hIoo t ht)
    unfold c2St epsASt kapSt chiSt at h2
    exact h2
  · intro t ht
    obtain ⟨-, -, -, -, -, -, hk⟩ := hCB t (hIoo t ht)
    obtain ⟨hkle, hdK⟩ := kapSt_le_of_inAssumed hj (hIn t (hIoo t ht)) hκ₀ hζ0
      (hwedge t (hIoo t ht))
    have := d2St_box_relaxed hj (hIn t (hIoo t ht)) hκ₀ hχ₁ hlo (hZ t (hIoo t ht)) hk.le hkle hdK
    unfold d2St RSt epsASt kapSt chiSt at this
    exact this
  · intro t ht _
    obtain ⟨-, -, -, -, h3, _, hk⟩ := hCB t (hIoo t ht)
    have hprod := mul_sub_one_abs_le hz1 h3
    unfold c3St kapSt chiSt at hprod
    unfold kapSt chiSt at hk
    rw [abs_sub_comm]
    have heq : S.z1 pd.pr pd.th /
        (‖Readings.zeta S.P (x t) (Fin.last j)‖ * Real.sin (relTiltTop hj S.P (x t))) =
        S.z1 pd.pr pd.th / κ₀ *
          (κ₀ / (‖Readings.zeta S.P (x t) (Fin.last j)‖ * Real.sin (relTiltTop hj S.P (x t)))) := by
      field_simp
    rw [heq]
    exact hprod
  · intro t ht _
    obtain ⟨-, -, -, -, h3, h3p, -⟩ := hCB t (hIoo t ht)
    unfold c3St kapSt chiSt at h3 h3p
    exact ⟨h3p.le, by linarith [(abs_le.1 h3).2]⟩
  · exact ((continuous_dipPrim hpf.eta2_cont S.inp.Lam).comp (by fun_prop)).continuousOn
  · intro t _
    have h1 := hasDerivAt_dipPrim hpf.eta2_cont S.inp.Lam (Γ * (t - t₁))
    have h2 : HasDerivAt (fun s : ℝ ↦ Γ * (s - t₁)) (Γ * 1) t :=
      ((hasDerivAt_id t).sub_const t₁).const_mul Γ
    have := h1.comp t h2
    refine this.congr_deriv ?_
    simp only [mul_one]
    ring
  · intro t ht
    have hτ : 1 ≤ Γ * (t - t₁) := by
      have : 1 / Γ ≤ t - t₁ := by linarith [ht.1]
      have := mul_le_mul_of_nonneg_left this hΓ.le
      rwa [mul_one_div_cancel hΓ.ne'] at this
    have h1 : Γ * (t₁ + 1 / Γ - t₁) = 1 := by field_simp; ring
    rw [h1]
    have hint : MeasureTheory.Integrable pd.pr.eta2 :=
      hpf.eta2_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
          ((subset_tsupport _).trans (hpf.eta2_support.trans Ioo_subset_Icc_self)))
    exact (dipPrim_sub_one_mem_unit hpf.eta2_nonneg hint hpf.eta2_integral hΛ.le hτ).2
  · exact fun t ht ↦ hχbox t (hIoo t ht)
  · rw [h0]; rfl

/-- At the end of a recovered blend, the normalised vorticity of the layer below the newest is at
most `omPrevR`. -/
theorem entry_W_abs_le {c : BlendBoxConsts} {pd : ProtocolData} {j : ℕ} {y : StageState (j + 1)}
    (hrec : (blendBoxes c pd j).InRecovered y) (hσ : 0 < sigAt pd (j - 1)) :
    |y.Omega (prevIdx j) / sigAt pd (j - 1)| ≤ c.omPrevR := by
  have hb := ((Boxes.ofList_inRecovered _ _ y).1 hrec).2 _ (spec_OmegaPrevB_mem c pd j)
  simp only [specOmegaPrevB] at hb
  rw [abs_div, abs_of_pos hσ, div_le_iff₀ hσ, abs_le]
  exact ⟨by linarith [hb.1], hb.2⟩

/-- Along a steer run from the state at `t1`, the horizontal component of the newest covector is at
most `max |z1| (|l| |chi1| H2)`. -/
theorem abs_zeta1_le_along {m : ℕ} {pr : SteerProfiles} {th : StageField.Thresholds}
    {Sset : StageSetup m} (hpf : Stage1SteerMass.ProfileFacts pr)
    (hpr : Regularity.ProfileFacts pr) (hz2 : 0 ≤ th.z2Lo) (hΓ : 0 < Sset.inp.Gam)
    (hΛ : 0 < Sset.inp.Lam) (hblend : Sset.ta pr th + 1 / Sset.inp.Gam ≤ Sset.t1 pr th)
    {H2 : ℝ} (hH2 : ∀ y : ℝ, |pr.eta2 y| ≤ H2)
    {l c : ℝ} {x : ℝ → StageState (m + 1)}
    (hx : ODE.SolvesOn (Sset.fieldAt pr th l) (Sset.U th) (Sset.t1 pr th) c x)
    (h0 : x (Sset.t1 pr th) = Sset.preSteer pr th (Sset.t1 pr th)) :
    ∀ t ∈ Icc (Sset.t1 pr th) c, |Readings.zeta Sset.P (x t) (Fin.last m) 0| ≤
      max |Sset.z1 pr th| (|l| * |Sset.chi1 pr th| * H2) := by
  have hω : ∀ t ∈ Ioo (Sset.t1 pr th) c,
      StageField.omega1 pr Sset.clock (Sset.frozenAt pr th l) t = 0 :=
    fun t ht ↦ SteerAlong.omega1_eq_zero_steer hpf.eta_one (c := Sset.clock) hΓ
      (show Sset.ta pr th + 1 / Sset.inp.Gam ≤ t from by linarith [ht.1])
  have hZ := SteerAlong.zeta1_eq_Zsteer hpr hΓ.le hΛ.le hz2 hx h0 hω
  intro t ht
  rw [hZ t ht]
  by_cases hd : t ≤ (Sset.frozenAt pr th l).t1 + 1 / Sset.clock.Gam
  · exact (Stage1SteerMass.abs_Zsteer_le_first hpf (c := Sset.clock) hΓ hΛ _ hd).trans
      (le_max_left _ _)
  · have hd' : (Sset.frozenAt pr th l).t1 + 1 / Sset.clock.Gam ≤ t := (not_le.1 hd).le
    rw [Stage1SteerMass.Zsteer_eq_dip hpf (c := Sset.clock) hΓ _ hd', abs_neg, abs_mul, abs_mul]
    refine le_trans ?_ (le_max_right _ _)
    exact mul_le_mul_of_nonneg_left (hH2 _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))

end RecoverSChiW
end StageAux
end Skeleton
end AffineCore
