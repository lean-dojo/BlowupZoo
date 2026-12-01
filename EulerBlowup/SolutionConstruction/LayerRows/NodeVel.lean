/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.ScheduleSizes
import EulerBlowup.SolutionConstruction.LayerRows.BgPlanar
import EulerBlowup.SolutionConstruction.LayerRows.SiteRowsAbsorb

public import EulerBlowup.SolutionConstruction.LayerRows.NodeVel.TimeRows

/-!
# Order-zero bounds of the node velocity

Order-zero bounds of the weighted node velocity `cwt m • uL m` of a layer: its size and its
component along `xi` (`timeReg_layer_nodeVel0_ring`). The constants of the displacement and site
amplitude rows, with the facts `nodeVelW2_prefix_*` that the time regularity proof reads, are in
`EulerBlowup.SolutionConstruction.LayerRows.NodeVel.Constants`, and the time rows
`timeReg_layer_nodeVel_ring` before and after the layer time are in
`EulerBlowup.SolutionConstruction.LayerRows.NodeVel.TimeRows`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace SolutionConstruction
open BoussinesqBlowup.Layer BoussinesqBlowup.Tower BoussinesqBlowup.SolutionConstruction
    EulerBlowup.Ring.Tower
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {b : Tower.RingBaseParams g}

set_option maxHeartbeats 800000 in
-- 210714 heartbeats: 35 `linarith`, 30 `positivity`, 14 `omega`; 615-line proof, 29-line statement
/-- Order-zero bounds of the weighted node velocity: its size and its component along `ξ`. -/
theorem timeReg_layer_nodeVel0_ring (NStar Cr Cg : ℝ → ℝ)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (hCr0 : ∀ β : ℝ, 0 < β → 0 < Cr β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hthr0 : ∀ m, 1 ≤ m → NthrDispVal0Ring g K hK Pr (T.pl.P m).β (Cr (T.pl.P m).β)
      (hCr0 (T.pl.P m).β (T.pl.P m).β_pos).le χ₀ hχ ≤ (T.pl.P m).N)
    (hΦP : ∀ m : ℕ, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.t m ≤ t →
      |inner ℝ (T.pl.xi m t) (T.nodeRel m t)| ≤ T.pl.N m ^ (-1 + 3 / 2 * (T.pl.P m).β) *
          T.gaugeL Cg m + T.pl.N m ^ (-(2 : ℝ)))
    (hΦG : ∀ m : ℕ, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t → t < T.pl.t m →
      |inner ℝ (T.pl.xi m t) (T.nodeRel m t)| ≤ T.pl.N m ^ (-1 + (T.pl.P m).β) * T.gaugeL Cg m) :
    ∀ (KΩ : ℝ), 0 ≤ KΩ →
    ∃ Kv : ℝ, 1 ≤ Kv ∧ ∀ (m : ℕ), 1 ≤ m →
      T.gaugeL Cg m ≤ T.pl.N m ^ ((T.pl.P m).β / 4) →
      (∀ a ≤ 0, ∀ k₁, 1 ≤ k₁ → m ≤ k₁ → ∀ s ∈ Ico (T.pl.t k₁) (T.pl.t (k₁ + 1)), s < T.pl.Tstar →
          |iteratedDerivWithin a (T.pl.Omega m) (Ici 0) s| ≤
              KΩ * T.pl.sigmaFlat m * T.pl.Ufan m k₁ a) →
      ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m < t →
        ((T.pl.t m ≤ t → ‖T.cwt m t • T.pl.uL m t 0‖ ≤ Kv * LvPin Cg T m) ∧
          (t < T.pl.t m → ‖T.cwt m t • T.pl.uL m t 0‖ ≤ Kv * SndGrow Cg T 0 m)) ∧
        ((T.pl.t m ≤ t → |T.cwt m t * inner ℝ (T.pl.xi m t) (T.pl.uL m t 0)| ≤
              Kv * (SndN T m * Rnd Cg T 0 m)) ∧
          (t < T.pl.t m → |T.cwt m t * inner ℝ (T.pl.xi m t) (T.pl.uL m t 0)| ≤
              Kv * (SndNGrow Cg T m * RndGrow Cg T 0 m))) := by
  classical
  have hκ : 0 < κc := hT.kpos
  obtain ⟨Cχ, -, hcwt⟩ := cwt_rows_ring NStar Cr Cg T hT 0
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨CU, hCU⟩ := hFS.U_varpi 0
  obtain ⟨cσ, hcσ, hσlo⟩ :=
    siteRows_of_nodeRows_ring_s_cyl_6_auxv_sigma_lower NStar Cr Cg K hK χ₀ hχ η T hT
  intro KΩ hKΩ
  have hsκ : 0 < Real.sqrt κc := Real.sqrt_pos.2 hκ
  set KP3 : ℝ := 2 * (32 * Real.sqrt κc / cσ + 8 * |CU| * KΩ + 2 ^ 21 * Real.sqrt κc / cσ) with hKP3
  set KG3 : ℝ := 2 * (32 * Real.sqrt κc + 64 * Real.sqrt κc + 2 ^ 21 * Real.sqrt κc) with hKG3
  set KP4 : ℝ := 64 * Real.sqrt κc / cσ ^ 2 with hKP4
  set KG4 : ℝ := 64 * Real.sqrt κc with hKG4
  have hKP3_0 : 0 ≤ KP3 := by rw [hKP3]; positivity
  have hKP4_0 : 0 ≤ KP4 := by rw [hKP4]; positivity
  set Kv : ℝ := 1 + KP3 + KG3 + KP4 + KG4 with hKv
  have hKv1 : 1 ≤ Kv := by rw [hKv]; linarith
  have hKvP3 : KP3 ≤ Kv := by rw [hKv]; linarith
  have hKvG3 : KG3 ≤ Kv := by rw [hKv]; linarith
  have hKvP4 : KP4 ≤ Kv := by rw [hKv]; linarith
  have hKvG4 : KG4 ≤ Kv := by rw [hKv]; linarith
  refine ⟨Kv, hKv1, ?_⟩
  intro m hm hSL hvi t ht htIn
  have hm0 : m ≠ 0 := by omega
  have hβ : 0 < (T.pl.P m).β := (T.pl.P m).β_pos
  have hβle : (T.pl.P m).β ≤ 1 / 80 := (T.pl.P m).β_le
  have hNm : T.pl.N m = (T.pl.P m).N := by
    change (if m = 0 then T.pl.base.N0 else (T.pl.P m).N) = _; rw [ite_eq_right hm0]
  obtain ⟨-, htmT⟩ := nodeVelW2_prefix_zone NStar Cr Cg T hT m hm
  have hSRm : T.StateRed Cg (m + 1) := (hT.state (m + 1) (by omega)).1
  have htIn0 : 0 ≤ T.pl.tIn m := by
    change 0 ≤ T.pl.t (m - 1)
    rw [← hSRm.t_zero]; exact hSRm.t_mono.monotoneOn (by simp) (by simp; omega) (by omega)
  have htIntm : T.pl.tIn m < T.pl.t m := by
    change T.pl.t (m - 1) < T.pl.t m
    exact hSRm.t_mono (show m - 1 ∈ {i | i ≤ m + 1} by simp; omega) (show m ∈
        {i | i ≤ m + 1} by simp) (by omega)
  have hN1 := (Snd_scale4_ring_aux_gauge_ge' NStar Cr Cg K hK χ₀ hχ η T hT hCg m hm)
  have hG1 : 1 ≤ T.gaugeL Cg m := hN1.2.2.1
  have hG0 : 0 ≤ T.gaugeL Cg m := hN1.2.2.2
  have hNm0 : 0 < T.pl.N m := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl m
  have hN1' : 1 ≤ T.pl.N m := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hN1.1
  have hp : ∀ a b : ℝ, a ≤ b → T.pl.N m ^ a ≤ T.pl.N m ^ b :=
    fun a b hab ↦ Real.rpow_le_rpow_of_exponent_le hN1' hab
  have hp0 : ∀ a : ℝ, 0 < T.pl.N m ^ a := fun a ↦ Real.rpow_pos_of_pos hNm0 a
  have hadd : ∀ a b : ℝ, T.pl.N m ^ a * T.pl.N m ^ b = T.pl.N m ^ (a + b) :=
    fun a b ↦ (Real.rpow_add hNm0 a b).symm
  have hσ0 : 0 ≤ T.pl.sigmaFlat m := Real.sqrt_nonneg _
  have hRnd1 : 1 ≤ Rnd Cg T 0 m := one_le_Rnd NStar Cr Cg T hT hCg 0 m hm
  have hSRk : ∀ k, T.StateRed Cg (k + 1) := fun k ↦ (hT.state (k + 1) (by omega)).1
  have hmono : ∀ i j : ℕ, i ≤ j → T.pl.t i ≤ T.pl.t j := fun i j hij ↦
    (hSRk j).t_mono.monotoneOn (by simp; omega) (by simp) hij
  obtain ⟨k₁, τ', hk₁1, hmk, hI, htτ', hτ'T⟩ : ∃ k₁ : ℕ, ∃ τ' : ℝ, 1 ≤ k₁ ∧ m ≤ k₁ ∧
      τ' ∈ T.pl.I k₁ ∧ t ≤ τ' ∧ τ' < T.pl.Tstar := by
    rcases lt_or_ge t (T.pl.t m) with hlt | hle
    · have htm1 : T.pl.t m < T.pl.t (m + 1) :=
        hSRm.t_mono (show m ∈ {i | i ≤ m + 1} by simp) (show m + 1 ∈
          {i | i ≤ m + 1} by simp) (by omega)
      exact ⟨m, T.pl.t m, hm, le_rfl, ⟨le_rfl, htm1.le⟩, hlt.le, htmT⟩
    · obtain ⟨k₁, _, hk₁'⟩ := nodeVelW2_prefix_aux_locate NStar Cr Cg T hT t ht
      have hmk : m ≤ k₁ := by grind
      exact ⟨k₁, T.pl.t (k₁ + 1), hm.trans hmk, hmk, ⟨hmono _ _ (by omega), le_rfl⟩, hk₁'.le,
        (nodeVelW2_prefix_zone NStar Cr Cg T hT (k₁ + 1) (by omega)).2⟩
  have hτ'I : τ' ∈ Ioo (T.pl.tIn m) T.pl.Tstar := ⟨htIn.trans_le htτ', hτ'T⟩
  have htE : t ∈ Icc (T.pl.tIn m) τ' := ⟨htIn.le, htτ'⟩
  obtain ⟨-, -, hst, -, -⟩ := hT.older k₁ hk₁1 τ' hI m hm hmk
  obtain ⟨R, hRkin, hAmp, Kc, hRH, -, -⟩ := hst
  obtain ⟨R', hR'kin, -, -, hu', -⟩ :=
    nodeVelW2_prefix_realisedAt NStar Cr Cg K hK χ₀ hχ η T hT hΘ m hm τ' hτ'I
  have hreal : T.pl.uL m t 0 =
      Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ t (-T.nodeRel m t) := by
    rw [hu' t htE 0]
    rw [((Tower.layerR_congr_of_isKinOnRing K T m τ' (T.pl.N (m - 1)) χ₀ R' R hR'kin hRkin) t htE
        _).2.2.1, zero_sub]
  have hxi : T.pl.xi m t = R.xi (T.pl.P m).N t := by
    rw [← hNm]; exact Tower.K0b_xi_eq T m τ' R hRkin t htE
  obtain ⟨hAf, hσeq, hνeq⟩ :=
    nodeVelW2_prefix_nbgAflat NStar Cr Cg K hK χ₀ hχ η T hT hΘ m hm τ' hτ'I
  have hdist : ‖T.nodeRel m t‖ ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m :=
    nodeVelW2_prefix_dist1 NStar Cr Cg T hT m hm t ⟨htIn.le, ht.2⟩
  have hδ94 : ‖-T.nodeRel m t‖ ≤ (T.pl.P m).N ^ (-2 + 9 / 4 * (T.pl.P m).β) := by
    rw [norm_neg, ← hNm]
    refine hdist.trans ?_
    calc T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ≤
          T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.pl.N m ^ ((T.pl.P m).β / 4) :=
          mul_le_mul_of_nonneg_left hSL (hp0 _).le
      _ = T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β) := by rw [hadd]; ring_nf
  obtain ⟨hC1, hDVall⟩ := dispVal0Ring_spec g K hK Pr (T.pl.P m).β (Cr (T.pl.P m).β)
      (hCr0 (T.pl.P m).β (T.pl.P m).β_pos).le χ₀ hχ
  obtain ⟨habs, hDV⟩ := hDVall (T.pl.P m) rfl (hthr0 m hm)
  set C := CDispVal0Ring g K hK Pr (T.pl.P m).β (Cr (T.pl.P m).β)
      (hCr0 (T.pl.P m).β (T.pl.P m).β_pos).le χ₀ hχ with hCdef
  obtain ⟨hΩ0, hpair, -, hcomp⟩ :=
    hDV R Kc (T.pl.N (m - 1)) hRH hAmp (fun s ↦ -T.nodeRel m s) ‖-T.nodeRel m t‖
    |inner ℝ (R.xi (T.pl.P m).N t) (-T.nodeRel m t)| 1 hδ94 le_rfl t htE le_rfl le_rfl
  set X : ℝ := (T.nbg m τ').nu κc (T.pl.P m).N * (R.growth t * (T.pl.P m).thetaSeed) with hX
  set lg : ℝ := C * Real.log (T.pl.P m).N ^ C with hlg
  have hlog0 : 0 ≤ Real.log (T.pl.P m).N := by rw [← hNm]; linarith [hN1.2.1]
  have hlg0 : 0 ≤ lg := by
    rw [hlg]; have := Real.rpow_nonneg hlog0 C; exact mul_nonneg (zero_le_one.trans hC1) this
  have hlgN : lg ≤ T.pl.N m ^ ((T.pl.P m).β / 16) := by rw [hlg, hNm]; exact habs
  have hθp0 : 0 ≤ (T.pl.P m).thetaPark := (T.pl.P m).thetaPark_pos.le
  have hθs0 : 0 ≤ (T.pl.P m).thetaSeed := (T.pl.P m).thetaSeed_pos.le
  have hν0 : 0 ≤ (T.nbg m τ').nu κc (T.pl.P m).N := by
    rw [hνeq]; exact mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  have hgr0 : 0 ≤ R.growth t := (hAmp t htE).1
  have hgrow : R.growth t * (T.pl.P m).thetaSeed ≤ 32 * (T.pl.P m).thetaPark := (hAmp t htE).2
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hA4 : 1 ≤ T.pl.Aflat4 m := by rw [← hAf]; exact hRH.gauge.Aflat.1
  have hνθ : (T.nbg m τ').nu κc (T.pl.P m).N * (T.pl.P m).thetaPark ≤
      Real.sqrt κc * T.pl.N m ^ (T.pl.P m).β := by
    rw [hνeq]
    have h1 : Real.sqrt (κc / T.pl.Aflat4 m) ≤ Real.sqrt κc :=
      Real.sqrt_le_sqrt (by rw [div_le_iff₀ (by linarith only [hA4])]; nlinarith only [hκ.le, hA4])
    have h2 : (T.pl.P m).N * (T.pl.P m).thetaPark = T.pl.N m ^ (T.pl.P m).β := by
      unfold Layer.LayerParams.thetaPark; rw [← hNm, mul_comm,
          ← Real.rpow_add_one hNm0.ne']; ring_nf
    calc (T.pl.P m).N * Real.sqrt (κc / T.pl.Aflat4 m) * (T.pl.P m).thetaPark
        = Real.sqrt (κc / T.pl.Aflat4 m) * ((T.pl.P m).N * (T.pl.P m).thetaPark) := by ring
      _ ≤ Real.sqrt κc * ((T.pl.P m).N * (T.pl.P m).thetaPark) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg (Real.exp_pos _).le hθp0)
      _ = Real.sqrt κc * T.pl.N m ^ (T.pl.P m).β := by rw [h2]
  have hXle : X ≤ 32 * Real.sqrt κc * T.pl.N m ^ (T.pl.P m).β := by
    rw [hX]
    calc (T.nbg m τ').nu κc (T.pl.P m).N * (R.growth t * (T.pl.P m).thetaSeed)
        ≤ (T.nbg m τ').nu κc (T.pl.P m).N * (32 * (T.pl.P m).thetaPark) :=
          mul_le_mul_of_nonneg_left hgrow hν0
      _ = 32 * ((T.nbg m τ').nu κc (T.pl.P m).N * (T.pl.P m).thetaPark) := by ring
      _ ≤ 32 * (Real.sqrt κc * T.pl.N m ^ (T.pl.P m).β) :=
        mul_le_mul_of_nonneg_left hνθ (by norm_num)
      _ = _ := by ring
  have hNP0 : 0 < (T.pl.P m).N := Real.exp_pos _
  have hxn : ‖R.xi (T.pl.P m).N t‖ = (T.pl.P m).N * ‖R.xiN t‖ := by
    change ‖(T.pl.P m).N • R.xiN t‖ = _; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hNP0]
  have hstr := hRH.stretch t htE
  have hxiinv : ‖R.xi (T.pl.P m).N t‖⁻¹ ≤ Real.sqrt 2 / (T.pl.P m).N := by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have hsq : Real.sqrt 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
    have hpos : 0 < ‖R.xi (T.pl.P m).N t‖ := by
      rw [hxn]; exact mul_pos hNP0 (lt_of_lt_of_le h2 hstr.1)
    rw [inv_le_comm₀ hpos (div_pos (Real.sqrt_pos.2 (by norm_num)) hNP0), hxn]
    have : (Real.sqrt 2 / (T.pl.P m).N)⁻¹ = (T.pl.P m).N * (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [inv_div]; field_simp; linarith [hsq]
    rw [this]
    exact mul_le_mul_of_nonneg_left hstr.1 hNP0.le
  have hψG : 10 / T.pl.psi0 m ≤ T.gaugeL Cg m := by
    have h1 : (T.pl.P m).gammaStar ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) := hRH.gauge.gammaStar
    have h2 :=
      (timeReg_layer_ampRows_ring_s_cyl_6_aux_gaugeCr_le NStar Cr Cg K hK χ₀ hχ η T hT
          hNreg hCrle hCg m hm).2.1
    unfold Layer.LayerParams.gammaStar at h1
    exact h1.trans h2
  have hψ0 : 0 < T.pl.psi0 m := hRH.gauge.psi0_pos
  have hxiup : ‖R.xi (T.pl.P m).N t‖ ≤ T.pl.N m * T.gaugeL Cg m := by
    rw [hxn, ← hNm]
    refine mul_le_mul_of_nonneg_left (hstr.2.trans ?_) hNm0.le
    have : (6.5 : ℝ) / (T.pl.P m).psi0 ≤ 10 / T.pl.psi0 m := by
      change (6.5 : ℝ) / T.pl.psi0 m ≤ 10 / T.pl.psi0 m
      exact div_le_div_of_nonneg_right (by norm_num) hψ0.le
    exact this.trans hψG
  obtain ⟨-, hc01, -⟩ := hcwt m hm
  have hc0 : 0 ≤ T.cwt m t := (hc01 t ht).1
  have hc1 : T.cwt m t ≤ 1 := (hc01 t ht).2
  have hinner : inner ℝ (T.pl.xi m t) (T.pl.uL m t 0) =
      inner ℝ (R.xi (T.pl.P m).N t)
      (Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ t (-T.nodeRel m t)) := by
    rw [hxi, hreal]
  have hΦeq : |inner ℝ (R.xi (T.pl.P m).N t) (-T.nodeRel m t)| =
      |inner ℝ (T.pl.xi m t) (T.nodeRel m t)| := by
    cas
  have hE4 := Snd_scale4_ring_aux_hE4 (Pr := Pr) Cg 0 (T.pl.P m).β
  obtain ⟨henv1, hpow⟩ := Snd_scale4_ring_aux_gaugePow_le_envU NStar Cr Cg K hK χ₀ hχ η T hT hNreg
      hCrle hCg 0 m hm hE4
  have hGR : T.gaugeL Cg m ≤ Rnd Cg T 0 m := by
    have h1 := hpow 1 (by omega); rw [pow_one] at h1
    unfold Rnd; have : 0 ≤ T.pl.psi0 (m + 1) * T.pl.sigmaFlat m :=
      mul_nonneg (timeReg_bgTimeData_ring_s_for_3_aux_psi0_pos NStar Cr Cg K hK χ₀ hχ η T
          hT (m + 1) (by omega)).le hσ0
    linarith only [h1, this]
  have hσlom := hσlo m hm
  have hZ4 : |T.cwt m t * inner ℝ (T.pl.xi m t) (T.pl.uL m t 0)| ≤
      64 * Real.sqrt κc * (T.pl.N m ^ ((T.pl.P m).β / 16) * T.gaugeL Cg m *
        T.pl.N m ^ (-1 + (T.pl.P m).β)) := by
    rw [abs_mul, abs_of_nonneg hc0, hinner]
    have h1 : |inner ℝ (R.xi (T.pl.P m).N t)
        (Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ t (-T.nodeRel m t))| ≤
        lg * X * ‖R.xi (T.pl.P m).N t‖ * (T.pl.P m).N ^ (-(2 : ℝ)) := hpair
    have h2 : lg * X * ‖R.xi (T.pl.P m).N t‖ * (T.pl.P m).N ^ (-(2 : ℝ)) ≤
        T.pl.N m ^ ((T.pl.P m).β / 16) * (32 * Real.sqrt κc * T.pl.N m ^ (T.pl.P m).β) *
          (T.pl.N m * T.gaugeL Cg m) * T.pl.N m ^ (-(2 : ℝ)) := by
      rw [← hNm] at *
      have := hp0 (-(2 : ℝ))
      gcongr
    have h3 : T.pl.N m ^ ((T.pl.P m).β / 16) * (32 * Real.sqrt κc * T.pl.N m ^ (T.pl.P m).β) *
        (T.pl.N m * T.gaugeL Cg m) * T.pl.N m ^ (-(2 : ℝ))
        = 32 * Real.sqrt κc * (T.pl.N m ^ ((T.pl.P m).β / 16) * T.gaugeL Cg m *
          (T.pl.N m ^ (T.pl.P m).β * T.pl.N m ^ (1 : ℝ) * T.pl.N m ^ (-(2 : ℝ)))) := by
      rw [Real.rpow_one]; ring
    have h4 : T.pl.N m ^ (T.pl.P m).β * T.pl.N m ^ (1 : ℝ) * T.pl.N m ^ (-(2 : ℝ)) =
        T.pl.N m ^ (-1 + (T.pl.P m).β) := by
      rw [hadd, hadd]; ring_nf
    have h5 : 0 ≤ T.pl.N m ^ ((T.pl.P m).β / 16) * T.gaugeL Cg m * T.pl.N m ^
        (-1 + (T.pl.P m).β) := by
      positivity
    calc T.cwt m t * |inner ℝ (R.xi (T.pl.P m).N t)
          (Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ t (-T.nodeRel m t))|
        ≤ 1 * (lg * X * ‖R.xi (T.pl.P m).N t‖ * (T.pl.P m).N ^ (-(2 : ℝ))) :=
          mul_le_mul hc1 h1 (abs_nonneg _) zero_le_one
      _ ≤ 32 * Real.sqrt κc * (T.pl.N m ^ ((T.pl.P m).β / 16) * T.gaugeL Cg m *
          T.pl.N m ^ (-1 + (T.pl.P m).β)) := by
          rw [one_mul]; refine h2.trans ?_; rw [h3, h4]
      _ ≤ _ := by nlinarith only [h5, hsκ.le]
  have hZ3 : ‖T.cwt m t • T.pl.uL m t 0‖ ≤ 2 * (lg * X * (T.pl.P m).N ^ (-2 + (T.pl.P m).β) +
      lg * |R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m τ') (T.pl.N (m - 1))) (T.pl.P m).thetaSeed
        t| * (Real.sqrt 2 / (T.pl.P m).N) *
        |inner ℝ (T.pl.xi m t) (T.nodeRel m t)| +
      lg * 2 ^ 21 * ((T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m) * (T.pl.P m).N ^
            (-(13 / 8 * (T.pl.P m).β))) * (Real.sqrt κc * T.pl.N m ^ (T.pl.P m).β)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0, hreal]
    set v := Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ t (-T.nodeRel m t)
    have hk : ∀ k : Fin 2, |v k| ≤ lg * X * (T.pl.P m).N ^ (-2 + (T.pl.P m).β) +
        lg * |R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m τ') (T.pl.N (m - 1)))
          (T.pl.P m).thetaSeed
          t| * (Real.sqrt 2 / (T.pl.P m).N) *
          |inner ℝ (T.pl.xi m t) (T.nodeRel m t)| +
        lg * 2 ^ 21 * ((T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m) * (T.pl.P m).N ^
              (-(13 / 8 * (T.pl.P m).β))) * (Real.sqrt κc * T.pl.N m ^ (T.pl.P m).β) := by
      intro k
      have h := hcomp k
      rw [hΦeq] at h
      refine h.trans ?_
      have e2 : lg * |R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m τ') (T.pl.N (m - 1)))
          (T.pl.P m).thetaSeed t| * ‖R.xi (T.pl.P m).N t‖⁻¹ *
            |inner ℝ (T.pl.xi m t) (T.nodeRel m t)| ≤
          lg * |R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m τ') (T.pl.N (m - 1)))
                (T.pl.P m).thetaSeed t| * (Real.sqrt 2 / (T.pl.P m).N) *
            |inner ℝ (T.pl.xi m t) (T.nodeRel m t)| :=
        mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hxiinv (mul_nonneg hlg0 (abs_nonneg _))) (abs_nonneg _)
      have e3 : lg * (2 * (1 : ℝ)) ^ 21 *
          (‖-T.nodeRel m t‖ * (T.pl.P m).N ^ (-(13 / 8 * (T.pl.P m).β))) *
            ((T.nbg m τ').nu κc (T.pl.P m).N * (T.pl.P m).thetaPark) ≤
          lg * 2 ^ 21 * ((T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m) * (T.pl.P m).N ^
            (-(13 / 8 * (T.pl.P m).β))) *
            (Real.sqrt κc * T.pl.N m ^ (T.pl.P m).β) := by
        rw [mul_one, norm_neg]
        have := Real.rpow_nonneg hNP0.le (-(13 / 8 * (T.pl.P m).β))
        have : 0 ≤ lg * 2 ^ 21 := by positivity
        gcongr
      linarith only [e2, e3]
    have hn2 := norm_le_abs_add_abs v
    calc T.cwt m t * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hc1 (norm_nonneg _)
      _ ≤ |v 0| + |v 1| := by rw [one_mul]; exact hn2
      _ ≤ _ := by linarith only [hk 0, hk 1]
  have hNm' : (T.pl.P m).N = T.pl.N m := hNm.symm
  have hσcσ : cσ * T.pl.N m ^ ((T.pl.P m).β / 2) ≤ T.pl.sigmaFlat m := hσlom
  have hσge : cσ ≤ T.pl.sigmaFlat m := by
    have : cσ * 1 ≤ cσ * T.pl.N m ^ ((T.pl.P m).β / 2) :=
      mul_le_mul_of_nonneg_left (Real.one_le_rpow hN1' (by positivity)) hcσ.le
    linarith only [this, hσcσ]
  have hR0 : 0 ≤ Rnd Cg T 0 m := le_trans zero_le_one hRnd1
  have hGG : T.gaugeL Cg m ≤ T.gaugeL Cg m ^ 2 := by nlinarith only [hG1]
  have hT1 : lg * X * (T.pl.P m).N ^ (-2 + (T.pl.P m).β) ≤
      32 * Real.sqrt κc * T.pl.N m ^ (-2 + 33 / 16 * (T.pl.P m).β) := by
    rw [hNm']
    have e1 : lg * X * T.pl.N m ^ (-2 + (T.pl.P m).β) ≤
        T.pl.N m ^ ((T.pl.P m).β / 16) * (32 * Real.sqrt κc * T.pl.N m ^ (T.pl.P m).β) * T.pl.N m ^
          (-2 + (T.pl.P m).β) := by
      have := hp0 (-2 + (T.pl.P m).β); gcongr
    have e2 : T.pl.N m ^ ((T.pl.P m).β / 16) * (32 * Real.sqrt κc * T.pl.N m ^ (T.pl.P m).β) *
        T.pl.N m ^ (-2 + (T.pl.P m).β)
        = 32 * Real.sqrt κc * (T.pl.N m ^ ((T.pl.P m).β / 16) * T.pl.N m ^ (T.pl.P m).β *
          T.pl.N m ^ (-2 + (T.pl.P m).β)) := by ring
    rw [e2, hadd, hadd] at e1
    have e3 : (T.pl.P m).β / 16 + (T.pl.P m).β + (-2 + (T.pl.P m).β) =
        -2 + 33 / 16 * (T.pl.P m).β := by ring
    rwa [e3] at e1
  have hT3 : lg * 2 ^ 21 * ((T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m) * (T.pl.P m).N ^
      (-(13 / 8 * (T.pl.P m).β))) *
        (Real.sqrt κc * T.pl.N m ^ (T.pl.P m).β) ≤ 2 ^ 21 * Real.sqrt κc * T.gaugeL Cg m *
          T.pl.N m ^ (-2 + 23 / 16 * (T.pl.P m).β) := by
    rw [hNm']
    have e1 : lg * 2 ^ 21 * ((T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m) * T.pl.N m ^
        (-(13 / 8 * (T.pl.P m).β))) *
          (Real.sqrt κc * T.pl.N m ^ (T.pl.P m).β) ≤
        T.pl.N m ^ ((T.pl.P m).β / 16) * 2 ^ 21 *
          ((T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m) * T.pl.N m ^
            (-(13 / 8 * (T.pl.P m).β))) *
          (Real.sqrt κc * T.pl.N m ^ (T.pl.P m).β) := by
      have := hp0 (-2 + 2 * (T.pl.P m).β); have := hp0 (-(13 / 8 * (T.pl.P m).β)); gcongr
    have e2 : T.pl.N m ^ ((T.pl.P m).β / 16) * 2 ^ 21 *
        ((T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m) * T.pl.N m ^
          (-(13 / 8 * (T.pl.P m).β))) *
          (Real.sqrt κc * T.pl.N m ^ (T.pl.P m).β)
        = 2 ^ 21 * Real.sqrt κc * T.gaugeL Cg m *
          (T.pl.N m ^ ((T.pl.P m).β / 16) * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) *
            T.pl.N m ^ (-(13 / 8 * (T.pl.P m).β)) * T.pl.N m ^ (T.pl.P m).β) := by ring
    rw [e2, hadd, hadd, hadd] at e1
    have e3 : (T.pl.P m).β / 16 + (-2 + 2 * (T.pl.P m).β) + -(13 / 8 * (T.pl.P m).β) +
        (T.pl.P m).β = -2 + 23 / 16 * (T.pl.P m).β := by ring
    rwa [e3] at e1
  have hZ4' : |T.cwt m t * inner ℝ (T.pl.xi m t) (T.pl.uL m t 0)| ≤
      64 * Real.sqrt κc * T.gaugeL Cg m * T.pl.N m ^ (-1 + 17 / 16 * (T.pl.P m).β) := by
    refine hZ4.trans (le_of_eq ?_)
    have : T.pl.N m ^ ((T.pl.P m).β / 16) * T.gaugeL Cg m * T.pl.N m ^ (-1 + (T.pl.P m).β)
        = T.gaugeL Cg m * (T.pl.N m ^ ((T.pl.P m).β / 16) * T.pl.N m ^ (-1 + (T.pl.P m).β)) := by
          ring
    rw [this, hadd, show (T.pl.P m).β / 16 + (-1 + (T.pl.P m).β) =
        -1 + 17 / 16 * (T.pl.P m).β by ring]; ring
  refine ⟨⟨fun hpark ↦ ?_, fun hgrowth ↦ ?_⟩, ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩⟩
  · have hΦ := hΦP m hm t ht hpark
    obtain ⟨k', hk', hk''⟩ := nodeVelW2_prefix_aux_locate NStar Cr Cg T hT t ht
    have hmk' : m ≤ k' := by
      by_contra h
      push Not at h
      have : T.pl.t (k' + 1) ≤ T.pl.t m := hmono _ _ (by omega)
      linarith only [this, hk'', hpark]
    have hrow := hvi 0 le_rfl k' (hm.trans hmk') hmk' t ⟨hk', hk''⟩ ht.2
    rw [iteratedDerivWithin_zero] at hrow
    have hU : T.pl.Ufan m k' 0 ≤ |CU| := by
      have := hCU m k' hmk'; rw [pow_zero, mul_one] at this; exact this.trans (le_abs_self _)
    have hΩT : |T.pl.Omega m t| ≤ KΩ * T.pl.sigmaFlat m * |CU| :=
      hrow.trans (mul_le_mul_of_nonneg_left hU (mul_nonneg hKΩ hσ0))
    have hdict := nodeVelW2_prefix_Omega_dict NStar Cr Cg K hK χ₀ hχ η T hT hΘ m hm τ'
        hτ'I R hRkin t htE
    have hcF : Real.exp ((T.nbg m τ').imu t) = T.conjFactor m t :=
      (conjFactor_eq_exp_imu_fan NStar Cr Cg K hK χ₀ hχ η T hT m t τ' htIn.le htτ' hτ'T).symm
    have hnodeOK : ∀ s ∈ Icc (T.pl.tIn m) τ', ‖T.node m s‖ ≤ g.R₀ / 2 := by
      intro s hs
      have h := hRH.wf.node_ok s hs
      have hxc : (T.nbg m τ').xc s = T.node m s := by
        simp only [Tower.TowerData.nbg, min_eq_left hs.2, max_eq_left hs.1,
            sub_self, zero_smul, add_zero]
      rw [← hxc]; exact h
    have hr0 := g.r₀_pos
    have hR₀ := g.R₀_le
    have hrad : ∀ s ∈ Icc (T.pl.tIn m) τ', 7 * g.r₀ / 8 ≤ g.rad (T.node m s) ∧ g.rad (T.node m s) ≤
        9 * g.r₀ / 8 := by
      intro s hs
      have h1 : |T.node m s 1| ≤ ‖T.node m s‖ := by
        have := PiLp.norm_apply_le (T.node m s) 1; rwa [Real.norm_eq_abs] at this
      have h3 := abs_le.mp (h1.trans (hnodeOK s hs))
      constructor
      · change 7 * g.r₀ / 8 ≤ g.r₀ + T.node m s 1; linarith only [h3.1, hR₀]
      · change g.r₀ + T.node m s 1 ≤ 9 * g.r₀ / 8; linarith only [h3.2, hR₀]
    have hcFle : |T.conjFactor m t| ≤ 9 / 7 := by
      change |g.rad (T.node m t) / g.rad (T.node m (T.pl.tIn m))| ≤ 9 / 7
      have ha := hrad t htE
      have hb := hrad (T.pl.tIn m) ⟨le_rfl, hτ'I.1.le⟩
      have hbpos : 0 < g.rad (T.node m (T.pl.tIn m)) := by linarith only [hb.1, hr0]
      rw [abs_div, abs_of_pos (by linarith only [ha.1, hr0]), abs_of_pos hbpos, div_le_iff₀ hbpos]
      linarith only [ha.2, hb.1]
    have hΩR : |R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m τ') (T.pl.N (m - 1)))
        (T.pl.P m).thetaSeed t| ≤ 2 * (KΩ * T.pl.sigmaFlat m * |CU|) := by
      rw [hdict, hcF, abs_mul, abs_mul]
      have hsgn : |Tower.TowerData.sgnAmp| ≤ 1 := by unfold Tower.TowerData.sgnAmp; norm_num
      have h0 : 0 ≤ KΩ * T.pl.sigmaFlat m * |CU| := by positivity
      calc |Tower.TowerData.sgnAmp| * |T.conjFactor m t| * |T.pl.Omega m t| ≤
            1 * (9 / 7) * (KΩ * T.pl.sigmaFlat m * |CU|) :=
            mul_le_mul (mul_le_mul hsgn hcFle (abs_nonneg _) zero_le_one) hΩT
              (abs_nonneg _) (by norm_num)
        _ ≤ _ := by linarith only [h0]
    have hΦ' : |inner ℝ (T.pl.xi m t) (T.nodeRel m t)| ≤
        2 * (T.pl.N m ^ (-1 + 3 / 2 * (T.pl.P m).β) * T.gaugeL Cg m) := by
      refine hΦ.trans ?_
      have : T.pl.N m ^ (-(2 : ℝ)) ≤ T.pl.N m ^ (-1 + 3 / 2 * (T.pl.P m).β) * T.gaugeL Cg m := by
        calc T.pl.N m ^ (-(2 : ℝ)) ≤
              T.pl.N m ^ (-1 + 3 / 2 * (T.pl.P m).β) := hp _ _ (by linarith only [hβ, hβle])
          _ = T.pl.N m ^ (-1 + 3 / 2 * (T.pl.P m).β) * 1 := (mul_one _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hG1 (hp0 _).le
      linarith only [this]
    have hs2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hT2 : lg * |R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m τ') (T.pl.N (m - 1)))
        (T.pl.P m).thetaSeed t| * (Real.sqrt 2 / (T.pl.P m).N) *
          |inner ℝ (T.pl.xi m t) (T.nodeRel m t)| ≤
              8 * |CU| * KΩ * T.pl.sigmaFlat m * T.gaugeL Cg m * T.pl.N m ^
              (-2 + 25 / 16 * (T.pl.P m).β) := by
      rw [show Real.sqrt 2 / (T.pl.P m).N = Real.sqrt 2 / T.pl.N m from by rw [hNm']]
      have e1 : lg * |R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m τ') (T.pl.N (m - 1)))
          (T.pl.P m).thetaSeed t| * (Real.sqrt 2 / T.pl.N m) *
            |inner ℝ (T.pl.xi m t) (T.nodeRel m t)| ≤
          T.pl.N m ^ ((T.pl.P m).β / 16) * (2 * (KΩ * T.pl.sigmaFlat m * |CU|)) * (2 / T.pl.N m) *
                (2 * (T.pl.N m ^ (-1 + 3 / 2 * (T.pl.P m).β) * T.gaugeL Cg m)) := by
        have : 0 ≤ Real.sqrt 2 / T.pl.N m := by positivity
        have : 0 ≤ KΩ * T.pl.sigmaFlat m * |CU| := by positivity
        gcongr
      refine e1.trans (le_of_eq ?_)
      rw [div_eq_mul_inv (2 : ℝ) (T.pl.N m), ← Real.rpow_neg_one (T.pl.N m)]
      have : T.pl.N m ^ ((T.pl.P m).β / 16) * (2 * (KΩ * T.pl.sigmaFlat m * |CU|)) *
          (2 * T.pl.N m ^ (-1 : ℝ)) * (2 * (T.pl.N m ^ (-1 + 3 / 2 * (T.pl.P m).β) * T.gaugeL Cg m))
          = 8 * |CU| * KΩ * T.pl.sigmaFlat m * T.gaugeL Cg m *
            (T.pl.N m ^ ((T.pl.P m).β / 16) * T.pl.N m ^ (-1 : ℝ) * T.pl.N m ^
              (-1 + 3 / 2 * (T.pl.P m).β)) := by ring
      rw [this, hadd, hadd, show (T.pl.P m).β / 16 + (-1 : ℝ) + (-1 + 3 / 2 * (T.pl.P m).β) =
          -2 + 25 / 16 * (T.pl.P m).β by ring]
    refine hZ3.trans ?_
    unfold LvPin
    have htarget0 : 0 ≤ T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) *
        T.gaugeL Cg m := by
      positivity
    have a1 : T.pl.N m ^ (-2 + 33 / 16 * (T.pl.P m).β) ≤
        (T.pl.sigmaFlat m / cσ) * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m := by
      have b1 : T.pl.N m ^ (-2 + 33 / 16 * (T.pl.P m).β) ≤
          T.pl.N m ^ ((T.pl.P m).β / 2) * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) := by
        rw [hadd]; exact hp _ _ (by linarith only [hβ, hβle])
      have b2 : T.pl.N m ^ ((T.pl.P m).β / 2) ≤ T.pl.sigmaFlat m / cσ := by
        rw [le_div_iff₀ hcσ]; linarith only [hσcσ]
      have b3 := hp0 (-2 + 7 / 4 * (T.pl.P m).β)
      calc T.pl.N m ^ (-2 + 33 / 16 * (T.pl.P m).β) ≤ T.pl.N m ^ ((T.pl.P m).β / 2) * T.pl.N m ^
            (-2 + 7 / 4 * (T.pl.P m).β) := b1
        _ ≤ (T.pl.sigmaFlat m / cσ) * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) :=
          mul_le_mul_of_nonneg_right b2 b3.le
        _ = (T.pl.sigmaFlat m / cσ) * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hG1 (by positivity)
    have a2 : T.pl.N m ^ (-2 + 25 / 16 * (T.pl.P m).β) ≤ T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) :=
      hp _ _ (by linarith only [hβ, hβle])
    have a3 : T.gaugeL Cg m * T.pl.N m ^ (-2 + 23 / 16 * (T.pl.P m).β) ≤
        (T.pl.sigmaFlat m / cσ) * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m := by
      have b1 : T.pl.N m ^ (-2 + 23 / 16 * (T.pl.P m).β) ≤ T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) :=
        hp _ _ (by linarith only [hβ, hβle])
      have b2 : (1 : ℝ) ≤ T.pl.sigmaFlat m / cσ := by rw [le_div_iff₀ hcσ]; linarith only [hσge]
      have b3 := hp0 (-2 + 7 / 4 * (T.pl.P m).β)
      calc T.gaugeL Cg m * T.pl.N m ^ (-2 + 23 / 16 * (T.pl.P m).β) ≤
            T.gaugeL Cg m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) :=
            mul_le_mul_of_nonneg_left b1 hG0
        _ = 1 * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m := by ring
        _ ≤ _ := by gcongr
    have s1 := hT1.trans (mul_le_mul_of_nonneg_left a1 (by positivity))
    have s2 := hT2.trans (mul_le_mul_of_nonneg_left a2 (by positivity))
    have s3 := hT3.trans (by
      have := mul_le_mul_of_nonneg_left a3 (show 0 ≤ 2 ^ 21 * Real.sqrt κc by positivity)
      calc 2 ^ 21 * Real.sqrt κc * T.gaugeL Cg m * T.pl.N m ^ (-2 + 23 / 16 * (T.pl.P m).β)
          = 2 ^ 21 * Real.sqrt κc *
            (T.gaugeL Cg m * T.pl.N m ^ (-2 + 23 / 16 * (T.pl.P m).β)) := by ring
        _ ≤ 2 ^ 21 * Real.sqrt κc *
            ((T.pl.sigmaFlat m / cσ) * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m) :=
          this)
    have e1 : 32 * Real.sqrt κc *
        ((T.pl.sigmaFlat m / cσ) * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m)
        = (32 * Real.sqrt κc / cσ) *
          (T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m) := by
      ring
    have e2 : 8 * |CU| * KΩ * T.pl.sigmaFlat m * T.gaugeL Cg m * T.pl.N m ^
        (-2 + 7 / 4 * (T.pl.P m).β)
        = (8 * |CU| * KΩ) * (T.pl.sigmaFlat m * T.pl.N m ^
          (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m) := by ring
    have e3 : 2 ^ 21 * Real.sqrt κc *
        ((T.pl.sigmaFlat m / cσ) * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m)
        = (2 ^ 21 * Real.sqrt κc / cσ) *
          (T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m) := by
      ring
    rw [e1] at s1; rw [e2] at s2; rw [e3] at s3
    calc _ ≤
          KP3 * (T.pl.sigmaFlat m * T.pl.N m ^
            (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m) := by rw [hKP3]; linarith only [s1, s2, s3]
      _ ≤ _ := mul_le_mul_of_nonneg_right hKvP3 htarget0
  · have hΦ := hΦG m hm t ht htIn.le hgrowth
    have hΩle : |R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m τ') (T.pl.N (m - 1)))
        (T.pl.P m).thetaSeed t| ≤
        T.pl.N m ^ ((T.pl.P m).β / 16) * (32 * Real.sqrt κc * T.pl.N m ^ (T.pl.P m).β) := by
      exact hΩ0.trans (mul_le_mul hlgN hXle hX0 (hp0 _).le)
    have hT2 : lg * |R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m τ') (T.pl.N (m - 1)))
        (T.pl.P m).thetaSeed t| * (Real.sqrt 2 / (T.pl.P m).N) *
          |inner ℝ (T.pl.xi m t) (T.nodeRel m t)| ≤ 64 * Real.sqrt κc * T.gaugeL Cg m * T.pl.N m ^
              (-2 + 34 / 16 * (T.pl.P m).β) := by
      rw [show Real.sqrt 2 / (T.pl.P m).N = Real.sqrt 2 / T.pl.N m from by rw [hNm']]
      have hs2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have e1 : lg * |R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m τ') (T.pl.N (m - 1)))
          (T.pl.P m).thetaSeed t| * (Real.sqrt 2 / T.pl.N m) *
            |inner ℝ (T.pl.xi m t) (T.nodeRel m t)| ≤
          T.pl.N m ^ ((T.pl.P m).β / 16) *
                (T.pl.N m ^ ((T.pl.P m).β / 16) * (32 * Real.sqrt κc * T.pl.N m ^ (T.pl.P m).β)) *
                (2 / T.pl.N m) *
            (T.pl.N m ^ (-1 + (T.pl.P m).β) * T.gaugeL Cg m) := by
        have : 0 ≤ Real.sqrt 2 / T.pl.N m := by positivity
        have := hp0 ((T.pl.P m).β / 16)
        gcongr
      refine e1.trans (le_of_eq ?_)
      rw [div_eq_mul_inv (2 : ℝ) (T.pl.N m), ← Real.rpow_neg_one (T.pl.N m)]
      have : T.pl.N m ^ ((T.pl.P m).β / 16) *
          (T.pl.N m ^ ((T.pl.P m).β / 16) * (32 * Real.sqrt κc * T.pl.N m ^ (T.pl.P m).β)) *
          (2 * T.pl.N m ^ (-1 : ℝ)) *
            (T.pl.N m ^ (-1 + (T.pl.P m).β) * T.gaugeL Cg m)
          = 64 * Real.sqrt κc * T.gaugeL Cg m *
            (T.pl.N m ^ ((T.pl.P m).β / 16) * T.pl.N m ^ ((T.pl.P m).β / 16) *
              T.pl.N m ^ (T.pl.P m).β *
              T.pl.N m ^ (-1 : ℝ) * T.pl.N m ^ (-1 + (T.pl.P m).β)) := by ring
      rw [this, hadd, hadd, hadd, hadd]
      ring_nf
    refine hZ3.trans ?_
    unfold SndGrow
    have hcore0 : 0 ≤ T.pl.N m ^ (-2 + 11 / 4 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2 := by
      have := hp0 (-2 + 11 / 4 * (T.pl.P m).β); positivity
    have htarget0 : 0 ≤ Rnd Cg T 0 m * T.pl.N m ^ (-2 + 11 / 4 * (T.pl.P m).β) *
        T.gaugeL Cg m ^ 2 := by
      positivity
    have hcoreR : T.pl.N m ^ (-2 + 11 / 4 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2 ≤
        Rnd Cg T 0 m * T.pl.N m ^ (-2 + 11 / 4 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2 := by
      calc T.pl.N m ^ (-2 + 11 / 4 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2 =
            1 * (T.pl.N m ^ (-2 + 11 / 4 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2) := (one_mul _).symm
        _ ≤ Rnd Cg T 0 m * (T.pl.N m ^ (-2 + 11 / 4 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2) :=
          mul_le_mul_of_nonneg_right hRnd1 hcore0
        _ = _ := by ring
    have a1 : T.pl.N m ^ (-2 + 33 / 16 * (T.pl.P m).β) ≤ T.pl.N m ^ (-2 + 11 / 4 * (T.pl.P m).β) *
        T.gaugeL Cg m ^ 2 := by
      calc T.pl.N m ^ (-2 + 33 / 16 * (T.pl.P m).β) ≤
            T.pl.N m ^ (-2 + 11 / 4 * (T.pl.P m).β) := hp _ _ (by linarith only [hβ, hβle])
        _ = T.pl.N m ^ (-2 + 11 / 4 * (T.pl.P m).β) * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (one_le_pow₀ hG1) (hp0 _).le
    have a2 : T.gaugeL Cg m * T.pl.N m ^ (-2 + 34 / 16 * (T.pl.P m).β) ≤
        T.pl.N m ^ (-2 + 11 / 4 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2 := by
      calc T.gaugeL Cg m * T.pl.N m ^ (-2 + 34 / 16 * (T.pl.P m).β) ≤
            T.gaugeL Cg m ^ 2 * T.pl.N m ^ (-2 + 11 / 4 * (T.pl.P m).β) :=
            mul_le_mul hGG (hp _ _ (by linarith only [hβ, hβle])) (hp0 _).le (by positivity)
        _ = _ := by ring
    have a3 : T.gaugeL Cg m * T.pl.N m ^ (-2 + 23 / 16 * (T.pl.P m).β) ≤
        T.pl.N m ^ (-2 + 11 / 4 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2 := by
      calc T.gaugeL Cg m * T.pl.N m ^ (-2 + 23 / 16 * (T.pl.P m).β) ≤
            T.gaugeL Cg m ^ 2 * T.pl.N m ^ (-2 + 11 / 4 * (T.pl.P m).β) :=
            mul_le_mul hGG (hp _ _ (by linarith only [hβ, hβle])) (hp0 _).le (by positivity)
        _ = _ := by ring
    have s1 := hT1.trans (mul_le_mul_of_nonneg_left (a1.trans hcoreR) (by positivity))
    have s2 : lg * |R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m τ') (T.pl.N (m - 1)))
        (T.pl.P m).thetaSeed t| * (Real.sqrt 2 / (T.pl.P m).N) *
          |inner ℝ (T.pl.xi m t) (T.nodeRel m t)| ≤
              64 * Real.sqrt κc * (Rnd Cg T 0 m * T.pl.N m ^
                (-2 + 11 / 4 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2) := by
      refine hT2.trans ?_
      calc 64 * Real.sqrt κc * T.gaugeL Cg m * T.pl.N m ^ (-2 + 34 / 16 * (T.pl.P m).β)
          = 64 * Real.sqrt κc * (T.gaugeL Cg m * T.pl.N m ^ (-2 + 34 / 16 * (T.pl.P m).β)) := by
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (a2.trans hcoreR) (by positivity)
    have s3 : lg * 2 ^ 21 * ((T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m) * (T.pl.P m).N ^
        (-(13 / 8 * (T.pl.P m).β))) *
          (Real.sqrt κc * T.pl.N m ^ (T.pl.P m).β) ≤
            2 ^ 21 * Real.sqrt κc * (Rnd Cg T 0 m * T.pl.N m ^
              (-2 + 11 / 4 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2) := by
      refine hT3.trans ?_
      calc 2 ^ 21 * Real.sqrt κc * T.gaugeL Cg m * T.pl.N m ^ (-2 + 23 / 16 * (T.pl.P m).β)
          = 2 ^ 21 * Real.sqrt κc *
            (T.gaugeL Cg m * T.pl.N m ^ (-2 + 23 / 16 * (T.pl.P m).β)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (a3.trans hcoreR) (by positivity)
    calc _ ≤
          KG3 * (Rnd Cg T 0 m * T.pl.N m ^
            (-2 + 11 / 4 * (T.pl.P m).β) * T.gaugeL Cg m ^
            2) := by rw [hKG3]; linarith only [s1, s2, s3]
      _ ≤ _ := mul_le_mul_of_nonneg_right hKvG3 htarget0
  · refine hZ4'.trans ?_
    unfold SndN
    have b1 : T.pl.N m ^ (-1 + 17 / 16 * (T.pl.P m).β) ≤
        T.pl.N m ^ (T.pl.P m).β * T.pl.N m ^ (-1 + 11 / 16 * (T.pl.P m).β) := by
      rw [hadd]; exact hp _ _ (by linarith only [hβ, hβle])
    have b2 : T.pl.N m ^ (T.pl.P m).β ≤ T.pl.sigmaFlat m ^ 2 / cσ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have : (cσ * T.pl.N m ^ ((T.pl.P m).β / 2)) ^ 2 ≤ T.pl.sigmaFlat m ^ 2 :=
        pow_le_pow_left₀ (by have := hp0 ((T.pl.P m).β / 2); positivity) hσcσ 2
      have e : (cσ * T.pl.N m ^ ((T.pl.P m).β / 2)) ^ 2 =
          cσ ^ 2 * (T.pl.N m ^ ((T.pl.P m).β / 2) * T.pl.N m ^ ((T.pl.P m).β / 2)) := by ring
      rw [e, hadd, show (T.pl.P m).β / 2 + (T.pl.P m).β / 2 = (T.pl.P m).β by ring] at this
      linarith only [this]
    have htarget0 : 0 ≤ T.pl.sigmaFlat m ^ 2 * T.pl.N m ^ (-1 + 11 / 16 * (T.pl.P m).β) *
        Rnd Cg T 0 m := by
      positivity
    have b3 : T.gaugeL Cg m * T.pl.N m ^ (-1 + 17 / 16 * (T.pl.P m).β) ≤
        (1 / cσ ^ 2) * (T.pl.sigmaFlat m ^ 2 * T.pl.N m ^
          (-1 + 11 / 16 * (T.pl.P m).β) * Rnd Cg T 0 m) := by
      have c1 := hp0 (-1 + 11 / 16 * (T.pl.P m).β)
      calc T.gaugeL Cg m * T.pl.N m ^ (-1 + 17 / 16 * (T.pl.P m).β)
          ≤ Rnd Cg T 0 m * (T.pl.N m ^ (T.pl.P m).β * T.pl.N m ^ (-1 + 11 / 16 * (T.pl.P m).β)) :=
            mul_le_mul hGR b1 (hp0 _).le hR0
        _ ≤ Rnd Cg T 0 m * ((T.pl.sigmaFlat m ^ 2 / cσ ^ 2) * T.pl.N m ^
            (-1 + 11 / 16 * (T.pl.P m).β)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b2 c1.le) hR0
        _ = _ := by field_simp
    have hKvge : 64 * Real.sqrt κc / cσ ^ 2 ≤ Kv := by rw [← hKP4]; exact hKvP4
    calc 64 * Real.sqrt κc * T.gaugeL Cg m * T.pl.N m ^ (-1 + 17 / 16 * (T.pl.P m).β)
        = 64 * Real.sqrt κc * (T.gaugeL Cg m * T.pl.N m ^ (-1 + 17 / 16 * (T.pl.P m).β)) := by ring
      _ ≤ 64 * Real.sqrt κc * ((1 / cσ ^ 2) *
          (T.pl.sigmaFlat m ^ 2 * T.pl.N m ^ (-1 + 11 / 16 * (T.pl.P m).β) * Rnd Cg T 0 m)) :=
          mul_le_mul_of_nonneg_left b3 (by positivity)
      _ = (64 * Real.sqrt κc / cσ ^ 2) *
          (T.pl.sigmaFlat m ^ 2 * T.pl.N m ^ (-1 + 11 / 16 * (T.pl.P m).β) * Rnd Cg T 0 m) := by
        ring
      _ ≤ Kv * (T.pl.sigmaFlat m ^ 2 * T.pl.N m ^ (-1 + 11 / 16 * (T.pl.P m).β) * Rnd Cg T 0 m) :=
        mul_le_mul_of_nonneg_right hKvge htarget0
  · refine hZ4'.trans ?_
    unfold SndNGrow RndGrow
    have htarget0 : 0 ≤ T.pl.N m ^ (-1 + 23 / 16 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2 *
        (Rnd Cg T 0 m * T.pl.N m ^ (3 / 4 * (T.pl.P m).β)) := by
      positivity
    have b1 : T.pl.N m ^ (-1 + 17 / 16 * (T.pl.P m).β) ≤ T.pl.N m ^ (-1 + 23 / 16 * (T.pl.P m).β) *
        T.pl.N m ^ (3 / 4 * (T.pl.P m).β) := by
      rw [hadd]; exact hp _ _ (by linarith only [hβ, hβle])
    have b2 : T.gaugeL Cg m * T.pl.N m ^ (-1 + 17 / 16 * (T.pl.P m).β) ≤
        T.pl.N m ^ (-1 + 23 / 16 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2 *
          (Rnd Cg T 0 m * T.pl.N m ^ (3 / 4 * (T.pl.P m).β)) := by
      have c1 := hp0 (-1 + 23 / 16 * (T.pl.P m).β); have c2 := hp0 (3 / 4 * (T.pl.P m).β)
      calc T.gaugeL Cg m * T.pl.N m ^ (-1 + 17 / 16 * (T.pl.P m).β)
          ≤ T.gaugeL Cg m ^ 2 * (T.pl.N m ^ (-1 + 23 / 16 * (T.pl.P m).β) * T.pl.N m ^
            (3 / 4 * (T.pl.P m).β)) := mul_le_mul hGG b1 (hp0 _).le (by positivity)
        _ = 1 * (T.pl.N m ^ (-1 + 23 / 16 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2 * T.pl.N m ^
            (3 / 4 * (T.pl.P m).β)) := by ring
        _ ≤ Rnd Cg T 0 m * (T.pl.N m ^ (-1 + 23 / 16 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2 *
            T.pl.N m ^ (3 / 4 * (T.pl.P m).β)) :=
            mul_le_mul_of_nonneg_right hRnd1 (by positivity)
        _ = _ := by ring
    have hKvge : 64 * Real.sqrt κc ≤ Kv := by rw [← hKG4]; exact hKvG4
    calc 64 * Real.sqrt κc * T.gaugeL Cg m * T.pl.N m ^ (-1 + 17 / 16 * (T.pl.P m).β)
        = 64 * Real.sqrt κc * (T.gaugeL Cg m * T.pl.N m ^ (-1 + 17 / 16 * (T.pl.P m).β)) := by ring
      _ ≤ 64 * Real.sqrt κc * (T.pl.N m ^ (-1 + 23 / 16 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2 *
          (Rnd Cg T 0 m * T.pl.N m ^ (3 / 4 * (T.pl.P m).β))) :=
          mul_le_mul_of_nonneg_left b2 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hKvge htarget0

end SolutionConstruction
end Ring
end EulerBlowup
