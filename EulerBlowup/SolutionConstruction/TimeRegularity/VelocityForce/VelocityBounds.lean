/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import EulerBlowup.SolutionConstruction.LayerRows.FanBridgeRows.LayerGradients
import EulerBlowup.SolutionConstruction.TimeRegularity.Readout.Amplitudes
import Mathlib.Analysis.Complex.ExponentialBounds

public import EulerBlowup.SolutionConstruction.TimeRegularity.ForceSumRows
import CAS.CEGA

/-!
# The divergent readout integral and the bounded velocities

The stage lengths and the divergent readout integral of the ring tower (`bkm_ring`): stage `k` lasts
at least `0.7 / σ_flat (k - 1)`, `Aflat (n + 1) / σ_flat n → ∞`, and the time integral of the
readout amplitude `A / (2 r₀)` diverges (`bkm_ring_int_aux`). The designed velocity is bounded on
the half-plane, with the layer bounds `N_m^(-1+2β)` and their summability (`vel_bounded_ring`), the
node of layer `m` moves at speed at most `N_(m-1)` (`nodeSpeed_le_ring`), and the designed velocity
is `K` applied to the designed vorticity (`vel_eq_K`).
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

variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {pde : Tower.PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {b : Tower.RingBaseParams g}

/-- The stage times of the tower are strictly increasing. -/
private theorem bkm_ring_tmono_aux (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) : StrictMono T.pl.t := fun a b' hab ↦
  (staircase_facts_ring_red_aux NStar Cr Cg T hT (b' + 1) (by omega)).t_mono
    (show a ≤ b' + 1 by omega)
    (show b' ≤ b' + 1 by omega) hab

/-- The flat amplitudes `Aflat` are monotone. -/
private theorem bkm_ring_Amono_aux (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) : Monotone T.pl.Aflat := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [staircase_facts_ring_succ_aux NStar Cr Cg T hT n]
  have hρ := (staircase_facts_ring_red_aux NStar Cr Cg T hT (n + 1) (by omega)).S7_rho (n + 1)
      (by omega) le_rfl
  have hA := SolutionConstruction.staircase_facts_Apos_aux NStar T.pl hT.toCore n
  nlinarith

/-- Stage `k` lasts longer than `0.7 / σ_flat (k - 1)`. -/
private theorem bkm_ring_len_aux (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) :
    ∀ k : ℕ, 1 ≤ k → 0.7 / T.pl.sigmaFlat (k - 1) < T.pl.t (k + 1) - T.pl.t k := by
  intro k hk
  have hsm := bkm_ring_tmono_aux NStar Cr Cg T hT
  have hI : T.pl.t (k + 1) ∈ T.pl.I k := ⟨(hsm (Nat.lt_succ_self k)).le, le_rfl⟩
  have hman := (staircase_facts_ring_red_aux NStar Cr Cg T hT (k + 1) (by omega)).man_mem (k + 1)
      (by omega) le_rfl
  rw [Nat.add_sub_cancel] at hman
  have hd := (hT.drive k (T.pl.t (k + 1)) hI).2.2.2.2.2.1 hk hman.2.le
  linarith [hman.2]

/-- `Aflat (n + 1) / σ_flat n → ∞`. -/
private theorem bkm_ring_tend_aux (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) :
    Tendsto (fun n ↦ T.pl.Aflat (n + 1) / T.pl.sigmaFlat n) atTop atTop := by
  have hκ := hT.kpos
  have hApos := SolutionConstruction.staircase_facts_Apos_aux NStar T.pl hT.toCore
  have h0 := hApos 0
  set c : ℝ := 1e10 / κc * Real.sqrt (κc * T.pl.Aflat 0)
  have hc0 : 0 < c := by positivity
  have htt : Tendsto (fun n : ℕ ↦ c * (1e5 : ℝ) ^ n) atTop atTop :=
    Tendsto.const_mul_atTop hc0 (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  refine tendsto_atTop_mono (fun n ↦ ?_) htt
  have hAn := hApos n
  have hσ : 0 < T.pl.sigmaFlat n := by unfold Tower.TowerData.sigmaFlat; positivity
  rw [le_div_iff₀ hσ, staircase_facts_ring_succ_aux NStar Cr Cg T hT n]
  have hρ := (staircase_facts_ring_red_aux NStar Cr Cg T hT (n + 1) (by omega)).S7_rho (n + 1)
      (by omega) le_rfl
  have hgeom := staircase_facts_ring_geom_aux NStar Cr Cg T hT n
  have hsq : Real.sqrt (κc * T.pl.Aflat 0) * (1e5 : ℝ) ^ n ≤ Real.sqrt (κc * T.pl.Aflat n) := by
    have e1 : Real.sqrt (κc * T.pl.Aflat 0) * (1e5 : ℝ) ^ n =
        Real.sqrt (κc * T.pl.Aflat 0 * ((1e5 : ℝ) ^ n) ^ 2) := by
      rw [Real.sqrt_mul' _ (by positivity : (0 : ℝ) ≤ ((1e5 : ℝ) ^ n) ^ 2),
          Real.sqrt_sq (by positivity)]
    rw [e1]
    apply Real.sqrt_le_sqrt
    have e2 : ((1e5 : ℝ) ^ n) ^ 2 = (1e10 : ℝ) ^ n := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [e2]
    nlinarith
  have hsn : T.pl.sigmaFlat n = Real.sqrt (κc * T.pl.Aflat n) := rfl
  have hss : Real.sqrt (κc * T.pl.Aflat n) * Real.sqrt (κc * T.pl.Aflat n) = κc * T.pl.Aflat n :=
    Real.mul_self_sqrt (by positivity)
  calc c * (1e5 : ℝ) ^ n * T.pl.sigmaFlat n
      = 1e10 / κc * (Real.sqrt (κc * T.pl.Aflat 0) * (1e5 : ℝ) ^ n) *
        Real.sqrt (κc * T.pl.Aflat n) := by
        grind
    _ ≤ 1e10 / κc * Real.sqrt (κc * T.pl.Aflat n) * Real.sqrt (κc * T.pl.Aflat n) := by
        gcongr
    _ = 1e10 * T.pl.Aflat n := by rw [mul_assoc, hss]; field_simp
    _ ≤ T.pl.rho (n + 1) * T.pl.Aflat n := by nlinarith

/-- Only finitely many stage times lie below any `τ < Tstar`. -/
private theorem bkm_ring_bdd_aux (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) (τ : ℝ) (hτ : τ < T.pl.Tstar) :
    BddAbove {n : ℕ | T.pl.t n ≤ τ} := by
  obtain ⟨hbdd, -, -⟩ := Tstar_finite NStar Cr Cg T hT
  obtain ⟨K₀, hK₀⟩ : ∃ K₀, τ < T.pl.t K₀ := by
    unfold Tower.TowerData.Tstar at hτ; exact (lt_ciSup_iff hbdd).1 hτ
  refine ⟨K₀, fun n hn ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have := (bkm_ring_tmono_aux NStar Cr Cg T hT).monotone hlt.le
  exact absurd (lt_of_le_of_lt hn hK₀) (not_lt.2 this)

/-- Divergence of the readout integral: if stage `k` lasts at least `c / σ_flat (k - 1)`, the
staircase amplitude `A / (2 r₀)` has an integrable minorant whose integral up to some `T' < Tstar`
exceeds any `M`. -/
private theorem bkm_ring_int_aux (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) (h : SolutionConstruction.StaircaseFacts T.pl)
    (c : ℝ) (hc : 0 < c)
    (hlen : ∀ k : ℕ, 1 ≤ k → c / T.pl.sigmaFlat (k - 1) ≤ T.pl.t (k + 1) - T.pl.t k) :
    ∀ M : ℝ, ∃ T' ∈ Ico 0 T.pl.Tstar, ∃ gω : ℝ → ℝ,
      (∀ τ ∈ Icc 0 T', 0 ≤ gω τ ∧
        gω τ ≤ (SolutionConstruction.staircaseOf T.pl h).A
          ((SolutionConstruction.staircaseOf T.pl h).stage τ) / (2 * g.r₀)) ∧
      IntervalIntegrable gω volume 0 T' ∧ M ≤ ∫ τ in (0 : ℝ)..T', gω τ := by
  intro M
  have hr := g.r₀_pos
  have hApos := SolutionConstruction.staircase_facts_Apos_aux NStar T.pl hT.toCore
  have hAmono := bkm_ring_Amono_aux NStar Cr Cg T hT
  have hsm := bkm_ring_tmono_aux NStar Cr Cg T hT
  have ht0 : T.pl.t 0 = 0 := h.t_zero
  have htend : Tendsto (fun n ↦
      c / (2 * g.r₀) * (T.pl.Aflat (n + 1) / T.pl.sigmaFlat n)) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) (bkm_ring_tend_aux NStar Cr Cg T hT)
  obtain ⟨n, hn⟩ := (htend.eventually_ge_atTop M).exists
  set k := n + 1 with hk
  set T' := T.pl.t (k + 1) with hT'
  set S := SolutionConstruction.staircaseOf T.pl h
  set gω : ℝ → ℝ := fun τ ↦ S.A (S.stage τ) / (2 * g.r₀) with hg
  have hSt : S.t = T.pl.t := rfl
  have hSA : S.A = T.pl.Aflat := rfl
  have hT'lt : T' < T.pl.Tstar := h.t_lt (k + 1)
  have hT'0 : 0 ≤ T' := by rw [← ht0]; exact hsm.monotone (Nat.zero_le _)
  have hstage_mono : ∀ τ τ' : ℝ, 0 ≤ τ → τ ≤ τ' → τ' < T.pl.Tstar → S.stage τ ≤ S.stage τ' := by
    intro τ τ' h0 hle hlt
    change sSup {m : ℕ | S.t m ≤ τ} ≤ sSup {m : ℕ | S.t m ≤ τ'}
    rw [hSt]
    exact csSup_le_csSup (bkm_ring_bdd_aux NStar Cr Cg T hT τ' hlt) ⟨0, by simp [ht0, h0]⟩
      (fun m (hm : T.pl.t m ≤ τ) ↦ hm.trans hle)
  have hstage_ge : ∀ τ : ℝ, T.pl.t k ≤ τ → τ < T.pl.Tstar → k ≤ S.stage τ := by
    intro τ hle hlt
    change k ≤ sSup {m : ℕ | S.t m ≤ τ}
    rw [hSt]
    exact le_csSup (bkm_ring_bdd_aux NStar Cr Cg T hT τ hlt) hle
  have hg0 : ∀ τ, 0 ≤ gω τ := fun τ ↦ by
    simp only [hg, hSA]; exact div_nonneg (hApos _).le (by positivity)
  have hgmono : MonotoneOn gω (Icc 0 T') := by
    intro τ hτ τ' hτ' hle
    simp only [hg, hSA]
    exact div_le_div_of_nonneg_right (hAmono (hstage_mono τ τ' hτ.1 hle (hτ'.2.trans_lt hT'lt)))
      (by positivity)
  have hint : IntervalIntegrable gω volume 0 T' :=
    (hgmono.mono (by rw [uIcc_of_le hT'0])).intervalIntegrable
  refine ⟨T', ⟨hT'0, hT'lt⟩, gω, fun τ _ ↦ ⟨hg0 τ, le_rfl⟩, hint, ?_⟩
  have htk0 : 0 ≤ T.pl.t k := by rw [← ht0]; exact hsm.monotone (Nat.zero_le _)
  have htk1 : T.pl.t k ≤ T' := hsm.monotone (Nat.le_succ _)
  have hint1 : IntervalIntegrable gω volume 0 (T.pl.t k) :=
    (hgmono.mono (by rw [uIcc_of_le htk0]; exact Icc_subset_Icc le_rfl htk1)).intervalIntegrable
  have hint2 : IntervalIntegrable gω volume (T.pl.t k) T' :=
    (hgmono.mono (by rw [uIcc_of_le htk1]; exact Icc_subset_Icc htk0 le_rfl)).intervalIntegrable
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hI1 : 0 ≤ ∫ τ in (0 : ℝ)..T.pl.t k, gω τ :=
    intervalIntegral.integral_nonneg htk0 fun τ _ ↦ hg0 τ
  have hconst : ∀ τ ∈ Icc (T.pl.t k) T', T.pl.Aflat k / (2 * g.r₀) ≤ gω τ := by
    intro τ hτ
    simp only [hg, hSA]
    exact div_le_div_of_nonneg_right (hAmono (hstage_ge τ hτ.1 (hτ.2.trans_lt hT'lt)))
        (by positivity)
  have hI2 : (T' - T.pl.t k) * (T.pl.Aflat k / (2 * g.r₀)) ≤ ∫ τ in T.pl.t k..T', gω τ := by
    have := intervalIntegral.integral_mono_on htk1 intervalIntegrable_const hint2 hconst
    rwa [intervalIntegral.integral_const, smul_eq_mul] at this
  have hlenk := hlen k (by omega)
  rw [hk, Nat.add_sub_cancel] at hlenk
  have hAk := (hApos k).le
  calc M ≤ c / (2 * g.r₀) * (T.pl.Aflat (n + 1) / T.pl.sigmaFlat n) := hn
    _ = c / T.pl.sigmaFlat n * (T.pl.Aflat k / (2 * g.r₀)) := by rw [hk]; ring
    _ ≤ (T' - T.pl.t k) * (T.pl.Aflat k / (2 * g.r₀)) :=
        mul_le_mul_of_nonneg_right (by rw [hT', hk]; exact hlenk) (by positivity)
    _ ≤ ∫ τ in T.pl.t k..T', gω τ := hI2
    _ ≤ (∫ τ in (0 : ℝ)..T.pl.t k, gω τ) + ∫ τ in T.pl.t k..T', gω τ := by linarith
    _ = ∫ τ in (0 : ℝ)..T', gω τ := hsplit

/-- The divergent readout integral of the ring tower: the stage lengths are at least
`0.7 / σ_flat (k - 1)`, `Aflat (n + 1) / σ_flat n → ∞`, and the integral of a minorant of the
staircase amplitude `A / (2 r₀)` over `[0, T']`, `T' < Tstar`, exceeds any bound. -/
theorem bkm_ring (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T)
    (h : SolutionConstruction.StaircaseFacts T.pl) :
    (∀ k : ℕ, 1 ≤ k → 0.7 / T.pl.sigmaFlat (k - 1) ≤ T.pl.t (k + 1) - T.pl.t k) ∧
    Tendsto (fun n ↦ T.pl.Aflat (n + 1) / T.pl.sigmaFlat n) atTop atTop ∧
    ∀ M : ℝ, ∃ T' ∈ Ico 0 T.pl.Tstar, ∃ gω : ℝ → ℝ,
      (∀ τ ∈ Icc 0 T', 0 ≤ gω τ ∧
        gω τ ≤ (SolutionConstruction.staircaseOf T.pl h).A
          ((SolutionConstruction.staircaseOf T.pl h).stage τ) / (2 * g.r₀)) ∧
      IntervalIntegrable gω volume 0 T' ∧ M ≤ ∫ τ in (0 : ℝ)..T', gω τ := by
  refine ⟨fun k hk ↦ (bkm_ring_len_aux NStar Cr Cg T hT k hk).le,
      bkm_ring_tend_aux NStar Cr Cg T hT,
    bkm_ring_int_aux NStar Cr Cg T hT h 0.7 (by norm_num) fun k hk ↦
      (bkm_ring_len_aux NStar Cr Cg T hT k hk).le⟩

/-- Every time of `[0, Tst)` lies in some stage of the staircase. -/
theorem vel_bounded_ring_stage_aux {Tst : ℝ} (S : Staircase Tst) (τ : ℝ)
    (hτ : τ ∈ Ico 0 Tst) :
    ∃ k : ℕ, τ ∈ Ico (S.t k) (S.t (k + 1)) := by
  classical
  have hex : ∃ n, τ < S.t n := (S.t_tendsto.eventually (Ioi_mem_nhds hτ.2)).exists
  have hk₀spec : τ < S.t (Nat.find hex) := Nat.find_spec hex
  have hk₀pos : 0 < Nat.find hex := by
    by_contra h
    have h0 : Nat.find hex = 0 := by omega
    rw [h0, S.t_zero] at hk₀spec
    linarith [hτ.1]
  refine ⟨Nat.find hex - 1, ?_, by rwa [Nat.sub_add_cancel hk₀pos]⟩
  by_contra hlt
  push Not at hlt
  exact Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega) hlt

/-- The designed velocity of layer `m ≥ 1` is at most `N_m^(-1+2β)` on the half-plane. -/
private theorem vel_bounded_ring_layer_aux (NStar Cr Cg : ℝ → ℝ) (Kexp : ℕ)
    (hNdom : ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β)
    {pde : Tower.PDEIface g κc Pr} (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀)
    (hNsh : ∀ β : ℝ, 0 < β → NthrShRing g K hK Pr Cr χ₀ hχ β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T)
    (hpde : ∀ m s, pde.stagePDE T Cr m s → T.StagePDEAtRing Cr m s)
    (hsz : ∀ m s, pde.sizes T Cr m s → T.StageSizesAtRing K hK χ₀ hχ Cr m s)
    (hsf : SolutionConstruction.StaircaseFacts T.pl)
    (m : ℕ) (hm : 1 ≤ m) (t : ℝ) (ht : t ∈ Ico 0 T.pl.Tstar) (y : R2) (hy : y ∈ g.halfPlane) :
    ‖Designed.vL T m t y‖ ≤ T.pl.N m ^ (-1 + 2 * (T.pl.P m).β) := by
  have hm0 : m ≠ 0 := by omega
  have hN : T.pl.N m = (T.pl.P m).N := by unfold Tower.TowerData.N; rw [ite_eq_right hm0]
  have hNpos : 0 < (T.pl.P m).N := Real.exp_pos _
  unfold Designed.vL
  by_cases htin : T.pl.tIn m ≤ t
  swap
  · rw [ite_eq_right htin, norm_zero, hN]; exact Real.rpow_nonneg hNpos.le _
  rw [ite_eq_left htin]
  obtain ⟨k, hk0⟩ := vel_bounded_ring_stage_aux (SolutionConstruction.staircaseOf T.pl hsf) t ht
  have hk : T.pl.t k ≤ t ∧ t < T.pl.t (k + 1) := hk0
  have hmono : Monotone T.pl.t := hsf.t_strictMono.monotone
  have hmk : m ≤ k + 1 := by
    by_contra h
    push Not at h
    have : T.pl.t (k + 1) ≤ T.pl.tIn m := hmono (show k + 1 ≤ m - 1 by omega)
    linarith [hk.2]
  have hk1 : 1 ≤ k + 1 := by omega
  have ht' : T.pl.t (k + 1) ∈ T.pl.I (k + 1) := ⟨le_rfl, hmono (by omega)⟩
  obtain ⟨-, -, hst, -, hszR⟩ := hT.older (k + 1) hk1 (T.pl.t (k + 1)) ht' m hm hmk
  obtain ⟨R, hKin, hAmp, K4, hRH, -⟩ := hpde _ _ hst
  obtain ⟨R', hKin', tv, hSO, -, -, -, -, hu, -⟩ := hsz _ _ hszR
  have hera : t ∈ Icc (T.pl.tIn m) (T.pl.t (k + 1)) := ⟨htin, hk.2.le⟩
  obtain ⟨_, hgr, -⟩ := readout_two_points_ring_ident_aux T m hm (T.pl.t (k + 1)) R hKin t hera
  obtain ⟨-, hgr', -⟩ := readout_two_points_ring_ident_aux T m hm (T.pl.t (k + 1)) R' hKin' t hera
  have hcongr :=
    (Tower.layerR_congr_of_isKinOnRing K T m (T.pl.t (k + 1)) (T.pl.N (m - 1)) χ₀ R R' hKin hKin'
    t hera 0).2.2.2.2.2.2
  have hnode : (T.nbg m (T.pl.t (k + 1))).xc t = T.node m t := by
    simp only [Tower.TowerData.nbg, min_eq_left hk.2.le, max_eq_left htin,
        sub_self, zero_smul, add_zero]
  have hval : T.pl.uL m t (y - T.xc t) =
      Layer.vLayer K Pr (T.pl.P m) R' (T.pl.N (m - 1)) χ₀ t (y - T.node m t) := by
    rw [hu t hera]; unfold Tower.TowerData.nodeRel; congr 1; abel
  have hx : y - T.node m t ∈ Layer.halfPlaneN g ((T.nbg m (T.pl.t (k + 1))).xc t) := by
    rw [hnode]
    change 0 < g.rad (T.node m t + (y - T.node m t))
    rw [add_sub_cancel]
    have : -g.r₀ < y 1 := hy
    change 0 < g.r₀ + y 1
    linarith
  have hsup := hSO.sup_vel t hera (y - T.node m t) hx
  rw [hval]
  refine hsup.trans ?_
  have hgauge := hRH.gauge
  set P := (T.pl.P m).gauge (Cr (T.pl.P m).β)
  have hP1 : 1 ≤ P := hgauge.Nprev.1.trans hgauge.Nprev.2
  have hκ : 0 < κc := hT.kpos
  have hκP : κc ≤ P := hgauge.kappa.2.1
  have hAf : 1 ≤ (T.nbg m (T.pl.t (k + 1))).Aflat := hgauge.Aflat.1
  have hν0 : 0 ≤ (T.nbg m (T.pl.t (k + 1))).nu κc (T.pl.P m).N := by
    unfold Layer.Background.nu; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  have hνle : (T.nbg m (T.pl.t (k + 1))).nu κc (T.pl.P m).N ≤ (T.pl.P m).N * P := by
    unfold Layer.Background.nu
    refine mul_le_mul_of_nonneg_left ?_ hNpos.le
    have h1 : κc / (T.nbg m (T.pl.t (k + 1))).Aflat ≤ κc := div_le_self hκ.le hAf
    have h2 : Real.sqrt (κc / (T.nbg m (T.pl.t (k + 1))).Aflat) ≤ Real.sqrt P :=
      Real.sqrt_le_sqrt (by linarith)
    have h3 : Real.sqrt P ≤ P := by cas
    exact h2.trans h3
  have hseed : 0 < (T.pl.P m).thetaSeed := (T.pl.P m).thetaSeed_pos
  have hgt0 : 0 < R.growth t := hRH.growth_pos t hera
  have hamp : R.growth t * (T.pl.P m).thetaSeed ≤ 32 * (T.pl.P m).thetaPark := (hAmp t hera).2
  have htin_era : T.pl.tIn m ∈ Icc (T.nbg m (T.pl.t (k + 1))).tIn (T.nbg m (T.pl.t (k + 1))).τ :=
    ⟨le_rfl, htin.trans hk.2.le⟩
  have hg1 : R.growth (T.pl.tIn m) = 1 := by
    unfold Layer.NodeRecipeKin.growth
    have : (T.nbg m (T.pl.t (k + 1))).tIn = T.pl.tIn m := rfl
    rw [this, R.prop.init (T.pl.tIn m) htin_era]
    simp [e]
  have hRh : ‖R.Rhat t (T.pl.tIn m)‖ ≤ P * R.growth t := by
    have h := hRH.propagator (T.pl.tIn m) htin_era t hera htin
    rw [hg1, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right hgauge.CR' hgt0.le)
  have hwD : |R.whatD t| ≤ P * R.growth t := by
    unfold Layer.NodeRecipeKin.whatD
    have hti : (T.nbg m (T.pl.t (k + 1))).tIn = T.pl.tIn m := rfl
    rw [hti]
    have h1 : |R.Rhat t (T.pl.tIn m) (e 0) 1| ≤ ‖R.Rhat t (T.pl.tIn m) (e 0)‖ :=
      abs_apply_le_norm _ 1
    have h2 : ‖R.Rhat t (T.pl.tIn m) (e 0)‖ ≤ ‖R.Rhat t (T.pl.tIn m)‖ := by
      have := (R.Rhat t (T.pl.tIn m)).le_opNorm (e 0)
      have he : ‖(e 0 : R2)‖ = 1 := by simp [e]
      rw [he, mul_one] at this; exact this
    linarith
  have hw01 :=
    Layer.wb_mem_Icc Pr (T.pl.N (m - 1) * (t - (T.nbg m (T.pl.t (k + 1))).tIn))
  have hΩ : |R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m (T.pl.t (k + 1))) (T.pl.N (m - 1)))
      (T.pl.P m).thetaSeed t| ≤
      (T.nbg m (T.pl.t (k + 1))).nu κc (T.pl.P m).N * (R.growth t * (T.pl.P m).thetaSeed) * P := by
    unfold Layer.NodeRecipeKin.Omega
    rw [abs_mul, abs_of_nonneg hν0, abs_mul, abs_mul, abs_of_pos hseed]
    have hw : |Layer.ramp Pr (T.nbg m (T.pl.t (k + 1))) (T.pl.N (m - 1)) t| ≤ 1 := by
      unfold Layer.ramp BoussinesqBlowup.Layer.ramp; rw [abs_of_nonneg hw01.1]; exact hw01.2
    have h1 : |Layer.ramp Pr (T.nbg m (T.pl.t (k + 1))) (T.pl.N (m - 1)) t| *
        (T.pl.P m).thetaSeed * |R.whatD t| ≤
        1 * (T.pl.P m).thetaSeed * (P * R.growth t) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hw hseed.le) hwD (abs_nonneg _) (by positivity)
    calc (T.nbg m (T.pl.t (k + 1))).nu κc (T.pl.P m).N * (|Layer.ramp Pr (T.nbg m (T.pl.t (k + 1)))
        (T.pl.N (m - 1)) t| * (T.pl.P m).thetaSeed * |R.whatD t|)
        ≤ (T.nbg m (T.pl.t (k + 1))).nu κc (T.pl.P m).N *
          (1 * (T.pl.P m).thetaSeed * (P * R.growth t)) := mul_le_mul_of_nonneg_left h1 hν0
      _ = (T.nbg m (T.pl.t (k + 1))).nu κc (T.pl.P m).N *
          (R.growth t * (T.pl.P m).thetaSeed) * P := by ring
  rw [← hcongr, hgr', ← hgr]
  have hNβ0 : 0 ≤ (T.pl.P m).N ^ (T.pl.P m).β := Real.rpow_nonneg hNpos.le _
  have hbr : (T.nbg m (T.pl.t (k + 1))).nu κc (T.pl.P m).N * (R.growth t * (T.pl.P m).thetaSeed) +
      |R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m (T.pl.t (k + 1))) (T.pl.N (m - 1)))
          (T.pl.P m).thetaSeed t| ≤
      64 * P ^ 2 * (T.pl.P m).N ^ (T.pl.P m).β := by
    have h1 : (T.nbg m (T.pl.t (k + 1))).nu κc (T.pl.P m).N * (R.growth t * (T.pl.P m).thetaSeed) ≤
        ((T.pl.P m).N * P) * (32 * (T.pl.P m).thetaPark) :=
      mul_le_mul hνle hamp (by positivity) (by positivity)
    have h2 : (T.pl.P m).N * (T.pl.P m).thetaPark = (T.pl.P m).N ^ (T.pl.P m).β := by
      unfold Layer.LayerParams.thetaPark
      rw [show (T.pl.P m).N * (T.pl.P m).N ^ (-1 + (T.pl.P m).β) =
          (T.pl.P m).N ^ (1 : ℝ) * (T.pl.P m).N ^ (-1 + (T.pl.P m).β) by rw [Real.rpow_one],
            ← Real.rpow_add hNpos]
      congr 1; ring
    have h4 : (T.nbg m (T.pl.t (k + 1))).nu κc (T.pl.P m).N * (R.growth t * (T.pl.P m).thetaSeed) ≤
        32 * P * (T.pl.P m).N ^ (T.pl.P m).β := by
      calc _ ≤ ((T.pl.P m).N * P) * (32 * (T.pl.P m).thetaPark) := h1
        _ = 32 * P * ((T.pl.P m).N * (T.pl.P m).thetaPark) := by ring
        _ = 32 * P * (T.pl.P m).N ^ (T.pl.P m).β := by rw [h2]
    have h5 : (T.nbg m (T.pl.t (k + 1))).nu κc (T.pl.P m).N * (R.growth t * (T.pl.P m).thetaSeed) *
        P ≤ 32 * P * (T.pl.P m).N ^ (T.pl.P m).β * P :=
      mul_le_mul_of_nonneg_right h4 (by linarith)
    have h6 : 32 * P * (T.pl.P m).N ^ (T.pl.P m).β ≤ 32 * P ^ 2 * (T.pl.P m).N ^ (T.pl.P m).β := by
      have hPP : P ≤ P ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hPP hNβ0]
    have h7 : 32 * P * (T.pl.P m).N ^ (T.pl.P m).β * P =
        32 * P ^ 2 * (T.pl.P m).N ^ (T.pl.P m).β := by ring
    linarith [hΩ, h4, h5, h6, h7]
  obtain ⟨_, _, -, -⟩ := readout_two_points_ring_logN_aux NStar Cr Cg Kexp hNdom hCg T hT m hm
  have hthr := hT.thresholds m hm
  rw [hN] at hthr
  have hsh := nthrShRing_spec g K hK Pr Cr χ₀ hχ (T.pl.P m).β (T.pl.P m).β_pos (T.pl.P m).N
    ((hNsh _ (T.pl.P m).β_pos).trans hthr)
  have hgp : Tower.gaugeP (Cr (T.pl.P m).β) (T.pl.P m).N = P := rfl
  rw [hgp] at hsh
  set X := Tower.CshRingOf g K hK Pr (T.pl.P m).β (Cr (T.pl.P m).β) χ₀ hχ *
    Real.log (T.pl.P m).N ^ Tower.CshRingOf g K hK Pr (T.pl.P m).β (Cr (T.pl.P m).β) χ₀ hχ
  have hbr0 : 0 ≤ (T.nbg m (T.pl.t (k + 1))).nu κc (T.pl.P m).N *
      (R.growth t * (T.pl.P m).thetaSeed) +
      |R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m (T.pl.t (k + 1))) (T.pl.N (m - 1)))
          (T.pl.P m).thetaSeed t| := by positivity
  have htarget : T.pl.N m ^ (-1 + 2 * (T.pl.P m).β) =
      (T.pl.P m).N ^ (T.pl.P m).β * (T.pl.P m).N ^ (T.pl.P m).β / (T.pl.P m).N := by
    rw [hN, ← Real.rpow_add hNpos, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hNpos]
    congr 1; ring
  rw [htarget]
  refine div_le_div_of_nonneg_right ?_ hNpos.le
  rcases le_or_gt X 0 with hXle | hXpos
  · exact (mul_nonpos_of_nonpos_of_nonneg hXle hbr0).trans (by positivity)
  · calc X * _ ≤ X * (64 * P ^ 2 * (T.pl.P m).N ^ (T.pl.P m).β) := mul_le_mul_of_nonneg_left hbr
          hXpos.le
      _ = 64 * (X * P ^ 2) * (T.pl.P m).N ^ (T.pl.P m).β := by ring
      _ ≤ 64 * (1e-5 * (T.pl.P m).N ^ (T.pl.P m).β) * (T.pl.P m).N ^ (T.pl.P m).β := by gcongr
      _ = 64e-5 * ((T.pl.P m).N ^ (T.pl.P m).β * (T.pl.P m).N ^ (T.pl.P m).β) := by ring
      _ ≤ 1 * ((T.pl.P m).N ^ (T.pl.P m).β * (T.pl.P m).N ^ (T.pl.P m).β) :=
          mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hNβ0 hNβ0)
      _ = _ := one_mul _

/-- The layer velocity bounds `N_(m+1)^(-1+2β)` are summable. -/
private theorem vel_bounded_ring_sum_aux (NStar Cr Cg : ℝ → ℝ) (Kexp : ℕ)
    (hNdom : ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) :
    Summable (fun m ↦ T.pl.N (m + 1) ^ (-1 + 2 * (T.pl.P (m + 1)).β)) := by
  have hlogN : ∀ m, (6400 : ℝ) * 2 ^ m ≤ Real.log (T.pl.N (m + 1)) := by
    intro m
    induction m with
    | zero =>
      obtain ⟨hlog, -, hN, -⟩ :=
        readout_two_points_ring_logN_aux NStar Cr Cg Kexp hNdom hCg T hT 1 le_rfl
      rw [hN]; simpa using hlog
    | succ n ih =>
      have hg := ((hT.state (n + 2) (by omega)).1.S7_gauge (n + 1) (by omega) le_rfl).2.2.2
      rw [pow_succ]
      have : (n + 1 + 1) = n + 2 := by omega
      linarith
  have hterm : ∀ m, 0 ≤ T.pl.N (m + 1) ^ (-1 + 2 * (T.pl.P (m + 1)).β) ∧
      T.pl.N (m + 1) ^ (-1 + 2 * (T.pl.P (m + 1)).β) ≤ Real.exp (-(2 : ℝ) ^ m) := by
    intro m
    obtain ⟨-, _, hN, -⟩ := readout_two_points_ring_logN_aux NStar Cr Cg Kexp hNdom hCg T hT
        (m + 1) (by omega)
    have hNpos : 0 < T.pl.N (m + 1) := by rw [hN]; exact Real.exp_pos _
    refine ⟨Real.rpow_nonneg hNpos.le _, ?_⟩
    have hβ' := (T.pl.P (m + 1)).β_le
    rw [Real.rpow_def_of_pos hNpos]
    apply Real.exp_le_exp.2
    have hl := hlogN m
    have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    nlinarith
  have hgeo : Summable (fun m : ℕ ↦ Real.exp (-1) ^ m) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by norm_num))
  have hcmp : ∀ m : ℕ, Real.exp (-(2 : ℝ) ^ m) ≤ Real.exp (-1) ^ m := by
    intro m
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have : (m : ℝ) < 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  exact Summable.of_nonneg_of_le (fun m ↦ (hterm m).1) (fun m ↦ (hterm m).2.trans (hcmp m)) hgeo

/-- `|perpGrad Ψ| ≤ 2 |DΨ|`. -/
private theorem vel_bounded_ring_perp_aux (Ψ : R2 → ℝ) (y : R2) :
    ‖perpGrad Ψ y‖ ≤ 2 * ‖fderiv ℝ Ψ y‖ := by
  unfold perpGrad
  have he : ∀ i : Fin 2, ‖(e i : R2)‖ = 1 := fun i ↦ by simp [e]
  have h0 : |pd 0 Ψ y| ≤ ‖fderiv ℝ Ψ y‖ := by
    unfold pd; have := (fderiv ℝ Ψ y).le_opNorm (e 0); rw [he 0, mul_one] at this; exact this
  have h1 : |pd 1 Ψ y| ≤ ‖fderiv ℝ Ψ y‖ := by
    unfold pd; have := (fderiv ℝ Ψ y).le_opNorm (e 1); rw [he 1, mul_one] at this; exact this
  calc ‖-pd 1 Ψ y • (e 0 : R2) + pd 0 Ψ y • e 1‖ ≤ ‖-pd 1 Ψ y • (e 0 : R2)‖ +
        ‖pd 0 Ψ y • (e 1 : R2)‖ := norm_add_le _ _
    _ = |pd 1 Ψ y| + |pd 0 Ψ y| := by
        rw [norm_smul, norm_smul, he 0, he 1, mul_one, mul_one, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_neg]
    _ ≤ 2 * ‖fderiv ℝ Ψ y‖ := by linarith

/-- `|vOfPsi Ψ| ≤ r⁻¹ 2 |DΨ|`. -/
private theorem vel_bounded_ring_vOfPsi_aux (g : RingGeom) (Ψ : R2 → ℝ) (y : R2)
    (hr : 0 < g.rad y) :
    ‖vOfPsi g Ψ y‖ ≤ (g.rad y)⁻¹ * (2 * ‖fderiv ℝ Ψ y‖) := by
  change ‖-((Ring3D.rr g.r₀ y)⁻¹) • perpGrad Ψ y‖ ≤ _
  have hrr : Ring3D.rr g.r₀ y = g.rad y := rfl
  rw [norm_smul, norm_neg, hrr, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
  exact mul_le_mul_of_nonneg_left (vel_bounded_ring_perp_aux Ψ y) (inv_nonneg.2 hr.le)

/-- The control `ψ` has speed at most `1`. -/
private theorem vel_bounded_ring_psidot_aux (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T)
    (hsf : SolutionConstruction.StaircaseFacts T.pl)
    (t : ℝ) (ht : t ∈ Ico 0 T.pl.Tstar) : |deriv T.pl.ψ t| ≤ 1 := by
  obtain ⟨k, hk0⟩ := vel_bounded_ring_stage_aux (SolutionConstruction.staircaseOf T.pl hsf) t ht
  have hk : T.pl.t k ≤ t ∧ t < T.pl.t (k + 1) := hk0
  have hS := (hT.state (k + 1) (by omega)).1
  have hmem : t ∈ Icc 0 (T.pl.t (k + 1)) := ⟨ht.1, hk.2.le⟩
  have hvel := hS.S9_vel t hmem
  by_cases hd : DifferentiableAt ℝ T.pl.ψ t
  · have huniq : UniqueDiffWithinAt ℝ (Icc 0 (T.pl.t (k + 1))) t :=
      uniqueDiffOn_Icc (by linarith [ht.1, hk.2]) t hmem
    rw [← hd.derivWithin huniq]; exact hvel
  · rw [deriv_zero_of_not_differentiableAt hd, abs_zero]; exact zero_le_one

/-- The steering velocity is bounded. -/
private theorem vel_bounded_ring_steer_aux (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hsf : SolutionConstruction.StaircaseFacts T.pl) :
    ∃ Cst : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar, ∀ y, ‖T.vSt t y‖ ≤ Cst := by
  obtain ⟨c0, hrun0⟩ := hT.run0
  have hη : ReducedSystem.SteerCutoff η := hrun0.steering.1
  have hR0 := g.R₀_pos
  have hr0 := g.r₀_pos
  have hRle := g.R₀_le
  have hHs : ContDiff ℝ ∞ (ReducedSystem.steerH η g.R₀) :=
    ReducedSystem.contDiff_steerH η hη g.R₀ hR0
  have hHc : HasCompactSupport (ReducedSystem.steerH η g.R₀) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R2) g.R₀) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra h
    push Not at h
    exact hx (ReducedSystem.steerH_eq_zero_of_le_norm η hη g.R₀ hR0 x h.le)
  obtain ⟨M, hM⟩ := (hHc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
      (hHs.continuous_fderiv (by simp))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨4 / g.r₀ * (2 * (2 * g.r₀ * M)), fun t ht y ↦ ?_⟩
  obtain ⟨k, hk0⟩ := vel_bounded_ring_stage_aux (SolutionConstruction.staircaseOf T.pl hsf) t ht
  have hk : T.pl.t k ≤ t ∧ t < T.pl.t (k + 1) := hk0
  have hsteer : T.vSt t = ReducedSystem.vSt g η T.xc T.pl.ψ t := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0
      exact (hrun0.steering.2 t ⟨ht.1, hk.2.le⟩).1
    · obtain ⟨_, hrun⟩ := hT.run k hpos
      exact (hrun.steering.2 t ⟨ht.1, hk.2.le⟩).1
  obtain ⟨-, hnode⟩ := node_near_ring NStar Cr Cg thr4 Kc hKc hNring hCg T hT
  obtain ⟨hxc, -, -, -⟩ := hnode t ht
  have hxc2 : ‖T.xc t‖ ≤ g.r₀ / 2 := by nlinarith
  obtain ⟨⟨-, hzero, hrad, -⟩, -⟩ := ReducedSystem.vSt_localized_divFree g η hη T.xc T.pl.ψ t hxc2
  rw [hsteer]
  have hpos : 0 ≤ 4 / g.r₀ * (2 * (2 * g.r₀ * M)) := by positivity
  by_cases hy : g.R₀ ≤ ‖y - T.xc t‖
  · rw [hzero y hy, norm_zero]; exact hpos
  push Not at hy
  have hry := hrad y hy.le
  have hrpos : 0 < g.rad y := by linarith
  have hψ := vel_bounded_ring_psidot_aux NStar Cr Cg T hT hsf t ht
  have hrc : |g.rc T.xc t| ≤ 2 * g.r₀ := by
    obtain ⟨-, -, hupper, hpositive⟩ := hnode t ht
    rw [abs_of_pos hpositive]
    linarith only [hupper, hr0]
  have hfd : fderiv ℝ (ReducedSystem.PsiSt g η T.xc T.pl.ψ t) y =
      (-(deriv T.pl.ψ t) * g.rc T.xc t) • fderiv ℝ (ReducedSystem.steerH η g.R₀) (y - T.xc t) := by
    have h1 : ReducedSystem.PsiSt g η T.xc T.pl.ψ t = fun z ↦
        (-(deriv T.pl.ψ t) * g.rc T.xc t) * ReducedSystem.steerH η g.R₀ (z + (-T.xc t)) := by
      rfl
    have hHd : Differentiable ℝ (ReducedSystem.steerH η g.R₀) := hHs.differentiable (by simp)
    have hdiff : DifferentiableAt ℝ (fun z ↦ ReducedSystem.steerH η g.R₀ (z + -T.xc t)) y := by
      fun_prop
    rw [h1, fderiv_const_mul hdiff, fderiv_comp_add_right, ← sub_eq_add_neg]
  have hgrad : ‖fderiv ℝ (ReducedSystem.PsiSt g η T.xc T.pl.ψ t) y‖ ≤ 2 * g.r₀ * M := by
    rw [hfd, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg]
    calc |deriv T.pl.ψ t| * |g.rc T.xc t| * ‖fderiv ℝ (ReducedSystem.steerH η g.R₀) (y - T.xc t)‖
        ≤ 1 * (2 * g.r₀) * M := mul_le_mul (mul_le_mul hψ hrc (abs_nonneg _) zero_le_one) (hM _)
          (norm_nonneg _)
          (by positivity)
      _ = 2 * g.r₀ * M := by ring
  have hv := vel_bounded_ring_vOfPsi_aux g (ReducedSystem.PsiSt g η T.xc T.pl.ψ t) y hrpos
  have hinv : (g.rad y)⁻¹ ≤ 4 / g.r₀ := by
    rw [inv_eq_one_div, div_le_div_iff₀ hrpos hr0]; linarith
  calc ‖ReducedSystem.vSt g η T.xc T.pl.ψ t y‖ ≤
        (g.rad y)⁻¹ * (2 * ‖fderiv ℝ (ReducedSystem.PsiSt g η T.xc T.pl.ψ t) y‖) := hv
    _ ≤ 4 / g.r₀ * (2 * (2 * g.r₀ * M)) :=
        mul_le_mul hinv (by linarith) (by positivity) (by positivity)

/-- The designed base velocity is at most `C0 · 2.76 σ_flat 0 / N0`. -/
private theorem vel_bounded_ring_base_aux (NStar Cr Cg : ℝ → ℝ)
    {pde : Tower.PDEIface g κc Pr} (K : (R2 → ℝ) → (R2 → R2))
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T)
    (hpde : ∀ m s, pde.stagePDE T Cr m s → T.StagePDEAtRing Cr m s)
    (hsf : SolutionConstruction.StaircaseFacts T.pl) :
    ∃ C0 : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar, ∀ y, ‖Designed.vL T 0 t y‖ ≤
      C0 * (2.76 * T.pl.sigmaFlat 0 / T.pl.base.N0) := by
  have hr0 := g.r₀_pos
  have hRle := g.R₀_le
  have ht0 : (0 : ℝ) ∈ Ico (T.pl.t 0) (T.pl.t (0 + 1)) := by
    rw [hsf.t_zero]; exact ⟨le_rfl,
        by have := hsf.t_lt 0; have := hsf.t_strictMono (show 0 < 0 + 1 by omega);
            rw [hsf.t_zero] at this; exact this⟩
  obtain ⟨hA0pos, hN0pos, hAfl, -, -, -⟩ :=
    readout_two_points_ring_AkP_aux NStar Cr Cg K T hT hpde hsf 0 0 ht0
  have hκ : 0 < κc := hT.kpos
  set σ := Real.sqrt (κc * T.pl.base.A0)
  have hσeq : T.pl.sigmaFlat 0 = σ := by unfold Tower.TowerData.sigmaFlat; rw [hAfl]
  have hfs : ContDiff ℝ ∞ Pr.f := Pr.hf.smooth.smooth
  have hfd : Differentiable ℝ Pr.f := hfs.differentiable (by simp)
  obtain ⟨Mf, hMf⟩ := (Pr.hf.smooth.compact.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
      (hfs.continuous_fderiv (by simp))
  have hMf0 : 0 ≤ Mf := (norm_nonneg _).trans (hMf 0)
  have hf1 : ∀ z, |Pr.f z| ≤ 1 :=
    fun z ↦ abs_le.2 ⟨by linarith [(Pr.hf.range z).1], (Pr.hf.range z).2⟩
  have hℓ := b.ell0_pos
  have hℓle := b.ell0_le
  refine ⟨(2 / g.r₀ * (2 * (3.3 * g.r₀)) * (1 + Mf * b.ell0⁻¹ / T.pl.base.N0)) /
      2.76, fun t ht y ↦ ?_⟩
  have hrhs : (2 / g.r₀ * (2 * (3.3 * g.r₀)) * (1 + Mf * b.ell0⁻¹ / T.pl.base.N0)) / 2.76 *
      (2.76 * T.pl.sigmaFlat 0 / T.pl.base.N0) =
      2 / g.r₀ * (2 * (3.3 * σ * g.r₀ / T.pl.base.N0 ^ 2 * (T.pl.base.N0 + Mf * b.ell0⁻¹))) := by
    rw [hσeq]
    field_simp [hr0.ne', hN0pos.ne', hℓ.ne']
  rw [hrhs]
  have hrhs0 : 0 ≤ 2 / g.r₀ *
      (2 * (3.3 * σ * g.r₀ / T.pl.base.N0 ^ 2 * (T.pl.base.N0 + Mf * b.ell0⁻¹))) := by positivity
  obtain ⟨k, hk0⟩ := vel_bounded_ring_stage_aux (SolutionConstruction.staircaseOf T.pl hsf) t ht
  have hk : T.pl.t k ≤ t ∧ t < T.pl.t (k + 1) := hk0
  have hOm : |T.pl.Om0 t| ≤ 3.3 * σ := (hT.state (k + 1) (by omega)).1.abs_Om0_le t ⟨ht.1, hk.2.le⟩
  obtain ⟨-, hu, -⟩ := hT.base.layer0 t ht.1
  have htin : T.pl.tIn 0 ≤ t := by
    change T.pl.t (0 - 1) ≤ t
    rw [Nat.zero_sub, hsf.t_zero]; exact ht.1
  unfold Designed.vL
  rw [ite_eq_left htin, hu y]
  set ξ0 := T.pl.xiN 0 t with hξ0
  set cph := T.basePhaseOff t
  set A := T.pl.Om0 t / T.pl.base.N0 ^ 2 * g.r₀ with hA
  set X0 : R2 → ℝ := fun y ↦ inner ℝ ξ0 (y - T.xc t) + cph
  set F0 : R2 → ℝ := fun y ↦ Pr.f (b.ell0⁻¹ • y)
  set Ψ0 : R2 → ℝ := fun y ↦ A * Real.cos (T.pl.base.N0 * X0 y) * F0 y with hΨ0
  change ‖vOfPsi g Ψ0 y‖ ≤ _
  have hξ0n : ‖ξ0‖ = 1 := by
    rw [hξ0]
    show ‖T.pl.xiN 0 t‖ = 1
    unfold Tower.TowerData.xiN
    simp only [ite_true]
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [frameE2, Real.norm_eq_abs, sq_abs]
    simp [e, Real.sin_sq_add_cos_sq]
  by_cases hys : b.ell0 ≤ ‖y‖
  · have hF0z : F0 =ᶠ[𝓝 y] 0 := by
      have hnot : b.ell0⁻¹ • y ∉ tsupport Pr.f := by
        intro hmem
        have := Pr.hf.smooth.support_subset hmem
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.2 hℓ)] at this
        rw [inv_mul_lt_iff₀ hℓ, mul_one] at this
        linarith
      have h0 : Pr.f =ᶠ[𝓝 (b.ell0⁻¹ • y)] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hcont : Continuous (fun z : R2 ↦ b.ell0⁻¹ • z) := continuous_const_smul _
      exact (hcont.continuousAt.eventually h0).mono fun z hz ↦ hz
    have hΨz : Ψ0 =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [hF0z] with z hz
      simp only [hΨ0, hz, Pi.zero_apply, mul_zero]
    have hv0 : vOfPsi g Ψ0 y = 0 := by
      change -((Ring3D.rr g.r₀ y)⁻¹) • perpGrad Ψ0 y = 0
      unfold perpGrad pd
      rw [hΨz.fderiv_eq, fderiv_fun_const]
      simp
    rw [hv0, norm_zero]; exact hrhs0
  push Not at hys
  have hy1 : |y 1| ≤ ‖y‖ := abs_apply_le_norm y 1
  have hrad : g.r₀ / 2 ≤ g.rad y := by
    change g.r₀ / 2 ≤ g.r₀ + y 1
    linarith [(abs_le.mp hy1).1]
  have hrpos : 0 < g.rad y := by linarith
  have hX0d : HasFDerivAt X0 (innerSL ℝ ξ0) y := by
    have h1 : HasFDerivAt (fun z : R2 ↦ z - T.xc t) (ContinuousLinearMap.id ℝ R2) y :=
      (hasFDerivAt_id y).sub_const (T.xc t)
    have h2 := ((innerSL ℝ ξ0).hasFDerivAt).comp y h1
    have h3 := h2.add_const cph
    simp only [ContinuousLinearMap.comp_id] at h3
    exact h3
  have hcosd : HasFDerivAt (fun z ↦ Real.cos (T.pl.base.N0 * X0 z))
      ((-Real.sin (T.pl.base.N0 * X0 y) * T.pl.base.N0) • innerSL ℝ ξ0) y := by
    have h1 : HasFDerivAt (fun z ↦ T.pl.base.N0 * X0 z) (T.pl.base.N0 • innerSL ℝ ξ0) y :=
      hX0d.const_mul _
    have h2 := (Real.hasDerivAt_cos (T.pl.base.N0 * X0 y)).comp_hasFDerivAt y h1
    rw [smul_smul] at h2
    exact h2
  have hF0d :
      HasFDerivAt F0 ((fderiv ℝ Pr.f (b.ell0⁻¹ • y)).comp
        (b.ell0⁻¹ • ContinuousLinearMap.id ℝ R2)) y := by
    have h1 : HasFDerivAt (fun z : R2 ↦ b.ell0⁻¹ • z) (b.ell0⁻¹ • ContinuousLinearMap.id ℝ R2) y :=
      (b.ell0⁻¹ • ContinuousLinearMap.id ℝ R2).hasFDerivAt
    exact ((hfd _).hasFDerivAt).comp y h1
  have hΨd := (hcosd.mul hF0d).const_mul A
  have hΨfd : fderiv ℝ Ψ0 y = A • (Real.cos (T.pl.base.N0 * X0 y) •
      (fderiv ℝ Pr.f (b.ell0⁻¹ • y)).comp (b.ell0⁻¹ • ContinuousLinearMap.id ℝ R2) +
      F0 y • ((-Real.sin (T.pl.base.N0 * X0 y) * T.pl.base.N0) • innerSL ℝ ξ0)) := by
    have : Ψ0 = fun z ↦ A * (Real.cos (T.pl.base.N0 * X0 z) * F0 z) := by
      funext z; simp only [hΨ0]; ring
    rw [this]
    exact hΨd.fderiv
  have hinn : ‖innerSL ℝ ξ0‖ = 1 := by rw [innerSL_apply_norm, hξ0n]
  have hgrad : ‖fderiv ℝ Ψ0 y‖ ≤ |A| * (T.pl.base.N0 + Mf * b.ell0⁻¹) := by
    rw [hΨfd, norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖Real.cos (T.pl.base.N0 * X0 y) • (fderiv ℝ Pr.f (b.ell0⁻¹ • y)).comp
        (b.ell0⁻¹ • ContinuousLinearMap.id ℝ R2)‖
        ≤ Mf * b.ell0⁻¹ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |Real.cos (T.pl.base.N0 * X0 y)| * ‖(fderiv ℝ Pr.f (b.ell0⁻¹ • y)).comp
            (b.ell0⁻¹ • ContinuousLinearMap.id ℝ R2)‖
          ≤ 1 * (Mf * b.ell0⁻¹) := by
            refine mul_le_mul (Real.abs_cos_le_one _) ?_ (norm_nonneg _) zero_le_one
            refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hℓ)]
            have hid := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := R2)
            calc ‖fderiv ℝ Pr.f (b.ell0⁻¹ • y)‖ * (b.ell0⁻¹ * ‖ContinuousLinearMap.id ℝ R2‖)
                ≤ Mf * (b.ell0⁻¹ * 1) :=
                  mul_le_mul (hMf _) (mul_le_mul_of_nonneg_left hid (inv_pos.2 hℓ).le)
                    (by positivity) hMf0
              _ = Mf * b.ell0⁻¹ := by ring
        _ = Mf * b.ell0⁻¹ := one_mul _
    have h2 : ‖F0 y • ((-Real.sin (T.pl.base.N0 * X0 y) * T.pl.base.N0) • innerSL ℝ ξ0)‖ ≤
        T.pl.base.N0 := by
      rw [norm_smul, norm_smul, hinn, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_pos hN0pos]
      have := hf1 (b.ell0⁻¹ • y)
      have hs := Real.abs_sin_le_one (T.pl.base.N0 * X0 y)
      calc |F0 y| * (|Real.sin (T.pl.base.N0 * X0 y)| * T.pl.base.N0) ≤ 1 * (1 * T.pl.base.N0) :=
            mul_le_mul this (mul_le_mul_of_nonneg_right hs hN0pos.le) (by positivity) zero_le_one
        _ = T.pl.base.N0 := by ring
    linarith
  have hAle : |A| ≤ 3.3 * σ * g.r₀ / T.pl.base.N0 ^ 2 := by
    rw [hA, abs_mul, abs_div, abs_of_pos hr0, abs_of_pos (by positivity : 0 < T.pl.base.N0 ^ 2)]
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hOm (by positivity)) hr0.le
  have hv := vel_bounded_ring_vOfPsi_aux g Ψ0 y hrpos
  have hinv : (g.rad y)⁻¹ ≤ 2 / g.r₀ := by
    rw [inv_eq_one_div, div_le_div_iff₀ hrpos hr0]; linarith
  calc ‖vOfPsi g Ψ0 y‖ ≤ (g.rad y)⁻¹ * (2 * ‖fderiv ℝ Ψ0 y‖) := hv
    _ ≤ 2 / g.r₀ * (2 * (3.3 * σ * g.r₀ / T.pl.base.N0 ^ 2 * (T.pl.base.N0 + Mf * b.ell0⁻¹))) := by
        refine mul_le_mul hinv ?_ (by positivity) (by positivity)
        have := hgrad.trans (mul_le_mul_of_nonneg_right hAle (by positivity))
        linarith

/-- The designed velocity is bounded on the half-plane, with the layer bounds `N_m^(-1+2β)` and
their summability. -/
theorem vel_bounded_ring (NStar Cr Cg : ℝ → ℝ) (Kexp : ℕ)
    (hNdom : ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (hNsh : ∀ β : ℝ, 0 < β → NthrShRing g K hK Pr Cr χ₀ hχ β ≤ NStar β)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T) :
    (∃ Cst : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar, ∀ y, ‖T.vSt t y‖ ≤ Cst) ∧
    (∃ C0 : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar, ∀ y, ‖Designed.vL T 0 t y‖ ≤
      C0 * (2.76 * T.pl.sigmaFlat 0 / T.pl.base.N0)) ∧
    (∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, ∀ y ∈ g.halfPlane,
      ‖Designed.vL T m t y‖ ≤ T.pl.N m ^ (-1 + 2 * (T.pl.P m).β)) ∧
    Summable (fun m ↦ T.pl.N (m + 1) ^ (-1 + 2 * (T.pl.P (m + 1)).β)) ∧
    (∃ M : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar, ∀ y ∈ g.halfPlane, ‖Designed.vel T t y‖ ≤ M) := by
  have hsf := staircase_facts_ring NStar Cr Cg T hT
  have hpde : ∀ m s, (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T Cr m s →
      T.StagePDEAtRing Cr m s :=
    fun m s h ↦ h
  have hsz : ∀ m s, (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T Cr m s →
      T.StageSizesAtRing K hK χ₀ hχ Cr m s :=
    fun m s h ↦ h
  have h3 := fun m hm t ht y hy ↦
    vel_bounded_ring_layer_aux NStar Cr Cg Kexp hNdom K hK χ₀ hχ hNsh hCg T hT hpde hsz
      hsf m hm t ht y hy
  have h4 := vel_bounded_ring_sum_aux NStar Cr Cg Kexp hNdom hCg T hT
  obtain ⟨Cst, hCst⟩ := vel_bounded_ring_steer_aux NStar Cr Cg K hK χ₀ hχ η thr4 Kc hKc
      hNring hCg T hT hsf
  obtain ⟨C0, hC0⟩ := vel_bounded_ring_base_aux NStar Cr Cg K T hT hpde hsf
  refine ⟨⟨Cst, hCst⟩, ⟨C0, hC0⟩, h3, h4, ?_⟩
  set S := ∑' m, T.pl.N (m + 1) ^ (-1 + 2 * (T.pl.P (m + 1)).β)
  refine ⟨Cst + |C0 * (2.76 * T.pl.sigmaFlat 0 / T.pl.base.N0)| + S, fun t ht y hy ↦ ?_⟩
  obtain ⟨k, hk0⟩ := vel_bounded_ring_stage_aux (SolutionConstruction.staircaseOf T.pl hsf) t ht
  have hk : T.pl.t k ≤ t ∧ t < T.pl.t (k + 1) := hk0
  have hmono : Monotone T.pl.t := hsf.t_strictMono.monotone
  have hnot : ∀ m, k + 2 ≤ m → ¬ T.pl.tIn m ≤ t := fun m hm ↦
    not_le.2 (lt_of_lt_of_le hk.2 (hmono (show k + 1 ≤ m - 1 by omega)))
  have hzero : ∀ m ∉ Finset.range (k + 2), Designed.vL T m t y = 0 := by
    intro m hm
    unfold Designed.vL
    rw [ite_eq_right (hnot m (by have := Finset.mem_range.not.1 hm; omega))]
  have hsum : Designed.vel T t y = T.vSt t y + ∑ m ∈ Finset.range (k + 2), Designed.vL T m t y := by
    unfold Designed.vel
    rw [tsum_eq_sum (s := Finset.range (k + 2)) hzero]
  rw [hsum]
  have hterm0 : ∀ m : ℕ, 0 ≤ T.pl.N (m + 1) ^ (-1 + 2 * (T.pl.P (m + 1)).β) := by
    intro m
    have hN : T.pl.N (m + 1) = (T.pl.P (m + 1)).N := by
      unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
    rw [hN]; exact Real.rpow_nonneg (Real.exp_pos _).le _
  have hlayers : ‖∑ m ∈ Finset.range (k + 2), Designed.vL T m t y‖ ≤
      |C0 * (2.76 * T.pl.sigmaFlat 0 / T.pl.base.N0)| + S := by
    rw [Finset.sum_range_succ']
    refine (norm_add_le _ _).trans ?_
    have h0 : ‖Designed.vL T 0 t y‖ ≤ |C0 * (2.76 * T.pl.sigmaFlat 0 / T.pl.base.N0)| :=
      (hC0 t ht y).trans (le_abs_self _)
    have h1 : ‖∑ m ∈ Finset.range (k + 1), Designed.vL T (m + 1) t y‖ ≤ S := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ m ∈ Finset.range (k + 1), ‖Designed.vL T (m + 1) t y‖
          ≤ ∑ m ∈ Finset.range (k + 1), T.pl.N (m + 1) ^ (-1 + 2 * (T.pl.P (m + 1)).β) :=
            Finset.sum_le_sum fun m _ ↦ h3 (m + 1) (by omega) t ht y hy
        _ ≤ S := Summable.sum_le_tsum (Finset.range (k + 1)) (fun m _ ↦ hterm0 m) h4
    linarith
  calc ‖T.vSt t y + ∑ m ∈ Finset.range (k + 2), Designed.vL T m t y‖
      ≤ ‖T.vSt t y‖ + ‖∑ m ∈ Finset.range (k + 2), Designed.vL T m t y‖ := norm_add_le _ _
    _ ≤ Cst + (|C0 * (2.76 * T.pl.sigmaFlat 0 / T.pl.base.N0)| + S) :=
      add_le_add (hCst t ht y) hlayers
    _ = _ := by ring

/-- The node moves with the velocity `Vlt` at the relative node position. -/
private theorem nodeSpeed_le_ring_s_asm_6_aux_deriv (T : Tower.TowerData g κc Pr) {k : ℕ} {τ : ℝ}
    (hNK : T.NodeKinematics k τ)
    (m : ℕ) (hm : m ≤ k + 1) (t : ℝ) (ht0 : 0 ≤ t) (htin : T.pl.tIn m ≤ t) (hlt : t < τ) :
    iteratedDerivWithin 1 (T.node m) (Ici (T.pl.tIn m)) t = T.Vlt m t (T.nodeRel m t) := by
  rw [iteratedDerivWithin_one]
  have h := hNK.nodes m hm t ⟨htin, hlt.le⟩ ht0
  have hmem : Icc (T.pl.tIn m) τ ∈ 𝓝[Ici (T.pl.tIn m)] t := by
    rw [← Ici_inter_Iic]
    exact inter_mem_nhdsWithin _ (Iic_mem_nhds hlt)
  exact (h.mono_of_mem_nhdsWithin hmem).derivWithin (uniqueDiffOn_Ici _ t htin)

/-- The steering velocity is at most `1` near the centre. -/
private theorem nodeSpeed_le_ring_s_asm_6_aux_steer (g : RingGeom) (η : ℝ → ℝ)
    (hη : ReducedSystem.SteerCutoff η)
    (xc : ℝ → R2) (ψ : ℝ → ℝ)
    (t : ℝ) (hxc : ‖xc t‖ ≤ g.r₀ / 64) (hψ : |deriv ψ t| ≤ 1) (x : R2) (hx : ‖x‖ ≤ 1 / 4)
    (hxR : ‖x‖ ≤ g.R₀ / 2) :
    ‖ReducedSystem.vSt g η xc ψ t (xc t + x)‖ ≤ 1 := by
  have hr4 := g.four_le_r₀
  obtain ⟨hcore, -, -, -⟩ := ReducedSystem.vSt_eq_rotation_near_node g η hη xc ψ t (by linarith)
  rw [hcore x hxR, norm_smul, Real.norm_eq_abs]
  have hx1 : |x 1| ≤ ‖x‖ := abs_apply_le_norm x 1
  have hx0 : |x 0| ≤ ‖x‖ := abs_apply_le_norm x 0
  have hc1 : |(xc t) 1| ≤ ‖xc t‖ := abs_apply_le_norm (xc t) 1
  have hrc : g.r₀ - g.r₀ / 64 ≤ g.rc xc t := by
    change _ ≤ g.r₀ + (xc t) 1; linarith [(abs_le.mp hc1).1]
  have hrcpos : 0 < g.rc xc t := by linarith
  have hden : g.rc xc t / 2 ≤ g.rc xc t + x 1 := by linarith [(abs_le.mp hx1).1]
  have hdenpos : 0 < g.rc xc t + x 1 := by linarith
  have hratio : |g.rc xc t / (g.rc xc t + x 1)| ≤ 2 := by
    rw [abs_of_pos (div_pos hrcpos hdenpos), div_le_iff₀ hdenpos]; linarith
  have hJ : ‖Frame.rotJ x‖ ≤ 2 * ‖x‖ := by
    refine (norm_le_abs_add_abs _).trans ?_
    have e0 : (Frame.rotJ x) 0 = -(x 1) := by simp [Frame.rotJ]
    have e1 : (Frame.rotJ x) 1 = x 0 := by simp [Frame.rotJ]
    rw [e0, e1, abs_neg]; linarith
  calc |deriv ψ t * (g.rc xc t / (g.rc xc t + x 1))| * ‖Frame.rotJ x‖
      = |deriv ψ t| * |g.rc xc t / (g.rc xc t + x 1)| * ‖Frame.rotJ x‖ := by rw [abs_mul]
    _ ≤ 1 * 2 * (2 * (1 / 4)) := by
        refine mul_le_mul (mul_le_mul hψ hratio (abs_nonneg _) zero_le_one) (hJ.trans (by linarith))
            (norm_nonneg _)
          (by norm_num)
    _ = 1 := by norm_num

/-- `∑_(1 ≤ i < m) N_i^(-1+2β_i) ≤ 1` when `log N_1 ≥ 100` and the logarithms at least double. -/
private theorem nodeSpeed_le_ring_s_asm_6_aux_layerSum (N : ℕ → ℝ) (β : ℕ → ℝ)
    (hβ : ∀ i, 1 ≤ i → β i ≤ 1 / 80)
    (hlog : 100 ≤ Real.log (N 1)) (hone : ∀ i, 1 ≤ N i)
    (hdbl : ∀ i, 1 ≤ i → 2 * Real.log (N i) ≤ Real.log (N (i + 1))) (m : ℕ) :
    ∑ i ∈ Finset.Ico 1 m, N i ^ (-1 + 2 * β i) ≤ 1 := by
  have hlin : ∀ i : ℕ, 100 * ((i : ℝ) + 1) ≤ Real.log (N (i + 1)) := by
    intro i
    induction i with
    | zero => simpa using hlog
    | succ n ih =>
      have h := hdbl (n + 1) (by omega)
      push_cast at ih ⊢
      linarith
  set r : ℝ := Real.exp (-1) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hrhalf : r ≤ 1 / 2 := by
    rw [hr, Real.exp_neg]
    have := Real.exp_one_gt_d9
    rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hr1 : r < 1 := by linarith
  have hterm : ∀ i : ℕ, N (i + 1) ^ (-1 + 2 * β (i + 1)) ≤ r ^ (i + 1) := by
    intro i
    have hN : 0 < N (i + 1) := by linarith [hone (i + 1)]
    have hl := hlin i
    have hb := hβ (i + 1) (by omega)
    rw [Real.rpow_def_of_pos hN, hr, ← Real.exp_nat_mul, Real.exp_le_exp]
    push_cast
    nlinarith
  have hgeo : HasSum (fun i : ℕ ↦ r ^ i) (1 - r)⁻¹ := hasSum_geometric_of_lt_one hr0 hr1
  have hgeo' : HasSum (fun i : ℕ ↦ r ^ (i + 1)) (r * (1 - r)⁻¹) := by
    have := hgeo.mul_left r
    simpa [pow_succ, mul_comm] using this
  have hsum : ∑ i ∈ Finset.range (m - 1), r ^ (i + 1) ≤ r * (1 - r)⁻¹ :=
    sum_le_hasSum _ (fun i _ ↦ pow_nonneg hr0 _) hgeo'
  have hfin : r * (1 - r)⁻¹ ≤ 1 := by cega
  rw [Finset.sum_Ico_eq_sum_range]
  calc ∑ k ∈ Finset.range (m - 1), N (1 + k) ^ (-1 + 2 * β (1 + k))
      ≤ ∑ k ∈ Finset.range (m - 1), r ^ (k + 1) :=
        Finset.sum_le_sum fun k _ ↦ by rw [Nat.add_comm 1 k]; exact hterm k
    _ ≤ r * (1 - r)⁻¹ := hsum
    _ ≤ 1 := hfin

/-- The velocity of the base stream function `A cos(N0 (⟨ξ, z - c⟩ + cs)) f(z/ℓ0)` is at most
`r⁻¹ 2 |A| N0` on the disc of radius `ℓ0/2`. -/
private theorem nodeSpeed_le_ring_s_pot_0_aux_base_at (g : RingGeom) (f : R2 → ℝ)
    (hf : Analysis.IsSeedProfile f)
    (ℓ0 : ℝ) (hℓ : 0 < ℓ0) (A N0 cs : ℝ) (ξ c : R2) (hξ : ‖ξ‖ = 1) (hN0 : 0 < N0)
    (y : R2) (hy : ‖y‖ ≤ ℓ0 / 2) (hr : 0 < g.rad y) :
    ‖vOfPsi g (fun z ↦ A * Real.cos (N0 * (inner ℝ ξ (z - c) + cs)) * f (ℓ0⁻¹ • z)) y‖ ≤
      (g.rad y)⁻¹ * (2 * (|A| * N0)) := by
  set X0 : R2 → ℝ := fun z ↦ inner ℝ ξ (z - c) + cs
  set F0 : R2 → ℝ := fun z ↦ f (ℓ0⁻¹ • z)
  set Ψ0 : R2 → ℝ := fun z ↦ A * Real.cos (N0 * X0 z) * F0 z with hΨ0
  change ‖vOfPsi g Ψ0 y‖ ≤ _
  have hfs : ContDiff ℝ ∞ f := hf.smooth.smooth
  have hfd : Differentiable ℝ f := hfs.differentiable (by simp)
  have hF0y : F0 y = 1 := by
    refine hf.eq_one _ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hℓ)]
    calc ℓ0⁻¹ * ‖y‖ ≤ ℓ0⁻¹ * (ℓ0 / 2) := mul_le_mul_of_nonneg_left hy (inv_pos.2 hℓ).le
      _ = 1 / 2 := by field_simp
  have hmax : IsLocalMax F0 y := Filter.Eventually.of_forall fun z ↦ by
    rw [hF0y]; exact (hf.range _).2
  have hF0d' :
      HasFDerivAt F0 ((fderiv ℝ f (ℓ0⁻¹ • y)).comp (ℓ0⁻¹ • ContinuousLinearMap.id ℝ R2)) y := by
    have h1 : HasFDerivAt (fun z : R2 ↦ ℓ0⁻¹ • z) (ℓ0⁻¹ • ContinuousLinearMap.id ℝ R2) y :=
      (ℓ0⁻¹ • ContinuousLinearMap.id ℝ R2).hasFDerivAt
    exact ((hfd _).hasFDerivAt).comp y h1
  have hzero := hmax.hasFDerivAt_eq_zero hF0d'
  have hF0d : HasFDerivAt F0 (0 : R2 →L[ℝ] ℝ) y := hzero ▸ hF0d'
  have hX0d : HasFDerivAt X0 (innerSL ℝ ξ) y := by
    have h1 : HasFDerivAt (fun z : R2 ↦ z - c) (ContinuousLinearMap.id ℝ R2) y :=
      (hasFDerivAt_id y).sub_const c
    have h2 := ((innerSL ℝ ξ).hasFDerivAt).comp y h1
    have h3 := h2.add_const cs
    simp only [ContinuousLinearMap.comp_id] at h3
    exact h3
  have hcosd : HasFDerivAt (fun z ↦ Real.cos (N0 * X0 z))
      ((-Real.sin (N0 * X0 y) * N0) • innerSL ℝ ξ) y := by
    have h1 : HasFDerivAt (fun z ↦ N0 * X0 z) (N0 • innerSL ℝ ξ) y := hX0d.const_mul _
    have h2 := (Real.hasDerivAt_cos (N0 * X0 y)).comp_hasFDerivAt y h1
    rw [smul_smul] at h2
    exact h2
  have hΨd := (hcosd.mul hF0d).const_mul A
  have hΨfd : fderiv ℝ Ψ0 y = A • (Real.cos (N0 * X0 y) • (0 : R2 →L[ℝ] ℝ) +
      F0 y • ((-Real.sin (N0 * X0 y) * N0) • innerSL ℝ ξ)) := by
    have : Ψ0 = fun z ↦ A * (Real.cos (N0 * X0 z) * F0 z) := by funext z; simp only [hΨ0]; ring
    rw [this]
    exact hΨd.fderiv
  have hinn : ‖innerSL ℝ ξ‖ = 1 := by rw [innerSL_apply_norm, hξ]
  have hgrad : ‖fderiv ℝ Ψ0 y‖ ≤ |A| * N0 := by
    rw [hΨfd, smul_zero, zero_add, hF0y, one_smul, norm_smul, norm_smul, hinn, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_neg, abs_of_pos hN0]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |Real.sin (N0 * X0 y)| * N0 ≤
          1 * N0 := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) hN0.le
      _ = N0 := one_mul _
  calc ‖vOfPsi g Ψ0 y‖ ≤ (g.rad y)⁻¹ *
        (2 * ‖fderiv ℝ Ψ0 y‖) := vel_bounded_ring_vOfPsi_aux g Ψ0 y hr
    _ ≤ (g.rad y)⁻¹ * (2 * (|A| * N0)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgrad (by norm_num))
          (inv_nonneg.2 hr.le)

/-- The node of layer `m` moves at speed at most `N_(m-1)`. -/
theorem nodeSpeed_le_ring (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (hNsh : ∀ β : ℝ, 0 < β → NthrShRing g K hK Pr Cr χ₀ hχ β ≤ NStar β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) :
    ∀ t ∈ Ico 0 T.pl.Tstar, ∀ m : ℕ, 1 ≤ m → T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin 1 (T.node m) (Ici (T.pl.tIn m)) t‖ ≤ T.pl.N (m - 1) := by
  intro t ht m hm htin
  obtain ⟨Kexp, hNdom⟩ := hΘ.ndom
  have hCg := hΘ.cg
  have hsf := staircase_facts_ring NStar Cr Cg T hT
  have hpde : ∀ m s, (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T Cr m s →
      T.StagePDEAtRing Cr m s :=
    fun m s h ↦ h
  have hsz : ∀ m s, (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T Cr m s →
      T.StageSizesAtRing K hK χ₀ hχ Cr m s :=
    fun m s h ↦ h
  obtain ⟨h100, hdbl, hone, _, hsq, hNmono⟩ := junkRatio_eventually_ring_aux_ladder NStar Cr Cg T hT
  have hsm : StrictMono T.pl.t := hsf.t_strictMono
  have hmono : Monotone T.pl.t := hsm.monotone
  have hr0 := g.r₀_pos
  have hR0 := g.R₀_pos
  have hRle := g.R₀_le
  have hℓ := b.ell0_pos
  have hℓle := b.ell0_le
  obtain ⟨n, hnI, hnlt⟩ := layerRes_frame_stage_aux NStar Cr Cg T hT t ht
  have hmn : m ≤ n + 1 := by
    by_contra h
    have h' : T.pl.t (n + 1) ≤ T.pl.tIn m := hmono (show n + 1 ≤ m - 1 by omega)
    linarith
  have hrunfacts : T.NodeKinematics n (T.pl.t (n + 1)) ∧ ReducedSystem.SteerCutoff η ∧
      T.vSt t = ReducedSystem.vSt g η T.xc T.pl.ψ t := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      obtain ⟨_, hrun0⟩ := hT.run0
      exact ⟨hrun0.nodeKin, hrun0.steering.1, (hrun0.steering.2 t ⟨ht.1, hnlt.le⟩).1⟩
    · obtain ⟨_, hrun⟩ := hT.run n hpos
      exact ⟨hrun.nodeKin, hrun.steering.1, (hrun.steering.2 t ⟨ht.1, hnlt.le⟩).1⟩
  obtain ⟨hNK, hη, hsteer⟩ := hrunfacts
  rw [nodeSpeed_le_ring_s_asm_6_aux_deriv T hNK m hmn t ht.1 htin hnlt]
  have hβm := (T.pl.P m).β_pos
  have hβm' := (T.pl.P m).β_le
  have hNm : T.pl.N m = (T.pl.P m).N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
  have hNmpos : 0 < T.pl.N m := by linarith [hone m]
  have hN1pos : 0 < T.pl.N 1 := by linarith [hone 1]
  have hN1m : T.pl.N 1 ≤ T.pl.N m := hNmono 1 m hm
  have hlogm : 100 ≤ Real.log (T.pl.N m) := h100.trans (Real.log_le_log hN1pos hN1m)
  have hNm_big : (101 : ℝ) ≤ T.pl.N m := by
    have := Real.add_one_le_exp (Real.log (T.pl.N m))
    rw [Real.exp_log hNmpos] at this; linarith
  set x : R2 := T.nodeRel m t with hxdef
  have holder := hT.older (n + 1) (by omega) (T.pl.t (n + 1 + 1))
      ⟨hmono (by omega), le_rfl⟩ m hm hmn
  have hdist : ‖x‖ ≤ T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cg m :=
    holder.1.Lnode.dist t ⟨htin, hnlt.le.trans (hmono (by omega))⟩
  have hthr : SolutionConstruction.NthrReg Pr Cg (T.pl.P m).β ≤ T.pl.N m :=
    (hΘ.nreg _ hβm).trans (hT.thresholds m hm)
  have hG : T.gaugeL Cg m ≤ T.pl.N m ^ ((T.pl.P m).β / 4) := by
    have h2 := (SolutionConstruction.nthrReg_spec Pr Cg (T.pl.P m).β (T.pl.N m) hβm hthr).2
    change (T.pl.P m).gauge (Cg (T.pl.P m).β) ≤ _
    unfold Layer.LayerParams.gauge
    rw [← hNm]; exact h2
  have hxs : ‖x‖ ≤ T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β) := by
    calc ‖x‖ ≤ _ := hdist
      _ ≤ T.pl.N m ^ (-2 + 2 * T.betaL m) * T.pl.N m ^ ((T.pl.P m).β / 4) :=
          mul_le_mul_of_nonneg_left hG (Real.rpow_nonneg hNmpos.le _)
      _ = T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β) := by
          change T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * _ = _
          rw [← Real.rpow_add hNmpos]; congr 1; ring
  have hxinv : ‖x‖ ≤ (T.pl.N m)⁻¹ := hxs.trans (by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le (hone m) (by linarith))
  have hx14 : ‖x‖ ≤ 1 / 4 := hxinv.trans (by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hG1 : 1 ≤ T.gaugeL Cg 1 := by
    change 1 ≤ (T.pl.P 1).gauge _
    unfold Layer.LayerParams.gauge
    have hN1eq : T.pl.N 1 = (T.pl.P 1).N := by
      unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
    rw [← hN1eq]
    exact Real.one_le_rpow (by linarith [h100]) (hCg _ (T.pl.P 1).β_pos).le
  have hxℓ : ‖x‖ ≤ b.ell0 / 4 := by
    rcases eq_or_lt_of_le hm with h1 | h2
    · subst h1; exact hdist.trans hΘ.core0
    · have hN2 : T.pl.N 1 ^ 2 ≤ T.pl.N m := (hsq 1).trans (hNmono 2 m h2)
      calc ‖x‖ ≤ (T.pl.N m)⁻¹ := hxinv
        _ ≤ (T.pl.N 1 ^ 2)⁻¹ := by
            rw [inv_eq_one_div, inv_eq_one_div]; exact one_div_le_one_div_of_le (by positivity) hN2
        _ = T.pl.N 1 ^ (-2 : ℝ) := by norm_num
        _ ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) :=
            Real.rpow_le_rpow_of_exponent_le (hone 1) (by
              have := (T.pl.P 1).β_pos; change (-2 : ℝ) ≤ -2 + 2 * (T.pl.P 1).β; linarith)
        _ ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1 :=
            le_mul_of_one_le_right (Real.rpow_nonneg hN1pos.le _) hG1
        _ ≤ b.ell0 / 4 := hΘ.core0
  have hxc : ‖T.xc t‖ ≤ b.ell0 / 4 :=
    (fanBridge_E_rows_s_asm_6_aux_xcOK NStar Cr Cg K hK χ₀ hχ T hT hΘ t ht).1
  set y : R2 := T.node m t with hydef
  have hyx : y = T.xc t + x := by
    rw [hxdef]; change T.node m t = T.xc t + (T.node m t - T.xc t); abel
  have hy : ‖y‖ ≤ b.ell0 / 2 := by rw [hyx]; exact (norm_add_le _ _).trans (by linarith)
  have hy1 : |y 1| ≤ ‖y‖ := abs_apply_le_norm y 1
  have hrad : g.r₀ / 2 ≤ g.rad y := by
    change g.r₀ / 2 ≤ g.r₀ + y 1; linarith [(abs_le.mp hy1).1]
  have hrpos : 0 < g.rad y := by linarith
  have hyH : y ∈ g.halfPlane := by
    change -g.r₀ < y 1; linarith [(abs_le.mp hy1).1]
  have hψ := vel_bounded_ring_psidot_aux NStar Cr Cg T hT hsf t ht
  have hst : ‖T.vStS t x‖ ≤ 1 := by
    change ‖T.vSt t (T.xc t + x)‖ ≤ 1
    rw [hsteer]
    exact nodeSpeed_le_ring_s_asm_6_aux_steer g η hη T.xc T.pl.ψ t (by linarith) hψ x
        hx14 (by linarith)
  have hOm : |T.pl.Om0 t| ≤ 3.3 * Real.sqrt (κc * T.pl.base.A0) :=
    (hT.state (n + 1) (by omega)).1.abs_Om0_le t ⟨ht.1, hnlt.le⟩
  have hnormz : κc * T.pl.base.A0 = 1e5 := hT.base.normalisation
  have hN0ge : Real.sqrt (κc * T.pl.base.A0) / 2 ≤ T.pl.base.N0 := hT.base.N0_ge
  have hN0pos : 0 < T.pl.base.N0 := T.pl.base.N0_pos
  set σ0 : ℝ := Real.sqrt (κc * T.pl.base.A0) with hσ0
  have h316 : 316 ≤ σ0 := by
    rw [hσ0, hnormz, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hξ0n : ‖T.pl.xiN 0 t‖ = 1 := by
    unfold Tower.TowerData.xiN
    simp only [ite_true]
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [frameE2, Real.norm_eq_abs, sq_abs]
    simp [e, Real.sin_sq_add_cos_sq]
  obtain ⟨-, hu, -⟩ := hT.base.layer0 t ht.1
  have hux : T.pl.uL 0 t x = T.pl.uL 0 t (y - T.xc t) := by rw [hyx, add_sub_cancel_left]
  have hbase : ‖T.pl.uL 0 t x‖ ≤ 26.4 := by
    rw [hux, hu y]
    have hcell := nodeSpeed_le_ring_s_pot_0_aux_base_at g Pr.f Pr.hf b.ell0 hℓ
      (T.pl.Om0 t / T.pl.base.N0 ^ 2 * g.r₀) T.pl.base.N0 (T.basePhaseOff t) (T.pl.xiN 0 t) (T.xc t)
        hξ0n hN0pos y hy hrpos
    refine hcell.trans ?_
    have hinv : (g.rad y)⁻¹ ≤ 2 / g.r₀ := by
      rw [inv_eq_one_div, div_le_div_iff₀ hrpos hr0]; linarith
    have hA : |T.pl.Om0 t / T.pl.base.N0 ^ 2 * g.r₀| ≤ 3.3 * σ0 * g.r₀ / T.pl.base.N0 ^ 2 := by
      rw [abs_mul, abs_div, abs_of_pos hr0,
          abs_of_pos (by positivity : (0 : ℝ) < T.pl.base.N0 ^ 2), mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hOm (by positivity)) hr0.le
    have hσN : σ0 / T.pl.base.N0 ≤ 2 := by rw [div_le_iff₀ hN0pos]; linarith
    calc (g.rad y)⁻¹ * (2 * (|T.pl.Om0 t / T.pl.base.N0 ^ 2 * g.r₀| * T.pl.base.N0))
        ≤ (2 / g.r₀) * (2 * ((3.3 * σ0 * g.r₀ / T.pl.base.N0 ^ 2) * T.pl.base.N0)) :=
          mul_le_mul hinv (by gcongr) (by positivity) (by positivity)
      _ = 13.2 * (σ0 / T.pl.base.N0) := by field_simp; ring
      _ ≤ 13.2 * 2 := by gcongr
      _ = 26.4 := by norm_num
  have hlay : ∀ i ∈ Finset.Ico 1 m, ‖T.pl.uL i t x‖ ≤ T.pl.N i ^ (-1 + 2 * (T.pl.P i).β) := by
    intro i hi
    obtain ⟨hi1, him⟩ := Finset.mem_Ico.mp hi
    have htin_i : T.pl.tIn i ≤ t := le_trans (hmono (show i - 1 ≤ m - 1 by omega)) htin
    have hvL : Designed.vL T i t y = T.pl.uL i t x := by
      unfold Designed.vL; rw [ite_eq_left htin_i, hyx, add_sub_cancel_left]
    rw [← hvL]
    exact vel_bounded_ring_layer_aux NStar Cr Cg Kexp hNdom K hK χ₀ hχ hNsh hCg T hT hpde hsz hsf
        i hi1 t ht y hyH
  have hlaySum : ∑ i ∈ Finset.Ico 1 m, ‖T.pl.uL i t x‖ ≤ 1 :=
    (Finset.sum_le_sum hlay).trans
      (nodeSpeed_le_ring_s_asm_6_aux_layerSum T.pl.N (fun i ↦ (T.pl.P i).β)
        (fun i _ ↦ (T.pl.P i).β_le) h100 hone hdbl m)
  have hV : T.Vlt m t x = T.vStS t x + (T.pl.uL 0 t x + ∑ i ∈ Finset.Ico 1 m, T.pl.uL i t x) := by
    change T.vStS t x + ∑ i ∈ Finset.range m, T.pl.uL i t x = _
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm]
  have hNprev : T.pl.base.N0 ≤ T.pl.N (m - 1) := by
    rcases eq_or_lt_of_le hm with h1 | h2
    · subst h1; change T.pl.base.N0 ≤ T.pl.N 0; unfold Tower.TowerData.N; simp
    · calc T.pl.base.N0 ≤ Real.log (T.pl.N 1) := hT.basesmall.1
        _ ≤ T.pl.N 1 := (Real.log_le_sub_one_of_pos hN1pos).trans (by linarith)
        _ ≤ T.pl.N (m - 1) := hNmono 1 (m - 1) (by omega)
  rw [hV]
  calc ‖T.vStS t x + (T.pl.uL 0 t x + ∑ i ∈ Finset.Ico 1 m, T.pl.uL i t x)‖
      ≤ ‖T.vStS t x‖ + (‖T.pl.uL 0 t x‖ + ‖∑ i ∈ Finset.Ico 1 m, T.pl.uL i t x‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ 1 + (26.4 + 1) := add_le_add hst (add_le_add hbase ((norm_sum_le _ _).trans hlaySum))
    _ ≤ T.pl.base.N0 := by linarith
    _ ≤ T.pl.N (m - 1) := hNprev

/-- Admissible sources are closed under addition. -/
private theorem vel_eq_K_add_aux {r₀ : ℝ} {f₁ f₂ : R2 → ℝ} (h₁ : Ring3D.AdmSrc r₀ f₁)
    (h₂ : Ring3D.AdmSrc r₀ f₂) :
    Ring3D.AdmSrc r₀ (f₁ + f₂) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, ?_⟩
  refine (closure_mono (Function.support_add f₁ f₂)).trans ?_
  rw [closure_union]
  exact union_subset h₁.2.2 h₂.2.2

/-- A finite sum of admissible sources is admissible and `K` is additive on it. -/
private theorem vel_eq_K_sum_aux {r₀ : ℝ} (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts r₀ K)
    (F : ℕ → R2 → ℝ) (hF : ∀ m, Ring3D.AdmSrc r₀ (F m)) (s : Finset ℕ) :
    Ring3D.AdmSrc r₀ (∑ m ∈ s, F m) ∧ K (∑ m ∈ s, F m) = ∑ m ∈ s, K (F m) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using Layer.admSrc_zero r₀, ?_⟩
    have h := hK.linear 0 0 0 0 (Layer.admSrc_zero r₀)
        (Layer.admSrc_zero r₀)
    simp only [smul_zero, add_zero, zero_smul] at h
    simpa using h
  | insert a s ha ih =>
    obtain ⟨hadm, hK'⟩ := ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine ⟨vel_eq_K_add_aux (hF a) hadm, ?_⟩
    have h := hK.linear (F a) (∑ m ∈ s, F m) 1 1 (hF a) hadm
    simp only [one_smul] at h
    rw [h, hK']

/-- The designed velocity is `K` applied to the designed vorticity on the half-plane. -/
theorem vel_eq_K (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T)
    (hsupp : ∀ t ∈ Ico 0 T.pl.Tstar, (∀ m, Ring3D.AdmSrc g.r₀ (Designed.omL T m t)) ∧
      Ring3D.AdmSrc g.r₀ (T.omSt t)) :
    ∀ t ∈ Ico 0 T.pl.Tstar, ∀ x ∈ g.halfPlane, Designed.vel T t x = K (Designed.om T t) x := by
  classical
  intro t ht x hx
  obtain ⟨hbdd, _, -⟩ := Tstar_finite NStar Cr Cg T hT
  obtain ⟨hadm, hadmSt⟩ := hsupp t ht
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, t < T.pl.t k₀ := by
    have := ht.2
    unfold Tower.TowerData.Tstar at this
    exact (lt_ciSup_iff hbdd).1 this
  have hred : ∀ k, 1 ≤ k → T.StateRed Cg k := fun k hk ↦ (hT.state k hk).1
  have hmono : Monotone T.pl.t := (show StrictMono T.pl.t from fun a b hab ↦
    (hred (b + 1) (by omega)).t_mono (show a ≤ b + 1 by omega)
      (show b ≤ b + 1 by omega) hab).monotone
  have hout : ∀ m, m ∉ Finset.range (k₀ + 1) → ¬ T.pl.tIn m ≤ t := by
    intro m hm hle
    rw [Finset.mem_range, not_lt] at hm
    have : T.pl.t k₀ ≤ T.pl.tIn m := by
      unfold Tower.TowerData.tIn; exact hmono (by omega)
    linarith
  set s := Finset.range (k₀ + 1)
  have hvL : ∀ m ∉ s, Designed.vL T m t x = 0 := fun m hm ↦ by
    unfold Designed.vL; rw [ite_eq_right (hout m hm)]
  have homL : ∀ m ∉ s, Designed.omL T m t = 0 := fun m hm ↦ by
    funext y; unfold Designed.omL; rw [ite_eq_right (hout m hm)]; rfl
  have hom : Designed.om T t = T.omSt t + ∑ m ∈ s, Designed.omL T m t := by
    funext y
    unfold Designed.om
    rw [tsum_eq_sum (s := s) (fun m hm ↦ by rw [homL m hm]; rfl)]
    simp [Finset.sum_apply]
  have hvel : Designed.vel T t x = T.vSt t x + ∑ m ∈ s, Designed.vL T m t x := by
    unfold Designed.vel
    rw [tsum_eq_sum (s := s) (fun m hm ↦ hvL m hm)]
  obtain ⟨hadmS, hKS⟩ := vel_eq_K_sum_aux K hK (fun m ↦ Designed.omL T m t) hadm s
  have hlin := hK.linear (T.omSt t) (∑ m ∈ s, Designed.omL T m t) 1 1 hadmSt hadmS
  simp only [one_smul] at hlin
  rw [hvel, hom, hlin, hKS, Pi.add_apply, Finset.sum_apply]
  congr 1
  · exact hT.usesK.2 t ht x hx
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hin : T.pl.tIn m ≤ t
    · have e1 : Designed.omL T m t = fun y' ↦ T.pl.omL m t (y' - T.xc t) := by
        funext y'; unfold Designed.omL; rw [ite_eq_left hin]
      unfold Designed.vL
      rw [ite_eq_left hin, e1]
      exact hT.usesK.1 m t ht hin x hx
    · have e1 : Designed.omL T m t = 0 := by
        funext y'; unfold Designed.omL; rw [ite_eq_right hin]; rfl
      have hK0 := (vel_eq_K_sum_aux K hK (fun m ↦ Designed.omL T m t) hadm ∅).2
      simp only [Finset.sum_empty] at hK0
      unfold Designed.vL
      rw [ite_eq_right hin, e1, hK0]; rfl

end SolutionConstruction
end Ring
end EulerBlowup
