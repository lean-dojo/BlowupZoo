/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanOrderZero.Bounds
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanStepSlow.SlowBounds
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.ScheduleSizes
import EulerBlowup.SolutionConstruction.FanRing.BaseSmooth.Smoothness

public import EulerBlowup.SolutionConstruction.FanRing.Identity.ClosedForm

/-!
# Helpers for the slow step of the fan

Helpers for `fan_step_slow_ring`: the transverse component, the child coefficient and the amplitude
ratio are smooth on the closed manoeuvre interval (`fan_step_slow_ring_s_unq_4_aux_smooth_closed`),
with the derivative of the child coefficient in slow time
(`fan_step_slow_ring_s_unq_4_aux_C_hasderiv`). The slow-time derivatives of the dressing errors of
stage `k` have weighted bounds (`fan_step_slow_ring_s_unq_4_aux_core2`), and the stretching rate of
the parent is written through the site gradient errors and in slow time
(`fan_step_slow_ring_s_unq_4_aux_lam_lab`, `fan_step_slow_ring_s_unq_4_aux_lam_slow`). The fan
identity and the closed forms of the node gradient are in
`EulerBlowup.SolutionConstruction.FanRing.Identity.ClosedForm`.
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
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {K : (R2 → ℝ) → R2 → R2}
    {b : Tower.RingBaseParams g}

/-- The transverse component, the child coefficient and the amplitude ratio are smooth on a
subinterval. -/
theorem fan_step_slow_ring_s_unq_4_aux_pq_smooth (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (k : ℕ) (hk : 1 ≤ k) (a' b' : ℝ) (ha' : T.pl.t k < a') (hb' : b' < T.pl.t (k + 1))
    (hms : T.pl.manStart (k + 1) ≤ a') :
    ContDiffOn ℝ ∞ (fun t ↦ T.pl.psi0 (k + 1) * inner ℝ (T.pl.xiN (k + 1) t)
      (unitVec (T.pl.xiN k t))) (Icc a' b') ∧
    ContDiffOn ℝ ∞ (fun t ↦ inner ℝ (T.pl.xiN (k + 1) t) (perp (unitVec (T.pl.xiN k t))))
      (Icc a' b') ∧
    ContDiffOn ℝ ∞ (T.pl.childC k) (Icc a' b') ∧
    ContDiffOn ℝ ∞ (fun t ↦ T.pl.khat k t / T.pl.khat k (T.pl.manStart (k + 1))) (Icc a' b') := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hmonoT := hSF.t_strictMono.monotone
  have hk12 : T.pl.t (k + 1) < T.pl.t (k + 2) := by
    have h := (hT.state (k + 2) (by omega)).1.t_mono
    exact h (by simp) (by simp) (by omega)
  have hIk1 : T.pl.t (k + 1) ∈ T.pl.I (k + 1) := ⟨le_rfl, hk12.le⟩
  obtain ⟨hx1, -, -⟩ := fan_step_slow_ring_s_unq_4_aux_xiNfacts NStar Cr Cg K hK χ₀ hχ η T hT hΘ
      hcore (k + 1) (k + 1) (by omega) le_rfl _ hIk1
  obtain ⟨hx0, -, hne0⟩ := fan_step_slow_ring_s_unq_4_aux_xiNfacts NStar Cr Cg K hK χ₀ hχ η T hT hΘ
      hcore k (k + 1) hk (by omega) _ hIk1
  have hsub1 : Icc a' b' ⊆ Icc (T.pl.tIn (k + 1)) (T.pl.t (k + 1)) :=
    Icc_subset_Icc (show T.pl.t (k + 1 - 1) ≤ a' by rw [Nat.add_sub_cancel]; exact ha'.le) hb'.le
  have hsub0 : Icc a' b' ⊆ Icc (T.pl.tIn k) (T.pl.t (k + 1)) :=
    Icc_subset_Icc (show T.pl.t (k - 1) ≤ a' from (hmonoT (Nat.sub_le k 1)).trans ha'.le) hb'.le
  have hξ := hx1.mono hsub1
  have hη := hx0.mono hsub0
  have hηne : ∀ t ∈ Icc a' b', T.pl.xiN k t ≠ 0 := fun t ht ↦ hne0 t (hsub0 ht)
  have hu : ContDiffOn ℝ ∞ (fun t ↦ unitVec (T.pl.xiN k t)) (Icc a' b') := by
    have h := ((hη.norm ℝ hηne).inv fun t ht ↦ norm_ne_zero_iff.2 (hηne t ht)).smul hη
    refine h.congr fun t _ ↦ ?_
    change (1 / ‖T.pl.xiN k t‖) • T.pl.xiN k t = ‖T.pl.xiN k t‖⁻¹ • T.pl.xiN k t
    rw [one_div]
  have hup : ContDiffOn ℝ ∞ (fun t ↦ perp (unitVec (T.pl.xiN k t))) (Icc a' b') :=
    fan_order0_aux_perp_smooth.comp_contDiffOn hu
  have hp : ContDiffOn ℝ ∞ (fun t ↦
      T.pl.psi0 (k + 1) * inner ℝ (T.pl.xiN (k + 1) t) (unitVec (T.pl.xiN k t))) (Icc a' b') :=
    contDiffOn_const.mul (hξ.inner ℝ hu)
  have hq : ContDiffOn ℝ ∞ (fun t ↦ inner ℝ (T.pl.xiN (k + 1) t) (perp (unitVec (T.pl.xiN k t))))
      (Icc a' b') := hξ.inner ℝ hup
  have hqne : ∀ t ∈ Icc a' b', inner ℝ (T.pl.xiN (k + 1) t) (perp (unitVec (T.pl.xiN k t))) ≠
      0 := fun t ht ↦
    (fan_step_slow_ring_s_unq_4_aux_riccati NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore k hk
      a' b' ha' hb' hms t ht).1.ne
  refine ⟨hp, hq, ?_, ?_⟩
  · have hCfun : T.pl.childC k = fun s ↦
        -(T.pl.psi0 (k + 1) * inner ℝ (T.pl.xiN (k + 1) s) (unitVec (T.pl.xiN k s))) /
        inner ℝ (T.pl.xiN (k + 1) s) (perp (unitVec (T.pl.xiN k s))) :=
          funext (fan_step_slow_aux_alg_childC T.pl k)
    rw [hCfun]; exact hp.neg.div hq hqne
  · have hρfun : (fun s ↦ T.pl.khat k s / T.pl.khat k (T.pl.manStart (k + 1))) =
        fun s ↦ (-1 / T.pl.khat k (T.pl.manStart (k + 1))) * inner ℝ (T.pl.xiN (k + 1) s)
          (perp (unitVec (T.pl.xiN k s))) := by
      funext s; rw [fan_step_slow_aux_alg_khat T.pl k s]; ring
    rw [hρfun]; exact contDiffOn_const.mul hq

/-- The derivative of the child coefficient in slow time. -/
private theorem fan_step_slow_ring_s_unq_4_aux_C_hasderiv (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (k : ℕ) (hk : 1 ≤ k) (a' b' s : ℝ) (ha : T.pl.t k < a') (hb : b' < T.pl.t (k + 1))
    (hs : T.pl.ofSlow k s ∈ Icc a' b') :
    HasDerivWithinAt (T.pl.childC k) (T.pl.psi0 (k + 1) *
      (((-(inner ℝ (T.pl.xiN (k + 1) (T.pl.ofSlow k s))
        ((T.pl.Dlt (k + 1) (T.pl.ofSlow k s) + Mgrad T (k + 1) (T.pl.ofSlow k s))
          (T.pl.xiN k (T.pl.ofSlow k s)))) -
          inner ℝ ((T.pl.Dlt k (T.pl.ofSlow k s) + Mgrad T k (T.pl.ofSlow k s))
            (T.pl.xiN (k + 1) (T.pl.ofSlow k s))) (T.pl.xiN k (T.pl.ofSlow k s))) *
          inner ℝ (perp (T.pl.xiN (k + 1) (T.pl.ofSlow k s))) (T.pl.xiN k (T.pl.ofSlow k s)) -
        inner ℝ (T.pl.xiN (k + 1) (T.pl.ofSlow k s)) (T.pl.xiN k (T.pl.ofSlow k s)) *
          (inner ℝ (T.pl.xiN (k + 1) (T.pl.ofSlow k s))
            ((T.pl.Dlt (k + 1) (T.pl.ofSlow k s) + Mgrad T (k + 1) (T.pl.ofSlow k s))
              (perp (T.pl.xiN k (T.pl.ofSlow k s)))) -
            inner ℝ ((T.pl.Dlt k (T.pl.ofSlow k s) + Mgrad T k (T.pl.ofSlow k s))
              (perp (T.pl.xiN (k + 1) (T.pl.ofSlow k s)))) (T.pl.xiN k (T.pl.ofSlow k s)))) /
        inner ℝ (perp (T.pl.xiN (k + 1) (T.pl.ofSlow k s))) (T.pl.xiN k (T.pl.ofSlow k s)) ^ 2))
      (Icc a' b') (T.pl.ofSlow k s) := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hu : T.pl.ofSlow k s ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)) :=
    ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩
  have huT : T.pl.ofSlow k s < T.pl.Tstar := hu.2.trans (hSF.t_lt (k + 1))
  obtain ⟨hTT, -, -, -, -, -⟩ := fan_ident_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore k hk _ hu huT
  have h1 := (hTT (k + 1) (by omega) le_rfl).2
  have h0 := (hTT k hk (by omega)).2
  have hden : inner ℝ (perp (T.pl.xiN (k + 1) (T.pl.ofSlow k s)))
      (T.pl.xiN k (T.pl.ofSlow k s)) ≠ 0 :=
    ((hT.drive k _ ⟨hu.1.le, hu.2.le⟩).2.2.2.1).ne'
  have hraw := BoussinesqBlowup.Tower.reduced_dressed_prefix_aux_sweep_c h1 h0 hden
  have hC : T.pl.childC k = fun t ↦ T.pl.psi0 (k + 1) *
      (inner ℝ (T.pl.xiN (k + 1) t) (T.pl.xiN k t) /
        inner ℝ (perp (T.pl.xiN (k + 1) t)) (T.pl.xiN k t)) :=
    funext (fan_step_slow_aux_raw_childC_eq T.pl k)
  rw [hC]
  exact (hraw.const_mul (T.pl.psi0 (k + 1))).hasDerivWithinAt

/-- The child coefficient and its ingredients are smooth on the closed manoeuvre interval, with
nonzero and transverse wave vectors. -/
theorem fan_step_slow_ring_s_unq_4_aux_smooth_closed (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (hnode : ∀ k i : ℕ, i ≤ k → ContDiffOn ℝ ∞ (T.node i) (Icc (T.pl.tIn i) (T.pl.t (k + 1))))
    (hsm : ∀ k, 1 ≤ k → ∃ a < T.pl.t k, (∀ l, l ≤ k →
      ContDiffOn ℝ ∞ (T.pl.tauTilt l) (Icc a (T.pl.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (T.pl.Omega l) (Icc a (T.pl.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (T.pl.Agrad l) (Icc a (T.pl.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (fun x ↦ ‖T.pl.xiN l x‖) (Icc a (T.pl.t (k + 1)))) ∧
    ContDiffOn ℝ ∞ (T.pl.Strue k) (Icc a (T.pl.t (k + 1)))) (k : ℕ) (hk : 1 ≤ k) :
    (ContDiffOn ℝ ∞ (T.pl.xiN k) (Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (T.pl.xiN (k + 1)) (Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (fun t ↦ unitVec (T.pl.xiN k t))
        (Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (fun t ↦ perp (unitVec (T.pl.xiN k t)))
        (Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1)))) ∧
    (ContDiffOn ℝ ∞ (T.pl.childC k) (Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (T.pl.khat k) (Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (fun t ↦ T.pl.khat k t / T.pl.khat k (T.pl.manStart (k + 1)))
        (Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1)))) ∧
    (ContDiffOn ℝ ∞ (T.pl.tauTilt k) (Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (T.pl.Omega k) (Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (T.pl.Agrad k) (Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (fun t ↦ ‖T.pl.xiN k t‖) (Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1)))) ∧
    ((∀ l', l' ≤ k → ContDiffOn ℝ ∞ (Reg.siteD T.pl l')
      (Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1)))) ∧
      ContDiffOn ℝ ∞ (T.pl.Dlt k) (Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (T.pl.Dlt (k + 1)) (Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (T.pl.Glt (k + 1)) (Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1)))) ∧
    ContDiffOn ℝ ∞ (fun t ↦ ((-(inner ℝ (T.pl.xiN (k + 1) t) (T.pl.Dlt (k + 1) t (T.pl.xiN k t))) -
            inner ℝ (T.pl.Dlt k t (T.pl.xiN (k + 1) t)) (T.pl.xiN k t)) *
              inner ℝ (perp (T.pl.xiN (k + 1) t)) (T.pl.xiN k t) -
        inner ℝ (T.pl.xiN (k + 1) t) (T.pl.xiN k t) *
          (inner ℝ (T.pl.xiN (k + 1) t) (T.pl.Dlt (k + 1) t (perp (T.pl.xiN k t))) -
            inner ℝ (T.pl.Dlt k t (perp (T.pl.xiN (k + 1) t))) (T.pl.xiN k t))) /
      inner ℝ (perp (T.pl.xiN (k + 1) t)) (T.pl.xiN k t) ^ 2) (Icc (T.pl.manStart (k + 1))
        (T.pl.t (k + 1))) ∧
    (∀ t ∈ Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1)), T.pl.xiN k t ≠ 0 ∧ T.pl.xiN (k + 1) t ≠ 0 ∧
      0 < inner ℝ (perp (T.pl.xiN (k + 1) t)) (T.pl.xiN k t) ∧ T.pl.khat k t ≠ 0) := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hmono := hSF.t_strictMono.monotone
  have hSR := (hT.state (k + 1) (by omega)).1
  have hms := hSR.man_mem (k + 1) (by omega) le_rfl
  simp only [Nat.add_sub_cancel] at hms
  have hIk : T.pl.t (k + 1) ∈ T.pl.I (k + 1) := ⟨le_rfl, (hSF.t_strictMono (Nat.lt_succ_self _)).le⟩
  have hsubk : Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1)) ⊆ Icc (T.pl.tIn k) (T.pl.t (k + 1)) :=
    fun u hu ↦
    ⟨show T.pl.t (k - 1) ≤ u from (hmono (Nat.sub_le k 1)).trans (hms.1.le.trans hu.1), hu.2⟩
  have hsubk1 : Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1)) ⊆
      Icc (T.pl.tIn (k + 1)) (T.pl.t (k + 1)) := fun u hu ↦
    ⟨show T.pl.t (k + 1 - 1) ≤ u by rw [Nat.add_sub_cancel]; exact hms.1.le.trans hu.1, hu.2⟩
  have hsubI : ∀ u ∈ Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1)), u ∈
      Icc (T.pl.t k) (T.pl.t (k + 1)) := fun u hu ↦
    ⟨hms.1.le.trans hu.1, hu.2⟩
  obtain ⟨hxk, hDk, hnek⟩ :=
    fan_step_slow_ring_s_unq_4_aux_xiNfacts NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore k (k + 1) hk
        (by omega) _ hIk
  obtain ⟨hxk1, hDk1, hnek1⟩ :=
    fan_step_slow_ring_s_unq_4_aux_xiNfacts NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore (k + 1) (k + 1)
        (by omega) le_rfl _ hIk
  have hx0 := hxk.mono hsubk
  have hx1 := hxk1.mono hsubk1
  have hD0 := hDk.mono hsubk
  have hD1 := hDk1.mono hsubk1
  have hnz : ∀ u ∈ Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1)), T.pl.xiN k u ≠ 0 ∧
      T.pl.xiN (k + 1) u ≠ 0 ∧
      0 < inner ℝ (perp (T.pl.xiN (k + 1) u)) (T.pl.xiN k u) := fun u hu ↦
    ⟨hnek u (hsubk hu), hnek1 u (hsubk1 hu), (hT.drive k u (hsubI u hu)).2.2.2.1⟩
  have hn0 : ContDiffOn ℝ ∞ (fun u ↦ ‖T.pl.xiN k u‖)
      (Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1))) :=
    hx0.norm ℝ fun u hu ↦ (hnz u hu).1
  have hunit' : ContDiffOn ℝ ∞ (fun u ↦ (‖T.pl.xiN k u‖)⁻¹ • T.pl.xiN k u)
      (Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1))) :=
    (hn0.inv fun u hu ↦ norm_ne_zero_iff.2 (hnz u hu).1).smul hx0
  have hunit : ContDiffOn ℝ ∞ (fun u ↦ unitVec (T.pl.xiN k u))
      (Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1))) :=
    hunit'.congr fun u _ ↦ (fan_step_slow_aux_alg_unit _).symm
  have hpunit : ContDiffOn ℝ ∞ (fun u ↦ perp (unitVec (T.pl.xiN k u)))
      (Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1))) :=
    fan_order0_aux_perp_smooth.comp_contDiffOn hunit
  have hp1 : ContDiffOn ℝ ∞ (fun u ↦ perp (T.pl.xiN (k + 1) u))
      (Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1))) :=
    fan_order0_aux_perp_smooth.comp_contDiffOn hx1
  have hp0 : ContDiffOn ℝ ∞ (fun u ↦ perp (T.pl.xiN k u))
      (Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1))) :=
    fan_order0_aux_perp_smooth.comp_contDiffOn hx0
  have hlev : ContDiffOn ℝ ∞ (fun u ↦
      inner ℝ (perp (T.pl.xiN (k + 1) u)) ((‖T.pl.xiN k u‖)⁻¹ • T.pl.xiN k u))
      (Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1))) := hp1.inner ℝ hunit'
  have hlev0 : ∀ u ∈ Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1)),
      inner ℝ (perp (T.pl.xiN (k + 1) u)) ((‖T.pl.xiN k u‖)⁻¹ • T.pl.xiN k u) ≠ 0 := by
    intro u hu
    rw [real_inner_smul_right]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 (hnz u hu).1)) (hnz u hu).2.2.ne'
  have hkh : ContDiffOn ℝ ∞ (T.pl.khat k) (Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1))) :=
    hlev.congr fun u _ ↦ by unfold TowerData.khat; rfl
  have hkh0 : ∀ u ∈ Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1)), T.pl.khat k u ≠ 0 := fun u hu ↦ by
    unfold TowerData.khat; exact hlev0 u hu
  have hC : ContDiffOn ℝ ∞ (T.pl.childC k) (Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1))) := by
    have := ((contDiffOn_const (c := T.pl.psi0 (k + 1))).mul (hx1.inner ℝ hunit')).div hlev hlev0
    exact this.congr fun u _ ↦ by unfold TowerData.childC; rfl
  have hkhq : ContDiffOn ℝ ∞ (fun t ↦ T.pl.khat k t / T.pl.khat k (T.pl.manStart (k + 1)))
      (Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1))) :=
    hkh.div_const _
  obtain ⟨a, hak, hfam, -⟩ := hsm k hk
  obtain ⟨hτ, hΩ, hA, hnrm⟩ := hfam k le_rfl
  have hsuba : Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1)) ⊆ Icc a (T.pl.t (k + 1)) := fun u hu ↦
    ⟨hak.le.trans (hms.1.le.trans hu.1), hu.2⟩
  have hsite : ∀ l', l' ≤ k →
      ContDiffOn ℝ ∞ (Reg.siteD T.pl l') (Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1))) :=
    fun l' hl' ↦ fan_step_slow_ring_s_unq_4_aux_siteD_smooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ hnode
      k l' hl' _ ((hmono hl').trans hms.1.le)
  obtain ⟨thr4, Kc, hKc, hNring⟩ := hΘ.nring
  have hG1 : ContDiffOn ℝ ∞ (T.pl.Glt (k + 1)) (Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1))) :=
    ((fanBridge_bg_coeff_smooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ thr4 Kc hKc hNring hΘ.cg hΘ.cutR
      (k + 1) (k + 1) le_rfl _
      hIk).2.mono hsubk1).congr fun u hu ↦ by
      simp only [TowerData.Glt, Background.G, TowerData.bg, min_self, min_eq_left hu.2]
  have hdenR : ∀ u ∈ Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1)),
      inner ℝ (perp (T.pl.xiN (k + 1) u)) (T.pl.xiN k u) ^ 2 ≠ 0 :=
    fun u hu ↦ pow_ne_zero 2 (hnz u hu).2.2.ne'
  have hRlab : ContDiffOn ℝ ∞ (fun t ↦
      ((-(inner ℝ (T.pl.xiN (k + 1) t) (T.pl.Dlt (k + 1) t (T.pl.xiN k t))) -
            inner ℝ (T.pl.Dlt k t (T.pl.xiN (k + 1) t)) (T.pl.xiN k t)) *
              inner ℝ (perp (T.pl.xiN (k + 1) t)) (T.pl.xiN k t) -
        inner ℝ (T.pl.xiN (k + 1) t) (T.pl.xiN k t) *
          (inner ℝ (T.pl.xiN (k + 1) t) (T.pl.Dlt (k + 1) t (perp (T.pl.xiN k t))) -
            inner ℝ (T.pl.Dlt k t (perp (T.pl.xiN (k + 1) t))) (T.pl.xiN k t))) /
      inner ℝ (perp (T.pl.xiN (k + 1) t)) (T.pl.xiN k t) ^ 2) (Icc (T.pl.manStart (k + 1))
        (T.pl.t (k + 1))) := by
    have hnum : ContDiffOn ℝ ∞ (fun t ↦
        (-(inner ℝ (T.pl.xiN (k + 1) t) (T.pl.Dlt (k + 1) t (T.pl.xiN k t))) -
              inner ℝ (T.pl.Dlt k t (T.pl.xiN (k + 1) t)) (T.pl.xiN k t)) *
                inner ℝ (perp (T.pl.xiN (k + 1) t)) (T.pl.xiN k t) -
          inner ℝ (T.pl.xiN (k + 1) t) (T.pl.xiN k t) *
            (inner ℝ (T.pl.xiN (k + 1) t) (T.pl.Dlt (k + 1) t (perp (T.pl.xiN k t))) -
              inner ℝ (T.pl.Dlt k t (perp (T.pl.xiN (k + 1) t))) (T.pl.xiN k t))) (Icc
                (T.pl.manStart (k + 1)) (T.pl.t (k + 1))) :=
      ((((hx1.inner ℝ (hD1.clm_apply hx0)).neg).sub ((hD0.clm_apply hx1).inner ℝ hx0)).mul
        (hp1.inner ℝ hx0)).sub
        ((hx1.inner ℝ hx0).mul ((hx1.inner ℝ (hD1.clm_apply hp0)).sub
          ((hD0.clm_apply hp1).inner ℝ hx0)))
    have := hnum.div ((hp1.inner ℝ hx0).pow 2) hdenR
    exact this.congr fun u _ ↦ rfl
  exact ⟨⟨hx0, hx1, hunit, hpunit⟩, ⟨hC, hkh, hkhq⟩,
      ⟨hτ.mono hsuba, hΩ.mono hsuba, hA.mono hsuba, hnrm.mono hsuba⟩,
    ⟨hsite, hD0, hD1, hG1⟩, hRlab, fun u hu ↦
      ⟨(hnz u hu).1, (hnz u hu).2.1, (hnz u hu).2.2, hkh0 u hu⟩⟩

/-- Algebraic identity for the strain of the rotated wave vector, used in the Riccati equation. -/
private theorem fan_step_slow_ring_s_unq_4_aux_rawM_alg (u : R2) (A B : R2 →L[ℝ] R2) (a q r : ℝ)
    (hu : ‖u‖ = 1) (hq : q ≠ 0) (hr : r ≠ 0) :
    ((-(inner ℝ ((-(a * q)) • u + q • perp u) (A (r • u))) -
      inner ℝ (B ((-(a * q)) • u + q • perp u)) (r • u)) *
          inner ℝ (perp ((-(a * q)) • u + q • perp u)) (r • u) -
        inner ℝ ((-(a * q)) • u + q • perp u) (r • u) *
          (inner ℝ ((-(a * q)) • u + q • perp u) (A (perp (r • u))) -
            inner ℝ (B (perp ((-(a * q)) • u + q • perp u))) (r • u))) /
        inner ℝ (perp ((-(a * q)) • u + q • perp u)) (r • u) ^ 2 =
      -a * (inner ℝ u (A u) - inner ℝ (perp u) (A (perp u))) +
        (inner ℝ (perp u) (A u) + inner ℝ u (B (perp u))) -
        a ^ 2 * (inner ℝ u (A (perp u)) - inner ℝ u (B (perp u))) := by
  have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hu01 : ∀ v : R2, perp v 0 = -(v 1) ∧ perp v 1 = v 0 := fun v ↦ by
    constructor <;> simp [perp, e]
  have hup : inner ℝ u (perp u) = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two];
        simp [(hu01 u).1, (hu01 u).2]; ring
  have hpu : inner ℝ (perp u) u = 0 := by rw [real_inner_comm]; exact hup
  have hplin : ∀ (a b : ℝ) (v w : R2), perp (a • v + b • w) = a • perp v + b • perp w := by
    intro a b v w; rw [← BoussinesqBlowup.TowerEstimates.classM_rates_J_aux, map_add,
        map_smul, map_smul,
        BoussinesqBlowup.TowerEstimates.classM_rates_J_aux,
          BoussinesqBlowup.TowerEstimates.classM_rates_J_aux]
  have hpsm : ∀ (a : ℝ) (v : R2), perp (a • v) = a • perp v := by
    intro a v; rw [← BoussinesqBlowup.TowerEstimates.classM_rates_J_aux, map_smul,
        BoussinesqBlowup.TowerEstimates.classM_rates_J_aux]
  have hpx : perp ((-(a * q)) • u + q • perp u) = (-(a * q)) • perp u + q • (-u) := by
    rw [hplin, perp_perp]
  have hBsym : ∀ v w : R2, inner ℝ (B v) w = inner ℝ w (B v) := fun v w ↦ real_inner_comm _ _
  rw [hpx, hpsm]
  simp only [map_add, map_smul, map_neg, inner_add_left, inner_smul_left, inner_smul_right,
      inner_neg_left,
    huu, hpu, hBsym, conj_trivial]
  field_simp
  ring

/-- Weighted bounds on the slow-time derivatives of the dressing errors of stage `k` from the row
bounds and the inverse amplitude ratio. -/
theorem fan_step_slow_ring_s_unq_4_aux_core2 (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (hnode : ∀ k i : ℕ, i ≤ k → ContDiffOn ℝ ∞ (T.node i) (Icc (T.pl.tIn i) (T.pl.t (k + 1))))
    (hsm : ∀ k, 1 ≤ k → ∃ a < T.pl.t k, (∀ l, l ≤ k →
      ContDiffOn ℝ ∞ (T.pl.tauTilt l) (Icc a (T.pl.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (T.pl.Omega l) (Icc a (T.pl.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (T.pl.Agrad l) (Icc a (T.pl.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (fun x ↦ ‖T.pl.xiN l x‖) (Icc a (T.pl.t (k + 1)))) ∧
    ContDiffOn ℝ ∞ (T.pl.Strue k) (Icc a (T.pl.t (k + 1)))) (k : ℕ) (hk : 1 ≤ k) (n : ℕ) {b' : ℝ}
    (hmb : T.pl.manStart (k + 1) < b') (hbt : b' < T.pl.t (k + 1))
    (hkm : T.pl.t k < T.pl.manStart (k + 1))
    {M RC cΦ Hc R₂ G₁ G₂ : ℝ} (hWϖ : Kit.Weight.SubMult M (fun i ↦ T.pl.varpiS k ^ i))
    (hϖk : 0 < T.pl.varpiS k)
    (hofslow : ∀ t, T.pl.ofSlow k (T.pl.slow k t) = t)
    (hCsm : ContDiffOn ℝ ∞ (T.pl.childC k) (Icc (T.pl.manStart (k + 1)) b'))
    (hρsm : ContDiffOn ℝ ∞ (fun t ↦ T.pl.khat k t / T.pl.khat k (T.pl.manStart (k + 1)))
      (Icc (T.pl.manStart (k + 1)) b'))
    (hρ1 : ∀ t ∈ Icc (T.pl.manStart (k + 1)) b',
      |T.pl.khat k t / T.pl.khat k (T.pl.manStart (k + 1)) - 1| ≤ 0.0015)
    (hΩC : ContDiffOn ℝ ∞ (T.pl.Omega k) (Icc (T.pl.manStart (k + 1)) b'))
    (hgC : ContDiffOn ℝ ∞ (fun t ↦
      -((∑ l' ∈ Finset.range k,
        inner ℝ (unitVec (T.pl.xiN k t)) ((Reg.siteD T.pl l' t) (unitVec (T.pl.xiN k t)))) +
        inner ℝ (unitVec (T.pl.xiN k t))
          ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) • Layer.shearCLM (T.pl.xi k t))
            (unitVec (T.pl.xiN k t))) -
        ((∑ l' ∈ Finset.range k, inner ℝ (perp (unitVec (T.pl.xiN k t)))
          ((Reg.siteD T.pl l' t) (perp (unitVec (T.pl.xiN k t))))) +
        inner ℝ (perp (unitVec (T.pl.xiN k t)))
          ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) • Layer.shearCLM (T.pl.xi k t))
            (perp (unitVec (T.pl.xiN k t))))))) (Icc (T.pl.manStart (k + 1)) b'))
    (hgUC : ContDiffOn ℝ ∞ (fun t ↦
      inner ℝ (unitVec (T.pl.xiN k t)) (T.pl.Glt (k + 1) t) / T.pl.Agrad k (T.pl.manStart (k + 1)))
      (Icc (T.pl.manStart (k + 1)) b'))
    (hgPC : ContDiffOn ℝ ∞ (fun t ↦ inner ℝ (perp (unitVec (T.pl.xiN k t))) (T.pl.Glt (k + 1) t) /
      (T.pl.psi0 (k + 1) * T.pl.Agrad k (T.pl.manStart (k + 1))))
      (Icc (T.pl.manStart (k + 1)) b'))
    (hgU : Kit.Weight.Bdd G₁ (fun i ↦ T.pl.varpiS k ^ i) n
      (fun t ↦ inner ℝ (unitVec (T.pl.xiN k t)) (T.pl.Glt (k + 1) t) /
        T.pl.Agrad k (T.pl.manStart (k + 1))) (Icc (T.pl.manStart (k + 1)) b'))
    (hgP : Kit.Weight.Bdd G₂ (fun i ↦ T.pl.varpiS k ^ i) n
      (fun t ↦ inner ℝ (perp (unitVec (T.pl.xiN k t))) (T.pl.Glt (k + 1) t) /
        (T.pl.psi0 (k + 1) * T.pl.Agrad k (T.pl.manStart (k + 1))))
      (Icc (T.pl.manStart (k + 1)) b'))
    (hB : Kit.Weight.Bdd RC (fun i ↦ T.pl.varpiS k ^ i) (n + 1) (T.pl.childC k)
      (Icc (T.pl.manStart (k + 1)) b'))
    (hΦ : Kit.Weight.Bdd cΦ (fun i ↦ T.pl.varpiS k ^ i) (n + 1)
      (fun t ↦ (T.pl.Omega k t - T.pl.Omega k (T.pl.manStart (k + 1))) /
        Real.sqrt (κc * T.pl.Agrad k (T.pl.manStart (k + 1)))) (Icc (T.pl.manStart (k + 1)) b'))
    (hΛ : Kit.Weight.Bdd Hc (fun i ↦ T.pl.varpiS k ^ i) n (fun t ↦
      (T.pl.varpiS k)⁻¹ * -((∑ l' ∈ Finset.range k,
        inner ℝ (unitVec (T.pl.xiN k t)) ((Reg.siteD T.pl l' t) (unitVec (T.pl.xiN k t)))) +
        inner ℝ (unitVec (T.pl.xiN k t))
          ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) • Layer.shearCLM (T.pl.xi k t))
            (unitVec (T.pl.xiN k t))) -
        ((∑ l' ∈ Finset.range k, inner ℝ (perp (unitVec (T.pl.xiN k t)))
          ((Reg.siteD T.pl l' t) (perp (unitVec (T.pl.xiN k t))))) +
        inner ℝ (perp (unitVec (T.pl.xiN k t)))
          ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) • Layer.shearCLM (T.pl.xi k t))
            (perp (unitVec (T.pl.xiN k t))))))) (Icc (T.pl.manStart (k + 1)) b'))
    (hρinv : Kit.Weight.Bdd R₂ (fun i ↦ T.pl.varpiS k ^ i) (n + 1) (fun t ↦
      (T.pl.khat k t / T.pl.khat k (T.pl.manStart (k + 1)))⁻¹)
      (Icc (T.pl.manStart (k + 1)) b'))
    (hne : ∀ y ∈ Icc (T.pl.manStart (k + 1)) b', T.pl.xiN k y ≠ 0)
    (hψpos : 0 < T.pl.psi0 (k + 1)) (hψle1 : T.pl.psi0 (k + 1) ≤ 1) (hM1 : 1 ≤ M) (hRC0 : 0 ≤ RC)
    (hτC : ContDiffOn ℝ ∞ (T.pl.tauTilt k) (Icc (T.pl.manStart (k + 1)) b'))
    (hτϖ : Kit.Weight.Bdd (M * T.pl.psi0 (k + 1)) (fun i ↦ T.pl.varpiS k ^ i) n (T.pl.tauTilt k)
      (Icc (T.pl.manStart (k + 1)) b'))
    (hMkC : ContDiffOn ℝ ∞ (fun s ↦ Mgrad T k s) (Icc (T.pl.manStart (k + 1)) b'))
    (hMk1C : ContDiffOn ℝ ∞ (fun s ↦ Mgrad T (k + 1) s) (Icc (T.pl.manStart (k + 1)) b'))
    (hMke : ∀ i j : Fin 2, Kit.Weight.Bdd (M * T.pl.psi0 (k + 1) * T.pl.varpiS k)
      (fun i ↦ T.pl.varpiS k ^ i) n
      (fun s ↦ inner ℝ (e i) ((Mgrad T k s) (e j))) (Icc (T.pl.manStart (k + 1)) b'))
    (hMk1e : ∀ i j : Fin 2, Kit.Weight.Bdd (M * T.pl.psi0 (k + 1) * T.pl.varpiS k)
      (fun i ↦ T.pl.varpiS k ^ i) n
      (fun s ↦ inner ℝ (e i) ((Mgrad T (k + 1) s) (e j))) (Icc (T.pl.manStart (k + 1)) b')) :
    Kit.Weight.Bdd (2 ^ n * M * (|G₁| + 2 ^ n * M * RC * |G₂|) * R₂ + |(-1 : ℝ)|)
      (fun i ↦ T.pl.varpiS k ^ i) n
      (fun t ↦
        -((inner ℝ (unitVec (T.pl.xiN k t)) (T.pl.Glt (k + 1) t) /
          T.pl.Agrad k (T.pl.manStart (k + 1))) +
        T.pl.childC k t * (inner ℝ (perp (unitVec (T.pl.xiN k t))) (T.pl.Glt (k + 1) t) /
          (T.pl.psi0 (k + 1) * T.pl.Agrad k (T.pl.manStart (k + 1))))) *
        (T.pl.khat k t / T.pl.khat k (T.pl.manStart (k + 1)))⁻¹ -
          1) (Icc (T.pl.manStart (k + 1)) b') ∧
    Kit.Weight.Bdd
      (RC + 2 * (4 * 4 ^ n * M ^ 2 * ((M + 1) ^ 2 * (2 ^ n * M * (M ^ 2 + 1) + 1) ^ n) ^ 2) * M *
        (2 ^ n * M * RC + 1 + 4 ^ n * M ^ 2 * RC ^ 2) + cΦ + 2 ^ n * M * Hc * RC)
      (fun i ↦ T.pl.varpiS k ^ i) n
      (fun t ↦ T.pl.psi0 (k + 1) * (fun t ↦
        ((-(inner ℝ (T.pl.xiN (k + 1) t) (T.pl.Dlt (k + 1) t (T.pl.xiN k t))) -
            inner ℝ (T.pl.Dlt k t (T.pl.xiN (k + 1) t)) (T.pl.xiN k t)) *
              inner ℝ (perp (T.pl.xiN (k + 1) t)) (T.pl.xiN k t) -
          inner ℝ (T.pl.xiN (k + 1) t) (T.pl.xiN k t) *
            (inner ℝ (T.pl.xiN (k + 1) t) (T.pl.Dlt (k + 1) t (perp (T.pl.xiN k t))) -
            inner ℝ (T.pl.Dlt k t (perp (T.pl.xiN (k + 1) t))) (T.pl.xiN k t))) /
          inner ℝ (perp (T.pl.xiN (k + 1) t)) (T.pl.xiN k t) ^ 2) t / T.pl.varpiS k -
        (T.pl.Omega k t - T.pl.Omega k (T.pl.manStart (k + 1))) /
          Real.sqrt (κc * T.pl.Agrad k (T.pl.manStart (k + 1))) -
          (fun t ↦ (T.pl.varpiS k)⁻¹ *
            -((∑ l' ∈ Finset.range k,
              inner ℝ (unitVec (T.pl.xiN k t)) ((Reg.siteD T.pl l' t) (unitVec (T.pl.xiN k t)))) +
        inner ℝ (unitVec (T.pl.xiN k t))
          ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) • Layer.shearCLM (T.pl.xi k t))
            (unitVec (T.pl.xiN k t))) -
        ((∑ l' ∈ Finset.range k, inner ℝ (perp (unitVec (T.pl.xiN k t)))
          ((Reg.siteD T.pl l' t) (perp (unitVec (T.pl.xiN k t))))) +
        inner ℝ (perp (unitVec (T.pl.xiN k t)))
          ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) • Layer.shearCLM (T.pl.xi k t))
            (perp (unitVec (T.pl.xiN k t))))))) t * T.pl.childC k t)
      (Icc (T.pl.manStart (k + 1)) b') := by
  set ms := T.pl.manStart (k + 1)
  have hϖpos : ∀ i, 0 < T.pl.varpiS k ^ i := fun i ↦ pow_pos hϖk i
  have hϖ0 : (1 : ℝ) ≤ T.pl.varpiS k ^ 0 := by rw [pow_zero]
  have htop : ((n : ℕ∞) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by norm_cast; exact le_top
  obtain ⟨cE2, hcE2⟩ : ∃ cE2 : ℝ, cE2 = 2 ^ n * M * (|G₁| + 2 ^ n * M * RC * |G₂|) * R₂ +
      |(-1 : ℝ)| := ⟨_, rfl⟩
  set cF : ℝ := 4 * 4 ^ n * M ^ 2 * ((M + 1) ^ 2 * (2 ^ n * M * (M ^ 2 + 1) + 1) ^ n) ^ 2
  obtain ⟨cM, hcM⟩ : ∃ cM : ℝ, cM = 2 * cF * M * (2 ^ n * M * RC + 1 + 4 ^ n * M ^ 2 * RC ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨cη, hcη⟩ : ∃ cη : ℝ, cη = RC + cM + cΦ + 2 ^ n * M * Hc * RC := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by linarith
  have hgU' : Kit.Weight.Bdd |G₁| (fun i ↦ T.pl.varpiS k ^ i) n _ (Icc ms b') := fun m hm x hx ↦
    (hgU m hm x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hϖpos m).le)
  have hgP' : Kit.Weight.Bdd |G₂| (fun i ↦ T.pl.varpiS k ^ i) n _ (Icc ms b') := fun m hm x hx ↦
    (hgP m hm x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hϖpos m).le)
  have hCn : Kit.Weight.Bdd RC (fun i ↦ T.pl.varpiS k ^ i) n (T.pl.childC k) (Icc ms b') :=
    fun m hm x hx ↦ hB m (by omega) x hx
  have hρn : Kit.Weight.Bdd R₂ (fun i ↦ T.pl.varpiS k ^ i) n (fun t ↦
      (T.pl.khat k t / T.pl.khat k ms)⁻¹) (Icc ms b') :=
    fun m hm x hx ↦ hρinv m (by omega) x hx
  have hρne : ∀ t ∈ Icc ms b', T.pl.khat k t / T.pl.khat k ms ≠ 0 := fun t ht h0 ↦ by
    have := hρ1 t ht; rw [h0] at this; norm_num at this
  have hρiC : ContDiffOn ℝ ∞ (fun t ↦ (T.pl.khat k t / T.pl.khat k ms)⁻¹) (Icc ms b') :=
    hρsm.inv hρne
  have p1 := Kit.Weight.Bdd.mul hmb hWϖ (hCsm.of_le htop) (hgPC.of_le htop) hCn hgP'
  have s1 := Kit.Weight.Bdd.add hmb (hgUC.of_le htop) ((hCsm.mul hgPC).of_le htop) hgU' p1
  have s2 := fan_step_slow_aux_bdd_neg s1
  have p2 := Kit.Weight.Bdd.mul hmb hWϖ ((hgUC.add (hCsm.mul hgPC)).neg.of_le htop)
      (hρiC.of_le htop) s2 hρn
  have hE2 := fan_step_slow_aux_bdd_add_const (c := (-1 : ℝ)) p2 hϖpos hϖ0
  have hE2' : Kit.Weight.Bdd cE2 (fun i ↦ T.pl.varpiS k ^ i) n (fun t ↦
      -((inner ℝ (unitVec (T.pl.xiN k t)) (T.pl.Glt (k + 1) t) /
      T.pl.Agrad k ms) + T.pl.childC k t * (inner ℝ (perp (unitVec (T.pl.xiN k t)))
        (T.pl.Glt (k + 1) t) / (T.pl.psi0 (k + 1) * T.pl.Agrad k ms))) *
      (T.pl.khat k t / T.pl.khat k ms)⁻¹ - 1) (Icc ms b') := by
    rw [hcE2]
    exact fan_step_slow_aux_bdd_congr hE2 fun x _ ↦ by ring
  obtain ⟨-, -, -, -, hrawC, -⟩ :=
    fan_step_slow_ring_s_unq_4_aux_smooth_closed NStar Cr Cg K hK χ₀ hχ η T hT hΘ
        hcore hnode hsm k hk
  have hrawC' := hrawC.mono (Icc_subset_Icc le_rfl hbt.le)
  have hder : Kit.Weight.Bdd RC (fun i ↦ T.pl.varpiS k ^ (i + 1)) n
      (derivWithin (T.pl.childC k) (Icc ms b')) (Icc ms b') :=
    fan_kit_aux_deriv hB
  have hderC : ContDiffOn ℝ ∞ (derivWithin (T.pl.childC k) (Icc ms b')) (Icc ms b') :=
    hCsm.derivWithin (uniqueDiffOn_Icc hmb) (by norm_cast)
  have hd1 := Kit.Weight.Bdd.const_mul hmb (T.pl.varpiS k)⁻¹ (hderC.of_le htop) hder
  have hd2 : Kit.Weight.Bdd RC (fun i ↦ T.pl.varpiS k ^ i) n (fun t ↦
      (T.pl.varpiS k)⁻¹ * derivWithin (T.pl.childC k) (Icc ms b') t) (Icc ms b') := by
    intro m hm x hx
    have h1 := hd1 m hm x hx
    dsimp only at h1
    rw [abs_of_pos (inv_pos.2 hϖk)] at h1
    have hgen : ∀ c : ℝ, (T.pl.varpiS k)⁻¹ * c * T.pl.varpiS k ^ (m + 1) =
        c * T.pl.varpiS k ^ m := by
      intro c
      have hne : T.pl.varpiS k ≠ 0 := hϖk.ne'
      rw [pow_succ]; field_simp
    exact h1.trans (le_of_eq (hgen _))
  have hderiv_eq : ∀ t ∈ Icc ms b', (T.pl.varpiS k)⁻¹ * derivWithin (T.pl.childC k) (Icc ms b') t =
      T.pl.psi0 (k + 1) *
        ((((-(inner ℝ (T.pl.xiN (k + 1) t)
          ((T.pl.Dlt (k + 1) t + Mgrad T (k + 1) t) (T.pl.xiN k t)))) -
          inner ℝ ((T.pl.Dlt k t + Mgrad T k t) (T.pl.xiN (k + 1) t)) (T.pl.xiN k t)) *
            inner ℝ (perp (T.pl.xiN (k + 1) t)) (T.pl.xiN k t) -
        inner ℝ (T.pl.xiN (k + 1) t) (T.pl.xiN k t) *
          (inner ℝ (T.pl.xiN (k + 1) t)
            ((T.pl.Dlt (k + 1) t + Mgrad T (k + 1) t) (perp (T.pl.xiN k t))) -
            inner ℝ ((T.pl.Dlt k t + Mgrad T k t) (perp (T.pl.xiN (k + 1) t))) (T.pl.xiN k t))) /
        inner ℝ (perp (T.pl.xiN (k + 1) t)) (T.pl.xiN k t) ^ 2) / T.pl.varpiS k := by
    intro t ht
    have hC' := fan_step_slow_ring_s_unq_4_aux_C_hasderiv NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore k
        hk ms b' (T.pl.slow k t) hkm hbt (by rw [hofslow]; exact ht)
    rw [hofslow] at hC'
    rw [hC'.derivWithin (uniqueDiffOn_Icc hmb t ht)]
    ring
  have hd3 : Kit.Weight.Bdd RC (fun i ↦ T.pl.varpiS k ^ i) n
      (fun t ↦ T.pl.psi0 (k + 1) *
        ((((-(inner ℝ (T.pl.xiN (k + 1) t)
          ((T.pl.Dlt (k + 1) t + Mgrad T (k + 1) t) (T.pl.xiN k t)))) -
          inner ℝ ((T.pl.Dlt k t + Mgrad T k t) (T.pl.xiN (k + 1) t)) (T.pl.xiN k t)) *
            inner ℝ (perp (T.pl.xiN (k + 1) t)) (T.pl.xiN k t) -
        inner ℝ (T.pl.xiN (k + 1) t) (T.pl.xiN k t) *
          (inner ℝ (T.pl.xiN (k + 1) t)
            ((T.pl.Dlt (k + 1) t + Mgrad T (k + 1) t) (perp (T.pl.xiN k t))) -
            inner ℝ ((T.pl.Dlt k t + Mgrad T k t) (perp (T.pl.xiN (k + 1) t))) (T.pl.xiN k t))) /
        inner ℝ (perp (T.pl.xiN (k + 1) t)) (T.pl.xiN k t) ^ 2) / T.pl.varpiS k) (Icc ms b') :=
    fan_step_slow_aux_bdd_congr hd2 hderiv_eq
  have hrawS : ContDiffOn ℝ ∞ (fun t ↦
      T.pl.psi0 (k + 1) *
      ((((-(inner ℝ (T.pl.xiN (k + 1) t)
        ((T.pl.Dlt (k + 1) t + Mgrad T (k + 1) t) (T.pl.xiN k t)))) -
          inner ℝ ((T.pl.Dlt k t + Mgrad T k t) (T.pl.xiN (k + 1) t)) (T.pl.xiN k t)) *
            inner ℝ (perp (T.pl.xiN (k + 1) t)) (T.pl.xiN k t) -
        inner ℝ (T.pl.xiN (k + 1) t) (T.pl.xiN k t) *
          (inner ℝ (T.pl.xiN (k + 1) t)
            ((T.pl.Dlt (k + 1) t + Mgrad T (k + 1) t) (perp (T.pl.xiN k t))) -
            inner ℝ ((T.pl.Dlt k t + Mgrad T k t) (perp (T.pl.xiN (k + 1) t))) (T.pl.xiN k t))) /
        inner ℝ (perp (T.pl.xiN (k + 1) t)) (T.pl.xiN k t) ^ 2) / T.pl.varpiS k) (Icc ms b') :=
    (contDiffOn_const.mul hderC).congr fun t ht ↦ (hderiv_eq t ht).symm
  have hframe : ∀ s ∈ Icc ms b', unitVec (T.pl.xiN k s) = (-Real.sin (T.pl.tauTilt k s)) • e 0 +
      Real.cos (T.pl.tauTilt k s) • e 1 :=
    fun s hs ↦ (fan_frame T.pl k k s (hne s hs) (hne s hs) 0).1
  have hframeP : ∀ s ∈ Icc ms b', perp (unitVec (T.pl.xiN k s)) =
      (-Real.cos (T.pl.tauTilt k s)) • e 0 + (-Real.sin (T.pl.tauTilt k s)) • e 1 := by
    intro s hs; rw [hframe s hs]; exact (fan_step_slow_aux_pq_frame 0 (T.pl.tauTilt k s)).2.2
  have huC : ContDiffOn ℝ ∞ (fun s ↦ unitVec (T.pl.xiN k s)) (Icc ms b') := by
    have h : ContDiffOn ℝ ∞ (fun s ↦
        ((-Real.sin (T.pl.tauTilt k s)) • e 0 + Real.cos (T.pl.tauTilt k s) • e 1 : R2))
        (Icc ms b') :=
      (((Real.contDiff_sin.comp_contDiffOn hτC).neg.smul contDiffOn_const).add
        ((Real.contDiff_cos.comp_contDiffOn hτC).smul contDiffOn_const))
    exact h.congr hframe
  have hpC : ContDiffOn ℝ ∞ (fun s ↦ perp (unitVec (T.pl.xiN k s))) (Icc ms b') := by
    have h : ContDiffOn ℝ ∞ (fun s ↦ Jop (unitVec (T.pl.xiN k s))) (Icc ms b') :=
      Jop.contDiff.comp_contDiffOn huC
    exact h.congr fun s _ ↦ (BoussinesqBlowup.TowerEstimates.classM_rates_J_aux _).symm
  have hτM : Kit.Weight.Bdd M (fun i ↦ T.pl.varpiS k ^ i) n (T.pl.tauTilt k) (Icc ms b') :=
    fun m hm x hx ↦
    (hτϖ m hm x hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hM0 hψle1) (hϖpos m).le)
  have hentC : ∀ (X : ℝ → (R2 →L[ℝ] R2)), ContDiffOn ℝ ∞ X (Icc ms b') →
      ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (e i) (X s (e j))) (Icc ms b') :=
    fun X hX i j ↦ contDiffOn_const.inner ℝ (hX.clm_apply contDiffOn_const)
  obtain ⟨a_uu, a_up, a_pu, a_pp⟩ :=
    fan_step_slow_aux_frameE (E := fun s ↦ Mgrad T (k + 1) s) hmb hWϖ hϖ0 hM0 hτC
    (hentC _ hMk1C) hτM hMk1e
  obtain ⟨-, b_up, -, -⟩ :=
    fan_step_slow_aux_frameE (E := fun s ↦ Mgrad T k s) hmb hWϖ hϖ0 hM0 hτC (hentC _ hMkC) hτM hMke
  have hpairC : ∀ (X : ℝ → (R2 →L[ℝ] R2)), ContDiffOn ℝ ∞ X (Icc ms b') →
      ∀ (v w : ℝ → R2), ContDiffOn ℝ ∞ v (Icc ms b') →
      ContDiffOn ℝ ∞ w (Icc ms b') →
      ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (v s) (X s (w s))) (Icc ms b') :=
    fun X hX v w hv hw ↦ hv.inner ℝ (hX.clm_apply hw)
  have cong :=
    fun {F : ℝ} {f g : ℝ → ℝ} (hF : Kit.Weight.Bdd F (fun i ↦ T.pl.varpiS k ^ i) n f (Icc ms b'))
      (hfg : ∀ x ∈ Icc ms b', f x = g x) ↦ fan_step_slow_aux_bdd_congr hF hfg
  have rA_uu : Kit.Weight.Bdd (cF * (M * T.pl.psi0 (k + 1) * T.pl.varpiS k))
      (fun i ↦ T.pl.varpiS k ^ i) n
      (fun s ↦ inner ℝ (unitVec (T.pl.xiN k s)) ((Mgrad T (k + 1) s) (unitVec (T.pl.xiN k s))))
        (Icc ms b') :=
    cong a_uu fun x hx ↦ by rw [hframe x hx]
  have rA_up : Kit.Weight.Bdd (cF * (M * T.pl.psi0 (k + 1) * T.pl.varpiS k))
      (fun i ↦ T.pl.varpiS k ^ i) n
      (fun s ↦ inner ℝ (unitVec (T.pl.xiN k s))
        ((Mgrad T (k + 1) s) (perp (unitVec (T.pl.xiN k s))))) (Icc ms b') :=
    cong a_up fun x hx ↦ by rw [hframeP x hx, hframe x hx]
  have rA_pu : Kit.Weight.Bdd (cF * (M * T.pl.psi0 (k + 1) * T.pl.varpiS k))
      (fun i ↦ T.pl.varpiS k ^ i) n
      (fun s ↦ inner ℝ (perp (unitVec (T.pl.xiN k s)))
        ((Mgrad T (k + 1) s) (unitVec (T.pl.xiN k s)))) (Icc ms b') :=
    cong a_pu fun x hx ↦ by rw [hframeP x hx, hframe x hx]
  have rA_pp : Kit.Weight.Bdd (cF * (M * T.pl.psi0 (k + 1) * T.pl.varpiS k))
      (fun i ↦ T.pl.varpiS k ^ i) n
      (fun s ↦ inner ℝ (perp (unitVec (T.pl.xiN k s)))
        ((Mgrad T (k + 1) s) (perp (unitVec (T.pl.xiN k s))))) (Icc ms b') :=
    cong a_pp fun x hx ↦ by rw [hframeP x hx]
  have rB_up : Kit.Weight.Bdd (cF * (M * T.pl.psi0 (k + 1) * T.pl.varpiS k))
      (fun i ↦ T.pl.varpiS k ^ i) n
      (fun s ↦ inner ℝ (unitVec (T.pl.xiN k s)) ((Mgrad T k s) (perp (unitVec (T.pl.xiN k s)))))
        (Icc ms b') :=
    cong b_up fun x hx ↦ by rw [hframeP x hx, hframe x hx]
  have hric := fan_step_slow_ring_s_unq_4_aux_riccati NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore k hk ms
      b' hkm hbt le_rfl
  have hsplit : ∀ t ∈ Icc ms b',
      ((((-(inner ℝ (T.pl.xiN (k + 1) t)
        ((T.pl.Dlt (k + 1) t + Mgrad T (k + 1) t) (T.pl.xiN k t)))) -
          inner ℝ ((T.pl.Dlt k t + Mgrad T k t) (T.pl.xiN (k + 1) t)) (T.pl.xiN k t)) *
            inner ℝ (perp (T.pl.xiN (k + 1) t)) (T.pl.xiN k t) -
        inner ℝ (T.pl.xiN (k + 1) t) (T.pl.xiN k t) *
          (inner ℝ (T.pl.xiN (k + 1) t)
            ((T.pl.Dlt (k + 1) t + Mgrad T (k + 1) t) (perp (T.pl.xiN k t))) -
            inner ℝ ((T.pl.Dlt k t + Mgrad T k t) (perp (T.pl.xiN (k + 1) t))) (T.pl.xiN k t))) /
        inner ℝ (perp (T.pl.xiN (k + 1) t)) (T.pl.xiN k t) ^ 2) =
          ((((-(inner ℝ (T.pl.xiN (k + 1) t) (T.pl.Dlt (k + 1) t (T.pl.xiN k t)))) -
            inner ℝ (T.pl.Dlt k t (T.pl.xiN (k + 1) t)) (T.pl.xiN k t)) *
              inner ℝ (perp (T.pl.xiN (k + 1) t)) (T.pl.xiN k t) -
          inner ℝ (T.pl.xiN (k + 1) t) (T.pl.xiN k t) *
            (inner ℝ (T.pl.xiN (k + 1) t) (T.pl.Dlt (k + 1) t (perp (T.pl.xiN k t))) -
            inner ℝ (T.pl.Dlt k t (perp (T.pl.xiN (k + 1) t))) (T.pl.xiN k t))) /
          inner ℝ (perp (T.pl.xiN (k + 1) t)) (T.pl.xiN k t) ^ 2) +
            ((((-(inner ℝ (T.pl.xiN (k + 1) t) ((Mgrad T (k + 1) t) (T.pl.xiN k t)))) -
          inner ℝ ((Mgrad T k t) (T.pl.xiN (k + 1) t)) (T.pl.xiN k t)) *
            inner ℝ (perp (T.pl.xiN (k + 1) t)) (T.pl.xiN k t) -
        inner ℝ (T.pl.xiN (k + 1) t) (T.pl.xiN k t) *
          (inner ℝ (T.pl.xiN (k + 1) t) ((Mgrad T (k + 1) t) (perp (T.pl.xiN k t))) -
            inner ℝ ((Mgrad T k t) (perp (T.pl.xiN (k + 1) t))) (T.pl.xiN k t))) /
        inner ℝ (perp (T.pl.xiN (k + 1) t)) (T.pl.xiN k t) ^ 2) := by
    intro t _
    simp only [add_apply, inner_add_left, inner_add_right]
    ring
  have hRM_eq : ∀ t ∈ Icc ms b',
      ((((-(inner ℝ (T.pl.xiN (k + 1) t) ((Mgrad T (k + 1) t) (T.pl.xiN k t)))) -
          inner ℝ ((Mgrad T k t) (T.pl.xiN (k + 1) t)) (T.pl.xiN k t)) *
            inner ℝ (perp (T.pl.xiN (k + 1) t)) (T.pl.xiN k t) -
        inner ℝ (T.pl.xiN (k + 1) t) (T.pl.xiN k t) *
          (inner ℝ (T.pl.xiN (k + 1) t) ((Mgrad T (k + 1) t) (perp (T.pl.xiN k t))) -
            inner ℝ ((Mgrad T k t) (perp (T.pl.xiN (k + 1) t))) (T.pl.xiN k t))) /
        inner ℝ (perp (T.pl.xiN (k + 1) t)) (T.pl.xiN k t) ^ 2) =
          (-(T.pl.childC k t / T.pl.psi0 (k + 1)) *
          (inner ℝ (unitVec (T.pl.xiN k t)) ((Mgrad T (k + 1) t) (unitVec (T.pl.xiN k t))) -
            inner ℝ (perp (unitVec (T.pl.xiN k t)))
              ((Mgrad T (k + 1) t) (perp (unitVec (T.pl.xiN k t))))) +
        (inner ℝ (perp (unitVec (T.pl.xiN k t))) ((Mgrad T (k + 1) t) (unitVec (T.pl.xiN k t))) +
          inner ℝ (unitVec (T.pl.xiN k t)) ((Mgrad T k t) (perp (unitVec (T.pl.xiN k t))))) -
        (T.pl.childC k t / T.pl.psi0 (k + 1)) ^ 2 *
          (inner ℝ (unitVec (T.pl.xiN k t)) ((Mgrad T (k + 1) t) (perp (unitVec (T.pl.xiN k t)))) -
            inner ℝ (unitVec (T.pl.xiN k t)) ((Mgrad T k t) (perp (unitVec (T.pl.xiN k t)))))) := by
    intro t ht
    have hq := (hric t ht).1
    have hne0 := hne t ht
    set u : R2 := unitVec (T.pl.xiN k t) with hu
    have hu1 : ‖u‖ = 1 := Tower.frame2D_facts_aux_unit_norm _ hne0
    set q : ℝ := inner ℝ (T.pl.xiN (k + 1) t) (perp u)
    set r : ℝ := ‖T.pl.xiN k t‖ with hr
    have hr0 : r ≠ 0 := norm_ne_zero_iff.2 hne0
    have hC : T.pl.childC k t = -(T.pl.psi0 (k + 1) * inner ℝ (T.pl.xiN (k + 1) t) u) / q :=
      fan_step_slow_aux_alg_childC T.pl k t
    have hq0 : q ≠ 0 := hq.ne
    have hψ0 : T.pl.psi0 (k + 1) ≠ 0 := hψpos.ne'
    have hpu : inner ℝ (T.pl.xiN (k + 1) t) u = -(T.pl.childC k t / T.pl.psi0 (k + 1) * q) := by
      rw [hC]; field_simp
    have hξ1 : T.pl.xiN (k + 1) t = (-(T.pl.childC k t / T.pl.psi0 (k + 1) * q)) • u +
        q • perp u := by
      rw [← hpu]; exact fan_step_slow_aux_pq_expand u _ hu1
    have hξ0 : T.pl.xiN k t = r • u := by
      rw [hu, hr, ← fan_step_slow_aux_alg_unit, smul_smul, mul_inv_cancel₀ hr0, one_smul]
    rw [hξ1, hξ0]
    exact fan_step_slow_ring_s_unq_4_aux_rawM_alg u (Mgrad T (k + 1) t) (Mgrad T k t)
        (T.pl.childC k t / T.pl.psi0 (k + 1)) q r hu1 hq.ne hr0
  have hCψC : ContDiffOn ℝ ∞ (fun t ↦ T.pl.childC k t / T.pl.psi0 (k + 1)) (Icc ms b') :=
    hCsm.div_const _
  have hCψ : Kit.Weight.Bdd (|(T.pl.psi0 (k + 1))⁻¹| * RC) (fun i ↦ T.pl.varpiS k ^ i) n (fun t ↦
      T.pl.childC k t / T.pl.psi0 (k + 1))
      (Icc ms b') := by
    have h := Kit.Weight.Bdd.const_mul hmb (T.pl.psi0 (k + 1))⁻¹ (hCsm.of_le htop) hCn
    exact cong h fun x _ ↦ by simp only [div_eq_inv_mul]
  have hA1C := hpairC _ hMk1C; have hAC := hpairC _ hMkC
  have t1C : ContDiffOn ℝ ∞ (fun t ↦
      inner ℝ (unitVec (T.pl.xiN k t)) ((Mgrad T (k + 1) t) (unitVec (T.pl.xiN k t))) -
      inner ℝ (perp (unitVec (T.pl.xiN k t)))
        ((Mgrad T (k + 1) t) (perp (unitVec (T.pl.xiN k t))))) (Icc ms b') :=
    (hA1C _ _ huC huC).sub (hA1C _ _ hpC hpC)
  have t2C : ContDiffOn ℝ ∞ (fun t ↦
      inner ℝ (perp (unitVec (T.pl.xiN k t))) ((Mgrad T (k + 1) t) (unitVec (T.pl.xiN k t))) +
      inner ℝ (unitVec (T.pl.xiN k t))
        ((Mgrad T k t) (perp (unitVec (T.pl.xiN k t))))) (Icc ms b') :=
    (hA1C _ _ hpC huC).add (hAC _ _ huC hpC)
  have t3C : ContDiffOn ℝ ∞ (fun t ↦
      inner ℝ (unitVec (T.pl.xiN k t)) ((Mgrad T (k + 1) t) (perp (unitVec (T.pl.xiN k t)))) -
      inner ℝ (unitVec (T.pl.xiN k t))
        ((Mgrad T k t) (perp (unitVec (T.pl.xiN k t))))) (Icc ms b') :=
    (hA1C _ _ huC hpC).sub (hAC _ _ huC hpC)
  have r1 : Kit.Weight.Bdd (cF * (M * T.pl.psi0 (k + 1) * T.pl.varpiS k) +
      cF * (M * T.pl.psi0 (k + 1) * T.pl.varpiS k))
      (fun i ↦ T.pl.varpiS k ^ i) n (fun t ↦
        inner ℝ (unitVec (T.pl.xiN k t)) ((Mgrad T (k + 1) t) (unitVec (T.pl.xiN k t))) -
      inner ℝ (perp (unitVec (T.pl.xiN k t)))
        ((Mgrad T (k + 1) t) (perp (unitVec (T.pl.xiN k t))))) (Icc ms b') :=
    cong (Kit.Weight.Bdd.add hmb ((hA1C _ _ huC huC).of_le htop)
      ((hA1C _ _ hpC hpC).neg.of_le htop) rA_uu
      (fan_step_slow_aux_bdd_neg rA_pp)) fun x _ ↦ by ring
  have r2 := Kit.Weight.Bdd.add hmb ((hA1C _ _ hpC huC).of_le htop)
      ((hAC _ _ huC hpC).of_le htop) rA_pu rB_up
  have r3 : Kit.Weight.Bdd (cF * (M * T.pl.psi0 (k + 1) * T.pl.varpiS k) +
      cF * (M * T.pl.psi0 (k + 1) * T.pl.varpiS k))
      (fun i ↦ T.pl.varpiS k ^ i) n (fun t ↦
        inner ℝ (unitVec (T.pl.xiN k t)) ((Mgrad T (k + 1) t) (perp (unitVec (T.pl.xiN k t)))) -
      inner ℝ (unitVec (T.pl.xiN k t))
        ((Mgrad T k t) (perp (unitVec (T.pl.xiN k t))))) (Icc ms b') :=
    cong (Kit.Weight.Bdd.add hmb ((hA1C _ _ huC hpC).of_le htop)
      ((hAC _ _ huC hpC).neg.of_le htop) rA_up
      (fan_step_slow_aux_bdd_neg rB_up)) fun x _ ↦ by ring
  have m1 := Kit.Weight.Bdd.mul hmb hWϖ (hCψC.neg.of_le htop) (t1C.of_le htop)
      (fan_step_slow_aux_bdd_neg hCψ) r1
  have m3a := Kit.Weight.Bdd.mul hmb hWϖ (hCψC.of_le htop) (hCψC.of_le htop) hCψ hCψ
  have m3 := Kit.Weight.Bdd.mul hmb hWϖ ((hCψC.mul hCψC).of_le htop) (t3C.of_le htop) m3a r3
  have sC : ContDiffOn ℝ ∞ (fun t ↦ (-(T.pl.childC k t / T.pl.psi0 (k + 1)) *
          (inner ℝ (unitVec (T.pl.xiN k t)) ((Mgrad T (k + 1) t) (unitVec (T.pl.xiN k t))) -
            inner ℝ (perp (unitVec (T.pl.xiN k t)))
              ((Mgrad T (k + 1) t) (perp (unitVec (T.pl.xiN k t))))) +
        (inner ℝ (perp (unitVec (T.pl.xiN k t))) ((Mgrad T (k + 1) t) (unitVec (T.pl.xiN k t))) +
          inner ℝ (unitVec (T.pl.xiN k t)) ((Mgrad T k t) (perp (unitVec (T.pl.xiN k t))))) -
        (T.pl.childC k t / T.pl.psi0 (k + 1)) ^ 2 *
          (inner ℝ (unitVec (T.pl.xiN k t)) ((Mgrad T (k + 1) t) (perp (unitVec (T.pl.xiN k t)))) -
            inner ℝ (unitVec (T.pl.xiN k t))
              ((Mgrad T k t) (perp (unitVec (T.pl.xiN k t))))))) (Icc ms b') :=
    ((hCψC.neg.mul t1C).add t2C).sub ((hCψC.pow 2).mul t3C)
  have s12 := Kit.Weight.Bdd.add hmb ((hCψC.neg.mul t1C).of_le htop) (t2C.of_le htop) m1 r2
  have s123 := Kit.Weight.Bdd.add hmb (((hCψC.neg.mul t1C).add t2C).of_le htop)
      (((hCψC.mul hCψC).mul t3C).neg.of_le htop) s12
    (fan_step_slow_aux_bdd_neg m3)
  have hclosed : Kit.Weight.Bdd (2 ^ n * M * (|(T.pl.psi0 (k + 1))⁻¹| * RC) *
      (cF * (M * T.pl.psi0 (k + 1) * T.pl.varpiS k) +
        cF * (M * T.pl.psi0 (k + 1) * T.pl.varpiS k)) +
      (cF * (M * T.pl.psi0 (k + 1) * T.pl.varpiS k) +
        cF * (M * T.pl.psi0 (k + 1) * T.pl.varpiS k)) +
      2 ^ n * M * (2 ^ n * M * (|(T.pl.psi0 (k + 1))⁻¹| * RC) * (|(T.pl.psi0 (k + 1))⁻¹| * RC)) *
        (cF * (M * T.pl.psi0 (k + 1) * T.pl.varpiS k) +
          cF * (M * T.pl.psi0 (k + 1) * T.pl.varpiS k)))
      (fun i ↦ T.pl.varpiS k ^ i) n (fun t ↦ (-(T.pl.childC k t / T.pl.psi0 (k + 1)) *
          (inner ℝ (unitVec (T.pl.xiN k t)) ((Mgrad T (k + 1) t) (unitVec (T.pl.xiN k t))) -
            inner ℝ (perp (unitVec (T.pl.xiN k t)))
              ((Mgrad T (k + 1) t) (perp (unitVec (T.pl.xiN k t))))) +
        (inner ℝ (perp (unitVec (T.pl.xiN k t))) ((Mgrad T (k + 1) t) (unitVec (T.pl.xiN k t))) +
          inner ℝ (unitVec (T.pl.xiN k t)) ((Mgrad T k t) (perp (unitVec (T.pl.xiN k t))))) -
        (T.pl.childC k t / T.pl.psi0 (k + 1)) ^ 2 *
          (inner ℝ (unitVec (T.pl.xiN k t)) ((Mgrad T (k + 1) t) (perp (unitVec (T.pl.xiN k t)))) -
            inner ℝ (unitVec (T.pl.xiN k t))
              ((Mgrad T k t) (perp (unitVec (T.pl.xiN k t))))))) (Icc ms b') :=
    cong s123 fun x _ ↦ by ring
  have hRM0 := Kit.Weight.Bdd.const_mul hmb (T.pl.psi0 (k + 1) / T.pl.varpiS k)
      (sC.of_le htop) hclosed
  have hRM1 :
      Kit.Weight.Bdd (|T.pl.psi0 (k + 1) / T.pl.varpiS k| *
        (2 ^ n * M * (|(T.pl.psi0 (k + 1))⁻¹| * RC) *
          (cF * (M * T.pl.psi0 (k + 1) * T.pl.varpiS k) +
        cF * (M * T.pl.psi0 (k + 1) * T.pl.varpiS k)) +
      (cF * (M * T.pl.psi0 (k + 1) * T.pl.varpiS k) +
        cF * (M * T.pl.psi0 (k + 1) * T.pl.varpiS k)) +
      2 ^ n * M * (2 ^ n * M * (|(T.pl.psi0 (k + 1))⁻¹| * RC) * (|(T.pl.psi0 (k + 1))⁻¹| * RC)) *
        (cF * (M * T.pl.psi0 (k + 1) * T.pl.varpiS k) +
          cF * (M * T.pl.psi0 (k + 1) * T.pl.varpiS k)))) (fun i ↦ T.pl.varpiS k ^ i) n
      (fun t ↦ T.pl.psi0 (k + 1) * (-(T.pl.childC k t / T.pl.psi0 (k + 1)) *
          (inner ℝ (unitVec (T.pl.xiN k t)) ((Mgrad T (k + 1) t) (unitVec (T.pl.xiN k t))) -
            inner ℝ (perp (unitVec (T.pl.xiN k t)))
              ((Mgrad T (k + 1) t) (perp (unitVec (T.pl.xiN k t))))) +
        (inner ℝ (perp (unitVec (T.pl.xiN k t))) ((Mgrad T (k + 1) t) (unitVec (T.pl.xiN k t))) +
          inner ℝ (unitVec (T.pl.xiN k t)) ((Mgrad T k t) (perp (unitVec (T.pl.xiN k t))))) -
        (T.pl.childC k t / T.pl.psi0 (k + 1)) ^ 2 *
          (inner ℝ (unitVec (T.pl.xiN k t)) ((Mgrad T (k + 1) t) (perp (unitVec (T.pl.xiN k t)))) -
            inner ℝ (unitVec (T.pl.xiN k t)) ((Mgrad T k t) (perp (unitVec (T.pl.xiN k t)))))) /
              T.pl.varpiS k) (Icc ms b') :=
    cong hRM0 fun x _ ↦ by ring
  have hconst : |T.pl.psi0 (k + 1) / T.pl.varpiS k| *
      (2 ^ n * M * (|(T.pl.psi0 (k + 1))⁻¹| * RC) * (cF * (M * T.pl.psi0 (k + 1) * T.pl.varpiS k) +
        cF * (M * T.pl.psi0 (k + 1) * T.pl.varpiS k)) +
      (cF * (M * T.pl.psi0 (k + 1) * T.pl.varpiS k) +
        cF * (M * T.pl.psi0 (k + 1) * T.pl.varpiS k)) +
      2 ^ n * M * (2 ^ n * M * (|(T.pl.psi0 (k + 1))⁻¹| * RC) * (|(T.pl.psi0 (k + 1))⁻¹| * RC)) *
        (cF * (M * T.pl.psi0 (k + 1) * T.pl.varpiS k) +
          cF * (M * T.pl.psi0 (k + 1) * T.pl.varpiS k))) ≤ cM := by
    have hψϖ : |T.pl.psi0 (k + 1) / T.pl.varpiS k| = T.pl.psi0 (k + 1) / T.pl.varpiS k :=
      abs_of_pos (div_pos hψpos hϖk)
    have hψi : |(T.pl.psi0 (k + 1))⁻¹| = (T.pl.psi0 (k + 1))⁻¹ := abs_of_pos (inv_pos.2 hψpos)
    rw [hψϖ, hψi, hcM]
    have hψ0 : T.pl.psi0 (k + 1) ≠ 0 := hψpos.ne'
    have hϖ0 : T.pl.varpiS k ≠ 0 := hϖk.ne'
    have e1 : T.pl.psi0 (k + 1) / T.pl.varpiS k * (2 ^ n * M * ((T.pl.psi0 (k + 1))⁻¹ * RC) *
        (cF * (M * T.pl.psi0 (k + 1) * T.pl.varpiS k) +
          cF * (M * T.pl.psi0 (k + 1) * T.pl.varpiS k)) +
        (cF * (M * T.pl.psi0 (k + 1) * T.pl.varpiS k) +
          cF * (M * T.pl.psi0 (k + 1) * T.pl.varpiS k)) +
        2 ^ n * M * (2 ^ n * M * ((T.pl.psi0 (k + 1))⁻¹ * RC) * ((T.pl.psi0 (k + 1))⁻¹ * RC)) *
        (cF * (M * T.pl.psi0 (k + 1) * T.pl.varpiS k) +
          cF * (M * T.pl.psi0 (k + 1) * T.pl.varpiS k))) =
        2 * cF * M * (2 ^ n * M * RC * T.pl.psi0 (k + 1) + T.pl.psi0 (k + 1) ^ 2 +
          4 ^ n * M ^ 2 * RC ^ 2) := by
      have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
      rw [h4]; field_simp; ring
    rw [e1]
    have hψsq : T.pl.psi0 (k + 1) ^ 2 ≤ 1 := by cega
    have hA : 2 ^ n * M * RC * T.pl.psi0 (k + 1) ≤ 2 ^ n * M * RC :=
      mul_le_of_le_one_right (by positivity) hψle1
    have h0 : 0 ≤ 2 * cF * M := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) h0
  have hRM : Kit.Weight.Bdd cM (fun i ↦ T.pl.varpiS k ^ i) n (fun t ↦
      T.pl.psi0 (k + 1) * (-(T.pl.childC k t / T.pl.psi0 (k + 1)) *
          (inner ℝ (unitVec (T.pl.xiN k t)) ((Mgrad T (k + 1) t) (unitVec (T.pl.xiN k t))) -
            inner ℝ (perp (unitVec (T.pl.xiN k t)))
              ((Mgrad T (k + 1) t) (perp (unitVec (T.pl.xiN k t))))) +
        (inner ℝ (perp (unitVec (T.pl.xiN k t))) ((Mgrad T (k + 1) t) (unitVec (T.pl.xiN k t))) +
          inner ℝ (unitVec (T.pl.xiN k t)) ((Mgrad T k t) (perp (unitVec (T.pl.xiN k t))))) -
        (T.pl.childC k t / T.pl.psi0 (k + 1)) ^ 2 *
          (inner ℝ (unitVec (T.pl.xiN k t)) ((Mgrad T (k + 1) t) (perp (unitVec (T.pl.xiN k t)))) -
            inner ℝ (unitVec (T.pl.xiN k t)) ((Mgrad T k t) (perp (unitVec (T.pl.xiN k t)))))) /
              T.pl.varpiS k) (Icc ms b') :=
    fun m hm x hx ↦ (hRM1 m hm x hx).trans (mul_le_mul_of_nonneg_right hconst (hϖpos m).le)
  have hΦn : Kit.Weight.Bdd cΦ (fun i ↦ T.pl.varpiS k ^ i) n
      (fun t ↦ (T.pl.Omega k t - T.pl.Omega k (T.pl.manStart (k + 1))) /
        Real.sqrt (κc * T.pl.Agrad k (T.pl.manStart (k + 1)))) (Icc ms b') :=
    fun m hm x hx ↦ hΦ m (by omega) x hx
  have hΦC : ContDiffOn ℝ ∞ (fun t ↦
      (T.pl.Omega k t - T.pl.Omega k (T.pl.manStart (k + 1))) /
      Real.sqrt (κc * T.pl.Agrad k (T.pl.manStart (k + 1))))
      (Icc ms b') := (hΩC.sub contDiffOn_const).div_const _
  have hΛC : ContDiffOn ℝ ∞ (fun t ↦ (T.pl.varpiS k)⁻¹ * -((∑ l' ∈ Finset.range k,
      inner ℝ (unitVec (T.pl.xiN k t)) ((Reg.siteD T.pl l' t) (unitVec (T.pl.xiN k t)))) +
      inner ℝ (unitVec (T.pl.xiN k t))
        ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) • Layer.shearCLM (T.pl.xi k t))
          (unitVec (T.pl.xiN k t))) -
      ((∑ l' ∈ Finset.range k, inner ℝ (perp (unitVec (T.pl.xiN k t)))
        ((Reg.siteD T.pl l' t) (perp (unitVec (T.pl.xiN k t))))) +
      inner ℝ (perp (unitVec (T.pl.xiN k t)))
        ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) • Layer.shearCLM (T.pl.xi k t))
          (perp (unitVec (T.pl.xiN k t)))))))
      (Icc ms b') := contDiffOn_const.mul hgC
  have q1 := Kit.Weight.Bdd.mul hmb hWϖ (hΛC.of_le htop) (hCsm.of_le htop) hΛ hCn
  have hRMC : ContDiffOn ℝ ∞ (fun t ↦ T.pl.psi0 (k + 1) * (-(T.pl.childC k t / T.pl.psi0 (k + 1)) *
          (inner ℝ (unitVec (T.pl.xiN k t)) ((Mgrad T (k + 1) t) (unitVec (T.pl.xiN k t))) -
            inner ℝ (perp (unitVec (T.pl.xiN k t)))
              ((Mgrad T (k + 1) t) (perp (unitVec (T.pl.xiN k t))))) +
        (inner ℝ (perp (unitVec (T.pl.xiN k t))) ((Mgrad T (k + 1) t) (unitVec (T.pl.xiN k t))) +
          inner ℝ (unitVec (T.pl.xiN k t)) ((Mgrad T k t) (perp (unitVec (T.pl.xiN k t))))) -
        (T.pl.childC k t / T.pl.psi0 (k + 1)) ^ 2 *
          (inner ℝ (unitVec (T.pl.xiN k t)) ((Mgrad T (k + 1) t) (perp (unitVec (T.pl.xiN k t)))) -
            inner ℝ (unitVec (T.pl.xiN k t)) ((Mgrad T k t) (perp (unitVec (T.pl.xiN k t)))))) /
              T.pl.varpiS k) (Icc ms b') :=
    (contDiffOn_const.mul sC).div_const _
  have q2a := Kit.Weight.Bdd.add hmb (hrawS.of_le htop) (hRMC.neg.of_le htop) hd3
      (fan_step_slow_aux_bdd_neg hRM)
  have q2 := Kit.Weight.Bdd.add hmb ((hrawS.add hRMC.neg).of_le htop) (hΦC.neg.of_le htop) q2a
      (fan_step_slow_aux_bdd_neg hΦn)
  have q3 := Kit.Weight.Bdd.add hmb (((hrawS.add hRMC.neg).add hΦC.neg).of_le htop)
      ((hΛC.mul hCsm).neg.of_le htop) q2 (fan_step_slow_aux_bdd_neg q1)
  have hη : Kit.Weight.Bdd cη (fun i ↦ T.pl.varpiS k ^ i) n (fun t ↦
      T.pl.psi0 (k + 1) * (((-(inner ℝ (T.pl.xiN (k + 1) t) (T.pl.Dlt (k + 1) t (T.pl.xiN k t))) -
            inner ℝ (T.pl.Dlt k t (T.pl.xiN (k + 1) t)) (T.pl.xiN k t)) *
              inner ℝ (perp (T.pl.xiN (k + 1) t)) (T.pl.xiN k t) -
          inner ℝ (T.pl.xiN (k + 1) t) (T.pl.xiN k t) *
            (inner ℝ (T.pl.xiN (k + 1) t) (T.pl.Dlt (k + 1) t (perp (T.pl.xiN k t))) -
            inner ℝ (T.pl.Dlt k t (perp (T.pl.xiN (k + 1) t))) (T.pl.xiN k t))) /
          inner ℝ (perp (T.pl.xiN (k + 1) t)) (T.pl.xiN k t) ^ 2) / T.pl.varpiS k -
      (T.pl.Omega k t - T.pl.Omega k ms) / Real.sqrt (κc * T.pl.Agrad k ms) -
        ((T.pl.varpiS k)⁻¹ * -((∑ l' ∈ Finset.range k,
          inner ℝ (unitVec (T.pl.xiN k t)) ((Reg.siteD T.pl l' t) (unitVec (T.pl.xiN k t)))) +
        inner ℝ (unitVec (T.pl.xiN k t))
          ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) • Layer.shearCLM (T.pl.xi k t))
            (unitVec (T.pl.xiN k t))) -
        ((∑ l' ∈ Finset.range k, inner ℝ (perp (unitVec (T.pl.xiN k t)))
          ((Reg.siteD T.pl l' t) (perp (unitVec (T.pl.xiN k t))))) +
        inner ℝ (perp (unitVec (T.pl.xiN k t)))
          ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) • Layer.shearCLM (T.pl.xi k t))
            (perp (unitVec (T.pl.xiN k t))))))) * T.pl.childC k t) (Icc ms b') := by
    rw [hcη]
    refine fan_step_slow_aux_bdd_congr q3 fun x hx ↦ ?_
    have hs := hsplit x hx
    have hm := hRM_eq x hx
    rw [hs, hm]
    ring
  rw [hcE2] at hE2'; rw [hcη, hcM] at hη
  exact ⟨hE2', hη⟩

/-- The stretching rate `λ` of the parent expressed through the site gradient errors. -/
private theorem fan_step_slow_ring_s_unq_4_aux_lam_lab (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (k : ℕ) (hk : 1 ≤ k)
    (t : ℝ) (ht : t ∈ Ioo (T.pl.t k) (T.pl.t (k + 1))) (htT : t < T.pl.Tstar)
    (hne : T.pl.xiN k t ≠ 0) :
    -(inner ℝ (unitVec (T.pl.xiN k t)) (T.pl.Dlt (k + 1) t (unitVec (T.pl.xiN k t))) -
        inner ℝ (perp (unitVec (T.pl.xiN k t)))
          (T.pl.Dlt (k + 1) t (perp (unitVec (T.pl.xiN k t))))) / T.pl.varpiS k =
      (T.pl.varpiS k)⁻¹ * -((∑ l' ∈ Finset.range k,
        inner ℝ (unitVec (T.pl.xiN k t)) ((Reg.siteD T.pl l' t) (unitVec (T.pl.xiN k t)))) +
        inner ℝ (unitVec (T.pl.xiN k t))
          ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) • Layer.shearCLM (T.pl.xi k t))
            (unitVec (T.pl.xiN k t))) -
        ((∑ l' ∈ Finset.range k, inner ℝ (perp (unitVec (T.pl.xiN k t)))
          ((Reg.siteD T.pl l' t) (perp (unitVec (T.pl.xiN k t))))) +
        inner ℝ (perp (unitVec (T.pl.xiN k t)))
          ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) • Layer.shearCLM (T.pl.xi k t))
            (perp (unitVec (T.pl.xiN k t)))))) := by
  obtain ⟨-, -, -, -, hD, -⟩ := fan_ident_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore k hk t ht htT
  set u := unitVec (T.pl.xiN k t) with hu
  have hun : ‖u‖ = 1 := by rw [hu]; exact Tower.frame2D_facts_aux_unit_norm _ hne
  obtain ⟨f1, _, _, f4⟩ := fan_step_slow_aux_frame u hun
  have hJ1 : inner ℝ u (Jop u) = 0 := by
    rw [BoussinesqBlowup.TowerEstimates.classM_rates_J_aux]; exact f1
  have hJ4 : inner ℝ (perp u) (Jop (perp u)) = 0 := by
    rw [BoussinesqBlowup.TowerEstimates.classM_rates_J_aux, perp_perp,
        inner_neg_right, f4, neg_zero]
  have hNk : 0 < T.pl.N k := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl k
  have hxi : Layer.shearCLM (T.pl.xi k t) = Layer.shearCLM (‖T.pl.xiN k t‖ • u) := by
    have h1 : T.pl.xi k t = T.pl.N k • T.pl.xiN k t := rfl
    have h2 : T.pl.xiN k t = ‖T.pl.xiN k t‖ • u := by
      rw [hu, unitVec, smul_smul, one_div, mul_inv_cancel₀ (norm_ne_zero_iff.2 hne), one_smul]
    rw [h1, fan_frame_aux_shear_smul (T.pl.N k) hNk.ne']
    exact congrArg _ h2
  obtain ⟨s1, s2⟩ := fan_step_slow_aux_shear_frame u hun _ (norm_ne_zero_iff.2 hne)
  have d1 : Layer.shearCLM (T.pl.xi k t) u = perp u := by rw [hxi]; exact s1
  have d2 : Layer.shearCLM (T.pl.xi k t) (perp u) = 0 := by rw [hxi]; exact s2
  have e1 := hD (k + 1) le_rfl u u
  have e2 := hD (k + 1) le_rfl (perp u) (perp u)
  rw [Finset.sum_range_succ] at e1 e2
  have hsplit : ∀ w, Reg.siteD T.pl k t w =
      (Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) • Layer.shearCLM (T.pl.xi k t)) w +
      (T.conjFactor k t * T.pl.Omega k t) • Layer.shearCLM (T.pl.xi k t) w := by
    norm_num
  rw [div_eq_inv_mul, e1, e2, hJ1, hJ4, hsplit u, hsplit (perp u), d1, d2, inner_add_right,
      inner_add_right, inner_smul_right,
    inner_smul_right, f1, inner_zero_right]
  ring

/-- Slow time maps the stage onto `[0, slow (t_(k+1))]`, inside the manoeuvre and before `Tstar`. -/
theorem fan_step_slow_ring_s_unq_4_aux_stagefacts (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (k : ℕ) (hk : 1 ≤ k) :
    T.pl.manStart (k + 1) < T.pl.t (k + 1) ∧ T.pl.t k < T.pl.manStart (k + 1) ∧ 0 < T.pl.varpiS k ∧
      (∀ s ∈ Icc 0 (T.pl.slow k (T.pl.t (k + 1))), T.pl.ofSlow k s ∈
        Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1))) ∧
      (∀ s ∈ Ico 0 (T.pl.slow k (T.pl.t (k + 1))), T.pl.ofSlow k s ∈
        Ioo (T.pl.t k) (T.pl.t (k + 1)) ∧ T.pl.ofSlow k s < T.pl.Tstar) ∧
      0 < T.pl.slow k (T.pl.t (k + 1)) := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hϖ : 0 < T.pl.varpiS k :=
    ((SolutionConstruction.fan_currency NStar T.pl hT.toCore).2.2.1 k).2.1
  obtain ⟨hc, hrun⟩ := hT.run k hk
  have h1 := hrun.tD_gt.1
  have h2 := hrun.tD_gt.2
  have hS : T.pl.slow k (T.pl.t (k + 1)) =
      T.pl.varpiS k * (T.pl.t (k + 1) - T.pl.manStart (k + 1)) := by
    rfl
  have hof : ∀ s, T.pl.ofSlow k s = T.pl.manStart (k + 1) + s / T.pl.varpiS k := fun s ↦ rfl
  refine ⟨h2, h1, hϖ, fun s hs ↦ ?_, fun s hs ↦ ?_, by rw [hS]; exact mul_pos hϖ (by linarith)⟩
  · rw [hof]
    have hs2 : s / T.pl.varpiS k ≤ T.pl.t (k + 1) - T.pl.manStart (k + 1) := by
      rw [div_le_iff₀ hϖ]; rw [hS] at hs; linarith [hs.2]
    exact ⟨by linarith [div_nonneg hs.1 hϖ.le], by linarith⟩
  · rw [hof]
    have hs2 : s / T.pl.varpiS k < T.pl.t (k + 1) - T.pl.manStart (k + 1) := by
      rw [div_lt_iff₀ hϖ]; rw [hS] at hs; linarith [hs.2]
    refine ⟨⟨by linarith [div_nonneg hs.1 hϖ.le], by linarith⟩, ?_⟩
    exact lt_trans (by linarith) (hSF.t_lt (k + 1))

/-- The stretching rate in slow time. -/
theorem fan_step_slow_ring_s_unq_4_aux_lam_slow (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (hnode : ∀ k i : ℕ, i ≤ k → ContDiffOn ℝ ∞ (T.node i) (Icc (T.pl.tIn i) (T.pl.t (k + 1))))
    (hsm : ∀ k, 1 ≤ k → ∃ a < T.pl.t k, (∀ l, l ≤ k →
      ContDiffOn ℝ ∞ (T.pl.tauTilt l) (Icc a (T.pl.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (T.pl.Omega l) (Icc a (T.pl.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (T.pl.Agrad l) (Icc a (T.pl.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (fun x ↦ ‖T.pl.xiN l x‖) (Icc a (T.pl.t (k + 1)))) ∧
    ContDiffOn ℝ ∞ (T.pl.Strue k) (Icc a (T.pl.t (k + 1)))) (k : ℕ) (hk : 1 ≤ k) :
    ContDiffOn ℝ ∞ (fun t ↦ (T.pl.varpiS k)⁻¹ *
      -((∑ l' ∈ Finset.range k,
        inner ℝ (unitVec (T.pl.xiN k t)) ((Reg.siteD T.pl l' t) (unitVec (T.pl.xiN k t)))) +
        inner ℝ (unitVec (T.pl.xiN k t))
          ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) • Layer.shearCLM (T.pl.xi k t))
            (unitVec (T.pl.xiN k t))) -
        ((∑ l' ∈ Finset.range k, inner ℝ (perp (unitVec (T.pl.xiN k t)))
          ((Reg.siteD T.pl l' t) (perp (unitVec (T.pl.xiN k t))))) +
        inner ℝ (perp (unitVec (T.pl.xiN k t)))
          ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) • Layer.shearCLM (T.pl.xi k t))
            (perp (unitVec (T.pl.xiN k t))))))) (Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1))) ∧
    ∀ s ∈ Icc 0 (T.pl.slow k (T.pl.t (k + 1))), T.pl.realLam k s =
      (fun t ↦ (T.pl.varpiS k)⁻¹ *
        -((∑ l' ∈ Finset.range k,
          inner ℝ (unitVec (T.pl.xiN k t)) ((Reg.siteD T.pl l' t) (unitVec (T.pl.xiN k t)))) +
        inner ℝ (unitVec (T.pl.xiN k t))
          ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) • Layer.shearCLM (T.pl.xi k t))
            (unitVec (T.pl.xiN k t))) -
        ((∑ l' ∈ Finset.range k, inner ℝ (perp (unitVec (T.pl.xiN k t)))
          ((Reg.siteD T.pl l' t) (perp (unitVec (T.pl.xiN k t))))) +
        inner ℝ (perp (unitVec (T.pl.xiN k t)))
          ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) • Layer.shearCLM (T.pl.xi k t))
            (perp (unitVec (T.pl.xiN k t))))))) (T.pl.ofSlow k s) := by
  obtain ⟨_, hkm, hϖ, hofI, hofO, hS⟩ :=
    fan_step_slow_ring_s_unq_4_aux_stagefacts NStar Cr Cg K hK χ₀ hχ η T hT k hk
  obtain ⟨⟨hξk, -, huC, hpC⟩, -, ⟨hτC, hΩC, -, -⟩, ⟨hsD, hDk, hDk1, -⟩, -, hnz⟩ :=
    fan_step_slow_ring_s_unq_4_aux_smooth_closed NStar Cr Cg K hK χ₀ hχ η T hT hΘ
        hcore hnode hsm k hk
  set Jc := Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1))
  have hEC : ContDiffOn ℝ ∞ (fun s ↦
      Reg.siteD T.pl k s - (T.conjFactor k s * T.pl.Omega k s) • Layer.shearCLM (T.pl.xi k s)) Jc :=
    fanBridge_site_readers_s_for_2_aux_err_smooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ hnode k k
      le_rfl _ hkm.le hτC hΩC
  have hsum : ∀ (v w : ℝ → R2), ContDiffOn ℝ ∞ v Jc → ContDiffOn ℝ ∞ w Jc →
      ContDiffOn ℝ ∞ (fun s ↦ ∑ l' ∈ Finset.range k,
        inner ℝ (v s) ((Reg.siteD T.pl l' s) (w s))) Jc := by
    intro v w hv hw
    refine ContDiffOn.sum fun l' hl' ↦ ?_
    have hl'k : l' ≤ k := by have := Finset.mem_range.1 hl'; omega
    exact hv.inner ℝ ((hsD l' hl'k).clm_apply hw)
  have hΛC : ContDiffOn ℝ ∞ (fun t ↦
      (T.pl.varpiS k)⁻¹ * -((∑ l' ∈ Finset.range k,
        inner ℝ (unitVec (T.pl.xiN k t)) ((Reg.siteD T.pl l' t) (unitVec (T.pl.xiN k t)))) +
        inner ℝ (unitVec (T.pl.xiN k t))
          ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) • Layer.shearCLM (T.pl.xi k t))
            (unitVec (T.pl.xiN k t))) -
        ((∑ l' ∈ Finset.range k, inner ℝ (perp (unitVec (T.pl.xiN k t)))
          ((Reg.siteD T.pl l' t) (perp (unitVec (T.pl.xiN k t))))) +
        inner ℝ (perp (unitVec (T.pl.xiN k t)))
          ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) • Layer.shearCLM (T.pl.xi k t))
            (perp (unitVec (T.pl.xiN k t))))))) Jc :=
    contDiffOn_const.mul (((hsum _ _ huC huC).add (huC.inner ℝ (hEC.clm_apply huC))).sub
      ((hsum _ _ hpC hpC).add (hpC.inner ℝ (hEC.clm_apply hpC)))).neg
  refine ⟨hΛC, ?_⟩
  have hofC : ContDiffOn ℝ ∞ (T.pl.ofSlow k) (Icc 0 (T.pl.slow k (T.pl.t (k + 1)))) :=
    (contDiff_const.add (contDiff_id.div_const _)).contDiffOn
  have hF : ContDiffOn ℝ ∞ (fun t ↦
      -((inner ℝ (T.pl.xiN k t) ((T.pl.Dlt (k + 1) t - T.pl.Dlt k t) (T.pl.xiN k t)) -
        inner ℝ (perp (T.pl.xiN k t)) ((T.pl.Dlt (k + 1) t - T.pl.Dlt k t) (perp (T.pl.xiN k t)))) +
      (inner ℝ (T.pl.xiN k t) (T.pl.Dlt k t (T.pl.xiN k t)) -
        inner ℝ (perp (T.pl.xiN k t)) (T.pl.Dlt k t (perp (T.pl.xiN k t))))) /
      (‖T.pl.xiN k t‖ ^ 2 * T.pl.varpiS k)) Jc := by
    have hpk : ContDiffOn ℝ ∞ (fun t ↦ perp (T.pl.xiN k t)) Jc := by
      have h : ContDiffOn ℝ ∞ (fun s ↦ Jop (T.pl.xiN k s)) Jc := Jop.contDiff.comp_contDiffOn hξk
      exact h.congr fun s _ ↦ (BoussinesqBlowup.TowerEstimates.classM_rates_J_aux _).symm
    have hAB : ContDiffOn ℝ ∞ (fun t ↦ T.pl.Dlt (k + 1) t - T.pl.Dlt k t) Jc := hDk1.sub hDk
    refine ContDiffOn.div ?_ ?_ ?_
    · exact (((hξk.inner ℝ (hAB.clm_apply hξk)).sub (hpk.inner ℝ (hAB.clm_apply hpk))).add
        ((hξk.inner ℝ (hDk.clm_apply hξk)).sub (hpk.inner ℝ (hDk.clm_apply hpk)))).neg
    · exact (hξk.norm ℝ fun t ht ↦ (hnz t ht).1).pow 2 |>.mul contDiffOn_const
    · intro t ht
      exact mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 (hnz t ht).1)) hϖ.ne'
  have hRL : ContinuousOn (T.pl.realLam k) (Icc 0 (T.pl.slow k (T.pl.t (k + 1)))) := by
    have h := (hF.comp hofC hofI).continuousOn
    exact h.congr fun s _ ↦ by unfold TowerData.realLam; rfl
  have hRR : ContinuousOn (fun s ↦
      (fun t ↦ (T.pl.varpiS k)⁻¹ *
        -((∑ l' ∈ Finset.range k,
          inner ℝ (unitVec (T.pl.xiN k t)) ((Reg.siteD T.pl l' t) (unitVec (T.pl.xiN k t)))) +
        inner ℝ (unitVec (T.pl.xiN k t))
          ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) • Layer.shearCLM (T.pl.xi k t))
            (unitVec (T.pl.xiN k t))) -
        ((∑ l' ∈ Finset.range k, inner ℝ (perp (unitVec (T.pl.xiN k t)))
          ((Reg.siteD T.pl l' t) (perp (unitVec (T.pl.xiN k t))))) +
        inner ℝ (perp (unitVec (T.pl.xiN k t)))
          ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) • Layer.shearCLM (T.pl.xi k t))
            (perp (unitVec (T.pl.xiN k t))))))) (T.pl.ofSlow k s)) (Icc 0 (T.pl.slow k
          (T.pl.t (k + 1)))) :=
    (hΛC.comp hofC hofI).continuousOn
  refine fan_step_slow_aux_eq_endpt hS hRL hRR fun s hs ↦ ?_
  obtain ⟨hO, hT'⟩ := hofO s hs
  rw [fan_step_slow_aux_alg_lam T.pl k s]
  exact fan_step_slow_ring_s_unq_4_aux_lam_lab NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore k hk _ hO hT'
      (hnz _ (hofI s ⟨hs.1, hs.2.le⟩)).1

end SolutionConstruction
end Ring
end EulerBlowup
