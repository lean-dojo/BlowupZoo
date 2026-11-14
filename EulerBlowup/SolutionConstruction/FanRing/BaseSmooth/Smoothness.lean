/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.SmoothODE
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanKit.WeightedBounds
import BoussinesqBlowup.TowerEstimates.TheoremR.Rates
import EulerBlowup.Layer.TimeRates.RXEnds
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import PDE.FDeriv.PartialDeriv.Transforms

public import EulerBlowup.SolutionConstruction.FanRing.Thresholds
import CAS.CEGA

/-!
# Smoothness of the base and the site readers

We define the displacement scales `Snd` and `SndGrow` and bound them by `Cδ N^(-2+4β) P`
(`Snd_le_scale4_parked_ring`, `Snd_le_scale4_grow_ring`), with the bound `varpiS_le_Rnd` on the
slow rates. The base of the fan bridge is smooth jointly in time and space
(`fanBridge_base_jointSmooth`), and so are the background coefficients
(`fanBridge_bg_coeff_smooth`). We also prove the site readers of the fan bridge
(`fanBridge_site_readers`) and the packing of `G` (`fanBridge_G_pack`).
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
open PDE

variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {pde : Tower.PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {b : Tower.RingBaseParams g}

/-- Beyond `NthrRegR` the junk term is at most `N^(1/10)`. -/
theorem nthrRegR_spec (g : RingGeom) (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K)
    (Pr : Profiles)
    (Cg : ℝ → ℝ) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (β : ℝ) (hβ : 0 < β) :
    ∀ N : ℝ, NthrRegR g K hK Pr Cg χ₀ hχ β ≤ N →
      Real.log N * ∑ β' ∈ Layer.halvingChain (β / 2),
        ∑ j ∈ Finset.range (Tower.m0β (β / 2) + Layer.kmaxβ (β / 2) + 2),
        CfAtR (g := g) (Pr := Pr) Cg K hK χ₀ hχ β' j * Real.log N ^ CfAtR (g := g)
        (Pr := Pr) Cg K hK χ₀ hχ β' j ≤ N ^ (1 / 10 : ℝ) := by
  intro N hN
  have h := Classical.choose_spec (nthrRegR_junk_eventually g K hK Pr Cg χ₀ hχ β)
  unfold NthrRegR at hN
  rw [ite_eq_left hβ] at hN
  exact h N hN

/-- The second-order displacement scale of layer `m`: `envU N^(-2+2β) P + σ_flat N^(-2+7β/4) P`. -/
@[expose] noncomputable def Snd (Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr) (n m : ℕ) : ℝ :=
  envU Cg T n m * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m +
    T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m

/-- The growth variant of the displacement scale, `Rnd N^(-2+11β/4) P²`. -/
@[expose] noncomputable def SndGrow (Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr) (n m : ℕ) : ℝ :=
  Rnd Cg T n m * T.pl.N m ^ (-2 + 11 / 4 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2

/-- The regularity exponent `EregS7` is at least `4 Cg`. -/
theorem Snd_scale4_ring_aux_hE4 {Pr : Layer.Profiles} (Cg : ℝ → ℝ) (n : ℕ) (β : ℝ) :
    4 * Cg β ≤ EregS7 Pr Cg n β := by
  have hR1 : 1 ≤ RchiAt Pr := le_max_left _ _
  have hCf0 : ∀ β' j, 0 ≤ Layer.CfAt Pr Cg β' j := fun β' j ↦ by
    unfold Layer.CfAt; exact (Classical.choose_spec (Layer.nthrRates_spec Pr β' (Cg β'))).1 j
  have hCB1 : ∀ j, 1 ≤ CBAt Pr j := fun j ↦ by
    unfold CBAt; exact (Classical.choose_spec (base_time_rows Pr)).1 j
  have hCH0 : ∀ k, 0 ≤ CHAt Pr k := fun k ↦ by
    unfold CHAt; exact Finset.sum_nonneg fun c _ ↦ ENNReal.toReal_nonneg
  have hCx : ∀ β' i, 1 ≤ CxAt Cg β' i ∧ 1 ≤ CbKinAt Cg β' i := fun β' i ↦ by
    unfold CxAt CbKinAt; exact (Classical.choose_spec
        (Classical.choose_spec (Layer.nthrRates_kin β' (Cg β')))).1 i
  have e : EregS7 Pr Cg n β - 4 * Cg β = 8 / β + 8 + ((n : ℝ) + (Layer.kmaxβ β : ℝ) + 3) ^ 2 +
      (∑ β' ∈ Layer.halvingChain β, ∑ i ∈ Finset.range (n + Layer.kmaxβ β + 2),
        Layer.CfAt Pr Cg β' i) +
      (∑ i ∈ Finset.range (n + Layer.kmaxβ β + 2), 2 * CBAt Pr i) +
      (∑ i ∈ Finset.range (n + Layer.kmaxβ β + 3), CHAt Pr i) + RchiAt Pr +
      (∑ β' ∈ Layer.halvingChain β, ∑ i ∈ Finset.range (n + 3),
        2 * (CxAt Cg β' i + CbKinAt Cg β' i)) := by
    unfold EregS7 Layer.Ereg; ring
  have h1 : 0 ≤ ∑ β' ∈ Layer.halvingChain β, ∑ i ∈ Finset.range (n + Layer.kmaxβ β + 2),
      Layer.CfAt Pr Cg β' i :=
    Finset.sum_nonneg fun β' _ ↦ Finset.sum_nonneg fun i _ ↦ hCf0 β' i
  have h2 : 0 ≤ ∑ i ∈ Finset.range (n + Layer.kmaxβ β + 2), 2 * CBAt Pr i :=
    Finset.sum_nonneg fun i _ ↦ by linarith [hCB1 i]
  have h3 : 0 ≤ ∑ i ∈ Finset.range (n + Layer.kmaxβ β + 3), CHAt Pr i :=
    Finset.sum_nonneg fun i _ ↦ hCH0 i
  have h4 : 0 ≤ ∑ β' ∈ Layer.halvingChain β, ∑ i ∈ Finset.range (n + 3),
      2 * (CxAt Cg β' i + CbKinAt Cg β' i) :=
    Finset.sum_nonneg fun β' _ ↦ Finset.sum_nonneg fun i _ ↦ by have := hCx β' i; linarith
  have h5 : 0 ≤ 8 / β + ((n : ℝ) + (Layer.kmaxβ β : ℝ) + 3) ^ 2 + 8 := by
    rcases lt_or_ge 0 β with hβ | hβ
    · have : 0 ≤ 8 / β := by positivity
      positivity
    -- For `β ≤ 0`, `kmaxβ β ≥ 2 (⌈1/β²⌉₊ + 1)²` dominates `8 / |β| ≤ 4 + 4 / β²`.
    set c : ℕ := Nat.ceil (1 / β ^ 2) with hc
    have hcx : (1 / β) ^ 2 ≤ (c : ℝ) := by rw [div_pow, one_pow]; exact Nat.le_ceil _
    have hk : (((c + 1) * (2 * c + 2) : ℕ) : ℝ) ≤ (Layer.kmaxβ β : ℝ) := by
      exact_mod_cast Nat.le_add_left _ _
    push_cast at hk
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have hK : 2 * ((c : ℝ) + 1) ≤ (n : ℝ) + (Layer.kmaxβ β : ℝ) + 3 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have hsq : 4 * ((c : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + (Layer.kmaxβ β : ℝ) + 3) ^ 2 := by
      nlinarith
    have h8 : 8 / β = 8 * (1 / β) := by ring
    rw [h8]
    nlinarith [sq_nonneg (1 / β + 1)]
  nlinarith [sq_nonneg ((n : ℝ) + (Layer.kmaxβ β : ℝ) + 3)]

/-- The regularity exponent `EregS7` is at least `2 Cg`. -/
theorem nodeRel_rows_zero_s_pr_1_aux_Ereg_ge (Cg : ℝ → ℝ) (n : ℕ) (β : ℝ)
    (hCg : 0 < Cg β) :
    2 * Cg β ≤ SolutionConstruction.EregS7 Pr Cg n β := by
  linarith [Snd_scale4_ring_aux_hE4 (Pr := Pr) Cg n β, hCg]

/-- The regularity exponent `EregS7` is nonnegative. -/
theorem one_le_Rnd_aux_E (Cg : ℝ → ℝ) (n : ℕ) (β : ℝ) (hCg : 0 < Cg β) :
    0 ≤ SolutionConstruction.EregS7 Pr Cg n β :=
  le_trans (by positivity) (nodeRel_rows_zero_s_pr_1_aux_Ereg_ge Cg n β hCg)

/-- The envelope factor `envU` is at least 1. -/
theorem timeReg_layer_nodeVel_ring_aux_one_le_envU (NStar Cr Cg : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (j m : ℕ) (hm : 1 ≤ m) : 1 ≤ envU Cg T j m := by
  have hS : T.StateRed Cg (m + 1) := (hT.state (m + 1) (by omega)).1
  obtain ⟨hβ0, -, -⟩ := hS.beta_dyadic m (m + 1) hm (by omega) le_rfl
  have hN0eq : T.pl.N 0 = T.pl.base.N0 := by unfold Tower.TowerData.N; rw [ite_eq_left rfl]
  have h316 : (316 : ℝ) ≤ Real.sqrt (κc * T.pl.base.A0) := by
    rw [Real.le_sqrt (by norm_num) (by linarith [(hT.state 1 le_rfl).1.S7_base])]
    linarith [(hT.state 1 le_rfl).1.S7_base]
  have h100 : 100 ≤ Real.log (T.pl.N 1) := by linarith [hT.base.N0_ge, hT.basesmall.1]
  have hdbl : ∀ n, 1 ≤ n → 2 * Real.log (T.pl.N n) ≤ Real.log (T.pl.N (n + 1)) := fun n hn ↦
    ((hT.state (n + 1) (by omega)).1.S7_gauge n hn le_rfl).2.2.2
  have hlog100 : ∀ n, 1 ≤ n → 100 ≤ Real.log (T.pl.N n) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact h100
    | succ k hk ih => have := hdbl k hk; linarith
  have hNpos : ∀ n, 1 ≤ n → 0 < T.pl.N n := by
    intro n hn
    have : T.pl.N n = (T.pl.P n).N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
    rw [this]; exact Real.exp_pos _
  have hN1 : ∀ n, 1 ≤ T.pl.N n := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0; rw [hN0eq]; linarith [hT.base.N0_ge]
    · exact (Real.log_nonneg_iff (hNpos n hn)).1 (by linarith [hlog100 n hn])
  have hK : 1 ≤ Layer.Kreg j (T.pl.P m).β := by
    unfold Layer.Kreg
    exact one_le_pow₀
        (by linarith [Nat.cast_nonneg (α := ℝ) j,
             Nat.cast_nonneg (α := ℝ) (Layer.kmaxβ (T.pl.P m).β)])
  have hE := one_le_Rnd_aux_E (Pr := Pr) Cg j (T.pl.P m).β (hCg _ hβ0)
  have hL : 1 ≤ Real.log (T.pl.N m) ^ SolutionConstruction.EregS7 Pr Cg j (T.pl.P m).β :=
    Real.one_le_rpow (by linarith [hlog100 m hm]) hE
  have hN3 : 1 ≤ T.pl.N (m - 1) ^ 3 := one_le_pow₀ (hN1 _)
  unfold envU
  calc (1 : ℝ) = 1 * 1 * 1 := by ring
    _ ≤ _ := by
      apply mul_le_mul (mul_le_mul hK hL (by norm_num) (by linarith)) hN3 (by norm_num)
      exact mul_nonneg (by linarith) (by linarith)

/-- The row scale `Rnd` is at least 1. -/
theorem one_le_Rnd (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (j m : ℕ) (hm : 1 ≤ m) : 1 ≤ Rnd Cg T j m := by
  have hψσ : 0 ≤ T.pl.psi0 (m + 1) * T.pl.sigmaFlat m := by
    have hψ := ((Tower.schedule_sizes_ring _ T Cg (m + 1) (hT.state (m + 1) (by omega))).1
      (m + 1) (by omega) le_rfl).1
    exact mul_nonneg hψ.le (Real.sqrt_nonneg _)
  unfold Rnd
  linarith [timeReg_layer_nodeVel_ring_aux_one_le_envU NStar Cr Cg T hT hCg j m hm]

/-- For each layer, `N ≥ e`, `log N ≥ 1` and the gauge is at least 1. -/
theorem Snd_scale4_ring_aux_gauge_ge' {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {b : RingBaseParams g} (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (l : ℕ) (hl : 1 ≤ l) :
    Real.exp 1 ≤ T.pl.N l ∧ 1 ≤ Real.log (T.pl.N l) ∧ 1 ≤ T.gaugeL Cg l ∧ 0 ≤ T.gaugeL Cg l := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hIm : T.pl.t l ∈ T.pl.I l := ⟨le_rfl, (hSF.t_strictMono (Nat.lt_succ_self _)).le⟩
  obtain ⟨-, -, hst, -, -⟩ := hT.older l hl (T.pl.t l) hIm l hl le_rfl
  obtain ⟨R, -, -, Kc, hH, -, -⟩ := hst
  have hNm : T.pl.N l = (T.pl.P l).N := by simp [TowerData.N, show l ≠ 0 by omega]
  have hNe : Real.exp 1 ≤ T.pl.N l := by rw [hNm]; exact hH.gauge.N_ge
  have hlog1 : 1 ≤ Real.log (T.pl.N l) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hNe
  have hg1 : 1 ≤ T.gaugeL Cg l := by
    unfold TowerData.gaugeL LayerParams.gauge; rw [← hNm]
    exact Real.one_le_rpow hlog1 (hCg _ (T.pl.P l).β_pos).le
  exact ⟨hNe, hlog1, hg1, zero_le_one.trans hg1⟩

/-- The gauge powers up to 4 are at most the envelope factor. -/
theorem Snd_scale4_ring_aux_gaugePow_le_envU {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {b : RingBaseParams g} (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (n l : ℕ) (hl : 1 ≤ l)
    (hE4 : 4 * Cg (T.pl.P l).β ≤ EregS7 Pr Cg n (T.pl.P l).β) :
    1 ≤ envU Cg T n l ∧ ∀ p : ℕ, p ≤ 4 → T.gaugeL Cg l ^ p ≤ envU Cg T n l := by
  obtain ⟨_, hNp1, -, -, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle l hl
  obtain ⟨-, hlog1, _, _⟩ := Snd_scale4_ring_aux_gauge_ge' NStar Cr Cg K hK χ₀ hχ η T hT hCg l hl
  have hNleq : T.pl.N l = (T.pl.P l).N := by simp [TowerData.N, show l ≠ 0 by omega]
  have hβ := (T.pl.P l).β_pos
  have hCgβ : 0 < Cg (T.pl.P l).β := hCg _ hβ
  have hKreg : 1 ≤ Layer.Kreg n (T.pl.P l).β := by
    unfold Layer.Kreg
    have h2 : (2 : ℝ) ≤ (n : ℝ) + (Layer.kmaxβ (T.pl.P l).β : ℝ) + 2 := by linarith
    have h16 : (2 : ℝ) ^ 4 ≤ ((n : ℝ) + (Layer.kmaxβ (T.pl.P l).β : ℝ) + 2) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) h2 4
    linarith
  have hN3 : 1 ≤ T.pl.N (l - 1) ^ 3 := one_le_pow₀ hNp1
  have hpow : ∀ p : ℕ, p ≤ 4 → T.gaugeL Cg l ^ p ≤
      Real.log (T.pl.N l) ^ EregS7 Pr Cg n (T.pl.P l).β := by
    intro p hp
    have hg : T.gaugeL Cg l = Real.log (T.pl.N l) ^ Cg (T.pl.P l).β := by
      unfold TowerData.gaugeL LayerParams.gauge; rw [← hNleq]
    rw [hg, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    apply Real.rpow_le_rpow_of_exponent_le hlog1
    have hpR : (p : ℝ) ≤ 4 := by exact_mod_cast hp
    nlinarith
  have henv : Real.log (T.pl.N l) ^ EregS7 Pr Cg n (T.pl.P l).β ≤ envU Cg T n l := by
    unfold envU
    have hE1 : 0 ≤ Real.log (T.pl.N l) ^ EregS7 Pr Cg n (T.pl.P l).β :=
      Real.rpow_nonneg (by linarith) _
    calc Real.log (T.pl.N l) ^ EregS7 Pr Cg n (T.pl.P l).β =
          1 * Real.log (T.pl.N l) ^ EregS7 Pr Cg n (T.pl.P l).β * 1 := by ring
      _ ≤ Layer.Kreg n (T.pl.P l).β * Real.log (T.pl.N l) ^ EregS7 Pr Cg n (T.pl.P l).β *
          T.pl.N (l - 1) ^ 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hKreg hE1) hN3 zero_le_one
            (mul_nonneg (by linarith) hE1)
  refine ⟨?_, fun p hp ↦ (hpow p hp).trans henv⟩
  have := (hpow 0 (by norm_num)).trans henv
  simpa using this

/-- The displacement scale `Snd` is at most `Cδ N^(-2+4β) P`. -/
theorem Snd_le_scale4_parked_ring {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {b : RingBaseParams g}
    (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β) (n : ℕ) :
    ∃ Cδ : ℝ, 0 ≤ Cδ ∧ ∀ m, 1 ≤ m →
      envU Cg T n m * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m +
          T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m ≤
        Cδ * (T.pl.N m ^ (-2 + 4 * (T.pl.P m).β) * T.gaugeL Cg m) := by
  have hκ := hT.kpos
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨Cs, hCs1, hsize⟩ := Snd_scale4_ring_aux_size NStar Cr Cg K hK χ₀ hχ η T hT
  obtain ⟨U, hU1, hU⟩ := Snd_scale4_ring_aux_unit NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle n
  refine ⟨U + Real.sqrt κc * Cs, by positivity, fun m hm ↦ ?_⟩
  obtain ⟨hNe, -, -, -, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle m hm
  set N : ℝ := T.pl.N m
  set β : ℝ := (T.pl.P m).β
  have hβ := (T.pl.P m).β_pos
  have hβle := (T.pl.P m).β_le
  have hN1 : 1 ≤ N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hN0 : 0 < N := by linarith
  have hG0 : 0 ≤ T.gaugeL Cg m := by
    have hNleq : T.pl.N m = (T.pl.P m).N := by simp [TowerData.N, show m ≠ 0 by omega]
    unfold TowerData.gaugeL LayerParams.gauge; rw [← hNleq]; exact Real.rpow_nonneg
        (Real.log_nonneg hN1) _
  have henv : envU Cg T n m ≤ U * N ^ (β / 8) := by
    have := hU m hm 1 (by omega); rwa [pow_one] at this
  have hψle1 : T.pl.psi0 (m + 1) ≤ 1 := by
    have h := (Tower.schedule_sizes_ring _ T Cg (m + 1) (hT.state (m + 1) (by omega))).1 (m + 1)
        (by omega) le_rfl
    linarith [h.2.1]
  have hψ0 : 0 < T.pl.psi0 (m + 1) := (hFS.pos m).1
  have hσle : T.pl.sigmaFlat m ≤ Real.sqrt κc * Cs * N ^ (3 / 2 * β) := by
    have hs := hsize m hm
    have hXp : 0 < N ^ (3 / 2 * β) := Real.rpow_pos_of_pos hN0 _
    have hsqA : Real.sqrt (T.pl.Aflat m) ≤ Cs * T.pl.psi0 (m + 1) ^ 2 * N ^ (3 / 2 * β) := by
      have h1 := mul_le_mul_of_nonneg_right hs hXp.le
      rw [mul_comm (N ^ (-(3 / 2 * β))) _, mul_assoc, ← Real.rpow_add hN0, show -(3 / 2 * β) +
          3 / 2 * β = 0 by ring,
        Real.rpow_zero, mul_one] at h1
      exact h1
    have hψ2 : T.pl.psi0 (m + 1) ^ 2 ≤ 1 := by nlinarith
    unfold TowerData.sigmaFlat
    rw [Real.sqrt_mul hκ.le]
    calc Real.sqrt κc * Real.sqrt (T.pl.Aflat m) ≤
          Real.sqrt κc * (Cs * T.pl.psi0 (m + 1) ^ 2 * N ^ (3 / 2 * β)) :=
          mul_le_mul_of_nonneg_left hsqA (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt κc * (Cs * 1 * N ^ (3 / 2 * β)) := by cas
      _ = Real.sqrt κc * Cs * N ^ (3 / 2 * β) := by ring
  have hA : N ^ (β / 8) * N ^ (-2 + 2 * β) ≤ N ^ (-2 + 4 * β) := by
    rw [← Real.rpow_add hN0]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith)
  have hB : N ^ (3 / 2 * β) * N ^ (-2 + 7 / 4 * β) ≤ N ^ (-2 + 4 * β) := by
    rw [← Real.rpow_add hN0]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith)
  have h22 : 0 ≤ N ^ (-2 + 2 * β) := Real.rpow_nonneg hN0.le _
  have h74 : 0 ≤ N ^ (-2 + 7 / 4 * β) := Real.rpow_nonneg hN0.le _
  have hU0 : 0 ≤ U := by linarith
  have hCsK : 0 ≤ Real.sqrt κc * Cs := mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  calc envU Cg T n m * N ^ (-2 + 2 * β) * T.gaugeL Cg m + T.pl.sigmaFlat m * N ^
        (-2 + 7 / 4 * β) * T.gaugeL Cg m
      ≤ (U * N ^ (β / 8)) * N ^ (-2 + 2 * β) * T.gaugeL Cg m +
        (Real.sqrt κc * Cs * N ^ (3 / 2 * β)) * N ^ (-2 + 7 / 4 * β) * T.gaugeL Cg m :=
        add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right henv h22) hG0)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hσle h74) hG0)
    _ = U * ((N ^ (β / 8) * N ^ (-2 + 2 * β)) * T.gaugeL Cg m) + Real.sqrt κc * Cs *
        ((N ^ (3 / 2 * β) * N ^ (-2 + 7 / 4 * β)) * T.gaugeL Cg m) := by ring
    _ ≤ U * (N ^ (-2 + 4 * β) * T.gaugeL Cg m) + Real.sqrt κc * Cs *
        (N ^ (-2 + 4 * β) * T.gaugeL Cg m) :=
        add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA hG0) hU0)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB hG0) hCsK)
    _ = (U + Real.sqrt κc * Cs) * (N ^ (-2 + 4 * β) * T.gaugeL Cg m) := by ring

/-- Where the gauge exceeds `10 / ψ₀`, `σ_flat ≤ Kσ sqrt P N^(β/2)`. -/
theorem Snd_scale4_ring_aux_sigma_sharp {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {b : RingBaseParams g} (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) :
    ∃ Kσ : ℝ, 0 ≤ Kσ ∧ ∀ m, 1 ≤ m → 10 / T.pl.psi0 m ≤ T.gaugeL Cg m →
      T.pl.sigmaFlat m ≤ Kσ * Real.sqrt (T.gaugeL Cg m) * T.pl.N m ^ ((T.pl.P m).β / 2) := by
  have hκ := hT.kpos
  refine ⟨Real.sqrt (36.48 * κc) + T.pl.sigmaFlat 1 + T.pl.sigmaFlat 2,
    by have := Real.sqrt_nonneg (36.48 * κc); have := Real.sqrt_nonneg (κc * T.pl.Aflat 1);
        have := Real.sqrt_nonneg (κc * T.pl.Aflat 2)
       unfold TowerData.sigmaFlat; linarith, fun m hm hγ ↦ ?_⟩
  obtain ⟨hNe, -, -, -, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle m hm
  obtain ⟨-, -, hg1, _⟩ := Snd_scale4_ring_aux_gauge_ge' NStar Cr Cg K hK χ₀ hχ η T hT hCg m hm
  have hNleq : T.pl.N m = (T.pl.P m).N := by simp [TowerData.N, show m ≠ 0 by omega]
  have hN1 : 1 ≤ T.pl.N m := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hN0 : 0 < T.pl.N m := by linarith
  have hβ := (T.pl.P m).β_pos
  have hsqG1 : 1 ≤ Real.sqrt (T.gaugeL Cg m) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hg1
  have hNβ1 : 1 ≤ T.pl.N m ^ ((T.pl.P m).β / 2) := Real.one_le_rpow hN1 (by positivity)
  have hσ0 : ∀ i, 0 ≤ T.pl.sigmaFlat i := fun i ↦ Real.sqrt_nonneg _
  have hprod1 : 1 ≤ Real.sqrt (T.gaugeL Cg m) * T.pl.N m ^ ((T.pl.P m).β / 2) := by nlinarith
  rcases Nat.lt_or_ge m 3 with hlt | hge
  · have hσm : T.pl.sigmaFlat m ≤ T.pl.sigmaFlat 1 + T.pl.sigmaFlat 2 := by grind
    calc T.pl.sigmaFlat m = T.pl.sigmaFlat m * 1 := (mul_one _).symm
      _ ≤ (Real.sqrt (36.48 * κc) + T.pl.sigmaFlat 1 + T.pl.sigmaFlat 2) *
          (Real.sqrt (T.gaugeL Cg m) * T.pl.N m ^ ((T.pl.P m).β / 2)) :=
          mul_le_mul (by linarith [Real.sqrt_nonneg (36.48 * κc)]) hprod1 zero_le_one
            (by have := hσ0 1; have := hσ0 2; have := Real.sqrt_nonneg (36.48 * κc); linarith)
      _ = _ := by ring
  · obtain ⟨hA, hψpos, -⟩ := Snd_scale4_ring_aux_size3a NStar Cr Cg K hK χ₀ hχ η T hT
        (m - 1) (by omega)
    rw [show m - 1 + 1 = m by omega] at hA hψpos
    have hψeq : T.pl.psi0 m = (T.pl.P m).psi0 := rfl
    rw [← hNleq, ← hψeq] at hA
    rw [← hψeq] at hψpos
    have hinv : 1 / T.pl.psi0 m ≤ T.gaugeL Cg m / 10 := by grind
    have hAle : T.pl.Aflat m ≤ 36.48 * T.gaugeL Cg m * T.pl.N m ^ (T.pl.P m).β := by
      have hX0 : 0 ≤ 364.8 * T.pl.N m ^ (T.pl.P m).β := by positivity
      calc T.pl.Aflat m ≤ 364.8 * T.pl.N m ^ (T.pl.P m).β / T.pl.psi0 m := hA
        _ = (364.8 * T.pl.N m ^ (T.pl.P m).β) * (1 / T.pl.psi0 m) := by ring
        _ ≤ (364.8 * T.pl.N m ^ (T.pl.P m).β) * (T.gaugeL Cg m / 10) :=
          mul_le_mul_of_nonneg_left hinv hX0
        _ = 36.48 * T.gaugeL Cg m * T.pl.N m ^ (T.pl.P m).β := by ring
    have hsq : T.pl.sigmaFlat m ≤ Real.sqrt (36.48 * κc) * Real.sqrt (T.gaugeL Cg m) * T.pl.N m ^
        ((T.pl.P m).β / 2) := by
      unfold TowerData.sigmaFlat
      have h1 : κc * T.pl.Aflat m ≤
          (36.48 * κc) * T.gaugeL Cg m * (T.pl.N m ^ ((T.pl.P m).β / 2)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; push_cast
        rw [show (T.pl.P m).β / 2 * 2 = (T.pl.P m).β by ring]
        nlinarith [mul_le_mul_of_nonneg_left hAle hκ.le]
      calc Real.sqrt (κc * T.pl.Aflat m) ≤
            Real.sqrt ((36.48 * κc) * T.gaugeL Cg m *
              (T.pl.N m ^ ((T.pl.P m).β / 2)) ^ 2) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt (36.48 * κc) * Real.sqrt (T.gaugeL Cg m) * T.pl.N m ^ ((T.pl.P m).β / 2) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
                Real.sqrt_sq (Real.rpow_nonneg hN0.le _)]
    refine hsq.trans ?_
    exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith [hσ0 1, hσ0 2]) (Real.sqrt_nonneg _))
        (Real.rpow_nonneg hN0.le _)

/-- The growth displacement scale `SndGrow` is at most `Cδ N^(-2+4β) P` where the gauge exceeds
`10 / ψ₀`. -/
theorem Snd_le_scale4_grow_ring {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} {b : RingBaseParams g}
    (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (n : ℕ) :
    ∃ Cδ : ℝ, 0 ≤ Cδ ∧ ∀ m, 1 ≤ m → 10 / T.pl.psi0 m ≤ T.gaugeL Cg m →
      SndGrow Cg T n m ≤ Cδ * (T.pl.N m ^ (-2 + 4 * (T.pl.P m).β) * T.gaugeL Cg m) := by
  obtain ⟨Cδ, hCδ0, h⟩ : ∃ Cδ : ℝ, 0 ≤ Cδ ∧ ∀ m, 1 ≤ m → 10 / T.pl.psi0 m ≤ T.gaugeL Cg m →
        (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * T.pl.N m ^
          (-2 + 11 / 4 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2 ≤
          Cδ * (T.pl.N m ^ (-2 + 4 * (T.pl.P m).β) * T.gaugeL Cg m) := by
    have hκ := hT.kpos
    obtain ⟨U, hU1, hU⟩ := Snd_scale4_ring_aux_unit NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle n
    obtain ⟨Kσ, hKσ0, hKσ⟩ :=
      Snd_scale4_ring_aux_sigma_sharp NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle hCg
    refine ⟨U + Kσ, by positivity, fun m hm hγ ↦ ?_⟩
    obtain ⟨hNe, -, -, hP, -, -⟩ :=
      Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle m hm
    obtain ⟨-, -, hg1, hG0⟩ := Snd_scale4_ring_aux_gauge_ge' NStar Cr Cg K hK χ₀ hχ η T hT hCg m hm
    set N : ℝ := T.pl.N m
    set β : ℝ := (T.pl.P m).β
    set G : ℝ := T.gaugeL Cg m with hGdef
    have hβ := (T.pl.P m).β_pos
    have hβle := (T.pl.P m).β_le
    have hN1 : 1 ≤ N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
    have hN0 : 0 < N := by linarith
    have hGN : G ≤ N ^ (β / 4) := by rw [hGdef]; unfold TowerData.gaugeL; exact hP
    have henv : envU Cg T n m ≤ U * N ^ (β / 8) := by
      have := hU m hm 1 (by omega); rwa [pow_one] at this
    have hψle1 : T.pl.psi0 (m + 1) ≤ 1 := by
      have h :=
        (Tower.schedule_sizes_ring _ T Cg (m + 1) (hT.state (m + 1) (by omega))).1 (m + 1)
          (by omega) le_rfl
      linarith [h.2.1]
    have hσ0 : 0 ≤ T.pl.sigmaFlat m := Real.sqrt_nonneg _
    have hσ := hKσ m hm hγ
    have hsqG : Real.sqrt G ≤ N ^ (β / 8) := by
      calc Real.sqrt G ≤ Real.sqrt (N ^ (β / 4)) := Real.sqrt_le_sqrt hGN
        _ = N ^ (β / 8) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le]; congr 1; ring
    have hψσ : T.pl.psi0 (m + 1) * T.pl.sigmaFlat m ≤ Kσ * N ^ (β / 8) * N ^ (β / 2) := by
      calc T.pl.psi0 (m + 1) * T.pl.sigmaFlat m ≤
            1 * T.pl.sigmaFlat m := mul_le_mul_of_nonneg_right hψle1 hσ0
        _ = T.pl.sigmaFlat m := one_mul _
        _ ≤ Kσ * Real.sqrt G * N ^ (β / 2) := hσ
        _ ≤ Kσ * N ^ (β / 8) * N ^ (β / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqG hKσ0)
              (Real.rpow_nonneg hN0.le _)
    have hX0 : 0 ≤ N ^ (-2 + 11 / 4 * β) := Real.rpow_nonneg hN0.le _
    have hG2 : G ^ 2 ≤ N ^ (β / 4) * G := by rw [sq]; exact mul_le_mul_of_nonneg_right hGN hG0
    have hA : N ^ (β / 8) * N ^ (-2 + 11 / 4 * β) * N ^ (β / 4) ≤ N ^ (-2 + 4 * β) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; exact Real.rpow_le_rpow_of_exponent_le
          hN1 (by nlinarith)
    have hB : N ^ (β / 8) * N ^ (β / 2) * N ^ (-2 + 11 / 4 * β) * N ^ (β / 4) ≤
        N ^ (-2 + 4 * β) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0];
          exact Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith)
    have hU0 : 0 ≤ U := by linarith
    calc (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * N ^ (-2 + 11 / 4 * β) * G ^ 2
        ≤ (U * N ^ (β / 8) + Kσ * N ^ (β / 8) * N ^ (β / 2)) * N ^ (-2 + 11 / 4 * β) *
          (N ^ (β / 4) * G) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (add_le_add henv hψσ) hX0) hG2 (pow_nonneg hG0 2)
            (mul_nonneg (by positivity) hX0)
      _ = U * (N ^ (β / 8) * N ^ (-2 + 11 / 4 * β) * N ^ (β / 4)) * G +
          Kσ * (N ^ (β / 8) * N ^ (β / 2) * N ^ (-2 + 11 / 4 * β) * N ^ (β / 4)) * G := by ring
      _ ≤ U * N ^ (-2 + 4 * β) * G + Kσ * N ^ (-2 + 4 * β) * G :=
          add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hU0) hG0)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hKσ0) hG0)
      _ = (U + Kσ) * (N ^ (-2 + 4 * β) * G) := by ring
  exact ⟨Cδ, hCδ0, fun m hm hγ ↦ by unfold SndGrow Rnd; exact h m hm hγ⟩

/-- The slow rates `varpiS k` are at most `Cϖ Rnd (k + 1)`. -/
theorem varpiS_le_Rnd (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (n : ℕ) :
    ∃ Cϖ : ℝ, 0 ≤ Cϖ ∧ ∀ k, 1 ≤ k → T.pl.varpiS k ≤ Cϖ * Rnd Cg T n (k + 1) := by
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  obtain ⟨C₁, hC₁⟩ := hFS.sigma_psi
  obtain ⟨q, hq0, hq1, hlad⟩ := hFS.varpi_ladder
  refine ⟨max 1 C₁, by positivity, fun k hk ↦ ?_⟩
  have hm : 1 ≤ k + 1 := by omega
  have hIm : T.pl.t (k + 1) ∈ T.pl.I (k + 1) := ⟨le_rfl, (hSF.t_strictMono (Nat.lt_succ_self _)).le⟩
  obtain ⟨-, -, hst, -, -⟩ := hT.older (k + 1) hm (T.pl.t (k + 1)) hIm (k + 1) hm le_rfl
  obtain ⟨R, -, -, Kc, hH, -, -⟩ := hst
  have hNm : T.pl.N (k + 1) = (T.pl.P (k + 1)).N := by simp [TowerData.N]
  have hNe : Real.exp 1 ≤ T.pl.N (k + 1) := by rw [hNm]; exact hH.gauge.N_ge
  have hN1 : 1 ≤ T.pl.N (k + 1) := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hNk0 : 0 ≤ T.pl.N k := by
    rcases Nat.eq_zero_or_pos k with rfl | _
    · simp only [TowerData.N, ↓reduceIte]; exact le_of_lt T.pl.base.N0_pos
    · have : T.pl.N k = (T.pl.P k).N := by simp [TowerData.N, show k ≠ 0 by omega]
      rw [this]; unfold Layer.LayerParams.N; exact (Real.exp_pos _).le
  have henv0 : 0 ≤ envU Cg T n (k + 1) := by
    unfold envU
    have hK0 : 0 ≤ Layer.Kreg n (T.pl.P (k + 1)).β := by unfold Layer.Kreg; positivity
    have : (k + 1 - 1 : ℕ) = k := by omega
    rw [this]
    exact mul_nonneg (mul_nonneg hK0 (Real.rpow_nonneg (Real.log_nonneg hN1) _)) (pow_nonneg hNk0 3)
  have hσ0 : 0 ≤ T.pl.sigmaFlat (k + 1) := Real.sqrt_nonneg _
  have hψ0 : 0 ≤ T.pl.psi0 (k + 2) := (hFS.pos (k + 1)).1.le
  have hstep : T.pl.varpiS k ≤ T.pl.varpiS (k + 1) :=
    (hlad k).trans (by nlinarith [(hFS.pos (k + 1)).2])
  have h2 : T.pl.varpiS (k + 1) ≤ max 1 C₁ * (T.pl.psi0 (k + 2) * T.pl.sigmaFlat (k + 1)) := by
    calc T.pl.varpiS (k + 1) ≤
          C₁ * T.pl.sigmaFlat (k + 1) * T.pl.psi0 (k + 1 + 1) := (hC₁ (k + 1)).2
      _ = C₁ * (T.pl.psi0 (k + 2) * T.pl.sigmaFlat (k + 1)) := by ring
      _ ≤ max 1 C₁ * (T.pl.psi0 (k + 2) * T.pl.sigmaFlat (k + 1)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hψ0 hσ0)
  calc T.pl.varpiS k ≤ max 1 C₁ * (T.pl.psi0 (k + 2) * T.pl.sigmaFlat (k + 1)) := hstep.trans h2
    _ ≤ max 1 C₁ * Rnd Cg T n (k + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        change T.pl.psi0 (k + 2) * T.pl.sigmaFlat (k + 1) ≤ envU Cg T n (k + 1) +
            T.pl.psi0 (k + 1 + 1) * T.pl.sigmaFlat (k + 1)
        linarith

/-- The base slow rate `varpiS 0` is at most `C envU 1`. -/
theorem varpiS_zero_le_envU (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ T.pl.varpiS 0 ≤ C * envU Cg T n 1 := by
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hϖ0 : 0 < T.pl.varpiS 0 := (hFS.pos 0).2
  have hIm : T.pl.t 1 ∈ T.pl.I 1 := ⟨le_rfl, (hSF.t_strictMono (Nat.lt_succ_self _)).le⟩
  obtain ⟨-, -, hst, -, -⟩ := hT.older 1 le_rfl (T.pl.t 1) hIm 1 le_rfl le_rfl
  obtain ⟨R, -, -, Kc, hH, -, -⟩ := hst
  have hNm : T.pl.N 1 = (T.pl.P 1).N := by simp [TowerData.N]
  have hNe : Real.exp 1 ≤ T.pl.N 1 := by rw [hNm]; exact hH.gauge.N_ge
  have hlog : 0 < Real.log (T.pl.N 1) :=
    Real.log_pos (lt_of_lt_of_le (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe)
  have hN0 : 0 < T.pl.N 0 := by simp only [TowerData.N, ↓reduceIte]; exact T.pl.base.N0_pos
  have henv : 0 < envU Cg T n 1 := by
    unfold envU
    have hK0 : 0 < Layer.Kreg n (T.pl.P 1).β := by unfold Layer.Kreg; positivity
    have : (1 - 1 : ℕ) = 0 := rfl
    rw [this]
    exact mul_pos (mul_pos hK0 (Real.rpow_pos_of_pos hlog _)) (pow_pos hN0 3)
  refine ⟨T.pl.varpiS 0 / envU Cg T n 1, div_nonneg hϖ0.le henv.le, le_of_eq ?_⟩
  rw [div_mul_cancel₀ _ henv.ne']

/-- The one-sided derivative of a path smooth on `[0, H]` is smooth on `[0, τ]` for `τ < H`. -/
private theorem fanBridge_base_jointSmooth_aux_derivWithin_Ici {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (xc : ℝ → F)
    (H τ : ℝ) (h0 : 0 < H) (hτ : τ < H) (hxc : ContDiffOn ℝ ∞ xc (Icc 0 H)) :
    ContDiffOn ℝ ∞ (fun s ↦ derivWithin xc (Ici 0) s) (Icc 0 τ) := by
  have hU : UniqueDiffOn ℝ (Icc 0 H) := uniqueDiffOn_Icc h0
  have hd := ((contDiffOn_infty_iff_derivWithin hU).1 hxc).2
  refine (hd.mono (Icc_subset_Icc_right hτ.le)).congr fun s hs ↦ ?_
  apply derivWithin_congr_set
  filter_upwards [Iio_mem_nhds (lt_of_le_of_lt hs.2 hτ)] with u hu
  apply propext
  exact ⟨fun h ↦ ⟨h, (mem_Iio.1 hu).le⟩, fun h ↦ h.1⟩

/-- Spatial partials of a jointly smooth family are jointly smooth. -/
theorem fanBridge_base_jointSmooth_aux_pd_slice (G : ℝ → R2 → ℝ) (a b : ℝ)
    (hG : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ G z.1 z.2) (Icc a b ×ˢ univ)) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pd i (G z.1) z.2) (Icc a b ×ˢ univ) := by
  have h := (Kit.fderiv_slice_contDiffOn G a b hG).2
  unfold pd
  exact h.clm_apply contDiffOn_const

/-- A smooth function equal to `1 / (r₀ + y 1)` on the disc of radius `ℓ`. -/
private theorem fanBridge_base_jointSmooth_aux_invRad (r₀ ℓ : ℝ) (hℓ : 0 < ℓ) (hℓr : 3 * ℓ < r₀) :
    ∃ ρ : R2 → ℝ, ContDiff ℝ ∞ ρ ∧ ∀ y : R2, ‖y‖ ≤ ℓ → ρ y = (r₀ + y 1)⁻¹ := by
  let χ : ContDiffBump (0 : R2) := ⟨ℓ, 2 * ℓ, hℓ, by linarith⟩
  refine ⟨fun y ↦ χ y * (r₀ + y 1)⁻¹, ?_, fun y hy ↦ ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : ‖y‖ < 3 * ℓ
    · have h1 : y 1 ≥ -‖y‖ := by
        have := PiLp.norm_apply_le y 1
        rw [Real.norm_eq_abs] at this
        linarith [neg_abs_le (y 1)]
      have hne : r₀ + y 1 ≠ 0 := by linarith
      have hproj : ContDiffAt ℝ ∞ (fun y : R2 ↦ r₀ + y 1) y :=
        contDiffAt_const.add ((EuclideanSpace.proj (𝕜 := ℝ)
          (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.contDiffAt)
      exact (χ.contDiff.contDiffAt).mul (hproj.inv hne)
    · push Not at hy
      have hzero : (fun y : R2 ↦ χ y * (r₀ + y 1)⁻¹) =ᶠ[𝓝 y] fun _ ↦ 0 := by
        have hopen : IsOpen {z : R2 | 2 * ℓ < ‖z‖} := isOpen_lt continuous_const continuous_norm
        filter_upwards [hopen.mem_nhds (show 2 * ℓ < ‖y‖ by linarith)] with z hz
        have : χ z = 0 := χ.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_lt hz)
        simp [this]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hzero
  · have : χ y = 1 := χ.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact hy)
    simp [this]

/-- Partial derivatives commute with translation. -/
private theorem fanBridge_base_jointSmooth_aux_pd_shift (h : R2 → ℝ) (v : R2) (i : Fin 2) :
    pd i (fun y ↦ h (y + v)) = fun y ↦ pd i h (y + v) := PDE.partialDeriv_comp_add_right i h v

/-- Partials vanish near a point where the function vanishes nearby. -/
private theorem fanBridge_base_jointSmooth_aux_pd_zero (h : R2 → ℝ) (y : R2)
    (hz : h =ᶠ[𝓝 y] fun _ ↦ 0) (i : Fin 2) :
    pd i h =ᶠ[𝓝 y] fun _ ↦ 0 :=
  (hz.partialDeriv i).trans (.of_eq (funext fun _ ↦ partialDeriv_const 0))

/-- Every time before `Tstar` is before some stage time. -/
theorem fanBridge_base_jointSmooth_aux_horizon (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) (τ : ℝ) (hτ : τ ∈ Ico 0 T.pl.Tstar) :
    ∃ n : ℕ, τ < T.pl.t (n + 1) := by
  have hex : ∃ k : ℕ, τ < T.pl.t k := by
    by_cases hb : BddAbove (Set.range T.pl.t)
    · exact (lt_ciSup_iff hb).1 hτ.2
    · exfalso
      have h0 : T.pl.Tstar = 0 := Real.iSup_of_not_bddAbove hb
      have := hτ.2; rw [h0] at this; linarith [hτ.1]
  obtain ⟨k, hk⟩ := hex
  have ht0 : T.pl.t 0 = 0 := (hT.state 1 le_rfl).1.t_zero
  have hk1 : k ≠ 0 := by grind
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk1
  exact ⟨n, hk⟩

/-- The base layer swirl, vorticity and velocity are jointly smooth in time and space up to any
`τ < Tstar`, the velocity on the half-plane at distance more than `r₀ / 4` from the axis. -/
theorem fanBridge_base_jointSmooth (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (τ : ℝ) (hτ0 : 0 < τ) (hτ : τ < T.pl.Tstar) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.θL 0 z.1 z.2) (Icc 0 τ ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.omL 0 z.1 z.2) (Icc 0 τ ×ˢ univ) ∧
    ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.uL 0 z.1 z.2 i)
      (Icc 0 τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) := by
  obtain ⟨n, hτH⟩ := fanBridge_base_jointSmooth_aux_horizon NStar Cr Cg T hT τ ⟨hτ0.le, hτ⟩
  set H := T.pl.t (n + 1)
  have hH0 : 0 < H := hτ0.trans hτH
  have hxc : ContDiffOn ℝ ∞ T.xc (Icc 0 H) := (hT.state (n + 1) (by omega)).1.xc_smooth
  obtain ⟨hD, hrun⟩ := hT.run (n + 1) (by omega)
  have hmono : H ≤ T.pl.t (n + 1 + 1) :=
    (hT.state (n + 2) (by omega)).1.t_mono.monotoneOn (show n + 1 ∈ {i | i ≤ n + 2} by simp)
      (show n + 1 + 1 ∈ {i | i ≤ n + 2} by simp) (by omega)
  have hψ : ContDiffOn ℝ ∞ T.pl.ψ (Icc 0 H) := hrun.smooth.mono (Icc_subset_Icc_right hmono)
  have hψτ : ContDiffOn ℝ ∞ T.pl.ψ (Icc 0 τ) := hψ.mono (Icc_subset_Icc_right hτH.le)
  have hxcτ : ContDiffOn ℝ ∞ T.xc (Icc 0 τ) := hxc.mono (Icc_subset_Icc_right hτH.le)
  have hℓ := b.ell0_pos
  have hℓr : 3 * b.ell0 < g.r₀ := by linarith [b.ell0_le, g.R₀_le, g.r₀_pos, g.R₀_pos]
  obtain ⟨ρ, hρs, hρeq⟩ := fanBridge_base_jointSmooth_aux_invRad g.r₀ b.ell0 hℓ hℓr
  have hfr : ContDiffOn ℝ ∞ (fun s ↦ frameE2 (T.pl.ψ s)) (Icc 0 τ) := by
    unfold frameE2
    exact ((hψτ.sin).neg.smul contDiffOn_const).add (hψτ.cos.smul contDiffOn_const)
  have hdxc : ContDiffOn ℝ ∞ (fun s ↦ derivWithin T.xc (Ici 0) s) (Icc 0 τ) :=
    fanBridge_base_jointSmooth_aux_derivWithin_Ici T.xc H τ hH0 hτH hxc
  have hc : ContDiffOn ℝ ∞ T.basePhaseOff (Icc 0 τ) := by
    have hg : ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (T.pl.xiN 0 s) (T.xcDot s)) (Icc 0 τ) := by
      have : (fun s ↦ inner ℝ (T.pl.xiN 0 s) (T.xcDot s)) =
          fun s ↦ inner ℝ (frameE2 (T.pl.ψ s)) (derivWithin T.xc (Ici 0) s) := by rfl
      rw [this]; exact hfr.inner ℝ hdxc
    exact nbg_kappaC_close_ring_aux_primitive _ 0 τ hτ0 hg
  have hOm : ContDiffOn ℝ ∞ T.pl.Om0 (Icc 0 τ) := by
    unfold Tower.TowerData.Om0
    exact contDiffOn_const.mul (nbg_kappaC_close_ring_aux_primitive _ 0 τ hτ0 hψτ.sin)
  have hS1 : ∀ z ∈ Icc 0 τ ×ˢ (univ : Set R2), z.1 ∈ Icc 0 τ := fun z hz ↦ hz.1
  have hxcS : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.xc z.1) (Icc 0 τ ×ˢ univ) :=
    hxcτ.comp contDiffOn_fst hS1
  have hcS : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.basePhaseOff z.1) (Icc 0 τ ×ˢ univ) :=
    hc.comp contDiffOn_fst hS1
  have hOmS : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.Om0 z.1) (Icc 0 τ ×ˢ univ) :=
    hOm.comp contDiffOn_fst hS1
  have hfrS : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ frameE2 (T.pl.ψ z.1)) (Icc 0 τ ×ˢ univ) :=
    hfr.comp contDiffOn_fst hS1
  have hyS : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ z.2 + T.xc z.1) (Icc 0 τ ×ˢ univ) :=
    contDiffOn_snd.add hxcS
  have hf : ContDiff ℝ ∞ Pr.f := Pr.hf.smooth.smooth
  have hFS : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Pr.f (b.ell0⁻¹ • (z.2 + T.xc z.1)))
      (Icc 0 τ ×ˢ univ) :=
    hf.comp_contDiffOn (hyS.const_smul b.ell0⁻¹)
  have hargS : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      T.pl.base.N0 * (inner ℝ (T.pl.xiN 0 z.1) z.2 + T.basePhaseOff z.1))
      (Icc 0 τ ×ˢ univ) := by
    have : (fun z : ℝ × R2 ↦ T.pl.base.N0 * (inner ℝ (T.pl.xiN 0 z.1) z.2 + T.basePhaseOff z.1)) =
        fun z : ℝ × R2 ↦ T.pl.base.N0 *
          (inner ℝ (frameE2 (T.pl.ψ z.1)) z.2 + T.basePhaseOff z.1) := by
      rfl
    rw [this]
    exact contDiffOn_const.mul ((hfrS.inner ℝ contDiffOn_snd).add hcS)
  have hlay : ∀ t, 0 ≤ t → ∀ x : R2,
      T.pl.θL 0 t x = T.pl.base.Theta0 *
        Real.sin (T.pl.base.N0 * (inner ℝ (T.pl.xiN 0 t) x + T.basePhaseOff t)) *
          Pr.f (b.ell0⁻¹ • (x + T.xc t)) ∧
      T.pl.uL 0 t x = vOfPsi g (fun y ↦ T.pl.Om0 t / T.pl.base.N0 ^ 2 * g.r₀ *
          Real.cos (T.pl.base.N0 * (inner ℝ (T.pl.xiN 0 t) (y - T.xc t) + T.basePhaseOff t)) *
            Pr.f (b.ell0⁻¹ • y))
          (x + T.xc t) ∧
      T.pl.omL 0 t x = -(g.rad (x + T.xc t))⁻¹ * opL g (fun y ↦
        T.pl.Om0 t / T.pl.base.N0 ^ 2 * g.r₀ *
          Real.cos (T.pl.base.N0 * (inner ℝ (T.pl.xiN 0 t) (y - T.xc t) + T.basePhaseOff t)) *
            Pr.f (b.ell0⁻¹ • y))
          (x + T.xc t) := by
    intro t ht x
    have h := hT.base.layer0 t ht
    dsimp only at h
    obtain ⟨h1, h2, h3⟩ := h
    have e1 := h1 (x + T.xc t)
    have e2 := h2 (x + T.xc t)
    have e3 := h3 (x + T.xc t)
    simp only [add_sub_cancel_right] at e1 e2 e3
    exact ⟨e1, e2, e3⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → R2 → ℝ, Φ = fun t x ↦ T.pl.Om0 t / T.pl.base.N0 ^ 2 * g.r₀ *
      Real.cos (T.pl.base.N0 * (inner ℝ (T.pl.xiN 0 t) x + T.basePhaseOff t)) *
        Pr.f (b.ell0⁻¹ • (x + T.xc t)) := ⟨_, rfl⟩
  have hΨΦ : ∀ t, (fun y ↦ T.pl.Om0 t / T.pl.base.N0 ^ 2 * g.r₀ *
      Real.cos (T.pl.base.N0 * (inner ℝ (T.pl.xiN 0 t) (y - T.xc t) + T.basePhaseOff t)) *
        Pr.f (b.ell0⁻¹ • y)) =
      fun y ↦ Φ t (y + -T.xc t) := by
    intro t; funext y; simp only [hΦ, ← sub_eq_add_neg, sub_add_cancel]
  have hΦS : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Φ z.1 z.2) (Icc 0 τ ×ˢ univ) := by
    simp only [hΦ]
    exact (((hOmS.div_const _).mul contDiffOn_const).mul hargS.cos).mul hFS
  have hΦ1 : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pd i (Φ z.1) z.2) (Icc 0 τ ×ˢ univ) :=
    fun i ↦ fanBridge_base_jointSmooth_aux_pd_slice Φ 0 τ hΦS i
  have hΦ2 : ∀ i j : Fin 2,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pd j (pd i (Φ z.1)) z.2) (Icc 0 τ ×ˢ univ) :=
    fun i j ↦ fanBridge_base_jointSmooth_aux_pd_slice (fun t x ↦ pd i (Φ t) x) 0 τ (hΦ1 i) j
  have hρS : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ρ (z.2 + T.xc z.1)) (Icc 0 τ ×ˢ univ) :=
    hρs.comp_contDiffOn hyS
  have hΦzero : ∀ t (x : R2), b.ell0 ≤ ‖x + T.xc t‖ → Φ t =ᶠ[𝓝 x] fun _ ↦ 0 := by
    intro t x hx
    have hnot : b.ell0⁻¹ • (x + T.xc t) ∉ tsupport Pr.f := by
      intro hmem
      have := Pr.hf.smooth.support_subset hmem
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hℓ)] at this
      rw [inv_mul_lt_iff₀ hℓ] at this
      linarith
    have hev : Pr.f =ᶠ[𝓝 (b.ell0⁻¹ • (x + T.xc t))] fun _ ↦ 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hnot
    have hcn : Continuous (fun y : R2 ↦ b.ell0⁻¹ • (y + T.xc t)) := by fun_prop
    have hcont : Tendsto (fun y : R2 ↦ b.ell0⁻¹ • (y + T.xc t)) (𝓝 x)
        (𝓝 (b.ell0⁻¹ • (x + T.xc t))) :=
      hcn.continuousAt.tendsto
    have hev' := hev.comp_tendsto hcont
    filter_upwards [hev'] with y hy
    simp only [Function.comp] at hy
    simp only [hΦ, hy, mul_zero]
  have hkey : ∀ t (x : R2) (i j : Fin 2),
      (g.rad (x + T.xc t))⁻¹ * pd i (Φ t) x = ρ (x + T.xc t) * pd i (Φ t) x ∧
      (g.rad (x + T.xc t))⁻¹ * pd j (pd i (Φ t)) x = ρ (x + T.xc t) * pd j (pd i (Φ t)) x := by
    intro t x i j
    by_cases hx : ‖x + T.xc t‖ ≤ b.ell0
    · have : ρ (x + T.xc t) = (g.rad (x + T.xc t))⁻¹ := by
        rw [hρeq _ hx]; rfl
      rw [this]; exact ⟨rfl, rfl⟩
    · push Not at hx
      have h0 := fanBridge_base_jointSmooth_aux_pd_zero (Φ t) x (hΦzero t x hx.le) i
      have h1 : pd i (Φ t) x = 0 := by simpa using h0.eq_of_nhds
      have h2 : pd j (pd i (Φ t)) x = 0 := by
        simpa using (fanBridge_base_jointSmooth_aux_pd_zero _ x h0 j).eq_of_nhds
      rw [h1, h2]; simp
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · have hG : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.base.Theta0 *
        Real.sin (T.pl.base.N0 * (inner ℝ (T.pl.xiN 0 z.1) z.2 + T.basePhaseOff z.1)) *
          Pr.f (b.ell0⁻¹ • (z.2 + T.xc z.1)))
        (Icc 0 τ ×ˢ univ) := (contDiffOn_const.mul hargS.sin).mul hFS
    exact hG.congr fun z hz ↦ (hlay z.1 hz.1.1 z.2).1
  · have hG : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ -(ρ (z.2 + T.xc z.1)) *
        (pd 1 (pd 1 (Φ z.1)) z.2 - ρ (z.2 + T.xc z.1) * pd 1 (Φ z.1) z.2 + pd 0 (pd 0 (Φ z.1)) z.2))
        (Icc 0 τ ×ˢ univ) := hρS.neg.mul (((hΦ2 1 1).sub (hρS.mul (hΦ1 1))).add (hΦ2 0 0))
    refine hG.congr fun z hz ↦ ?_
    obtain ⟨t, x⟩ := z
    have ht : 0 ≤ t := hz.1.1
    change T.pl.omL 0 t x = -(ρ (x + T.xc t)) *
        (pd 1 (pd 1 (Φ t)) x - ρ (x + T.xc t) * pd 1 (Φ t) x + pd 0 (pd 0 (Φ t)) x)
    rw [(hlay t ht x).2.2, hΨΦ t]
    unfold opL Ring3D.Lop
    rw [fanBridge_base_jointSmooth_aux_pd_shift (Φ t) (-T.xc t) 1,
        fanBridge_base_jointSmooth_aux_pd_shift (Φ t) (-T.xc t) 0,
      fanBridge_base_jointSmooth_aux_pd_shift _ (-T.xc t) 1,
        fanBridge_base_jointSmooth_aux_pd_shift _ (-T.xc t) 0]
    simp only [add_neg_cancel_right]
    have e1 := (hkey t x 1 1).2
    have e2 := (hkey t x 1 1).1
    have e3 := (hkey t x 0 0).2
    change -(g.rad (x + T.xc t))⁻¹ *
        (pd 1 (pd 1 (Φ t)) x - (Ring3D.rr g.r₀ (x + T.xc t))⁻¹ *
          pd 1 (Φ t) x + pd 0 (pd 0 (Φ t)) x) = _
    have hr : (Ring3D.rr g.r₀ (x + T.xc t))⁻¹ = (g.rad (x + T.xc t))⁻¹ := rfl
    rw [hr]
    linear_combination (-1 : ℝ) * e1 - e3 + ((g.rad (x + T.xc t))⁻¹ + ρ (x + T.xc t)) * e2
  · have hG : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        (-(ρ (z.2 + T.xc z.1)) • (-(pd 1 (Φ z.1) z.2) • (e 0 : R2) +
          (pd 0 (Φ z.1) z.2) • (e 1 : R2))) i)
        (Icc 0 τ ×ˢ univ) := by fun_prop
    refine (hG.mono (Set.prod_mono le_rfl (subset_univ _))).congr fun z hz ↦ ?_
    obtain ⟨t, x⟩ := z
    have ht : 0 ≤ t := hz.1.1
    change T.pl.uL 0 t x i =
        (-(ρ (x + T.xc t)) • (-(pd 1 (Φ t) x) • (e 0 : R2) + (pd 0 (Φ t) x) • (e 1 : R2))) i
    rw [(hlay t ht x).2.1, hΨΦ t]
    unfold vOfPsi Ring3D.streamVel perpGrad
    rw [fanBridge_base_jointSmooth_aux_pd_shift (Φ t) (-T.xc t) 1,
        fanBridge_base_jointSmooth_aux_pd_shift (Φ t) (-T.xc t) 0]
    simp only [add_neg_cancel_right]
    have k1 := (hkey t x 1 1).1
    have k0 := (hkey t x 0 0).1
    have hr : (Ring3D.rr g.r₀ (x + T.xc t))⁻¹ = (g.rad (x + T.xc t))⁻¹ := rfl
    rw [hr, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    simp only [neg_mul, mul_neg, k1, k0]

/-- The stage times are strictly increasing. -/
private theorem fanBridge_bg_coeff_smooth_s_cyl_8_aux_tlt (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (j : ℕ) :
    T.pl.t j < T.pl.t (j + 1) :=
  (hT.state (j + 1) (by omega)).1.t_mono (show j ∈ {i | i ≤ j + 1} from Nat.le_succ j)
    (show j + 1 ∈ {i | i ≤ j + 1} from le_refl (j + 1)) (Nat.lt_succ_self j)

/-- ψ is smooth on `[0, τ]` for `τ < Tstar`. -/
theorem fanBridge_bg_coeff_smooth_s_cyl_8_aux_psi_smooth (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (τ : ℝ) (hτ : τ < T.pl.Tstar) : ContDiffOn ℝ ∞ T.pl.ψ (Icc 0 τ) := by
  obtain ⟨hbdd, -, -⟩ := Tstar_finite NStar Cr Cg T hT
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, τ < T.pl.t k₀ := by
    unfold Tower.TowerData.Tstar at hτ; exact (lt_ciSup_iff hbdd).1 hτ
  have hmono := fanBridge_bg_coeff_smooth_s_cyl_8_aux_mono NStar Cr Cg K hK χ₀ hχ η T hT
  obtain ⟨hD, hrun⟩ := hT.run (k₀ + 1) (by omega)
  exact hrun.smooth.mono (Icc_subset_Icc le_rfl (hk₀.le.trans (hmono (by omega))))

/-- ψ' is smooth on `[0, T₂]` and equals its derivative within `[0, T₂]`. -/
theorem fanBridge_bg_coeff_smooth_s_cyl_8_aux_steer (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (T₂ : ℝ) (hT0 : 0 < T₂) (hT₂ : T₂ < T.pl.Tstar) :
    ContDiffOn ℝ ∞ (derivWithin T.pl.ψ (Icc 0 T₂)) (Icc 0 T₂) ∧
    ∀ s ∈ Ico 0 T₂, deriv T.pl.ψ s = derivWithin T.pl.ψ (Icc 0 T₂) s := by
  have hψ := fanBridge_bg_coeff_smooth_s_cyl_8_aux_psi_smooth NStar Cr Cg K hK χ₀ hχ η T hT T₂ hT₂
  have hU : UniqueDiffOn ℝ (Icc 0 T₂) := uniqueDiffOn_Icc hT0
  refine ⟨((contDiffOn_infty_iff_derivWithin hU).1 hψ).2, fun s hs ↦ ?_⟩
  rcases eq_or_lt_of_le hs.1 with h0 | hpos
  · subst h0
    have ht1 : 0 < T.pl.t 1 := by
      have h := (hT.state 1 le_rfl).1.t_mono (show (0 : ℕ) ∈ {i | i ≤ 1} by simp)
        (show 1 ∈ {i | i ≤ 1} by simp) (by omega)
      rwa [(hT.state 1 le_rfl).1.t_zero] at h
    have hrest := hT.base.rest.2
    have hgerm : derivWithin T.pl.ψ (Icc 0 T₂) 0 = derivWithin T.pl.ψ (Icc 0 (T.pl.t 1)) 0 := by
      apply derivWithin_congr_set
      filter_upwards [Iio_mem_nhds (lt_min hT0 ht1)] with s hs
      apply propext
      show s ∈ Icc 0 T₂ ↔ s ∈ Icc 0 (T.pl.t 1)
      have hs' := lt_min_iff.1 (mem_Iio.1 hs)
      exact ⟨fun h ↦ ⟨h.1, hs'.2.le⟩, fun h ↦ ⟨h.1, hs'.1.le⟩⟩
    rw [hgerm, hrest]
    by_cases hd : DifferentiableAt ℝ T.pl.ψ 0
    · rw [← hd.derivWithin (uniqueDiffOn_Icc ht1 0 ⟨le_rfl, ht1.le⟩), hrest]
    · exact deriv_zero_of_not_differentiableAt hd
  · have hd : DifferentiableAt ℝ T.pl.ψ s :=
      ((hψ.differentiableOn (by simp)) s ⟨hs.1, hs.2.le⟩).differentiableAt (Icc_mem_nhds hpos hs.2)
    exact (hd.derivWithin (hU s ⟨hs.1, hs.2.le⟩)).symm

/-- A jointly smooth velocity family has a smooth derivative at 0. -/
private theorem fanBridge_bg_coeff_smooth_s_cyl_8_aux_locD {a b : ℝ} {U : Set R2} (hU : IsOpen U)
    (h0 : (0 : R2) ∈ U)
    (gU : ℝ → R2 → R2) (hg : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ gU z.1 z.2) (Icc a b ×ˢ U)) :
    (∀ s ∈ Icc a b, DifferentiableAt ℝ (gU s) 0) ∧
    ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (gU s) 0) (Icc a b) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU 0 h0
  let ρ : ContDiffBump (0 : R2) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hρs : tsupport (ρ : R2 → ℝ) ⊆ U := by
    rw [ρ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change ε / 2 < ε; linarith)).trans hball
  set G : ℝ → R2 → R2 := fun s x ↦ (ρ : R2 → ℝ) x • gU s x with hG
  have hGsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ G z.1 z.2) (Icc a b ×ˢ univ) := by
    intro z hz
    by_cases hx : z.2 ∈ U
    · have hnh : Icc a b ×ˢ U ∈ 𝓝[Icc a b ×ˢ univ] z := by
        have h1 : (univ : Set ℝ) ×ˢ U ∈ 𝓝 z := prod_mem_nhds univ_mem (hU.mem_nhds hx)
        have h2 : Icc a b ×ˢ (univ : Set R2) ∈ 𝓝[Icc a b ×ˢ univ] z := self_mem_nhdsWithin
        exact Filter.mem_of_superset (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds h1) h2)
          (fun w hw ↦ ⟨hw.2.1, hw.1.2⟩)
      have h1 : ContDiffWithinAt ℝ ∞ (fun z : ℝ × R2 ↦ gU z.1 z.2) (Icc a b ×ˢ univ) z :=
        (hg z ⟨hz.1, hx⟩).mono_of_mem_nhdsWithin hnh
      have h2 : ContDiffWithinAt ℝ ∞ (fun z : ℝ × R2 ↦ (ρ : R2 → ℝ) z.2) (Icc a b ×ˢ univ) z :=
        (ρ.contDiff.comp contDiff_snd).contDiffAt.contDiffWithinAt
      exact h2.smul h1
    · have hx' : z.2 ∉ tsupport (ρ : R2 → ℝ) := fun h' ↦ hx (hρs h')
      have hev : (fun z : ℝ × R2 ↦ G z.1 z.2) =ᶠ[𝓝 z] fun _ ↦ 0 := by
        have ho : IsOpen ((tsupport (ρ : R2 → ℝ))ᶜ) := (isClosed_tsupport _).isOpen_compl
        filter_upwards [(continuous_snd.isOpen_preimage _ ho).mem_nhds hx'] with w hw
        simp only [hG, image_eq_zero_of_notMem_tsupport hw, zero_smul]
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  obtain ⟨hGd, hGf⟩ := Kit.fderiv_slice_contDiffOn G a b hGsm
  have hagree : ∀ s, G s =ᶠ[𝓝 0] gU s := by
    intro s
    filter_upwards [Metric.ball_mem_nhds (0 : R2) (show (0 : ℝ) < ε / 4 by positivity)] with y hy
    simp only [hG, ρ.one_of_mem_closedBall
        (Metric.mem_closedBall.2 (le_of_lt (Metric.mem_ball.1 hy))), one_smul]
  have hline : ContDiffOn ℝ ∞ (fun s : ℝ ↦ ((s, (0 : R2)) : ℝ × R2)) (Icc a b) :=
    contDiffOn_id.prodMk contDiffOn_const
  have hlineM : MapsTo (fun s : ℝ ↦ ((s, (0 : R2)) : ℝ × R2)) (Icc a b) (Icc a b ×ˢ univ) :=
    fun s hs ↦ ⟨hs, mem_univ _⟩
  refine ⟨fun s hs ↦ ?_, ((hGf.comp hline hlineM).congr fun s _ ↦ ?_)⟩
  · exact ((hGd s hs 0).congr_of_eventuallyEq (hagree s).symm).differentiableAt
  · change fderiv ℝ (gU s) 0 = fderiv ℝ (G s) 0
    exact ((hagree s).fderiv_eq).symm

/-- The background gradients `D` and `G` of each layer are smooth in time along the stage. -/
theorem fanBridge_bg_coeff_smooth (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (hNcutR : ∀ β : ℝ, 0 < β →
      Classical.choose (Layer.layer_cut_jointSmooth_ring g K hK Pr β (Cr β) χ₀ hχ) ≤ NStar β)
    (m k₁ : ℕ) (hm : m ≤ k₁) (t' : ℝ) (ht' : t' ∈ T.pl.I k₁) :
    ContDiffOn ℝ ∞ (fun s ↦ (T.pl.bg m t').D s) (Icc (T.pl.tIn m) t') ∧
    ContDiffOn ℝ ∞ (fun s ↦ (T.pl.bg m t').G s) (Icc (T.pl.tIn m) t') := by
  have hmono := fanBridge_bg_coeff_smooth_s_cyl_8_aux_mono NStar Cr Cg K hK χ₀ hχ η T hT
  have htlt := fanBridge_bg_coeff_smooth_s_cyl_8_aux_tlt NStar Cr Cg K hK χ₀ hχ η T hT
  obtain ⟨hbdd, -, -⟩ := Tstar_finite NStar Cr Cg T hT
  have ht00 : T.pl.t 0 = 0 := (hT.state 1 le_rfl).1.t_zero
  have ha0 : 0 ≤ T.pl.tIn m := by
    rw [show T.pl.tIn m = T.pl.t (m - 1) from rfl, ← ht00]; exact hmono (Nat.zero_le _)
  have hab : T.pl.tIn m < T.pl.t (k₁ + 1) :=
    lt_of_le_of_lt (hmono (show m - 1 ≤ k₁ by omega)) (htlt k₁)
  have hbT₂ : T.pl.t (k₁ + 1) < T.pl.t (k₁ + 2) := htlt (k₁ + 1)
  have hT₂T : T.pl.t (k₁ + 2) < T.pl.Tstar :=
    lt_of_lt_of_le (htlt (k₁ + 2)) (le_ciSup (f := T.pl.t) hbdd (k₁ + 3))
  have hT₂0 : 0 < T.pl.t (k₁ + 2) := lt_of_le_of_lt ha0 (hab.trans hbT₂)
  have hsub : Icc (T.pl.tIn m) t' ⊆ Icc (T.pl.tIn m) (T.pl.t (k₁ + 1)) :=
    Icc_subset_Icc le_rfl ht'.2
  have hHo : IsOpen (Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    have : Ring3D.halfPlane (3 * g.r₀ / 4) = (fun x : R2 ↦ x 1) ⁻¹' Ioi (-(3 * g.r₀ / 4)) := by rfl
    rw [this]
    exact isOpen_Ioi.preimage (by fun_prop)
  have hH0 : (0 : R2) ∈ Ring3D.halfPlane (3 * g.r₀ / 4) := by
    change -(3 * g.r₀ / 4) < (0 : R2) 1
    simp; linarith [g.r₀_pos]
  have hlay : ∀ i, i < m →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.θL i z.1 z.2)
        (Icc (T.pl.tIn m) (T.pl.t (k₁ + 1)) ×ˢ univ) ∧
      ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.uL i z.1 z.2 c)
        (Icc (T.pl.tIn m) (T.pl.t (k₁ + 1)) ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · obtain ⟨hθ, -, hu⟩ := fanBridge_base_jointSmooth NStar Cr Cg K hK χ₀ hχ η T hT
          (T.pl.t (k₁ + 2)) hT₂0 hT₂T
      have hs : Icc (T.pl.tIn m) (T.pl.t (k₁ + 1)) ×ˢ (univ : Set R2) ⊆
          Icc 0 (T.pl.t (k₁ + 2)) ×ˢ univ :=
        prod_mono (Icc_subset_Icc ha0 hbT₂.le) le_rfl
      have hs' : Icc (T.pl.tIn m) (T.pl.t (k₁ + 1)) ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4) ⊆
          Icc 0 (T.pl.t (k₁ + 2)) ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4) :=
        prod_mono (Icc_subset_Icc ha0 hbT₂.le) le_rfl
      exact ⟨hθ.mono hs, fun c ↦ (hu c).mono hs'⟩
    · obtain ⟨hθ, -, hu⟩ := fanBridge_layer_cut NStar Cr Cg thr4 Kc hKc hNring hCg K hK χ₀ hχ η
          hNcutR T hT hΘ i hipos (k₁ + 2) (by omega) (by omega)
      have hs : Icc (T.pl.tIn m) (T.pl.t (k₁ + 1)) ×ˢ (univ : Set R2) ⊆
          Iic (T.pl.t (k₁ + 2)) ×ˢ univ :=
        prod_mono (fun s hs ↦ (hs.2.trans hbT₂.le)) le_rfl
      have hs' : Icc (T.pl.tIn m) (T.pl.t (k₁ + 1)) ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4) ⊆
          Iic (T.pl.t (k₁ + 2)) ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4) :=
        prod_mono (fun s hs ↦ (hs.2.trans hbT₂.le)) le_rfl
      have hin : ∀ z ∈ Icc (T.pl.tIn m) (T.pl.t (k₁ + 1)) ×ˢ (univ : Set R2), T.pl.tIn i ≤
          z.1 := fun z hz ↦
        le_trans (hmono (show i - 1 ≤ m - 1 by omega)) hz.1.1
      have hin' : ∀ z ∈ Icc (T.pl.tIn m) (T.pl.t (k₁ + 1)) ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4),
          T.pl.tIn i ≤ z.1 :=
        fun z hz ↦ le_trans (hmono (show i - 1 ≤ m - 1 by omega)) hz.1.1
      refine ⟨(hθ.mono hs).congr fun z hz ↦ ?_, fun c ↦ ((hu c).mono hs').congr fun z hz ↦ ?_⟩
      · simp only [ite_eq_left (hin z hz)]
      · simp only [ite_eq_left (hin' z hz)]
  set gU : ℝ → R2 → R2 := fun s x ↦ ∑ i ∈ Finset.range m, T.pl.uL i s x with hgU
  set gT : ℝ → R2 → ℝ := fun s x ↦ ∑ i ∈ Finset.range m, T.pl.θL i s x with hgT
  have hgUsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ gU z.1 z.2)
      (Icc (T.pl.tIn m) (T.pl.t (k₁ + 1)) ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    rw [contDiffOn_euclidean]
    intro c
    have : (fun z : ℝ × R2 ↦ gU z.1 z.2 c) = fun z ↦ ∑ i ∈ Finset.range m, T.pl.uL i z.1 z.2 c := by
      cas
    rw [this]
    exact ContDiffOn.sum fun i hi ↦ (hlay i (Finset.mem_range.1 hi)).2 c
  have hgTsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ gT z.1 z.2)
      (Icc (T.pl.tIn m) (T.pl.t (k₁ + 1)) ×ˢ univ) := by
    exact ContDiffOn.sum fun i hi ↦ (hlay i (Finset.mem_range.1 hi)).1
  obtain ⟨hgUd, hDU⟩ := fanBridge_bg_coeff_smooth_s_cyl_8_aux_locD hHo hH0 gU hgUsm
  obtain ⟨_, hgTf⟩ := Kit.fderiv_slice_contDiffOn gT (T.pl.tIn m) (T.pl.t (k₁ + 1)) hgTsm
  have hline : ContDiffOn ℝ ∞ (fun s : ℝ ↦ ((s, (0 : R2)) : ℝ × R2))
      (Icc (T.pl.tIn m) (T.pl.t (k₁ + 1))) :=
    (contDiffOn_id.prodMk contDiffOn_const)
  have hlineM : MapsTo (fun s : ℝ ↦ ((s, (0 : R2)) : ℝ × R2)) (Icc (T.pl.tIn m) (T.pl.t (k₁ + 1)))
      (Icc (T.pl.tIn m) (T.pl.t (k₁ + 1)) ×ˢ univ) := fun s hs ↦ ⟨hs, mem_univ _⟩
  have hDT : ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (gT s) 0) (Icc (T.pl.tIn m) (T.pl.t (k₁ + 1))) :=
    hgTf.comp hline hlineM
  obtain ⟨hψ', hψeq⟩ := fanBridge_bg_coeff_smooth_s_cyl_8_aux_steer NStar Cr Cg K hK χ₀ hχ η T hT
      (T.pl.t (k₁ + 2)) hT₂0 hT₂T
  have hsteer : ContDiffOn ℝ ∞ (fun s ↦ deriv T.pl.ψ s • (Jop : R2 →L[ℝ] R2))
      (Icc (T.pl.tIn m) (T.pl.t (k₁ + 1))) := by
    have h1 : ContDiffOn ℝ ∞ (fun s ↦ deriv T.pl.ψ s) (Icc (T.pl.tIn m) (T.pl.t (k₁ + 1))) :=
      (hψ'.mono (Icc_subset_Icc ha0 hbT₂.le)).congr fun s hs ↦
        hψeq s ⟨ha0.trans hs.1, lt_of_le_of_lt hs.2 hbT₂⟩
    exact h1.smul contDiffOn_const
  have hst : ∀ s, HasFDerivAt (T.pl.uSt s) (deriv T.pl.ψ s • (Jop : R2 →L[ℝ] R2)) 0 := by
    intro s
    have hev : T.pl.uSt s =ᶠ[𝓝 0] ⇑(deriv T.pl.ψ s • (Jop : R2 →L[ℝ] R2)) := by
      filter_upwards [Metric.ball_mem_nhds (0 : R2) (by norm_num : (0 : ℝ) < 2)] with y hy
      rw [smul_apply, Tower.TowerData.uSt,
        TowerEstimates.TowerData.steering_site_gradient_aux2 Pr.H Pr.hH y (by simpa using hy)]
    exact ((deriv T.pl.ψ s • (Jop : R2 →L[ℝ] R2)).hasFDerivAt).congr_of_eventuallyEq hev
  refine ⟨?_, ?_⟩
  · have hform : ∀ s ∈ Icc (T.pl.tIn m) t', (T.pl.bg m t').D s =
        deriv T.pl.ψ s • (Jop : R2 →L[ℝ] R2) + fderiv ℝ (gU s) 0 := by
      intro s hs
      have hU : (T.pl.bg m t').U s = fun x ↦ T.pl.uSt s x + gU s x := by
        funext x; simp only [Tower.TowerData.bg, Tower.TowerData.Ult, min_eq_left hs.2, hgU]
      change fderiv ℝ ((T.pl.bg m t').U s) 0 = _
      rw [hU, fderiv_fun_add (hst s).differentiableAt (hgUd s (hsub hs)), (hst s).fderiv]
    exact ((hsteer.add hDU).mono hsub).congr hform
  · have hform : ∀ s ∈ Icc (T.pl.tIn m) t', (T.pl.bg m t').G s =
        (fderiv ℝ (gT s) 0 (e 0)) • e 0 + (fderiv ℝ (gT s) 0 (e 1)) • e 1 := by
      intro s hs
      have hTh : (T.pl.bg m t').Th s = gT s := by
        funext x; simp only [Tower.TowerData.bg, Tower.TowerData.Thlt, min_eq_left hs.2, hgT]
      change (pd 0 ((T.pl.bg m t').Th s) 0) • e 0 + (pd 1 ((T.pl.bg m t').Th s) 0) • e 1 = _
      rw [hTh]; rfl
    have h0 : ContDiffOn ℝ ∞ (fun s ↦ (fderiv ℝ (gT s) 0 (e 0)) • (e 0 : R2) +
        (fderiv ℝ (gT s) 0 (e 1)) • (e 1 : R2))
        (Icc (T.pl.tIn m) (T.pl.t (k₁ + 1))) :=
      ((hDT.clm_apply contDiffOn_const).smul contDiffOn_const).add
        ((hDT.clm_apply contDiffOn_const).smul contDiffOn_const)
    exact (h0.mono hsub).congr hform

/-- The wave vectors of the layers up to `k + 1` are nonzero. -/
theorem fan_read1_ring_s_for_2_aux_xi_ne (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (k : ℕ) :
    ∀ l, 1 ≤ l → l ≤ k + 1 → ∀ y ∈ Icc (T.pl.tIn l) (T.pl.t (k + 1)), T.pl.xiN l y ≠ 0 := by
  intro l hl1 hl y hy
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hk1 : 1 ≤ k + 1 := by omega
  have hIk1 : T.pl.t (k + 1) ∈ T.pl.I (k + 1) :=
    ⟨le_rfl, (hSF.t_strictMono (Nat.lt_succ_self _)).le⟩
  obtain ⟨-, -, hst, -, -⟩ := hT.older (k + 1) hk1 (T.pl.t (k + 1)) hIk1 l hl1 hl
  obtain ⟨R, hKin, -, Kc, hH, -, -⟩ := hst
  exact (Tower.K1_xiN_transport_ring T l _ R hKin hH.wf).2.2 y hy

/-- The site velocity gradient of layer `l'` is the difference of the background gradients of layers
`l' + 1` and `l'`. -/
private theorem fanBridge_site_readers_s_for_2_aux_siteD_eq (NStar Cr Cg : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) (k : ℕ) (l' : ℕ) :
    ∀ s ∈ Icc (T.pl.t l') (T.pl.t (k + 1)),
      Reg.siteD T.pl l' s = (T.pl.bg (l' + 1) (T.pl.t (k + 1))).D s -
        (T.pl.bg l' (T.pl.t (k + 1))).D s := by
  intro s hs
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  obtain ⟨Cε, -, hjets⟩ := hT.jets
  have hsT : s < T.pl.Tstar := lt_of_le_of_lt hs.2 (hSF.t_lt (k + 1))
  have ht_le : ∀ i, i ≤ l' → T.pl.t i ≤ s := fun i hi ↦ (hSF.t_strictMono.monotone hi).trans hs.1
  have hdu : ∀ i ∈ Finset.range (l' + 1), DifferentiableAt ℝ (T.pl.uL i s) 0 := fun i hi ↦
    (hjets i s (ht_le i (by have := Finset.mem_range.1 hi; omega)) hsT).diffu
  have hdu' : ∀ i ∈ Finset.range l', DifferentiableAt ℝ (T.pl.uL i s) 0 := fun i hi ↦
    hdu i (Finset.mem_range.2 (by have := Finset.mem_range.1 hi; omega))
  have hev : T.pl.uSt s =ᶠ[nhds 0] ⇑((deriv T.pl.ψ s) • Jop) := by
    filter_upwards [Metric.ball_mem_nhds (0 : R2) (by norm_num : (0 : ℝ) < 2)] with y hy
    rw [smul_apply, Tower.TowerData.uSt,
      TowerEstimates.TowerData.steering_site_gradient_aux2 Pr.H Pr.hH y (by simpa using hy)]
  have hdSt : DifferentiableAt ℝ (T.pl.uSt s) 0 :=
    ((deriv T.pl.ψ s) • Jop).differentiableAt.congr_of_eventuallyEq hev
  have hU : ∀ m, (T.pl.bg m (T.pl.t (k + 1))).U s = fun x ↦ T.pl.uSt s x + ∑ i ∈ Finset.range m,
      T.pl.uL i s x := by
    intro m; funext x; simp [Tower.TowerData.bg, Tower.TowerData.Ult, min_eq_left hs.2]
  simp only [Background.D, hU, Reg.siteD]
  rw [fderiv_fun_add hdSt (DifferentiableAt.fun_sum hdu), fderiv_fun_sum hdu,
    fderiv_fun_add hdSt (DifferentiableAt.fun_sum hdu'), fderiv_fun_sum hdu', Finset.sum_range_succ]
  abel

/-- The site velocity gradient of each layer is smooth along the stage. -/
theorem fan_read1_ring_s_for_2_aux_siteD_smooth (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (k l' : ℕ) (hl'k : l' ≤ k) (a₂ : ℝ) (ha₂k : T.pl.t l' ≤ a₂) :
    ContDiffOn ℝ ∞ (Reg.siteD T.pl l') (Icc a₂ (T.pl.t (k + 1))) := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hIk : T.pl.t (k + 1) ∈ T.pl.I (k + 1) := ⟨le_rfl, (hSF.t_strictMono (Nat.lt_succ_self _)).le⟩
  have hD1 :=
    (fanBridge_bg_coeff_smooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ hΘ.nring.choose
        hΘ.nring.choose_spec.choose hΘ.nring.choose_spec.choose_spec.1
        hΘ.nring.choose_spec.choose_spec.2 hΘ.cg hΘ.cutR (l' + 1) (k + 1) (by omega)
        (T.pl.t (k + 1)) hIk).1
  have hD0 :=
    (fanBridge_bg_coeff_smooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ hΘ.nring.choose
        hΘ.nring.choose_spec.choose hΘ.nring.choose_spec.choose_spec.1
        hΘ.nring.choose_spec.choose_spec.2 hΘ.cg hΘ.cutR l' (k + 1) (by omega)
        (T.pl.t (k + 1)) hIk).1
  have hin1 : Icc a₂ (T.pl.t (k + 1)) ⊆ Icc (T.pl.tIn (l' + 1)) (T.pl.t (k + 1)) :=
    Icc_subset_Icc
      (by rw [show T.pl.tIn (l' + 1) = T.pl.t (l' + 1 - 1) from rfl,
           show l' + 1 - 1 = l' by omega]; exact ha₂k) le_rfl
  have hin0 : Icc a₂ (T.pl.t (k + 1)) ⊆ Icc (T.pl.tIn l') (T.pl.t (k + 1)) :=
    Icc_subset_Icc ((hSF.t_strictMono.monotone (show l' - 1 ≤ l' by omega)).trans ha₂k) le_rfl
  have hsub₂s : Icc a₂ (T.pl.t (k + 1)) ⊆ Icc (T.pl.t l') (T.pl.t (k + 1)) :=
    Icc_subset_Icc ha₂k le_rfl
  refine ((hD1.mono hin1).sub (hD0.mono hin0)).congr fun s hs ↦ ?_
  exact fanBridge_site_readers_s_for_2_aux_siteD_eq NStar Cr Cg T hT k l' s (hsub₂s hs)

/-- The site gradient error is smooth when the tilt and the rotation rate are. -/
theorem fanBridge_site_readers_s_for_2_aux_err_smooth (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hnode : ∀ k i : ℕ, i ≤ k → ContDiffOn ℝ ∞ (T.node i) (Icc (T.pl.tIn i) (T.pl.t (k + 1))))
    (k : ℕ) (l' : ℕ) (hl'k : l' ≤ k)
    (a₂ : ℝ) (ha₂k : T.pl.t l' ≤ a₂)
    (hτ : ContDiffOn ℝ ∞ (T.pl.tauTilt l') (Icc a₂ (T.pl.t (k + 1))))
    (hΩ : ContDiffOn ℝ ∞ (T.pl.Omega l') (Icc a₂ (T.pl.t (k + 1)))) :
    ContDiffOn ℝ ∞ (fun s ↦ Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
      Layer.shearCLM (T.pl.xi l' s)) (Icc a₂ (T.pl.t (k + 1))) := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hsub₂s : Icc a₂ (T.pl.t (k + 1)) ⊆ Icc (T.pl.t l') (T.pl.t (k + 1)) :=
    Icc_subset_Icc ha₂k le_rfl
  have hsite : ContDiffOn ℝ ∞ (Reg.siteD T.pl l') (Icc a₂ (T.pl.t (k + 1))) :=
    fan_read1_ring_s_for_2_aux_siteD_smooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ k l' hl'k a₂ ha₂k
  have hne' : ∀ s ∈ Icc a₂ (T.pl.t (k + 1)), T.pl.xiN l' s ≠ 0 := by
    intro s hs
    have hsI := hsub₂s hs
    rcases Nat.eq_zero_or_pos l' with h0 | hpos'
    · subst h0; intro h
      have h1 := (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T.pl s).1
      rw [h, norm_zero] at h1; exact zero_ne_one h1
    · exact fan_read1_ring_s_for_2_aux_xi_ne NStar Cr Cg K hK χ₀ hχ η T hT k l'
          hpos' (by omega) s
        ⟨(hSF.t_strictMono.monotone (show l' - 1 ≤ l' by omega)).trans hsI.1, hsI.2⟩
  set dy : ℝ → (R2 →L[ℝ] R2) := fun τ ↦
    (innerSL ℝ ((-Real.sin τ) • e 0 + Real.cos τ • e 1 : R2)).smulRight
      (perp ((-Real.sin τ) • e 0 + Real.cos τ • e 1)) with hdydef
  have hdy : ∀ s ∈ Icc a₂ (T.pl.t (k + 1)), Layer.shearCLM (T.pl.xi l' s) =
      dy (T.pl.tauTilt l' s) := by
    intro s hs
    obtain ⟨hu, -⟩ := fan_frame T.pl l' l' s (hne' s hs) (hne' s hs) 0
    have hN : 0 < T.pl.N l' := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl l'
    rw [show T.pl.xi l' s = T.pl.N l' • T.pl.xiN l' s from rfl, fan_frame_aux_shear_smul _ hN.ne']
    ext x i
    rw [fan_frame_aux_shear_apply _ _ (hne' s hs), hu, hdydef]
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  have hdyC : ContDiffOn ℝ ∞ (fun s ↦ Layer.shearCLM (T.pl.xi l' s)) (Icc a₂ (T.pl.t (k + 1))) := by
    have h := fan_kit_aux_dyad_smooth.comp_contDiffOn hτ
    exact h.congr fun s hs ↦ hdy s hs
  have hconjC : ContDiffOn ℝ ∞ (T.conjFactor l') (Icc a₂ (T.pl.t (k + 1))) := by
    have hnd : ContDiffOn ℝ ∞ (T.node l') (Icc a₂ (T.pl.t (k + 1))) :=
      (hnode k l' hl'k).mono (Icc_subset_Icc
        ((hSF.t_strictMono.monotone (show l' - 1 ≤ l' by omega)).trans ha₂k) le_rfl)
    have hrad : ContDiffOn ℝ ∞ (fun s ↦ g.rad (T.node l' s)) (Icc a₂ (T.pl.t (k + 1))) := by
      have h1 : ContDiffOn ℝ ∞ (fun s ↦ (T.node l' s) 1) (Icc a₂ (T.pl.t (k + 1))) := by fun_prop
      change ContDiffOn ℝ ∞ (fun s ↦ g.r₀ + (T.node l' s) 1) (Icc a₂ (T.pl.t (k + 1)))
      exact contDiffOn_const.add h1
    change ContDiffOn ℝ ∞ (fun s ↦ g.rad (T.node l' s) / g.rad (T.node l' (T.pl.tIn l')))
        (Icc a₂ (T.pl.t (k + 1)))
    exact hrad.div_const _
  exact hsite.sub ((hconjC.mul hΩ).smul hdyC)

/-- The site readers of the fan bridge: smoothness of the site gradients and of their errors. -/
theorem fanBridge_site_readers (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hnode : ∀ k i : ℕ, i ≤ k → ContDiffOn ℝ ∞ (T.node i) (Icc (T.pl.tIn i) (T.pl.t (k + 1))))
    (k : ℕ) :
    (∀ l, 1 ≤ l → l ≤ k + 1 → ∀ y ∈ Icc (T.pl.tIn l) (T.pl.t (k + 1)), T.pl.xiN l y ≠ 0) ∧
    (∀ l', l' ≤ k → ∀ a₂, T.pl.t l' ≤ a₂ →
      ContDiffOn ℝ ∞ (Reg.siteD T.pl l') (Icc a₂ (T.pl.t (k + 1)))) ∧
    (∀ l', l' ≤ k → ∀ a₂, T.pl.t l' ≤ a₂ →
      ContDiffOn ℝ ∞ (T.pl.tauTilt l') (Icc a₂ (T.pl.t (k + 1))) →
      ContDiffOn ℝ ∞ (T.pl.Omega l') (Icc a₂ (T.pl.t (k + 1))) →
      ContDiffOn ℝ ∞ (fun s ↦ Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
        Layer.shearCLM (T.pl.xi l' s)) (Icc a₂ (T.pl.t (k + 1)))) := by
  exact ⟨fan_read1_ring_s_for_2_aux_xi_ne NStar Cr Cg K hK χ₀ hχ η T hT k,
    fun l' hl' a₂ ha₂ ↦ fan_read1_ring_s_for_2_aux_siteD_smooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ
      k l' hl' a₂ ha₂,
    fun l' hl' a₂ ha₂ hτ hΩ ↦
      fanBridge_site_readers_s_for_2_aux_err_smooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ hnode k l'
      hl' a₂ ha₂ hτ hΩ⟩

/-- The disc of radius `3 r₀ / 4` lies in the half-plane at distance more than `r₀ / 4` from the
axis. -/
private theorem fanBridge_G_pack_s_cyl_0_aux_ball_slab (g : RingGeom) :
    Metric.ball (0 : R2) (3 * g.r₀ / 4) ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) := by
  intro x hx
  change -(3 * g.r₀ / 4) < x 1
  have h1 : |x 1| ≤ ‖x‖ := by
    have := PiLp.norm_apply_le x 1
    simpa [Real.norm_eq_abs] using this
  rw [Metric.mem_ball, dist_zero_right] at hx
  linarith [neg_abs_le (x 1)]

/-- The gradient amplitude of each older layer stays between `A_flat / 2` and `8 A_flat`, with
`Theta |ξ| = -A_grad`, and the layer entered before the stage. -/
theorem fanBridge_G_pack (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (hNcutR : ∀ β : ℝ, 0 < β →
      Classical.choose (Layer.layer_cut_jointSmooth_ring g K hK Pr β (Cr β) χ₀ hχ) ≤ NStar β)
    (k : ℕ) (hk : 1 ≤ k) (l' : ℕ) (hl1 : 1 ≤ l') (hl'k : l' ≤ k) :
    ContDiffOn ℝ ∞ (Reg.siteG T.pl l') (Icc (T.pl.tIn l') (T.pl.t (k + 1))) ∧
    ContDiffOn ℝ ∞ (Reg.siteD T.pl l') (Icc (T.pl.tIn l') (T.pl.t (k + 1))) ∧
    ContDiffOn ℝ ∞ (T.pl.Theta l') (Icc (T.pl.tIn l') (T.pl.t (k + 1))) ∧
    ContDiffOn ℝ ∞ (T.pl.xi l') (Icc (T.pl.tIn l') (T.pl.t (k + 1))) ∧
    (∀ u ∈ Icc (T.pl.tIn l') (T.pl.t (k + 1)), T.pl.xi l' u ≠ 0 ∧ T.pl.xiN l' u ≠ 0) ∧
    (∀ u ∈ Icc (T.pl.tIn l') (T.pl.t (k + 1)), T.pl.t l' ≤ u →
        T.pl.Aflat l' / 2 ≤ T.pl.Agrad l' u ∧ T.pl.Agrad l' u ≤ 8 * T.pl.Aflat l' ∧
        T.pl.Theta l' u * ‖T.pl.xi l' u‖ = -T.pl.Agrad l' u) ∧
    0 < T.pl.Aflat l' ∧ 0 ≤ T.pl.tIn l' ∧ T.pl.tIn l' < T.pl.t k ∧ T.pl.t l' ≤ T.pl.t k ∧
    0 < T.pl.N l' := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hmono := hSF.t_strictMono.monotone
  have hIk : T.pl.t (k + 1) ∈ T.pl.I (k + 1) := ⟨le_rfl, (hSF.t_strictMono (Nat.lt_succ_self _)).le⟩
  obtain ⟨hIL, -, hSt, -, -⟩ := hT.older (k + 1) (by omega) (T.pl.t (k + 1)) hIk l' hl1 (by omega)
  obtain ⟨R, hKin, hAmp, Kc', hH, -, -⟩ := hSt
  have hNl : 0 < T.pl.N l' := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl l'
  have hl0 : l' ≠ 0 := by omega
  have hr0 := g.r₀_pos
  obtain ⟨hθ, -, hu⟩ := fanBridge_layer_cut NStar Cr Cg thr4 Kc hKc hNring hCg K hK χ₀ hχ η hNcutR T
      hT hΘ l' hl1 (k + 2) (by omega) (by omega)
  have hsub : Icc (T.pl.tIn l') (T.pl.t (k + 1)) ×ˢ (univ : Set R2) ⊆
      Iic (T.pl.t (k + 2)) ×ˢ univ :=
    prod_mono (fun s hs ↦ (hs.2.trans (hmono (by omega)) : s ≤ T.pl.t (k + 2))) le_rfl
  have hθJ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.θL l' z.1 z.2)
      (Icc (T.pl.tIn l') (T.pl.t (k + 1)) ×ˢ univ) :=
    (hθ.mono hsub).congr fun z hz ↦ by simp only [ite_eq_left (show T.pl.tIn l' ≤ z.1 from hz.1.1)]
  have hline : ContDiffOn ℝ ∞ (fun s : ℝ ↦ ((s, (0 : R2)) : ℝ × R2))
      (Icc (T.pl.tIn l') (T.pl.t (k + 1))) :=
    contDiffOn_id.prodMk contDiffOn_const
  have hlineM : MapsTo (fun s : ℝ ↦ ((s, (0 : R2)) : ℝ × R2)) (Icc (T.pl.tIn l') (T.pl.t (k + 1)))
      (Icc (T.pl.tIn l') (T.pl.t (k + 1)) ×ˢ univ) := fun s hs ↦ ⟨hs, mem_univ _⟩
  have hDθ : ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (T.pl.θL l' s) 0)
      (Icc (T.pl.tIn l') (T.pl.t (k + 1))) :=
    (Kit.fderiv_slice_contDiffOn (T.pl.θL l') (T.pl.tIn l') (T.pl.t (k + 1)) hθJ).2.comp
      hline hlineM
  have hsiteG : ContDiffOn ℝ ∞ (Reg.siteG T.pl l') (Icc (T.pl.tIn l') (T.pl.t (k + 1))) := by
    change ContDiffOn ℝ ∞ (fun s ↦ (fderiv ℝ (T.pl.θL l' s) 0 (e 0)) • (e 0 : R2) +
      (fderiv ℝ (T.pl.θL l' s) 0 (e 1)) • (e 1 : R2)) (Icc (T.pl.tIn l') (T.pl.t (k + 1)))
    exact ((hDθ.clm_apply contDiffOn_const).smul contDiffOn_const).add
      ((hDθ.clm_apply contDiffOn_const).smul contDiffOn_const)
  let χ : ContDiffBump (0 : R2) := ⟨g.r₀ / 4, g.r₀ / 2, by positivity, by linarith⟩
  have hCU : Metric.closedBall (0 : R2) (g.r₀ / 2) ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) := by
    intro y hy
    change -(3 * g.r₀ / 4) < y 1
    have h1 : |y 1| ≤ g.r₀ / 2 := by
      have := PiLp.norm_apply_le y 1
      rw [Real.norm_eq_abs] at this
      exact this.trans (mem_closedBall_zero_iff.1 hy)
    linarith [abs_le.1 h1]
  have hUo : IsOpen (Ring3D.halfPlane (3 * g.r₀ / 4)) :=
    isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
  have hGJ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ χ z.2 • T.pl.uL l' z.1 z.2)
      (Icc (T.pl.tIn l') (T.pl.t (k + 1)) ×ˢ univ) := by
    rw [contDiffOn_euclidean]
    intro c
    have hsub' : Icc (T.pl.tIn l') (T.pl.t (k + 1)) ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4) ⊆
        Iic (T.pl.t (k + 2)) ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4) :=
      prod_mono (fun s hs ↦ (hs.2.trans (hmono (by omega)) : s ≤ T.pl.t (k + 2))) le_rfl
    have huc : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.uL l' z.1 z.2 c)
        (Icc (T.pl.tIn l') (T.pl.t (k + 1)) ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) :=
      ((hu c).mono hsub').congr fun z hz ↦ by
        simp only [ite_eq_left (show T.pl.tIn l' ≤ z.1 from hz.1.1)]
    have hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ χ z.2 * T.pl.uL l' z.1 z.2 c)
        (Icc (T.pl.tIn l') (T.pl.t (k + 1)) ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) :=
      (χ.contDiff.comp contDiff_snd).contDiffOn.mul huc
    have h := Layer.time_rates_force_good_RX_ring_s_cyl_0_aux_jglue hUo
        Metric.isClosed_closedBall hCU
        hF (fun z hz ↦ by
      show χ z.2 * T.pl.uL l' z.1 z.2 c = 0
      rw [χ.zero_of_le_dist
          (by rw [dist_zero_right]; exact le_of_lt (not_le.1 fun h ↦
               hz (mem_closedBall_zero_iff.2 h))), zero_mul])
    exact h.congr fun z _ ↦ by simp [PiLp.smul_apply, smul_eq_mul]
  have hDG : ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (fun y ↦ χ y • T.pl.uL l' s y) 0)
      (Icc (T.pl.tIn l') (T.pl.t (k + 1))) :=
    (Kit.fderiv_slice_contDiffOn (fun s y ↦ χ y • T.pl.uL l' s y) (T.pl.tIn l')
      (T.pl.t (k + 1)) hGJ).2.comp hline hlineM
  have hsiteD : ContDiffOn ℝ ∞ (Reg.siteD T.pl l') (Icc (T.pl.tIn l') (T.pl.t (k + 1))) := by
    refine hDG.congr fun s _ ↦ ?_
    change fderiv ℝ (T.pl.uL l' s) 0 = fderiv ℝ (fun y ↦ χ y • T.pl.uL l' s y) 0
    refine (Filter.EventuallyEq.fderiv_eq ?_).symm
    filter_upwards [Metric.ball_mem_nhds (0 : R2) (by positivity : (0 : ℝ) < g.r₀ / 4)] with y hy
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_smul]
  have hwf := hH.wf
  have hab : T.pl.tIn l' < T.pl.t (k + 1) := hwf.tIn_lt
  have htInI : T.pl.tIn l' ∈ Icc (T.pl.tIn l') (T.pl.t (k + 1)) := ⟨le_rfl, hab.le⟩
  obtain ⟨-, hRhat⟩ := Layer.pjw_s_pot_6_auxdProps R hwf hH.coefSmooth.1 hH.coefSmooth.2.1
      hH.coefSmooth.2.2
  have hRh : ContDiffOn ℝ ∞ (fun s ↦ R.Rhat s (T.pl.tIn l')) (Icc (T.pl.tIn l') (T.pl.t (k + 1))) :=
    hRhat.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦ ⟨hs, htInI⟩)
  have hgrowth : ContDiffOn ℝ ∞ R.growth (Icc (T.pl.tIn l') (T.pl.t (k + 1))) :=
    (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (hRh.clm_apply contDiffOn_const)
  have hUball : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (T.nbg l' (T.pl.t (k + 1))).U z.1 z.2)
      (Icc (T.nbg l' (T.pl.t (k + 1))).tIn (T.nbg l' (T.pl.t (k + 1))).τ ×ˢ Metric.ball
        (0 : R2) (3 * g.r₀ / 4)) :=
    hwf.smoothU_slab.mono (Set.prod_mono le_rfl (fanBridge_G_pack_s_cyl_0_aux_ball_slab g))
  have hXt : ContDiffOn ℝ ∞ R.Xt (Icc (T.pl.tIn l') (T.pl.t (k + 1))) :=
    Layer.pjw_s_pot_6_aux10_XtSmooth (T.nbg l' (T.pl.t (k + 1))) hUball R.Xt R.phase.solves
  have hc : ∀ i j : ℕ, ContDiffOn ℝ ∞ (fun t ↦ (R.Xt t).coeff i j)
      (Icc (T.pl.tIn l') (T.pl.t (k + 1))) := by
    intro i j
    by_cases h : i + j ≤ (T.pl.P l').M
    · simp only [Analysis.Poly.coeff, dite_eq_left h]; exact (contDiffOn_pi.1 hXt) _
    · simp only [Analysis.Poly.coeff, dite_eq_right h]; exact contDiffOn_const
  have he : ∀ t, R.xiN t = ((R.Xt t).coeff 1 0) • (e 0 : R2) + ((R.Xt t).coeff 0 1) • e 1 := by
    intro t
    ext i
    fin_cases i <;> simp [Layer.NodeRecipeKin.xiN, Layer.xiN, Analysis.Poly.linVec, e]
  have hxiNs : ContDiffOn ℝ ∞ (fun s ↦ R.xiN s) (Icc (T.pl.tIn l') (T.pl.t (k + 1))) :=
    (((hc 1 0).smul contDiffOn_const).add ((hc 0 1).smul contDiffOn_const)).congr fun t _ ↦ he t
  have hident : ∀ u ∈ Icc (T.pl.tIn l') (T.pl.t (k + 1)), R.growth u = T.pl.growth l' u ∧
      R.xiN u = T.pl.xiN l' u := by
    intro u hu
    refine ⟨?_, (hKin.xiN_eq u hu).symm⟩
    have hR := hKin.Rtil_eq (T.pl.tIn l') htInI u hu
    rw [← (Layer.Rtil_design R u).1]
    change ((R.Rtil u (T.pl.tIn l')) (e 0)) 0 = ((T.pl.Rhat l' u (T.pl.tIn l')) (e 0)) 0
    rw [hR]
  have hramp : ContDiffOn ℝ ∞ (T.pl.ramp l') (Icc (T.pl.tIn l') (T.pl.t (k + 1))) := by
    have h : ContDiff ℝ ∞ (fun t : ℝ ↦ Pr.wb (T.pl.N (l' - 1) * (t - T.pl.tIn l'))) :=
      Pr.hw.smooth.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
    exact h.contDiffOn
  have hTheta : ContDiffOn ℝ ∞ (T.pl.Theta l') (Icc (T.pl.tIn l') (T.pl.t (k + 1))) := by
    have h : ContDiffOn ℝ ∞ (fun u ↦
        TowerData.sgnAmp * (T.pl.ramp l' u * (T.pl.P l').thetaSeed * R.growth u))
        (Icc (T.pl.tIn l') (T.pl.t (k + 1))) :=
          contDiffOn_const.mul ((hramp.mul contDiffOn_const).mul hgrowth)
    refine h.congr fun u hu ↦ ?_
    show T.pl.Theta l' u = _
    simp only [TowerData.Theta, ite_eq_right hl0, (hident u hu).1]
  have hxi : ContDiffOn ℝ ∞ (T.pl.xi l') (Icc (T.pl.tIn l') (T.pl.t (k + 1))) := by
    have h : ContDiffOn ℝ ∞ (fun u ↦ T.pl.N l' • R.xiN u) (Icc (T.pl.tIn l') (T.pl.t (k + 1))) :=
      hxiNs.const_smul (T.pl.N l')
    refine h.congr fun u hu ↦ ?_
    change T.pl.N l' • T.pl.xiN l' u = _
    rw [(hident u hu).2]
  have hxine : ∀ u ∈ Icc (T.pl.tIn l') (T.pl.t (k + 1)), T.pl.xi l' u ≠ 0 ∧ T.pl.xiN l' u ≠ 0 := by
    intro u hu
    have hne : T.pl.xiN l' u ≠ 0 := by
      rw [← (hident u hu).2]
      intro h0
      have h1 := (hH.stretch u hu).1
      rw [h0, norm_zero] at h1
      have : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
      linarith
    exact ⟨smul_ne_zero hNl.ne' hne, hne⟩
  have hth : 0 < (T.pl.P l').thetaSeed := (T.pl.P l').thetaSeed_pos
  have hA : ∀ u ∈ Icc (T.pl.tIn l') (T.pl.t (k + 1)), T.pl.t l' ≤ u →
      T.pl.Aflat l' / 2 ≤ T.pl.Agrad l' u ∧ T.pl.Agrad l' u ≤ 8 * T.pl.Aflat l' ∧
        T.pl.Theta l' u * ‖T.pl.xi l' u‖ = -T.pl.Agrad l' u := by
    intro u hu htu
    obtain ⟨hlo, hhi⟩ := hIL.L.A_window u hu htu
    refine ⟨hlo, hhi, ?_⟩
    have hr : 0 ≤ T.pl.ramp l' u := (Layer.wb_mem_Icc Pr _).1
    have hg : 0 ≤ T.pl.growth l' u := by rw [← (hident u hu).1]; exact (hAmp u hu).1
    have hΘ : T.pl.Theta l' u ≤ 0 := by
      have hnn : 0 ≤ T.pl.ramp l' u * (T.pl.P l').thetaSeed * T.pl.growth l' u :=
        mul_nonneg (mul_nonneg hr hth.le) hg
      simp only [TowerData.Theta, ite_eq_right hl0, TowerData.sgnAmp]
      linarith
    change T.pl.Theta l' u * ‖T.pl.xi l' u‖ = -(|T.pl.Theta l' u| * ‖T.pl.xi l' u‖)
    rw [abs_of_nonpos hΘ, neg_mul, neg_neg]
  refine ⟨hsiteG, hsiteD, hTheta, hxi, hxine, hA, hSF.A_pos l', ?_, ?_, hmono (by omega), hNl⟩
  · change 0 ≤ T.pl.t (l' - 1); rw [← hSF.t_zero]; exact hmono (Nat.zero_le _)
  · change T.pl.t (l' - 1) < T.pl.t k; exact hSF.t_strictMono (by omega)

end SolutionConstruction
end Ring
end EulerBlowup
