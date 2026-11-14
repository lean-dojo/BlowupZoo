/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.SolutionConstruction.TimeRegularity.TimeRegLayer.LayerRows

public import EulerBlowup.SolutionConstruction.LayerRows.BaseFields
import CAS.CEGA
import EulerBlowup.SolutionConstruction.LayerRows.AmpRows.Inputs
import EulerBlowup.SolutionConstruction.LayerRows.JunkRatio.SegmentRows

/-!
# Amplitude rates and absorbed errors of a layer

Helpers for `timeReg_layer_ring`. The amplitude rates `aGen m` have bounded time derivatives after
the manoeuvre start (`timeReg_layer_ring_s_pot_6_aux_genRowsT_24`), and the amplitude error rows
are absorbed into the node envelope (`timeReg_layer_ring_s_cyl_6_aux_bbar_absorbR`). The node
envelope plus a multiple of `sigmaFlat`, times a power of `N` and of the gauge, is bounded
(`envU_add_sigmaFlat_mul_rpow_gaugeL_le_ring`).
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

/-- The amplitude rates `aGen m` have time derivatives up to order `n` bounded by one constant
after the manoeuvre start. -/
theorem timeReg_layer_ring_s_pot_6_aux_genRowsT_24 (NStar Cr Cg : ℝ → ℝ)
    {pde : Tower.PDEIface g κc Pr} {Kop : (R2 → ℝ) → R2 → R2}
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde Kop NStar Cr Cg b T) (n : ℕ)
    (hgen : T.pl.GenRows n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m, 1 ≤ m → ∀ k', m ≤ k' → ∀ a ≤ n,
      ∀ s ∈ Icc (T.pl.manStart (m + 1)) (T.pl.t (k' + 1)),
        |iteratedDerivWithin a (T.pl.aGen m) (Ici 0) s| ≤ C :=
  SolutionConstruction.timeReg_layer_genRowsT_of_core hT.toCore
            (staircase_facts_ring NStar Cr Cg T hT) n hgen

/-- The layer frequency `N` is beyond the ring kinematic and structured shear thresholds. -/
theorem timeReg_layer_ring_s_pot_6_aux_prelude (NStar Cr Cg : ℝ → ℝ)
    {pde : Tower.PDEIface g κc Pr}
    {Kop : (R2 → ℝ) → R2 → R2}
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀)
    (hCr0 : ∀ β : ℝ, 0 < β → 0 < Cr β)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (hNrateR : ∀ (β : ℝ) (hβ : 0 < β),
      Layer.NthrRatesRing g K hK Pr β (Cr β) (hCr0 β hβ).le χ₀ hχ ≤ NStar β)
    (hNkinR : ∀ (β : ℝ) (hβ : 0 < β), Layer.NthrKinRing g β (Cr β) (hCr0 β hβ).le ≤ NStar β)
    (hNssR : ∀ (β : ℝ) (hβ : 0 < β),
      Layer.NthrSSRing g K Pr χ₀ (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ) β (Cr β)
        (hCr0 β hβ).le ≤ NStar β)
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde Kop NStar Cr Cg b T)
    (m : ℕ) (hm : 1 ≤ m) :
    T.pl.N m = (T.pl.P m).N ∧
    (0 < (T.pl.P m).β ∧ (T.pl.P m).β ≤ 1 / 80) ∧
    NStar (T.pl.P m).β ≤ (T.pl.P m).N ∧
    (StrictMono T.pl.t ∧ T.pl.t 0 = 0 ∧ 0 ≤ T.pl.tIn m) ∧
    (BddAbove (Set.range T.pl.t) ∧ ∀ k, T.pl.t k < T.pl.Tstar) ∧
    (∀ t ∈ Ico 0 T.pl.Tstar, ∃ k' : ℕ, 1 ≤ k' ∧ m ≤ k' ∧ t < T.pl.t (k' + 1) ∧
      T.pl.t (k' + 1) ∈ T.pl.I (k' + 1)) ∧
    0 < T.pl.N (m - 1) ∧
    (1 ≤ Real.log (T.pl.N m) ∧ 100 ≤ Real.log (T.pl.N m)) ∧
    (Layer.NthrUniform Pr (T.pl.P m).β (Cg (T.pl.P m).β) ≤ (T.pl.P m).N ∧
      Layer.NthrRatesRing g K hK Pr (T.pl.P m).β (Cr (T.pl.P m).β) (hCr0 _ (T.pl.P m).β_pos).le χ₀
        hχ ≤ (T.pl.P m).N ∧
      Layer.NthrKinRing g (T.pl.P m).β (Cr (T.pl.P m).β) (hCr0 _ (T.pl.P m).β_pos).le ≤
        (T.pl.P m).N ∧
      Layer.NthrSSRing g K Pr χ₀ (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ) (T.pl.P m).β
        (Cr (T.pl.P m).β)
        (hCr0 _ (T.pl.P m).β_pos).le ≤ (T.pl.P m).N) := by
  have hm0 : m ≠ 0 := by omega
  have hNm : T.pl.N m = (T.pl.P m).N := by unfold Tower.TowerData.N; rw [ite_eq_right hm0]
  have hβ : 0 < (T.pl.P m).β := (T.pl.P m).β_pos
  obtain ⟨-, hβ80, -⟩ := timeReg_layer_ampRows_ring_s_pot_6_aux_betaSelf NStar Cr Cg T hT m hm
  have hthr : NStar (T.pl.P m).β ≤ (T.pl.P m).N := by rw [← hNm]; exact hT.thresholds m hm
  have hred := fun k (hk : 1 ≤ k) ↦ (hT.state k hk).1
  have hsm : StrictMono T.pl.t := fun a b hab ↦
    (hred (b + 1) (by omega)).t_mono (show a ≤ b + 1 by omega) (show b ≤ b + 1 by omega) hab
  have hmono : Monotone T.pl.t := hsm.monotone
  have ht0 : T.pl.t 0 = 0 := (hred 1 le_rfl).t_zero
  have htIn0 : 0 ≤ T.pl.tIn m := by
    unfold Tower.TowerData.tIn; rw [← ht0]; exact hmono (Nat.zero_le _)
  obtain ⟨hbdd, htT, -⟩ := Tstar_finite NStar Cr Cg T hT
  have horizon : ∀ t ∈ Ico 0 T.pl.Tstar, ∃ k' : ℕ, 1 ≤ k' ∧ m ≤ k' ∧ t < T.pl.t (k' + 1) ∧
      T.pl.t (k' + 1) ∈ T.pl.I (k' + 1) := by
    intro t ht
    obtain ⟨k₀, hk₀⟩ : ∃ k₀, t < T.pl.t k₀ := by
      have := ht.2; unfold Tower.TowerData.Tstar at this; exact (lt_ciSup_iff hbdd).1 this
    refine ⟨max k₀ m, le_trans hm (le_max_right _ _), le_max_right _ _,
        lt_of_lt_of_le hk₀ (hmono (by omega)), ?_⟩
    exact ⟨le_rfl, hmono (by omega)⟩
  obtain ⟨h100, -, hone, hlmono, -, -⟩ := junkRatio_eventually_ring_aux_ladder NStar Cr Cg T hT
  have hNprev : 0 < T.pl.N (m - 1) := lt_of_lt_of_le zero_lt_one (hone _)
  have hlog100 : 100 ≤ Real.log (T.pl.N m) := by have := hlmono 1 m le_rfl hm; linarith
  exact ⟨hNm, ⟨hβ, hβ80⟩, hthr, ⟨hsm, ht0, htIn0⟩, ⟨hbdd, htT⟩, horizon, hNprev,
      ⟨by linarith, hlog100⟩,
    ⟨(hNuni _ hβ).trans hthr, (hNrateR _ hβ).trans hthr, (hNkinR _ hβ).trans hthr,
      (hNssR _ hβ).trans hthr⟩⟩

/-- `sqrt (κc A_flat)` is at most the regularity rate of the layer. -/
theorem timeReg_layer_ring_s_cyl_4_aux_sigma_le_rate (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (m : ℕ) (hm : 1 ≤ m) :
    0 ≤ T.pl.gaugeJ Cg m ∧ Real.sqrt (κc * T.pl.Aflat4 m) ≤
      SolutionConstruction.Reg.rate T.pl Cg m := by
  have hmono := (staircase_facts_ring NStar Cr Cg T hT).t_strictMono.monotone
  have hI : T.pl.t m ∈ T.pl.I m := ⟨le_rfl, hmono (Nat.le_succ _)⟩
  obtain ⟨-, -, ⟨R, -, -, Kc, hH, -⟩, -⟩ := hT.older m hm (T.pl.t m) hI m hm le_rfl
  have hN : (T.pl.P m).N = T.pl.N m := by unfold TowerData.N; rw [ite_eq_right (by omega)]
  have hNe : Real.exp 1 ≤ T.pl.N m := hN ▸ hH.gauge.N_ge
  have hlog : 0 ≤ Real.log (T.pl.N m) := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) hNe)]
    exact le_trans (Real.exp_le_exp.2 (by norm_num)) hNe
  have hg : 0 ≤ T.pl.gaugeJ Cg m := by unfold TowerData.gaugeJ; exact Real.rpow_nonneg hlog _
  refine ⟨hg, ?_⟩
  unfold Reg.rate
  linarith

/-- Rows of the node offset from rows of the node and the centre. -/
theorem timeReg_layer_ring_s_cyl_7_aux_nodeRelRows {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr) (m : ℕ) {b T' : ℝ}
    (htIn0 : 0 ≤ T.pl.tIn m) (hab : T.pl.tIn m < b) (hbT : b < T')
    (hxc : ContDiffOn ℝ ∞ T.xc (Ici 0 ∩ Iio T'))
    (hnd : ContDiffOn ℝ ∞ (T.node m) (Ici (T.pl.tIn m) ∩ Iio T'))
    (l : ℕ) (Cx Cn : ℝ) (hCx : ∀ s ∈ Icc (T.pl.tIn m) b,
      ‖iteratedDerivWithin l T.xc (Ici 0) s‖ ≤ Cx)
    (hCn : ∀ s ∈ Icc (T.pl.tIn m) b, ‖iteratedDerivWithin l (T.node m) (Ici (T.pl.tIn m)) s‖ ≤ Cn) :
    ContDiffOn ℝ ∞ (T.nodeRel m) (Icc (T.pl.tIn m) b) ∧
      ∀ s ∈ Icc (T.pl.tIn m) b, ‖iteratedDerivWithin l (T.nodeRel m) (Icc (T.pl.tIn m) b) s‖ ≤
        Cn + Cx := by
  have hsubx : Icc (T.pl.tIn m) b ⊆ Ici 0 ∩ Iio T' :=
    fun x hx ↦ ⟨htIn0.trans hx.1, hx.2.trans_lt hbT⟩
  have hsubn : Icc (T.pl.tIn m) b ⊆ Ici (T.pl.tIn m) ∩ Iio T' :=
    fun x hx ↦ ⟨hx.1, hx.2.trans_lt hbT⟩
  have hx' : ContDiffOn ℝ ∞ T.xc (Icc (T.pl.tIn m) b) := hxc.mono hsubx
  have hn' : ContDiffOn ℝ ∞ (T.node m) (Icc (T.pl.tIn m) b) := hnd.mono hsubn
  have hrel : ContDiffOn ℝ ∞ (T.nodeRel m) (Icc (T.pl.tIn m) b) := hn'.sub hx'
  refine ⟨hrel, fun s hs ↦ ?_⟩
  have hU := uniqueDiffOn_Icc hab
  have e : iteratedDerivWithin l (T.nodeRel m) (Icc (T.pl.tIn m) b) s =
      iteratedDerivWithin l (T.node m) (Icc (T.pl.tIn m) b) s -
        iteratedDerivWithin l T.xc (Icc (T.pl.tIn m) b) s := by
    change iteratedDerivWithin l (T.node m - T.xc) (Icc (T.pl.tIn m) b) s = _
    exact iteratedDerivWithin_sub hs hU ((hn' s hs).of_le (by exact_mod_cast le_top))
      ((hx' s hs).of_le (by exact_mod_cast le_top))
  rw [e, timeReg_layer_ampRows_ring_s_cyl_7_aux_rowsEra (T.node m) le_rfl hab hbT hnd l s hs,
      timeReg_layer_ampRows_ring_s_cyl_7_aux_rowsEra T.xc htIn0 hab hbT hxc l s hs]
  exact (norm_sub_le _ _).trans (add_le_add (hCn s hs) (hCx s hs))

/-- The flat amplitude `sigmaFlat m = √(κc Aflat m)` of a layer `m ≥ 1` is at most
`√κc Cs N_m ^ (3β/2)`, by the size bound `Snd_scale4_ring_aux_size` and `ψ₀(m + 1) ≤ 1`. -/
private theorem sigmaFlat_le_ring (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∀ m, 1 ≤ m → 0 < T.pl.N m →
      T.pl.sigmaFlat m ≤ Real.sqrt κc * Cs * T.pl.N m ^ (3 / 2 * (T.pl.P m).β) := by
  have hκ := hT.kpos
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨Cs, hCs1, hsize⟩ := Snd_scale4_ring_aux_size NStar Cr Cg K hK χ₀ hχ η T hT
  refine ⟨Cs, hCs1, fun m hm hN0 ↦ ?_⟩
  set N : ℝ := T.pl.N m
  set β : ℝ := (T.pl.P m).β
  have hψle1 : T.pl.psi0 (m + 1) ≤ 1 := by
    have h := (Tower.schedule_sizes_ring _ T Cg (m + 1) (hT.state (m + 1) (by omega))).1 (m + 1)
        (by omega) le_rfl
    linarith [h.2.1]
  have hψ0 : 0 < T.pl.psi0 (m + 1) := (hFS.pos m).1
  have hs := hsize m hm
  have hXp : 0 < N ^ (3 / 2 * β) := Real.rpow_pos_of_pos hN0 _
  have hsqA : Real.sqrt (T.pl.Aflat m) ≤ Cs * T.pl.psi0 (m + 1) ^ 2 * N ^ (3 / 2 * β) := by
    have h1 := mul_le_mul_of_nonneg_right hs hXp.le
    rw [mul_comm (N ^ (-(3 / 2 * β))) _, mul_assoc, ← Real.rpow_add hN0,
      show -(3 / 2 * β) + 3 / 2 * β = 0 by ring, Real.rpow_zero, mul_one] at h1
    exact h1
  have hψ2 : T.pl.psi0 (m + 1) ^ 2 ≤ 1 := by nlinarith
  unfold TowerData.sigmaFlat
  rw [Real.sqrt_mul hκ.le]
  calc Real.sqrt κc * Real.sqrt (T.pl.Aflat m) ≤
        Real.sqrt κc * (Cs * T.pl.psi0 (m + 1) ^ 2 * N ^ (3 / 2 * β)) :=
        mul_le_mul_of_nonneg_left hsqA (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt κc * (Cs * 1 * N ^ (3 / 2 * β)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hψ2 (by linarith)) hXp.le
    _ = Real.sqrt κc * Cs * N ^ (3 / 2 * β) := by ring

set_option maxHeartbeats 1000000 in
-- 408506 heartbeats: 16 `linarith`, 3 `nlinarith`; 141-line proof, 29-line statement
/-- The amplitude error rows are absorbed into `K₄ KE Kn envU`. -/
theorem timeReg_layer_ring_s_cyl_6_aux_bbar_absorbR (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (n : ℕ) :
    ∃ K₄ : ℝ, 1 ≤ K₄ ∧ ∀ m, 1 ≤ m → n + 1 ≤ Tower.m0β (T.pl.P m).β + 2 →
      κc ≤ T.gaugeL Cg m → 1 ≤ T.pl.Aflat4 m → T.pl.Aflat4 m ≤ T.gaugeL Cg m →
      ∀ Kn KE : ℝ, 0 ≤ Kn → 0 ≤ KE →
      1 ≤ envU Cg T n m ∧
      2 ^ n * 1 * κc⁻¹ * (Layer.rowG 18 n * (T.pl.P m).gauge (Cr (T.pl.P m).β) * 1) *
        ((T.pl.P m).gauge (Cr (T.pl.P m).β) * 1) *
          Real.sqrt (κc * T.pl.Aflat4 m) ≤ K₄ * envU Cg T n m ∧
      (2 ^ n * 1 * (2 ^ n * 1 * (Layer.rowG 18 n * (T.pl.P m).gauge (Cr (T.pl.P m).β) * 1) +
        2 ^ n * 1 * (Layer.rowG 18 n * (T.pl.P m).gauge (Cr (T.pl.P m).β) * 1)) *
          ((max 1
            (2 ^ n * 1 * (2 ^ n * 1 * (Layer.rowG 18 n * (T.pl.P m).gauge (Cr (T.pl.P m).β) * 1) *
              (Layer.rowG 18 n * (T.pl.P m).gauge (Cr (T.pl.P m).β) * 1) +
              2 ^ n * 1 * (Layer.rowG 18 n * (T.pl.P m).gauge (Cr (T.pl.P m).β) * 1) *
                (Layer.rowG 18 n * (T.pl.P m).gauge (Cr (T.pl.P m).β) * 1)) / ((2 : ℝ) ^
                (-(1 / 2 : ℝ))) ^ 2)) ^ n /
            ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2)) *
        (KE * (T.pl.P m).gauge (Cr (T.pl.P m).β) ^ (n + 3) *
          (Kn * ((envU Cg T n m + T.pl.sigmaFlat m) * T.pl.N m ^
            (-2 + 2 * T.betaL m) * T.gaugeL Cg m))) *
        Real.sqrt (κc * T.pl.Aflat4 m) ≤ K₄ * KE * Kn * envU Cg T n m := by
  have hκ := hT.kpos
  obtain ⟨Cs, hCs1, hσf⟩ := sigmaFlat_le_ring NStar Cr Cg K hK χ₀ hχ η T hT
  set R : ℝ := max 1 (Layer.rowG 18 n)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 ≤ R := by linarith
  have hrowG : 0 ≤ Layer.rowG 18 n := by unfold Layer.rowG; positivity
  set Cce : ℝ := 2 ^ (2 * n * n + 4 * n + 2) * R ^ (2 * n + 1) with hCcedef
  have hCce0 : 0 ≤ Cce := by rw [hCcedef]; positivity
  set a1 : ℝ := 2 ^ n * κc⁻¹ * Layer.rowG 18 n with ha1
  have ha10 : 0 ≤ a1 := by rw [ha1]; positivity
  set a2 : ℝ := Cce * R ^ (n + 3) * (1 + Real.sqrt κc * Cs) with ha2
  have ha20 : 0 ≤ a2 := by rw [ha2]; positivity
  refine ⟨1 + a1 + a2, by linarith, fun m hm hcap hκg1 hA1 hAg Kn KE hKn hKE ↦ ?_⟩
  have hβ := (T.pl.P m).β_pos
  have hβle := (T.pl.P m).β_le
  have hE4 := Snd_scale4_ring_aux_hE4 (Pr := Pr) Cg n (T.pl.P m).β
  obtain ⟨henv1, hpow⟩ := Snd_scale4_ring_aux_gaugePow_le_envU NStar Cr Cg K hK χ₀ hχ η T hT hNreg
      hCrle hCg n m hm hE4
  obtain ⟨hgCr0, hgCr, hg1⟩ :=
    timeReg_layer_ampRows_ring_s_cyl_6_aux_gaugeCr_le NStar Cr Cg K hK χ₀ hχ η T hT
        hNreg hCrle hCg m hm
  obtain ⟨hNe, -, -, hP, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle m hm
  set N : ℝ := T.pl.N m
  set β : ℝ := (T.pl.P m).β
  set G : ℝ := T.gaugeL Cg m with hGdef
  set Gr : ℝ := (T.pl.P m).gauge (Cr (T.pl.P m).β)
  set σ : ℝ := Real.sqrt (κc * T.pl.Aflat4 m) with hσdef
  have hN1 : 1 ≤ N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hN0 : 0 < N := by linarith
  have hG0 : 0 ≤ G := by linarith
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hGN : G ≤ N ^ (β / 4) := by rw [hGdef]; unfold TowerData.gaugeL; exact hP
  have hsqg : σ ≤ G := by
    rw [hσdef]
    calc Real.sqrt (κc * T.pl.Aflat4 m) ≤
          Real.sqrt (G * G) := Real.sqrt_le_sqrt (mul_le_mul hκg1 hAg (by linarith) hG0)
      _ = G := Real.sqrt_mul_self hG0
  refine ⟨henv1, ?_, ?_⟩
  · have h3 := hpow 3 (by norm_num)
    have hggs : Gr * Gr * σ ≤ G ^ 3 := by
      calc Gr * Gr * σ ≤ G * G * G := mul_le_mul (mul_le_mul hgCr hgCr hgCr0 hG0) hsqg hσ0
            (mul_nonneg hG0 hG0)
        _ = G ^ 3 := by ring
    calc 2 ^ n * 1 * κc⁻¹ * (Layer.rowG 18 n * Gr * 1) * (Gr * 1) * σ =
          a1 * (Gr * Gr * σ) := by rw [ha1]; ring
      _ ≤ a1 * G ^ 3 := mul_le_mul_of_nonneg_left hggs ha10
      _ ≤ a1 * envU Cg T n m := mul_le_mul_of_nonneg_left h3 ha10
      _ ≤ (1 + a1 + a2) * envU Cg T n m := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  · set X : ℝ := Layer.rowG 18 n * Gr * 1 with hXdef
    have hX0 : 0 ≤ X := by rw [hXdef, mul_one]; exact mul_nonneg hrowG hgCr0
    have hXY : X ≤ R * G := by
      rw [hXdef, mul_one]; exact mul_le_mul (le_max_right _ _) hgCr hgCr0 hR0
    have hY1 : 1 ≤ R * G := by nlinarith
    set CEv : ℝ := 2 ^ n * 1 * (2 ^ n * 1 * X + 2 ^ n * 1 * X) *
        ((max 1 (2 ^ n * 1 * (2 ^ n * 1 * X * X + 2 ^ n * 1 * X * X) /
          ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2)) ^ n / ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2) with hCEv
    have hCE : CEv ≤ Cce * G ^ (2 * n + 1) := by
      have h := timeReg_layer_ampRows_ring_s_cyl_6_aux_CE_le n X (R * G) hX0 hY1 hXY
      rw [hCEv]; refine h.trans (le_of_eq ?_); rw [hCcedef, mul_pow]; ring
    have hGrpow : Gr ^ (n + 3) ≤ R ^ (n + 3) * G ^ (n + 3) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hgCr0 (hgCr.trans (by nlinarith)) _
    have henv0 : 0 ≤ envU Cg T n m := by linarith
    have hσf0 : 0 ≤ T.pl.sigmaFlat m := Real.sqrt_nonneg _
    set Sd : ℝ := (envU Cg T n m + T.pl.sigmaFlat m) * N ^ (-2 + 2 * β) * G with hSd
    have hSdEq : (envU Cg T n m + T.pl.sigmaFlat m) * T.pl.N m ^ (-2 + 2 * T.betaL m) *
        T.gaugeL Cg m = Sd := by
      rfl
    have hSd0 : 0 ≤ Sd := by
      rw [hSd]; exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hN0.le _)) hG0
    have hσle : T.pl.sigmaFlat m ≤ Real.sqrt κc * Cs * N ^ (3 / 2 * β) := hσf m hm hN0
    have hGtot : G ^ (2 * n + 1) * G ^ (n + 3) * G * G ≤ N ^ (β / 4 * (((3 * n + 6 : ℕ)) : ℝ)) := by
      calc G ^ (2 * n + 1) * G ^ (n + 3) * G * G = G ^ (3 * n + 6) := by ring
        _ ≤ (N ^ (β / 4)) ^ (3 * n + 6) := pow_le_pow_left₀ hG0 hGN _
        _ = N ^ (β / 4 * (((3 * n + 6 : ℕ)) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    have hm0 := timeReg_layer_ampRows_ring_s_cyl_6_aux_m0β_mul β hβ
    have hcapR : ((n : ℝ) + 1) * β ≤ 1 / 8 + 3 * β := by
      have h1 : ((n : ℝ) + 1) ≤ (Tower.m0β β : ℝ) + 2 := by exact_mod_cast hcap
      nlinarith
    have hb : β / 4 * (((3 * n + 6 : ℕ)) : ℝ) = 3 / 4 * (((n : ℝ) + 1) * β) + 3 / 4 * β := by
      push_cast; ring
    have hexp1 : β / 4 * (((3 * n + 6 : ℕ)) : ℝ) + (-2 + 2 * β) ≤ -(1 : ℝ) := by rw [hb]; linarith
    have hexp2 : β / 4 * (((3 * n + 6 : ℕ)) : ℝ) + (-2 + 2 * β) + 3 / 2 * β ≤ -(1 : ℝ) := by
      rw [hb]; linarith
    have hNp1 : N ^ (β / 4 * (((3 * n + 6 : ℕ)) : ℝ)) * N ^ (-2 + 2 * β) ≤ 1 := by
      rw [← Real.rpow_add hN0]; exact (Real.rpow_le_rpow_of_exponent_le hN1 hexp1).trans
          (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num))
    have hNp2 : N ^ (β / 4 * (((3 * n + 6 : ℕ)) : ℝ)) * N ^ (-2 + 2 * β) * N ^ (3 / 2 * β) ≤ 1 := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
      exact (Real.rpow_le_rpow_of_exponent_le hN1 hexp2).trans
          (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num))
    have hX22 : 0 ≤ N ^ (-2 + 2 * β) := Real.rpow_nonneg hN0.le _
    rw [hSdEq]
    have hCsK : 0 ≤ Real.sqrt κc * Cs := mul_nonneg (Real.sqrt_nonneg _) (le_trans zero_le_one hCs1)
    have hq0 : 0 ≤ KE * Gr ^ (n + 3) * (Kn * Sd) :=
      mul_nonneg (mul_nonneg hKE (pow_nonneg hgCr0 _)) (mul_nonneg hKn hSd0)
    have hq1 : 0 ≤ Cce * G ^ (2 * n + 1) := mul_nonneg hCce0 (pow_nonneg hG0 _)
    have hq2 : 0 ≤ (Cce * G ^ (2 * n + 1)) * (KE * (R ^ (n + 3) * G ^ (n + 3)) * (Kn * Sd)) :=
      mul_nonneg hq1 (mul_nonneg (mul_nonneg hKE (mul_nonneg (pow_nonneg hR0 _) (pow_nonneg hG0 _)))
        (mul_nonneg hKn hSd0))
    have hstep1 : CEv * (KE * Gr ^ (n + 3) * (Kn * Sd)) * σ ≤
        (Cce * G ^ (2 * n + 1)) * (KE * (R ^ (n + 3) * G ^ (n + 3)) * (Kn * Sd)) * G := by
      apply mul_le_mul _ hsqg hσ0 hq2
      exact mul_le_mul hCE (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGrpow hKE)
          (mul_nonneg hKn hSd0)) hq0 hq1
    have hstep2 : (Cce * G ^ (2 * n + 1)) * (KE * (R ^ (n + 3) * G ^ (n + 3)) * (Kn * Sd)) * G =
        Cce * R ^ (n + 3) * KE * Kn * ((G ^ (2 * n + 1) * G ^ (n + 3) * G * G) * N ^ (-2 + 2 * β)) *
          (envU Cg T n m + T.pl.sigmaFlat m) := by
      ring
    have hstep3 : (G ^ (2 * n + 1) * G ^ (n + 3) * G * G) * N ^ (-2 + 2 * β) *
        (envU Cg T n m + T.pl.sigmaFlat m) ≤ (1 + Real.sqrt κc * Cs) * envU Cg T n m := by
      calc (G ^ (2 * n + 1) * G ^ (n + 3) * G * G) * N ^ (-2 + 2 * β) *
            (envU Cg T n m + T.pl.sigmaFlat m)
          ≤ (N ^ (β / 4 * (((3 * n + 6 : ℕ)) : ℝ)) * N ^ (-2 + 2 * β)) *
            (envU Cg T n m + Real.sqrt κc * Cs * N ^ (3 / 2 * β)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hGtot hX22) (by linarith) (add_nonneg henv0 hσf0)
              (mul_nonneg (Real.rpow_nonneg hN0.le _) hX22)
        _ = (N ^ (β / 4 * (((3 * n + 6 : ℕ)) : ℝ)) * N ^ (-2 + 2 * β)) * envU Cg T n m +
              Real.sqrt κc * Cs * (N ^ (β / 4 * (((3 * n + 6 : ℕ)) : ℝ)) * N ^
                (-2 + 2 * β) * N ^ (3 / 2 * β)) := by ring
        _ ≤ 1 * envU Cg T n m + Real.sqrt κc * Cs * 1 :=
          add_le_add (mul_le_mul_of_nonneg_right hNp1 henv0) (mul_le_mul_of_nonneg_left hNp2 hCsK)
        _ ≤ (1 + Real.sqrt κc * Cs) * envU Cg T n m := by
            have : Real.sqrt κc * Cs * 1 ≤ Real.sqrt κc * Cs * envU Cg T n m :=
              mul_le_mul_of_nonneg_left henv1 hCsK
            linarith
    calc CEv * (KE * Gr ^ (n + 3) * (Kn * Sd)) * σ
        ≤ Cce * R ^ (n + 3) * KE * Kn *
          (((G ^ (2 * n + 1) * G ^ (n + 3) * G * G) * N ^ (-2 + 2 * β)) *
            (envU Cg T n m + T.pl.sigmaFlat m)) := by
          linarith
      _ ≤ Cce * R ^ (n + 3) * KE * Kn * ((1 + Real.sqrt κc * Cs) * envU Cg T n m) :=
          mul_le_mul_of_nonneg_left hstep3
            (mul_nonneg (mul_nonneg (mul_nonneg hCce0 (pow_nonneg hR0 _)) hKE) hKn)
      _ = a2 * KE * Kn * envU Cg T n m := by rw [ha2]; ring
      _ ≤ (1 + a1 + a2) * KE * Kn * envU Cg T n m := by
          apply mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hKE) hKn)
              (by linarith)

/-- The node envelope plus a multiple `c ≤ 1` of `sigmaFlat`, times `N ^ (-2 + a * β)` and the
`k`-th power of the gauge, is bounded uniformly in the layer when `a + k / 4 ≤ 4`. -/
theorem envU_add_sigmaFlat_mul_rpow_gaugeL_le_ring (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β) (n : ℕ) :
    ∃ M_S : ℝ, 0 ≤ M_S ∧ ∀ m, 1 ≤ m → ∀ (a : ℝ) (k : ℕ), a + k / 4 ≤ 4 → ∀ c : ℝ, c ≤ 1 →
      (envU Cg T n m + c * T.pl.sigmaFlat m) * T.pl.N m ^ (-2 + a * (T.pl.P m).β) *
        T.gaugeL Cg m ^ k ≤ M_S := by
  obtain ⟨Cs, hCs1, hσf⟩ := sigmaFlat_le_ring NStar Cr Cg K hK χ₀ hχ η T hT
  obtain ⟨U, hU1, hU⟩ := Snd_scale4_ring_aux_unit NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle n
  refine ⟨U + Real.sqrt κc * Cs, by positivity, fun m hm a k hak c hc1 ↦ ?_⟩
  obtain ⟨hNe, -, -, hP, -, -⟩ :=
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
  have hGN : T.gaugeL Cg m ≤ N ^ (β / 4) := by unfold TowerData.gaugeL; exact hP
  have henv : envU Cg T n m ≤ U * N ^ (β / 8) := by
    have := hU m hm 1 (by omega); rwa [pow_one] at this
  have hσle : T.pl.sigmaFlat m ≤ Real.sqrt κc * Cs * N ^ (3 / 2 * β) := hσf m hm hN0
  have h8 : N ^ (β / 8) ≤ N ^ (3 / 2 * β) := Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith)
  have hsum : envU Cg T n m + c * T.pl.sigmaFlat m ≤ (U + Real.sqrt κc * Cs) * N ^ (3 / 2 * β) := by
    have h1 : envU Cg T n m ≤ U * N ^ (3 / 2 * β) :=
      henv.trans (mul_le_mul_of_nonneg_left h8 (by linarith))
    have h2 : c * T.pl.sigmaFlat m ≤ 1 * (Real.sqrt κc * Cs * N ^ (3 / 2 * β)) :=
      mul_le_mul hc1 hσle (Real.sqrt_nonneg _) zero_le_one
    nlinarith
  have hGk : T.gaugeL Cg m ^ k ≤ (N ^ (β / 4)) ^ k := pow_le_pow_left₀ hG0 hGN k
  have hNp : N ^ (3 / 2 * β) * N ^ (-2 + a * β) * (N ^ (β / 4)) ^ k ≤ 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1
        (by nlinarith [mul_nonneg (sub_nonneg.2 hak) hβ.le])
  have hK0 : 0 ≤ U + Real.sqrt κc * Cs := by positivity
  have hX0 : 0 ≤ N ^ (-2 + a * β) := Real.rpow_nonneg hN0.le _
  calc (envU Cg T n m + c * T.pl.sigmaFlat m) * N ^ (-2 + a * β) * T.gaugeL Cg m ^ k
      ≤ ((U + Real.sqrt κc * Cs) * N ^ (3 / 2 * β)) * N ^ (-2 + a * β) * (N ^ (β / 4)) ^ k :=
        mul_le_mul (mul_le_mul_of_nonneg_right hsum hX0) hGk (pow_nonneg hG0 k)
          (mul_nonneg (mul_nonneg hK0 (Real.rpow_nonneg hN0.le _)) hX0)
    _ = (U + Real.sqrt κc * Cs) *
        (N ^ (3 / 2 * β) * N ^ (-2 + a * β) * (N ^ (β / 4)) ^ k) := by ring
    _ ≤ (U + Real.sqrt κc * Cs) * 1 := mul_le_mul_of_nonneg_left hNp hK0
    _ = U + Real.sqrt κc * Cs := mul_one _

end SolutionConstruction
end Ring
end EulerBlowup
