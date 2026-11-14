/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.SolutionConstruction.LayerRows.BgTimeData

public import EulerBlowup.SolutionConstruction.LayerRows.Layer.Absorption
public import EulerBlowup.SolutionConstruction.FanRing.BaseSmooth.Smoothness
public import EulerBlowup.SolutionConstruction.LayerRows.JunkRatio.SegmentRows

/-!
# Time regularity of one layer

Each layer of the ring tower has the time rows `LayerTimeRowsRing`, with rates bounded by the gauge
and the junk ratio (`timeReg_layer_ring`), and each node recipe has the background time data
`BgTimeDataRing` at the head rates `Lh m` (`timeReg_layer_head_ring`). The displacement scales of
the layers are bounded uniformly in `m` (`timeReg_layer_ring_s_cyl_6_aux_Snd_le_scale4_growV2u`),
with `P³ sqrt (κc A_flat) ≤ Kg envU`.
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

/-- `P³ sqrt (κc A_flat) ≤ Kg envU`. -/
theorem timeReg_layer_ring_s_cyl_6_aux_gauge3sigma_le_envU (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (n : ℕ) :
    ∃ Kg : ℝ, 0 ≤ Kg ∧ ∀ m, 1 ≤ m → κc ≤ T.gaugeL Cg m → 1 ≤ T.pl.Aflat4 m →
    T.pl.Aflat4 m ≤ T.gaugeL Cg m →
      T.gaugeL Cg m ^ (3 : ℕ) * Real.sqrt (κc * T.pl.Aflat4 m) ≤ Kg * envU Cg T n m := by
  refine ⟨1, zero_le_one, fun m hm hκg1 hA1 hAg ↦ ?_⟩
  have hE4 := Snd_scale4_ring_aux_hE4 (Pr := Pr) Cg n (T.pl.P m).β
  obtain ⟨_, hpow⟩ := Snd_scale4_ring_aux_gaugePow_le_envU NStar Cr Cg K hK χ₀ hχ η T hT hNreg
      hCrle hCg n m hm hE4
  obtain ⟨-, -, _⟩ := timeReg_layer_ampRows_ring_s_cyl_6_aux_gaugeCr_le NStar Cr Cg K hK χ₀ hχ η T
      hT hNreg hCrle hCg m hm
  have hG0 : 0 ≤ T.gaugeL Cg m := by linarith
  have hsqg : Real.sqrt (κc * T.pl.Aflat4 m) ≤ T.gaugeL Cg m := by
    calc Real.sqrt (κc * T.pl.Aflat4 m) ≤ Real.sqrt (T.gaugeL Cg m * T.gaugeL Cg m) :=
          Real.sqrt_le_sqrt (mul_le_mul hκg1 hAg (by linarith) hG0)
      _ = T.gaugeL Cg m := Real.sqrt_mul_self hG0
  calc T.gaugeL Cg m ^ (3 : ℕ) * Real.sqrt (κc * T.pl.Aflat4 m) ≤
        T.gaugeL Cg m ^ (3 : ℕ) * T.gaugeL Cg m :=
        mul_le_mul_of_nonneg_left hsqg (pow_nonneg hG0 3)
    _ = T.gaugeL Cg m ^ 4 := by ring
    _ ≤ envU Cg T n m := hpow 4 le_rfl
    _ = 1 * envU Cg T n m := (one_mul _).symm

/-- `P^(2n+4) ≤ U'' N^(β/8)`. -/
theorem timeReg_layer_ring_s_cyl_6_aux_gaugePow_le_N8 (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (n : ℕ) :
    ∃ U'' : ℝ, 1 ≤ U'' ∧ ∀ m, 1 ≤ m → T.gaugeL Cg m ^ (2 * n + 4) ≤
      U'' * T.pl.N m ^ ((T.pl.P m).β / 8) := by
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨l₀, hl₀⟩ := hFS.exceptional n
  have hroom := fun m hm ↦ Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle m hm
  have hgge := fun m hm ↦ Snd_scale4_ring_aux_gauge_ge' NStar Cr Cg K hK χ₀ hχ η T hT hCg m hm
  set M : ℕ → ℝ := fun m ↦ T.gaugeL Cg m ^ (2 * n + 4) with hM
  have hM0 : ∀ m, 1 ≤ m → 0 ≤ M m := fun m hm ↦ by rw [hM]; exact pow_nonneg (hgge m hm).2.2.2 _
  set S : ℝ := ∑ m ∈ Finset.range l₀, (if 1 ≤ m then M m else 0)
  have hT0 : ∀ m', 0 ≤ (if 1 ≤ m' then M m' else 0) := fun m' ↦ by
    split_ifs with h; exacts [hM0 m' h, le_rfl]
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun m _ ↦ hT0 m
  refine ⟨1 + S, by linarith, fun m hm ↦ ?_⟩
  obtain ⟨hNe, -, -, -, -, hunit⟩ := hroom m hm
  obtain ⟨-, -, hg1, hG0⟩ := hgge m hm
  have hN1 : 1 ≤ T.pl.N m := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hN0 : 0 < T.pl.N m := by linarith
  have hβ : 0 < (T.pl.P m).β := (T.pl.P m).β_pos
  have hN8 : 1 ≤ T.pl.N m ^ ((T.pl.P m).β / 8) := Real.one_le_rpow hN1 (by positivity)
  rcases Nat.lt_or_ge m l₀ with hlt | hge
  · have h1 : M m ≤ S := by
      have := Finset.single_le_sum (f := fun m' ↦ if 1 ≤ m' then M m' else 0) (fun m' _ ↦ hT0 m')
          (Finset.mem_range.mpr hlt)
      simpa [hm] using this
    calc T.gaugeL Cg m ^ (2 * n + 4) = M m := rfl
      _ ≤ (1 + S) * 1 := by linarith
      _ ≤ (1 + S) * T.pl.N m ^ ((T.pl.P m).β / 8) := mul_le_mul_of_nonneg_left hN8 (by linarith)
  · have hguard : n ≤ Tower.m0β (T.pl.P m).β := hl₀ m hge
    have hE4 := Snd_scale4_ring_aux_hE4 (Pr := Pr) Cg n (T.pl.P m).β
    obtain ⟨_, hpow⟩ := Snd_scale4_ring_aux_gaugePow_le_envU NStar Cr Cg K hK χ₀ hχ η T hT hNreg
        hCrle hCg n m hm hE4
    have hG4 : T.gaugeL Cg m ^ 4 ≤ envU Cg T n m := hpow 4 le_rfl
    have hu := hunit n hguard
    have hroomU : envU Cg T n m ^ (Tower.m0β (T.pl.P m).β + 1) ≤ T.pl.N m ^ ((T.pl.P m).β / 8) := by
      have hX : 0 < T.pl.N m ^ (-(13 / 8 * (T.pl.P m).β)) := Real.rpow_pos_of_pos hN0 _
      have h := hu
      rw [← le_div_iff₀ hX] at h
      refine h.trans (le_of_eq ?_)
      rw [div_eq_iff hX.ne', ← Real.rpow_add hN0]; congr 1; ring
    have hexpN : 2 * n + 4 ≤ 4 * (Tower.m0β (T.pl.P m).β + 1) := by omega
    calc T.gaugeL Cg m ^ (2 * n + 4) ≤
          T.gaugeL Cg m ^ (4 * (Tower.m0β (T.pl.P m).β + 1)) := pow_le_pow_right₀ hg1 hexpN
      _ = (T.gaugeL Cg m ^ 4) ^ (Tower.m0β (T.pl.P m).β + 1) := by rw [pow_mul]
      _ ≤ envU Cg T n m ^ (Tower.m0β (T.pl.P m).β + 1) := pow_le_pow_left₀ (pow_nonneg hG0 4) hG4 _
      _ ≤ T.pl.N m ^ ((T.pl.P m).β / 8) := hroomU
      _ ≤ (1 + S) * T.pl.N m ^ ((T.pl.P m).β / 8) := by
        nlinarith [Real.rpow_nonneg hN0.le ((T.pl.P m).β / 8)]

/-- The growth displacement scale is bounded uniformly in `m`. -/
private theorem timeReg_layer_ring_s_cyl_6_aux_SndGrow_leV2u (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β) (n : ℕ) :
    ∃ M_S : ℝ, 0 ≤ M_S ∧ ∀ m, 1 ≤ m →
      (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * T.pl.N m ^
        (-2 + 11 / 4 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2 ≤ M_S := by
  obtain ⟨M_S, hM0, hM⟩ := envU_add_sigmaFlat_mul_rpow_gaugeL_le_ring NStar Cr Cg K hK χ₀ hχ η T
      hT hNreg hCrle n
  refine ⟨M_S, hM0, fun m hm ↦ hM m hm (11 / 4) 2 (by norm_num) _ ?_⟩
  have h :=
    (Tower.schedule_sizes_ring _ T Cg (m + 1) (hT.state (m + 1) (by omega))).1 (m + 1)
      (by omega) le_rfl
  linarith [h.2.1]

/-- The growth displacement scale is at most `Cδ N^(-2+4β) P` where the gauge exceeds `10 / ψ₀`. -/
theorem timeReg_layer_ring_s_cyl_6_aux_Snd_le_scale4_growV2u (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (n : ℕ) :
    ∃ Cδ : ℝ, 0 ≤ Cδ ∧ ∀ m, 1 ≤ m → 10 / T.pl.psi0 m ≤ T.gaugeL Cg m →
      (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * T.pl.N m ^
        (-2 + 11 / 4 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2 ≤
        Cδ * (T.pl.N m ^ (-2 + 4 * (T.pl.P m).β) * T.gaugeL Cg m) := by
  obtain ⟨Cδ, hCδ0, h⟩ := Snd_le_scale4_grow_ring NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle hCg n
  refine ⟨Cδ, hCδ0, fun m hm hγ ↦ ?_⟩
  have h' := h m hm hγ
  unfold SndGrow Rnd at h'
  exact h'

/-- The node offset of layer `m` is smooth on every era, has time derivatives of orders `1` to
`n + 1` bounded uniformly in the era, and stays within `r₀ / 2` of the node. -/
private theorem nodeRel_era_bounds_ring (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (n : ℕ) (X : ℕ → ℝ) (hX0 : ∀ i, 0 ≤ X i)
    (hxcRows : ∀ j' ≤ n + 1, ∀ t ∈ Ico 0 T.pl.Tstar,
      ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤ X j')
    (hnode : ∀ j' ≤ n + 1, ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar, ∀ m : ℕ, 1 ≤ m → T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin j' (T.node m) (Ici (T.pl.tIn m)) t‖ ≤ C) (m : ℕ) (hm : 1 ≤ m) :
    (∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁, ContDiffOn ℝ ∞ (T.nodeRel m) (Icc (T.pl.tIn m) t')) ∧
    (∃ Y : ℝ, 0 ≤ Y ∧ ∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁, ∀ l, 1 ≤ l → l ≤ n + 1 →
      ∀ s ∈ Icc (T.pl.tIn m) t',
        ‖iteratedDerivWithin l (T.nodeRel m) (Icc (T.pl.tIn m) t') s‖ ≤ Y) ∧
    (∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁, ∀ s ∈ Icc (T.pl.tIn m) t',
      ‖T.nodeRel m s‖ < g.r₀ / 2) := by
  have hsf := staircase_facts_ring NStar Cr Cg T hT
  have hmono : Monotone T.pl.t := hsf.t_strictMono.monotone
  have htIn0 : 0 ≤ T.pl.tIn m := by
    change 0 ≤ T.pl.t (m - 1); rw [← hsf.t_zero]; exact hmono (Nat.zero_le _)
  have hxcS : ContDiffOn ℝ ∞ T.xc (Ici 0 ∩ Iio T.pl.Tstar) := by rw [Set.Ici_inter_Iio]; exact hΘ.xc
  have hT' : ∀ k₁, ∀ t' ∈ T.pl.I k₁, t' < T.pl.Tstar :=
    fun k₁ t' ht' ↦ lt_of_le_of_lt ht'.2 (hsf.t_lt (k₁ + 1))
  have hera' : ∀ k₁, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁, T.pl.tIn m < t' := fun k₁ hk₁ t' ht' ↦
    lt_of_lt_of_le (show T.pl.t (m - 1) < T.pl.t m from hsf.t_strictMono (by omega))
      ((hmono hk₁).trans ht'.1)
  have hC : ∀ l : ℕ, ∃ C : ℝ, l ≤ n + 1 → ∀ t ∈ Ico 0 T.pl.Tstar, ∀ m' : ℕ, 1 ≤ m' →
      T.pl.tIn m' ≤ t → ‖iteratedDerivWithin l (T.node m') (Ici (T.pl.tIn m')) t‖ ≤ C := by
    intro l
    by_cases hl : l ≤ n + 1
    · obtain ⟨C, hC⟩ := hnode l hl; exact ⟨C, fun _ ↦ hC⟩
    · exact ⟨0, fun h ↦ absurd h hl⟩
  choose Cn hCn using hC
  have hRR := fun k₁ (hk₁ : m ≤ k₁) t' (ht' : t' ∈ T.pl.I k₁) (l : ℕ) (hl : l ≤ n + 1) ↦
    timeReg_layer_ring_s_cyl_7_aux_nodeRelRows T m htIn0 (hera' k₁ hk₁ t' ht') (hT' k₁ t' ht') hxcS
      (hΘ.node m) l (X l) (Cn l)
      (fun s hs ↦ hxcRows l hl s ⟨htIn0.trans hs.1, lt_of_le_of_lt hs.2 (hT' k₁ t' ht')⟩)
      (fun s hs ↦ hCn l hl s ⟨htIn0.trans hs.1, lt_of_le_of_lt hs.2 (hT' k₁ t' ht')⟩ m hm hs.1)
  refine ⟨fun k₁ hk₁ t' ht' ↦ (hRR k₁ hk₁ t' ht' 0 (Nat.zero_le _)).1,
    ⟨∑ l ∈ Finset.range (n + 2), (|Cn l| + X l),
      Finset.sum_nonneg fun l _ ↦ add_nonneg (abs_nonneg _) (hX0 l),
      fun k₁ hk₁ t' ht' l _ hln s hs ↦ ((hRR k₁ hk₁ t' ht' l hln).2 s hs).trans ?_⟩,
    fun k₁ hk₁ t' ht' s hs ↦ ?_⟩
  · have h : |Cn l| + X l ≤ ∑ l ∈ Finset.range (n + 2), (|Cn l| + X l) :=
      Finset.single_le_sum (f := fun l ↦ |Cn l| + X l)
        (fun l _ ↦ add_nonneg (abs_nonneg _) (hX0 l)) (Finset.mem_range.2 (by omega))
    linarith only [h, le_abs_self (Cn l)]
  · calc ‖T.nodeRel m s‖ ≤ T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cg m :=
          ((hT.older k₁ (hm.trans hk₁) t' ht' m hm hk₁).1).Lnode.dist s hs
      _ ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1 :=
          timeReg_layer_ampRows_ring_s_cyl_6_aux_scaleMono NStar Cr Cg K hK χ₀ hχ η T hT
            hNreg hCrle hCg m hm
      _ < g.r₀ / 2 := by linarith [hΘ.core0, b.ell0_le, g.R₀_le, g.r₀_pos]

set_option maxHeartbeats 800000 in
-- 406234 heartbeats: 37 `linarith`, 22 `positivity`, 14 `omega`; 528-line proof, 117-line statement
/-- Time regularity of one layer: every layer of the ring tower has the time rows
`LayerTimeRowsRing` with rates bounded by the gauge and the junk ratio. -/
theorem timeReg_layer_ring (NStar Cr Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (hCr0 : ∀ β : ℝ, 0 < β → 0 < Cr β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hNrateR : ∀ (β : ℝ) (hβ : 0 < β),
      Layer.NthrRatesRing g K hK Pr β (Cr β) (hCr0 β hβ).le χ₀ hχ ≤ NStar β)
    (hNkinR : ∀ (β : ℝ) (hβ : 0 < β), Layer.NthrKinRing g β (Cr β) (hCr0 β hβ).le ≤ NStar β)
    (hNssR : ∀ (β : ℝ) (hβ : 0 < β),
      Layer.NthrSSRing g K Pr χ₀ (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ) β (Cr β)
        (hCr0 β hβ).le ≤ NStar β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (n : ℕ)
    (Ψ X : ℕ → ℝ) (hΨ1 : ∀ i, 1 ≤ Ψ i) (hX0 : ∀ i, 0 ≤ X i)
    (hbase : ∀ j' ≤ n, ∀ k : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.θL 0 τ y else 0) t) ≤
        ENNReal.ofReal (CbaseRT Pr g b κc T Ψ X j' k) ∧
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.omL 0 τ y else 0) t) ≤
        ENNReal.ofReal (CbaseRT Pr g b κc T Ψ X j' k) ∧
      ∀ i : Fin 2, Analysis.cnormOn (Layer.halfPlaneN g (T.xc t) ∩
        Ring3D.halfPlane (3 * g.r₀ / 4)) k
        (SolutionConstruction.Designed.dtj j' (fun τ y ↦
          if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ y i else 0) t) ≤
          ENNReal.ofReal (CbaseRT Pr g b κc T Ψ X j' k))
    (hsteer : ∀ j' ≤ n, ∀ k : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar,
      cnorm k (SolutionConstruction.Designed.dtj j' T.omSt t) ≤
        ENNReal.ofReal (EsteerKinR g b η Ψ X j' k) ∧
      ∀ i : Fin 2, cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦ T.vSt τ y i) t) ≤
        ENNReal.ofReal (EsteerKinR g b η Ψ X j' k))
    (hxcRows : ∀ j' ≤ n + 1, ∀ t ∈ Ico 0 T.pl.Tstar, ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤ X j')
    (hnode : ∀ j' ≤ n + 1, ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar, ∀ m : ℕ, 1 ≤ m → T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin j' (T.node m) (Ici (T.pl.tIn m)) t‖ ≤ C)
    (Kn : ℝ) (hKn : 1 ≤ Kn)
    (hnodeRel : ∀ m, 1 ≤ m → ∀ j', 1 ≤ j' → j' ≤ n + 1 → j' ≤ Tower.m0β (T.pl.P m).β + 2 →
      ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      (T.pl.t m ≤ t → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn * Snd Cg T n m) * (Kn * Rnd Cg T n m) ^ (j' - 1)) ∧
      (t < T.pl.t m → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn * SndGrow Cg T n m) * (Kn * RndGrow Cg T n m) ^ (j' - 1)))
    (m₁ : ℕ)
    (hsupp : ∀ m, m₁ ≤ m → 1 ≤ m → ∀ s ≤ n,
      Real.log (T.pl.N m) ^ EbudRT b η T n (T.pl.P m).β *
        (Kn * SndGrow Cg T n m * T.pl.N m ^ (3 / 4 * (T.pl.P m).β * n) * T.pl.N (m - 1)) *
          (2 * Kn * (T.pl.psi0 (m + 1) * T.pl.sigmaFlat m)) ^ s ≤ 1)
    (hSndle : ∀ m, 1 ≤ m → Snd Cg T n m ≤ SndGrow Cg T n m)
    (hVel0 : ∀ t ∈ Ico 0 T.pl.Tstar, ∀ m : ℕ, 1 ≤ m → T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin 1 (T.node m) (Ici (T.pl.tIn m)) t‖ ≤ T.pl.N (m - 1))
    (hprof : ∀ m, 1 ≤ m → CprofR Pr g b T.pl.base.N0 (fun j' k ↦ CsteerKinR g η j' k) (T.pl.P m).β ^
      3 ≤ Real.log (T.pl.N m))
    (hgen : T.pl.GenRows n)
    (hnodeVel : ∀ (Cδ : ℝ), 1 ≤ Cδ → ∀ (KS : ℝ), 1 ≤ KS →
    ∃ Kv : ℝ, 1 ≤ Kv ∧ ∀ (m : ℕ), 1 ≤ m → n ≤ (T.pl.P m).m0 →
      Kn * Snd Cg T n m ≤ Cδ * (T.pl.N m ^ (-(2 : ℝ) + 4 * (T.pl.P m).β) *
        (T.pl.P m).gauge (Cg (T.pl.P m).β)) →
      Kn * SndGrow Cg T n m ≤ Cδ *
        (T.pl.N m ^ (-(2 : ℝ) + 4 * (T.pl.P m).β) * (T.pl.P m).gauge (Cg (T.pl.P m).β)) →
      Kn * Snd Cg T n m ≤ KS → Kn * SndGrow Cg T n m ≤ KS →
      T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ≤ min (1 / 8) (g.R₀ / 16) →
      ∀ (L : ℝ), (SolutionConstruction.Reg.rate T.pl Cg m ≤ L ∧
        ∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
          ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
          T.IsKinOnRing m t' R → Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1))
            (Cr (T.pl.P m).β) →
          Layer.AmpBound (T.pl.P m) R → Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ →
          T.pl.N (m - 1) ≤ K₄.P → Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₄ n L) →
      ∀ (bbar bbar' : ℝ), 0 ≤ bbar → 0 ≤ bbar' →
        (∀ k₁, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
          ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
          T.IsKinOnRing m t' R →
          Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
          Layer.AmpBound (T.pl.P m) R →
          Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ → T.pl.N (m - 1) ≤ K₄.P →
          ∀ a ≤ n, ∀ s ∈ Icc (T.pl.t m) t',
            ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc (T.pl.t m) t') s‖ ≤
              bbar * L ^ a) →
        (∀ k₁, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
          ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
          T.IsKinOnRing m t' R →
          Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
          Layer.AmpBound (T.pl.P m) R →
          Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ → T.pl.N (m - 1) ≤ K₄.P →
          ∀ a ≤ n, ∀ s ∈ Icc (T.pl.tIn m + (T.pl.N (m - 1))⁻¹) (T.pl.t m),
            ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s))
              (Icc (T.pl.tIn m + (T.pl.N (m - 1))⁻¹) (T.pl.t m)) s‖ ≤ bbar' * L ^ a) →
        ∃ Ls Ls' Lv Lv' : ℝ, 1 ≤ Ls ∧ 1 ≤ Ls' ∧ 0 ≤ Lv ∧ 0 ≤ Lv' ∧
          Ls ≤ Kv * (L + bbar * Real.sqrt (κc * T.pl.Aflat4 m) +
            Rnd Cg T n m + T.pl.varpiS (m - 1)) ∧
          Ls' ≤ Kv * (L + bbar' * Real.sqrt (κc * T.pl.Aflat4 m) +
            RndGrow Cg T n m + T.pl.varpiS (m - 1)) ∧
          Lv ≤ Kv * LvPin Cg T m ∧ Lv' ≤ Kv * LvGrow Cg T m ∧
          ∀ j' ≤ n + 1, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m < t →
            (T.pl.t m ≤ t → ‖iteratedDerivWithin j' (fun s ↦ T.cwt m s • T.pl.uL m s 0)
              (Ici 0) t‖ ≤ Ls ^ j' * Lv) ∧
            (t < T.pl.t m → ‖iteratedDerivWithin j' (fun s ↦ T.cwt m s • T.pl.uL m s 0) (Ici 0) t‖ ≤
              Ls' ^ (j' + 1) * Lv')) :
    ∃ K' K'' : ℝ, 1 ≤ K'' ∧ ∀ (m : ℕ), 1 ≤ m → n + 1 ≤ Tower.m0β (T.pl.P m).β + 2 →
    ∀ (K₀ : ℝ), 1 ≤ K₀ →
      (∀ l, 1 ≤ l → l < m → ∃ L Ls Ls' Lv Lv' : ℝ, SolutionConstruction.Reg.rate T.pl Cg l ≤ L ∧
        L ≤ K₀ * envU Cg T n l ∧
        LayerTimeRowsRing Cr Cg K hK χ₀ hχ T n l L Ls Ls' Lv Lv') →
      ∃ L Ls Ls' Lv Lv' : ℝ, SolutionConstruction.Reg.rate T.pl Cg m ≤ L ∧ 0 ≤ Ls ∧ 0 ≤ Ls' ∧
      0 ≤ Lv ∧ 0 ≤ Lv' ∧
        L ≤ (1 / 2) * max K₀ K' * ((1 + JunkRatioR Cr K hK χ₀ hχ T n m) * envU Cg T n m) ∧
        Ls ≤ K'' * (max K₀ K' * ((1 + JunkRatioR Cr K hK χ₀ hχ T n m) * envU Cg T n m) +
          T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) ∧
        Ls' ≤ K'' * (max K₀ K' * ((1 + JunkRatioR Cr K hK χ₀ hχ T n m) * envU Cg T n m) +
          T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * T.pl.N m ^ (3 / 4 * (T.pl.P m).β) ∧
        Lv ≤ K'' * LvPin Cg T m ∧ Lv' ≤ K'' * LvGrow Cg T m ∧
        LayerTimeRowsRing Cr Cg K hK χ₀ hχ T n m L Ls Ls' Lv Lv' := by
  classical
  obtain ⟨K', hbg⟩ := timeReg_bgTimeData_ring NStar Cr Cg hNreg K hK χ₀ hχ η thr4 Kc hKc
    hNring hCg hCrle T hT hΘ n Ψ X hΨ1 hX0 hbase hsteer hxcRows hnode Kn hKn
    hnodeRel m₁ hsupp hSndle hVel0 hprof
  obtain ⟨A, hA0, hgenA⟩ := timeReg_layer_ring_s_pot_6_aux_genRowsT_24 NStar Cr Cg T hT n hgen
  obtain ⟨K₄, hK₄1, hAbsorbR⟩ :=
    timeReg_layer_ring_s_cyl_6_aux_bbar_absorbR NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle hCg n
  obtain ⟨Cδ₆, hCδ₆0, hSc4⟩ := Snd_le_scale4_parked_ring NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle n
  obtain ⟨CE₅, hCE₅0, hErowsK⟩ := timeReg_layer_ampRows_ring_s_pot_12_aux_ErowsK (g := g)
      (κc := κc) (Pr := Pr) n
  have hKn0 : 0 ≤ Kn := zero_le_one.trans hKn
  obtain ⟨KE, hKEdef⟩ : ∃ KE : ℝ, KE = CE₅ * ((n : ℝ) + 1) * (1 + 2 * (Kn * Cδ₆)) ^ n := ⟨_, rfl⟩
  have hKE0 : 0 ≤ KE := by rw [hKEdef]; have := mul_nonneg hKn0 hCδ₆0; positivity
  obtain ⟨M_S', hMS'0, hSGle⟩ :=
    timeReg_layer_ring_s_cyl_6_aux_SndGrow_leV2u NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle n
  obtain ⟨Cδ₇, hCδ₇0, hSc4g⟩ :=
    timeReg_layer_ring_s_cyl_6_aux_Snd_le_scale4_growV2u NStar Cr Cg K hK χ₀ hχ η T hT
        hNreg hCrle hCg n
  obtain ⟨Kv, hKv1, hNV⟩ :=
    hnodeVel (max 1 (Kn * (Cδ₆ + Cδ₇))) (le_max_left _ _) (max 1 (Kn * (Cδ₆ + M_S')))
        (le_max_left _ _)
  obtain ⟨Kb, hKb0, hAmpAll⟩ :=
    timeReg_layer_ampRows_ring NStar Cr Cg hNreg K hK χ₀ hχ η thr4 Kc hKc
    hNring hCg hCrle T hT hΘ n Kn hKn hnodeRel hgen
  obtain ⟨Kg, hKg0, hG3⟩ :=
    timeReg_layer_ring_s_cyl_6_aux_gauge3sigma_le_envU NStar Cr Cg K hK χ₀ hχ η T hT
        hNreg hCrle hCg n
  obtain ⟨U'', hU''1, hGP⟩ :=
    timeReg_layer_ring_s_cyl_6_aux_gaugePow_le_N8 NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle hCg n
  have hU''0 : 0 ≤ U'' := zero_le_one.trans hU''1
  obtain ⟨Cϖ, hCϖ0, hϖLe⟩ :=
    fanBridge_errG_base_rows_s_cyl_8_aux_varpiNext NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle n
  have hϖ00 : 0 ≤ T.pl.varpiS 0 :=
    ((SolutionConstruction.fan_currency NStar T.pl hT.toCore).2.2.1 0).2.1.le
  set K'' : ℝ := (1 + A + K₄ * (1 + KE * Kn) + Kn + Kv) +
      Kv * (3 + Kn + Kb * Kg + Kb * U'' + 2 * Cϖ + 2 * T.pl.varpiS 0) with hK''def
  have hK40 : 0 ≤ K₄ := zero_le_one.trans hK₄1
  have hKv0 : 0 ≤ Kv := zero_le_one.trans hKv1
  have hK₄E0 : 0 ≤ K₄ * (1 + KE * Kn) := by positivity
  have hKvC0 : 0 ≤ Kv * (3 + Kn + Kb * Kg + Kb * U'' + 2 * Cϖ + 2 * T.pl.varpiS 0) := by
    positivity
  have hK''1 : 1 ≤ K'' := by rw [hK''def]; linarith only [hK₄E0, hKvC0, hA0, hKn0, hKv1]
  have hKvK'' : Kv ≤ K'' := by rw [hK''def]; linarith only [hK₄E0, hKvC0, hA0, hKn0]
  have hcoef : 1 + A + K₄ * (1 + KE * Kn) + Kn ≤ K'' := by
    rw [hK''def]; linarith only [hKvC0, hKv0]
  refine ⟨max K' 1, K'', hK''1, fun m hm hcap K₀ hK₀ holder ↦ ?_⟩
  obtain ⟨L, hrate, hLle, hlic⟩ := hbg m hm hcap K₀ hK₀ holder
  have hm0 : m ≠ 0 := by omega
  have hNm : T.pl.N m = (T.pl.P m).N := by unfold Tower.TowerData.N; rw [ite_eq_right hm0]
  have hβ : 0 < (T.pl.P m).β := (T.pl.P m).β_pos
  have hsf := staircase_facts_ring NStar Cr Cg T hT
  have hmono : Monotone T.pl.t := hsf.t_strictMono.monotone
  have hK1 : 1 ≤ max K₀ (max K' 1) := hK₀.trans (le_max_left _ _)
  have hI0 : T.pl.t m ∈ T.pl.I m := ⟨le_rfl, hmono (Nat.le_succ m)⟩
  obtain ⟨-, -, ⟨R₀, hKin₀, hAmp₀, K₄₀, hH₀, hGl₀, -⟩, -, -⟩ :=
    hT.older m hm (T.pl.t m) hI0 m hm le_rfl
  obtain ⟨K₅₀, _, -, -, -, hH₀', hGl₀', hNP₀⟩ :=
    timeReg_layer_ampRows_ring_s_pot_12_aux_kinConstRaise R₀ K₄₀ (T.pl.N (m - 1))
      (Cr (T.pl.P m).β) hH₀ hGl₀
  have hL1 : 1 ≤ L :=
    K₅₀.P_one.trans (hlic m le_rfl (T.pl.t m) hI0 R₀ K₅₀ hKin₀ hH₀' hAmp₀ hGl₀' hNP₀).planar.P_le
  have hlicMono : ∀ L', L ≤ L' → ∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
      ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄' : Layer.S4Const),
        T.IsKinOnRing m t' R →
        Layer.RecipeHyp (T.pl.P m) R K₄' (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
        Layer.AmpBound (T.pl.P m) R →
        Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄' → T.pl.N (m - 1) ≤ K₄'.P →
        Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₄' n L' :=
    fun _ hL' k₁ hk₁ t' ht' R K₄' hKin hH hAmp hGl hNP ↦
      bgLicence_mono_ring (hlic k₁ hk₁ t' ht' R K₄' hKin hH hAmp hGl hNP) hL'
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = envU Cg T n m := ⟨_, rfl⟩
  have hUenv : envU Cg T n m = U := hU.symm
  have hJ0 : 0 ≤ JunkRatioR Cr K hK χ₀ hχ T n m :=
    junkRatio_nonneg_ring NStar Cr Cg K hK χ₀ hχ η T hT n m
  have hpre := timeReg_layer_ring_s_pot_6_aux_prelude NStar Cr Cg K hK χ₀ hχ hCr0 hNuni hNrateR
    hNkinR hNssR T hT m hm
  have hNprev : 0 < T.pl.N (m - 1) := hpre.2.2.2.2.2.2.1
  have hlog1 : 1 ≤ Real.log (T.pl.N m) := hpre.2.2.2.2.2.2.2.1.1
  have hlogP : 1 ≤ Real.log (T.pl.P m).N := by rw [← hNm]; exact hlog1
  have hU0 : 0 ≤ U := by
    have hK0 : 0 ≤ Layer.Kreg n (T.pl.P m).β := by unfold Layer.Kreg; positivity
    rw [hU]; unfold envU
    exact mul_nonneg (mul_nonneg hK0 (Real.rpow_nonneg (zero_le_one.trans hlog1) _))
        (pow_nonneg hNprev.le 3)
  obtain ⟨U', hU'⟩ : ∃ U' : ℝ, U' = (1 + JunkRatioR Cr K hK χ₀ hχ T n m) * U := ⟨_, rfl⟩
  have hU'0 : 0 ≤ U' := by rw [hU']; positivity
  have hψσ0 : 0 ≤ T.pl.psi0 (m + 1) * T.pl.sigmaFlat m := by
    have := timeReg_bgTimeData_ring_s_for_3_aux_psi0_pos NStar Cr Cg K hK χ₀ hχ η T hT
        (m + 1) (by omega)
    unfold Tower.TowerData.psi0 Tower.TowerData.sigmaFlat
    exact mul_nonneg this.le (Real.sqrt_nonneg _)
  have hMU0' : 0 ≤ max K₀ (max K' 1) * U' := mul_nonneg (zero_le_one.trans hK1) hU'0
  have hLhalf : L ≤ 1 / 2 * max K₀ (max K' 1) * U' := by
    rw [hUenv] at hLle; rw [hU']
    exact hLle.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (max_le_max le_rfl (le_max_left _ _)) (by norm_num)) (by positivity))
  have hLU : L ≤ max K₀ (max K' 1) * U' := by linarith only [hLhalf, hMU0']
  obtain ⟨Ls, hLs⟩ : ∃ Ls : ℝ, Ls =
      K'' * (max K₀ (max K' 1) * U' + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) := ⟨_, rfl⟩
  obtain ⟨Lv, hLv⟩ : ∃ Lv : ℝ, Lv = Kv * LvPin Cg T m := ⟨_, rfl⟩
  obtain ⟨Lv', hLv'⟩ : ∃ Lv' : ℝ, Lv' = Kv * LvGrow Cg T m := ⟨_, rfl⟩
  obtain ⟨Ls', hLs'⟩ : ∃ Ls' : ℝ, Ls' = Ls * T.pl.N m ^ (3 / 4 * (T.pl.P m).β) := ⟨_, rfl⟩
  have hLs0 : 0 ≤ Ls := by
    rw [hLs]; exact mul_nonneg (zero_le_one.trans hK''1) (add_nonneg hMU0' hψσ0)
  have hgL0 : 0 ≤ T.gaugeL Cg m := by
    unfold Tower.TowerData.gaugeL Layer.LayerParams.gauge
    exact Real.rpow_nonneg (zero_le_one.trans hlogP) _
  have hNpos : 0 < T.pl.N m := by rw [hNm]; exact Real.exp_pos _
  have hLvPin0 : 0 ≤ LvPin Cg T m := by
    unfold LvPin
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hNpos.le _)) hgL0
  have hLvGrow0 : 0 ≤ LvGrow Cg T m := by
    unfold LvGrow; exact mul_nonneg (Real.rpow_nonneg hNpos.le _) (pow_nonneg hgL0 _)
  have hN34 : 0 ≤ T.pl.N m ^ (3 / 4 * (T.pl.P m).β) := Real.rpow_nonneg hNpos.le _
  have hLs'0 : 0 ≤ Ls' := by rw [hLs']; exact mul_nonneg hLs0 hN34
  have hLv0 : 0 ≤ Lv := by rw [hLv]; exact mul_nonneg hKv0 hLvPin0
  have hLv'0 : 0 ≤ Lv' := by rw [hLv']; exact mul_nonneg hKv0 hLvGrow0
  refine ⟨L, Ls, Ls', Lv, Lv', hrate, hLs0, hLs'0, hLv0, hLv'0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hU, ← hU']; exact hLhalf
  · rw [hLs, hU', hU]
  · rw [hLs', hLs, hU', hU]
  · rw [hLv]; exact mul_le_mul_of_nonneg_right hKvK'' hLvPin0
  · rw [hLv']; exact mul_le_mul_of_nonneg_right hKvK'' hLvGrow0
  have hgCrCg : (T.pl.P m).gauge (Cr (T.pl.P m).β) ≤ T.gaugeL Cg m := by
    unfold Tower.TowerData.gaugeL Layer.LayerParams.gauge
    exact Real.rpow_le_rpow_of_exponent_le hlogP (hCrle _ hβ (T.pl.P m).β_le)
  have htIn0 : 0 ≤ T.pl.tIn m := by
    change 0 ≤ T.pl.t (m - 1); rw [← hsf.t_zero]; exact hmono (Nat.zero_le _)
  have hAfAll : ∀ τ', T.pl.tIn m ≤ τ' → (T.nbg m τ').Aflat = T.pl.Aflat4 m := by
    have htInT : T.pl.tIn m < T.pl.Tstar :=
      lt_of_le_of_lt (show T.pl.t (m - 1) ≤ T.pl.t m from hmono (Nat.sub_le m 1)) (hsf.t_lt m)
    have hc0 := hΘ.core (T.pl.tIn m) htIn0 htInT
    obtain ⟨Cε, -, hjets⟩ := hT.jets
    have hdiff : ∀ i < m, DifferentiableAt ℝ (T.pl.θL i (T.pl.tIn m)) 0 := fun i hi ↦
      (hjets i (T.pl.tIn m) (show T.pl.t i ≤ T.pl.t (m - 1) from hmono (by omega)) htInT).diffθ
    have hins : T.node m (T.pl.tIn m) = T.xc (T.pl.tIn m) :=
      ((hT.state m hm).1).node_ins m hm (by omega)
    exact fun τ' h ↦ (Tower.K0e_nbg_Aflat T m τ' h hc0.fderiv hc0.differentiableAt hdiff hins).1
  have hAf₀ := hAfAll (T.pl.t m) (show T.pl.t (m - 1) ≤ T.pl.t m from hmono (Nat.sub_le m 1))
  have hκg : κc ≤ T.gaugeL Cg m := hH₀'.gauge.kappa.2.1.trans hgCrCg
  have hA1 : 1 ≤ T.pl.Aflat4 m := by rw [← hAf₀]; exact hH₀'.gauge.Aflat.1
  have hAg : T.pl.Aflat4 m ≤ T.gaugeL Cg m := by
    rw [← hAf₀]; exact hH₀'.gauge.Aflat.2.trans hgCrCg
  obtain ⟨hU1, hAbs1, hAbs2⟩ := hAbsorbR m hm hcap hκg hA1 hAg Kn KE hKn0 hKE0
  have hE0 : 0 ≤ envU Cg T n m := zero_le_one.trans hU1
  have hRnd0 : 0 ≤ Rnd Cg T n m := by unfold Rnd; exact add_nonneg hE0 hψσ0
  obtain ⟨hNe, -, -, hgauge, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle m hm
  have hN1 : 1 ≤ T.pl.N m := (Real.one_le_exp zero_le_one).trans hNe
  set ρ₄ : ℝ := T.pl.N m ^ (-(2 : ℝ) + 4 * (T.pl.P m).β) * (T.pl.P m).gauge (Cg (T.pl.P m).β)
    with hρ₄
  have hρ₄0 : 0 ≤ ρ₄ := mul_nonneg (Real.rpow_nonneg hNpos.le _) hgL0
  have hρ₄1 : ρ₄ ≤ 1 := by
    calc ρ₄ ≤ T.pl.N m ^ (-(2 : ℝ) + 4 * (T.pl.P m).β) * T.pl.N m ^ ((T.pl.P m).β / 4) :=
          mul_le_mul_of_nonneg_left hgauge (Real.rpow_nonneg hNpos.le _)
      _ = T.pl.N m ^ (-(2 : ℝ) + 4 * (T.pl.P m).β + (T.pl.P m).β / 4) := by
        rw [← Real.rpow_add hNpos]
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith [(T.pl.P m).β_le])
  have hSp : Snd Cg T n m ≤ Cδ₆ * ρ₄ := by have h := hSc4 m hm; unfold Snd; exact h
  have hδC : Kn * Snd Cg T n m ≤ Kn * Cδ₆ :=
    mul_le_mul_of_nonneg_left (hSp.trans (mul_le_of_le_one_right hCδ₆0 hρ₄1)) hKn0
  have hscale : T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ≤
      T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1 :=
    timeReg_layer_ampRows_ring_s_cyl_6_aux_scaleMono NStar Cr Cg K hK χ₀ hχ η T hT
      hNreg hCrle hCg m hm
  have hρ1 : T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1 ≤ 1 / 16 := by
    obtain ⟨hNe1, -, -, hgauge1, -, -⟩ :=
      Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle 1 le_rfl
    have hN1pos : 0 < T.pl.N 1 := (Real.exp_pos 1).trans_le hNe1
    have hN16 : (16 : ℝ) ≤ T.pl.N 1 := by
      have h := Real.add_one_le_exp (Real.log (T.pl.N 1))
      rw [Real.exp_log hN1pos] at h
      linarith [(junkRatio_eventually_ring_aux_ladder NStar Cr Cg T hT).1]
    unfold Tower.TowerData.gaugeL Tower.TowerData.betaL
    calc T.pl.N 1 ^ (-2 + 2 * (T.pl.P 1).β) * (T.pl.P 1).gauge (Cg (T.pl.P 1).β)
        ≤ T.pl.N 1 ^ (-2 + 2 * (T.pl.P 1).β) * T.pl.N 1 ^ ((T.pl.P 1).β / 4) :=
          mul_le_mul_of_nonneg_left hgauge1 (Real.rpow_nonneg hN1pos.le _)
      _ = T.pl.N 1 ^ (-2 + 2 * (T.pl.P 1).β + (T.pl.P 1).β / 4) := by rw [← Real.rpow_add hN1pos]
      _ ≤ T.pl.N 1 ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [(T.pl.P 1).β_le])
      _ = (T.pl.N 1)⁻¹ := Real.rpow_neg_one _
      _ ≤ 1 / 16 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hN16
  have hρm1 : T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ≤ 1 :=
    hscale.trans (hρ1.trans (by norm_num))
  set MU : ℝ := max K₀ (max K' 1) * U' with hMU
  set PS : ℝ := T.pl.psi0 (m + 1) * T.pl.sigmaFlat m with hPS
  have hMP0 : 0 ≤ MU + PS := add_nonneg hMU0' hψσ0
  have hUU' : U ≤ U' := by rw [hU']; linarith only [mul_nonneg hJ0 hU0]
  have hUMU : U ≤ MU := hUU'.trans (le_mul_of_one_le_left hU'0 hK1)
  have hK0MU : K₀ * U ≤ MU := (mul_le_mul_of_nonneg_left hUU' (zero_le_one.trans hK₀)).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hU'0)
  have hRndMP : Rnd Cg T n m ≤ MU + PS := by
    unfold Rnd; rw [hUenv, ← hPS]; exact add_le_add_left hUMU _
  have hconj : ∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁, ∀ s ∈ Icc (T.pl.tIn m) t',
      T.conjFactor m s = Real.exp ((T.nbg m t').imu s) := fun k₁ _ t' ht' s hs ↦
    conjFactor_eq_exp_imu_fan NStar Cr Cg K hK χ₀ hχ η T hT m s t' hs.1 hs.2
      (lt_of_le_of_lt ht'.2 (hsf.t_lt (k₁ + 1)))
  have hsmD := fun k₁ hk₁ t' ht' R hKin ↦
    timeReg_layer_ring_s_pot_12_aux_omegaSmooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ.core m hm k₁
      hk₁ t' ht' R hKin
  have hSG : n ≤ (T.pl.P m).m0 →
      (∀ j' ≤ n + 1, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.manStart (m + 1) ≤ t →
        ‖iteratedDerivWithin j' (fun s ↦ nodeG T m s - T.pl.Theta m s • T.pl.xi m s) (Ici 0) t‖ ≤
          Ls ^ j' * (T.pl.N m ^ (-(13 / 8 * (T.pl.P m).β)) * T.pl.Agrad m t)) ∧
      (∀ j' ≤ n + 1, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.manStart (m + 1) ≤ t →
        ‖iteratedDerivWithin j' (fun s ↦
          nodeD T m s - (T.conjFactor m s * T.pl.Omega m s) • Layer.shearCLM (T.pl.xi m s))
          (Ici 0) t‖ ≤
            Ls ^ j' * (T.pl.N m ^ (-(13 / 8 * (T.pl.P m).β)) * (T.pl.nu m * |T.pl.Theta m t|)) ∧
        |iteratedDerivWithin j'
            (fun s ↦ inner ℝ (‖T.pl.xi m s‖⁻¹ • T.pl.xi m s)
              ((nodeD T m s) (perp (‖T.pl.xi m s‖⁻¹ • T.pl.xi m s)))) (Ici 0) t| ≤
          Ls ^ j' * (T.pl.N m ^ (-(29 / 8 * (T.pl.P m).β)) * (T.pl.nu m * |T.pl.Theta m t|))) := by
    intro hncap
    obtain ⟨Lg, hLg⟩ : ∃ Lg : ℝ, Lg = L + Kn * Rnd Cg T n m := ⟨_, rfl⟩
    have hLLg : L ≤ Lg := by rw [hLg]; linarith only [mul_nonneg hKn0 hRnd0]
    have hLg1 : 1 ≤ Lg := hL1.trans hLLg
    have hLg0 : 0 ≤ Lg := zero_le_one.trans hLg1
    have hlicg := hlicMono Lg hLLg
    have hgauge1 : 1 ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) := K₅₀.P_one.trans hH₀'.gauge.P
    have hrowG0 : 0 ≤ Layer.rowG 18 n := by unfold Layer.rowG; positivity
    obtain ⟨CE, Cκ, hCE0, hCκ0, hCE, hCκ, hbbarRows⟩ :=
      timeReg_layer_ampRows_ring_s_pot_12_aux_bbarRowsP (κc := κc) (g := g) (Pr := Pr) n 1
        (Layer.rowG 18 n * (T.pl.P m).gauge (Cr (T.pl.P m).β) * 1) ((2 : ℝ) ^ (-(1 / 2 : ℝ)))
        le_rfl (by positivity) (by positivity) hT.kpos
    have hSnd0 : 0 ≤ (envU Cg T n m + T.pl.sigmaFlat m) * T.pl.N m ^ (-2 + 2 * T.betaL m) *
        T.gaugeL Cg m :=
      mul_nonneg (mul_nonneg (add_nonneg hE0 (Real.sqrt_nonneg _)) (Real.rpow_nonneg hNpos.le _))
        hgL0
    obtain ⟨Eb, hEbdef⟩ : ∃ Eb : ℝ, Eb = KE * (T.pl.P m).gauge (Cr (T.pl.P m).β) ^ (n + 3) *
        (Kn * ((envU Cg T n m + T.pl.sigmaFlat m) * T.pl.N m ^
          (-2 + 2 * T.betaL m) * T.gaugeL Cg m)) := ⟨_, rfl⟩
    have hEb0 : 0 ≤ Eb := by
      rw [hEbdef]; exact mul_nonneg (mul_nonneg hKE0 (pow_nonneg (zero_le_one.trans hgauge1) _))
          (mul_nonneg hKn0 hSnd0)
    obtain ⟨bbar, hbbardef⟩ :
        ∃ bbar : ℝ, bbar = A + CE * Eb + Cκ * ((T.pl.P m).gauge (Cr (T.pl.P m).β) * 1) := ⟨_, rfl⟩
    have hbbar0 : 0 ≤ bbar := by rw [hbbardef]; positivity
    have hbbar : ∀ k₁ : ℕ, m ≤ k₁ →
        ∀ t' ∈ T.pl.I k₁,
          ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄' : Layer.S4Const),
        T.IsKinOnRing m t' R → Layer.RecipeHyp (T.pl.P m) R K₄' (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
        Layer.AmpBound (T.pl.P m) R →
        Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄' → T.pl.N (m - 1) ≤ K₄'.P →
        T.pl.manStart (m + 1) < t' →
        ∀ a ≤ n, ∀ s ∈ Icc (T.pl.manStart (m + 1)) t',
          ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s))
            (Icc (T.pl.manStart (m + 1)) t') s‖ ≤ bbar * Lg ^ a := by
      intro k₁ hk₁ t' ht' R K₄' hKin hH hAmp hGl _ hmt' a ha s hs
      obtain ⟨K₅, hK₅P, -, -, -, hH5k, hGl5k, hNP5k⟩ :=
        timeReg_layer_ampRows_ring_s_pot_12_aux_kinConstRaise R K₄' (T.pl.N (m - 1))
          (Cr (T.pl.P m).β) hH hGl
      have hBg := hlicg k₁ hk₁ t' ht' R K₅ hKin hH5k hAmp hGl5k hNP5k
      obtain ⟨K₅', -, -, -, -, -, hwin, htmlt, -, -, -⟩ :=
        timeReg_layer_ring_s_pot_12_aux_siteIdent2 NStar Cr Cg K hK χ₀ hχ η T hT n m hm t' Lg
          (hlicg k₁ hk₁ t' ht') R hKin K₄' hH hAmp hGl
      have hw : T.pl.tIn m + (T.pl.N (m - 1))⁻¹ ≤ T.pl.manStart (m + 1) := hwin
      have htIn₁' : T.pl.tIn m < T.pl.manStart (m + 1) := by linarith only [hw, inv_pos.2 hNprev]
      have htIn₁ := htIn₁'.le
      have hT' : t' < T.pl.Tstar := lt_of_le_of_lt ht'.2 (hsf.t_lt (k₁ + 1))
      have ht'2 : t' < T.pl.t (k₁ + 2) := lt_of_le_of_lt ht'.2 (hsf.t_strictMono (by omega))
      have hAf := hAfAll t' (htIn₁.trans hmt'.le)
      have hW : Kit.Weight.SubMult 1 (fun a ↦ Lg ^ a) :=
        ⟨fun a ↦ pow_pos (lt_of_lt_of_le zero_lt_one hLg1) a, fun i j ↦ by rw [one_mul, pow_add]⟩
      obtain ⟨hξs, hX, hlo, hκs, hP⟩ :=
        timeReg_layer_ampRows_ring_s_pot_12_aux_bbarInputsW3 Cr T n m t' R hKin K₅ hH5k Lg hBg
        htIn₁ hmt' le_rfl (fun a ↦ Lg ^ a) 1 (fun a _ ↦ by simp)
      have has : ContDiffOn ℝ ∞ (T.pl.aGen m) (Icc (T.pl.manStart (m + 1)) t') :=
        (timeReg_layer_ampRows_ring_s_pot_12_aux_aGenSmoothEra NStar Cr Cg K hK χ₀ hχ η T hT
          hΘ m hm k₁ hk₁ t' ht').mono (Icc_subset_Icc htIn₁ le_rfl)
      have hA : Kit.Weight.Bdd A (fun a ↦ Lg ^ a) n (T.pl.aGen m)
          (Icc (T.pl.manStart (m + 1)) t') := by
        intro a ha' u hu
        have hAera : ContDiffOn ℝ ∞ (T.pl.aGen m) (Ici (T.pl.tIn m) ∩ Iio (T.pl.t (k₁ + 2))) :=
          (timeReg_layer_ampRows_ring_s_pot_12_aux_aGenSmoothEra NStar Cr Cg K hK χ₀ hχ η T hT hΘ m
            hm (k₁ + 1) (by omega) _ ⟨hmono (by omega), le_rfl⟩).mono fun u hu ↦ ⟨hu.1, hu.2.le⟩
        rw [timeReg_layer_ampRows_ring_s_cyl_7_aux_rowsEra (T.pl.aGen m) htIn₁ hmt' ht'2 hAera a u
          hu]
        have hev : Ici (T.pl.tIn m) =ᶠ[𝓝 u] Ici (0 : ℝ) := by
          filter_upwards [Ioi_mem_nhds (htIn₁'.trans_le hu.1)] with w hw
          exact propext ⟨fun _ ↦ (htIn0.trans hw.le : (0 : ℝ) ≤ w),
            fun _ ↦ (le_of_lt hw : T.pl.tIn m ≤ w)⟩
        have hset : iteratedDerivWithin a (T.pl.aGen m) (Ici (T.pl.tIn m)) u =
            iteratedDerivWithin a (T.pl.aGen m) (Ici 0) u := by
          unfold iteratedDerivWithin; rw [iteratedFDerivWithin_congr_set hev]
        have h := hgenA m hm k₁ hk₁ a ha' u ⟨hu.1, hu.2.trans ht'.2⟩
        rw [← Real.norm_eq_abs] at h
        rw [hset]
        exact h.trans (le_mul_of_one_le_right hA0 (one_le_pow₀ hLg1))
      have hInle : ∀ l, l < m → T.pl.tIn l ≤ T.pl.tIn m := fun l hl ↦ by
        change T.pl.t (l - 1) ≤ T.pl.t (m - 1); exact hmono (by omega)
      obtain ⟨hnodeSm, hrelSm, hδ0, hyδ⟩ :=
        timeReg_layer_ampRows_ring_s_pot_12_aux_nodeRelP NStar Cr Cg K hK χ₀ hχ η T hT hΘ
          hNreg hCrle n Kn hKn hnodeRel m hm hcap k₁ hk₁ t' ht' Lg hLg1
          (by rw [hLg]; linarith only [hL1]) hU1
      have hd1 : ∀ s ∈ Icc (T.pl.manStart (m + 1)) t', ‖T.nodeRel m s‖ ≤ 1 := fun s hs ↦
        (((hT.older k₁ (hm.trans hk₁) t' ht' m hm hk₁).1).Lnode.dist s
          ⟨htIn₁.trans hs.1, hs.2⟩).trans hρm1
      have hTh := timeReg_layer_ampRows_ring_s_pot_12_aux_bg_thJoint NStar Cr Cg thr4 Kc hKc hNring
          hCg K hK χ₀ hχ η hΘ.cutR T hT hΘ hT.base m k₁ hk₁ t' htIn0 (htIn₁'.trans hmt') ht'2
          (hsf.t_lt (k₁ + 2)) hInle hnodeSm hrelSm
      have hKK : n + 2 ≤ (T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2) := by omega
      have hcoreW : ∀ s ∈ Icc (T.pl.manStart (m + 1)) t',
          HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc s) := fun s hs ↦
        hΘ.core s (htIn0.trans (htIn₁.trans hs.1)) (lt_of_le_of_lt hs.2 hT')
      have hrowsTh : ∀ i ≤ n, ∀ t ∈ Icc (T.pl.tIn m) t',
          ∀ k ≤ (T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2),
          Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ (T.nbg m t').Th s x)
            (Icc (T.pl.tIn m) t') t) ≤
            ENNReal.ofReal ((T.pl.P m).gauge (Cr (T.pl.P m).β) ^ (k + 1) * Lg ^ i) := by
        intro i hi t ht k hk
        have h := hBg.planar.dtThG i hi t ht k hk
        rwa [hK₅P] at h
      have hEpack :
          (∀ c : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ ((T.nbg m t').G s - T.pl.Glt m s) c)
            (Icc (T.pl.manStart (m + 1)) t')) ∧
          ∀ c : Fin 2, Kit.Weight.Bdd Eb (fun a ↦ Lg ^ a) n (fun s ↦
            ((T.nbg m t').G s - T.pl.Glt m s) c)
            (Icc (T.pl.manStart (m + 1)) t') := by
        have hE := fun c ↦ hErowsK T m t' (T.pl.manStart (m + 1)) htIn₁ hmt' hTh _ hKK
            ((T.pl.P m).gauge (Cr (T.pl.P m).β)) Lg
          hgauge1 hLg0 hrowsTh hcoreW (hrelSm.mono (Icc_subset_Icc htIn₁ le_rfl)) Lg hLg1
            le_rfl _ hδ0 hd1
          (fun c' ↦ hyδ (T.pl.manStart (m + 1)) htmlt.le hmt' c') c
        refine ⟨fun c ↦ (hE c).1, fun c a ha u hu ↦ ((hE c).2 a ha u hu).trans ?_⟩
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hLg0 _)
        rw [hEbdef, hKEdef]
        have hsumg : ∑ q ∈ Finset.range (n + 1), (T.pl.P m).gauge (Cr (T.pl.P m).β) ^ (q + 3) ≤
            ((n : ℝ) + 1) * (T.pl.P m).gauge (Cr (T.pl.P m).β) ^ (n + 3) := by
          have h := Finset.sum_le_card_nsmul (Finset.range (n + 1)) (fun q ↦
              (T.pl.P m).gauge (Cr (T.pl.P m).β) ^ (q + 3))
            ((T.pl.P m).gauge (Cr (T.pl.P m).β) ^ (n + 3)) (fun q hq ↦
              pow_le_pow_right₀ hgauge1 (by have := Finset.mem_range.1 hq; omega))
          simp only [Finset.card_range, nsmul_eq_mul] at h
          exact_mod_cast h
        have hSO : Kn * Snd Cg T n m ≤
            Kn * ((envU Cg T n m + T.pl.sigmaFlat m) * T.pl.N m ^
              (-2 + 2 * T.betaL m) * T.gaugeL Cg m) := by
          refine mul_le_mul_of_nonneg_left ?_ hKn0
          unfold Snd
          rw [show T.betaL m = (T.pl.P m).β from rfl]
          have hp2 : T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [hβ])
          have hb : T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m ≤
              T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp2 (Real.sqrt_nonneg _)) hgL0
          linarith only [hb]
        have hS0 : 0 ≤ CE₅ * ∑ q ∈ Finset.range (n + 1),
            (T.pl.P m).gauge (Cr (T.pl.P m).β) ^ (q + 3) := by positivity
        calc _ ≤ CE₅ * (((n : ℝ) + 1) * (T.pl.P m).gauge (Cr (T.pl.P m).β) ^ (n + 3)) *
              (1 + 2 * (Kn * Cδ₆)) ^ n *
              (Kn * ((envU Cg T n m + T.pl.sigmaFlat m) * T.pl.N m ^
                (-2 + 2 * T.betaL m) * T.gaugeL Cg m)) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hsumg hCE₅0)
              (pow_le_pow_left₀ (by linarith) (by linarith) n) (pow_nonneg (by linarith) _)
              (by positivity)) hSO hδ0.le (by positivity)
          _ = _ := by ring
      obtain ⟨hEs, hE'⟩ := hEpack
      obtain ⟨_, hrows⟩ := hbbarRows T m hm t' R hKin hAf hA1 htIn₁ hmt' le_rfl hW (by simp) hξs hX
        hlo A has hA Eb hEs hE' ((T.pl.P m).gauge (Cr (T.pl.P m).β) * 1) hκs
        (by rw [← hK₅P]; exact hP)
      rw [hbbardef]
      simpa using hrows a ha s hs
    have hrateLs : Lg + bbar * Real.sqrt (κc * T.pl.Aflat4 m) ≤ Ls := by
      obtain ⟨-, hσrate⟩ := timeReg_layer_ring_s_cyl_4_aux_sigma_le_rate NStar Cr Cg K hK
          χ₀ hχ η T hT m hm
      have h2 : A * Real.sqrt (κc * T.pl.Aflat4 m) ≤ A * MU :=
        mul_le_mul_of_nonneg_left ((hσrate.trans hrate).trans hLU) hA0
      have h3 : CE * Eb * Real.sqrt (κc * T.pl.Aflat4 m) ≤ K₄ * KE * Kn * MU := by
        rw [← hCE, ← hEbdef, hUenv] at hAbs2
        exact hAbs2.trans (mul_le_mul_of_nonneg_left hUMU (by positivity))
      have h4 : Cκ * ((T.pl.P m).gauge (Cr (T.pl.P m).β) * 1) * Real.sqrt (κc * T.pl.Aflat4 m) ≤
          K₄ * MU := by
        rw [hCκ]; rw [hUenv] at hAbs1
        exact hAbs1.trans (mul_le_mul_of_nonneg_left hUMU hK40)
      have hLgMU : Lg ≤ MU + Kn * (MU + PS) := by
        rw [hLg]; linarith only [hLU, mul_le_mul_of_nonneg_left hRndMP hKn0]
      have hrest : 0 ≤ (1 + A + K₄ * (1 + KE * Kn)) * PS := by positivity
      rw [hLs]
      calc Lg + bbar * Real.sqrt (κc * T.pl.Aflat4 m)
          ≤ (1 + A + K₄ * (1 + KE * Kn) + Kn) * (MU + PS) := by
            rw [hbbardef]; linarith only [hLgMU, h2, h3, h4, hrest]
        _ ≤ K'' * (MU + PS) := mul_le_mul_of_nonneg_right hcoef hMP0
    exact ⟨timeReg_layer_ring_s_pot_12_aux_sitesG NStar Cr Cg K hK χ₀ hχ η T hT hΘ n m hm Lg
        (fun k₁ hk₁ t' ht' ↦ hlicg k₁ hk₁ t' ht') hLg1 bbar hbbar0 hbbar Ls hrateLs hncap,
      timeReg_layer_ring_s_pot_12_aux_sites NStar Cr Cg K hK χ₀ hχ η (fun β hβ _ ↦ hNssR β hβ) T
        hT hΘ n m hm Lg
        (fun k₁ hk₁ t' ht' ↦ hlicg k₁ hk₁ t' ht') hLg1 hconj hsmD bbar hbbar0 hbbar
          Ls hrateLs hncap⟩
  have hNode : n ≤ (T.pl.P m).m0 → ∀ j' ≤ n + 1, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m < t →
      (T.pl.t m ≤ t → ‖iteratedDerivWithin j' (fun s ↦ T.cwt m s • T.pl.uL m s 0)
        (Ici 0) t‖ ≤ Ls ^ j' * Lv) ∧
      (t < T.pl.t m → ‖iteratedDerivWithin j' (fun s ↦ T.cwt m s • T.pl.uL m s 0) (Ici 0) t‖ ≤
        Ls' ^ (j' + 1) * Lv') := by
    intro hncap
    obtain ⟨Lg, hLg⟩ : ∃ Lg : ℝ, Lg = L + Kn * Rnd Cg T n m + T.pl.varpiS (m - 1) := ⟨_, rfl⟩
    have hϖm0 : 0 ≤ T.pl.varpiS (m - 1) :=
      ((SolutionConstruction.fan_currency NStar T.pl hT.toCore).2.2.1 (m - 1)).2.1.le
    have hLLg : L ≤ Lg := by rw [hLg]; linarith only [mul_nonneg hKn0 hRnd0, hϖm0]
    have hLg1 : 1 ≤ Lg := hL1.trans hLLg
    have hlicg := hlicMono Lg hLLg
    have hγ : 10 / T.pl.psi0 m ≤ T.gaugeL Cg m := le_trans (by exact hH₀'.gauge.gammaStar) hgCrCg
    have hSg : SndGrow Cg T n m ≤ Cδ₇ * ρ₄ := by
      have h := hSc4g m hm hγ; unfold SndGrow Rnd; exact h
    have hCδsum : ∀ c, c ≤ Cδ₆ + Cδ₇ → ∀ S, S ≤ c * ρ₄ →
        Kn * S ≤ max 1 (Kn * (Cδ₆ + Cδ₇)) * ρ₄ := fun c hc S hS ↦
      (mul_le_mul_of_nonneg_left hS hKn0).trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hc hKn0).trans (le_max_right _ _)) hρ₄0)
    have hvKS : Kn * Snd Cg T n m ≤ max 1 (Kn * (Cδ₆ + M_S')) :=
      hδC.trans ((mul_le_mul_of_nonneg_left (by linarith only [hMS'0]) hKn0).trans
        (le_max_right _ _))
    have hvKSg : Kn * SndGrow Cg T n m ≤ max 1 (Kn * (Cδ₆ + M_S')) := by
      have h1 : SndGrow Cg T n m ≤ M_S' := by have h := hSGle m hm; unfold SndGrow Rnd; exact h
      exact (mul_le_mul_of_nonneg_left (by linarith only [h1, hCδ₆0]) hKn0).trans
        (le_max_right _ _)
    have hv3 : T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ≤ min (1 / 8) (g.R₀ / 16) :=
      le_min (by linarith only [hscale, hρ1]) (by linarith only [hscale, hΘ.core0, b.ell0_le])
    have hamp := hAmpAll m hm hncap K₀ hK₀ holder Lg hLg1
      (by rw [hLg]; linarith only [zero_le_one.trans hL1]) hlicg
    obtain ⟨Ls₁, Ls₁', Lv₁, Lv₁', hLs₁1, hLs₁'1, hLv₁0, hLv₁'0, hLs₁le, hLs₁'le,
        hLv₁le, hLv₁'le, hrows⟩ :=
      hNV m hm hncap (hCδsum Cδ₆ (by linarith only [hCδ₇0]) _ hSp)
        (hCδsum Cδ₇ (by linarith only [hCδ₆0]) _ hSg) hvKS hvKSg hv3 Lg ⟨hrate.trans hLLg, hlicg⟩
        (Kb * K₀ * T.gaugeL Cg m ^ (3 : ℕ)) (Kb * K₀ * T.gaugeL Cg m ^ (2 * n + 3))
        (by positivity) (by positivity)
        (fun k₁ hk₁ t' ht' R K₄' hKin hH hAmp hGl hNP ↦
          (hamp k₁ hk₁ t' ht' R K₄' hKin hH hAmp hGl hNP).1)
        (fun k₁ hk₁ t' ht' R K₄' hKin hH hAmp hGl hNP ↦
          (hamp k₁ hk₁ t' ht' R K₄' hKin hH hAmp hGl hNP).2)
    have hg3 : T.gaugeL Cg m ^ (3 : ℕ) * Real.sqrt (κc * T.pl.Aflat4 m) ≤ Kg * U :=
      hUenv ▸ hG3 m hm hκg hA1 hAg
    have e3 : T.pl.varpiS (m - 1) ≤ (Cϖ + T.pl.varpiS 0) * (MU + PS) := by
      have hMP1 : 1 ≤ MU + PS := by linarith only [hU1, hUenv, hUMU, hψσ0]
      rcases Nat.lt_or_ge m 2 with hm1 | hm2
      · rw [show m - 1 = 0 by omega]
        linarith only [le_mul_of_one_le_right hϖ00 hMP1, mul_nonneg hCϖ0 hMP0]
      · have h := hϖLe (m - 1) (by omega)
        rw [show m - 1 + 1 = m by omega, show m - 1 + 2 = m + 1 by omega, hUenv, ← hPS] at h
        linarith only [h.trans (mul_le_mul_of_nonneg_left (add_le_add_left hUMU _) hCϖ0),
          mul_nonneg hϖ00 hMP0]
    have e4 : Kb * K₀ * T.gaugeL Cg m ^ (3 : ℕ) * Real.sqrt (κc * T.pl.Aflat4 m) ≤
        Kb * Kg * MU := by
      have h1 := mul_le_mul_of_nonneg_left hg3 (zero_le_one.trans hK₀)
      have h2 := mul_le_mul_of_nonneg_left hK0MU hKg0
      calc _ = Kb * (K₀ * (T.gaugeL Cg m ^ (3 : ℕ) * Real.sqrt (κc * T.pl.Aflat4 m))) := by ring
        _ ≤ Kb * (Kg * MU) := mul_le_mul_of_nonneg_left (h1.trans (by linarith only [h2])) hKb0
        _ = Kb * Kg * MU := by ring
    have hsumv : Lg + Kb * K₀ * T.gaugeL Cg m ^ (3 : ℕ) * Real.sqrt (κc * T.pl.Aflat4 m) +
        Rnd Cg T n m + T.pl.varpiS (m - 1) ≤
        (3 + Kn + Kb * Kg + 2 * Cϖ + 2 * T.pl.varpiS 0) * (MU + PS) := by
      rw [hLg]
      linarith only [hLU, mul_le_mul_of_nonneg_left hRndMP hKn0, e3, e4, hRndMP, hMU0', hψσ0,
        mul_nonneg (mul_nonneg hKb0 hKg0) hψσ0]
    have hfirst : 0 ≤ (1 + A + K₄ * (1 + KE * Kn) + Kn + Kv) * (MU + PS) := by positivity
    have hclock : Kv * (Lg + Kb * K₀ * T.gaugeL Cg m ^ (3 : ℕ) * Real.sqrt (κc * T.pl.Aflat4 m) +
        Rnd Cg T n m + T.pl.varpiS (m - 1)) ≤ Ls := by
      have hx : 0 ≤ Kv * (Kb * U'') * (MU + PS) := by positivity
      rw [hLs, hK''def]
      linarith only [mul_le_mul_of_nonneg_left hsumv hKv0, hfirst, hx]
    have hclockG :
        Kv * (Lg + Kb * K₀ * T.gaugeL Cg m ^ (2 * n + 3) * Real.sqrt (κc * T.pl.Aflat4 m) +
          RndGrow Cg T n m + T.pl.varpiS (m - 1)) ≤ Ls' := by
      have hθ1 : 1 ≤ T.pl.N m ^ (3 / 4 * (T.pl.P m).β) := Real.one_le_rpow hN1 (by positivity)
      have hσG : Real.sqrt (κc * T.pl.Aflat4 m) ≤ T.gaugeL Cg m :=
        (Real.sqrt_le_sqrt (mul_le_mul hκg hAg (zero_le_one.trans hA1) hgL0)).trans_eq
          (Real.sqrt_mul_self hgL0)
      have hGσ : T.gaugeL Cg m ^ (2 * n + 3) * Real.sqrt (κc * T.pl.Aflat4 m) ≤
          U'' * T.pl.N m ^ (3 / 4 * (T.pl.P m).β) := by
        calc _ ≤ T.gaugeL Cg m ^ (2 * n + 3) * T.gaugeL Cg m :=
              mul_le_mul_of_nonneg_left hσG (pow_nonneg hgL0 _)
          _ = T.gaugeL Cg m ^ (2 * n + 4) := by ring
          _ ≤ U'' * T.pl.N m ^ ((T.pl.P m).β / 8) := hGP m hm
          _ ≤ U'' * T.pl.N m ^ (3 / 4 * (T.pl.P m).β) := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [hβ])) hU''0
      have hK₀MU : K₀ ≤ MU := (le_mul_of_one_le_right (zero_le_one.trans hK₀)
        (hUenv ▸ hU1)).trans hK0MU
      have e4g : Kb * K₀ * T.gaugeL Cg m ^ (2 * n + 3) * Real.sqrt (κc * T.pl.Aflat4 m) ≤
          Kb * U'' * MU * T.pl.N m ^ (3 / 4 * (T.pl.P m).β) := by
        have h := mul_le_mul hK₀MU hGσ (by positivity) hMU0'
        calc _ = Kb * (K₀ * (T.gaugeL Cg m ^ (2 * n + 3) * Real.sqrt (κc * T.pl.Aflat4 m))) := by
              ring
          _ ≤ Kb * (MU * (U'' * T.pl.N m ^ (3 / 4 * (T.pl.P m).β))) :=
              mul_le_mul_of_nonneg_left h hKb0
          _ = _ := by ring
      have hcore : Kv * (Lg + Rnd Cg T n m + T.pl.varpiS (m - 1) + Kb * U'' * MU) ≤ Ls := by
        have hx3 : 0 ≤ Kb * K₀ * T.gaugeL Cg m ^ (3 : ℕ) * Real.sqrt (κc * T.pl.Aflat4 m) := by
          positivity
        have h := mul_le_mul_of_nonneg_left (show Lg + Rnd Cg T n m + T.pl.varpiS (m - 1) +
            Kb * U'' * MU ≤ (3 + Kn + Kb * Kg + 2 * Cϖ + 2 * T.pl.varpiS 0) * (MU + PS) +
              Kb * U'' * (MU + PS) by
          linarith only [hsumv, hx3, mul_nonneg (mul_nonneg hKb0 hU''0) hψσ0]) hKv0
        rw [hLs, hK''def]
        linarith only [h, hfirst]
      have hRG : RndGrow Cg T n m = Rnd Cg T n m * T.pl.N m ^ (3 / 4 * (T.pl.P m).β) := rfl
      rw [hLs', hRG]
      calc _ ≤ Kv * ((Lg + Rnd Cg T n m + T.pl.varpiS (m - 1) + Kb * U'' * MU) *
            T.pl.N m ^ (3 / 4 * (T.pl.P m).β)) := mul_le_mul_of_nonneg_left (by
              linarith only [e4g, le_mul_of_one_le_right
                (add_nonneg (zero_le_one.trans hLg1) hϖm0) hθ1]) hKv0
        _ = Kv * (Lg + Rnd Cg T n m + T.pl.varpiS (m - 1) + Kb * U'' * MU) *
            T.pl.N m ^ (3 / 4 * (T.pl.P m).β) := by ring
        _ ≤ Ls * T.pl.N m ^ (3 / 4 * (T.pl.P m).β) := mul_le_mul_of_nonneg_right hcore hN34
    have hLs₁Ls : Ls₁ ≤ Ls := hLs₁le.trans hclock
    have hLs₁'Ls' : Ls₁' ≤ Ls' := hLs₁'le.trans hclockG
    intro j' hj' t ht htin
    refine ⟨fun htm ↦ ((hrows j' hj' t ht htin).1 htm).trans ?_,
      fun htm ↦ ((hrows j' hj' t ht htin).2 htm).trans ?_⟩
    · rw [hLv]; gcongr
    · rw [hLv']; gcongr
  obtain ⟨hnRelC, hnRelRows, hnRelSmall⟩ := nodeRel_era_bounds_ring NStar Cr Cg K hK χ₀ hχ η T hT
    hΘ hNreg hCrle hCg n X hX0 hxcRows hnode m hm
  have hFN := timeReg_layer_ring_s_pot_12_aux_fieldsNode NStar Cr Cg K hK χ₀ hχ η T hT
      hΘ n m hm L hlic
  exact
    { fieldTh := fun j' hj' k t ht htin ↦ (hFN j' hj' k t ht htin).1
      fieldOm := fun j' hj' k t ht htin ↦ (hFN j' hj' k t ht htin).2.1
      fieldV := fun j' hj' k t ht htin i ↦ (hFN j' hj' k t ht htin).2.2 i
      siteCrude := timeReg_layer_ring_s_cyl_8_aux_siteCrude NStar Cr Cg K hK χ₀ hχ η T hT hΘ n m hm
          L hlic hnRelC hnRelRows hnRelSmall
      siteG := fun hcap' ↦ (hSG hcap').1
      siteD := fun hcap' j' hj' t ht hman ↦ ((hSG hcap').2 j' hj' t ht hman).1
      cross := fun hcap' j' hj' t ht hman ↦ ((hSG hcap').2 j' hj' t ht hman).2
      nodeVel := hNode
      nodeVelCrude := timeReg_layer_ring_s_cyl_8_aux_velCrude NStar Cr Cg K hK χ₀ hχ η T hT hΘ n m
          hm L hlic hnRelC hnRelRows hnRelSmall }


/-- The head of `timeReg_layer_ring`: rates `Lh m` such that each node recipe has the background
time data `BgTimeDataRing` at rate `Lh m`. -/
theorem timeReg_layer_head_ring (NStar Cr Cg : ℝ → ℝ)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (n : ℕ)
    (Ψ X : ℕ → ℝ) (hΨ1 : ∀ i, 1 ≤ Ψ i) (hX0 : ∀ i, 0 ≤ X i)
    (hbase : ∀ j' ≤ n, ∀ k : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.θL 0 τ y else 0) t) ≤
        ENNReal.ofReal (CbaseRT Pr g b κc T Ψ X j' k) ∧
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.omL 0 τ y else 0) t) ≤
        ENNReal.ofReal (CbaseRT Pr g b κc T Ψ X j' k) ∧
      ∀ i : Fin 2, Analysis.cnormOn (Layer.halfPlaneN g (T.xc t) ∩
        Ring3D.halfPlane (3 * g.r₀ / 4)) k
        (SolutionConstruction.Designed.dtj j' (fun τ y ↦
          if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ y i else 0) t) ≤
          ENNReal.ofReal (CbaseRT Pr g b κc T Ψ X j' k))
    (hsteer : ∀ j' ≤ n, ∀ k : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar,
      cnorm k (SolutionConstruction.Designed.dtj j' T.omSt t) ≤
        ENNReal.ofReal (EsteerKinR g b η Ψ X j' k) ∧
      ∀ i : Fin 2, cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦ T.vSt τ y i) t) ≤
        ENNReal.ofReal (EsteerKinR g b η Ψ X j' k))
    (hxcRows : ∀ j' ≤ n + 1, ∀ t ∈ Ico 0 T.pl.Tstar, ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤ X j')
    (hnode : ∀ j' ≤ n + 1, ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar, ∀ m : ℕ, 1 ≤ m → T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin j' (T.node m) (Ici (T.pl.tIn m)) t‖ ≤ C)
    (hVel0 : ∀ t ∈ Ico 0 T.pl.Tstar, ∀ m : ℕ, 1 ≤ m → T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin 1 (T.node m) (Ici (T.pl.tIn m)) t‖ ≤ T.pl.N (m - 1)) :
    ∃ (Lh Lsh Lsh' Lvh Lvh' : ℕ → ℝ), ∀ m : ℕ, 1 ≤ m → Tower.m0β (T.pl.P m).β + 2 < n + 1 →
      SolutionConstruction.Reg.rate T.pl Cg m ≤ Lh m ∧ 0 ≤ Lsh m ∧ 0 ≤ Lsh' m ∧
      0 ≤ Lvh m ∧ 0 ≤ Lvh' m ∧
      LayerTimeRowsRing Cr Cg K hK χ₀ hχ T n m (Lh m) (Lsh m) (Lsh' m) (Lvh m) (Lvh' m) ∧
      (∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
        ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
        T.IsKinOnRing m t' R → Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
        Layer.AmpBound (T.pl.P m) R →
        Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ → T.pl.N (m - 1) ≤ K₄.P →
        Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₄ n (Lh m)) := by
  classical
  have hβstep : ∀ k, 1 ≤ k → (T.pl.P (k + 1)).β ≤ (T.pl.P k).β := by
    intro k hk
    obtain ⟨h1, h2, hH⟩ := hT.halving
    have h1' : (T.pl.P 1).β = 1 / 80 := h1
    have h2' : (T.pl.P 2).β = 1 / 80 := h2
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have hk1 : k = 1 := by omega
      subst hk1
      change (T.pl.P 2).β ≤ (T.pl.P 1).β
      rw [h1', h2']
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hj : 1 ≤ j := by omega
      have hβpos : 0 < (T.pl.P (j + 1)).β := (T.pl.P (j + 1)).β_pos
      rcases (hH j hj) with ⟨hE, hN⟩
      by_cases hesc : SolutionConstruction.Escalation.Esc NStar κc T.pl.frakA T.pl.rho (j + 1)
          ((T.pl.P (j + 1)).β / 2)
      · have h : (T.pl.P (j + 2)).β = (T.pl.P (j + 1)).β / 2 := hE hesc
        change (T.pl.P (j + 2)).β ≤ (T.pl.P (j + 1)).β
        rw [h]; linarith
      · have h : (T.pl.P (j + 2)).β = (T.pl.P (j + 1)).β := hN hesc
        change (T.pl.P (j + 2)).β ≤ (T.pl.P (j + 1)).β
        rw [h]
  have hβanti : ∀ l m, 1 ≤ l → l ≤ m → (T.pl.P m).β ≤ (T.pl.P l).β := by
    intro l m hl hlm
    induction m, hlm using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (hβstep k (hl.trans hk)).trans ih
  have hheadDown : ∀ l m, 1 ≤ l → l ≤ m → Tower.m0β (T.pl.P m).β + 2 < n + 1 →
      Tower.m0β (T.pl.P l).β + 2 < n + 1 := by
    intro l m hl hlm hh
    have := junkRatio_eventually_aux_m0_mono (T.pl.P m).β_pos (hβanti l m hl hlm)
    omega
  have CR := timeReg_bgTimeDataCrude_ring NStar Cr Cg hNreg K hK χ₀ hχ η thr4 Kc hKc
    hNring hCg hCrle T hT hΘ n Ψ X hΨ1 hX0 hbase hsteer hxcRows hnode hVel0
  have rows : ∀ m, 1 ≤ m → Tower.m0β (T.pl.P m).β + 2 < n + 1 → ∀ L : ℝ, 1 ≤ L →
      (∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
        ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
        T.IsKinOnRing m t' R → Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
        Layer.AmpBound (T.pl.P m) R →
        Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ → T.pl.N (m - 1) ≤ K₄.P →
        Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₄ n L) →
      LayerTimeRowsRing Cr Cg K hK χ₀ hχ T n m L 0 0 0 0 := by
    intro m hm hhd L _ hlic
    have hncap : ¬ n ≤ (T.pl.P m).m0 := by
      have : Tower.m0β (T.pl.P m).β = (T.pl.P m).m0 := rfl
      omega
    obtain ⟨hnRelC, hnRelRows, hnRelSmall⟩ := nodeRel_era_bounds_ring NStar Cr Cg K hK χ₀ hχ η T
      hT hΘ hNreg hCrle hCg n X hX0 hxcRows hnode m hm
    have hFN := timeReg_layer_ring_s_pot_12_aux_fieldsNode NStar Cr Cg K hK χ₀ hχ η T hT
        hΘ n m hm L hlic
    exact
      { fieldTh := fun j' hj' k t ht htin ↦ (hFN j' hj' k t ht htin).1
        fieldOm := fun j' hj' k t ht htin ↦ (hFN j' hj' k t ht htin).2.1
        fieldV := fun j' hj' k t ht htin i ↦ (hFN j' hj' k t ht htin).2.2 i
        siteCrude := timeReg_layer_ring_s_cyl_8_aux_siteCrude NStar Cr Cg K hK χ₀ hχ η T hT hΘ n m
            hm L hlic hnRelC hnRelRows hnRelSmall
        siteG := fun hcap' ↦ absurd hcap' hncap
        siteD := fun hcap' ↦ absurd hcap' hncap
        cross := fun hcap' ↦ absurd hcap' hncap
        nodeVel := fun hcap' ↦ absurd hcap' hncap
        nodeVelCrude := timeReg_layer_ring_s_cyl_8_aux_velCrude NStar Cr Cg K hK χ₀ hχ η T hT hΘ n
            m hm L hlic hnRelC hnRelRows hnRelSmall }
  have step : ∀ M : ℕ, ∃ f : ℕ → ℝ, ∀ m, 1 ≤ m → m ≤ M → Tower.m0β (T.pl.P m).β + 2 < n + 1 →
      1 ≤ f m ∧ SolutionConstruction.Reg.rate T.pl Cg m ≤ f m ∧
      (∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
        ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
        T.IsKinOnRing m t' R → Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
        Layer.AmpBound (T.pl.P m) R →
        Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ → T.pl.N (m - 1) ≤ K₄.P →
        Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₄ n (f m)) := by
    intro M
    induction M with
    | zero => exact ⟨fun _ ↦ 1, fun m hm hM ↦ absurd hM (by omega)⟩
    | succ M ih =>
      obtain ⟨f, hf⟩ := ih
      by_cases hhd : Tower.m0β (T.pl.P (M + 1)).β + 2 < n + 1
      · obtain ⟨L, hL1, hrate, hlic⟩ := CR (M + 1) (by omega) (fun l hl hlM ↦
          ⟨f l, 0, 0, 0, 0, (hf l hl (by omega) (hheadDown l (M + 1) hl (by omega) hhd)).2.1,
            rows l hl (hheadDown l (M + 1) hl (by omega) hhd) (f l)
              (hf l hl (by omega) (hheadDown l (M + 1) hl (by omega) hhd)).1
              (hf l hl (by omega) (hheadDown l (M + 1) hl (by omega) hhd)).2.2⟩)
        refine ⟨fun m ↦ if m = M + 1 then L else f m, fun m hm hmM hh ↦ ?_⟩
        by_cases hme : m = M + 1
        · subst hme; simp only [ite_true]; exact ⟨hL1, hrate, hlic⟩
        · simp only [hme, ite_false]; exact hf m hm (by omega) hh
      · exact ⟨f, fun m hm hmM hh ↦ by
          by_cases hme : m = M + 1
          · subst hme; exact absurd hh hhd
          · exact hf m hm (by omega) hh⟩
  obtain ⟨l₀, hl₀⟩ := (SolutionConstruction.fan_sched NStar T.pl hT.toCore).exceptional n
  obtain ⟨f, hf⟩ := step l₀
  refine ⟨f, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun m hm hhd ↦ ?_⟩
  have hml : m ≤ l₀ := by grind
  obtain ⟨h1, hr, hl⟩ := hf m hm hml hhd
  exact ⟨hr, le_rfl, le_rfl, le_rfl, le_rfl, rows m hm hhd (f m) h1 hl, hl⟩

end SolutionConstruction
end Ring
end EulerBlowup
