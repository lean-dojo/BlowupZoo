/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.SolutionConstruction.LayerRows.BgPlanar

public import EulerBlowup.SolutionConstruction.LayerRows.Layer.TimeRows

/-!
# Eventual smallness of the supported envelope terms

The supported envelope products of a layer are at most `A N^(-3/2)`
(`timeReg_layer_ring_s_cyl_6_aux_supp_envN`), the budget `EbudRT` is bounded, and eventually the
supported growth terms with the budget power are at most `1`
(`timeReg_layer_ring_s_cyl_6_aux_supp_eventually`). The time regularity of one layer,
`timeReg_layer_ring`, is in `EulerBlowup.SolutionConstruction.LayerRows.Layer.TimeRows`, and
the amplitude rates and absorbed errors in
`EulerBlowup.SolutionConstruction.LayerRows.Layer.Absorption`.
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

set_option maxHeartbeats 1000000 in
-- 399238 heartbeats: 11 `nlinarith`, 9 `linarith`; 143-line proof, 13-line statement
/-- The supported envelope products are at most `A N^(-3/2)`. -/
theorem timeReg_layer_ring_s_cyl_6_aux_supp_envN (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β) (n : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ m, 1 ≤ m → ∀ s ≤ n,
      (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * T.pl.N m ^
        (-2 + 11 / 4 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2 *
          T.pl.N m ^ (3 / 4 * (T.pl.P m).β * n) * T.pl.N (m - 1) *
            (2 * (T.pl.psi0 (m + 1) * T.pl.sigmaFlat m)) ^ s ≤
        A * T.pl.N m ^ (-(3 / 2 : ℝ)) := by
  have hκ := hT.kpos
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨l₀, hl₀⟩ := hFS.exceptional n
  obtain ⟨Cs, hCs1, hsize⟩ := Snd_scale4_ring_aux_size NStar Cr Cg K hK χ₀ hχ η T hT
  obtain ⟨U, hU1, hU⟩ := Snd_scale4_ring_aux_unit NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle n
  set F : ℕ → ℕ → ℝ := fun m s ↦
    (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * T.pl.N m ^
      (-2 + 11 / 4 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2 *
      T.pl.N m ^ (3 / 4 * (T.pl.P m).β * n) * T.pl.N (m - 1) *
        (2 * (T.pl.psi0 (m + 1) * T.pl.sigmaFlat m)) ^ s *
      T.pl.N m ^ (3 / 2 : ℝ) with hFdef
  set R₀ : ℝ := U + Real.sqrt κc * Cs with hR₀
  set S₀ : ℝ := max 1 (2 * (Real.sqrt κc * Cs))
  have hR₀1 : 1 ≤ R₀ := by rw [hR₀]; have := Real.sqrt_nonneg κc; nlinarith
  have hS₀1 : 1 ≤ S₀ := le_max_left _ _
  set Ahead : ℝ := ∑ m ∈ Finset.range l₀, ∑ s ∈ Finset.range (n + 1), |F m s|
  have hAhead0 : 0 ≤ Ahead := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨R₀ * S₀ ^ n + Ahead,
      by have := one_le_pow₀ (M₀ := ℝ) hS₀1 (n := n); nlinarith, fun m hm s hs ↦ ?_⟩
  obtain ⟨hNe, hNp1, -, hP, hNpN, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle m hm
  set N : ℝ := T.pl.N m
  set β : ℝ := (T.pl.P m).β
  have hβ : 0 < β := (T.pl.P m).β_pos
  have hβle : β ≤ 1 / 80 := (T.pl.P m).β_le
  have hN1 : 1 ≤ N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hN0 : 0 < N := by linarith
  have hLHS : (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * N ^ (-2 + 11 / 4 * β) *
      T.gaugeL Cg m ^ 2 *
        N ^ (3 / 4 * β * n) * T.pl.N (m - 1) * (2 * (T.pl.psi0 (m + 1) * T.pl.sigmaFlat m)) ^ s =
          F m s * N ^ (-(3 / 2 : ℝ)) := by
    simp only [hFdef]
    rw [mul_assoc _ (N ^ (3 / 2 : ℝ)), ← Real.rpow_add hN0, show (3 / 2 : ℝ) + -(3 / 2 : ℝ) =
        0 by ring, Real.rpow_zero, mul_one]
  rw [hLHS]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hN0.le _)
  rcases Nat.lt_or_ge m l₀ with hlt | hge
  · have h1 : |F m s| ≤ ∑ s' ∈ Finset.range (n + 1), |F m s'| :=
      Finset.single_le_sum (f := fun s' ↦ |F m s'|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr (by omega))
    have h2 : ∑ s' ∈ Finset.range (n + 1), |F m s'| ≤ Ahead :=
      Finset.single_le_sum (f := fun m' ↦ ∑ s' ∈ Finset.range (n + 1), |F m' s'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hlt)
    have h3 : 0 ≤ R₀ * S₀ ^ n := by positivity
    linarith [le_abs_self (F m s)]
  · have hnm : n ≤ Tower.m0β β := hl₀ m hge
    have hψle1 : T.pl.psi0 (m + 1) ≤ 1 := by
      have h :=
        (Tower.schedule_sizes_ring _ T Cg (m + 1) (hT.state (m + 1) (by omega))).1 (m + 1)
          (by omega) le_rfl
      linarith [h.2.1]
    have hψ0 : 0 < T.pl.psi0 (m + 1) := (hFS.pos m).1
    have hσ0 : 0 ≤ T.pl.sigmaFlat m := by unfold TowerData.sigmaFlat; positivity
    have hG0 : 0 ≤ T.gaugeL Cg m := by
      have hNleq : T.pl.N m = (T.pl.P m).N := by simp [TowerData.N, show m ≠ 0 by omega]
      unfold TowerData.gaugeL LayerParams.gauge; rw [← hNleq]; exact Real.rpow_nonneg
          (Real.log_nonneg hN1) _
    have hGN : T.gaugeL Cg m ≤ N ^ (β / 4) := by unfold TowerData.gaugeL; exact hP
    have henv : envU Cg T n m ≤ U * N ^ (β / 8) := by
      have := hU m hm 1 (by omega); rwa [pow_one] at this
    have henv0 : 0 ≤ envU Cg T n m := by
      unfold envU
      have hK0 : 0 ≤ Layer.Kreg n (T.pl.P m).β := by unfold Layer.Kreg; positivity
      exact mul_nonneg (mul_nonneg hK0 (Real.rpow_nonneg (Real.log_nonneg hN1) _))
          (pow_nonneg (by linarith) 3)
    have hσle : T.pl.sigmaFlat m ≤ Real.sqrt κc * Cs * N ^ (3 / 2 * β) := by
      have hs0 := hsize m hm
      have hXp : 0 < N ^ (3 / 2 * β) := Real.rpow_pos_of_pos hN0 _
      have hsqA : Real.sqrt (T.pl.Aflat m) ≤ Cs * T.pl.psi0 (m + 1) ^ 2 * N ^ (3 / 2 * β) := by
        have h1 := mul_le_mul_of_nonneg_right hs0 hXp.le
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
        _ ≤ Real.sqrt κc * (Cs * 1 * N ^ (3 / 2 * β)) := by
            apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hψ2 (by linarith)) hXp.le
        _ = Real.sqrt κc * Cs * N ^ (3 / 2 * β) := by ring
    have h8 : N ^ (β / 8) ≤ N ^ (3 / 2 * β) := Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith)
    have hRnd : envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m ≤ R₀ * N ^ (3 / 2 * β) := by
      have h1 : envU Cg T n m ≤ U * N ^ (3 / 2 * β) :=
        henv.trans (mul_le_mul_of_nonneg_left h8 (by linarith))
      have h2 : T.pl.psi0 (m + 1) * T.pl.sigmaFlat m ≤ 1 * (Real.sqrt κc * Cs * N ^ (3 / 2 * β)) :=
        mul_le_mul hψle1 hσle hσ0 zero_le_one
      rw [hR₀]; nlinarith
    have hRnd0 : 0 ≤ envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m := by positivity
    have hX32 : 1 ≤ N ^ (3 / 2 * β) := Real.one_le_rpow hN1 (by positivity)
    have hdr : 2 * (T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) ≤ S₀ * N ^ (3 / 2 * β) := by
      have h2 : T.pl.psi0 (m + 1) * T.pl.sigmaFlat m ≤ 1 * (Real.sqrt κc * Cs * N ^ (3 / 2 * β)) :=
        mul_le_mul hψle1 hσle hσ0 zero_le_one
      have h3 : 2 * (Real.sqrt κc * Cs) ≤ S₀ := le_max_right _ _
      nlinarith
    have hdr0 : 0 ≤ 2 * (T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) := by positivity
    have hdrPow : (2 * (T.pl.psi0 (m + 1) * T.pl.sigmaFlat m)) ^ s ≤
        S₀ ^ n * N ^ (3 / 2 * β * n) := by
      have h1 : (2 * (T.pl.psi0 (m + 1) * T.pl.sigmaFlat m)) ^ s ≤ (S₀ * N ^ (3 / 2 * β)) ^ s :=
        pow_le_pow_left₀ hdr0 hdr s
      have hbase1 : 1 ≤ S₀ * N ^ (3 / 2 * β) := by nlinarith
      have h2 : (S₀ * N ^ (3 / 2 * β)) ^ s ≤ (S₀ * N ^ (3 / 2 * β)) ^ n :=
        pow_le_pow_right₀ hbase1 hs
      have h3 : (S₀ * N ^ (3 / 2 * β)) ^ n = S₀ ^ n * N ^ (3 / 2 * β * n) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hN0.le]
      linarith [h3.le, h3.ge]
    have hnβ : β * n ≤ 1 / 8 := by
      have hm0 := timeReg_layer_ampRows_ring_s_cyl_6_aux_m0β_mul β hβ
      have hn' : (n : ℝ) ≤ (Tower.m0β β : ℝ) := by exact_mod_cast hnm
      nlinarith
    have hclock : N ^ (3 / 4 * β * n) ≤ N ^ (3 / 32 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith)
    have hdrN : N ^ (3 / 2 * β * n) ≤ N ^ (3 / 16 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith)
    have hG2 : T.gaugeL Cg m ^ 2 ≤ N ^ (β / 4) * N ^ (β / 4) := by
      rw [sq]; exact mul_le_mul hGN hGN hG0 (Real.rpow_nonneg hN0.le _)
    have hNp : N ^ (3 / 2 * β) * N ^ (-2 + 11 / 4 * β) * (N ^ (β / 4) * N ^ (β / 4)) * N ^
        (3 / 32 : ℝ) * N ^ (β / 4) *
        N ^ (3 / 16 : ℝ) * N ^ (3 / 2 : ℝ) ≤ 1 := by
      repeat rw [← Real.rpow_add hN0]
      exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by nlinarith)
    have hF : F m s ≤ R₀ * S₀ ^ n := by
      simp only [hFdef]
      calc (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * N ^ (-2 + 11 / 4 * β) *
            T.gaugeL Cg m ^ 2 *
            N ^ (3 / 4 * β * n) * T.pl.N (m - 1) * (2 * (T.pl.psi0 (m + 1) * T.pl.sigmaFlat m)) ^
              s * N ^ (3 / 2 : ℝ)
          ≤ (R₀ * N ^ (3 / 2 * β)) * N ^ (-2 + 11 / 4 * β) * (N ^ (β / 4) * N ^ (β / 4)) *
            N ^ (3 / 32 : ℝ) * N ^ (β / 4) * (S₀ ^ n * N ^ (3 / 16 : ℝ)) * N ^ (3 / 2 : ℝ) := by
            have hdrPow' : (2 * (T.pl.psi0 (m + 1) * T.pl.sigmaFlat m)) ^ s ≤
                S₀ ^ n * N ^ (3 / 16 : ℝ) :=
              hdrPow.trans (mul_le_mul_of_nonneg_left hdrN (by positivity))
            gcongr
        _ = (R₀ * S₀ ^ n) * (N ^ (3 / 2 * β) * N ^ (-2 + 11 / 4 * β) * (N ^ (β / 4) * N ^ (β / 4)) *
            N ^ (3 / 32 : ℝ) * N ^ (β / 4) *
            N ^ (3 / 16 : ℝ) * N ^ (3 / 2 : ℝ)) := by ring
        _ ≤ (R₀ * S₀ ^ n) * 1 := mul_le_mul_of_nonneg_left hNp (by positivity)
        _ = R₀ * S₀ ^ n := mul_one _
    linarith

/-- `C (θ a + F bcd) ≤ C (θ + F)(a + bcd)` for nonnegative quantities. -/
private theorem timeReg_layer_ring_s_cyl_6_aux_supp_keyR (C θ F a bcd : ℝ) (hC : 0 ≤ C) (hθ : 0 ≤ θ)
    (hF : 0 ≤ F) (ha : 0 ≤ a) (hb : 0 ≤ bcd) :
    C * (θ * a + F * bcd) ≤ C * (θ + F) * (a + bcd) := by
  have h1 : 0 ≤ C * (θ * bcd) := by positivity
  have h2 : 0 ≤ C * (F * a) := by positivity
  nlinarith

/-- The budget `EbudRT` is at most `CE CprofR`. -/
private theorem timeReg_layer_ring_s_cyl_6_aux_supp_EbudLe (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr) (n : ℕ) :
    ∃ CE : ℝ, 1 ≤ CE ∧ ∀ β : ℝ, n ≤ Tower.m0β β + 1 →
      EbudRT b η T n β ≤ CE * CprofR Pr g b T.pl.base.N0 (fun j' k ↦ CsteerKinR g η j' k) β := by
  set Ψ : ℕ → ℝ := PsiBar T with hΨ
  set N₀ : ℝ := T.pl.base.N0
  set A₀ : ℝ := T.pl.base.A0
  set Θ₀ : ℝ := T.pl.base.Theta0
  set Ts : ℝ := T.pl.Tstar
  have hΨ0 : ∀ l, 0 ≤ Ψ l := fun l ↦ zero_le_one.trans (one_le_PsiBar T l)
  have hCst0 : ∀ j' k, 0 ≤ CsteerKinR g η j' k :=
    fun j' k ↦ timeReg_bgTimeData_ring_s_for_3_aux_CsteerKinR_nonneg g η j' k
  set Fj : ℕ → ℝ := fun j' ↦
      2 ^ j' * ((j'.factorial : ℝ) * (2 * (4 * supUpTo Ψ j' 1 ^ 2 * (j'.factorial : ℝ))) ^ j') *
    (|Θ₀| + (|κc * A₀| * |Ts| + |κc * A₀| * ((j'.factorial : ℝ) * supUpTo Ψ j' 1 ^ j')) /
      N₀ ^ 2) with hFj
  have hFj0 : ∀ j', 0 ≤ Fj j' := fun j' ↦ by
    simp only [hFj]
    have hD : 0 ≤ supUpTo Ψ j' 1 := zero_le_one.trans (le_supUpTo _ _ _)
    positivity
  have hcb : ∀ j' k, CbaseR0 Pr g b.ell0 N₀ A₀ Θ₀ κc Ts Ψ j' k ≤
      Fj j' * CbaseS Pr g b.ell0 N₀ k j' := by
    intro j' k
    have hD : 0 ≤ supUpTo Ψ j' 1 := zero_le_one.trans (le_supUpTo _ _ _)
    have h1 := CshapeBase_nonneg (baseGθ Pr N₀ b.ell0) b.ell0 (2 * π) (2 * π / N₀) k j'
    have h2 := CshapeBase_nonneg (baseGω g Pr N₀ b.ell0) b.ell0 (2 * π) (2 * π / N₀) k j'
    have h3 := CshapeBase_nonneg (fun q ↦ baseGU g Pr N₀ b.ell0 q 0) b.ell0 (2 * π)
        (2 * π / N₀) k j'
    have h4 := CshapeBase_nonneg (fun q ↦ baseGU g Pr N₀ b.ell0 q 1) b.ell0 (2 * π)
        (2 * π / N₀) k j'
    simp only [hFj]
    unfold CbaseR0 CbaseS
    dsimp only
    exact timeReg_layer_ring_s_cyl_6_aux_supp_keyR _ _ _ _ _ (by positivity) (abs_nonneg _)
        (by positivity) h1 (by linarith)
  set M : ℝ := 1 + ∑ j' ∈ Finset.range (n + 1), (Fj j' + Ψ (j' + 1) ^ (j' + 1)) with hM
  have hMs0 : 0 ≤ ∑ j' ∈ Finset.range (n + 1), (Fj j' + Ψ (j' + 1) ^ (j' + 1)) :=
    Finset.sum_nonneg fun j' _ ↦ add_nonneg (hFj0 j') (pow_nonneg (hΨ0 _) _)
  have hM1 : 1 ≤ M := by rw [hM]; linarith
  have hMj : ∀ j' ∈ Finset.range (n + 1), Fj j' ≤ M ∧ Ψ (j' + 1) ^ (j' + 1) ≤ M := by
    intro j' hj'
    have h := Finset.single_le_sum (f := fun j'' ↦ Fj j'' + Ψ (j'' + 1) ^ (j'' + 1))
      (fun j'' _ ↦ add_nonneg (hFj0 j'') (pow_nonneg (hΨ0 _) _)) hj'
    have hF0 := hFj0 j'
    have hP0 : 0 ≤ Ψ (j' + 1) ^ (j' + 1) := pow_nonneg (hΨ0 _) _
    constructor <;> linarith
  refine ⟨3 * (M * (n + 1)) + 2, by nlinarith, fun β hnβ ↦ ?_⟩
  set Cp : ℝ := CprofR Pr g b T.pl.base.N0 (fun j' k ↦ CsteerKinR g η j' k) β with hCp
  have hCp1 : 1 ≤ Cp := one_le_CprofR Pr g b T.pl.base.N0 _ hCst0 β
  set inner : ℕ → ℝ := fun k ↦
      (∑ j' ∈ Finset.range (Tower.m0β β + 2), (CbaseS Pr g b.ell0 N₀ k j' + CsteerKinR g η j' k)) +
      CgamR g b k
    with hinner
  have hinner0 : ∀ k, 0 ≤ inner k := fun k ↦
    add_nonneg (Finset.sum_nonneg fun j' _ ↦ add_nonneg (CbaseS_nonneg _ _ _ _ _ _) (hCst0 _ _))
      (CgamR_nonneg _ _ _)
  have hsumm : ∀ k, ∀ j' ∈ Finset.range (n + 1),
      CbaseR0 Pr g b.ell0 N₀ A₀ Θ₀ κc Ts Ψ j' k + CsteerKinR g η j' k * Ψ (j' + 1) ^ (j' + 1) +
        CgamR g b k ≤ M * inner k := by
    intro k j' hj'
    obtain ⟨hF, hP⟩ := hMj j' hj'
    have hjr : j' ∈ Finset.range (Tower.m0β β + 2) :=
      Finset.mem_range.mpr (by have := Finset.mem_range.mp hj'; omega)
    have hS0 := CbaseS_nonneg Pr g b.ell0 N₀ k j'
    have hC0 := hCst0 j' k
    have hG0 := CgamR_nonneg g b k
    have hone : CbaseS Pr g b.ell0 N₀ k j' + CsteerKinR g η j' k ≤
        ∑ j'' ∈ Finset.range (Tower.m0β β + 2),
          (CbaseS Pr g b.ell0 N₀ k j'' + CsteerKinR g η j'' k) :=
      Finset.single_le_sum (f := fun j'' ↦ CbaseS Pr g b.ell0 N₀ k j'' + CsteerKinR g η j'' k)
        (fun j'' _ ↦ add_nonneg (CbaseS_nonneg _ _ _ _ _ _) (hCst0 _ _)) hjr
    have e1 : CbaseR0 Pr g b.ell0 N₀ A₀ Θ₀ κc Ts Ψ j' k ≤ M * CbaseS Pr g b.ell0 N₀ k j' :=
      (hcb j' k).trans (mul_le_mul_of_nonneg_right hF hS0)
    have e2 : CsteerKinR g η j' k * Ψ (j' + 1) ^ (j' + 1) ≤ M * CsteerKinR g η j' k := by nlinarith
    have e3 : CgamR g b k ≤ M * CgamR g b k := le_mul_of_one_le_left hG0 hM1
    have hin : CbaseS Pr g b.ell0 N₀ k j' + CsteerKinR g η j' k + CgamR g b k ≤ inner k := by
      simp only [hinner]; linarith
    calc CbaseR0 Pr g b.ell0 N₀ A₀ Θ₀ κc Ts Ψ j' k + CsteerKinR g η j' k * Ψ (j' + 1) ^
          (j' + 1) + CgamR g b k
        ≤ M * (CbaseS Pr g b.ell0 N₀ k j' + CsteerKinR g η j' k + CgamR g b k) := by linarith
      _ ≤ M * inner k := mul_le_mul_of_nonneg_left hin (by linarith)
  have hperk : ∀ k, ∑ j' ∈ Finset.range (n + 1),
      (CbaseR0 Pr g b.ell0 N₀ A₀ Θ₀ κc Ts Ψ j' k + CsteerKinR g η j' k * Ψ (j' + 1) ^
        (j' + 1) + CgamR g b k) ≤
      (M * (n + 1)) * inner k := by
    intro k
    calc ∑ j' ∈ Finset.range (n + 1),
          (CbaseR0 Pr g b.ell0 N₀ A₀ Θ₀ κc Ts Ψ j' k + CsteerKinR g η j' k * Ψ (j' + 1) ^
            (j' + 1) + CgamR g b k)
        ≤ ∑ _ ∈ Finset.range (n + 1), M * inner k := Finset.sum_le_sum (hsumm k)
      _ = (M * (n + 1)) * inner k := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hK : n + Layer.kmaxβ β + 3 ≤ Layer.kmaxβ β + 3 * Tower.m0β β + 9 := by omega
  have hdouble : ∑ k ∈ Finset.range (n + Layer.kmaxβ β + 3), ∑ j' ∈ Finset.range (n + 1),
      (CbaseR0 Pr g b.ell0 N₀ A₀ Θ₀ κc Ts Ψ j' k + CsteerKinR g η j' k * Ψ (j' + 1) ^
        (j' + 1) + CgamR g b k) ≤
      (M * (n + 1)) * (Cp - 1) := by
    have hCp' : Cp - 1 = ∑ k ∈ Finset.range (Layer.kmaxβ β + 3 * Tower.m0β β + 9), inner k := by
      simp only [hCp, hinner]; unfold CprofR; ring
    calc ∑ k ∈ Finset.range (n + Layer.kmaxβ β + 3), ∑ j' ∈ Finset.range (n + 1),
          (CbaseR0 Pr g b.ell0 N₀ A₀ Θ₀ κc Ts Ψ j' k + CsteerKinR g η j' k * Ψ (j' + 1) ^
            (j' + 1) + CgamR g b k)
        ≤ ∑ k ∈ Finset.range (n + Layer.kmaxβ β + 3), (M * (n + 1)) * inner k :=
          Finset.sum_le_sum fun k _ ↦ hperk k
      _ ≤ ∑ k ∈ Finset.range (Layer.kmaxβ β + 3 * Tower.m0β β + 9), (M * (n + 1)) * inner k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hK)
            (fun k _ _ ↦ mul_nonneg (by positivity) (hinner0 k))
      _ = (M * (n + 1)) * (Cp - 1) := by rw [← Finset.mul_sum, hCp']
  have hEb : EbudR Pr g b T.pl.base.N0 T.pl.base.A0 T.pl.base.Theta0 κc T.pl.Tstar (PsiBar T)
      (CsteerKinR g η) n β ≤
      (M * (n + 1)) * Cp := by
    unfold EbudR
    have hMn1 : 1 ≤ M * (n + 1) := by nlinarith
    have h := hdouble
    simp only [hΨ] at h ⊢
    nlinarith
  change EbudRT b η T n β ≤ (3 * (M * (n + 1)) + 2) * Cp
  unfold EbudRT
  nlinarith

/-- Eventually `(log N)^EbudRT ≤ N^(1/2)`. -/
private theorem timeReg_layer_ring_s_cyl_6_aux_supp_lgPow (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (n : ℕ)
    (hprof : ∀ m, 1 ≤ m → CprofR Pr g b T.pl.base.N0 (fun j' k ↦ CsteerKinR g η j' k) (T.pl.P m).β ^
      3 ≤ Real.log (T.pl.N m)) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → Real.log (T.pl.N m) ^ EbudRT b η T n (T.pl.P m).β ≤
      T.pl.N m ^ (1 / 2 : ℝ) := by
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨l₀, hl₀⟩ := hFS.exceptional n
  obtain ⟨CE, hCE1, hCE⟩ := timeReg_layer_ring_s_cyl_6_aux_supp_EbudLe (b := b) η T n
  obtain ⟨h100, hdbl, hN1, _, -, -⟩ := junkRatio_eventually_ring_aux_ladder NStar Cr Cg T hT
  have hCst0 : ∀ j' k, 0 ≤ CsteerKinR g η j' k :=
    fun j' k ↦ timeReg_bgTimeData_ring_s_for_3_aux_CsteerKinR_nonneg g η j' k
  have hlogbig : ∀ m : ℕ, 1 ≤ m → (100 : ℝ) * 2 ^ (m - 1) ≤ Real.log (T.pl.N m) := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simpa using h100
      · have h1 := ih hk
        have h2 := hdbl k hk
        have h3 : (2 : ℝ) ^ (k + 1 - 1) = 2 ^ (k - 1) * 2 := by cas
        rw [h3]; linarith
  have hlogm : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Real.log (T.pl.N m) := by
    intro m hm
    have h1 := hlogbig m hm
    have h2 : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast (Nat.lt_two_pow_self).le
    have h3 : (2 : ℝ) ^ m = 2 ^ (m - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hm]
    nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (m - 1)]
  obtain ⟨m₂, hm₂⟩ := exists_nat_ge ((6 * CE) ^ 3)
  refine ⟨max (max l₀ 1) m₂, fun m hm ↦ ?_⟩
  have hml : l₀ ≤ m := le_trans (le_max_left _ _) ((le_max_left _ _).trans hm)
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) ((le_max_left _ _).trans hm)
  have hmm₂ : m₂ ≤ m := (le_max_right _ _).trans hm
  have hnm : n ≤ Tower.m0β (T.pl.P m).β := hl₀ m hml
  set x : ℝ := Real.log (T.pl.N m) with hx
  set c : ℝ := CprofR Pr g b T.pl.base.N0 (fun j' k ↦ CsteerKinR g η j' k) (T.pl.P m).β
  have hc1 : 1 ≤ c := one_le_CprofR Pr g b T.pl.base.N0 _ hCst0 _
  have hc3 : c ^ 3 ≤ x := hprof m hm1
  have hx1 : 1 ≤ x := le_trans (by nlinarith [one_le_pow₀ (M₀ := ℝ) hc1 (n := 3)]) hc3
  have hx0 : 0 < x := by linarith
  have hxbig : (6 * CE) ^ 3 ≤ x :=
    hm₂.trans ((show (m₂ : ℝ) ≤ m by exact_mod_cast hmm₂).trans (hlogm m hm1))
  have hE : EbudRT b η T n (T.pl.P m).β ≤ CE * c := hCE _ (by omega)
  set u : ℝ := x ^ (1 / 3 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hx0 _
  have hu3 : u ^ 3 = x := by
    rw [hu, ← Real.rpow_mul_natCast hx0.le]; norm_num
  have hcu : c ≤ u := by
    have h : c ^ 3 ≤ u ^ 3 := by rw [hu3]; exact hc3
    exact le_of_pow_le_pow_left₀ (by norm_num) hu0.le h
  have h6u : 6 * CE ≤ u := by
    have h : (6 * CE) ^ 3 ≤ u ^ 3 := by rw [hu3]; exact hxbig
    exact le_of_pow_le_pow_left₀ (by norm_num) hu0.le h
  have hlogx : Real.log x ≤ 3 * u := by
    have h1 : Real.log x = 3 * Real.log u := by
      rw [← hu3, Real.log_pow]; norm_num
    have h2 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu0
    linarith
  have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hkey : EbudRT b η T n (T.pl.P m).β * Real.log x ≤ x / 2 := by
    have h1 : EbudRT b η T n (T.pl.P m).β * Real.log x ≤ (CE * c) * (3 * u) :=
      mul_le_mul hE hlogx hlogx0 (by positivity)
    have h2 : (CE * c) * (3 * u) ≤ 3 * CE * u ^ 2 := by
      have := mul_le_mul_of_nonneg_left hcu (show 0 ≤ 3 * CE * u by positivity)
      nlinarith
    have h3 : 3 * CE * u ^ 2 ≤ u ^ 3 / 2 := by nlinarith
    linarith [hu3]
  have hNpos : 0 < T.pl.N m := lt_of_lt_of_le zero_lt_one (hN1 m)
  rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hNpos]
  apply Real.exp_le_exp.mpr
  rw [mul_comm]; simp only [hx] at hkey ⊢; linarith

/-- Eventually the supported terms with the budget power are at most 1. -/
private theorem timeReg_layer_ring_s_cyl_6_aux_supp_eventuallyU (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β) (n : ℕ)
    (Kn : ℝ) (hKn : 1 ≤ Kn)
    (hprof : ∀ m, 1 ≤ m → CprofR Pr g b T.pl.base.N0 (fun j' k ↦ CsteerKinR g η j' k) (T.pl.P m).β ^
      3 ≤ Real.log (T.pl.N m)) :
    ∃ m₁ : ℕ, ∀ m, m₁ ≤ m → ∀ s ≤ n,
      Real.log (T.pl.N m) ^ EbudRT b η T n (T.pl.P m).β *
        (Kn * ((envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * T.pl.N m ^
          (-2 + 11 / 4 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2) *
          T.pl.N m ^ (3 / 4 * (T.pl.P m).β * n) * T.pl.N (m - 1)) * (2 * Kn *
            (T.pl.psi0 (m + 1) * T.pl.sigmaFlat m)) ^ s ≤ 1 := by
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨A, hA1, hA⟩ := timeReg_layer_ring_s_cyl_6_aux_supp_envN NStar Cr Cg K hK χ₀ hχ η T
      hT hNreg hCrle n
  obtain ⟨m₀, hm₀⟩ := timeReg_layer_ring_s_cyl_6_aux_supp_lgPow NStar Cr Cg K hK χ₀
      hχ η T hT n hprof
  obtain ⟨h100, hdbl, hN1, -, -, -⟩ := junkRatio_eventually_ring_aux_ladder NStar Cr Cg T hT
  have hlogbig : ∀ m : ℕ, 1 ≤ m → (100 : ℝ) * 2 ^ (m - 1) ≤ Real.log (T.pl.N m) := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simpa using h100
      · have h1 := ih hk
        have h2 := hdbl k hk
        have h3 : (2 : ℝ) ^ (k + 1 - 1) = 2 ^ (k - 1) * 2 := by cas
        rw [h3]; linarith
  have hlogm : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Real.log (T.pl.N m) := by
    intro m hm
    have h1 := hlogbig m hm
    have h2 : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast (Nat.lt_two_pow_self).le
    have h3 : (2 : ℝ) ^ m = 2 ^ (m - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hm]
    nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (m - 1)]
  obtain ⟨m₂, hm₂⟩ := exists_nat_ge (Real.log (Kn ^ (n + 1) * A))
  refine ⟨max (max m₀ 1) m₂, fun m hm s hs ↦ ?_⟩
  have hmm₀ : m₀ ≤ m := le_trans (le_max_left _ _) ((le_max_left _ _).trans hm)
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) ((le_max_left _ _).trans hm)
  have hmm₂ : m₂ ≤ m := (le_max_right _ _).trans hm
  have hNpos : 0 < T.pl.N m := lt_of_lt_of_le zero_lt_one (hN1 m)
  have hKA : Kn ^ (n + 1) * A ≤ T.pl.N m := by
    have h1 : Real.log (Kn ^ (n + 1) * A) ≤ Real.log (T.pl.N m) :=
      hm₂.trans ((show (m₂ : ℝ) ≤ m by exact_mod_cast hmm₂).trans (hlogm m hm1))
    exact (Real.log_le_log_iff (by positivity) hNpos).mp h1
  have hlg := hm₀ m hmm₀
  have henv := hA m hm1 s hs
  have hlg0 : 0 ≤ Real.log (T.pl.N m) ^ EbudRT b η T n (T.pl.P m).β :=
    Real.rpow_nonneg (Real.log_nonneg (hN1 m)) _
  have hKs : Kn ^ (1 + s) ≤ Kn ^ (n + 1) := pow_le_pow_right₀ hKn (by omega)
  have hψ0 : 0 < T.pl.psi0 (m + 1) := (hFS.pos m).1
  have hσ0 : 0 ≤ T.pl.sigmaFlat m := by unfold TowerData.sigmaFlat; positivity
  set P : ℝ := (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * T.pl.N m ^
      (-2 + 11 / 4 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2 *
      T.pl.N m ^ (3 / 4 * (T.pl.P m).β * n) * T.pl.N (m - 1) *
        (2 * (T.pl.psi0 (m + 1) * T.pl.sigmaFlat m)) ^ s with hP
  have hPle : P ≤ A * T.pl.N m ^ (-(3 / 2 : ℝ)) := henv
  have hP0 : 0 ≤ P := by
    obtain ⟨_, hNp1, -, -, -, -⟩ :=
      Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle m hm1
    have hN1' : 1 ≤ T.pl.N m := hN1 m
    have henv0 : 0 ≤ envU Cg T n m := by
      unfold envU
      have hK0 : 0 ≤ Layer.Kreg n (T.pl.P m).β := by unfold Layer.Kreg; positivity
      exact mul_nonneg (mul_nonneg hK0 (Real.rpow_nonneg (Real.log_nonneg hN1') _))
          (pow_nonneg (by linarith) 3)
    simp only [hP]
    have := Real.rpow_nonneg hNpos.le (-2 + 11 / 4 * (T.pl.P m).β)
    have := Real.rpow_nonneg hNpos.le (3 / 4 * (T.pl.P m).β * n)
    positivity
  have hre : Real.log (T.pl.N m) ^ EbudRT b η T n (T.pl.P m).β *
        (Kn * ((envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * T.pl.N m ^
          (-2 + 11 / 4 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2) *
          T.pl.N m ^ (3 / 4 * (T.pl.P m).β * n) * T.pl.N (m - 1)) * (2 * Kn *
            (T.pl.psi0 (m + 1) * T.pl.sigmaFlat m)) ^ s =
      Kn ^ (1 + s) * (Real.log (T.pl.N m) ^ EbudRT b η T n (T.pl.P m).β * P) := by ring
  rw [hre]
  calc Kn ^ (1 + s) * (Real.log (T.pl.N m) ^ EbudRT b η T n (T.pl.P m).β * P)
      ≤ Kn ^ (n + 1) * (T.pl.N m ^ (1 / 2 : ℝ) * (A * T.pl.N m ^ (-(3 / 2 : ℝ)))) :=
        mul_le_mul hKs (mul_le_mul hlg hPle hP0 (Real.rpow_nonneg hNpos.le _)) (mul_nonneg hlg0 hP0)
          (by positivity)
    _ = (Kn ^ (n + 1) * A) * (T.pl.N m ^ (1 / 2 : ℝ) * T.pl.N m ^ (-(3 / 2 : ℝ))) := by ring
    _ = (Kn ^ (n + 1) * A) * (T.pl.N m)⁻¹ := by
        rw [← Real.rpow_add hNpos, show (1 / 2 : ℝ) + -(3 / 2 : ℝ) =
            -1 by norm_num, Real.rpow_neg_one]
    _ ≤ T.pl.N m * (T.pl.N m)⁻¹ := mul_le_mul_of_nonneg_right hKA (inv_nonneg.mpr hNpos.le)
    _ = 1 := mul_inv_cancel₀ hNpos.ne'

/-- Eventually the supported growth terms with the budget power are at most 1. -/
theorem timeReg_layer_ring_s_cyl_6_aux_supp_eventually (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β) (n : ℕ)
    (Kn : ℝ) (hKn : 1 ≤ Kn)
    (hprof : ∀ m, 1 ≤ m → CprofR Pr g b T.pl.base.N0 (fun j' k ↦ CsteerKinR g η j' k) (T.pl.P m).β ^
      3 ≤ Real.log (T.pl.N m)) :
    ∃ m₁ : ℕ, ∀ m, m₁ ≤ m → ∀ s ≤ n,
      Real.log (T.pl.N m) ^ EbudRT b η T n (T.pl.P m).β *
        (Kn * SndGrow Cg T n m * T.pl.N m ^ (3 / 4 * (T.pl.P m).β * n) * T.pl.N (m - 1)) *
          (2 * Kn * (T.pl.psi0 (m + 1) * T.pl.sigmaFlat m)) ^ s ≤ 1 := by
  unfold SndGrow Rnd
  exact timeReg_layer_ring_s_cyl_6_aux_supp_eventuallyU NStar Cr Cg K hK χ₀ hχ η T hT hNreg
      hCrle n Kn hKn hprof

end SolutionConstruction
end Ring
end EulerBlowup
