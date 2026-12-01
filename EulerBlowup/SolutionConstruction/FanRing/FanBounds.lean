/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanKit.WeightedBounds
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.TimeRegLayer

public import EulerBlowup.SolutionConstruction.FanRing.FanBounds.LayerRows

/-!
# The layer part of the centre velocity

On each slab the layer part of the base site velocity splits into weighted rows whose sum is
budgeted by `Ufan` (`xcDot_layer_rows_ring`). On stage `k` the `N`-th time derivative of `ψ` is at
most `CS + CP (1 + CC)^N ψ₀ varpiS^N`, from rows of the child coefficient and of the realized
control (`timeReg_succ_control_aux_stage_ring`). The layer time rows `LayerTimeRowsRing`, the fan
bounds `FanBoundsR` and the bounds on the slow rates are in
`EulerBlowup.SolutionConstruction.FanRing.FanBounds.LayerRows`.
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

/-- On each slab the layer part of the base site velocity splits into weighted rows whose sum is
budgeted by `Ufan`. -/
theorem xcDot_layer_rows_ring (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (n a₁ : ℕ) (ha₁ : a₁ ≤ n + 1)
    (hNV : ∃ Kc : ℝ, 1 ≤ Kc ∧ ∀ m, 1 ≤ m → ∃ Ls Ls' Lv Lv' : ℝ, 0 ≤ Ls ∧ 0 ≤ Ls' ∧
      0 ≤ Lv ∧ 0 ≤ Lv' ∧
      Ls ≤ Kc * (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) ∧
      Ls' ≤ Kc * RndGrow Cg T n m ∧
      Lv ≤ Kc * LvPin Cg T m ∧ Lv' ≤ Kc * LvGrow Cg T m ∧
      (n ≤ (T.pl.P m).m0 → ∀ j' ≤ a₁, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m < t →
        (T.pl.t m ≤ t → ‖iteratedDerivWithin j' (fun s ↦ T.cwt m s • T.pl.uL m s 0)
          (Ici 0) t‖ ≤ Ls ^ j' * Lv) ∧
        (t < T.pl.t m → ‖iteratedDerivWithin j' (fun s ↦ T.cwt m s • T.pl.uL m s 0) (Ici 0) t‖ ≤
          Ls' ^ (j' + 1) * Lv')) ∧
      (∀ j' ≤ a₁, ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m < t →
        ‖iteratedDerivWithin j' (fun s ↦ T.cwt m s • T.pl.uL m s 0) (Ici 0) t‖ ≤ C))
    (hlcut : ∀ l, 1 ≤ l → ∀ k₂, 2 ≤ k₂ → l ≤ k₂ → ∀ c : Fin 2,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.pl.tIn l ≤ z.1 then T.pl.uL l z.1 z.2 c else 0)
        (Iic (T.pl.t k₂) ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)))
    (hcmp : ∀ (Kc : ℝ), 1 ≤ Kc → ∀ (Ls Lv Ls' Lv' : ℕ → ℝ),
      (∀ m, 1 ≤ m → 0 ≤ Ls m ∧ Ls m ≤ Kc * (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m)) →
      (∀ m, 1 ≤ m → 0 ≤ Lv m ∧ Lv m ≤
        Kc * (T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m)) →
      (∀ m, 1 ≤ m → 0 ≤ Ls' m ∧
        Ls' m ≤ Kc * ((envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * T.pl.N m ^
          (3 / 4 * (T.pl.P m).β))) →
      (∀ m, 1 ≤ m → 0 ≤ Lv' m ∧
        Lv' m ≤ Kc * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2)) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ j ≤ n + 1,
        T.pl.base.N0 * (∑ l ∈ Finset.Icc 1 k,
          Ls l ^ j * Lv l + Ls' (k + 1) ^ (j + 1) * Lv' (k + 1)) ≤
          C * T.pl.psi0 1 * T.pl.Ufan 0 k j)
    (hϖ0 : 1 ≤ T.pl.varpiS 0) :
    ∃ Ccmp : ℝ, 0 ≤ Ccmp ∧ ∀ k, 1 ≤ k → ∃ Ls Lv : ℕ → ℝ, (∀ l, 0 ≤ Ls l) ∧ (∀ l, 0 ≤ Lv l) ∧
      (∀ l ∈ Finset.Icc 1 (k + 1),
        ContDiffOn ℝ ∞ (fun s ↦ T.cwt l s • (if T.pl.tIn l ≤ s then T.pl.uL l s 0 else (0 : R2)))
        (Icc 0 (T.pl.t (k + 1)))) ∧
      (∀ l ∈ Finset.Icc 1 (k + 1), ∀ j ≤ a₁, ∀ x ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)),
        ‖iteratedDerivWithin j (fun s ↦
          T.cwt l s • (if T.pl.tIn l ≤ s then T.pl.uL l s 0 else (0 : R2))) (Ici 0) x‖ ≤
          Ls l ^ j * Lv l) ∧
      (∀ s ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)), T.xcDot s = T.pl.uL 0 s 0 +
        ∑ l ∈ Finset.Icc 1 (k + 1),
          T.cwt l s • (if T.pl.tIn l ≤ s then T.pl.uL l s 0 else (0 : R2))) ∧
      ∀ m ≤ a₁, T.pl.base.N0 * ∑ l ∈ Finset.Icc 1 (k + 1), Ls l ^ m * Lv l ≤
        Ccmp * T.pl.Ufan 0 k m := by
  have hB := hT.base
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hmono := fanBridge_bg_coeff_smooth_s_cyl_8_aux_mono NStar Cr Cg K hK χ₀ hχ η T hT
  obtain ⟨-, -, hpos, -, -, ⟨CU, hU⟩, hcur_eq, -, hshift, -, -, -⟩ :=
    SolutionConstruction.fan_currency NStar T.pl hT.toCore
  have htpos : ∀ k, 1 ≤ k → 0 < T.pl.t k := fun k hk ↦ by
    have := hSF.t_strictMono (show 0 < k by omega); rwa [hSF.t_zero] at this
  have hψ1 : 0 < T.pl.psi0 1 := (hpos 0).1
  have hN0 : 0 < T.pl.base.N0 := by
    have h1 := hB.N0_ge; rw [hB.normalisation] at h1
    have : (0 : ℝ) < Real.sqrt 1e5 := Real.sqrt_pos.2 (by norm_num)
    linarith
  obtain ⟨Kc, hKc, hlay⟩ := hNV
  have hlay' : ∀ m, ∃ Ls Ls' Lv Lv' : ℝ, 1 ≤ m → (0 ≤ Ls ∧ 0 ≤ Ls' ∧ 0 ≤ Lv ∧ 0 ≤ Lv' ∧
      Ls ≤ Kc * (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) ∧
      Ls' ≤ Kc * RndGrow Cg T n m ∧
      Lv ≤ Kc * LvPin Cg T m ∧ Lv' ≤ Kc * LvGrow Cg T m ∧
      (n ≤ (T.pl.P m).m0 → ∀ j' ≤ a₁, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m < t →
        (T.pl.t m ≤ t → ‖iteratedDerivWithin j' (fun s ↦ T.cwt m s • T.pl.uL m s 0)
          (Ici 0) t‖ ≤ Ls ^ j' * Lv) ∧
        (t < T.pl.t m → ‖iteratedDerivWithin j' (fun s ↦ T.cwt m s • T.pl.uL m s 0) (Ici 0) t‖ ≤
          Ls' ^ (j' + 1) * Lv')) ∧
      (∀ j' ≤ a₁, ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m < t →
        ‖iteratedDerivWithin j' (fun s ↦ T.cwt m s • T.pl.uL m s 0) (Ici 0) t‖ ≤ C)) := fun m ↦ by
    by_cases hm : 1 ≤ m
    · obtain ⟨Ls, Ls', Lv, Lv', h⟩ := hlay m hm; exact ⟨Ls, Ls', Lv, Lv', fun _ ↦ h⟩
    · exact ⟨0, 0, 0, 0, fun h ↦ absurd h hm⟩
  choose Ls Ls' Lv Lv' hLLL using hlay'
  have hLs0v : ∀ m (_ : 1 ≤ m), 0 ≤ Ls m := fun m hm ↦ (hLLL m hm).1
  have hLs'0v : ∀ m (_ : 1 ≤ m), 0 ≤ Ls' m := fun m hm ↦ (hLLL m hm).2.1
  have hLv0v : ∀ m (_ : 1 ≤ m), 0 ≤ Lv m := fun m hm ↦ (hLLL m hm).2.2.1
  have hLv'0v : ∀ m (_ : 1 ≤ m), 0 ≤ Lv' m := fun m hm ↦ (hLLL m hm).2.2.2.1
  have hLsBv : ∀ m (_ : 1 ≤ m), Ls m ≤
      Kc * (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) :=
    fun m hm ↦ (hLLL m hm).2.2.2.2.1
  have hLs'Bv : ∀ m (_ : 1 ≤ m), Ls' m ≤
      Kc * ((envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * T.pl.N m ^
        (3 / 4 * (T.pl.P m).β)) :=
    fun m hm ↦ by have h := (hLLL m hm).2.2.2.2.2.1; simp only [RndGrow, Rnd] at h; exact h
  have hLvBv : ∀ m (_ : 1 ≤ m), Lv m ≤
      Kc * (T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m) :=
    fun m hm ↦ by have h := (hLLL m hm).2.2.2.2.2.2.1; simp only [LvPin] at h; exact h
  have hLv'Bv : ∀ m (hm : 1 ≤ m), Lv' m ≤
      Kc * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2) :=
    fun m hm ↦ by have h := (hLLL m hm).2.2.2.2.2.2.2.1; simp only [LvGrow] at h; exact h
  have hNVrow : ∀ m (hm : 1 ≤ m), n ≤ (T.pl.P m).m0 → ∀ j' ≤ a₁, ∀ t ∈ Ico 0 T.pl.Tstar,
      T.pl.tIn m < t →
      (T.pl.t m ≤ t → ‖iteratedDerivWithin j' (fun s ↦ T.cwt m s • T.pl.uL m s 0) (Ici 0)
        t‖ ≤ Ls m ^ j' * Lv m) ∧
      (t < T.pl.t m → ‖iteratedDerivWithin j' (fun s ↦ T.cwt m s • T.pl.uL m s 0) (Ici 0) t‖ ≤
        Ls' m ^ (j' + 1) * Lv' m) :=
    fun m hm ↦ (hLLL m hm).2.2.2.2.2.2.2.2.1
  have hNVcrude : ∀ m (hm : 1 ≤ m), ∀ j' ≤ a₁, ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m < t →
      ‖iteratedDerivWithin j' (fun s ↦ T.cwt m s • T.pl.uL m s 0) (Ici 0) t‖ ≤ C :=
    fun m hm ↦ (hLLL m hm).2.2.2.2.2.2.2.2.2
  obtain ⟨l₀, hl₀⟩ := (SolutionConstruction.fan_sched NStar T.pl hT.toCore).exceptional n
  have hcap : ∀ l, l₀ ≤ l → n ≤ (T.pl.P l).m0 := fun l hl ↦ hl₀ l hl
  obtain ⟨Cc, hCc0, hcmpk⟩ := hcmp Kc hKc
    (fun m ↦ if 1 ≤ m ∧ l₀ ≤ m then Ls m else 0) (fun m ↦ if 1 ≤ m ∧ l₀ ≤ m then Lv m else 0)
    (fun m ↦ if 1 ≤ m ∧ l₀ ≤ m then Ls' m else 0) (fun m ↦ if 1 ≤ m ∧ l₀ ≤ m then Lv' m else 0)
    (fun m hm ↦ by
      by_cases h : 1 ≤ m ∧ l₀ ≤ m
      · simp only [ite_eq_left h]; exact ⟨hLs0v m hm, hLsBv m hm⟩
      · simp only [ite_eq_right h]; exact ⟨le_rfl, le_trans (hLs0v m hm) (hLsBv m hm)⟩)
    (fun m hm ↦ by
      by_cases h : 1 ≤ m ∧ l₀ ≤ m
      · simp only [ite_eq_left h]; exact ⟨hLv0v m hm, hLvBv m hm⟩
      · simp only [ite_eq_right h]; exact ⟨le_rfl, le_trans (hLv0v m hm) (hLvBv m hm)⟩)
    (fun m hm ↦ by
      by_cases h : 1 ≤ m ∧ l₀ ≤ m
      · simp only [ite_eq_left h]; exact ⟨hLs'0v m hm, hLs'Bv m hm⟩
      · simp only [ite_eq_right h]; exact ⟨le_rfl, le_trans (hLs'0v m hm) (hLs'Bv m hm)⟩)
    (fun m hm ↦ by
      by_cases h : 1 ≤ m ∧ l₀ ≤ m
      · simp only [ite_eq_left h]; exact ⟨hLv'0v m hm, hLv'Bv m hm⟩
      · simp only [ite_eq_right h]; exact ⟨le_rfl, le_trans (hLv'0v m hm) (hLv'Bv m hm)⟩)
  have hcrude : ∀ l, ∃ C : ℝ, 0 ≤ C ∧ (1 ≤ l → ∀ j ≤ a₁, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn l < t →
      ‖iteratedDerivWithin j (fun s ↦ T.cwt l s • T.pl.uL l s 0) (Ici 0) t‖ ≤ C) := by
    intro l
    by_cases hl : 1 ≤ l
    · obtain ⟨C, hC0, hC⟩ := fan_kit_aux_finmax
        (fun j C ↦ j ≤ a₁ → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn l < t →
          ‖iteratedDerivWithin j (fun s ↦ T.cwt l s • T.pl.uL l s 0) (Ici 0) t‖ ≤ C)
        (fun j C C' hCC' h hj t ht htin ↦ (h hj t ht htin).trans hCC')
        (fun j ↦ by
          by_cases hj : j ≤ a₁
          · obtain ⟨C, hC⟩ := hNVcrude l hl j hj
            exact ⟨C, fun _ t ht htin ↦ hC t ht htin⟩
          · exact ⟨0, fun h ↦ absurd h hj⟩) a₁
      exact ⟨C, hC0, fun _ j hj t ht htin ↦ hC j hj hj t ht htin⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h hl⟩
  choose Ccr hCcr0 hCcr using hcrude
  set Ccmp : ℝ := Cc * T.pl.psi0 1 + T.pl.base.N0 * ∑ l ∈ Finset.range l₀, Ccr l with hCcmp
  refine ⟨Ccmp, add_nonneg (mul_nonneg hCc0 hψ1.le)
      (mul_nonneg hN0.le (Finset.sum_nonneg fun l _ ↦ hCcr0 l)),
    fun k hk ↦ ?_⟩
  have h12 : T.pl.t (k + 1) < T.pl.t (k + 2) := hSF.t_strictMono (by omega)
  have hT1T : T.pl.t (k + 1) < T.pl.Tstar := hSF.t_lt (k + 1)
  have hW : Kit.Weight.SubMult CU (fun i ↦ T.pl.Ufan 0 k i) := hU 0 k (Nat.zero_le k)
  have hU1 : ∀ m, 1 ≤ T.pl.Ufan 0 k m := fun m ↦ by
    induction m with
    | zero =>
      have h := hcur_eq 0 k 0 (Nat.zero_le k)
      have hs : T.pl.psi0 (0 + 1) * T.pl.varpiS 0 ^ 0 ≤ ∑ m ∈ Finset.Icc 0 k,
          T.pl.psi0 (m + 1) * T.pl.varpiS m ^ 0 :=
        Finset.single_le_sum (f := fun m ↦ T.pl.psi0 (m + 1) * T.pl.varpiS m ^ 0)
          (fun m _ ↦ by have := (hpos m).1; positivity) (Finset.mem_Icc.2 ⟨le_rfl, Nat.zero_le k⟩)
      rw [← h, pow_zero, mul_one] at hs
      exact le_of_mul_le_mul_left (by rw [mul_one]; exact hs) hψ1
    | succ m ih =>
      exact ih.trans ((le_mul_of_one_le_left (hW.pos m).le hϖ0).trans
          (hshift 0 0 k m le_rfl (Nat.zero_le k)))
  have hcut : ∀ l ∈ Finset.Icc 1 (k + 1), T.pl.tIn l ≤ T.pl.t k := fun l hl ↦ by
    have hl' := Finset.mem_Icc.1 hl
    change T.pl.t (l - 1) ≤ T.pl.t k; exact hmono (by omega)
  have hH0 : (0 : R2) ∈ Ring3D.halfPlane (3 * g.r₀ / 4) := by
    change -(3 * g.r₀ / 4) < (0 : R2) 1
    simp; linarith [g.r₀_pos]
  obtain ⟨Cχ, -, hcwt⟩ := cwt_rows_ring NStar Cr Cg T hT a₁
  set LsK : ℕ → ℝ := fun l ↦ if 1 ≤ l ∧ l₀ ≤ l then (if l ≤ k then Ls l else Ls' l) else 1 with hLsK
  set LvK : ℕ → ℝ := fun l ↦ if 1 ≤ l ∧
      l₀ ≤ l then (if l ≤ k then Lv l else Ls' l * Lv' l) else Ccr l with hLvK
  have hLsK0 : ∀ l, 0 ≤ LsK l := fun l ↦ by
    simp only [hLsK]; split_ifs with h h2; exacts [hLs0v l h.1, hLs'0v l h.1, zero_le_one]
  have hLvK0 : ∀ l, 0 ≤ LvK l := fun l ↦ by
    simp only [hLvK]; split_ifs with h h2; exacts [hLv0v l h.1,
        mul_nonneg (hLs'0v l h.1) (hLv'0v l h.1), hCcr0 l]
  refine ⟨LsK, LvK, hLsK0, hLvK0, fun l hl ↦ ?_, fun l hl j hj x hx ↦ ?_,
    fanBridge_errG_base_rows_s_cyl_8_aux_xcDot NStar Cr Cg K hK χ₀ hχ η T hT k hk, fun m hm ↦ ?_⟩
  · have hl' := Finset.mem_Icc.1 hl
    have hu := hlcut l hl'.1 (k + 2) (by omega) (by omega)
    refine ((hcwt l hl'.1).1.mono fun s hs ↦
      ⟨And.left hs, lt_of_le_of_lt (And.right hs) hT1T⟩).smul ?_
    rw [contDiffOn_euclidean]
    intro c
    have hline : ContDiffOn ℝ ∞ (fun s : ℝ ↦ ((s, (0 : R2)) : ℝ × R2)) (Icc 0 (T.pl.t (k + 1))) :=
      contDiffOn_id.prodMk contDiffOn_const
    have hmaps : MapsTo (fun s : ℝ ↦ ((s, (0 : R2)) : ℝ × R2)) (Icc 0 (T.pl.t (k + 1)))
        (Iic (T.pl.t (k + 2)) ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) :=
          fun s hs ↦ ⟨hs.2.trans h12.le, hH0⟩
    refine ((hu c).comp hline hmaps).congr fun s _ ↦ ?_
    change (if T.pl.tIn l ≤ s then T.pl.uL l s 0 else (0 : R2)) c =
        (if T.pl.tIn l ≤ s then T.pl.uL l s 0 c else 0)
    by_cases h : T.pl.tIn l ≤ s <;> simp [h]
  · have hl' := Finset.mem_Icc.1 hl
    have hlt : T.pl.tIn l < x := lt_of_le_of_lt (hcut l hl) hx.1
    have hev :
        (fun s ↦ T.cwt l s • (if T.pl.tIn l ≤ s then T.pl.uL l s 0 else (0 : R2))) =ᶠ[𝓝[Ici 0] x]
        fun s ↦ T.cwt l s • T.pl.uL l s 0 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlt)] with s hs
      show T.cwt l s • (if T.pl.tIn l ≤ s then T.pl.uL l s 0 else (0 : R2)) =
          T.cwt l s • T.pl.uL l s 0
      rw [ite_eq_left (le_of_lt (mem_Ioi.1 hs))]
    rw [hev.iteratedDerivWithin_eq
        (by show T.cwt l x • (if T.pl.tIn l ≤ x then T.pl.uL l x 0 else (0 : R2)) =
             _; rw [ite_eq_left hlt.le])]
    have hxI : x ∈ Ico 0 T.pl.Tstar := ⟨(htpos k hk).le.trans hx.1.le, hx.2.trans hT1T⟩
    by_cases hstr : 1 ≤ l ∧ l₀ ≤ l
    · have hnv := hNVrow l hl'.1 (hcap l hstr.2) j hj x hxI hlt
      simp only [hLsK, hLvK, ite_eq_left hstr]
      by_cases hlk : l ≤ k
      · rw [ite_eq_left hlk, ite_eq_left hlk]; exact hnv.1 ((hmono hlk).trans hx.1.le)
      · rw [ite_eq_right hlk, ite_eq_right hlk]
        have hl1 : l = k + 1 := by omega
        have h := hnv.2 (by rw [hl1]; exact hx.2)
        calc ‖iteratedDerivWithin j (fun s ↦ T.cwt l s • T.pl.uL l s 0) (Ici 0) x‖ ≤
              Ls' l ^ (j + 1) * Lv' l := h
          _ = Ls' l ^ j * (Ls' l * Lv' l) := by ring
    · simp only [hLsK, hLvK, ite_eq_right hstr, one_pow, one_mul]
      exact hCcr l hl'.1 j hj x hxI hlt
  · set LsS : ℕ → ℝ := fun l ↦ if 1 ≤ l ∧ l₀ ≤ l then Ls l else 0 with hLsS
    set LvS : ℕ → ℝ := fun l ↦ if 1 ≤ l ∧ l₀ ≤ l then Lv l else 0 with hLvS
    set LsS' : ℕ → ℝ := fun l ↦ if 1 ≤ l ∧ l₀ ≤ l then Ls' l else 0 with hLsS'
    set LvS' : ℕ → ℝ := fun l ↦ if 1 ≤ l ∧ l₀ ≤ l then Lv' l else 0 with hLvS'
    have hterm : ∀ l ∈ Finset.Icc 1 (k + 1), LsK l ^ m * LvK l ≤
        (if l ≤ k then LsS l ^ m * LvS l else LsS' l ^ (m + 1) * LvS' l) +
          (if l < l₀ then Ccr l else 0) := by
      intro l hl
      have hl' := Finset.mem_Icc.1 hl
      by_cases hstr : 1 ≤ l ∧ l₀ ≤ l
      · simp only [hLsK, hLvK, hLsS, hLvS, hLsS', hLvS', ite_eq_left hstr,
            ite_eq_right (show ¬ l < l₀ by omega), add_zero]
        by_cases hlk : l ≤ k
        · simp only [ite_eq_left hlk]; exact le_rfl
        · simp only [ite_eq_right hlk]; exact le_of_eq (by ring)
      · have hll : l < l₀ := by omega
        simp only [hLsK, hLvK, hLsS, hLvS, hLsS', hLvS', ite_eq_right hstr,
            ite_eq_left hll, one_pow, one_mul]
        have : (if l ≤ k then (0 : ℝ) ^ m * 0 else (0 : ℝ) ^ (m + 1) * 0) = 0 := by
          split_ifs <;> simp
        rw [this, zero_add]
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib] at hsum
    have hstruct : ∑ l ∈ Finset.Icc 1 (k + 1),
        (if l ≤ k then LsS l ^ m * LvS l else LsS' l ^ (m + 1) * LvS' l) =
        ∑ l ∈ Finset.Icc 1 k, LsS l ^ m * LvS l + LsS' (k + 1) ^ (m + 1) * LvS' (k + 1) := by
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1),
          ite_eq_right (show ¬ (k + 1 ≤ k) by omega)]
      congr 1
      exact Finset.sum_congr rfl fun l hl ↦ by rw [ite_eq_left (Finset.mem_Icc.1 hl).2]
    have hbud := hcmpk k hk m (hm.trans ha₁)
    rw [← hstruct] at hbud
    have hexc : ∑ l ∈ Finset.Icc 1 (k + 1), (if l < l₀ then Ccr l else 0) ≤
        ∑ l ∈ Finset.range l₀, Ccr l := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun l hl ↦ ?_) (fun l _ _ ↦ hCcr0 l)
      simp only [Finset.mem_filter, Finset.mem_Icc] at hl
      exact Finset.mem_range.2 hl.2
    have hS0 : 0 ≤ ∑ l ∈ Finset.range l₀, Ccr l := Finset.sum_nonneg fun l _ ↦ hCcr0 l
    calc T.pl.base.N0 * ∑ l ∈ Finset.Icc 1 (k + 1), LsK l ^ m * LvK l
        ≤ T.pl.base.N0 * (∑ l ∈ Finset.Icc 1 (k + 1),
          (if l ≤ k then LsS l ^ m * LvS l else LsS' l ^ (m + 1) * LvS' l) +
            ∑ l ∈ Finset.Icc 1 (k + 1),
              (if l < l₀ then Ccr l else 0)) := mul_le_mul_of_nonneg_left hsum hN0.le
      _ ≤ Cc * T.pl.psi0 1 * T.pl.Ufan 0 k m + T.pl.base.N0 * (∑ l ∈ Finset.range l₀, Ccr l) *
          T.pl.Ufan 0 k m := by
          rw [mul_add]
          refine add_le_add hbud ?_
          calc T.pl.base.N0 * ∑ l ∈ Finset.Icc 1 (k + 1), (if l < l₀ then Ccr l else 0)
              ≤ T.pl.base.N0 * ∑ l ∈ Finset.range l₀, Ccr l := mul_le_mul_of_nonneg_left hexc hN0.le
            _ = T.pl.base.N0 * (∑ l ∈ Finset.range l₀, Ccr l) * 1 := by ring
            _ ≤ T.pl.base.N0 * (∑ l ∈ Finset.range l₀, Ccr l) * T.pl.Ufan 0 k m :=
                mul_le_mul_of_nonneg_left (hU1 m) (mul_nonneg hN0.le hS0)
      _ = Ccmp * T.pl.Ufan 0 k m := by rw [hCcmp]; ring

/-- On stage `k` the `N`-th time derivative of ψ is at most `CS + CP (1 + CC)^N ψ₀ varpiS^N`, from
rows of the child coefficient and of the realized control. -/
theorem timeReg_succ_control_aux_stage_ring (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr) (k : ℕ) (c : Tower.ControlMember Tower.flatScheme) (βn Λn an : ℝ)
    (hrun : T.IsStageRun (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T k c βn Λn an)
    (htk0 : 0 ≤ T.pl.t k)
    (N : ℕ) (hN : 1 ≤ N) (hψ0 : 0 < T.pl.psi0 (k + 1)) (hψ1 : T.pl.psi0 (k + 1) ≤ 1 / 100)
    (hϖ : 0 < T.pl.varpiS k)
    (CS : ℝ) (hSrow : ∀ t' ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)),
      |iteratedDeriv (N - 1) (T.StrueR k) t'| ≤ CS)
    (hSsm : ContDiffOn ℝ ∞ (T.StrueR k) (Icc (T.pl.t k) (T.pl.t (k + 1))))
    (CC : ℝ) (hCC : 1 ≤ CC)
    (hCrow : ∀ i, 1 ≤ i → i ≤ N → ∀ s ∈ Icc 0 (T.pl.slow k (T.pl.t (k + 1))),
      |iteratedDerivWithin i (fun s' ↦ T.pl.childC k (T.pl.ofSlow k s'))
          (Icc 0 (T.pl.slow k (T.pl.t (k + 1)))) s| ≤ CC)
    (hCsm : ContDiffOn ℝ ∞ (fun s' ↦ T.pl.childC k (T.pl.ofSlow k s'))
          (Icc 0 (T.pl.slow k (T.pl.t (k + 1)))))
    (hdrive : ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), Tower.StageDrive T.pl T.pl k t')
    (CP : ℝ) (hCP0 : 0 ≤ CP)
    (hP : ∀ (σv D sv smax : ℝ) (Cfun : ℝ → ℝ),
      σv ∈ Icc (-(2 * CC + 28 * (Real.exp (-4) / flatZ))) (2 * CC + 28 * (Real.exp (-4) / flatZ)) →
      D ∈ Icc (1 / 5 : ℝ) (8 / 5) → 0 < sv → sv + D ≤ smax →
      ContDiffOn ℝ ∞ Cfun (Icc 0 smax) →
      (∀ s ∈ Icc sv smax, Cfun s ∈ Icc (99 / 100 : ℝ) 7) →
      (∀ i, 1 ≤ i → i ≤ N → ∀ s ∈ Icc 0 smax,
          |iteratedDerivWithin i Cfun (Icc 0 smax) s| ≤ CC ^ i) →
      ContDiffOn ℝ ∞ (ReducedSystem.flatRealizedControl (T.pl.psi0 (k + 1)) σv D sv Cfun)
              (Icc 0 smax) →
      ∀ i ≤ N, ∀ s ∈ Icc 0 smax,
        |iteratedDerivWithin i (ReducedSystem.flatRealizedControl (T.pl.psi0 (k + 1)) σv D sv Cfun)
            (Icc 0 smax) s| ≤ CP * (1 + CC) ^ i) :
    ∀ t ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      |iteratedDerivWithin N T.pl.ψ (Ici 0) t| ≤ CS + CP * (1 + CC) ^ N * T.pl.psi0 (k + 1) *
          T.pl.varpiS k ^ N := by
  intro t ht
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hSrow
  obtain ⟨htkms, hmsb⟩ := hrun.tD_gt
  set tk := T.pl.t k
  set b := T.pl.t (k + 1)
  set ms := T.pl.manStart (k + 1)
  have hb0 : 0 < b := lt_of_le_of_lt htk0 (htkms.trans hmsb)
  have hψsm : ContDiffOn ℝ ∞ T.pl.ψ (Icc 0 b) := hrun.smooth
  have hwin := hrun.window_law
  obtain ⟨ψref, -, hrefl, hexc⟩ := hrun.manoeuvre
  obtain ⟨hqsm, hqb⟩ := lever_excursion_rows T.pl k c (T.StrueR k) ψref htkms hmsb htk0 hψsm hrefl
      hexc (n + 1) hN hψ0 hψ1
    hϖ hSsm CC hCC hCrow hCsm hdrive CP hCP0 hP
  set F : ℝ := CP * (1 + CC) ^ (n + 1) * T.pl.psi0 (k + 1) * T.pl.varpiS k ^ (n + 1)
  have hF0 : 0 ≤ F := by positivity
  have hIsub : Icc ms b ⊆ Icc tk b := fun u hu ↦ ⟨htkms.le.trans hu.1, hu.2⟩
  have hSsm' : ContDiffOn ℝ ∞ (T.StrueR k) (Icc ms b) := hSsm.mono hIsub
  have hsplit : ∀ u ∈ Icc ms b, T.pl.ψ u = ψref u + (T.pl.ψ u - ψref u) := fun u _ ↦ by ring
  have hman : ∀ u ∈ Ioo ms b, |iteratedDeriv (n + 1) T.pl.ψ u| ≤ CS + F := by
    intro u hu
    rw [timeReg_succ_control_aux_man T.pl.ψ ψref (fun x ↦ T.pl.ψ x - ψref x) (T.StrueR k) ms b u hu
        hsplit hrefl hSsm' hqsm n]
    have h1 := hSrow u ⟨htkms.trans hu.1, hu.2⟩
    have h2 := hqb (n + 1) le_rfl u ⟨hu.1.le, hu.2.le⟩
    rw [timeReg_succ_control_aux_ioo (fun x ↦ T.pl.ψ x - ψref x) ms b u hu] at h2
    calc |-(iteratedDeriv n (T.StrueR k) u) + iteratedDeriv (n + 1) (fun x ↦ T.pl.ψ x - ψref x) u|
        ≤ |-(iteratedDeriv n (T.StrueR k) u)| + |iteratedDeriv (n + 1) (fun x ↦ T.pl.ψ x - ψref x)
          u| := abs_add_le _ _
      _ ≤ CS + F := by rw [abs_neg]; exact add_le_add h1 h2
  have hwnd : ∀ u ∈ Ioo tk ms, |iteratedDeriv (n + 1) T.pl.ψ u| ≤ CS + F := by
    intro u hu
    rw [timeReg_succ_control_aux_window T.pl.ψ (T.StrueR k) tk ms u hu hwin n, abs_neg]
    linarith [hSrow u ⟨hu.1, hu.2.trans hmsb⟩]
  set G : ℝ → ℝ := fun u ↦ iteratedDerivWithin (n + 1) T.pl.ψ (Icc 0 b) u
  have hGc : ContinuousOn G (Icc 0 b) :=
    hψsm.continuousOn_iteratedDerivWithin (by exact_mod_cast le_top) (uniqueDiffOn_Icc hb0)
  have hGeq : ∀ u ∈ Ioo 0 b, G u = iteratedDeriv (n + 1) T.pl.ψ u := fun u hu ↦ by
    change iteratedDerivWithin (n + 1) T.pl.ψ (Icc 0 b) u = _
    rw [Analysis.iteratedDerivWithin_Icc_eq_Ici T.pl.ψ b u hu.2,
        timeReg_plain_of_struct_aux_interior T.pl.ψ u hu.1]
  set b' : ℝ := if t < ms then ms else b with hb'
  have htb' : t < b' := by rw [hb']; split_ifs with h; exacts [h, ht.2]
  have hb'b : b' ≤ b := by rw [hb']; split_ifs; exacts [hmsb.le, le_rfl]
  have hbound : ∀ x ∈ Ioo t b', |G x| ≤ CS + F := by grind
  have hfin := timeReg_succ_control_aux_rlim G 0 b t b' _ hGc ⟨htk0.trans ht.1, ht.2⟩
      htb' hbound
  have e : G t = iteratedDerivWithin (n + 1) T.pl.ψ (Ici 0) t := by
    change iteratedDerivWithin (n + 1) T.pl.ψ (Icc 0 b) t = _
    exact Analysis.iteratedDerivWithin_Icc_eq_Ici T.pl.ψ b t ht.2 (n + 1)
  rw [e] at hfin
  exact hfin

end SolutionConstruction
end Ring
end EulerBlowup
