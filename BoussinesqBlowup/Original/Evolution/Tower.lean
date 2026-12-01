/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Analysis.DiffToolkit
import BoussinesqBlowup.Original.Basic
import BoussinesqBlowup.Original.Layer.Regularity.KinematicsLip
import BoussinesqBlowup.Original.Layer.Regularity.RecipeRegOps.Velocities.FrozenWave
import BoussinesqBlowup.Original.Layer.Regularity.RecipeRegPieces
import PDE.Analysis.Normed.PiLp.CompareExp

public import BoussinesqBlowup.Original.Evolution.Tower.Layers

/-!
# The tower as one Volterra equation

`tower_layers_lip` bounds the dependence of the layers on the path: when two admissible paths
differ by at most `C`, the recipe data of every block and the site gradients move by at most `Λ C`.
With it and `tower_layers_reg`, `tower_field` shows that `G` is a Volterra field on the `Region` of
states, for every steering law satisfying `LawReg`, so the Volterra kit of chapter 08 applies to
the stage. The state, the layers rebuilt from a path, the field `G` and `tower_layers_reg` are in
`BoussinesqBlowup.Evolution.Tower.Layers`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace Evolution
namespace Tower
open Layer PDE
variable (F : Frame) (κ : ℝ) (Pr : Profiles)

/-- The base layer's fields and velocity gradient are Lipschitz in the state. -/
private theorem tower_layers_lip_aux_baseL (R : ℝ) (Mx : ℕ) (hMx1 : 1 ≤ Mx) :
    ∃ Lb : ℝ, 0 ≤ Lb ∧ ∀ (Z W : ℝ → E F) (s : ℝ),
      |(Z s).1| ≤ R → |(Z s).2.1| ≤ R → |(W s).1| ≤ R → |(W s).2.1| ≤ R →
      Analysis.cnorm Mx (fun x ↦ (baseLF F Pr Z).th s x - (baseLF F Pr W).th s x) ≤
        ENNReal.ofReal (Lb * ‖Z s - W s‖) ∧
      Analysis.cnorm Mx (fun x ↦ (baseLF F Pr Z).om s x - (baseLF F Pr W).om s x) ≤
        ENNReal.ofReal (Lb * ‖Z s - W s‖) ∧
      (∀ q : Fin 2, Analysis.cnorm Mx (fun x ↦ (baseLF F Pr Z).u s x q - (baseLF F Pr W).u s x q) ≤
        ENNReal.ofReal (Lb * ‖Z s - W s‖)) ∧
      ‖fderiv ℝ ((baseLF F Pr Z).u s) 0 - fderiv ℝ ((baseLF F Pr W).u s) 0‖ ≤ Lb * ‖Z s - W s‖ := by
  obtain ⟨Lθ, hLθ0, hLθ⟩ :=
    tower_layers_lip_aux_baseLip Pr F.base.N0 (fun _ ↦ F.base.Theta0) contDiff_const
    Real.sin Real.contDiff_sin R Mx
  obtain ⟨Lψ, hLψ0, hLψ⟩ := tower_layers_lip_aux_baseLip Pr F.base.N0 (fun y ↦ -(y / F.base.N0 ^ 2))
    (by fun_prop) Real.cos Real.contDiff_cos R (Mx + 2)
  obtain ⟨ρ, hρ⟩ := Pr.hχ.compact.isBounded.subset_closedBall (0 : R2)
  have hfψ := (tower_layers_reg_aux_baseFam Pr F.base.N0 (fun p : ℝ × ℝ ↦ -(p.2 / F.base.N0 ^ 2))
    (by fun_prop) Real.cos Real.contDiff_cos ρ hρ).1
  refine ⟨max Lθ (4 * Lψ), le_max_of_le_left hLθ0, fun Z W s hZ1 hZ2 hW1 hW2 ↦ ?_⟩
  set p : ℝ × ℝ := ((Z s).1, (Z s).2.1)
  set p' : ℝ × ℝ := ((W s).1, (W s).2.1)
  have hpm : p ∈ Icc (-R) R ×ˢ Icc (-R) R := ⟨abs_le.1 hZ1, abs_le.1 hZ2⟩
  have hpm' : p' ∈ Icc (-R) R ×ˢ Icc (-R) R := ⟨abs_le.1 hW1, abs_le.1 hW2⟩
  obtain ⟨c1, c2, -, -, -⟩ := tower_layers_lip_aux_comp F (Z s) (W s) ⟨0, Nat.succ_pos _⟩
  set d : ℝ := ‖Z s - W s‖
  have hd0 : 0 ≤ d := norm_nonneg _
  have hpp : ‖p - p'‖ ≤ d := by
    rw [Prod.norm_def]
    exact max_le (by rw [Real.norm_eq_abs]; exact c1) (by rw [Real.norm_eq_abs]; exact c2)
  set ψZ : R2 → ℝ := fun x ↦ -((Z s).2.1 / F.base.N0 ^ 2) *
    Real.cos (inner ℝ (F.base.N0 • frameE2 (Z s).1) x) * Pr.χ0 (Tower.rot (-(Z s).1) x)
  set ψW : R2 → ℝ := fun x ↦ -((W s).2.1 / F.base.N0 ^ 2) *
    Real.cos (inner ℝ (F.base.N0 • frameE2 (W s).1) x) * Pr.χ0 (Tower.rot (-(W s).1) x)
  have hψZs : ContDiff ℝ ∞ ψZ := contDiffOn_univ.1 (hfψ.smooth p (mem_univ _))
  have hψWs : ContDiff ℝ ∞ ψW := contDiffOn_univ.1 (hfψ.smooth p' (mem_univ _))
  set D : R2 → ℝ := fun x ↦ ψZ x - ψW x
  have hDs : ContDiff ℝ ∞ D := hψZs.sub hψWs
  have hθ : Analysis.cnorm Mx (fun x ↦ (baseLF F Pr Z).th s x - (baseLF F Pr W).th s x) ≤
      ENNReal.ofReal (Lθ * ‖p - p'‖) := hLθ p hpm p' hpm'
  have hψ : Analysis.cnorm (Mx + 2) D ≤ ENNReal.ofReal (Lψ * ‖p - p'‖) := hLψ p hpm p' hpm'
  have hψ' : ∀ n, n ≤ Mx + 2 → Analysis.cnormOn univ n D ≤ ENNReal.ofReal (Lψ * d) := fun n hn ↦ by
    rw [← Analysis.cnormOn_univ] at hψ
    exact ((cnormOn_mono_order hn _).trans hψ).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpp hLψ0))
  have hLψd : 0 ≤ Lψ * d := mul_nonneg hLψ0 hd0
  have eu0 : ∀ (V : ℝ → E F), (fun x ↦ (baseLF F Pr V).u s x 0) = fun x ↦
      (-1 : ℝ) * PDE.partialDeriv 1
      (fun x ↦ -((V s).2.1 / F.base.N0 ^ 2) * Real.cos (inner ℝ (F.base.N0 • frameE2 (V s).1) x) *
        Pr.χ0 (Tower.rot (-(V s).1) x)) x := fun V ↦ funext fun x ↦ tower_layers_lip_aux_perp0 _ x
  have eu1 : ∀ (V : ℝ → E F), (fun x ↦ (baseLF F Pr V).u s x 1) = fun x ↦ PDE.partialDeriv 0
      (fun x ↦ -((V s).2.1 / F.base.N0 ^ 2) * Real.cos (inner ℝ (F.base.N0 • frameE2 (V s).1) x) *
        Pr.χ0 (Tower.rot (-(V s).1) x)) x := fun V ↦ funext fun x ↦ tower_layers_lip_aux_perp1 _ x
  have eom : ∀ (V : ℝ → E F), (fun x ↦ (baseLF F Pr V).om s x) = fun x ↦
      iteratedPartialDeriv [0, 0] (fun x ↦ -((V s).2.1 / F.base.N0 ^ 2) *
        Real.cos (inner ℝ (F.base.N0 • frameE2 (V s).1) x) * Pr.χ0 (Tower.rot (-(V s).1) x)) x +
      iteratedPartialDeriv [1, 1] (fun x ↦ -((V s).2.1 / F.base.N0 ^ 2) *
        Real.cos (inner ℝ (F.base.N0 • frameE2 (V s).1) x) * Pr.χ0 (Tower.rot (-(V s).1) x)) x :=
    fun V ↦ funext fun x ↦ tower_layers_lip_aux_curl _ x
  have hd1 : ∀ j : Fin 2, (fun x ↦ ∂[j] ψZ x - ∂[j] ψW x) = iteratedPartialDeriv [j] D :=
    fun j ↦ (Layer.taylor_rem_ball_aux_iter_sub _ _ hψZs hψWs [j]).symm
  have hd2 : ∀ j : Fin 2, (fun x ↦
      iteratedPartialDeriv [j, j] ψZ x - iteratedPartialDeriv [j, j] ψW x) =
      iteratedPartialDeriv [j, j] D :=
        fun j ↦ (Layer.taylor_rem_ball_aux_iter_sub _ _ hψZs hψWs [j, j]).symm
  have hb1 : ∀ j : Fin 2, Analysis.cnormOn univ Mx (iteratedPartialDeriv [j] D) ≤
      ENNReal.ofReal (Lψ * d) := fun j ↦
    (cnormOn_partialDeriv_le Mx D j).trans (hψ' (Mx + 1) (by omega))
  have hb2 : ∀ j : Fin 2, Analysis.cnormOn univ Mx (iteratedPartialDeriv [j, j] D) ≤
      ENNReal.ofReal (Lψ * d) := fun j ↦
    (cnormOn_partialDeriv_le Mx _ j).trans
      ((cnormOn_partialDeriv_le (Mx + 1) D j).trans (hψ' (Mx + 2) le_rfl))
  have hu0 : Analysis.cnorm Mx (fun x ↦ (baseLF F Pr Z).u s x 0 - (baseLF F Pr W).u s x 0) ≤
      ENNReal.ofReal (Lψ * d) := by
    have e : (fun x ↦ (baseLF F Pr Z).u s x 0 - (baseLF F Pr W).u s x 0) =
        fun x ↦ (-1 : ℝ) * iteratedPartialDeriv [1] D x := by
      rw [← hd1]; funext x; rw [congrFun (eu0 Z) x, congrFun (eu0 W) x]; ring
    rw [e, ← Analysis.cnormOn_univ]
    refine (cnormOn_const_mul_le (-1 : ℝ) (hb1 1)).trans ?_
    rw [abs_neg, abs_one, one_mul]
  have hu1 : Analysis.cnorm Mx (fun x ↦ (baseLF F Pr Z).u s x 1 - (baseLF F Pr W).u s x 1) ≤
      ENNReal.ofReal (Lψ * d) := by
    have e : (fun x ↦ (baseLF F Pr Z).u s x 1 - (baseLF F Pr W).u s x 1) =
        iteratedPartialDeriv [0] D := by
      rw [← hd1]; funext x; rw [congrFun (eu1 Z) x, congrFun (eu1 W) x]
    rw [e, ← Analysis.cnormOn_univ]; exact hb1 0
  have huq : ∀ q : Fin 2, Analysis.cnorm Mx (fun x ↦
      (baseLF F Pr Z).u s x q - (baseLF F Pr W).u s x q) ≤
      ENNReal.ofReal (Lψ * d) := fun q ↦ by
    fin_cases q
    · exact hu0
    · exact hu1
  have hom : Analysis.cnorm Mx (fun x ↦ (baseLF F Pr Z).om s x - (baseLF F Pr W).om s x) ≤
      ENNReal.ofReal (Lψ * d + Lψ * d) := by
    have e : (fun x ↦ (baseLF F Pr Z).om s x - (baseLF F Pr W).om s x) =
        fun x ↦ iteratedPartialDeriv [0, 0] D x + iteratedPartialDeriv [1, 1] D x := by
      rw [← hd2, ← hd2]; funext x; rw [congrFun (eom Z) x, congrFun (eom W) x]; ring
    rw [e, ← Analysis.cnormOn_univ]
    exact cnormOn_add_le isOpen_univ (contDiff_top_iteratedPartialDeriv hDs [0, 0]).contDiffOn
      (contDiff_top_iteratedPartialDeriv hDs [1, 1]).contDiffOn hLψd hLψd (hb2 0) (hb2 1)
  have hcomp : ∀ (V : ℝ → E F), ContDiff ℝ ∞ (fun x ↦ -((V s).2.1 / F.base.N0 ^ 2) *
      Real.cos (inner ℝ (F.base.N0 • frameE2 (V s).1) x) * Pr.χ0 (Tower.rot (-(V s).1) x)) →
      ∀ q : Fin 2, ContDiff ℝ ∞ (fun x ↦ (baseLF F Pr V).u s x q) := by
    intro V hV q
    fin_cases q
    · rw [show (fun x ↦ (baseLF F Pr V).u s x ((fun i ↦ i) ⟨0, by norm_num⟩)) = _ from eu0 V]
      exact contDiff_const.mul (contDiff_top_iteratedPartialDeriv hV [1])
    · rw [show (fun x ↦ (baseLF F Pr V).u s x ((fun i ↦ i) ⟨1, by norm_num⟩)) = _ from eu1 V]
      exact contDiff_top_iteratedPartialDeriv hV [0]
  have hfd := tower_layers_lip_aux_fderivDiff ((baseLF F Pr Z).u s)
      ((baseLF F Pr W).u s) (hcomp Z hψZs)
    (hcomp W hψWs) (Lψ * d) hLψd (fun q ↦ by
      rw [← Analysis.cnormOn_univ]
      exact (cnormOn_mono_order hMx1 _).trans (by rw [Analysis.cnormOn_univ]; exact huq q))
  have hLd : Lψ * d ≤ max Lθ (4 * Lψ) * d :=
    mul_le_mul_of_nonneg_right ((by linarith : Lψ ≤ 4 * Lψ).trans (le_max_right _ _)) hd0
  refine ⟨hθ.trans (ENNReal.ofReal_le_ofReal ?_), hom.trans (ENNReal.ofReal_le_ofReal ?_),
    fun q ↦ (huq q).trans (ENNReal.ofReal_le_ofReal hLd), hfd.trans ?_⟩
  · exact (mul_le_mul_of_nonneg_left hpp hLθ0).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hd0)
  · calc Lψ * d + Lψ * d = (2 * Lψ) * d := by ring
      _ ≤ max Lθ (4 * Lψ) * d :=
        mul_le_mul_of_nonneg_right ((by linarith : 2 * Lψ ≤ 4 * Lψ).trans (le_max_right _ _)) hd0
  · calc 4 * (Lψ * d) = (4 * Lψ) * d := by ring
      _ ≤ max Lθ (4 * Lψ) * d := mul_le_mul_of_nonneg_right (le_max_right _ _) hd0

/-- Jets at the origin of finite sums of close families are close. -/
private theorem tower_layers_lip_aux_jetDiff {n Mx : ℕ} (f g : ℕ → R2 → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ i < n, ContDiff ℝ ∞ (f i)) (hg : ∀ i < n, ContDiff ℝ ∞ (g i))
    (hd : ∀ i < n, Analysis.cnorm Mx (fun x ↦ f i x - g i x) ≤ ENNReal.ofReal B) (a b : ℕ)
    (hab : a + b ≤ Mx) :
    |Analysis.mixedPartial a b (fun x ↦ ∑ i ∈ Finset.range n, f i x) 0 -
      Analysis.mixedPartial a b (fun x ↦ ∑ i ∈ Finset.range n, g i x) 0| ≤ n * B := by
  have hF : ContDiff ℝ ∞ (fun x ↦ ∑ i ∈ Finset.range n, f i x) :=
    ContDiff.sum fun i hi ↦ hf i (Finset.mem_range.1 hi)
  have hG : ContDiff ℝ ∞ (fun x ↦ ∑ i ∈ Finset.range n, g i x) :=
    ContDiff.sum fun i hi ↦ hg i (Finset.mem_range.1 hi)
  have hsub := Layer.taylor_rem_ball_aux_iter_sub _ _ hF hG
      (List.replicate a 0 ++ List.replicate b 1)
  have key : Analysis.mixedPartial a b (fun x ↦ ∑ i ∈ Finset.range n, f i x) 0 -
      Analysis.mixedPartial a b (fun x ↦ ∑ i ∈ Finset.range n, g i x) 0 =
      iteratedPartialDeriv (List.replicate a 0 ++ List.replicate b 1)
        (fun x ↦ ∑ i ∈ Finset.range n, (f i x - g i x)) 0 := by
    have e2 : (fun x ↦ ∑ i ∈ Finset.range n, (f i x - g i x)) =
        fun x ↦ (∑ i ∈ Finset.range n, f i x) - ∑ i ∈ Finset.range n, g i x :=
      funext fun x ↦ Finset.sum_sub_distrib (fun i ↦ f i x) (fun i ↦ g i x)
    rw [e2, hsub]; rfl
  rw [key]
  have hsum : Analysis.cnorm Mx (fun x ↦ ∑ i ∈ Finset.range n, (f i x - g i x)) ≤
      ENNReal.ofReal (n * B) := by
    rw [← Analysis.cnormOn_univ]
    have := cnormOn_sum_le isOpen_univ (Finset.range n) (fun i x ↦ f i x - g i x)
      (fun i hi ↦ ((hf i (Finset.mem_range.1 hi)).sub (hg i (Finset.mem_range.1 hi))).contDiffOn)
      (fun _ ↦ B) (fun _ _ ↦ hB) (fun i hi ↦ by
        rw [Analysis.cnormOn_univ]; exact hd i (Finset.mem_range.1 hi))
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using this
  exact Analysis.abs_iterPartial_le_of_cnorm_le (by positivity) hsum _ (by simp; omega) 0

/-- Two paths at distance `C` give recipe data within `K C`. -/
theorem tower_layers_lip_aux_dataClose (Z W : ℝ → E F) (T' t C Λ K γ R c : ℝ)
    (r₀ : Fin (F.k + 1) → ℝ)
    (hC : 0 ≤ C) (hΛ : 0 ≤ Λ) (Mx n' : ℕ) (hn' : n' < F.k + 1) (htT : t ≤ T')
    (hmono : ∀ j n : ℕ, j ≤ n → F.tIn j ≤ F.tIn n) (hM : (F.P (n' + 1)).M ≤ Mx)
    (hK1 : 1 ≤ K) (hKγ : γ ^ 3 + γ ≤ K) (hKR : R ^ 3 + R ≤ K) (hKn : (n' + 1 : ℕ) * Λ ≤ K)
    (hRZ : ∀ s ∈ Icc (F.tIn (n' + 1)) t, |(Z s).1| ≤ R ∧ |(Z s).2.1| ≤ R ∧ ∀ i : Fin (F.k + 1),
        ‖((Z s).2.2 i).1‖ ≤ R ∧ IsUnit ((Z s).2.2 i).2.1 ∧ ‖((Z s).2.2 i).2.1‖ ≤ γ ∧
        ‖Ring.inverse ((Z s).2.2 i).2.1‖ ≤ γ ∧
        IsUnit ((Z s).2.2 i).2.2 ∧ ‖((Z s).2.2 i).2.2‖ ≤ R ∧ ‖Ring.inverse ((Z s).2.2 i).2.2‖ ≤ R ∧
        (i.val + 1 ≤ F.k → ∀ x ∈ ball (0 : R2) (r₀ i), c ≤
          gradSq (Analysis.Poly.eval ((Z s).2.2 i).1) x) ∧
        c ≤ ‖Analysis.Poly.linVec ((Z s).2.2 i).1‖ ∧
        ‖((Z s).2.2 i).2.1‖ ≤ γL F r₀ i ∧ ‖Ring.inverse ((Z s).2.2 i).2.1‖ ≤ γL F r₀ i)
    (hRW : ∀ s ∈ Icc (F.tIn (n' + 1)) t, |(W s).1| ≤ R ∧ |(W s).2.1| ≤ R ∧ ∀ i : Fin (F.k + 1),
        ‖((W s).2.2 i).1‖ ≤ R ∧ IsUnit ((W s).2.2 i).2.1 ∧ ‖((W s).2.2 i).2.1‖ ≤ γ ∧
        ‖Ring.inverse ((W s).2.2 i).2.1‖ ≤ γ ∧
        IsUnit ((W s).2.2 i).2.2 ∧ ‖((W s).2.2 i).2.2‖ ≤ R ∧ ‖Ring.inverse ((W s).2.2 i).2.2‖ ≤ R ∧
        (i.val + 1 ≤ F.k → ∀ x ∈ ball (0 : R2) (r₀ i), c ≤
          gradSq (Analysis.Poly.eval ((W s).2.2 i).1) x) ∧
        c ≤ ‖Analysis.Poly.linVec ((W s).2.2 i).1‖ ∧
        ‖((W s).2.2 i).2.1‖ ≤ γL F r₀ i ∧ ‖Ring.inverse ((W s).2.2 i).2.1‖ ≤ γL F r₀ i)
    (hclose : ∀ s ∈ Icc (F.tIn (n' + 1)) t, ‖Z s - W s‖ ≤ C)
    (hfZ : ∀ i < n' + 1, (SmoothFam (Icc (F.tIn i) T') univ (fieldOf F κ Pr Z i).th ∧
      SmoothFam (Icc (F.tIn i) T') univ (fieldOf F κ Pr Z i).om ∧
      (∀ q : Fin 2, SmoothFam (Icc (F.tIn i) T') univ (fun t x ↦ (fieldOf F κ Pr Z i).u t x q))))
    (hfW : ∀ i < n' + 1, (SmoothFam (Icc (F.tIn i) T') univ (fieldOf F κ Pr W i).th ∧
      SmoothFam (Icc (F.tIn i) T') univ (fieldOf F κ Pr W i).om ∧
      (∀ q : Fin 2, SmoothFam (Icc (F.tIn i) T') univ (fun t x ↦ (fieldOf F κ Pr W i).u t x q))))
    (hL : ∀ i < n' + 1, (∀ s ∈ Icc (F.tIn i) t,
          Analysis.cnorm Mx (fun x ↦ (fieldOf F κ Pr Z i).th s x - (fieldOf F κ Pr W i).th s x) ≤
            ENNReal.ofReal (Λ * C) ∧
          Analysis.cnorm Mx (fun x ↦ (fieldOf F κ Pr Z i).om s x - (fieldOf F κ Pr W i).om s x) ≤
            ENNReal.ofReal (Λ * C) ∧
          (∀ q : Fin 2, Analysis.cnorm Mx (fun x ↦
            (fieldOf F κ Pr Z i).u s x q - (fieldOf F κ Pr W i).u s x q) ≤
            ENNReal.ofReal (Λ * C)) ∧
          ‖fderiv ℝ ((fieldOf F κ Pr Z i).u s) 0 - fderiv ℝ ((fieldOf F κ Pr W i).u s) 0‖ ≤
            Λ * C)) :
    DataClose (bg0 F κ Pr Z (n' + 1)) (bg0 F κ Pr W (n' + 1)) (kinOf F Z ⟨n', hn'⟩)
      (kinOf F W ⟨n', hn'⟩) t
      (K * C) := by
  have hI : ∀ i < n' + 1, ∀ s ∈ Icc (F.tIn (n' + 1)) t, s ∈ Icc (F.tIn i) t ∧
      s ∈ Icc (F.tIn i) T' :=
    fun i hi s hs ↦ ⟨⟨(hmono i (n' + 1) hi.le).trans hs.1, hs.2⟩,
      ⟨(hmono i (n' + 1) hi.le).trans hs.1, hs.2.trans htT⟩⟩
  obtain ⟨-, -, hThZ, hUZ, hOmZ⟩ := fieldOf_succ F κ Pr Z n' hn'
  obtain ⟨-, -, hThW, hUW, hOmW⟩ := fieldOf_succ F κ Pr W n' hn'
  have hnB : ((n' + 1 : ℕ) : ℝ) * (Λ * C) ≤ K * C := by nlinarith
  have hsm : ∀ (V : ℝ → E F) (i : ℕ) (g : ℝ → R2 → ℝ), i < n' + 1 →
      SmoothFam (Icc (F.tIn i) T') univ g →
      ∀ s ∈ Icc (F.tIn (n' + 1)) t, ContDiff ℝ ∞ (g s) :=
    fun _ i g hi hg s hs ↦ contDiffOn_univ.1 (hg.smooth s (hI i hi s hs).2)
  exact
  { Xt := fun s hs ↦
      ((tower_layers_lip_aux_comp F (Z s) (W s) ⟨n', hn'⟩).2.2.1.trans (hclose s hs)).trans
      (le_mul_of_one_le_left hC hK1)
    Phi := fun s hs s' hs' ↦
      (tower_layers_lip_aux_kinLip (YOf F Z ⟨n', hn'⟩) (YOf F W ⟨n', hn'⟩)
        (Icc (F.tIn (n' + 1)) t) γ C
        (fun u hu ↦ ((hRZ u hu).2.2 ⟨n', hn'⟩).2.1) (fun u hu ↦ ((hRW u hu).2.2 ⟨n', hn'⟩).2.1)
        (fun u hu ↦ ((hRZ u hu).2.2 ⟨n', hn'⟩).2.2.1) (fun u hu ↦
          ((hRZ u hu).2.2 ⟨n', hn'⟩).2.2.2.1)
        (fun u hu ↦ ((hRW u hu).2.2 ⟨n', hn'⟩).2.2.2.1)
        (fun u hu ↦
          ((tower_layers_lip_aux_comp F (Z u) (W u) ⟨n', hn'⟩).2.2.2.1).trans (hclose u hu))
        s hs s' hs').trans (mul_le_mul_of_nonneg_right hKγ hC)
    Rhat := fun s hs s' hs' ↦
      (tower_layers_lip_aux_kinLip (YROf F Z ⟨n', hn'⟩) (YROf F W ⟨n', hn'⟩)
        (Icc (F.tIn (n' + 1)) t) R C
        (fun u hu ↦ ((hRZ u hu).2.2 ⟨n', hn'⟩).2.2.2.2.1) (fun u hu ↦
          ((hRW u hu).2.2 ⟨n', hn'⟩).2.2.2.2.1)
        (fun u hu ↦ ((hRZ u hu).2.2 ⟨n', hn'⟩).2.2.2.2.2.1) (fun u hu ↦
          ((hRZ u hu).2.2 ⟨n', hn'⟩).2.2.2.2.2.2.1)
        (fun u hu ↦ ((hRW u hu).2.2 ⟨n', hn'⟩).2.2.2.2.2.2.1)
        (fun u hu ↦
          ((tower_layers_lip_aux_comp F (Z u) (W u) ⟨n', hn'⟩).2.2.2.2).trans (hclose u hu))
        s hs s' hs').trans (mul_le_mul_of_nonneg_right hKR hC)
    jTh := fun s hs a b hab ↦ by
      change |Analysis.mixedPartial a b ((bg0 F κ Pr Z (n' + 1)).Th s) 0 -
        Analysis.mixedPartial a b ((bg0 F κ Pr W (n' + 1)).Th s) 0| ≤ K * C
      rw [show (bg0 F κ Pr Z (n' + 1)).Th s = fun x ↦ ∑ i ∈ Finset.range (n' + 1),
          (fieldOf F κ Pr Z i).th s x
          from funext (hThZ s),
        show (bg0 F κ Pr W (n' + 1)).Th s = fun x ↦ ∑ i ∈ Finset.range (n' + 1),
          (fieldOf F κ Pr W i).th s x
          from funext (hThW s)]
      exact (tower_layers_lip_aux_jetDiff (fun i ↦ (fieldOf F κ Pr Z i).th s) (fun i ↦
          (fieldOf F κ Pr W i).th s)
        (Λ * C) (mul_nonneg hΛ hC) (fun i hi ↦ hsm Z i _ hi (hfZ i hi).1 s hs)
        (fun i hi ↦ hsm W i _ hi (hfW i hi).1 s hs) (fun i hi ↦ (hL i hi s (hI i hi s hs).1).1) a b
        (hab.trans hM)).trans hnB
    jU := fun s hs q a b hab ↦ by
      change |Analysis.mixedPartial a b (fun x ↦ (bg0 F κ Pr Z (n' + 1)).U s x q) 0 -
        Analysis.mixedPartial a b (fun x ↦ (bg0 F κ Pr W (n' + 1)).U s x q) 0| ≤ K * C
      rw [show (fun x ↦ (bg0 F κ Pr Z (n' + 1)).U s x q) =
            fun x ↦ ∑ i ∈ Finset.range (n' + 1), (fieldOf F κ Pr Z i).u s x q
          from funext fun x ↦ by rw [hUZ s x]; exact tower_layers_reg_aux_sumApply _ _ q,
        show (fun x ↦ (bg0 F κ Pr W (n' + 1)).U s x q) =
            fun x ↦ ∑ i ∈ Finset.range (n' + 1), (fieldOf F κ Pr W i).u s x q
          from funext fun x ↦ by rw [hUW s x]; exact tower_layers_reg_aux_sumApply _ _ q]
      exact (tower_layers_lip_aux_jetDiff (fun i x ↦ (fieldOf F κ Pr Z i).u s x q)
        (fun i x ↦ (fieldOf F κ Pr W i).u s x q) (Λ * C) (mul_nonneg hΛ hC)
        (fun i hi ↦ hsm Z i (fun t x ↦ (fieldOf F κ Pr Z i).u t x q) hi ((hfZ i hi).2.2 q) s hs)
        (fun i hi ↦ hsm W i (fun t x ↦ (fieldOf F κ Pr W i).u t x q) hi ((hfW i hi).2.2 q) s hs)
        (fun i hi ↦ ((hL i hi s (hI i hi s hs).1).2.2.1 q)) a b (hab.trans hM)).trans hnB
    jOm := fun s hs a b hab ↦ by
      change |Analysis.mixedPartial a b ((bg0 F κ Pr Z (n' + 1)).Om s) 0 -
        Analysis.mixedPartial a b ((bg0 F κ Pr W (n' + 1)).Om s) 0| ≤ K * C
      rw [show (bg0 F κ Pr Z (n' + 1)).Om s = fun x ↦ ∑ i ∈ Finset.range (n' + 1),
          (fieldOf F κ Pr Z i).om s x
          from funext (hOmZ s),
        show (bg0 F κ Pr W (n' + 1)).Om s = fun x ↦ ∑ i ∈ Finset.range (n' + 1),
          (fieldOf F κ Pr W i).om s x
          from funext (hOmW s)]
      exact (tower_layers_lip_aux_jetDiff (fun i ↦ (fieldOf F κ Pr Z i).om s) (fun i ↦
          (fieldOf F κ Pr W i).om s)
        (Λ * C) (mul_nonneg hΛ hC) (fun i hi ↦ hsm Z i _ hi (hfZ i hi).2.1 s hs)
        (fun i hi ↦ hsm W i _ hi (hfW i hi).2.1 s hs) (fun i hi ↦
          (hL i hi s (hI i hi s hs).1).2.1) a b
        (hab.trans hM)).trans hnB }

/-- The induction behind `tower_layers_lip`: for every layer a constant `Λ` such that paths at
distance `C` give fields and velocity gradients within `Λ C`. -/
theorem tower_layers_lip_aux_main (T R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ)
    (hF : FrameOK F κ T R γ c r₀) (Mx : ℕ) (hMx : ∀ m, m ≤ F.k + 1 → (F.P m).M ≤ Mx)
    (hMx1 : 1 ≤ Mx) :
    ∀ n : ℕ, ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ (t₀ T' : ℝ) (h Z W : ℝ → E F), 0 ≤ t₀ → t₀ ≤ T' → T' ≤ T →
      ContinuousOn h (Icc 0 t₀) → (∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀) → HistOK F κ Pr h t₀ R →
      Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) Z →
      Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) W →
      ∀ t ∈ Icc t₀ T', ∀ C : ℝ, (∀ s ∈ Icc t₀ t, ‖Z s - W s‖ ≤ C) →
      ∀ m, m < n → m ≤ F.k → (∀ s ∈ Icc (F.tIn m) t,
          Analysis.cnorm Mx (fun x ↦ (fieldOf F κ Pr Z m).th s x - (fieldOf F κ Pr W m).th s x) ≤
            ENNReal.ofReal (Λ * C) ∧
          Analysis.cnorm Mx (fun x ↦ (fieldOf F κ Pr Z m).om s x - (fieldOf F κ Pr W m).om s x) ≤
            ENNReal.ofReal (Λ * C) ∧
          (∀ q : Fin 2, Analysis.cnorm Mx (fun x ↦
            (fieldOf F κ Pr Z m).u s x q - (fieldOf F κ Pr W m).u s x q) ≤
            ENNReal.ofReal (Λ * C)) ∧
          ‖fderiv ℝ ((fieldOf F κ Pr Z m).u s) 0 - fderiv ℝ ((fieldOf F κ Pr W m).u s) 0‖ ≤
            Λ * C) := by
  obtain ⟨Cr, _, hCr⟩ := tower_layers_reg_aux_main F κ Pr T R γ c r₀ hF Mx (F.k + 1)
  have hpath : ∀ (t₀ T' : ℝ) (h Z : ℝ → E F), 0 ≤ t₀ → t₀ ≤ T' →
      (∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀) → Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) Z →
      ∀ s ∈ Icc 0 T', |(Z s).1| ≤ R ∧ |(Z s).2.1| ≤ R ∧ ∀ i : Fin (F.k + 1),
        ‖((Z s).2.2 i).1‖ ≤ R ∧ IsUnit ((Z s).2.2 i).2.1 ∧ ‖((Z s).2.2 i).2.1‖ ≤ γ ∧
        ‖Ring.inverse ((Z s).2.2 i).2.1‖ ≤ γ ∧
        IsUnit ((Z s).2.2 i).2.2 ∧ ‖((Z s).2.2 i).2.2‖ ≤ R ∧ ‖Ring.inverse ((Z s).2.2 i).2.2‖ ≤ R ∧
        (i.val + 1 ≤ F.k → ∀ x ∈ ball (0 : R2) (r₀ i), c ≤
          gradSq (Analysis.Poly.eval ((Z s).2.2 i).1) x) ∧
        c ≤ ‖Analysis.Poly.linVec ((Z s).2.2 i).1‖ ∧
        ‖((Z s).2.2 i).2.1‖ ≤ γL F r₀ i ∧ ‖Ring.inverse ((Z s).2.2 i).2.1‖ ≤ γL F r₀ i := by
    intro t₀ T' h Z _ _ hhR hadm s hs
    by_cases hst : s ≤ t₀
    · rw [hadm.hist s ⟨hs.1, hst⟩]; exact hhR s ⟨hs.1, hst⟩
    · exact hadm.mem s ⟨le_of_not_ge hst, hs.2⟩
  have hcl : ∀ (t₀ T' : ℝ) (h Z W : ℝ → E F), Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) Z →
      Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) W →
      ∀ t C, (∀ s ∈ Icc t₀ t, ‖Z s - W s‖ ≤ C) → 0 ≤ C →
      ∀ s ∈ Icc 0 t, ‖Z s - W s‖ ≤ C := by
    intro t₀ T' h Z W hZ hW t C hC hC0 s hs
    by_cases hst : s ≤ t₀
    · rw [hZ.hist s ⟨hs.1, hst⟩, hW.hist s ⟨hs.1, hst⟩, sub_self, norm_zero]; exact hC0
    · exact hC s ⟨le_of_not_ge hst, hs.2⟩
  intro n
  induction n with
  | zero => exact ⟨0, le_rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m hm _ ↦
      absurd hm (Nat.not_lt_zero m)⟩
  | succ n ih =>
    obtain ⟨Λn, hΛn0, hΛn⟩ := ih
    by_cases hnk : n ≤ F.k
    swap
    · exact ⟨Λn, hΛn0, fun t₀ T' h Z W h0 h1 h2 hh hhR hH hZ hW t ht C hC m hm hmk ↦
        hΛn t₀ T' h Z W h0 h1 h2 hh hhR hH hZ hW t ht C hC m (by omega) hmk⟩
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · obtain ⟨Lb, _, hLb⟩ := tower_layers_lip_aux_baseL F Pr R Mx hMx1
      refine ⟨max Λn Lb, le_max_of_le_left hΛn0,
          fun t₀ T' h Z W h0 h1 _ _ hhR _ hZ hW t ht C hC m hm hmk ↦ ?_⟩
      obtain rfl : m = 0 := by omega
      have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC t₀ ⟨le_rfl, ht.1⟩)
      have hrZ := hpath t₀ T' h Z h0 h1 hhR hZ
      have hrW := hpath t₀ T' h W h0 h1 hhR hW
      have e0Z : fieldOf F κ Pr Z 0 = baseLF F Pr Z :=
        (fieldOf_succ F κ Pr Z 0 (Nat.succ_pos _)).2.1
      have e0W : fieldOf F κ Pr W 0 = baseLF F Pr W :=
        (fieldOf_succ F κ Pr W 0 (Nat.succ_pos _)).2.1
      rw [e0Z, e0W]
      intro s hs
      have hs0 : s ∈ Icc 0 T' := ⟨(hF.tIn_mem 0 (Nat.zero_le _)).1.trans hs.1, hs.2.trans ht.2⟩
      have hd : ‖Z s - W s‖ ≤ C :=
        hcl t₀ T' h Z W hZ hW t C hC hC0 s ⟨(hF.tIn_mem 0 (Nat.zero_le _)).1.trans hs.1, hs.2⟩
      obtain ⟨b1, b2, b3, b4⟩ :=
        hLb Z W s (hrZ s hs0).1 (hrZ s hs0).2.1 (hrW s hs0).1 (hrW s hs0).2.1
      have hle : Lb * ‖Z s - W s‖ ≤ max Λn Lb * C :=
        mul_le_mul (le_max_right _ _) hd (norm_nonneg _)
        (le_max_of_le_left hΛn0)
      have hE : ENNReal.ofReal (Lb * ‖Z s - W s‖) ≤ ENNReal.ofReal (max Λn Lb * C) :=
        ENNReal.ofReal_le_ofReal hle
      exact ⟨b1.trans hE, b2.trans hE, fun q ↦ (b3 q).trans hE, b4.trans hle⟩
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have hn1 : n' < F.k + 1 := by omega
      set Kn : ℝ := max (max 1 (max (γ ^ 3 + γ) (R ^ 3 + R))) ((n' + 1 : ℕ) * Λn)
      have hKn0 : 0 ≤ Kn := le_trans zero_le_one ((le_max_left _ _).trans (le_max_left _ _))
      obtain ⟨Lθ, _, hLθ⟩ :=
        reg_thetaLayer_lip Pr (F.P (n' + 1)) κ (F.Nof n') T Cr (γL F r₀ ⟨n', hn1⟩ ^ 2) c
          (r₀ ⟨n', hn1⟩) Mx
      obtain ⟨-, Lω, -, _, -, hLω⟩ :=
        reg_omegaLayer Pr (F.P (n' + 1)) κ (F.Nof n') T Cr (γL F r₀ ⟨n', hn1⟩ ^ 2) c
          (r₀ ⟨n', hn1⟩) Mx
      obtain ⟨-, Lu, -, hLu0, -, hLu⟩ :=
        reg_uLayer Pr (F.P (n' + 1)) κ (F.Nof n') T Cr (γL F r₀ ⟨n', hn1⟩ ^ 2) c
          (r₀ ⟨n', hn1⟩) Mx
      set Λ' : ℝ := max Λn (max (Lθ * Kn) (max (Lω * Kn) (4 * (Lu * Kn))))
      have hΛnΛ' : Λn ≤ Λ' := le_max_left _ _
      refine ⟨Λ', hΛn0.trans hΛnΛ',
          fun t₀ T' h Z W h0 h1 h2 hh hhR hH hZ hW t ht C hC m hm hmk ↦ ?_⟩
      have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC t₀ ⟨le_rfl, ht.1⟩)
      have IH := hΛn t₀ T' h Z W h0 h1 h2 hh hhR hH hZ hW t ht C hC
      have hmonoC : ∀ {x : ℝ}, x ≤ Λ' * C → ENNReal.ofReal x ≤ ENNReal.ofReal (Λ' * C) :=
        fun hx ↦ ENNReal.ofReal_le_ofReal hx
      rcases (Nat.lt_succ_iff.1 hm).lt_or_eq with hlt | rfl
      · intro s hs
        obtain ⟨a1, a2, a3, a4⟩ := IH m hlt hmk s hs
        have hle : Λn * C ≤ Λ' * C := mul_le_mul_of_nonneg_right hΛnΛ' hC0
        exact ⟨a1.trans (hmonoC hle), a2.trans (hmonoC hle), fun q ↦
            (a3 q).trans (hmonoC hle), a4.trans hle⟩
      have factsZ := hCr t₀ T' h Z h0 h1 h2 hh hhR hH hZ
      have factsW := hCr t₀ T' h W h0 h1 h2 hh hhR hH hW
      have hrZ := hpath t₀ T' h Z h0 h1 hhR hZ
      have hrW := hpath t₀ T' h W h0 h1 hhR hW
      have htIn0 : 0 ≤ F.tIn (n' + 1) := (hF.tIn_mem (n' + 1) (by omega)).1
      have htInt₀ : F.tIn (n' + 1) ≤ t₀ := hH.tIn_le (n' + 1) (by omega)
      have hIt : Icc (F.tIn (n' + 1)) t ⊆ Icc 0 T' := fun s hs ↦ ⟨htIn0.trans hs.1, hs.2.trans ht.2⟩
      have hclose : ∀ s ∈ Icc (F.tIn (n' + 1)) t, ‖Z s - W s‖ ≤ C := fun s hs ↦
        hcl t₀ T' h Z W hZ hW t C hC hC0 s ⟨htIn0.trans hs.1, hs.2⟩
      have hDC := tower_layers_lip_aux_dataClose F κ Pr Z W T' t C Λn Kn γ R c r₀ hC0
          hΛn0 Mx n' hn1 ht.2
        hF.tIn_mono (hMx (n' + 1) (by omega)) ((le_max_left _ _).trans (le_max_left _ _))
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) (le_max_right _ _)
        (fun s hs ↦ hrZ s (hIt hs)) (fun s hs ↦ hrW s (hIt hs)) hclose
        (fun i hi ↦ ⟨(factsZ i (by omega) (by omega)).1, (factsZ i (by omega) (by omega)).2.1,
          (factsZ i (by omega) (by omega)).2.2.1⟩)
        (fun i hi ↦ ⟨(factsW i (by omega) (by omega)).1, (factsW i (by omega) (by omega)).2.1,
          (factsW i (by omega) (by omega)).2.2.1⟩)
        (fun i hi ↦ IH i hi (by omega))
      have hRegZ : RegData Pr (F.P (n' + 1)) κ (bg0 F κ Pr Z (n' + 1)) (kinOf F Z ⟨n', hn1⟩) T' Cr
          (γL F r₀ ⟨n', hn1⟩ ^ 2) c
          (r₀ ⟨n', hn1⟩) := (factsZ (n' + 1) (by omega) hmk).2.2.2.2 ⟨n', hn1⟩ rfl
      have hRegW : RegData Pr (F.P (n' + 1)) κ (bg0 F κ Pr W (n' + 1)) (kinOf F W ⟨n', hn1⟩) T' Cr
          (γL F r₀ ⟨n', hn1⟩ ^ 2) c
          (r₀ ⟨n', hn1⟩) := (factsW (n' + 1) (by omega) hmk).2.2.2.2 ⟨n', hn1⟩ rfl
      have hRegZt := hRegZ.mono (htInt₀.trans ht.1) ht.2
      have hRegWt := hRegW.mono (htInt₀.trans ht.1) ht.2
      have hT : t - (bg0 F κ Pr Z (n' + 1)).tIn ≤ T := by
        change t - F.tIn (n' + 1) ≤ T; linarith [ht.2]
      have htIneq : (bg0 F κ Pr Z (n' + 1)).tIn = (bg0 F κ Pr W (n' + 1)).tIn :=
        show F.tIn (n' + 1) = F.tIn (n' + 1) from rfl
      have hAeq : (bg0 F κ Pr Z (n' + 1)).Aflat = (bg0 F κ Pr W (n' + 1)).Aflat :=
        (tower_layers_reg_aux_Aflat F κ Pr t₀ h Z hZ.hist
          (fun m hm ↦ (hF.tIn_mem m hm).1) hF.tIn_mono
          hH.tIn_le n' hn1).trans
        (tower_layers_reg_aux_Aflat F κ Pr t₀ h W hW.hist
          (fun m hm ↦ (hF.tIn_mem m hm).1) hF.tIn_mono
          hH.tIn_le n' hn1).symm
      have hδ0 : 0 ≤ Kn * C := mul_nonneg hKn0 hC0
      obtain ⟨eZ, -, -, -, -⟩ := fieldOf_succ F κ Pr Z n' hn1
      obtain ⟨eW, -, -, -, -⟩ := fieldOf_succ F κ Pr W n' hn1
      have hθb : Lθ * (Kn * C) ≤ Λ' * C := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right
            ((le_max_left _ _).trans (le_max_right _ _)) hC0
      have hωb : Lω * (Kn * C) ≤ Λ' * C := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
            (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hC0
      have hub : Lu * (Kn * C) ≤ Λ' * C := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right
            (le_trans ?_ (((le_max_right _ _).trans (le_max_right _ _)).trans
          (le_max_right _ _))) hC0
        nlinarith [mul_nonneg hLu0 hKn0]
      have hub4 : 4 * (Lu * (Kn * C)) ≤ Λ' * C := by
        rw [show 4 * (Lu * (Kn * C)) = (4 * (Lu * Kn)) * C by ring]
        exact mul_le_mul_of_nonneg_right
            (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hC0
      rw [eZ, eW]
      intro s hs
      have hθ := hLθ _ _ _ _ t hT htIneq hAeq hRegZt hRegWt (Kn * C) hδ0 hDC s hs
      have hω := hLω _ _ _ _ t hT htIneq hAeq hRegZt hRegWt (Kn * C) hδ0 hDC s hs
      have hu := hLu _ _ _ _ t hT htIneq hAeq hRegZt hRegWt (Kn * C) hδ0 hDC s hs
      refine ⟨hθ.trans (hmonoC hθb), hω.trans (hmonoC hωb), fun q ↦ (hu q).trans (hmonoC hub), ?_⟩
      have hsT : s ∈ Icc (F.tIn (n' + 1)) T' := ⟨hs.1, hs.2.trans ht.2⟩
      have hcZ : ∀ q : Fin 2, ContDiff ℝ ∞ (fun x ↦
          Raw.uLayer Pr (F.P (n' + 1)) (bg0 F κ Pr Z (n' + 1)) κ
          (kinOf F Z ⟨n', hn1⟩) (F.Nof n') s x q) := fun q ↦ by
        have := ((factsZ (n' + 1) (by omega) hmk).2.2.1 q).smooth s hsT
        rw [eZ] at this; exact contDiffOn_univ.1 this
      have hcW : ∀ q : Fin 2, ContDiff ℝ ∞ (fun x ↦
          Raw.uLayer Pr (F.P (n' + 1)) (bg0 F κ Pr W (n' + 1)) κ
          (kinOf F W ⟨n', hn1⟩) (F.Nof n') s x q) := fun q ↦ by
        have := ((factsW (n' + 1) (by omega) hmk).2.2.1 q).smooth s hsT
        rw [eW] at this; exact contDiffOn_univ.1 this
      refine (tower_layers_lip_aux_fderivDiff _ _ hcZ hcW (Lu * (Kn * C))
          (mul_nonneg hLu0 hδ0) fun q ↦ ?_).trans hub4
      rw [← Analysis.cnormOn_univ]
      exact (cnormOn_mono_order hMx1 _).trans (by rw [Analysis.cnormOn_univ]; exact hu q)

/-- When two admissible paths differ by at most `C`, the recipe data of every block and the site
gradients move by at most `Λ C`. -/
theorem tower_layers_lip (T R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ)
    (hF : FrameOK F κ T R γ c r₀) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ (t₀ T' : ℝ) (h Z W : ℝ → E F), 0 ≤ t₀ → t₀ ≤ T' → T' ≤ T →
      ContinuousOn h (Icc 0 t₀) → (∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀) → HistOK F κ Pr h t₀ R →
      Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) Z →
      Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) W →
      ∀ t ∈ Icc t₀ T', ∀ C : ℝ, (∀ s ∈ Icc t₀ t, ‖Z s - W s‖ ≤ C) →
        (∀ i : Fin (F.k + 1),
          DataClose (bg0 F κ Pr Z (i.val + 1)) (bg0 F κ Pr W (i.val + 1)) (kinOf F Z i)
            (kinOf F W i) t (Λ * C)) ∧
        ∀ i : Fin (F.k + 1), ‖siteGrads F κ Pr Z t i - siteGrads F κ Pr W t i‖ ≤ Λ * C := by
  set Mx : ℕ := (Finset.range (F.k + 2)).sup (fun m ↦ (F.P m).M) + 1
  have hMx : ∀ m, m ≤ F.k + 1 → (F.P m).M ≤ Mx := fun m hm ↦
    (Finset.le_sup (f := fun m ↦ (F.P m).M) (Finset.mem_range.2 (by omega))).trans (Nat.le_succ _)
  have hMx1 : 1 ≤ Mx := Nat.le_add_left 1 _
  obtain ⟨Λf, hΛf0, hΛf⟩ := tower_layers_lip_aux_main F κ Pr T R γ c r₀ hF Mx hMx hMx1 (F.k + 1)
  obtain ⟨Cr, _, hCr⟩ := tower_layers_reg_aux_main F κ Pr T R γ c r₀ hF Mx (F.k + 1)
  set Λt : ℝ := max Λf (max (max 1 (max (γ ^ 3 + γ) (R ^ 3 + R))) ((F.k + 1 : ℕ) * Λf))
  have hΛfΛt : Λf ≤ Λt := le_max_left _ _
  refine ⟨Λt, hΛf0.trans hΛfΛt, fun t₀ T' h Z W h0 h1 h2 hh hhR hH hZ hW t ht C hC ↦ ?_⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC t₀ ⟨le_rfl, ht.1⟩)
  have L := hΛf t₀ T' h Z W h0 h1 h2 hh hhR hH hZ hW t ht C hC
  have factsZ := hCr t₀ T' h Z h0 h1 h2 hh hhR hH hZ
  have factsW := hCr t₀ T' h W h0 h1 h2 hh hhR hH hW
  have hpath : ∀ (V : ℝ → E F), Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) V →
      ∀ s ∈ Icc 0 T', |(V s).1| ≤ R ∧ |(V s).2.1| ≤ R ∧ ∀ i : Fin (F.k + 1),
        ‖((V s).2.2 i).1‖ ≤ R ∧ IsUnit ((V s).2.2 i).2.1 ∧ ‖((V s).2.2 i).2.1‖ ≤ γ ∧
        ‖Ring.inverse ((V s).2.2 i).2.1‖ ≤ γ ∧
        IsUnit ((V s).2.2 i).2.2 ∧ ‖((V s).2.2 i).2.2‖ ≤ R ∧ ‖Ring.inverse ((V s).2.2 i).2.2‖ ≤ R ∧
        (i.val + 1 ≤ F.k → ∀ x ∈ ball (0 : R2) (r₀ i), c ≤
          gradSq (Analysis.Poly.eval ((V s).2.2 i).1) x) ∧
        c ≤ ‖Analysis.Poly.linVec ((V s).2.2 i).1‖ ∧
        ‖((V s).2.2 i).2.1‖ ≤ γL F r₀ i ∧ ‖Ring.inverse ((V s).2.2 i).2.1‖ ≤ γL F r₀ i := by
    intro V hadm s hs
    by_cases hst : s ≤ t₀
    · rw [hadm.hist s ⟨hs.1, hst⟩]; exact hhR s ⟨hs.1, hst⟩
    · exact hadm.mem s ⟨le_of_not_ge hst, hs.2⟩
  have hcl : ∀ s ∈ Icc 0 t, ‖Z s - W s‖ ≤ C := by
    intro s hs
    by_cases hst : s ≤ t₀
    · rw [hZ.hist s ⟨hs.1, hst⟩, hW.hist s ⟨hs.1, hst⟩, sub_self, norm_zero]; exact hC0
    · exact hC s ⟨le_of_not_ge hst, hs.2⟩
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have htIn0 : 0 ≤ F.tIn (i.val + 1) := (hF.tIn_mem (i.val + 1) (by omega)).1
    have hIt : Icc (F.tIn (i.val + 1)) t ⊆ Icc 0 T' :=
      fun s hs ↦ ⟨htIn0.trans hs.1, hs.2.trans ht.2⟩
    have hKn : ((i.val + 1 : ℕ) : ℝ) * Λf ≤ Λt :=
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : i.val + 1 ≤ F.k + 1)) hΛf0).trans
        (le_max_right _ _)).trans (le_max_right _ _)
    exact tower_layers_lip_aux_dataClose F κ Pr Z W T' t C Λf Λt γ R c r₀ hC0 hΛf0 Mx
        i.val i.isLt ht.2
      hF.tIn_mono (hMx (i.val + 1) (by omega))
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
      ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans
        (le_max_right _ _))
      ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans
        (le_max_right _ _)) hKn
      (fun s hs ↦ hpath Z hZ s (hIt hs)) (fun s hs ↦ hpath W hW s (hIt hs))
      (fun s hs ↦ hcl s ⟨htIn0.trans hs.1, hs.2⟩)
      (fun j hj ↦ ⟨(factsZ j (by omega) (by omega)).1, (factsZ j (by omega) (by omega)).2.1,
        (factsZ j (by omega) (by omega)).2.2.1⟩)
      (fun j hj ↦ ⟨(factsW j (by omega) (by omega)).1, (factsW j (by omega) (by omega)).2.1,
        (factsW j (by omega) (by omega)).2.2.1⟩)
      (fun j hj ↦ L j (by omega) (by omega))
  · exact ((L i.val i.isLt (by omega)) t
        ⟨(hH.tIn_le i.val (by omega)).trans ht.1, le_rfl⟩).2.2.2.trans
      (mul_le_mul_of_nonneg_right hΛfΛt hC0)

/-- A vector of the plane in coordinates, with `‖u‖ ≤ |u_0| + |u_1|`. -/
theorem tower_field_aux_vec (u : R2) : u = u 0 • e 0 + u 1 • e 1 ∧ ‖u‖ ≤ |u 0| + |u 1| := by
  constructor
  · ext k; fin_cases k <;> simp [e]
  · exact (PiLp.norm_le_sum_norm u).trans_eq (Fin.sum_univ_two _)

/-- A matrix in coordinates, with its norm at most the sum of its entries. -/
private theorem tower_field_aux_clm (A : R2 →L[ℝ] R2) :
    (∀ v : R2, A v = v 0 • A (e 0) + v 1 • A (e 1)) ∧ ‖A‖ ≤ ∑ i : Fin 2, ∑ j : Fin 2,
      |A (e j) i| := by
  have hv : ∀ v : R2, A v = v 0 • A (e 0) + v 1 • A (e 1) := fun v ↦ by
    conv_lhs => rw [(tower_field_aux_vec v).1]
    rw [map_add, map_smul, map_smul]
  exact ⟨hv, (tower_layers_lip_aux_opNorm2 A).trans_eq Finset.sum_comm⟩

/-- A matrix family with continuous entries is continuous. -/
theorem tower_field_aux_clm_cont {S : Set ℝ} {A : ℝ → (R2 →L[ℝ] R2)}
    (h : ∀ i j : Fin 2, ContinuousOn (fun t ↦ A t (e j) i) S) : ContinuousOn A S := by
  rw [continuousOn_clm_apply]
  intro v
  have e1 : (fun t ↦ A t v) = fun t ↦ v 0 • ((A t (e 0) 0) • e 0 + (A t (e 0) 1) • e 1)
      + v 1 • ((A t (e 1) 0) • e 0 + (A t (e 1) 1) • e 1) := by
    funext t
    rw [(tower_field_aux_clm (A t)).1 v, ← (tower_field_aux_vec (A t (e 0))).1,
      ← (tower_field_aux_vec (A t (e 1))).1]
  rw [e1]
  have c0 : ContinuousOn (fun _ : ℝ ↦ e 0) S := continuousOn_const
  have c1 : ContinuousOn (fun _ : ℝ ↦ e 1) S := continuousOn_const
  exact ((((h 0 0).smul c0).add ((h 1 0).smul c1)).const_smul (v 0)).add
    ((((h 0 1).smul c0).add ((h 1 1).smul c1)).const_smul (v 1))

/-- The entries of the velocity gradient at the origin are first order mixed partials. -/
private theorem tower_field_aux_fderiv_entry {U : R2 → R2}
    (hU : ∀ q : Fin 2, ContDiff ℝ ∞ (fun x ↦ U x q))
    (i j : Fin 2) :
    fderiv ℝ U 0 (e j) i
      = Analysis.mixedPartial (if j = 0 then 1 else 0) (if j = 0 then 0 else 1)
        (fun x ↦ U x i) 0 := by
  have hd : DifferentiableAt ℝ U 0 :=
    differentiableAt_euclidean.mpr fun q ↦ ((hU q).differentiable (by simp)).differentiableAt
  have hc : fderiv ℝ (fun x ↦ U x i) 0 =
      (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).comp (fderiv ℝ U 0) := by
    rw [show (fun x ↦ U x i) = (EuclideanSpace.proj i : R2 →L[ℝ] ℝ) ∘ U from rfl]
    exact ((EuclideanSpace.proj i : R2 →L[ℝ] ℝ).hasFDerivAt.comp 0 hd.hasFDerivAt).fderiv
  fin_cases j
  · change fderiv ℝ U 0 (e 0) i = fderiv ℝ (fun x ↦ U x i) 0 (EuclideanSpace.single 0 (1 : ℝ))
    rw [hc]; rfl
  · change fderiv ℝ U 0 (e 1) i = fderiv ℝ (fun x ↦ U x i) 0 (EuclideanSpace.single 1 (1 : ℝ))
    rw [hc]; rfl

/-- Mixed partials at the origin are linear. -/
theorem tower_field_aux_jet_add {f g : R2 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (c : ℝ) (a b : ℕ) :
    Analysis.mixedPartial a b (fun x ↦ c * f x + g x) 0 = c * Analysis.mixedPartial a b f 0 +
      Analysis.mixedPartial a b g 0 := by
  unfold Analysis.mixedPartial
  set w := List.replicate a (0 : Fin 2) ++ List.replicate b (1 : Fin 2)
  have hcf : ContDiff ℝ w.length (fun x ↦ c * f x) :=
    (contDiff_const.mul hf).of_le (by exact_mod_cast le_top)
  have hg' : ContDiff ℝ w.length g := hg.of_le (by exact_mod_cast le_top)
  rw [Analysis.iterPartial_add hcf hg' w le_rfl, Analysis.iterPartial_const_mul]

/-- The stirrer profile is smooth with jets at the origin at most `1` and velocity gradient at most
`1`. -/
theorem tower_field_aux_H :
    (∀ m : Fin 2, ContDiff ℝ ∞ (fun x ↦ perpGrad Pr.H x m)) ∧
    (∀ (m : Fin 2) (p q : ℕ), |Analysis.mixedPartial p q (fun x ↦ perpGrad Pr.H x m) 0| ≤ 1) ∧
    ‖fderiv ℝ (perpGrad Pr.H) 0‖ ≤ 1 := by
  obtain ⟨-, hfd, hj, -⟩ := steeringProfile_core_jets Pr
  have hsm : ∀ m : Fin 2, ContDiff ℝ ∞ (fun x ↦ perpGrad Pr.H x m) :=
    fun m ↦ contDiff_euclidean.mp (contDiff_perpGrad Pr.hH.smooth) m
  have hperp : ∀ v : R2, ∀ m : Fin 2, |perp v m| ≤ ‖v‖ := fun v m ↦
    ((coord_sub_le (perp v) (perp v) m).2).trans (aFun_lipschitz_aux_perp v v).1.le
  refine ⟨hsm, fun m p q ↦ ?_, ?_⟩
  · by_cases hpq : p + q = 1
    · have key : ∀ j : Fin 2, |fderiv ℝ (perpGrad Pr.H) 0 (e j) m| ≤ 1 := fun j ↦ by
        rw [hfd]; refine (hperp (e j) m).trans ?_; simp [e]
      rcases Nat.eq_zero_or_pos p with hp | hp
      · have hq : q = 1 := by omega
        subst hp; subst hq
        have h := tower_field_aux_fderiv_entry hsm m 1
        simp only [Fin.isValue, one_ne_zero, ite_false] at h
        rw [← h]; exact key 1
      · have hp1 : p = 1 := by omega
        have hq : q = 0 := by omega
        subst hp1; subst hq
        have h := tower_field_aux_fderiv_entry hsm m 0
        simp only [Fin.isValue, ite_true] at h
        rw [← h]; exact key 0
    · rw [hj m p q hpq, abs_zero]; exact zero_le_one
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [hfd v, (aFun_lipschitz_aux_perp v v).1, one_mul]

/-- The jets and the velocity gradient of `c ∇^⊥H + U` split into the stirrer part and the
background part. -/
private theorem tower_field_aux_Udec {U : R2 → R2} (hU : ∀ q : Fin 2, ContDiff ℝ ∞ (fun x ↦ U x q))
    (cψ : ℝ) (Mo : ℕ) :
    (∀ (m : Fin 2) (p q : ℕ), p + q ≤ Mo →
      Analysis.truncJet Mo (fun x ↦ cψ • perpGrad Pr.H x + U x) m p q
        = cψ * Analysis.mixedPartial p q (fun x ↦ perpGrad Pr.H x m) 0 +
          Analysis.mixedPartial p q (fun x ↦ U x m) 0) ∧
    fderiv ℝ (fun x ↦ cψ • perpGrad Pr.H x + U x) 0 = cψ • fderiv ℝ (perpGrad Pr.H) 0 +
      fderiv ℝ U 0 := by
  obtain ⟨hHs, -, -⟩ := tower_field_aux_H Pr
  constructor
  · intro m p q hpq
    simp only [Analysis.truncJet, ite_eq_left hpq, Analysis.vjet]
    have e1 : (fun x ↦ (cψ • perpGrad Pr.H x + U x) m) = fun x ↦
        cψ * perpGrad Pr.H x m + U x m := by
      rfl
    rw [e1]
    exact tower_field_aux_jet_add (hHs m) (hU m) cψ p q
  · have hdU : DifferentiableAt ℝ U 0 :=
      differentiableAt_euclidean.mpr fun q ↦ ((hU q).differentiable (by simp)).differentiableAt
    have hdH : DifferentiableAt ℝ (perpGrad Pr.H) 0 :=
      ((contDiff_perpGrad Pr.hH.smooth).differentiable
        (by simp)).differentiableAt
    exact ((hdH.hasFDerivAt.const_smul cψ).add hdU.hasFDerivAt).fderiv

/-- Bounds on the jets and the velocity gradient of `c ∇^⊥H + U` from bounds on those of `U`. -/
private theorem tower_field_aux_U {U : R2 → R2} (hU : ∀ q : Fin 2, ContDiff ℝ ∞ (fun x ↦ U x q))
    (cψ B : ℝ) (Mo : ℕ)
    (hB : ∀ (q : Fin 2) (a b : ℕ), a + b ≤ Mo → |Analysis.mixedPartial a b (fun x ↦ U x q) 0| ≤ B)
    (hMo : 1 ≤ Mo) :
    (∀ (m : Fin 2) (p q : ℕ), p + q ≤ Mo →
      Analysis.truncJet Mo (fun x ↦ cψ • perpGrad Pr.H x + U x) m p q
        = cψ * Analysis.mixedPartial p q (fun x ↦ perpGrad Pr.H x m) 0 +
          Analysis.mixedPartial p q (fun x ↦ U x m) 0) ∧
    (∀ (m : Fin 2) (p q : ℕ), p + q ≤ Mo →
      |Analysis.truncJet Mo (fun x ↦ cψ • perpGrad Pr.H x + U x) m p q| ≤ |cψ| + B) ∧
    fderiv ℝ (fun x ↦ cψ • perpGrad Pr.H x + U x) 0 =
      cψ • fderiv ℝ (perpGrad Pr.H) 0 + fderiv ℝ U 0 ∧
    ‖fderiv ℝ (fun x ↦ cψ • perpGrad Pr.H x + U x) 0‖ ≤ |cψ| + 4 * B ∧
    (∀ i j : Fin 2, |fderiv ℝ U 0 (e j) i| ≤ B) := by
  obtain ⟨_, hHj, hHd⟩ := tower_field_aux_H Pr
  obtain ⟨hjet, hfd⟩ := tower_field_aux_Udec Pr hU cψ Mo
  have hentry : ∀ i j : Fin 2, |fderiv ℝ U 0 (e j) i| ≤ B := by
    intro i j
    rw [tower_field_aux_fderiv_entry hU i j]
    by_cases hj : j = 0
    · simp only [hj, ite_true]; exact hB i 1 0 (by omega)
    · simp only [hj, ite_false]; exact hB i 0 1 (by omega)
  refine ⟨hjet, fun m p q hpq ↦ ?_, hfd, ?_, hentry⟩
  · rw [hjet m p q hpq]
    refine (abs_add_le _ _).trans (add_le_add ?_ (hB m p q hpq))
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hHj m p q) (abs_nonneg _)).trans_eq (mul_one _)
  · rw [hfd]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hHd (abs_nonneg _)).trans_eq (mul_one _)
    · refine (tower_field_aux_clm _).2.trans ?_
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      linarith [hentry 0 0, hentry 0 1, hentry 1 0, hentry 1 1]

/-- Differences of the jets and velocity gradients of two transporting velocities. -/
private theorem tower_field_aux_Udiff {U₁ U₂ : R2 → R2}
    (hU₁ : ∀ q : Fin 2, ContDiff ℝ ∞ (fun x ↦ U₁ x q))
    (hU₂ : ∀ q : Fin 2, ContDiff ℝ ∞ (fun x ↦ U₂ x q)) (c₁ c₂ dB : ℝ) (Mo : ℕ)
    (hdB : ∀ (q : Fin 2) (a b : ℕ), a + b ≤ Mo →
      |Analysis.mixedPartial a b (fun x ↦ U₁ x q) 0 -
          Analysis.mixedPartial a b (fun x ↦ U₂ x q) 0| ≤ dB)
          (hMo : 1 ≤ Mo) :
    (∀ (m : Fin 2) (p q : ℕ), p + q ≤ Mo →
      |Analysis.truncJet Mo (fun x ↦ c₁ • perpGrad Pr.H x + U₁ x) m p q
        - Analysis.truncJet Mo (fun x ↦ c₂ • perpGrad Pr.H x + U₂ x) m p q| ≤ |c₁ - c₂| + dB) ∧
    ‖fderiv ℝ (fun x ↦ c₁ • perpGrad Pr.H x + U₁ x) 0 -
          fderiv ℝ (fun x ↦ c₂ • perpGrad Pr.H x + U₂ x) 0‖
      ≤ |c₁ - c₂| + 4 * dB := by
  obtain ⟨_, hHj, hHd⟩ := tower_field_aux_H Pr
  obtain ⟨hj1, hfd1⟩ := tower_field_aux_Udec Pr hU₁ c₁ Mo
  obtain ⟨hj2, hfd2⟩ := tower_field_aux_Udec Pr hU₂ c₂ Mo
  constructor
  · intro m p q hpq
    rw [hj1 m p q hpq, hj2 m p q hpq]
    have e1 : c₁ * Analysis.mixedPartial p q (fun x ↦ perpGrad Pr.H x m) 0 +
        Analysis.mixedPartial p q (fun x ↦ U₁ x m) 0
        - (c₂ * Analysis.mixedPartial p q (fun x ↦ perpGrad Pr.H x m) 0 +
          Analysis.mixedPartial p q (fun x ↦ U₂ x m) 0)
        = (c₁ - c₂) * Analysis.mixedPartial p q (fun x ↦ perpGrad Pr.H x m) 0
          + (Analysis.mixedPartial p q (fun x ↦ U₁ x m) 0 -
            Analysis.mixedPartial p q (fun x ↦ U₂ x m) 0) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans (add_le_add ?_ (hdB m p q hpq))
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hHj m p q) (abs_nonneg _)).trans_eq (mul_one _)
  · rw [hfd1, hfd2]
    have e1 : c₁ • fderiv ℝ (perpGrad Pr.H) 0 + fderiv ℝ U₁ 0 -
        (c₂ • fderiv ℝ (perpGrad Pr.H) 0 + fderiv ℝ U₂ 0)
        = (c₁ - c₂) • fderiv ℝ (perpGrad Pr.H) 0 + (fderiv ℝ U₁ 0 - fderiv ℝ U₂ 0) := by
      module
    rw [e1]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hHd (abs_nonneg _)).trans_eq (mul_one _)
    · refine (tower_field_aux_clm _).2.trans ?_
      have hent : ∀ i j : Fin 2, |(fderiv ℝ U₁ 0 - fderiv ℝ U₂ 0) (e j) i| ≤ dB := by
        intro i j
        rw [sub_apply, PiLp.sub_apply, tower_field_aux_fderiv_entry hU₁ i j,
          tower_field_aux_fderiv_entry hU₂ i j]
        by_cases hj : j = 0
        · simp only [hj, ite_true]; exact hdB i 1 0 (by omega)
        · simp only [hj, ite_false]; exact hdB i 0 1 (by omega)
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      linarith [hent 0 0, hent 0 1, hent 1 0, hent 1 1]

/-- A state whose components are bounded by `B` has norm at most `B`. -/
theorem tower_field_aux_normE (z : E F) (B : ℝ) (h1 : |z.1| ≤ B) (h2 : |z.2.1| ≤ B)
    (h3 : ∀ i, ‖(z.2.2 i).1‖ ≤ B ∧ ‖(z.2.2 i).2.1‖ ≤ B ∧ ‖(z.2.2 i).2.2‖ ≤ B) : ‖z‖ ≤ B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans h1
  rw [Prod.norm_def]
  refine max_le (by rw [Real.norm_eq_abs]; exact h1) ?_
  rw [Prod.norm_def]
  refine max_le (by rw [Real.norm_eq_abs]; exact h2) ?_
  rw [pi_norm_le_iff_of_nonneg hB]
  intro i
  rw [Prod.norm_def, Prod.norm_def]
  exact max_le (h3 i).1 (max_le (h3 i).2.1 (h3 i).2.2)

/-- Each component of a state is at most its norm. -/
private theorem tower_field_aux_comp (z : E F) (i : Fin (F.k + 1)) :
    |z.1| ≤ ‖z‖ ∧ |z.2.1| ≤ ‖z‖ ∧ ‖(z.2.2 i).1‖ ≤ ‖z‖ ∧ ‖(z.2.2 i).2.1‖ ≤ ‖z‖ ∧
        ‖(z.2.2 i).2.2‖ ≤ ‖z‖ := by
  have h2 : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
  have h22 : ‖z.2.2‖ ≤ ‖z‖ := (norm_snd_le z.2).trans h2
  have hi : ‖z.2.2 i‖ ≤ ‖z‖ := (norm_le_pi_norm z.2.2 i).trans h22
  refine ⟨?_, ?_, (norm_fst_le _).trans hi, ((norm_fst_le _).trans (norm_snd_le _)).trans hi,
    ((norm_snd_le _).trans (norm_snd_le _)).trans hi⟩
  · rw [← Real.norm_eq_abs]; exact norm_fst_le z
  · rw [← Real.norm_eq_abs]; exact (norm_fst_le z.2).trans h2

/-- The components of the tower field. -/
private theorem tower_field_aux_Gcomp (φ : SteeringLaw F) (t : ℝ) (f : ℝ → E F)
    (i : Fin (F.k + 1)) :
    (G F κ Pr φ t f).1 = Fψ F κ Pr φ f t ∧
    (G F κ Pr φ t f).2.1 = κ * F.base.A0 * Real.sin (ψOf F f t) ∧
    ((G F κ Pr φ t f).2.2 i).1 = Analysis.truncField (F.P (i.val + 1)).M (F.P (i.val + 1)).M
      (fun s x ↦ Fψ F κ Pr φ f s • perpGrad Pr.H x + (bg0 F κ Pr f (i.val + 1)).U s x) t
        (XtOf F f i t) ∧
    ((G F κ Pr φ t f).2.2 i).2.1 =
      (fderiv ℝ (fun x ↦ Fψ F κ Pr φ f t • perpGrad Pr.H x +
        (bg0 F κ Pr f (i.val + 1)).U t x) 0).comp (YOf F f i t) ∧
    ((G F κ Pr φ t f).2.2 i).2.2 = ((bg0 F κ Pr f (i.val + 1)).sigma κ •
      ampGen (aCoef (bg0 F κ Pr f (i.val + 1)) (XtOf F f i) t) (bCoef (XtOf F f i) t)).comp
        (YROf F f i t) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The jets and gradient of `Ufull` split into the stirrer and the background. -/
theorem tower_field_aux_Ufull (φ : SteeringLaw F) (f : ℝ → E F) (n : ℕ) (t : ℝ)
    (hU : ∀ q : Fin 2, ContDiff ℝ ∞ (fun x ↦ (bg0 F κ Pr f n).U t x q)) (Mo : ℕ) :
    (∀ (m : Fin 2) (p q : ℕ), p + q ≤ Mo →
      Analysis.truncJet Mo (Ufull F κ Pr φ f n t) m p q
        = Fψ F κ Pr φ f t * Analysis.mixedPartial p q (fun x ↦ perpGrad Pr.H x m) 0 +
          (bg0 F κ Pr f n).jU m p q t) ∧
    fderiv ℝ (Ufull F κ Pr φ f n t) 0 = Fψ F κ Pr φ f t • fderiv ℝ (perpGrad Pr.H) 0 +
      fderiv ℝ ((bg0 F κ Pr f n).U t) 0 := by
  have hUf : Ufull F κ Pr φ f n t = fun x ↦
      Fψ F κ Pr φ f t • perpGrad Pr.H x + (bg0 F κ Pr f n).U t x := rfl
  rw [hUf]
  exact tower_field_aux_Udec Pr hU (Fψ F κ Pr φ f t) Mo

/-- The transport and linear flow components of the field are continuous in time. -/
private theorem tower_field_aux_contRows (φ : SteeringLaw F) (f : ℝ → E F) (n Mo : ℕ)
    (I : Set ℝ) (hMo : 1 ≤ Mo)
    (hc1 : ContinuousOn (fun t ↦ Fψ F κ Pr φ f t) I)
    (hUs : ∀ t ∈ I, ∀ q : Fin 2, ContDiff ℝ ∞ (fun x ↦ (bg0 F κ Pr f n).U t x q))
    (hjUc : ∀ (q : Fin 2) (a b : ℕ), a + b ≤ Mo →
      ContinuousOn (fun t ↦ (bg0 F κ Pr f n).jU q a b t) I)
    {X : ℝ → Analysis.Poly Mo} (hXc : ContinuousOn X I) {Y : ℝ → (R2 →L[ℝ] R2)}
    (hYc : ContinuousOn Y I) :
    ContinuousOn (fun t ↦ Analysis.truncField Mo Mo (Ufull F κ Pr φ f n) t (X t)) I ∧
    ContinuousOn (fun t ↦ (fderiv ℝ (Ufull F κ Pr φ f n t) 0).comp (Y t)) I := by
  constructor
  · have hjc : ∀ (m : Fin 2) (p q : ℕ), p + q ≤ Mo →
        ContinuousOn (fun t ↦ Analysis.truncJet Mo (Ufull F κ Pr φ f n t) m p q) I := by
      intro m p q hpq
      have hc : ContinuousOn (fun t ↦
          Fψ F κ Pr φ f t * Analysis.mixedPartial p q (fun x ↦ perpGrad Pr.H x m) 0
          + (bg0 F κ Pr f n).jU m p q t) I :=
        (hc1.mul continuousOn_const).add (hjUc m p q hpq)
      exact hc.congr fun t ht ↦ (tower_field_aux_Ufull F κ Pr φ f n t (hUs t ht) Mo).1 m p q hpq
    have hT := truncField_continuousOn Mo Mo (Ufull F κ Pr φ f n) I hjc
    have hP : ContinuousOn (fun t ↦ (t, X t)) I := continuousOn_id.prodMk hXc
    have hmaps : MapsTo (fun t ↦ (t, X t)) I (I ×ˢ (univ : Set (Analysis.Poly Mo))) :=
      fun t ht ↦ ⟨ht, mem_univ _⟩
    have hcomp := hT.comp hP hmaps
    exact hcomp
  · have hDc : ContinuousOn (fun t ↦ fderiv ℝ ((bg0 F κ Pr f n).U t) 0) I := by
      apply tower_field_aux_clm_cont
      intro p j
      have hc : ContinuousOn (fun t ↦
          (bg0 F κ Pr f n).jU p (if j = 0 then 1 else 0) (if j = 0 then 0 else 1) t) I := by
        grind
      exact hc.congr fun t ht ↦ tower_field_aux_fderiv_entry (hUs t ht) p j
    have hVc : ContinuousOn (fun t ↦ fderiv ℝ (Ufull F κ Pr φ f n t) 0) I := by
      have hc : ContinuousOn (fun t ↦ Fψ F κ Pr φ f t • fderiv ℝ (perpGrad Pr.H) 0 +
          fderiv ℝ ((bg0 F κ Pr f n).U t) 0) I :=
        (hc1.smul continuousOn_const).add hDc
      exact hc.congr fun t ht ↦ (tower_field_aux_Ufull F κ Pr φ f n t (hUs t ht) 0).2
    exact hVc.clm_comp hYc

/-- The amplitude component of the field is continuous in time. -/
private theorem tower_field_aux_contAmp (f : ℝ → E F) (n Mo : ℕ) (I : Set ℝ) (hMo : 1 ≤ Mo)
    (hA : (bg0 F κ Pr f n).Aflat ≠ 0)
    (hjThc : ∀ (a b : ℕ), a + b ≤ Mo → ContinuousOn (fun t ↦ (bg0 F κ Pr f n).jTh a b t) I)
    {X : ℝ → Analysis.Poly Mo} (hXc : ContinuousOn X I)
    (hX0 : ∀ t ∈ I, Analysis.Poly.linVec (X t) ≠ 0)
    {Y : ℝ → (R2 →L[ℝ] R2)} (hYc : ContinuousOn Y I) :
    ContinuousOn (fun t ↦
      ((bg0 F κ Pr f n).sigma κ • ampGen (aCoef (bg0 F κ Pr f n) X t) (bCoef X t)).comp (Y t))
      I := by
  have hξc' : ContinuousOn (fun t ↦ Analysis.Poly.linVec (X t)) I :=
    (reg_uFrPres_pkg_aux_linVec_cont _).comp_continuousOn hXc
  have hGc : ContinuousOn (fun t ↦ (bg0 F κ Pr f n).G t) I := by
    change ContinuousOn (fun t ↦
        (bg0 F κ Pr f n).jTh 1 0 t • e 0 + (bg0 F κ Pr f n).jTh 0 1 t • e 1) I
    have c0 : ContinuousOn (fun _ : ℝ ↦ e 0) I := continuousOn_const
    have c1 : ContinuousOn (fun _ : ℝ ↦ e 1) I := continuousOn_const
    exact ((hjThc 1 0 (by omega)).smul c0).add ((hjThc 0 1 (by omega)).smul c1)
  have hac : ContinuousOn (fun t ↦ aCoef (bg0 F κ Pr f n) X t) I := by
    change ContinuousOn (fun t ↦
        aFun (bg0 F κ Pr f n).Aflat (Analysis.Poly.linVec (X t)) ((bg0 F κ Pr f n).G t)) I
    have h1 := aFun_continuousOn (bg0 F κ Pr f n).Aflat hA
    have h2 : ContinuousOn (fun t ↦ (Analysis.Poly.linVec (X t), (bg0 F κ Pr f n).G t)) I :=
      hξc'.prodMk hGc
    have hmaps : MapsTo (fun t ↦ (Analysis.Poly.linVec (X t), (bg0 F κ Pr f n).G t)) I
        {p : R2 × R2 | p.1 ≠ 0} :=
      fun t ht ↦ hX0 t ht
    have hcomp := h1.comp h2 hmaps
    exact hcomp
  have hbc' := (EuclideanSpace.proj (0 : Fin 2)).continuous.comp_continuousOn hξc'
  have hbc : ContinuousOn (fun t ↦ bCoef X t) I := hbc'
  have hpair : ContinuousOn (fun t ↦ (aCoef (bg0 F κ Pr f n) X t, bCoef X t)) I := hac.prodMk hbc
  have hAc' := ampGen_continuous.comp_continuousOn hpair
  have hAc : ContinuousOn (fun t ↦ ampGen (aCoef (bg0 F κ Pr f n) X t) (bCoef X t)) I := hAc'
  have hsm := hAc.const_smul ((bg0 F κ Pr f n).sigma κ)
  have hfin := hsm.clm_comp hYc
  exact hfin

/-- The tower field is a Volterra field. For a frame passing `FrameOK` there is a radius `RJ`
bounding the site gradients along admissible paths, and for every `Lφ`, `Mφ` there are `L`, `M` such
that for every steering law satisfying `LawReg` the field `G` is a Volterra field with constants `L`
and `M` on the region. -/
theorem tower_field (T R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ)
    (hF : FrameOK F κ T R γ c r₀) :
    ∃ RJ : ℝ, 0 ≤ RJ ∧
      (∀ (t₀ T' : ℝ) (h Z : ℝ → E F), 0 ≤ t₀ → t₀ ≤ T' → T' ≤ T →
        ContinuousOn h (Icc 0 t₀) → (∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀) →
        HistOK F κ Pr h t₀ R →
        Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) Z →
        ∀ t ∈ Icc t₀ T', siteGrads F κ Pr Z t ∈ closedBall (0 : Fin (F.k + 1) → (R2 →L[ℝ] R2)) RJ) ∧
      ∀ (Lφ Mφ : ℝ), ∃ L M : ℝ, 0 ≤ L ∧ 0 ≤ M ∧ ∀ (φ : SteeringLaw F),
        LawReg F φ T R γ c r₀ RJ Lφ Mφ →
        ∀ (t₀ T' : ℝ) (h : ℝ → E F), 0 ≤ t₀ → t₀ ≤ T' → T' ≤ T →
        ContinuousOn h (Icc 0 t₀) → (∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀) →
        HistOK F κ Pr h t₀ R →
        Kit.IsVolterraField (G F κ Pr φ) 0 t₀ T' h (Region F R γ c r₀) L M := by
  obtain ⟨Rb, hRb0, hreg⟩ := tower_layers_reg F κ Pr T R γ c r₀ hF
  obtain ⟨Λ, _, hlipL⟩ := tower_layers_lip F κ Pr T R γ c r₀ hF
  refine ⟨Rb, hRb0, ?_, ?_⟩
  · intro t₀ T' h Z ht₀ hT' hT hh hhR hH hZ t ht
    obtain ⟨-, -, hsg, -⟩ := hreg t₀ T' h Z ht₀ hT' hT hh hhR hH hZ
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hRb0]
    exact fun i ↦ hsg i t ht
  intro Lφ Mφ
  have htf := fun i : Fin (F.k + 1) ↦ truncField_sub_le (F.P (i.val + 1)).M (F.P (i.val + 1)).M
  choose Ctf _ hCtf using htf
  obtain ⟨La, _, hLa⟩ := aFun_lipschitz c (2 * |R| + 2 * |Rb|) hF.c_pos
  have hT10 : 0 ≤ |Lφ| * (1 + |Λ|) := by positivity
  have hT20 : 0 ≤ |κ| * |F.base.A0| := by positivity
  have hT30 : 0 ≤ (∑ i, |Ctf i|) * ((|Mφ| + |Rb|) + |R| * (|Lφ| * (1 + |Λ|) + |Λ|)) := by positivity
  have hT40 : 0 ≤ (|Mφ| + 4 * |Rb|) + (|Lφ| * (1 + |Λ|) + 4 * |Λ|) * |γ| := by positivity
  have hT50 : 0 ≤ Real.sqrt (|κ| * |R|) *
      ((|La| + 2 * |R|) + (|La| * (2 + 2 * |Λ|) + 2) * |R|) := by positivity
  have hS10 : 0 ≤ |Mφ| := by positivity
  have hS30 : 0 ≤ (∑ i, |Ctf i|) * (|Mφ| + |Rb|) * |R| := by positivity
  have hS40 : 0 ≤ (|Mφ| + 4 * |Rb|) * |γ| := by positivity
  have hS50 : 0 ≤ Real.sqrt (|κ| * |R|) * (|La| + 2 * |R|) * |R| := by positivity
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = (|Lφ| * (1 + |Λ|)) + (|κ| * |F.base.A0|) +
      ((∑ i, |Ctf i|) * ((|Mφ| + |Rb|) + |R| * (|Lφ| * (1 + |Λ|) + |Λ|))) +
      ((|Mφ| + 4 * |Rb|) + (|Lφ| * (1 + |Λ|) + 4 * |Λ|) * |γ|) +
      (Real.sqrt (|κ| * |R|) * ((|La| + 2 * |R|) + (|La| * (2 + 2 * |Λ|) + 2) * |R|)) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = |Mφ| + (|κ| * |F.base.A0|) +
      ((∑ i, |Ctf i|) * (|Mφ| + |Rb|) * |R|) + ((|Mφ| + 4 * |Rb|) * |γ|) +
      (Real.sqrt (|κ| * |R|) * (|La| + 2 * |R|) * |R|) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  refine ⟨L, M, hL0, hM0, ?_⟩
  intro φ hφ t₀ T' h ht₀ hT' hT hh hhR hH
  have hCsum : ∀ i, Ctf i ≤ ∑ j, |Ctf j| := fun i ↦
    (le_abs_self (Ctf i)).trans
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (Ctf j)) (Finset.mem_univ i))
  have hCsum0 : 0 ≤ ∑ j, |Ctf j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg (Ctf j)
  have key : ∀ f : ℝ → E F, Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) f → ∀ t ∈ Icc t₀ T',
      |Fψ F κ Pr φ f t| ≤ |Mφ| ∧ siteGrads F κ Pr f t ∈
          closedBall (0 : Fin (F.k + 1) → (R2 →L[ℝ] R2)) Rb ∧
      ∀ i : Fin (F.k + 1),
        (∀ q : Fin 2, ContDiff ℝ ∞ (fun x ↦ (bg0 F κ Pr f (i.val + 1)).U t x q)) ∧
        (∀ (q : Fin 2) (a b : ℕ), a + b ≤ (F.P (i.val + 1)).M →
          |Analysis.mixedPartial a b (fun x ↦ (bg0 F κ Pr f (i.val + 1)).U t x q) 0| ≤ |Rb|) ∧
        ‖XtOf F f i t‖ ≤ |R| ∧ ‖YOf F f i t‖ ≤ |γ| ∧ ‖YROf F f i t‖ ≤ |R| ∧
        |aCoef (bg0 F κ Pr f (i.val + 1)) (XtOf F f i) t| ≤ |La| ∧
            |bCoef (XtOf F f i) t| ≤ 2 * |R| ∧
        |(bg0 F κ Pr f (i.val + 1)).sigma κ| ≤ Real.sqrt (|κ| * |R|) ∧
        (bg0 F κ Pr f (i.val + 1)).Aflat = (bg0 F κ Pr h (i.val + 1)).Aflat ∧
        c ≤ ‖Analysis.Poly.linVec (XtOf F f i t)‖ ∧
            ‖Analysis.Poly.linVec (XtOf F f i t)‖ ≤ 2 * |R| ∧
        ‖(bg0 F κ Pr f (i.val + 1)).G t‖ ≤ 2 * |Rb| ∧ 1 ≤ (bg0 F κ Pr f (i.val + 1)).Aflat := by
    intro f hf t ht
    obtain ⟨-, hjets, hsg, hsm, hAf, -⟩ := hreg t₀ T' h f ht₀ hT' hT hh hhR hH hf
    have htT : t ∈ Icc 0 T := ⟨ht₀.trans ht.1, ht.2.trans hT⟩
    have hmem : f t ∈ Region F R γ c r₀ := hf.mem t ht
    have hJ : siteGrads F κ Pr f t ∈ closedBall (0 : Fin (F.k + 1) → (R2 →L[ℝ] R2)) Rb := by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hRb0]; exact fun i ↦ hsg i t ht
    refine ⟨(hφ.bound t htT (f t) hmem _ hJ).trans (le_abs_self _), hJ, fun i ↦ ?_⟩
    have hn : i.val + 1 ≤ F.k + 1 := by omega
    have htn : t ∈ Icc (F.tIn (i.val + 1)) T' := ⟨(hH.tIn_le _ hn).trans ht.1, ht.2⟩
    obtain ⟨-, hUs, -⟩ := hsm i t htn
    have hjb : ∀ (q : Fin 2) (a b : ℕ), a + b ≤ (F.P (i.val + 1)).M →
        |Analysis.mixedPartial a b (fun x ↦ (bg0 F κ Pr f (i.val + 1)).U t x q) 0| ≤ |Rb| :=
      fun q a b hab ↦ (((hjets i a b hab).2.2.2 t htn).2.1 q).trans (le_abs_self _)
    obtain ⟨hX, -, hYn, -, -, hYRn, -, -, hξc, -, -⟩ := hmem.2.2 i
    have hAeq := hAf i
    obtain ⟨hA1, hAR⟩ := hH.Aflat (i.val + 1) (by omega) hn
    have hA1f : 1 ≤ (bg0 F κ Pr f (i.val + 1)).Aflat := by rw [hAeq]; exact hA1
    have hX' : ‖XtOf F f i t‖ ≤ |R| := hX.trans (le_abs_self R)
    have hξR : ‖Analysis.Poly.linVec (XtOf F f i t)‖ ≤ 2 * |R| :=
      (linVec_sub_le _ (XtOf F f i t)).2.trans (by linarith only [hX'])
    have hjTh : ∀ a b : ℕ, a + b = 1 → |(bg0 F κ Pr f (i.val + 1)).jTh a b t| ≤ Rb :=
      fun a b hab ↦
        ((hjets i a b (by have := reg_solOp_size_aux_M (F.P (i.val + 1)); omega)).2.2.2 t htn).1
    have hGn : ‖(bg0 F κ Pr f (i.val + 1)).G t‖ ≤ 2 * |Rb| := by
      change ‖(bg0 F κ Pr f (i.val + 1)).jTh 1 0 t • e 0 +
          (bg0 F κ Pr f (i.val + 1)).jTh 0 1 t • e 1‖ ≤ _
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have he : ∀ j : Fin 2, ‖e j‖ = 1 := fun j ↦ by simp [e]
      rw [he, he, mul_one, mul_one]
      linarith only [hjTh 1 0 rfl, hjTh 0 1 rfl, le_abs_self Rb]
    have hbig : 2 * |R| ≤ 2 * |R| + 2 * |Rb| := by linarith only [abs_nonneg Rb]
    have hbig' : 2 * |Rb| ≤ 2 * |R| + 2 * |Rb| := by linarith only [abs_nonneg R]
    obtain ⟨haL, -⟩ := hLa _ hA1f (Analysis.Poly.linVec (XtOf F f i t))
        (Analysis.Poly.linVec (XtOf F f i t))
      ((bg0 F κ Pr f (i.val + 1)).G t) ((bg0 F κ Pr f (i.val + 1)).G t)
      hξc (hξR.trans hbig) hξc (hξR.trans hbig) (hGn.trans hbig') (hGn.trans hbig')
    have hb : |bCoef (XtOf F f i) t| ≤ 2 * |R| :=
      (coord_sub_le (Analysis.Poly.linVec (XtOf F f i t))
        (Analysis.Poly.linVec (XtOf F f i t)) 0).2.trans hξR
    have hσ : |(bg0 F κ Pr f (i.val + 1)).sigma κ| ≤ Real.sqrt (|κ| * |R|) := by
      unfold Background.sigma
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      apply Real.sqrt_le_sqrt
      have h1 : κ * (bg0 F κ Pr f (i.val + 1)).Aflat ≤ |κ| * (bg0 F κ Pr f (i.val + 1)).Aflat :=
        mul_le_mul_of_nonneg_right (le_abs_self κ) (by linarith only [hA1f])
      have h2 : |κ| * (bg0 F κ Pr f (i.val + 1)).Aflat ≤ |κ| * |R| :=
        mul_le_mul_of_nonneg_left (by rw [hAeq]; exact hAR.trans (le_abs_self R)) (abs_nonneg κ)
      linarith only [h1, h2]
    exact ⟨hUs, hjb, hX', hYn.trans (le_abs_self γ), hYRn.trans (le_abs_self R),
      haL.trans (le_abs_self La), hb, hσ, hAeq, hξc, hξR, hGn, hA1f⟩
  refine ⟨?_, ?_, ?_⟩
  · intro f g hf hg t ht C hC
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC t₀ ⟨le_rfl, ht.1⟩)
    have htT : t ∈ Icc 0 T := ⟨ht₀.trans ht.1, ht.2.trans hT⟩
    obtain ⟨hF1f, hJf, hrowf⟩ := key f hf t ht
    obtain ⟨hF1g, hJg, hrowg⟩ := key g hg t ht
    obtain ⟨hDC, hsgd⟩ := hlipL t₀ T' h f g ht₀ hT' hT hh hhR hH hf hg t ht C hC
    have hfg : ‖f t - g t‖ ≤ C := hC t ⟨ht.1, le_rfl⟩
    have hJd : ‖siteGrads F κ Pr f t - siteGrads F κ Pr g t‖ ≤ |Λ| * C := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      rw [Pi.sub_apply]
      exact (hsgd i).trans (mul_le_mul_of_nonneg_right (le_abs_self Λ) hC0)
    have hdψ : |Fψ F κ Pr φ f t - Fψ F κ Pr φ g t| ≤ (|Lφ| * (1 + |Λ|)) * C := by
      have h1 := hφ.lip t htT (f t) (hf.mem t ht) (g t) (hg.mem t ht) _ hJf _ hJg
      calc |Fψ F κ Pr φ f t - Fψ F κ Pr φ g t|
          ≤ Lφ * (‖f t - g t‖ + ‖siteGrads F κ Pr f t - siteGrads F κ Pr g t‖) := h1
        _ ≤ |Lφ| * (‖f t - g t‖ + ‖siteGrads F κ Pr f t - siteGrads F κ Pr g t‖) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |Lφ| * (C + |Λ| * C) := mul_le_mul_of_nonneg_left (add_le_add hfg hJd) (abs_nonneg _)
        _ = (|Lφ| * (1 + |Λ|)) * C := by ring
    have hsplit : L * C = (|Lφ| * (1 + |Λ|)) * C + (|κ| * |F.base.A0|) * C +
        ((∑ i, |Ctf i|) * ((|Mφ| + |Rb|) + |R| * (|Lφ| * (1 + |Λ|) + |Λ|))) * C +
        ((|Mφ| + 4 * |Rb|) + (|Lφ| * (1 + |Λ|) + 4 * |Λ|) * |γ|) * C +
        (Real.sqrt (|κ| * |R|) * ((|La| + 2 * |R|) + (|La| * (2 + 2 * |Λ|) + 2) * |R|)) * C := by
      rw [hL]; ring
    have p1 := mul_nonneg hT10 hC0
    have p2 := mul_nonneg hT20 hC0
    have p3 := mul_nonneg hT30 hC0
    have p4 := mul_nonneg hT40 hC0
    have p5 := mul_nonneg hT50 hC0
    apply tower_field_aux_normE
    · rw [Prod.fst_sub, (tower_field_aux_Gcomp F κ Pr φ t f ⟨0, Nat.succ_pos _⟩).1,
        (tower_field_aux_Gcomp F κ Pr φ t g ⟨0, Nat.succ_pos _⟩).1, hsplit]
      linarith only [hdψ, p2, p3, p4, p5]
    · rw [Prod.snd_sub, Prod.fst_sub, (tower_field_aux_Gcomp F κ Pr φ t f ⟨0, Nat.succ_pos _⟩).2.1,
        (tower_field_aux_Gcomp F κ Pr φ t g ⟨0, Nat.succ_pos _⟩).2.1, hsplit]
      obtain ⟨hψd, -⟩ := tower_field_aux_comp F (f t - g t) ⟨0, Nat.succ_pos _⟩
      have h1 : |Real.sin (ψOf F f t) - Real.sin (ψOf F g t)| ≤ C :=
        (Real.abs_sin_sub_sin_le _ _).trans (hψd.trans hfg)
      rw [← mul_sub, abs_mul, abs_mul]
      have h2 : |κ| * |F.base.A0| * |Real.sin (ψOf F f t) - Real.sin (ψOf F g t)| ≤
          (|κ| * |F.base.A0|) * C :=
        mul_le_mul_of_nonneg_left h1 hT20
      linarith only [h2, p1, p3, p4, p5]
    · intro i
      obtain ⟨hUf, hjf, _, _, _, haf, hbf, hσf, hAf, hξcf, hξRf, hGf, hA1f⟩ := hrowf i
      obtain ⟨hUg, hjg, hXg, hYg, hYRg, _, _, _, hAg, hξcg, hξRg, hGg, _⟩ := hrowg i
      obtain ⟨-, -, hXd, hYd, hYRd⟩ := tower_field_aux_comp F (f t - g t) i
      have hM1 : 1 ≤ (F.P (i.val + 1)).M := reg_solOp_size_aux_M _
      have hn : i.val + 1 ≤ F.k + 1 := by omega
      have htn : t ∈ Icc (F.tIn (i.val + 1)) t := ⟨(hH.tIn_le _ hn).trans ht.1, le_rfl⟩
      have hDCi := hDC i
      obtain ⟨_, -, eG3f, eG4f, eG5f⟩ := tower_field_aux_Gcomp F κ Pr φ t f i
      obtain ⟨_, -, eG3g, eG4g, eG5g⟩ := tower_field_aux_Gcomp F κ Pr φ t g i
      have hdB : ∀ (q : Fin 2) (a b : ℕ), a + b ≤ (F.P (i.val + 1)).M →
          |Analysis.mixedPartial a b (fun x ↦ (bg0 F κ Pr f (i.val + 1)).U t x q) 0
            - Analysis.mixedPartial a b (fun x ↦ (bg0 F κ Pr g (i.val + 1)).U t x q) 0| ≤ |Λ| * C :=
        fun q a b hab ↦ (hDCi.jU t htn q a b hab).trans
              (mul_le_mul_of_nonneg_right (le_abs_self Λ) hC0)
      obtain ⟨-, hJf', -, hDf, -⟩ := tower_field_aux_U Pr hUf (Fψ F κ Pr φ f t) |Rb| _ hjf hM1
      obtain ⟨-, hJg', -, _, -⟩ := tower_field_aux_U Pr hUg (Fψ F κ Pr φ g t) |Rb| _ hjg hM1
      obtain ⟨hdJ, hdD⟩ := tower_field_aux_Udiff Pr hUf hUg (Fψ F κ Pr φ f t) (Fψ F κ Pr φ g t)
          (|Λ| * C) _ hdB hM1
      have hXd' : ‖XtOf F f i t - XtOf F g i t‖ ≤ C := hXd.trans hfg
      have hYd' : ‖YOf F f i t - YOf F g i t‖ ≤ C := hYd.trans hfg
      have hYRd' : ‖YROf F f i t - YROf F g i t‖ ≤ C := hYRd.trans hfg
      rw [Prod.snd_sub, Prod.snd_sub, Pi.sub_apply]
      refine ⟨?_, ?_, ?_⟩
      · rw [Prod.fst_sub, eG3f, eG3g, hsplit]
        have hJ1 : ∀ (m : Fin 2) (p q : ℕ), p + q ≤ (F.P (i.val + 1)).M →
            |Analysis.truncJet (F.P (i.val + 1)).M
              (fun x ↦ Fψ F κ Pr φ f t • perpGrad Pr.H x + (bg0 F κ Pr f (i.val + 1)).U t x) m p
                q| ≤ |Mφ| + |Rb| :=
          fun m p q hpq ↦ (hJf' m p q hpq).trans (by linarith only [hF1f])
        have hJ2 : ∀ (m : Fin 2) (p q : ℕ), p + q ≤ (F.P (i.val + 1)).M →
            |Analysis.truncJet (F.P (i.val + 1)).M
              (fun x ↦ Fψ F κ Pr φ g t • perpGrad Pr.H x + (bg0 F κ Pr g (i.val + 1)).U t x) m p
                q| ≤ |Mφ| + |Rb| :=
          fun m p q hpq ↦ (hJg' m p q hpq).trans (by linarith only [hF1g])
        have hJ12 : ∀ (m : Fin 2) (p q : ℕ), p + q ≤ (F.P (i.val + 1)).M →
            |Analysis.truncJet (F.P (i.val + 1)).M
                (fun x ↦ Fψ F κ Pr φ f t • perpGrad Pr.H x + (bg0 F κ Pr f (i.val + 1)).U t x) m p q
              - Analysis.truncJet (F.P (i.val + 1)).M
                (fun x ↦ Fψ F κ Pr φ g t • perpGrad Pr.H x +
                  (bg0 F κ Pr g (i.val + 1)).U t x) m p q|
              ≤ ((|Lφ| * (1 + |Λ|)) + |Λ|) * C := by
          intro m p q hpq
          have h := hdJ m p q hpq
          have e : ((|Lφ| * (1 + |Λ|)) + |Λ|) * C = (|Lφ| * (1 + |Λ|)) * C + |Λ| * C := by ring
          rw [e]; linarith only [h, hdψ]
        have h1 :=
          (hCtf i (fun s x ↦ Fψ F κ Pr φ f s • perpGrad Pr.H x + (bg0 F κ Pr f (i.val + 1)).U s x)
          (fun s x ↦ Fψ F κ Pr φ g s • perpGrad Pr.H x + (bg0 F κ Pr g (i.val + 1)).U s x)
            t (XtOf F f i t)
          (XtOf F g i t) (|Mφ| + |Rb|) (((|Lφ| * (1 + |Λ|)) + |Λ|) * C) hJ1 hJ2 hJ12).1
        refine h1.trans ?_
        have h2 : Ctf i * ((|Mφ| + |Rb|) * ‖XtOf F f i t - XtOf F g i t‖ +
            ‖XtOf F g i t‖ * (((|Lφ| * (1 + |Λ|)) + |Λ|) * C))
            ≤ (∑ j, |Ctf j|) * ((|Mφ| + |Rb|) * C + |R| * (((|Lφ| * (1 + |Λ|)) + |Λ|) * C)) :=
          mul_le_mul (hCsum i) (add_le_add (mul_le_mul_of_nonneg_left hXd' (by positivity))
            (mul_le_mul_of_nonneg_right hXg (mul_nonneg (by positivity) hC0)))
            (add_nonneg (by positivity)
              (mul_nonneg (norm_nonneg _) (mul_nonneg (by positivity) hC0))) hCsum0
        have h3 : (∑ j, |Ctf j|) * ((|Mφ| + |Rb|) * C + |R| * (((|Lφ| * (1 + |Λ|)) + |Λ|) * C)) =
            ((∑ i, |Ctf i|) * ((|Mφ| + |Rb|) + |R| * (|Lφ| * (1 + |Λ|) + |Λ|))) * C := by
          linarith
        linarith only [h2, h3, p1, p2, p4, p5]
      · rw [Prod.snd_sub, Prod.fst_sub, eG4f, eG4g, hsplit]
        have h1 :
            ‖(fderiv ℝ (fun x ↦ Fψ F κ Pr φ f t • perpGrad Pr.H x +
              (bg0 F κ Pr f (i.val + 1)).U t x) 0).comp (YOf F f i t)
              - (fderiv ℝ (fun x ↦ Fψ F κ Pr φ g t • perpGrad Pr.H x +
                (bg0 F κ Pr g (i.val + 1)).U t x) 0).comp (YOf F g i t)‖
            ≤ ‖fderiv ℝ (fun x ↦ Fψ F κ Pr φ f t • perpGrad Pr.H x +
              (bg0 F κ Pr f (i.val + 1)).U t x) 0‖
                * ‖YOf F f i t - YOf F g i t‖
              + ‖fderiv ℝ (fun x ↦ Fψ F κ Pr φ f t • perpGrad Pr.H x +
                (bg0 F κ Pr f (i.val + 1)).U t x) 0
                  - fderiv ℝ (fun x ↦ Fψ F κ Pr φ g t • perpGrad Pr.H x +
                    (bg0 F κ Pr g (i.val + 1)).U t x) 0‖
                * ‖YOf F g i t‖ :=
          comp_sub_comp_le _ _ _ _
        have hDf' : ‖fderiv ℝ (fun x ↦
            Fψ F κ Pr φ f t • perpGrad Pr.H x + (bg0 F κ Pr f (i.val + 1)).U t x) 0‖
            ≤ |Mφ| + 4 * |Rb| := hDf.trans (by linarith only [hF1f])
        have hdD' : ‖fderiv ℝ (fun x ↦
            Fψ F κ Pr φ f t • perpGrad Pr.H x + (bg0 F κ Pr f (i.val + 1)).U t x) 0
              - fderiv ℝ (fun x ↦ Fψ F κ Pr φ g t • perpGrad Pr.H x +
                (bg0 F κ Pr g (i.val + 1)).U t x) 0‖
            ≤ ((|Lφ| * (1 + |Λ|)) + 4 * |Λ|) * C := by linarith
        have h2 := add_le_add (mul_le_mul hDf' hYd' (norm_nonneg _) (by positivity))
            (mul_le_mul hdD' hYg (norm_nonneg _) (mul_nonneg (by positivity) hC0))
        have h3 : (|Mφ| + 4 * |Rb|) * C + ((|Lφ| * (1 + |Λ|)) + 4 * |Λ|) * C * |γ| =
            ((|Mφ| + 4 * |Rb|) + (|Lφ| * (1 + |Λ|) + 4 * |Λ|) * |γ|) * C := by ring
        exact (h1.trans h2).trans (by linarith only [h3, p1, p2, p3, p5])
      · rw [Prod.snd_sub, Prod.snd_sub, eG5f, eG5g, hsplit]
        have hσeq : (bg0 F κ Pr g (i.val + 1)).sigma κ = (bg0 F κ Pr f (i.val + 1)).sigma κ := by
          unfold Background.sigma; rw [hAf, hAg]
        rw [hσeq]
        have e2 : ((bg0 F κ Pr f (i.val + 1)).sigma κ •
              ampGen (aCoef (bg0 F κ Pr f (i.val + 1)) (XtOf F f i) t)
                (bCoef (XtOf F f i) t)).comp (YROf F f i t)
            - ((bg0 F κ Pr f (i.val + 1)).sigma κ •
              ampGen (aCoef (bg0 F κ Pr g (i.val + 1)) (XtOf F g i) t)
                (bCoef (XtOf F g i) t)).comp (YROf F g i t)
            = (bg0 F κ Pr f (i.val + 1)).sigma κ •
              ((ampGen (aCoef (bg0 F κ Pr f (i.val + 1)) (XtOf F f i) t)
                (bCoef (XtOf F f i) t)).comp (YROf F f i t)
                - (ampGen (aCoef (bg0 F κ Pr g (i.val + 1)) (XtOf F g i) t)
                  (bCoef (XtOf F g i) t)).comp (YROf F g i t)) := by
          simp only [ContinuousLinearMap.smul_comp, smul_sub]
        rw [e2, norm_smul, Real.norm_eq_abs]
        have h1 :
            ‖(ampGen (aCoef (bg0 F κ Pr f (i.val + 1)) (XtOf F f i) t) (bCoef (XtOf F f i) t)).comp
            (YROf F f i t)
              - (ampGen (aCoef (bg0 F κ Pr g (i.val + 1)) (XtOf F g i) t)
                (bCoef (XtOf F g i) t)).comp (YROf F g i t)‖
            ≤ ‖ampGen (aCoef (bg0 F κ Pr f (i.val + 1)) (XtOf F f i) t) (bCoef (XtOf F f i) t)‖
                * ‖YROf F f i t - YROf F g i t‖
              + ‖ampGen (aCoef (bg0 F κ Pr f (i.val + 1)) (XtOf F f i) t) (bCoef (XtOf F f i) t)
                - ampGen (aCoef (bg0 F κ Pr g (i.val + 1)) (XtOf F g i) t) (bCoef (XtOf F g i) t)‖ *
                  ‖YROf F g i t‖ :=
          comp_sub_comp_le _ _ _ _
        obtain ⟨hAd, hAn⟩ := ampGen_sub_opNorm_le (aCoef (bg0 F κ Pr f (i.val + 1)) (XtOf F f i) t)
            (bCoef (XtOf F f i) t)
          (aCoef (bg0 F κ Pr g (i.val + 1)) (XtOf F g i) t) (bCoef (XtOf F g i) t)
        have hξd : ‖Analysis.Poly.linVec (XtOf F f i t) -
            Analysis.Poly.linVec (XtOf F g i t)‖ ≤ 2 * C :=
          (linVec_sub_le _ _).1.trans (by linarith only [hXd'])
        have hGd : ‖(bg0 F κ Pr f (i.val + 1)).G t - (bg0 F κ Pr g (i.val + 1)).G t‖ ≤
            2 * (|Λ| * C) := by
          change ‖((bg0 F κ Pr f (i.val + 1)).jTh 1 0 t • e 0 +
              (bg0 F κ Pr f (i.val + 1)).jTh 0 1 t • e 1)
            - ((bg0 F κ Pr g (i.val + 1)).jTh 1 0 t • e 0 +
              (bg0 F κ Pr g (i.val + 1)).jTh 0 1 t • e 1)‖ ≤ _
          have e1 : ((bg0 F κ Pr f (i.val + 1)).jTh 1 0 t • e 0 +
              (bg0 F κ Pr f (i.val + 1)).jTh 0 1 t • e 1)
              - ((bg0 F κ Pr g (i.val + 1)).jTh 1 0 t • e 0 +
                (bg0 F κ Pr g (i.val + 1)).jTh 0 1 t • e 1)
              = ((bg0 F κ Pr f (i.val + 1)).jTh 1 0 t - (bg0 F κ Pr g (i.val + 1)).jTh 1 0 t) • e 0
                + ((bg0 F κ Pr f (i.val + 1)).jTh 0 1 t - (bg0 F κ Pr g (i.val + 1)).jTh 0 1 t) •
                  e 1 := by
            module
          rw [e1]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          have he : ∀ j : Fin 2, ‖e j‖ = 1 := fun j ↦ by simp [e]
          rw [he, he, mul_one, mul_one]
          have h10 :=
            (hDCi.jTh t htn 1 0 (by omega)).trans (mul_le_mul_of_nonneg_right (le_abs_self Λ) hC0)
          have h01 :=
            (hDCi.jTh t htn 0 1 (by omega)).trans (mul_le_mul_of_nonneg_right (le_abs_self Λ) hC0)
          linarith only [h10, h01]
        have hbig : 2 * |R| ≤ 2 * |R| + 2 * |Rb| := by linarith only [abs_nonneg Rb]
        have hbig' : 2 * |Rb| ≤ 2 * |R| + 2 * |Rb| := by linarith only [abs_nonneg R]
        obtain ⟨-, haLip⟩ := hLa _ hA1f (Analysis.Poly.linVec (XtOf F f i t))
            (Analysis.Poly.linVec (XtOf F g i t))
          ((bg0 F κ Pr f (i.val + 1)).G t) ((bg0 F κ Pr g (i.val + 1)).G t)
          hξcf (hξRf.trans hbig) hξcg (hξRg.trans hbig) (hGf.trans hbig') (hGg.trans hbig')
        have had : |aCoef (bg0 F κ Pr f (i.val + 1)) (XtOf F f i) t -
            aCoef (bg0 F κ Pr g (i.val + 1)) (XtOf F g i) t|
            ≤ |La| * (2 * C + 2 * (|Λ| * C)) := by
          change |aFun (bg0 F κ Pr f (i.val + 1)).Aflat (Analysis.Poly.linVec (XtOf F f i t))
              ((bg0 F κ Pr f (i.val + 1)).G t)
            - aFun (bg0 F κ Pr g (i.val + 1)).Aflat (Analysis.Poly.linVec (XtOf F g i t))
              ((bg0 F κ Pr g (i.val + 1)).G t)| ≤ _
          rw [hAg, ← hAf]
          exact haLip.trans (mul_le_mul (le_abs_self La) (add_le_add hξd hGd)
              (by positivity) (abs_nonneg _))
        have hbd : |bCoef (XtOf F f i) t - bCoef (XtOf F g i) t| ≤ 2 * C :=
          (coord_sub_le (Analysis.Poly.linVec (XtOf F f i t))
            (Analysis.Poly.linVec (XtOf F g i t)) 0).1.trans hξd
        have h2 :=
          add_le_add (mul_le_mul (hAn.trans (add_le_add haf hbf)) hYRd'
              (norm_nonneg _) (by positivity))
            (mul_le_mul (hAd.trans (add_le_add had hbd)) hYRg (norm_nonneg _)
              (add_nonneg (mul_nonneg (abs_nonneg _)
                (by have hΛC := mul_nonneg (abs_nonneg Λ) hC0; linarith only [hΛC, hC0]))
                  (by linarith only [hC0])))
        have h3 := mul_le_mul hσf (h1.trans h2) (norm_nonneg _) (Real.sqrt_nonneg _)
        have h4 : Real.sqrt (|κ| * |R|) *
            ((|La| + 2 * |R|) * C + (|La| * (2 * C + 2 * (|Λ| * C)) + 2 * C) * |R|)
            = (Real.sqrt (|κ| * |R|) * ((|La| + 2 * |R|) + (|La| * (2 + 2 * |Λ|) + 2) * |R|)) *
              C := by ring
        linarith only [h3, h4, p1, p2, p3, p4]
  · intro f hf t ht
    obtain ⟨hF1f, _, hrowf⟩ := key f hf t ht
    apply tower_field_aux_normE
    · rw [(tower_field_aux_Gcomp F κ Pr φ t f ⟨0, Nat.succ_pos _⟩).1]
      linarith only [hF1f, hM, hT20, hS30, hS40, hS50]
    · rw [(tower_field_aux_Gcomp F κ Pr φ t f ⟨0, Nat.succ_pos _⟩).2.1, abs_mul, abs_mul]
      have h1 : |κ| * |F.base.A0| * |Real.sin (ψOf F f t)| ≤ |κ| * |F.base.A0| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hT20
      linarith only [h1, hM, hS10, hS30, hS40, hS50]
    · intro i
      obtain ⟨hUf, hjf, hXf, hYf, hYRf, haf, hbf, hσf, _, _, _, _, _⟩ := hrowf i
      obtain ⟨-, -, eG3f, eG4f, eG5f⟩ := tower_field_aux_Gcomp F κ Pr φ t f i
      have hM1 : 1 ≤ (F.P (i.val + 1)).M := reg_solOp_size_aux_M _
      obtain ⟨-, hJf', -, hDf, -⟩ := tower_field_aux_U Pr hUf (Fψ F κ Pr φ f t) |Rb| _ hjf hM1
      have hJ1 : ∀ (m : Fin 2) (p q : ℕ), p + q ≤ (F.P (i.val + 1)).M →
          |Analysis.truncJet (F.P (i.val + 1)).M
            (fun x ↦ Fψ F κ Pr φ f t • perpGrad Pr.H x + (bg0 F κ Pr f (i.val + 1)).U t x) m p q| ≤
              |Mφ| + |Rb| :=
        fun m p q hpq ↦ (hJf' m p q hpq).trans (by linarith only [hF1f])
      refine ⟨?_, ?_, ?_⟩
      · rw [eG3f]
        have h1 :=
          (hCtf i (fun s x ↦ Fψ F κ Pr φ f s • perpGrad Pr.H x + (bg0 F κ Pr f (i.val + 1)).U s x)
          (fun s x ↦ Fψ F κ Pr φ f s • perpGrad Pr.H x + (bg0 F κ Pr f (i.val + 1)).U s x)
            t (XtOf F f i t)
          (XtOf F f i t) (|Mφ| + |Rb|) 0 hJ1 hJ1 (fun m p q _ ↦ by rw [sub_self, abs_zero])).2
        have h2 : Ctf i * (|Mφ| + |Rb|) * ‖XtOf F f i t‖ ≤ ((∑ i, |Ctf i|) * (|Mφ| + |Rb|) * |R|) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hCsum i) (by positivity)) hXf (norm_nonneg _)
            (by positivity)
        linarith only [h1, h2, hM, hS10, hT20, hS40, hS50]
      · rw [eG4f]
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        have h2 : ‖fderiv ℝ (fun x ↦
            Fψ F κ Pr φ f t • perpGrad Pr.H x + (bg0 F κ Pr f (i.val + 1)).U t x) 0‖
            * ‖YOf F f i t‖ ≤ ((|Mφ| + 4 * |Rb|) * |γ|) :=
          mul_le_mul (hDf.trans (by linarith only [hF1f])) hYf (norm_nonneg _) (by positivity)
        linarith only [h2, hM, hS10, hT20, hS30, hS50]
      · rw [eG5f]
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs]
        obtain ⟨-, hAn⟩ := ampGen_sub_opNorm_le (aCoef (bg0 F κ Pr f (i.val + 1)) (XtOf F f i) t)
            (bCoef (XtOf F f i) t) 0 0
        have h2 : |(bg0 F κ Pr f (i.val + 1)).sigma κ|
              * ‖ampGen (aCoef (bg0 F κ Pr f (i.val + 1)) (XtOf F f i) t)
                (bCoef (XtOf F f i) t)‖ * ‖YROf F f i t‖
            ≤ (Real.sqrt (|κ| * |R|) * (|La| + 2 * |R|) * |R|) :=
          mul_le_mul (mul_le_mul hσf (hAn.trans (add_le_add haf hbf)) (norm_nonneg _)
            (Real.sqrt_nonneg _))
            hYRf (norm_nonneg _) (by positivity)
        linarith only [h2, hM, hS10, hT20, hS30, hS40]
  · intro f hf
    obtain ⟨-, hjets, _, hsm, hAfa, hsgc⟩ := hreg t₀ T' h f ht₀ hT' hT hh hhR hH hf
    have hfc : ContinuousOn f (Icc t₀ T') := hf.cont.mono (Icc_subset_Icc_left ht₀)
    have hsgc' : ContinuousOn (fun t ↦ siteGrads F κ Pr f t) (Icc t₀ T') := continuousOn_pi.mpr hsgc
    have hmaps : MapsTo (fun t ↦ (t, f t, siteGrads F κ Pr f t)) (Icc t₀ T')
        (Icc 0 T ×ˢ Region F R γ c r₀ ×ˢ closedBall (0 : Fin (F.k + 1) → (R2 →L[ℝ] R2)) Rb) := by
      intro t ht
      exact ⟨⟨ht₀.trans ht.1, ht.2.trans hT⟩, hf.mem t ht, (key f hf t ht).2.1⟩
    have htrip : ContinuousOn (fun t ↦ (t, f t, siteGrads F κ Pr f t)) (Icc t₀ T') :=
      continuousOn_id.prodMk (hfc.prodMk hsgc')
    have hc1' := hφ.cont.comp htrip hmaps
    have hc1 : ContinuousOn (fun t ↦ Fψ F κ Pr φ f t) (Icc t₀ T') := hc1'
    have hψc' := continuous_fst.comp_continuousOn hfc
    have hψc : ContinuousOn (fun t ↦ ψOf F f t) (Icc t₀ T') := hψc'
    have hsin' := Real.continuous_sin.comp_continuousOn hψc
    have hsin : ContinuousOn (fun t ↦ Real.sin (ψOf F f t)) (Icc t₀ T') := hsin'
    have hc2 : ContinuousOn (fun t ↦ κ * F.base.A0 * Real.sin (ψOf F f t)) (Icc t₀ T') :=
      continuousOn_const.mul hsin
    have hrow : ∀ i : Fin (F.k + 1),
        ContinuousOn (fun t ↦ Analysis.truncField (F.P (i.val + 1)).M (F.P (i.val + 1)).M
          (Ufull F κ Pr φ f (i.val + 1)) t (XtOf F f i t)) (Icc t₀ T') ∧
        ContinuousOn (fun t ↦ (fderiv ℝ (Ufull F κ Pr φ f (i.val + 1) t) 0).comp (YOf F f i t))
          (Icc t₀ T') ∧
        ContinuousOn (fun t ↦ ((bg0 F κ Pr f (i.val + 1)).sigma κ •
          ampGen (aCoef (bg0 F κ Pr f (i.val + 1)) (XtOf F f i) t) (bCoef (XtOf F f i) t)).comp
            (YROf F f i t))
          (Icc t₀ T') := by
      intro i
      have hM1 : 1 ≤ (F.P (i.val + 1)).M := reg_solOp_size_aux_M _
      have hn : i.val + 1 ≤ F.k + 1 := by omega
      have hsub : Icc t₀ T' ⊆ Icc (F.tIn (i.val + 1)) T' := Icc_subset_Icc_left (hH.tIn_le _ hn)
      have hfi' :=
        ((continuous_apply i).comp (continuous_snd.comp continuous_snd)).comp_continuousOn hfc
      have hfi : ContinuousOn (fun t ↦ (f t).2.2 i) (Icc t₀ T') := hfi'
      have hXc' := continuous_fst.comp_continuousOn hfi
      have hXc : ContinuousOn (fun t ↦ XtOf F f i t) (Icc t₀ T') := hXc'
      have hYc' := (continuous_fst.comp continuous_snd).comp_continuousOn hfi
      have hYc : ContinuousOn (fun t ↦ YOf F f i t) (Icc t₀ T') := hYc'
      have hYRc' := (continuous_snd.comp continuous_snd).comp_continuousOn hfi
      have hYRc : ContinuousOn (fun t ↦ YROf F f i t) (Icc t₀ T') := hYRc'
      have hUs : ∀ t ∈ Icc t₀ T', ∀ q : Fin 2,
          ContDiff ℝ ∞ (fun x ↦ (bg0 F κ Pr f (i.val + 1)).U t x q) :=
        fun t ht ↦ (hsm i t (hsub ht)).2.1
      have hjUc : ∀ (q : Fin 2) (a b : ℕ), a + b ≤ (F.P (i.val + 1)).M →
          ContinuousOn (fun t ↦ (bg0 F κ Pr f (i.val + 1)).jU q a b t) (Icc t₀ T') :=
        fun q a b hab ↦ ((hjets i a b hab).2.1 q).mono hsub
      have hjThc : ∀ (a b : ℕ), a + b ≤ (F.P (i.val + 1)).M →
          ContinuousOn (fun t ↦ (bg0 F κ Pr f (i.val + 1)).jTh a b t) (Icc t₀ T') :=
        fun a b hab ↦ (hjets i a b hab).1.mono hsub
      obtain ⟨hA1h, -⟩ := hH.Aflat (i.val + 1) (by omega) hn
      have hA1 : 1 ≤ (bg0 F κ Pr f (i.val + 1)).Aflat := by rw [hAfa i]; exact hA1h
      have hX0 : ∀ t ∈ Icc t₀ T', Analysis.Poly.linVec (XtOf F f i t) ≠ 0 := by
        intro t ht
        have hmem := (hf.mem t ht).2.2 i
        exact norm_pos_iff.mp (hF.c_pos.trans_le hmem.2.2.2.2.2.2.2.2.1)
      obtain ⟨r1, r2⟩ := tower_field_aux_contRows F κ Pr φ f (i.val + 1) _ (Icc t₀ T') hM1 hc1
          hUs hjUc hXc hYc
      exact ⟨r1, r2, tower_field_aux_contAmp F κ Pr f (i.val + 1) _ (Icc t₀ T') hM1
          (ne_of_gt (by linarith only [hA1]))
        hjThc hXc hX0 hYRc⟩
    exact hc1.prodMk (hc2.prodMk (continuousOn_pi.mpr fun i ↦
      (hrow i).1.prodMk ((hrow i).2.1.prodMk (hrow i).2.2)))

end Tower
end Evolution
end BoussinesqBlowup
