/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanKit
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates

import EulerBlowup.SolutionConstruction.FanRing.BaseSmooth
public import EulerBlowup.SolutionConstruction.FanRing.FanBounds
import CAS.CEGA
public import BoussinesqBlowup.SolutionConstruction.TimeRegularity.TimeRegLayer.LayerRows

/-!
# The fan kit and the first reading of the fan

The fan kit of the ring tower (`fan_kit_ring`): with node smoothness and the fan bounds of order
`a`, the site gradient errors and `log A_grad` have weighted rows. The fan bounds of order `n` give
the reduced structure `SolutionConstruction.ReducedStruct` of the planar tower
(`reduced_of_fan_ring`). The first reading of the fan (`fan_read1_ring`) gives weighted rows of the
swirl and velocity gradient errors and of the cross strain of the older layers, from the smoothness
of the site swirl gradients and of the errors.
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

/-- The fan bounds of order `n` give the reduced structure `SolutionConstruction.ReducedStruct` of
the planar tower. -/
theorem reduced_of_fan_ring (T : Tower.TowerData g κc Pr) (n : ℕ) (hfan : FanBoundsR T n) :
    SolutionConstruction.ReducedStruct T.pl n := by
  obtain ⟨C1, h1⟩ := hfan.strue
  obtain ⟨C2, h2⟩ := hfan.leverSlow
  obtain ⟨C3, h3⟩ := hfan.slots
  refine ⟨⟨C1, h1⟩, ⟨C2, fun i hi k s hs ↦ ?_⟩, ⟨C3, fun i hi k s hs _ ↦ ?_⟩,
      hfan.strue_smooth, hfan.childC_smooth⟩
  · have hz : (fun s' ↦ T.pl.childC k (T.pl.ofSlow k s')) = fun s' ↦ T.pl.zOf k s' 0 := by rfl
    rw [hz]; exact h2 i hi k s hs 0 (Or.inl rfl)
  · exact h3 i (by omega) k s hs

/-- From the state of stage `k`, the scheduled angles sum to at most `0.00691`. -/
theorem fan_kit_ring_s_cyl_4_aux_psi0Sched_sum (pde' : Tower.PDEIface g κc Pr) (Cg : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr) (k : ℕ)
    (hS : T.State pde' Cg k) :
    ∀ n, n ≤ k + 1 → ∑ j ∈ Finset.Icc 1 n, T.pl.psi0Sched j ≤ 0.00691 := by
  obtain ⟨-, h2, h3, -⟩ := Tower.schedule_sizes_ring pde' T Cg k hS
  have key : ∀ n, 1 ≤ n → n ≤ k + 1 →
      ∑ j ∈ Finset.Icc 1 n, T.pl.psi0Sched j ≤ 0.00691 - 0.0005 * T.pl.psi0Sched n := by
    intro n hn1 hn
    induction n with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with hm0 | hm1
      · subst hm0
        simp only [zero_add, Finset.Icc_self, Finset.sum_singleton]
        have := (h2 1 le_rfl (by omega)).2
        linarith
      · have ih' := ih hm1 (by omega)
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
        have hr := h3 m hm1 (by omega)
        have hp := (h2 (m + 1) (by omega) hn).1
        linarith
  intro n hn
  rcases Nat.eq_zero_or_pos n with hn0 | hn1
  · subst hn0; simp; norm_num
  · have := key n hn1 hn
    have := (h2 n hn1 hn).1
    linarith

/-- The fan kit: with node smoothness and the fan bounds of order `a`, the weighted rows of the site
gradient errors, of `log A_grad`, of the rotations and of the tilts on stage windows. -/
theorem fan_kit_ring (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hnode : ∀ k i : ℕ, i ≤ k → ContDiffOn ℝ ∞ (T.node i) (Icc (T.pl.tIn i) (T.pl.t (k + 1))))
    (a : ℕ) (hfan : FanBoundsR T a)
    (hcur : ((∀ l l', l ≤ l' → T.pl.psi0 (l' + 1) ≤ T.pl.psi0 (l + 1)) ∧
    (∀ l l', l ≤ l' → T.pl.varpiS l ≤ T.pl.varpiS l') ∧
    (∀ l, 0 < T.pl.psi0 (l + 1) ∧ 0 < T.pl.varpiS l ∧ 0 < T.pl.sigmaFlat l) ∧
    (∃ C : ℝ, ∀ l, T.pl.sigmaFlat l * T.pl.psi0 (l + 1) ≤ C * T.pl.varpiS l ∧
      T.pl.varpiS l ≤ C * (T.pl.sigmaFlat l * T.pl.psi0 (l + 1))) ∧
    (∀ l, Kit.Weight.SubMult 1 (fun i ↦ T.pl.varpiS l ^ i)) ∧
    (∃ C : ℝ, ∀ l k, l ≤ k → Kit.Weight.SubMult C (fun i ↦ T.pl.Ufan l k i)) ∧
    (∀ l k i, l ≤ k → T.pl.psi0 (l + 1) * T.pl.Ufan l k i = ∑ m ∈ Finset.Icc l k,
      T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i) ∧
    (∀ l k i, l ≤ k → ∀ m ∈ Finset.Icc l k, T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i ≤
      T.pl.psi0 (l + 1) * T.pl.Ufan l k i) ∧
    (∀ l' l k i, l' ≤ l → l ≤ k → T.pl.varpiS l' * T.pl.Ufan l k i ≤ T.pl.Ufan l k (i + 1)) ∧
    (∃ C : ℝ, ∀ i l, 1 ≤ l → ∑ l' ∈ Finset.range l, T.pl.varpiS l' ^ (i + 1) ≤
      C * T.pl.varpiS (l - 1) ^ (i + 1)) ∧
    (∀ a, ∃ C : ℝ, ∀ l k, l ≤ k → T.pl.Ufan l k a ≤ C * T.pl.varpiS l ^ a) ∧
    (∀ i, ∃ C : ℝ, ∀ k, ∑ l' ∈ Finset.range k,
      T.pl.varpiS l' * (T.pl.psi0 (l' + 1) * T.pl.Ufan l' k i) ≤ C))) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
    b' < T.pl.t (k + 1) →
      (∀ l', l' ≤ k + 1 → ∀ y ∈ Icc a' b', T.pl.xiN l' y ≠ 0) ∧
      (∀ l', l' ≤ k → ContDiffOn ℝ ∞ (T.pl.tauTilt l') (Icc a' b') ∧
        ContDiffOn ℝ ∞ (T.pl.Omega l') (Icc a' b') ∧
        ContDiffOn ℝ ∞ (T.pl.Agrad l') (Icc a' b') ∧
        ContDiffOn ℝ ∞ (Reg.siteD T.pl l') (Icc a' b') ∧
        ContDiffOn ℝ ∞ (fun s ↦ Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
          Layer.shearCLM (T.pl.xi l' s)) (Icc a' b')) ∧
      Kit.Weight.SubMult M (fun i ↦ T.pl.Ufan lam k i) ∧ 1 ≤ T.pl.Ufan lam k 0 ∧
      (∀ l', l' ≤ lam → Kit.Weight.Bdd (M * T.pl.psi0 (l' + 1)) (fun i ↦ T.pl.Ufan lam k i) a
        (T.pl.tauTilt l') (Icc a' b')) ∧
      (∀ l', lam ≤ l' → l' ≤ k →
        Kit.Weight.Bdd (M * T.pl.psi0 (lam + 1)) (fun i ↦ T.pl.Ufan lam k i) a
          (T.pl.tauTilt l') (Icc a' b')) ∧
      (∀ l', l' ≤ lam → Kit.Weight.Bdd (M * T.pl.sigmaFlat l') (fun i ↦ T.pl.Ufan lam k i) a
        (T.pl.Omega l') (Icc a' b')) ∧
      (∀ l', 1 ≤ l' → l' ≤ lam → l' < k → ∀ i j : Fin 2,
        Kit.Weight.Bdd (M * T.pl.psi0 (l' + 1) * T.pl.varpiS l') (fun i ↦ T.pl.Ufan lam k i) a
          (fun s ↦
            inner ℝ (e i) ((Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
              Layer.shearCLM (T.pl.xi l' s)) (e j))) (Icc a' b')) ∧
      (∀ l', l' ≤ lam → ∀ m, m + 1 ≤ a → ∀ y ∈ Icc a' b',
        |iteratedDerivWithin m (derivWithin (fun x ↦ Real.log (T.pl.Agrad l' x)) (Icc a' b'))
            (Icc a' b') y| ≤
          M * T.pl.Ufan lam k (m + 1)) := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hrd := fanBridge_site_readers NStar Cr Cg K hK χ₀ hχ η T hT hΘ hnode
  obtain ⟨-, -, hpos, -, -, hU, hcur_eq, hterm, -⟩ := hcur
  obtain ⟨M, hM1, hM⟩ := SolutionConstruction.fan_kit_of_rows NStar T.pl hT.toCore hSF
    (fun l' s ↦ Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
      Layer.shearCLM (T.pl.xi l' s))
    (fun k l' _ ↦ l' < k) a (fun k hk t' ht m h1 h2 ↦ (hT.older k hk t' ht m h1 h2).1.L)
    (fun k _ ↦ (hrd k).1) (fun k _ ↦ (hrd k).2.1)
    (fun k hk l' hl' a₂ b₂ ha _ hb ↦ by
      obtain ⟨a₀, ha₀, hsm, -⟩ := hfan.smooth k hk
      have hsub : Icc a₂ (T.pl.t (k + 1)) ⊆ Icc a₀ (T.pl.t (k + 1)) :=
        Icc_subset_Icc (by linarith) le_rfl
      exact ((hrd k).2.2 l' hl' a₂ ((hSF.t_strictMono.monotone hl').trans ha.le)
          ((hsm l' hl').1.mono hsub)
        ((hsm l' hl').2.1.mono hsub)).mono (Icc_subset_Icc le_rfl hb.le))
    hpos hU hcur_eq hterm hfan.tilt hfan.shear hfan.logA
    (let ⟨C, h⟩ := hfan.err; ⟨C, fun i hi k hk l' h1 _ t' ht hT' hG ↦
          (h i hi k hk l' h1 hG t' ht hT').1⟩) hfan.smooth
  refine ⟨M, hM1, fun k hk lam hlam a' b' hka hab hbk ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hM k hk lam hlam a' b' hka hab hbk
  exact ⟨h1, h2, h3, h4, h5, h6, h7, fun l' hl'1 hl' hl'k ↦
      h8 l' hl'1 hl' hl'k.le fun _ _ ↦ hl'k, h9⟩

/-- The entries of the site velocity gradient error of each older layer have weighted rows of size
`C ψ₀ varpiS` at order `a + 1`. -/
theorem fanBridge_errConj_entry_rows_succ (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (a : ℕ) (hfan : FanBoundsR T a)
    (herrD' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l', 1 ≤ l' → l' ≤ k →
      ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), T.pl.manStart (l' + 1) ≤ t' →
        ‖iteratedDerivWithin i (fun s ↦
          Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
            Layer.shearCLM (T.pl.xi l' s))
          (Ici 0) t'‖ ≤
          C * T.pl.psi0 (l' + 1) * T.pl.varpiS l' * T.pl.Ufan l' k i)
    (herrV0 : (∀ k, 1 ≤ k → ContDiffOn ℝ ∞
        (fun s ↦ Reg.siteD T.pl 0 s - (T.conjFactor 0 s * T.pl.Omega 0 s) •
          Layer.shearCLM (T.pl.xi 0 s)) (Icc 0 (T.pl.t (k + 1)))) ∧
      ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
        ‖iteratedDerivWithin i (fun s ↦
          Reg.siteD T.pl 0 s - (T.conjFactor 0 s * T.pl.Omega 0 s) • Layer.shearCLM (T.pl.xi 0 s))
          (Ici 0) t'‖ ≤
          C * T.pl.psi0 1 * T.pl.varpiS 0 * T.pl.Ufan 0 k i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
    b' < T.pl.t (k + 1) →
      ∀ l', l' ≤ lam → l' ≤ k → (l' = k → T.pl.manStart (k + 1) ≤ a') →
        ContDiffOn ℝ ∞ (fun s ↦ Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
          Layer.shearCLM (T.pl.xi l' s)) (Icc a' b') ∧
        ∀ i j : Fin 2, Kit.Weight.Bdd (C * T.pl.psi0 (l' + 1) * T.pl.varpiS l')
          (fun i ↦ T.pl.Ufan lam k i) (a + 1)
          (fun s ↦
            inner ℝ (e i) ((Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
              Layer.shearCLM (T.pl.xi l' s)) (e j))) (Icc a' b') := by
  obtain ⟨_, _, hpos, ⟨_, _⟩, _, ⟨CU, hU⟩, _, _, _, -, -, -⟩ :=
    SolutionConstruction.fan_currency NStar T.pl hT.toCore
  have hcur := SolutionConstruction.fan_currency NStar T.pl hT.toCore
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hnode : ∀ k i : ℕ, i ≤ k → ContDiffOn ℝ ∞ (T.node i) (Icc (T.pl.tIn i) (T.pl.t (k + 1))) :=
    fun k i _ ↦
    (hΘ.node i).mono fun u hu ↦ ⟨hu.1, lt_of_le_of_lt hu.2 (hSF.t_lt (k + 1))⟩
  obtain ⟨CM, hCM⟩ := (SolutionConstruction.fan_sched NStar T.pl hT.toCore).U_mono
  obtain ⟨M, _, hkit⟩ := fan_kit_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ hnode a hfan hcur
  obtain ⟨CD, hCD⟩ := herrD'
  obtain ⟨hV0sm, CV, hCV⟩ := herrV0
  have hψ : ∀ l, 0 < T.pl.psi0 (l + 1) := fun l ↦ (hpos l).1
  have hϖ : ∀ l, 0 < T.pl.varpiS l := fun l ↦ (hpos l).2.1
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = 1 + |CM| + |CD| + |CV| := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hNdef]; positivity
  have hCMN : |CM| ≤ N := by rw [hNdef]; linarith [abs_nonneg CD, abs_nonneg CV]
  have hCDN : |CD| ≤ N := by rw [hNdef]; linarith [abs_nonneg CM, abs_nonneg CV]
  have hCVN : |CV| ≤ N := by rw [hNdef]; linarith [abs_nonneg CM, abs_nonneg CD]
  refine ⟨N ^ 2, by positivity, ?_⟩
  intro k hk lam hlam a' b' hka hab hbk l' hl' hl'k hguard
  obtain ⟨a₂, ha₂⟩ : ∃ a₂ : ℝ, a₂ = (T.pl.t k + a') / 2 := ⟨_, rfl⟩
  obtain ⟨b₂, hb₂⟩ : ∃ b₂ : ℝ, b₂ = (b' + T.pl.t (k + 1)) / 2 := ⟨_, rfl⟩
  have hka₂ : T.pl.t k < a₂ := by rw [ha₂]; linarith
  have ha₂a : a₂ < a' := by rw [ha₂]; linarith
  have hbb₂ : b' < b₂ := by rw [hb₂]; linarith
  have hb₂k : b₂ < T.pl.t (k + 1) := by rw [hb₂]; linarith
  have hab₂ : a₂ < b₂ := by linarith
  have htk0 : 0 ≤ T.pl.t k := by
    have := hSF.t_strictMono.monotone (Nat.zero_le k); rwa [hSF.t_zero] at this
  have ha₂0 : 0 ≤ a₂ := by linarith
  have hsub : Icc a' b' ⊆ Icc a₂ b₂ := Icc_subset_Icc ha₂a.le hbb₂.le
  have hIco : ∀ y ∈ Icc a₂ b₂, y ∈ Ico (T.pl.t k) (T.pl.t (k + 1)) :=
    fun y hy ↦ ⟨hka₂.le.trans hy.1, lt_of_le_of_lt hy.2 hb₂k⟩
  obtain ⟨-, hsm₂, -, -, -, -, -, -, -⟩ := hkit k hk lam hlam a₂ b₂ hka₂ hab₂ hb₂k
  have hW : Kit.Weight.SubMult M (fun i ↦ T.pl.Ufan lam k i) :=
    (hkit k hk lam hlam a' b' hka hab hbk).2.2.1
  have hUJ := uniqueDiffOn_Icc hab
  have hmonoU : ∀ i, T.pl.Ufan l' k i ≤ N * T.pl.Ufan lam k i := fun i ↦
    calc T.pl.Ufan l' k i ≤ CM * T.pl.Ufan lam k i := hCM l' lam k i hl' hlam
      _ ≤ |CM| * T.pl.Ufan lam k i := mul_le_mul_of_nonneg_right (le_abs_self _) (hW.pos i).le
      _ ≤ N * T.pl.Ufan lam k i := mul_le_mul_of_nonneg_right hCMN (hW.pos i).le
  have hEC₂ := (hsm₂ l' hl'k).2.2.2.2
  have hEC := hEC₂.mono hsub
  refine ⟨hEC, fun i j m hm y hy ↦ ?_⟩
  have hrow : ∀ m ≤ a + 1, ∀ y ∈ Icc a' b',
      ‖iteratedDerivWithin m (fun s ↦ Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
        Layer.shearCLM (T.pl.xi l' s))
        (Icc a' b') y‖ ≤ N * T.pl.psi0 (l' + 1) * T.pl.varpiS l' * T.pl.Ufan l' k m := by
    rcases Nat.eq_zero_or_pos l' with h0 | hpos'
    · subst h0
      refine fan_kit_aux_readE ((hV0sm k hk).mono (Icc_subset_Icc ha₂0 hb₂k.le)) ha₂0 ha₂a hab hbb₂
        (B := fun i ↦ N * T.pl.psi0 (0 + 1) * T.pl.varpiS 0 * T.pl.Ufan 0 k i)
          (n := a + 1) fun i hi y hy ↦ ?_
      exact (hCV i hi k hk y (hIco y (hsub hy))).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hCVN) (hψ 0).le) (hϖ 0).le)
        ((hU 0 k (Nat.zero_le _)).pos i).le)
    · refine fan_kit_aux_readE hEC₂ ha₂0 ha₂a hab hbb₂
        (B := fun i ↦ N * T.pl.psi0 (l' + 1) * T.pl.varpiS l' * T.pl.Ufan l' k i)
          (n := a + 1) fun i hi y hy ↦ ?_
      have hms : T.pl.manStart (l' + 1) ≤ y := by
        rcases lt_or_eq_of_le hl'k with hlt | heq
        · have hrunl := (hT.run l' hpos').2
          exact (hrunl.tD_gt.2.le.trans
              (hSF.t_strictMono.monotone (show l' + 1 ≤ k by omega))).trans
            (hka.le.trans hy.1)
        · subst heq; exact (hguard rfl).trans hy.1
      exact (hCD i hi k hk l' hpos' hl'k y (hIco y (hsub hy)) hms).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hCDN) (hψ l').le) (hϖ l').le)
        ((hU l' k hl'k).pos i).le)
  calc |iteratedDerivWithin m
          (fun s ↦
            inner ℝ (e i) ((Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
              Layer.shearCLM (T.pl.xi l' s)) (e j)))
          (Icc a' b') y|
      ≤ ‖iteratedDerivWithin m
          (fun s ↦ Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
            Layer.shearCLM (T.pl.xi l' s)) (Icc a' b') y‖ :=
        fan_kit_aux_entry hUJ hy ((hEC.contDiffWithinAt hy).of_le (by norm_cast; exact le_top)) i j
    _ ≤ N * T.pl.psi0 (l' + 1) * T.pl.varpiS l' * T.pl.Ufan l' k m := hrow m hm y hy
    _ ≤ N * T.pl.psi0 (l' + 1) * T.pl.varpiS l' * (N * T.pl.Ufan lam k m) :=
        mul_le_mul_of_nonneg_left (hmonoU m) (mul_nonneg (mul_nonneg hN0 (hψ l').le) (hϖ l').le)
    _ = N ^ 2 * T.pl.psi0 (l' + 1) * T.pl.varpiS l' * T.pl.Ufan lam k m := by ring

/-- `siteD - w shear` is smooth when `w` and the tilt are. -/
private theorem fan_read1_ring_s_for_2_aux_err_smooth (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (k : ℕ) (l' : ℕ) (hl'k : l' ≤ k)
    (a₂ b₂ : ℝ) (ha₂k : T.pl.t l' ≤ a₂) (hb₂ : b₂ ≤ T.pl.t (k + 1))
    (hτ : ContDiffOn ℝ ∞ (T.pl.tauTilt l') (Icc a₂ b₂))
    (w : ℝ → ℝ) (hw : ContDiffOn ℝ ∞ w (Icc a₂ b₂)) :
    ContDiffOn ℝ ∞ (fun s ↦ Reg.siteD T.pl l' s - w s • Layer.shearCLM (T.pl.xi l' s))
      (Icc a₂ b₂) := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hsub₂s : Icc a₂ b₂ ⊆ Icc (T.pl.t l') (T.pl.t (k + 1)) := Icc_subset_Icc ha₂k hb₂
  have hsite : ContDiffOn ℝ ∞ (Reg.siteD T.pl l') (Icc a₂ b₂) :=
    (fan_read1_ring_s_for_2_aux_siteD_smooth NStar Cr Cg K hK χ₀ hχ η T hT
      hΘ k l' hl'k a₂ ha₂k).mono (Icc_subset_Icc le_rfl hb₂)
  have hne' : ∀ s ∈ Icc a₂ b₂, T.pl.xiN l' s ≠ 0 := by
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
  have hdy : ∀ s ∈ Icc a₂ b₂, Layer.shearCLM (T.pl.xi l' s) = dy (T.pl.tauTilt l' s) := by
    intro s hs
    obtain ⟨hu, -⟩ := fan_frame T.pl l' l' s (hne' s hs) (hne' s hs) 0
    have hN : 0 < T.pl.N l' := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl l'
    rw [show T.pl.xi l' s = T.pl.N l' • T.pl.xiN l' s from rfl, fan_frame_aux_shear_smul _ hN.ne']
    ext x i
    rw [fan_frame_aux_shear_apply _ _ (hne' s hs), hu, hdydef]
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  have hdyC : ContDiffOn ℝ ∞ (fun s ↦ Layer.shearCLM (T.pl.xi l' s)) (Icc a₂ b₂) := by
    have h := fan_kit_aux_dyad_smooth.comp_contDiffOn hτ
    exact h.congr fun s hs ↦ hdy s hs
  exact hsite.sub (hw.smul hdyC)

/-- The site swirl gradient of layer `l'` is the difference of the background swirl gradients of
layers `l' + 1` and `l'`. -/
theorem fan_read1_ring_s_for_2_aux_siteG_eq (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) (k : ℕ)
    (l' : ℕ) :
    ∀ s ∈ Icc (T.pl.t l') (T.pl.t (k + 1)),
      Reg.siteG T.pl l' s = (T.pl.bg (l' + 1) (T.pl.t (k + 1))).G s -
        (T.pl.bg l' (T.pl.t (k + 1))).G s := by
  intro s hs
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  obtain ⟨Cε, -, hjets⟩ := hT.jets
  have hsT : s < T.pl.Tstar := lt_of_le_of_lt hs.2 (hSF.t_lt (k + 1))
  have ht_le : ∀ i, i ≤ l' → T.pl.t i ≤ s := fun i hi ↦ (hSF.t_strictMono.monotone hi).trans hs.1
  have hdθ : ∀ i ∈ Finset.range (l' + 1), DifferentiableAt ℝ (T.pl.θL i s) 0 := fun i hi ↦
    (hjets i s (ht_le i (by have := Finset.mem_range.1 hi; omega)) hsT).diffθ
  have hdθ' : ∀ i ∈ Finset.range l', DifferentiableAt ℝ (T.pl.θL i s) 0 := fun i hi ↦
    hdθ i (Finset.mem_range.2 (by have := Finset.mem_range.1 hi; omega))
  have hTh : ∀ m, (T.pl.bg m (T.pl.t (k + 1))).Th s = fun x ↦ ∑ i ∈ Finset.range m,
      T.pl.θL i s x := by
    intro m; funext x; simp [Tower.TowerData.bg, Tower.TowerData.Thlt, min_eq_left hs.2]
  have hpd : ∀ (m : ℕ) (j : Fin 2), (∀ i ∈ Finset.range m, DifferentiableAt ℝ (T.pl.θL i s) 0) →
      pd j ((T.pl.bg m (T.pl.t (k + 1))).Th s) 0 = ∑ i ∈ Finset.range m, pd j (T.pl.θL i s) 0 := by
    intro m j hd
    unfold pd
    rw [hTh m, fderiv_fun_sum hd, sum_apply]
  simp only [Background.G, Reg.siteG, Layer.siteGrad]
  rw [hpd (l' + 1) 0 hdθ, hpd (l' + 1) 1 hdθ, hpd l' 0 hdθ', hpd l' 1 hdθ',
    Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [add_smul]
  abel

/-- The site swirl gradient of each layer is smooth along the stage. -/
theorem fan_read1_ring_s_for_2_aux_siteG_smooth (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (k l' : ℕ) (hl'k : l' ≤ k) (a₂ : ℝ) (ha₂k : T.pl.t l' ≤ a₂) :
    ContDiffOn ℝ ∞ (Reg.siteG T.pl l') (Icc a₂ (T.pl.t (k + 1))) := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hIk : T.pl.t (k + 1) ∈ T.pl.I (k + 1) := ⟨le_rfl, (hSF.t_strictMono (Nat.lt_succ_self _)).le⟩
  have hG1 :=
    (fanBridge_bg_coeff_smooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ hΘ.nring.choose
        hΘ.nring.choose_spec.choose hΘ.nring.choose_spec.choose_spec.1
        hΘ.nring.choose_spec.choose_spec.2 hΘ.cg hΘ.cutR (l' + 1) (k + 1) (by omega)
        (T.pl.t (k + 1)) hIk).2
  have hG0 :=
    (fanBridge_bg_coeff_smooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ hΘ.nring.choose
        hΘ.nring.choose_spec.choose hΘ.nring.choose_spec.choose_spec.1
        hΘ.nring.choose_spec.choose_spec.2 hΘ.cg hΘ.cutR l' (k + 1) (by omega)
        (T.pl.t (k + 1)) hIk).2
  have hin1 : Icc a₂ (T.pl.t (k + 1)) ⊆ Icc (T.pl.tIn (l' + 1)) (T.pl.t (k + 1)) :=
    Icc_subset_Icc
      (by rw [show T.pl.tIn (l' + 1) = T.pl.t (l' + 1 - 1) from rfl,
           show l' + 1 - 1 = l' by omega]; exact ha₂k) le_rfl
  have hin0 : Icc a₂ (T.pl.t (k + 1)) ⊆ Icc (T.pl.tIn l') (T.pl.t (k + 1)) :=
    Icc_subset_Icc ((hSF.t_strictMono.monotone (show l' - 1 ≤ l' by omega)).trans ha₂k) le_rfl
  have hsub : Icc a₂ (T.pl.t (k + 1)) ⊆ Icc (T.pl.t l') (T.pl.t (k + 1)) :=
    Icc_subset_Icc ha₂k le_rfl
  refine ((hG1.mono hin1).sub (hG0.mono hin0)).congr fun s hs ↦ ?_
  exact fan_read1_ring_s_for_2_aux_siteG_eq NStar Cr Cg T hT k l' s (hsub hs)

/-- `Theta ≤ 0` and `Theta ξ = -A_grad ξ̂` for each older layer. -/
theorem fan_step_logA_ring_s_cyl_8_aux_theta_xi (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (k : ℕ)
    (l' : ℕ) (hl'1 : 1 ≤ l') (hl'k : l' ≤ k) (y : ℝ) (hy : y ∈ Icc (T.pl.t l') (T.pl.t (k + 1)))
    (hne : T.pl.xiN l' y ≠ 0) :
    T.pl.Theta l' y ≤ 0 ∧ T.pl.Theta l' y • T.pl.xi l' y =
      -(T.pl.Agrad l' y) • unitVec (T.pl.xiN l' y) := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hk1 : 1 ≤ k + 1 := by omega
  have hred := (hT.state (k + 1) hk1).1
  have hramp : T.pl.tIn l' + (T.pl.N (l' - 1))⁻¹ ≤ T.pl.t l' := hred.ramp_end l' hl'1 (by omega)
  have hN : 0 < T.pl.N (l' - 1) := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl (l' - 1)
  have hw1 : T.pl.ramp l' y = 1 :=
    (Layer.ramp_flat Pr (T.pl.bg l' (T.pl.t (k + 1))) (T.pl.N (l' - 1)) hN y).2 (show T.pl.tIn l' +
      (T.pl.N (l' - 1))⁻¹ ≤ y by linarith [hy.1])
  have htIn : T.pl.tIn l' ≤ T.pl.t l' := hSF.t_strictMono.monotone (show l' - 1 ≤ l' by omega)
  have hyera : y ∈ Icc (T.pl.tIn l') (T.pl.t (k + 1)) := ⟨htIn.trans hy.1, hy.2⟩
  have hg0 : 0 ≤ T.pl.growth l' y :=
    fanBridge_growth_nonneg NStar Cr Cg K hK χ₀ hχ η T hT (k + 1) l' hl'1 (by omega) y hyera
  have hΘle : T.pl.Theta l' y ≤ 0 := by
    have hθs : 0 < (T.pl.P l').thetaSeed := Real.rpow_pos_of_pos (Real.exp_pos _) _
    have : T.pl.Theta l' y = -((T.pl.P l').thetaSeed * T.pl.growth l' y) := by
      unfold Tower.TowerData.Theta Tower.TowerData.sgnAmp; rw [ite_eq_right (by omega), hw1]; ring
    rw [this]; nlinarith [mul_nonneg hθs.le hg0]
  refine ⟨hΘle, ?_⟩
  have hNl : 0 < T.pl.N l' := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl l'
  have hnorm : ‖T.pl.xi l' y‖ = T.pl.N l' * ‖T.pl.xiN l' y‖ := by
    change ‖T.pl.N l' • T.pl.xiN l' y‖ = _; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hNl]
  have hnn : ‖T.pl.xiN l' y‖ ≠ 0 := norm_ne_zero_iff.2 hne
  unfold Tower.TowerData.Agrad
  rw [hnorm, abs_of_nonpos hΘle, show T.pl.xi l' y = T.pl.N l' • T.pl.xiN l' y from rfl, unitVec,
      smul_smul, smul_smul]
  congr 1
  field_simp

/-- The swirl gradient error `siteG - Theta ξ` is smooth. -/
theorem fan_read1_ring_s_for_2_aux_errG_smooth (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (k : ℕ) (l' : ℕ) (hl'1 : 1 ≤ l') (hl'k : l' ≤ k)
    (a₂ : ℝ) (ha₂k : T.pl.t l' ≤ a₂)
    (hτ : ContDiffOn ℝ ∞ (T.pl.tauTilt l') (Icc a₂ (T.pl.t (k + 1))))
    (hA : ContDiffOn ℝ ∞ (T.pl.Agrad l') (Icc a₂ (T.pl.t (k + 1)))) :
    ContDiffOn ℝ ∞ (fun s ↦ Reg.siteG T.pl l' s - T.pl.Theta l' s • T.pl.xi l' s)
      (Icc a₂ (T.pl.t (k + 1))) := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hsub : Icc a₂ (T.pl.t (k + 1)) ⊆ Icc (T.pl.t l') (T.pl.t (k + 1)) :=
    Icc_subset_Icc ha₂k le_rfl
  have hne : ∀ s ∈ Icc a₂ (T.pl.t (k + 1)), T.pl.xiN l' s ≠ 0 := fun s hs ↦
    fan_read1_ring_s_for_2_aux_xi_ne NStar Cr Cg K hK χ₀ hχ η T hT k l' hl'1 (by omega) s
      ⟨(hSF.t_strictMono.monotone (show l' - 1 ≤ l' by omega)).trans (hsub hs).1, (hsub hs).2⟩
  have hsite := fan_read1_ring_s_for_2_aux_siteG_smooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ k
      l' hl'k a₂ ha₂k
  have hu : ContDiffOn ℝ ∞ (fun s ↦
      ((-Real.sin (T.pl.tauTilt l' s)) • e 0 + Real.cos (T.pl.tauTilt l' s) • e 1 : R2))
      (Icc a₂ (T.pl.t (k + 1))) :=
    (((Real.contDiff_sin.comp_contDiffOn hτ).neg.smul contDiffOn_const).add
      ((Real.contDiff_cos.comp_contDiffOn hτ).smul contDiffOn_const))
  have hdes : ContDiffOn ℝ ∞ (fun s ↦ T.pl.Theta l' s • T.pl.xi l' s)
      (Icc a₂ (T.pl.t (k + 1))) := by
    refine ((hA.neg).smul hu).congr fun s hs ↦ ?_
    rw [(fan_step_logA_ring_s_cyl_8_aux_theta_xi NStar Cr Cg K hK χ₀ hχ η T hT k l' hl'1 hl'k s
        (hsub hs) (hne s hs)).2,
      (fan_frame T.pl l' l' s (hne s hs) (hne s hs) 0).1]
    rfl
  exact hsite.sub hdes

/-- The cross strain `⟨ξ̂, siteD ξ̂^⊥⟩` is smooth. -/
private theorem fan_read1_ring_s_for_2_aux_cross_smooth (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (k : ℕ) (l' : ℕ) (hl'1 : 1 ≤ l') (hl'k : l' ≤ k)
    (a₂ : ℝ) (ha₂k : T.pl.t l' ≤ a₂)
    (hτ : ContDiffOn ℝ ∞ (T.pl.tauTilt l') (Icc a₂ (T.pl.t (k + 1)))) :
    ContDiffOn ℝ ∞
      (fun s ↦ inner ℝ (‖T.pl.xi l' s‖⁻¹ • T.pl.xi l' s)
        ((Reg.siteD T.pl l' s) (perp (‖T.pl.xi l' s‖⁻¹ • T.pl.xi l' s))))
      (Icc a₂ (T.pl.t (k + 1))) := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hsub : Icc a₂ (T.pl.t (k + 1)) ⊆ Icc (T.pl.t l') (T.pl.t (k + 1)) :=
    Icc_subset_Icc ha₂k le_rfl
  have hne : ∀ s ∈ Icc a₂ (T.pl.t (k + 1)), T.pl.xiN l' s ≠ 0 := fun s hs ↦
    fan_read1_ring_s_for_2_aux_xi_ne NStar Cr Cg K hK χ₀ hχ η T hT k l' hl'1 (by omega) s
      ⟨(hSF.t_strictMono.monotone (show l' - 1 ≤ l' by omega)).trans (hsub hs).1, (hsub hs).2⟩
  have hsite := fan_read1_ring_s_for_2_aux_siteD_smooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ k
      l' hl'k a₂ ha₂k
  have hu : ContDiffOn ℝ ∞ (fun s ↦
      ((-Real.sin (T.pl.tauTilt l' s)) • e 0 + Real.cos (T.pl.tauTilt l' s) • e 1 : R2))
      (Icc a₂ (T.pl.t (k + 1))) :=
    (((Real.contDiff_sin.comp_contDiffOn hτ).neg.smul contDiffOn_const).add
      ((Real.contDiff_cos.comp_contDiffOn hτ).smul contDiffOn_const))
  have hp : ContDiffOn ℝ ∞ (fun s ↦
      ((-Real.cos (T.pl.tauTilt l' s)) • e 0 + (-Real.sin (T.pl.tauTilt l' s)) • e 1 : R2))
      (Icc a₂ (T.pl.t (k + 1))) :=
    (((Real.contDiff_cos.comp_contDiffOn hτ).neg.smul contDiffOn_const).add
      ((Real.contDiff_sin.comp_contDiffOn hτ).neg.smul contDiffOn_const))
  have hN : 0 < T.pl.N l' := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl l'
  have hunit : ∀ s ∈ Icc a₂ (T.pl.t (k + 1)),
      ‖T.pl.xi l' s‖⁻¹ • T.pl.xi l' s =
        ((-Real.sin (T.pl.tauTilt l' s)) • e 0 + Real.cos (T.pl.tauTilt l' s) • e 1 : R2) := by
    intro s hs
    rw [← (fan_frame T.pl l' l' s (hne s hs) (hne s hs) 0).1, unitVec, show T.pl.xi l' s =
        T.pl.N l' • T.pl.xiN l' s from rfl,
      norm_smul, Real.norm_eq_abs, abs_of_pos hN, smul_smul]
    congr 1
    have hv : ‖T.pl.xiN l' s‖ ≠ 0 := norm_ne_zero_iff.2 (hne s hs)
    field_simp
  have hperp : ∀ τ : ℝ, perp (((-Real.sin τ) • e 0 + Real.cos τ • e 1 : R2)) = (-Real.cos τ) • e 0 +
      (-Real.sin τ) • e 1 := by
    intro τ; ext i; fin_cases i <;> simp [perp, e]
  refine (hu.inner ℝ (hsite.clm_apply hp)).congr fun s hs ↦ ?_
  simp only [hunit s hs, hperp]

/-- The first reading of the fan: weighted rows of the swirl and velocity gradient errors and of the
cross strain of the older layers. -/
theorem fan_read1_ring (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (a : ℕ) (hfan : FanBoundsR T a)
    (hcur : ((∀ l l', l ≤ l' → T.pl.psi0 (l' + 1) ≤ T.pl.psi0 (l + 1)) ∧
    (∀ l l', l ≤ l' → T.pl.varpiS l ≤ T.pl.varpiS l') ∧
    (∀ l, 0 < T.pl.psi0 (l + 1) ∧ 0 < T.pl.varpiS l ∧ 0 < T.pl.sigmaFlat l) ∧
    (∃ C : ℝ, ∀ l, T.pl.sigmaFlat l * T.pl.psi0 (l + 1) ≤ C * T.pl.varpiS l ∧
      T.pl.varpiS l ≤ C * (T.pl.sigmaFlat l * T.pl.psi0 (l + 1))) ∧
    (∀ l, Kit.Weight.SubMult 1 (fun i ↦ T.pl.varpiS l ^ i)) ∧
    (∃ C : ℝ, ∀ l k, l ≤ k → Kit.Weight.SubMult C (fun i ↦ T.pl.Ufan l k i)) ∧
    (∀ l k i, l ≤ k → T.pl.psi0 (l + 1) * T.pl.Ufan l k i = ∑ m ∈ Finset.Icc l k,
      T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i) ∧
    (∀ l k i, l ≤ k → ∀ m ∈ Finset.Icc l k, T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i ≤
      T.pl.psi0 (l + 1) * T.pl.Ufan l k i) ∧
    (∀ l' l k i, l' ≤ l → l ≤ k → T.pl.varpiS l' * T.pl.Ufan l k i ≤ T.pl.Ufan l k (i + 1)) ∧
    (∃ C : ℝ, ∀ i l, 1 ≤ l → ∑ l' ∈ Finset.range l, T.pl.varpiS l' ^ (i + 1) ≤
      C * T.pl.varpiS (l - 1) ^ (i + 1)) ∧
    (∀ a, ∃ C : ℝ, ∀ l k, l ≤ k → T.pl.Ufan l k a ≤ C * T.pl.varpiS l ^ a) ∧
    (∀ i, ∃ C : ℝ, ∀ k, ∑ l' ∈ Finset.range k,
      T.pl.varpiS l' * (T.pl.psi0 (l' + 1) * T.pl.Ufan l' k i) ≤ C)))
    (hconj : ∃ Mc : ℝ, 0 ≤ Mc ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l', l' ≤ lam →
        ContDiffOn ℝ ∞ (T.conjFactor l') (Icc a' b') ∧
        ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b') ∧
        Kit.Weight.Bdd Mc (fun i ↦ T.pl.Ufan lam k i) (a + 1) (T.conjFactor l') (Icc a' b') ∧
        Kit.Weight.Bdd (Mc * T.pl.sigmaFlat l') (fun i ↦ T.pl.Ufan lam k i) (a + 1)
          (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b'))
    (htilt' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l, l ≤ k →
      ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      |iteratedDerivWithin i (T.pl.tauTilt l) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc l k,
          T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i)
    (hshear' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l, l ≤ k →
          ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      |iteratedDerivWithin i (T.pl.Omega l) (Ici 0) t'| ≤ C * T.pl.sigmaFlat l * T.pl.Ufan l k i)
    (hlogA' : ∃ C : ℝ, ∀ i, 1 ≤ i → i ≤ a + 1 → ∀ k, 1 ≤ k → ∀ l, l ≤ k →
          ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      |iteratedDerivWithin i (fun x ↦ Real.log (T.pl.Agrad l x)) (Ici 0) t'| ≤ C * T.pl.Ufan l k i)
    (herr' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l', 1 ≤ l' → l' ≤ k →
      ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), T.pl.manStart (l' + 1) ≤ t' →
        ‖iteratedDerivWithin i (fun s ↦
          Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
            Layer.shearCLM (T.pl.xi l' s))
          (Ici 0) t'‖ ≤
            C * T.pl.psi0 (l' + 1) * T.pl.varpiS l' * T.pl.Ufan l' k i ∧
        ‖iteratedDerivWithin i (fun s ↦
          Reg.siteG T.pl l' s - T.pl.Theta l' s • T.pl.xi l' s) (Ici 0) t'‖ ≤
            C * T.pl.psi0 (l' + 1) ^ 2 * T.pl.Agrad l' t' * T.pl.Ufan l' k i ∧
        |iteratedDerivWithin i
            (fun s ↦ inner ℝ (‖T.pl.xi l' s‖⁻¹ • T.pl.xi l' s)
              ((Reg.siteD T.pl l' s) (perp (‖T.pl.xi l' s‖⁻¹ • T.pl.xi l' s)))) (Ici 0) t'| ≤
            C * T.pl.psi0 (l' + 1) ^ 3 * T.pl.varpiS l' * T.pl.Ufan l' k i) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
            b' < T.pl.t (k + 1) →
      (∀ l', l' ≤ k + 1 → ∀ y ∈ Icc a' b', T.pl.xiN l' y ≠ 0) ∧
      (∀ l', l' ≤ k → ContDiffOn ℝ ∞ (T.pl.tauTilt l') (Icc a' b') ∧
            ContDiffOn ℝ ∞ (T.pl.Omega l') (Icc a' b') ∧
        ContDiffOn ℝ ∞ (T.pl.Agrad l') (Icc a' b') ∧
            ContDiffOn ℝ ∞ (Reg.siteD T.pl l') (Icc a' b') ∧
        ContDiffOn ℝ ∞ (fun s ↦ Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
            Layer.shearCLM (T.pl.xi l' s)) (Icc a' b')) ∧
      Kit.Weight.SubMult M (fun i ↦ T.pl.Ufan lam k i) ∧ 1 ≤ T.pl.Ufan lam k 0 ∧
      (∀ l', l' ≤ lam → Kit.Weight.Bdd (M * T.pl.psi0 (l' + 1)) (fun i ↦ T.pl.Ufan lam k i) (a + 1)
            (T.pl.tauTilt l') (Icc a' b')) ∧
      (∀ l', lam ≤ l' → l' ≤ k →
        Kit.Weight.Bdd (M * T.pl.psi0 (lam + 1)) (fun i ↦ T.pl.Ufan lam k i) (a + 1)
            (T.pl.tauTilt l') (Icc a' b')) ∧
      (∀ l', l' ≤ lam → Kit.Weight.Bdd (M * T.pl.sigmaFlat l') (fun i ↦ T.pl.Ufan lam k i) (a + 1)
            (T.pl.Omega l') (Icc a' b')) ∧
      (∀ l', 1 ≤ l' → l' ≤ lam → l' ≤ k → (l' = k → T.pl.manStart (k + 1) ≤ a') → ∀ i j : Fin 2,
        Kit.Weight.Bdd (M * T.pl.psi0 (l' + 1) * T.pl.varpiS l') (fun i ↦ T.pl.Ufan lam k i) (a + 1)
          (fun s ↦
            inner ℝ (e i) ((Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
              Layer.shearCLM (T.pl.xi l' s)) (e j))) (Icc a' b')) ∧
      (∀ l', 1 ≤ l' → l' ≤ lam → l' ≤ k → (l' = k → T.pl.manStart (k + 1) ≤ a') →
        Kit.Weight.Bdd (M * T.pl.psi0 (l' + 1) ^ 3 * T.pl.varpiS l')
            (fun i ↦ T.pl.Ufan lam k i) (a + 1)
          (fun s ↦ inner ℝ (‖T.pl.xi l' s‖⁻¹ • T.pl.xi l' s)
            ((Reg.siteD T.pl l' s) (perp (‖T.pl.xi l' s‖⁻¹ • T.pl.xi l' s)))) (Icc a' b')) ∧
      (∀ l', 1 ≤ l' → l' ≤ lam → l' ≤ k → (l' = k → T.pl.manStart (k + 1) ≤ a') → ∀ j : Fin 2,
        Kit.Weight.Bdd (8 * M * T.pl.psi0 (l' + 1) ^ 2 * T.pl.Aflat l')
            (fun i ↦ T.pl.Ufan lam k i) (a + 1)
          (fun s ↦ inner ℝ (e j) (Reg.siteG T.pl l' s - T.pl.Theta l' s • T.pl.xi l' s))
            (Icc a' b')) ∧
      (∀ l', l' ≤ lam → ∀ m, m + 1 ≤ a + 1 → ∀ y ∈ Icc a' b',
        |iteratedDerivWithin m (derivWithin (fun x ↦ Real.log (T.pl.Agrad l' x)) (Icc a' b'))
            (Icc a' b') y| ≤
          M * T.pl.Ufan lam k (m + 1)) := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  obtain ⟨-, -, hpos, -, -, hU, hcur_eq, hterm, -⟩ := hcur
  have hman : ∀ l', 1 ≤ l' → T.pl.manStart (l' + 1) < T.pl.t (l' + 1) := fun l' hl' ↦ by
    obtain ⟨_, hrun⟩ := hT.run l' hl'; exact hrun.tD_gt.2
  have hold : ∀ k, 1 ≤ k → ∀ t' ∈ T.pl.I k, ∀ m, 1 ≤ m → m ≤ k → T.pl.IntervalL m (T.pl.tIn m) t' :=
    fun k hk t' ht m h1 h2 ↦ (hT.older k hk t' ht m h1 h2).1.L
  obtain ⟨Mc, -, hconj'⟩ := hconj
  obtain ⟨C5, h5⟩ := herr'
  obtain ⟨M₀, hM₀1, hM₀⟩ := SolutionConstruction.fan_kit_of_rows NStar T.pl hT.toCore hSF
    (fun l' s ↦ Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
      Layer.shearCLM (T.pl.xi l' s))
    (fun _ l' t' ↦ T.pl.manStart (l' + 1) ≤ t') (a + 1) hold
    (fun k _ ↦ fan_read1_ring_s_for_2_aux_xi_ne NStar Cr Cg K hK χ₀ hχ η T hT k)
    (fun k _ ↦ fan_read1_ring_s_for_2_aux_siteD_smooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ k)
    (fun k hk l' hl' a₂ b₂ ha hab hb ↦ by
      obtain ⟨a₀, ha₀, hsm, -⟩ := hfan.smooth k hk
      exact fan_read1_ring_s_for_2_aux_err_smooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ k l' hl' a₂ b₂
        ((hSF.t_strictMono.monotone hl').trans ha.le) hb.le
          ((hsm l' hl').1.mono (Icc_subset_Icc (by linarith) hb.le)) _
        (hconj' k hk k le_rfl a₂ b₂ ha hab hb l' hl').2.1)
    hpos hU hcur_eq hterm (let ⟨C, h⟩ := htilt'; ⟨C, fun i hi k hk l hl t' ht _ ↦
          h i hi k hk l hl t' ht⟩)
    (let ⟨C, h⟩ := hshear'; ⟨C, fun i hi k hk l hl t' ht _ ↦ h i hi k hk l hl t' ht⟩)
    (let ⟨C, h⟩ := hlogA'; ⟨C, fun i hi1 hi k hk l hl t' ht _ ↦ h i hi1 hi k hk l hl t' ht⟩)
    ⟨C5, fun i hi k hk l' h1 h2 t' ht _ hG ↦ (h5 i hi k hk l' h1 h2 t' ht hG).1⟩ hfan.smooth
  obtain ⟨M₁, hM₁1, hM₁⟩ :=
    SolutionConstruction.fan_read_cross_of_rows NStar T.pl hT.toCore hSF (a + 1) hold hman hpos hU
    (fun k _ ↦ fan_read1_ring_s_for_2_aux_cross_smooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ k)
    (fun k _ ↦ fan_read1_ring_s_for_2_aux_errG_smooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ k)
    hfan.smooth
    ⟨C5, fun i hi k hk l' h1 h2 t' ht hG ↦ (h5 i hi k hk l' h1 h2 t' ht hG).2⟩
  refine ⟨M₀ + M₁, by linarith, fun k hk lam hlam a' b' hka hab hbk ↦ ?_⟩
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := hM₀ k hk lam hlam a' b' hka hab hbk
  obtain ⟨rX, rG⟩ := hM₁ k hk lam hlam a' b' hka hab hbk
  have hle : M₀ ≤ M₀ + M₁ := by linarith
  have hle' : M₁ ≤ M₀ + M₁ := by linarith
  exact ⟨r1, r2, ⟨r3.pos, fun m n ↦
      (r3.mul_le m n).trans (mul_le_mul_of_nonneg_right hle (r3.pos _).le)⟩, r4,
    fun l' hl' ↦ (r5 l' hl').mono le_rfl (mul_le_mul_of_nonneg_right hle (hpos l').1.le) r3,
    fun l' h1' h2' ↦ (r6 l' h1' h2').mono le_rfl
      (mul_le_mul_of_nonneg_right hle (hpos lam).1.le) r3,
    fun l' hl' ↦ (r7 l' hl').mono le_rfl (mul_le_mul_of_nonneg_right hle (hpos l').2.2.le) r3,
    fun l' hl'1 hl' hl'k hg i j ↦
      (r8 l' hl'1 hl' hl'k (SolutionConstruction.manStart_le_of_window T.pl hSF
        hman hka hl'1 hl'k hg) i j).mono
      le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle (hpos l').1.le) (hpos l').2.1.le) r3,
    fun l' hl'1 hl' hl'k hg ↦ (rX l' hl'1 hl' hl'k hg).mono le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle' (pow_nonneg (hpos l').1.le 3)) (hpos l').2.1.le) r3,
    fun l' hl'1 hl' hl'k hg j ↦ (rG l' hl'1 hl' hl'k hg j).mono le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (hpos l').1.le 2))
        (hSF.A_pos l').le) r3,
    fun l' hl' m hm y hy ↦ (r9 l' hl' m hm y hy).trans
      (mul_le_mul_of_nonneg_right hle (r3.pos _).le)⟩

end SolutionConstruction
end Ring
end EulerBlowup
