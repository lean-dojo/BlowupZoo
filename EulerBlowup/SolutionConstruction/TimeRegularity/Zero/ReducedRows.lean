/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanStepSlow.Riccati
import EulerBlowup.SolutionConstruction.FanRing.ErrVBase.ConjFactor
import EulerBlowup.SolutionConstruction.FanRing.Exceptional.FanKit

public import EulerBlowup.SolutionConstruction.TimeRegularity.ForceRowsBase
import CAS.CEGA
import EulerBlowup.SolutionConstruction.FanRing.Induction

/-!
# Control, swirl and buoyancy rows at order zero

The control `ψ` and its first derivative are bounded on `[0, Tstar)` (`controlRows_ring_zero`), and
the conjugation factor and its product with `Omega` have weighted bounds of order `0`
(`conjOm_rows_zero`). The background swirl at the node `GamC` is smooth on each stage with
`GamC - Gbar0` of weighted bound `CG Gbar0` (`gamC_rows_ring`). From the closed form
`kappaEff = 2 r(node at birth) GamC / r(node)⁴`, `kappaEff - κc` has weighted bound `C`
(`kapEff_rows_ring`, `kapEff_rows_zero_ring`) and the buoyancy error `EOm` has weighted bound
`C σ_flat varpiS` (`eom_of_kap_ring`). `reducedRows_ring_zero` gives the fan bounds and the reduced
structure at order `1`.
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

/-- The control `ψ` and its first derivative are bounded on `[0, Tstar)`. -/
theorem controlRows_ring_zero (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T) :
    ∀ j' ≤ 1, ∃ ψbar : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar,
      |iteratedDerivWithin j' T.pl.ψ (Ici 0) t| ≤ ψbar := by
  intro j hj
  rcases Nat.lt_or_ge j 1 with h0 | h1
  · obtain rfl : j = 0 := by omega
    refine ⟨T.pl.Tstar, fun t ht ↦ ?_⟩
    rw [iteratedDerivWithin_zero]
    obtain ⟨n, htk⟩ := fanBridge_base_jointSmooth_aux_horizon NStar Cr Cg T hT t ht
    have hred := (hT.state (n + 1) (by omega)).1
    have hdiff : DifferentiableOn ℝ T.pl.ψ (Icc 0 (T.pl.t (n + 1))) :=
      hred.S9_smooth.differentiableOn (by simp)
    have hmvt := Convex.norm_image_sub_le_of_norm_derivWithin_le (𝕜 := ℝ) hdiff
      (fun x hx ↦ by simpa [Real.norm_eq_abs] using hred.S9_vel x hx)
        (convex_Icc 0 (T.pl.t (n + 1)))
      (left_mem_Icc.2 (ht.1.trans htk.le)) ⟨ht.1, htk.le⟩
    rw [hred.S9_rest.1, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, one_mul,
      abs_of_nonneg ht.1] at hmvt
    exact hmvt.trans ht.2.le
  · obtain rfl : j = 1 := by omega
    refine ⟨1, fun t ht ↦ ?_⟩
    rw [iteratedDerivWithin_one]
    obtain ⟨n, htk⟩ := fanBridge_base_jointSmooth_aux_horizon NStar Cr Cg T hT t ht
    have hred := (hT.state (n + 1) (by omega)).1
    have hv := hred.S9_vel t ⟨ht.1, htk.le⟩
    rwa [← Set.Ici_inter_Iic, derivWithin_inter (Iic_mem_nhds htk)] at hv

/-- The conjugation factor and its product with `Omega` are smooth on each stage with weighted
bounds of order `0`. -/
theorem conjOm_rows_zero (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (hfan : FanBoundsR T 0) :
    ∃ Mc : ℝ, 0 ≤ Mc ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
    b' < T.pl.t (k + 1) →
      ∀ l', l' ≤ lam →
        ContDiffOn ℝ ∞ (T.conjFactor l') (Icc a' b') ∧
        ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b') ∧
        Kit.Weight.Bdd Mc (fun m ↦ T.pl.Ufan lam k m) 0 (T.conjFactor l') (Icc a' b') ∧
        Kit.Weight.Bdd (Mc * T.pl.sigmaFlat l') (fun m ↦ T.pl.Ufan lam k m) 0
          (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b') := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hmonoT := hSF.t_strictMono.monotone
  obtain ⟨Cε, -, hjets⟩ := hT.jets
  have hσ0 : 0 < T.pl.sigmaFlat 0 := by
    unfold Tower.TowerData.sigmaFlat; exact Real.sqrt_pos.2 (mul_pos hT.kpos (hSF.A_pos 0))
  set Mc : ℝ := 7 * max 1 (Real.sqrt (κc * T.pl.base.A0) / T.pl.sigmaFlat 0) with hMc
  have hMc1 : 7 ≤ Mc := by
    rw [hMc]; nlinarith [le_max_left (1 : ℝ) (Real.sqrt (κc * T.pl.base.A0) / T.pl.sigmaFlat 0)]
  have hMc0 : 0 ≤ Mc := by linarith
  have he2 : Real.exp 1e-7 ≤ 2 := by cega
  refine ⟨Mc, hMc0, fun k hk lam hlam a' b' hak hab hbk l' hl' ↦ ?_⟩
  have hl'k : l' ≤ k := hl'.trans hlam
  have htl' : T.pl.t l' ≤ T.pl.t k := hmonoT hl'k
  have htIn : T.pl.tIn l' ≤ T.pl.t k := by
    change T.pl.t (l' - 1) ≤ T.pl.t k; exact hmonoT (by omega)
  have hk1T : T.pl.t (k + 1) < T.pl.Tstar := hSF.t_lt (k + 1)
  have hJ : ∀ y ∈ Icc a' b', T.pl.t k < y ∧ y < T.pl.t (k + 1) ∧ y < T.pl.Tstar := fun y hy ↦
    ⟨by linarith [hy.1], by linarith [hy.2], by linarith [hy.2]⟩
  have hnodeC : ContDiffOn ℝ ∞ (T.node l') (Icc a' b') :=
    (hΘ.node l').mono fun y hy ↦ ⟨htIn.trans (hJ y hy).1.le, (hJ y hy).2.2⟩
  have hconjC : ContDiffOn ℝ ∞ (T.conjFactor l') (Icc a' b') := by
    have h1 : ContDiffOn ℝ ∞ (fun s ↦ (T.node l' s) 1) (Icc a' b') :=
      contDiffOn_euclidean.1 hnodeC 1
    have hrad : ContDiffOn ℝ ∞ (fun s ↦ g.rad (T.node l' s)) (Icc a' b') := by
      change ContDiffOn ℝ ∞ (fun s ↦ g.r₀ + (T.node l' s) 1) (Icc a' b');
          exact contDiffOn_const.add h1
    change ContDiffOn ℝ ∞ (fun s ↦
        g.rad (T.node l' s) / g.rad (T.node l' (T.pl.tIn l'))) (Icc a' b')
    exact hrad.div_const _
  obtain ⟨a₀, ha₀, hsm, -⟩ := hfan.smooth k hk
  have hΩC : ContDiffOn ℝ ∞ (T.pl.Omega l') (Icc a' b') :=
    (hsm l' hl'k).2.1.mono (Icc_subset_Icc (by linarith) hbk.le)
  have hconj : ∀ y ∈ Icc a' b', |T.conjFactor l' y| ≤ 2 := by
    intro y hy
    obtain ⟨h1, h2⟩ := (hjets l' y (htl'.trans (hJ y hy).1.le) (hJ y hy).2.2).conj
    rw [abs_le]; constructor <;> linarith [Real.exp_pos (-1e-7)]
  have hOm : ∀ y ∈ Icc a' b', |T.pl.Omega l' y| ≤ (Mc / 2) * T.pl.sigmaFlat l' := by
    intro y hy
    rcases Nat.eq_zero_or_pos l' with h0 | hpos
    · subst h0
      have hΩ0 : T.pl.Omega 0 y = T.pl.Om0 y := by simp [Tower.TowerData.Omega]
      have hred : T.StateRed Cg (k + 1) := (hT.state (k + 1) (by omega)).1
      have h :=
        hred.abs_Om0_le y
            ⟨by linarith [(hJ y hy).1, (hSF.t_strictMono.monotone (Nat.zero_le k)), hSF.t_zero],
              (hJ y hy).2.1.le⟩
      rw [hΩ0]
      have hrat : Real.sqrt (κc * T.pl.base.A0) ≤
          max 1 (Real.sqrt (κc * T.pl.base.A0) / T.pl.sigmaFlat 0) * T.pl.sigmaFlat 0 := by
        have := le_max_right (1 : ℝ) (Real.sqrt (κc * T.pl.base.A0) / T.pl.sigmaFlat 0)
        calc Real.sqrt (κc * T.pl.base.A0) = (Real.sqrt (κc * T.pl.base.A0) / T.pl.sigmaFlat 0) *
              T.pl.sigmaFlat 0 := by
              grind
          _ ≤ _ := mul_le_mul_of_nonneg_right this hσ0.le
      calc |T.pl.Om0 y| ≤ 3.3 * Real.sqrt (κc * T.pl.base.A0) := h
        _ ≤ 3.3 * (max 1 (Real.sqrt (κc * T.pl.base.A0) / T.pl.sigmaFlat 0) * T.pl.sigmaFlat 0) :=
            mul_le_mul_of_nonneg_left hrat (by norm_num)
        _ ≤ (Mc / 2) * T.pl.sigmaFlat 0 := by
          rw [hMc]; nlinarith [hσ0.le,
              le_max_left (1 : ℝ) (Real.sqrt (κc * T.pl.base.A0) / T.pl.sigmaFlat 0)]
    · have hI : b' ∈ T.pl.I k := ⟨by linarith, hbk.le⟩
      have h :=
        ((hT.older k hk b' hI l' hpos hl'k).1.L.Omega_le y ⟨htIn.trans (hJ y hy).1.le, hy.2⟩
            (htl'.trans (hJ y hy).1.le))
      have hσ : 0 ≤ T.pl.sigmaFlat l' := Real.sqrt_nonneg _
      calc |T.pl.Omega l' y| ≤ 3.3 * T.pl.sigmaFlat l' := h
        _ ≤ (Mc / 2) * T.pl.sigmaFlat l' := mul_le_mul_of_nonneg_right (by linarith) hσ
  have hU1 : 1 ≤ T.pl.Ufan lam k 0 := by
    unfold Tower.TowerData.Ufan
    have hψ : ∀ m, 0 < T.pl.psi0 (m + 1) := fun m ↦
      ((Tower.schedule_sizes_ring _ T Cg (m + 1) (hT.state (m + 1) (by omega))).1
        (m + 1) (by omega) le_rfl).1
    rw [le_div_iff₀ (hψ lam), one_mul]
    simp only [pow_zero, mul_one]
    exact Finset.single_le_sum (f := fun m ↦ T.pl.psi0 (m + 1)) (fun m _ ↦ (hψ m).le)
        (Finset.mem_Icc.2 ⟨le_rfl, hlam⟩)
  refine ⟨hconjC, hconjC.mul hΩC, ?_, ?_⟩
  · intro m hm y hy
    obtain rfl : m = 0 := by omega
    rw [iteratedDerivWithin_zero]
    calc |T.conjFactor l' y| ≤ 2 := hconj y hy
      _ ≤ Mc * T.pl.Ufan lam k 0 := by nlinarith
  · intro m hm y hy
    obtain rfl : m = 0 := by omega
    rw [iteratedDerivWithin_zero, abs_mul]
    have hσ : 0 ≤ T.pl.sigmaFlat l' := Real.sqrt_nonneg _
    calc |T.conjFactor l' y| * |T.pl.Omega l' y| ≤ 2 * ((Mc / 2) * T.pl.sigmaFlat l') :=
          mul_le_mul (hconj y hy) (hOm y hy) (abs_nonneg _) (by norm_num)
      _ = Mc * T.pl.sigmaFlat l' * 1 := by ring
      _ ≤ Mc * T.pl.sigmaFlat l' * T.pl.Ufan lam k 0 :=
        mul_le_mul_of_nonneg_left hU1 (mul_nonneg hMc0 hσ)

/-- The background swirl equals `Gbar0` at every node. -/
private theorem gamC_rows_ring_s_asm_6_aux_GamBar_at_node (T : Tower.TowerData g κc Pr) {Cg : ℝ → ℝ}
    (hB : T.BaseOKRing Cg b)
    (m : ℕ) (τ' : ℝ) (hwf : (T.nbg m τ').WellFormed) (u : ℝ) (hu : u ∈ Icc (T.pl.tIn m) τ') :
    T.GamBar (T.node m u) = b.Gbar0 := by
  have hcl : max (min u τ') (T.pl.tIn m) = u := by rw [min_eq_left hu.2, max_eq_left hu.1]
  have hxc : (T.nbg m τ').xc u = T.node m u := by
    change T.node m (max (min u τ') (T.pl.tIn m)) + (u - max (min u τ') (T.pl.tIn m)) • _ =
        T.node m u
    rw [hcl, sub_self, zero_smul, add_zero]
  have hok : ‖T.node m u‖ ≤ g.R₀ / 2 := by
    have h := hwf.node_ok u hu
    rw [hxc] at h
    exact h
  rw [hB.GamBar_eq]
  change b.Gbar0 * b.η ‖T.node m u‖ = b.Gbar0
  rw [b.η_one _ hok, mul_one]

/-- The shifted background swirl `GamBarS` equals `Gbar0` at the relative node position. -/
private theorem gamC_rows_ring_s_asm_6_aux_GamBarS_at_nodeRel (T : Tower.TowerData g κc Pr)
    {Cg : ℝ → ℝ}
    (hB : T.BaseOKRing Cg b)
    (m : ℕ) (τ' : ℝ) (hwf : (T.nbg m τ').WellFormed) (u : ℝ) (hu : u ∈ Icc (T.pl.tIn m) τ') :
    T.GamBarS u (T.nodeRel m u) = b.Gbar0 := by
  have h := gamC_rows_ring_s_asm_6_aux_GamBar_at_node T hB m τ' hwf u hu
  change T.GamBar (T.xc u + T.nodeRel m u) = b.Gbar0
  have : T.xc u + T.nodeRel m u = T.node m u := by
    change T.xc u + (T.node m u - T.xc u) = T.node m u; abel
  rw [this, h]

/-- A finite sum of functions with weighted bounds `c i` is smooth with weighted bound `∑ c i`. -/
private theorem gamC_rows_ring_s_asm_4_aux_sumBdd {W : ℕ → ℝ} {n : ℕ} {a b : ℝ}
    (hab : a < b) (s : Finset ℕ)
    (f : ℕ → ℝ → ℝ) (c : ℕ → ℝ) (hs : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) (Icc a b))
    (hb : ∀ i ∈ s, Kit.Weight.Bdd (c i) W n (f i) (Icc a b)) :
    ContDiffOn ℝ ∞ (fun u ↦ ∑ i ∈ s, f i u) (Icc a b) ∧
      Kit.Weight.Bdd (∑ i ∈ s, c i) W n (fun u ↦ ∑ i ∈ s, f i u) (Icc a b) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using contDiffOn_const, fun m _ x _ ↦ ?_⟩
    simp only [Finset.sum_empty]
    have : iteratedDerivWithin m (fun _ : ℝ ↦ (0 : ℝ)) (Icc a b) x = 0 := by norm_num
    rw [this, abs_zero, zero_mul]
  | insert i s his ih =>
    obtain ⟨hsC, hsB⟩ := ih (fun i' hi' ↦ hs i' (Finset.mem_insert_of_mem hi')) (fun i' hi' ↦
        hb i' (Finset.mem_insert_of_mem hi'))
    have hiC := hs i (Finset.mem_insert_self _ _)
    have hiB := hb i (Finset.mem_insert_self _ _)
    refine ⟨?_, ?_⟩
    · have h := hiC.add hsC
      refine h.congr fun u _ ↦ ?_
      rw [Finset.sum_insert his]
    · have h := Kit.Weight.Bdd.add hab (hiC.of_le (by exact_mod_cast le_top))
          (hsC.of_le (by exact_mod_cast le_top)) hiB hsB
      rw [Finset.sum_insert his]
      exact fan_step_slow_aux_bdd_congr h (fun u _ ↦ by rw [Finset.sum_insert his])

/-- The background swirl at the node, `GamC`, is smooth on each stage and `GamC - Gbar0` has
weighted bound `CG Gbar0`. -/
theorem gamC_rows_ring (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (j : ℕ)
    (hθΓ : ∀ l : ℕ, (∑ i ∈ Finset.Ico 1 l, (T.pl.P i).thetaPark * T.gaugeL Cg i) ≤ b.Gbar0)
    (hnodeTh : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ lam → ∀ i, i < l →
        ContDiffOn ℝ ∞ (fun s ↦ T.pl.θL i s (T.nodeRel l s)) (Icc a' b') ∧
        Kit.Weight.Bdd (C * (T.pl.P i).thetaPark) (fun m ↦ T.pl.Ufan lam k m) (j + 1) (fun s ↦
          T.pl.θL i s (T.nodeRel l s)) (Icc a' b')) :
    ∃ CG : ℝ, 0 ≤ CG ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
    b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ lam →
        ContDiffOn ℝ ∞ (fun u ↦ (T.nbg l u).GamC u) (Icc a' b') ∧
        Kit.Weight.Bdd (CG * b.Gbar0) (fun m ↦ T.pl.Ufan lam k m) (j + 1) (fun u ↦
          (T.nbg l u).GamC u - b.Gbar0) (Icc a' b') := by
  obtain ⟨C, hC0, hN⟩ := hnodeTh
  have hθΓ' : ∀ l : ℕ, (∑ i ∈ Finset.Ico 1 l, (T.pl.P i).thetaPark) ≤ b.Gbar0 := by
    obtain ⟨h100, -, -, hlmono, -, -⟩ := junkRatio_eventually_ring_aux_ladder NStar Cr Cg T hT
    have hG1 : ∀ i, 1 ≤ i → 1 ≤ T.gaugeL Cg i := fun i hi ↦ by
      have hNm : T.pl.N i = (T.pl.P i).N := by simp [TowerData.N, show i ≠ 0 by omega]
      have hl1 : 1 ≤ Real.log ((T.pl.P i).N) := by
        rw [← hNm]; have := hlmono 1 i le_rfl hi; linarith
      unfold TowerData.gaugeL LayerParams.gauge
      exact Real.one_le_rpow hl1 (hΘ.cg _ (T.pl.P i).β_pos).le
    have hθ0 : ∀ i, 0 ≤ (T.pl.P i).thetaPark := fun i ↦ by
      unfold Layer.LayerParams.thetaPark
      exact Real.rpow_nonneg (by unfold Layer.LayerParams.N; exact (Real.exp_pos _).le) _
    intro l
    refine le_trans (Finset.sum_le_sum fun i hi ↦ ?_) (hθΓ l)
    exact le_mul_of_one_le_right (hθ0 i) (hG1 i (Finset.mem_Ico.1 hi).1)
  have hcur := SolutionConstruction.fan_currency NStar T.pl hT.toCore
  obtain ⟨CU, hCU⟩ := hcur.2.2.2.2.2.1
  refine ⟨C * (1 + |(T.pl.P 0).thetaPark| / b.Gbar0), by have := b.Gbar0_pos; positivity, ?_⟩
  intro k hk lam hlam a' b' ha hab hb l hl1 hl
  have hred' : ∀ k, 1 ≤ k → T.StateRed Cg k := fun k hk ↦ (hT.state k hk).1
  have hmono : Monotone T.pl.t := by
    intro a₁ b₁ hab₁
    rcases eq_or_lt_of_le hab₁ with h | h
    · rw [h]
    · exact ((hred' (b₁ + 1) (by omega)).t_mono (show a₁ ≤ b₁ + 1 by omega)
          (show b₁ ≤ b₁ + 1 by omega) h).le
  have htIn : T.pl.tIn l ≤ T.pl.t k := by unfold Tower.TowerData.tIn; exact hmono (by omega)
  have hIk1 : T.pl.t (k + 1) ∈ T.pl.I (k + 1) := ⟨le_rfl, hmono (Nat.le_succ _)⟩
  obtain ⟨-, -, hst, -, -⟩ := hT.older (k + 1) (by omega) (T.pl.t (k + 1)) hIk1 l hl1 (by omega)
  have hst' : T.StagePDEAtRing Cr l (T.pl.t (k + 1)) := hst
  obtain ⟨R, -, -, Kc, hH, -⟩ := hst'
  have hwf := hH.wf
  have hB := hT.base
  set f : ℝ → ℝ := fun u ↦ ∑ i ∈ Finset.range l, T.pl.θL i u (T.nodeRel l u)
  have hwin : ∀ u ∈ Icc a' b', u ∈ Icc (T.pl.tIn l) (T.pl.t (k + 1)) := fun u hu ↦
    ⟨htIn.trans (ha.le.trans hu.1), hu.2.trans hb.le⟩
  have hGamC : ∀ u ∈ Icc a' b', (T.nbg l u).GamC u = b.Gbar0 + f u := by
    intro u hu
    have hera := hwin u hu
    have hcl : max (min u u) (T.pl.tIn l) = u := by rw [min_self, max_eq_left hera.1]
    have h1 : (T.nbg l u).GamC u = T.GamFlat l u (T.nodeRel l u) := by
      change T.GamFlat l (min u u) (T.nodeRel l (max (min u u) (T.pl.tIn l)) + 0) = _
      rw [hcl, min_self, add_zero]
    rw [h1]
    unfold Tower.TowerData.GamFlat
    rw [gamC_rows_ring_s_asm_6_aux_GamBarS_at_nodeRel T hB l (T.pl.t (k + 1)) hwf u hera]
  have hsum := gamC_rows_ring_s_asm_4_aux_sumBdd hab (Finset.range l) (fun i u ↦
      T.pl.θL i u (T.nodeRel l u))
    (fun i ↦ C * (T.pl.P i).thetaPark) (fun i hi ↦
      (hN k hk lam hlam a' b' ha hab hb l hl1 hl i (Finset.mem_range.1 hi)).1)
    (fun i hi ↦ (hN k hk lam hlam a' b' ha hab hb l hl1 hl i (Finset.mem_range.1 hi)).2)
  obtain ⟨hfC, hfB⟩ := hsum
  refine ⟨(contDiffOn_const.add hfC).congr fun u hu ↦ hGamC u hu, ?_⟩
  have hconst : ∑ i ∈ Finset.range l, C * (T.pl.P i).thetaPark ≤
      C * (1 + |(T.pl.P 0).thetaPark| / b.Gbar0) * b.Gbar0 := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (show 0 < l by omega)]
    simp only [Nat.zero_add, ← Finset.mul_sum]
    have hG := b.Gbar0_pos
    have h1 : C * ∑ i ∈ Finset.Ico 1 l, (T.pl.P i).thetaPark ≤ C * b.Gbar0 :=
      mul_le_mul_of_nonneg_left (hθΓ' l) hC0
    have h2 : C * (T.pl.P 0).thetaPark ≤ C * |(T.pl.P 0).thetaPark| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hC0
    have h3 : C * (1 + |(T.pl.P 0).thetaPark| / b.Gbar0) * b.Gbar0 = C * |(T.pl.P 0).thetaPark| +
        C * b.Gbar0 := by
      grind
    rw [h3]; exact add_le_add h2 h1
  have hW0 : ∀ m, 0 ≤ T.pl.Ufan lam k m := fun m ↦ ((hCU lam k hlam).pos m).le
  intro m hm x hx
  have heq : iteratedDerivWithin m (fun u ↦ (T.nbg l u).GamC u - b.Gbar0) (Icc a' b') x =
      iteratedDerivWithin m f (Icc a' b') x :=
    iteratedDerivWithin_congr (fun u hu ↦ by
      show (T.nbg l u).GamC u - b.Gbar0 = f u; rw [hGamC u hu]; ring) hx
  rw [heq]
  exact (hfB m hm x hx).trans (mul_le_mul_of_nonneg_right hconst (hW0 m))

/-- A family of monotone bounds indexed by `j' ≤ n` has one common bound. -/
private theorem kapEff_rows_ring_aux_unif {P : ℕ → ℝ → Prop}
    (hmono : ∀ m X Y, X ≤ Y → P m X → P m Y) :
    ∀ n : ℕ, (∀ j' ≤ n, ∃ X : ℝ, P j' X) → ∃ X : ℝ, 0 ≤ X ∧ ∀ j' ≤ n, P j' X := by
  intro n
  induction n with
  | zero =>
    intro h
    obtain ⟨X, hX⟩ := h 0 le_rfl
    exact ⟨max X 0, le_max_right _ _, fun j' hj' ↦ by grind⟩
  | succ n ih =>
    intro h
    obtain ⟨X, hX0, hX⟩ := ih fun j' hj' ↦ h j' (by omega)
    obtain ⟨Y, hY⟩ := h (n + 1) le_rfl
    refine ⟨max X Y, hX0.trans (le_max_left _ _), fun j' hj' ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hj') with hlt | heq
    · exact hmono _ _ _ (le_max_left _ _) (hX j' (by omega))
    · subst heq; exact hmono _ _ _ (le_max_right _ _) hY

/-- Bounded derivatives of the centre give weighted bounds on its coordinates for weights at least
`1`. -/
private theorem kapEff_rows_ring_aux_comp_rows (xc : ℝ → R2) (Ts : ℝ) (n : ℕ)
    (hsm : ContDiffOn ℝ ∞ xc (Ico 0 Ts))
    (hx : ∀ j' ≤ n, ∃ X : ℝ, ∀ t ∈ Ico 0 Ts, ‖iteratedDerivWithin j' xc (Ici 0) t‖ ≤ X) :
    ∃ X : ℝ, 0 ≤ X ∧ ∀ a' b' : ℝ, 0 < a' → a' < b' → b' < Ts →
    ∀ (W : ℕ → ℝ), (∀ m, 1 ≤ W m) → ∀ i : Fin 2,
      ContDiffOn ℝ ∞ (fun s ↦ (xc s) i) (Icc a' b') ∧
      Kit.Weight.Bdd X W n (fun s ↦ (xc s) i) (Icc a' b') := by
  obtain ⟨X, hX0, hX⟩ := kapEff_rows_ring_aux_unif (P := fun m X ↦
      ∀ t ∈ Ico 0 Ts, ‖iteratedDerivWithin m xc (Ici 0) t‖ ≤ X)
    (fun m X Y hXY h t ht ↦ (h t ht).trans hXY) n hx
  refine ⟨X, hX0, fun a' b' ha' hab hb' W hW i ↦ ?_⟩
  have hsub : Icc a' b' ⊆ Ico 0 Ts := fun s hs ↦ ⟨ha'.le.trans hs.1, lt_of_le_of_lt hs.2 hb'⟩
  have hsmI : ContDiffOn ℝ ∞ xc (Icc a' b') := hsm.mono hsub
  have hL : (fun s ↦ (xc s) i) = fun s ↦ (EuclideanSpace.proj (𝕜 := ℝ) i : R2 →L[ℝ] ℝ) (xc s) := by
    funext s; rfl
  refine ⟨?_, fun m hm x hxI ↦ ?_⟩
  · rw [hL]; exact (EuclideanSpace.proj i).contDiff.comp_contDiffOn hsmI
  have hU := uniqueDiffOn_Icc hab
  have hcdw : ContDiffWithinAt ℝ m xc (Icc a' b') x := (hsmI x hxI).of_le (by exact_mod_cast le_top)
  rw [hL, Layer.timeRows_Xt_aux_clm (EuclideanSpace.proj (𝕜 := ℝ) i : R2 →L[ℝ] ℝ) hcdw hU hxI]
  have hxo : Ico 0 Ts ∈ 𝓝 x :=
    mem_nhds_iff.mpr ⟨Ioo 0 Ts, Ioo_subset_Ico_self, isOpen_Ioo,
      ⟨ha'.trans_le hxI.1, lt_of_le_of_lt hxI.2 hb'⟩⟩
  have hca : ContDiffAt ℝ (m : ℕ∞) xc x := ((hsm.of_le (by exact_mod_cast le_top)).contDiffAt hxo)
  have h1 : iteratedDerivWithin m xc (Icc a' b') x = iteratedDeriv m xc x :=
    iteratedDerivWithin_eq_iteratedDeriv hU hca hxI
  have h2 : iteratedDerivWithin m xc (Ici 0) x = iteratedDeriv m xc x :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hca (ha'.le.trans hxI.1)
  have hb := hX m hm x (hsub hxI)
  rw [h2, ← h1] at hb
  calc |(EuclideanSpace.proj (𝕜 := ℝ) i : R2 →L[ℝ] ℝ) (iteratedDerivWithin m xc (Icc a' b') x)|
      ≤ ‖iteratedDerivWithin m xc (Icc a' b') x‖ := by
        rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ i
    _ ≤ X := hb
    _ ≤ X * W m := le_mul_of_one_le_right hX0 (hW m)

/-- Closed form of the effective buoyancy: `kappaEff = 2 r(node at birth) GamC / r(node)⁴`. -/
private theorem kapEff_rows_ring_aux_closed (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (l : ℕ) (u : ℝ) (hu : T.pl.tIn l ≤ u) (huT : u < T.pl.Tstar) (hr : g.rad (T.node l u) ≠ 0) :
    kappaEff T l u = 2 * g.rad (T.node l (T.pl.tIn l)) * (T.nbg l u).GamC u *
      ((g.rad (T.node l u))⁻¹) ^ 4 := by
  have hxc : (T.nbg l u).xc u = T.node l u := by
    change T.node l (max (min u u) (T.pl.tIn l)) + (u - max (min u u) (T.pl.tIn l)) •
      derivWithin (T.node l) (Icc (T.pl.tIn l) u) (max (min u u) (T.pl.tIn l)) = T.node l u
    rw [min_self, max_eq_left hu]; simp
  have hexp : Real.exp (-((T.nbg l u).imu u)) =
      g.rad (T.node l (T.pl.tIn l)) * (g.rad (T.node l u))⁻¹ := by
    rw [Real.exp_neg, ← conjFactor_eq_exp_imu_fan NStar Cr Cg K hK χ₀ hχ η T hT l u u hu le_rfl huT]
    unfold Tower.TowerData.conjFactor
    rw [inv_div, div_eq_mul_inv]
  unfold kappaEff Layer.NodeBackground.kappaC Layer.NodeBackground.rc RingGeom.rc
  rw [hxc, hexp]
  field_simp

set_option maxHeartbeats 800000 in
-- 260593 heartbeats: 5 `nlinarith`, 9 `linarith`, 5 `positivity`; 220-line proof, 21-line statement
/-- `kappaEff - κc` is smooth on each stage with weighted bound `C` for the fan weights. -/
private theorem kapEff_rows_ring_aux_main (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (j : ℕ)
    (hxcRows : ∀ j' ≤ j + 1, ∃ X : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar,
      ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤ X)
    (hsiteRows : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → SiteRowsRing Cg T C k j)
    (hGamC : ∃ CG : ℝ, 0 ≤ CG ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ lam →
        ContDiffOn ℝ ∞ (fun u ↦ (T.nbg l u).GamC u) (Icc a' b') ∧
        Kit.Weight.Bdd (CG * b.Gbar0) (fun m ↦ T.pl.Ufan lam k m) (j + 1) (fun u ↦
          (T.nbg l u).GamC u - b.Gbar0) (Icc a' b')) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
    b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ lam →
        ContDiffOn ℝ ∞ (fun u ↦ kappaEff T l u - κc) (Icc a' b') ∧
        Kit.Weight.Bdd C (fun m ↦ T.pl.Ufan lam k m) (j + 1) (fun u ↦ kappaEff T l u - κc)
          (Icc a' b') := by
  have hκ := hT.kpos
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hr₀ := g.r₀_pos
  obtain ⟨thr4, Kc, hKc, hNring⟩ := hΘ.nring
  obtain ⟨_, hϖmono, hpos, -, -, ⟨M, hU⟩, -, hterm, -, -, -, -⟩ :=
    SolutionConstruction.fan_currency NStar T.pl hT.toCore
  have hnode : ∀ k i : ℕ, i ≤ k → ContDiffOn ℝ ∞ (T.node i) (Icc (T.pl.tIn i) (T.pl.t (k + 1))) :=
    fun k i _ ↦
    (hΘ.node i).mono fun u hu ↦ ⟨hu.1, lt_of_le_of_lt hu.2 (hSF.t_lt (k + 1))⟩
  have hxc : ∀ k, ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t (k + 1))) :=
    fun k ↦ (hT.state (k + 1) (by omega)).1.xc_smooth
  have hM0 : 0 ≤ M := (hU 0 0 le_rfl).K_pos.le
  obtain ⟨CG, hCG0, hG⟩ := hGamC
  obtain ⟨Xc, _, hXc⟩ := kapEff_rows_ring_aux_comp_rows T.xc T.pl.Tstar (j + 1) hΘ.xc hxcRows
  obtain ⟨Cs, hCs0, hS⟩ := hsiteRows
  obtain ⟨CR, hCR0, hR⟩ := fanBridge_conjFactor_rows_s_tr_4_aux_relShiftAll NStar Cr Cg K hK χ₀ hχ η
      T hT hΘ.nreg hΘ.crle hxc hnode
    j (j + 1) le_rfl Cs hCs0 (fun k hk l hl u hu huT htIn a ha1 han ↦ by
      have h := ((hS k hk).nodeRel l (Nat.le_succ_of_le hl) u hu huT htIn).2.1 hl a ha1 han
          (fun h ↦ by omega)
      rwa [max_eq_right hl] at h)
  have hϖ0 : 1 ≤ T.pl.varpiS 0 :=
    (fanBridge_errG_base_rows_s_for_2_aux_numerics NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hΘ.crle).2
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = |g.r₀| + (Xc + (g.r₀ + CR)) := ⟨_, rfl⟩
  obtain ⟨Rinv, hRinv0, hInv⟩ :=
    SolutionConstruction.fan_weight_inv M Q (g.r₀ / 2) (by positivity) (j + 1)
  obtain ⟨Kκ, hKκ⟩ : ∃ Kκ : ℝ, Kκ =
      |2 * (3 * g.r₀ / 2)| * (2 ^ (j + 1) * M *
        (2 ^ (j + 1) * M * (2 ^ (j + 1) * M * (2 ^ (j + 1) * M *
    (CG * b.Gbar0 + |b.Gbar0|) * Rinv) * Rinv) * Rinv) * Rinv) + |κc| := ⟨_, rfl⟩
  have hKκnn : 0 ≤ Kκ := by rw [hKκ]; have := b.Gbar0_pos; positivity
  refine ⟨Kκ, hKκnn, fun k hk lam hlam a' b' ha' hab hb' l hl hllam ↦ ?_⟩
  have hlk : l ≤ k := hllam.trans hlam
  have hWsub : Kit.Weight.SubMult M (fun i ↦ T.pl.Ufan lam k i) := hU lam k hlam
  have hWge1 : ∀ m, 1 ≤ T.pl.Ufan lam k m := by
    intro m
    have h1 := hterm lam k m hlam lam (Finset.mem_Icc.mpr ⟨le_rfl, hlam⟩)
    have hψ := (hpos lam).1
    have hϖ : 1 ≤ T.pl.varpiS lam := hϖ0.trans (hϖmono 0 lam (Nat.zero_le _))
    have : T.pl.varpiS lam ^ m ≤ T.pl.Ufan lam k m := le_of_mul_le_mul_left (by linarith) hψ
    exact (one_le_pow₀ hϖ).trans this
  have hW0 : 1 ≤ T.pl.Ufan lam k 0 := hWge1 0
  have htk1 : T.pl.t (k + 1) < T.pl.Tstar := hSF.t_lt (k + 1)
  have htl : T.pl.t l ≤ T.pl.t k := hSF.t_strictMono.monotone hlk
  have htIn : T.pl.tIn l ≤ T.pl.t k := (hSF.t_strictMono.monotone (Nat.sub_le l 1)).trans htl
  have ha0 : 0 < a' := by
    have := hSF.t_strictMono.monotone (Nat.zero_le k); rw [hSF.t_zero] at this; linarith
  have hmemI : ∀ u ∈ Icc a' b', T.pl.tIn l ≤ u ∧ u < T.pl.Tstar ∧ u ≤ T.pl.t (k + 1) := fun u hu ↦
    ⟨htIn.trans (ha'.le.trans hu.1), lt_of_le_of_lt hu.2 (hb'.le.trans_lt htk1), hu.2.trans hb'.le⟩
  have hI : T.pl.t (k + 1) ∈ T.pl.I k := ⟨hSF.t_strictMono.monotone (Nat.le_succ k), le_rfl⟩
  obtain ⟨hIL, -, -, -, -⟩ := hT.older k hk (T.pl.t (k + 1)) hI l hl hlk
  have hRl := (hT.state l hl).1
  obtain ⟨hβpos, hβle, -⟩ := hRl.beta_dyadic l l hl le_rfl le_rfl
  have hNl : T.pl.N l = (T.pl.P l).N := by simp [Tower.TowerData.N]; omega
  have hNpos : 0 < T.pl.N l := by rw [hNl]; exact Real.exp_pos _
  have hdist : ∀ u ∈ Icc (T.pl.tIn l) (T.pl.t (k + 1)), ‖T.nodeRel l u‖ ≤ g.r₀ / 16 := by
    intro u hu
    have hd := hIL.Lnode.dist u hu
    have hNR := (hNring _ hβpos hβle).trans ((hT.thresholds l hl).trans (le_of_eq hNl))
    rw [← hNl] at hNR
    obtain ⟨-, hAbs⟩ := Tower.nstarRing_spec thr4 Cg Kc (T.pl.P l).β (T.pl.N l) hβpos hβle
        (hΘ.cg _ hβpos) hNR
    have h9 := hAbs.abs9_dtot
    have h14 := hAbs.abs14
    have hP : T.gaugeL Cg l = Tower.gaugeP (Cg (T.pl.P l).β) (T.pl.N l) := by
      simp [Tower.TowerData.gaugeL, Layer.LayerParams.gauge, Tower.gaugeP, hNl]
    have hbL : T.betaL l = (T.pl.P l).β := rfl
    rw [hP, hbL] at hd
    have hlog1β : 0 ≤ Real.log (1 / (T.pl.P l).β) :=
      Real.log_nonneg (by rw [le_div_iff₀ hβpos]; linarith)
    have hlogN : (6400 : ℝ) ≤ Real.log (T.pl.N l) := by
      have h1 : 80 ≤ (T.pl.P l).β * Real.log (T.pl.N l) := by linarith
      by_contra hneg
      push Not at hneg
      have : (T.pl.P l).β * Real.log (T.pl.N l) < 1 / 80 * 6400 := by
        rcases lt_or_ge (Real.log (T.pl.N l)) 0 with _ | _
        · nlinarith
        · nlinarith
      linarith
    have hN16 : (16 : ℝ) ≤ T.pl.N l := by
      have := Real.add_one_le_exp (Real.log (T.pl.N l))
      rw [Real.exp_log hNpos] at this; linarith
    have hsplit : T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) =
        (T.pl.N l)⁻¹ * T.pl.N l ^ (-1 + 2 * (T.pl.P l).β) := by
      rw [show (-2 + 2 * (T.pl.P l).β) = -1 + (-1 + 2 * (T.pl.P l).β) by ring,
          Real.rpow_add hNpos, Real.rpow_neg_one]
    have hinv : (T.pl.N l)⁻¹ ≤ 16⁻¹ := inv_anti₀ (by norm_num) hN16
    calc ‖T.nodeRel l u‖ ≤ T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) * Tower.gaugeP (Cg (T.pl.P l).β)
          (T.pl.N l) := hd
      _ = (T.pl.N l)⁻¹ * (T.pl.N l ^ (-1 + 2 * (T.pl.P l).β) *
          Tower.gaugeP (Cg (T.pl.P l).β) (T.pl.N l)) := by
        grind
      _ ≤ (T.pl.N l)⁻¹ * g.r₀ :=
        mul_le_mul_of_nonneg_left (h9.trans (le_of_eq hKc.1)) (inv_nonneg.mpr hNpos.le)
      _ ≤ 16⁻¹ * g.r₀ := mul_le_mul_of_nonneg_right hinv hr₀.le
      _ = g.r₀ / 16 := by ring
  have hnear := (node_near_ring NStar Cr Cg thr4 Kc hKc hNring hΘ.cg T hT).2
  have hrad : ∀ u ∈ Icc (T.pl.tIn l) (T.pl.t (k + 1)), g.r₀ / 2 ≤ g.rad (T.node l u) ∧
      g.rad (T.node l u) ≤ 3 * g.r₀ / 2 := by
    intro u hu
    have hu0 : 0 ≤ u :=
      le_trans
          (by have := hSF.t_strictMono.monotone (Nat.zero_le (l - 1));
               rw [hSF.t_zero] at this; exact this) hu.1
    obtain ⟨hx, -, -, -⟩ := hnear u ⟨hu0, lt_of_le_of_lt hu.2 htk1⟩
    have hn := hdist u hu
    have hnode : T.node l u = T.xc u + T.nodeRel l u := by unfold Tower.TowerData.nodeRel; abel
    have h1 : |(T.node l u) 1| ≤ g.r₀ / 2 := by
      rw [hnode, PiLp.add_apply]
      have ha : |(T.xc u) 1| ≤ ‖T.xc u‖ := by
        have := PiLp.norm_apply_le (T.xc u) 1; rwa [Real.norm_eq_abs] at this
      have hb : |(T.nodeRel l u) 1| ≤ ‖T.nodeRel l u‖ := by
        have := PiLp.norm_apply_le (T.nodeRel l u) 1; rwa [Real.norm_eq_abs] at this
      have := abs_add_le ((T.xc u) 1) ((T.nodeRel l u) 1)
      nlinarith
    change g.r₀ / 2 ≤ g.r₀ + (T.node l u) 1 ∧ g.r₀ + (T.node l u) 1 ≤ 3 * g.r₀ / 2
    constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2]
  obtain ⟨hxcC, hxcB⟩ := hXc a' b' ha0 hab (hb'.trans htk1) (fun i ↦ T.pl.Ufan lam k i) hWge1 1
  obtain ⟨hrelC, hrelB⟩ := hR k hk lam hlam a' b' ha' hab hb' l hllam
  have hrelB' : Kit.Weight.Bdd (g.r₀ + CR) (fun i ↦ T.pl.Ufan lam k i) (j + 1)
      (fun s ↦ (T.nodeRel l s) 1) (Icc a' b') := by
    intro m hm x hx
    rcases Nat.eq_zero_or_pos m with h0 | hm1
    · subst h0
      rw [iteratedDerivWithin_zero]
      have hb : |(T.nodeRel l x) 1| ≤ ‖T.nodeRel l x‖ := by
        have := PiLp.norm_apply_le (T.nodeRel l x) 1; rwa [Real.norm_eq_abs] at this
      have := hdist x ⟨(hmemI x hx).1, (hmemI x hx).2.2⟩
      nlinarith
    · have := hrelB m hm1 hm x hx
      have hW' := hWge1 m
      nlinarith [(hWsub.pos m).le]
  have hradfun : (fun u ↦ g.rad (T.node l u)) = fun u ↦
      g.r₀ + ((T.xc u) 1 + (T.nodeRel l u) 1) := by
    funext u
    change g.r₀ + (T.node l u) 1 = _
    have : T.node l u = T.xc u + T.nodeRel l u := by unfold Tower.TowerData.nodeRel; abel
    rw [this, PiLp.add_apply]
  have hsumC : ContDiffOn ℝ ∞ (fun u ↦ (T.xc u) 1 + (T.nodeRel l u) 1) (Icc a' b') := hxcC.add hrelC
  have hradC : ContDiffOn ℝ ∞ (fun u ↦ g.rad (T.node l u)) (Icc a' b') := by
    rw [hradfun]; exact contDiffOn_const.add hsumC
  have hradB : Kit.Weight.Bdd Q (fun i ↦ T.pl.Ufan lam k i) (j + 1) (fun u ↦ g.rad (T.node l u))
      (Icc a' b') := by
    rw [hradfun, hQ]
    exact Kit.Weight.Bdd.add hab contDiffOn_const (hsumC.of_le (by exact_mod_cast le_top))
      (BoussinesqBlowup.SolutionConstruction.fan_step_slow_aux_rho_const hWsub hW0 g.r₀ (j + 1) _)
      (Kit.Weight.Bdd.add hab (hxcC.of_le (by exact_mod_cast le_top))
        (hrelC.of_le (by exact_mod_cast le_top)) hxcB hrelB')
  have hradδ : ∀ x ∈ Icc a' b', g.r₀ / 2 ≤ |g.rad (T.node l x)| := fun x hx ↦
    (hrad x ⟨(hmemI x hx).1, (hmemI x hx).2.2⟩).1.trans (le_abs_self _)
  have hrad0 : ∀ x ∈ Icc a' b', g.rad (T.node l x) ≠ 0 := fun x hx ↦ by
    exact (lt_of_lt_of_le (by positivity) (hrad x ⟨(hmemI x hx).1, (hmemI x hx).2.2⟩).1).ne'
  have hinvB : Kit.Weight.Bdd Rinv (fun i ↦ T.pl.Ufan lam k i) (j + 1) (fun u ↦
      (g.rad (T.node l u))⁻¹) (Icc a' b') :=
    hInv (fun i ↦ T.pl.Ufan lam k i) hWsub hW0 a' b' hab _ hradC hradδ hradB
  have hinvC : ContDiffOn ℝ ∞ (fun u ↦ (g.rad (T.node l u))⁻¹) (Icc a' b') := hradC.inv hrad0
  have hinvCn : ContDiffOn ℝ ((j + 1 : ℕ) : ℕ∞) (fun u ↦ (g.rad (T.node l u))⁻¹) (Icc a' b') :=
    hinvC.of_le (by exact_mod_cast le_top)
  have hp2 := Kit.Weight.Bdd.mul hab hWsub hinvCn hinvCn hinvB hinvB
  have hp3 := Kit.Weight.Bdd.mul hab hWsub (hinvCn.mul hinvCn) hinvCn hp2 hinvB
  have hp4 := Kit.Weight.Bdd.mul hab hWsub ((hinvCn.mul hinvCn).mul hinvCn) hinvCn hp3 hinvB
  have hpow4 :
      Kit.Weight.Bdd (2 ^ (j + 1) * M *
        (2 ^ (j + 1) * M * (2 ^ (j + 1) * M * Rinv * Rinv) * Rinv) * Rinv)
      (fun i ↦ T.pl.Ufan lam k i) (j + 1)
      (fun u ↦ ((g.rad (T.node l u))⁻¹) ^ 4) (Icc a' b') :=
    SolutionConstruction.fan_err_exceptional_aux_G_congr (fun x _ ↦ by ring) hp4
  have hpow4C : ContDiffOn ℝ ∞ (fun u ↦ ((g.rad (T.node l u))⁻¹) ^ 4) (Icc a' b') := hinvC.pow 4
  obtain ⟨hGc, hGb⟩ := hG k hk lam hlam a' b' ha' hab hb' l hl hllam
  have hGfull : Kit.Weight.Bdd (CG * b.Gbar0 + |b.Gbar0|) (fun i ↦ T.pl.Ufan lam k i) (j + 1)
      (fun u ↦ (T.nbg l u).GamC u) (Icc a' b') := by
    have h := Kit.Weight.Bdd.add hab ((hGc.sub contDiffOn_const).of_le (by exact_mod_cast le_top))
        contDiffOn_const hGb
      (BoussinesqBlowup.SolutionConstruction.fan_step_slow_aux_rho_const hWsub hW0 b.Gbar0 (j + 1)
        (Icc a' b'))
    exact SolutionConstruction.fan_err_exceptional_aux_G_congr (fun x _ ↦ by ring) h
  obtain ⟨κt, hκt⟩ : ∃ κt : ℝ → ℝ, κt = fun u ↦
      2 * g.rad (T.node l (T.pl.tIn l)) * (T.nbg l u).GamC u * ((g.rad (T.node l u))⁻¹) ^ 4 :=
    ⟨_, rfl⟩
  have hκtC : ContDiffOn ℝ ∞ κt (Icc a' b') := by
    rw [hκt]; exact (contDiffOn_const.mul hGc).mul hpow4C
  have hκtB :
      Kit.Weight.Bdd (|2 * g.rad (T.node l (T.pl.tIn l))| *
        (2 ^ (j + 1) * M * (CG * b.Gbar0 + |b.Gbar0|) *
      (2 ^ (j + 1) * M * (2 ^ (j + 1) * M * (2 ^ (j + 1) * M * Rinv * Rinv) * Rinv) * Rinv)))
        (fun i ↦ T.pl.Ufan lam k i) (j + 1) κt (Icc a' b') := by
    have h := Kit.Weight.Bdd.mul hab hWsub (hGc.of_le (by exact_mod_cast le_top))
        (hpow4C.of_le (by exact_mod_cast le_top)) hGfull hpow4
    have h2 := Kit.Weight.Bdd.const_mul hab (2 * g.rad (T.node l (T.pl.tIn l)))
      ((hGc.mul hpow4C).of_le (by exact_mod_cast le_top)) h
    rw [hκt]; exact SolutionConstruction.fan_err_exceptional_aux_G_congr (fun x _ ↦ by ring) h2
  have hradIn := hrad (T.pl.tIn l) ⟨le_rfl, htIn.trans (hSF.t_strictMono.monotone (Nat.le_succ k))⟩
  have hκtB' : Kit.Weight.Bdd (Kκ - |κc|) (fun i ↦ T.pl.Ufan lam k i) (j + 1) κt (Icc a' b') := by
    refine hκtB.mono le_rfl ?_ hWsub
    rw [hKκ, add_sub_cancel_right]
    have h1 : |2 * g.rad (T.node l (T.pl.tIn l))| ≤ |2 * (3 * g.r₀ / 2)| := by
      rw [abs_of_nonneg (by linarith [hradIn.1]), abs_of_nonneg (by positivity)];
          linarith [hradIn.2]
    have hRR : 0 ≤ 2 ^ (j + 1) * M * (CG * b.Gbar0 + |b.Gbar0|) *
        (2 ^ (j + 1) * M * (2 ^ (j + 1) * M * (2 ^ (j + 1) * M * Rinv * Rinv) * Rinv) * Rinv) := by
      have := b.Gbar0_pos; positivity
    calc |2 * g.rad (T.node l (T.pl.tIn l))| * (2 ^ (j + 1) * M * (CG * b.Gbar0 + |b.Gbar0|) *
          (2 ^ (j + 1) * M * (2 ^ (j + 1) * M * (2 ^ (j + 1) * M * Rinv * Rinv) * Rinv) * Rinv))
        ≤ |2 * (3 * g.r₀ / 2)| * (2 ^ (j + 1) * M * (CG * b.Gbar0 + |b.Gbar0|) *
          (2 ^ (j + 1) * M * (2 ^ (j + 1) * M * (2 ^ (j + 1) * M * Rinv * Rinv) * Rinv) * Rinv)) :=
          mul_le_mul_of_nonneg_right h1 hRR
      _ = _ := by ring
  have hEq : ∀ u ∈ Icc a' b', kappaEff T l u - κc = κt u - κc := fun u hu ↦ by
    rw [hκt, kapEff_rows_ring_aux_closed NStar Cr Cg K hK χ₀ hχ η T hT l u (hmemI u hu).1
        (hmemI u hu).2.1 (hrad0 u hu)]
  have hdiffC : ContDiffOn ℝ ∞ (fun u ↦ κt u - κc) (Icc a' b') := hκtC.sub contDiffOn_const
  have hdiffB : Kit.Weight.Bdd Kκ (fun i ↦ T.pl.Ufan lam k i) (j + 1) (fun u ↦ κt u - κc)
      (Icc a' b') := by
    have h := Kit.Weight.Bdd.add hab (hκtC.of_le (by exact_mod_cast le_top)) contDiffOn_const hκtB'
      (BoussinesqBlowup.SolutionConstruction.fan_step_slow_aux_rho_const hWsub hW0 (-κc) (j + 1)
        (Icc a' b'))
    rw [abs_neg, sub_add_cancel] at h
    exact SolutionConstruction.fan_err_exceptional_aux_G_congr (fun x _ ↦ by ring) h
  refine ⟨hdiffC.congr hEq, SolutionConstruction.fan_err_exceptional_aux_G_congr hEq hdiffB⟩

/-- The effective buoyancy rows: `kappaEff - κc` is smooth on each stage with weighted bound `C` for
the fan weights. -/
theorem kapEff_rows_ring (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (j : ℕ)
    (X : ℕ → ℝ)
    (hxcRows : ∀ j' ≤ j + 1, ∀ t ∈ Ico 0 T.pl.Tstar, ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤ X j')
    (hsiteRows : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → SiteRowsRing Cg T C k j)
    (hGamC : ∃ CG : ℝ, 0 ≤ CG ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ lam →
        ContDiffOn ℝ ∞ (fun u ↦ (T.nbg l u).GamC u) (Icc a' b') ∧
        Kit.Weight.Bdd (CG * b.Gbar0) (fun m ↦ T.pl.Ufan lam k m) (j + 1) (fun u ↦
          (T.nbg l u).GamC u - b.Gbar0) (Icc a' b')) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
    b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ lam →
        ContDiffOn ℝ ∞ (fun u ↦ kappaEff T l u - κc) (Icc a' b') ∧
        Kit.Weight.Bdd C (fun m ↦ T.pl.Ufan lam k m) (j + 1) (fun u ↦ kappaEff T l u - κc)
          (Icc a' b') := by
  exact kapEff_rows_ring_aux_main NStar Cr Cg K hK χ₀ hχ η T hT hΘ j (fun j' hj' ↦
      ⟨X j', hxcRows j' hj'⟩) hsiteRows hGamC

/-- The effective buoyancy rows at order `0`. -/
theorem kapEff_rows_zero_ring (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hGam0 : ∃ CG : ℝ, 0 ≤ CG ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ lam →
        ContDiffOn ℝ ∞ (fun u ↦ (T.nbg l u).GamC u) (Icc a' b') ∧
        ∀ u ∈ Icc a' b', |(T.nbg l u).GamC u| ≤ CG * b.Gbar0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
    b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ lam →
        ContDiffOn ℝ ∞ (fun u ↦ kappaEff T l u - κc) (Icc a' b') ∧
        Kit.Weight.Bdd C (fun m ↦ T.pl.Ufan lam k m) 0 (fun u ↦ kappaEff T l u - κc)
          (Icc a' b') := by
  have hκ := hT.kpos
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hr₀ := g.r₀_pos
  obtain ⟨thr4, Kc, hKc, hNring⟩ := hΘ.nring
  obtain ⟨_, hϖmono, hpos, -, -, -, -, hterm, -, -, -, -⟩ :=
    SolutionConstruction.fan_currency NStar T.pl hT.toCore
  obtain ⟨CG, hCG0, hG⟩ := hGam0
  have hϖ0 : 1 ≤ T.pl.varpiS 0 :=
    (fanBridge_errG_base_rows_s_for_2_aux_numerics NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hΘ.crle).2
  refine ⟨2 * (3 * g.r₀ / 2) * (CG * b.Gbar0) * (2 / g.r₀) ^ 4 + κc,
      by have := b.Gbar0_pos; positivity,
    fun k hk lam hlam a' b' ha' hab hb' l hl hllam ↦ ?_⟩
  have hlk : l ≤ k := hllam.trans hlam
  have hWge1 : ∀ m, 1 ≤ T.pl.Ufan lam k m := by
    intro m
    have h1 := hterm lam k m hlam lam (Finset.mem_Icc.mpr ⟨le_rfl, hlam⟩)
    have hψ := (hpos lam).1
    have hϖ : 1 ≤ T.pl.varpiS lam := hϖ0.trans (hϖmono 0 lam (Nat.zero_le _))
    have : T.pl.varpiS lam ^ m ≤ T.pl.Ufan lam k m := le_of_mul_le_mul_left (by linarith) hψ
    exact (one_le_pow₀ hϖ).trans this
  have htk1 : T.pl.t (k + 1) < T.pl.Tstar := hSF.t_lt (k + 1)
  have htl : T.pl.t l ≤ T.pl.t k := hSF.t_strictMono.monotone hlk
  have htIn : T.pl.tIn l ≤ T.pl.t k := (hSF.t_strictMono.monotone (Nat.sub_le l 1)).trans htl
  have hmemI : ∀ u ∈ Icc a' b', T.pl.tIn l ≤ u ∧ u < T.pl.Tstar ∧ u ≤ T.pl.t (k + 1) := fun u hu ↦
    ⟨htIn.trans (ha'.le.trans hu.1), lt_of_le_of_lt hu.2 (hb'.le.trans_lt htk1), hu.2.trans hb'.le⟩
  have hI : T.pl.t (k + 1) ∈ T.pl.I k := ⟨hSF.t_strictMono.monotone (Nat.le_succ k), le_rfl⟩
  obtain ⟨hIL, -, -, -, -⟩ := hT.older k hk (T.pl.t (k + 1)) hI l hl hlk
  have hRl := (hT.state l hl).1
  obtain ⟨hβpos, hβle, -⟩ := hRl.beta_dyadic l l hl le_rfl le_rfl
  have hNl : T.pl.N l = (T.pl.P l).N := by simp [Tower.TowerData.N]; omega
  have hNpos : 0 < T.pl.N l := by rw [hNl]; exact Real.exp_pos _
  have hdist : ∀ u ∈ Icc (T.pl.tIn l) (T.pl.t (k + 1)), ‖T.nodeRel l u‖ ≤ g.r₀ / 16 := by
    intro u hu
    have hd := hIL.Lnode.dist u hu
    have hNR := (hNring _ hβpos hβle).trans ((hT.thresholds l hl).trans (le_of_eq hNl))
    rw [← hNl] at hNR
    obtain ⟨-, hAbs⟩ := Tower.nstarRing_spec thr4 Cg Kc (T.pl.P l).β (T.pl.N l) hβpos hβle
        (hΘ.cg _ hβpos) hNR
    have h9 := hAbs.abs9_dtot
    have h14 := hAbs.abs14
    have hP : T.gaugeL Cg l = Tower.gaugeP (Cg (T.pl.P l).β) (T.pl.N l) := by
      simp [Tower.TowerData.gaugeL, Layer.LayerParams.gauge, Tower.gaugeP, hNl]
    have hbL : T.betaL l = (T.pl.P l).β := rfl
    rw [hP, hbL] at hd
    have hlog1β : 0 ≤ Real.log (1 / (T.pl.P l).β) :=
      Real.log_nonneg (by rw [le_div_iff₀ hβpos]; linarith)
    have hlogN : (6400 : ℝ) ≤ Real.log (T.pl.N l) := by
      have h1 : 80 ≤ (T.pl.P l).β * Real.log (T.pl.N l) := by linarith
      by_contra hneg
      push Not at hneg
      have : (T.pl.P l).β * Real.log (T.pl.N l) < 1 / 80 * 6400 := by
        rcases lt_or_ge (Real.log (T.pl.N l)) 0 with _ | _
        · nlinarith
        · nlinarith
      linarith
    have hN16 : (16 : ℝ) ≤ T.pl.N l := by
      have := Real.add_one_le_exp (Real.log (T.pl.N l))
      rw [Real.exp_log hNpos] at this; linarith
    have hsplit : T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) =
        (T.pl.N l)⁻¹ * T.pl.N l ^ (-1 + 2 * (T.pl.P l).β) := by
      rw [show (-2 + 2 * (T.pl.P l).β) = -1 + (-1 + 2 * (T.pl.P l).β) by ring,
          Real.rpow_add hNpos, Real.rpow_neg_one]
    have hinv : (T.pl.N l)⁻¹ ≤ 16⁻¹ := inv_anti₀ (by norm_num) hN16
    calc ‖T.nodeRel l u‖ ≤ T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) * Tower.gaugeP (Cg (T.pl.P l).β)
          (T.pl.N l) := hd
      _ = (T.pl.N l)⁻¹ * (T.pl.N l ^ (-1 + 2 * (T.pl.P l).β) *
          Tower.gaugeP (Cg (T.pl.P l).β) (T.pl.N l)) := by
        grind
      _ ≤ (T.pl.N l)⁻¹ * g.r₀ :=
        mul_le_mul_of_nonneg_left (h9.trans (le_of_eq hKc.1)) (inv_nonneg.mpr hNpos.le)
      _ ≤ 16⁻¹ * g.r₀ := mul_le_mul_of_nonneg_right hinv hr₀.le
      _ = g.r₀ / 16 := by ring
  have hnear := (node_near_ring NStar Cr Cg thr4 Kc hKc hNring hΘ.cg T hT).2
  have hrad : ∀ u ∈ Icc (T.pl.tIn l) (T.pl.t (k + 1)), g.r₀ / 2 ≤ g.rad (T.node l u) ∧
      g.rad (T.node l u) ≤ 3 * g.r₀ / 2 := by
    intro u hu
    have hu0 : 0 ≤ u :=
      le_trans
          (by have := hSF.t_strictMono.monotone (Nat.zero_le (l - 1));
               rw [hSF.t_zero] at this; exact this) hu.1
    obtain ⟨hx, -, -, -⟩ := hnear u ⟨hu0, lt_of_le_of_lt hu.2 htk1⟩
    have hn := hdist u hu
    have hnode : T.node l u = T.xc u + T.nodeRel l u := by unfold Tower.TowerData.nodeRel; abel
    have h1 : |(T.node l u) 1| ≤ g.r₀ / 2 := by
      rw [hnode, PiLp.add_apply]
      have ha : |(T.xc u) 1| ≤ ‖T.xc u‖ := by
        have := PiLp.norm_apply_le (T.xc u) 1; rwa [Real.norm_eq_abs] at this
      have hb : |(T.nodeRel l u) 1| ≤ ‖T.nodeRel l u‖ := by
        have := PiLp.norm_apply_le (T.nodeRel l u) 1; rwa [Real.norm_eq_abs] at this
      have := abs_add_le ((T.xc u) 1) ((T.nodeRel l u) 1)
      nlinarith
    change g.r₀ / 2 ≤ g.r₀ + (T.node l u) 1 ∧ g.r₀ + (T.node l u) 1 ≤ 3 * g.r₀ / 2
    constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2]
  have hrad0 : ∀ x ∈ Icc a' b', g.rad (T.node l x) ≠ 0 := fun x hx ↦ by grind
  obtain ⟨hGC, hGB⟩ := hG k hk lam hlam a' b' ha' hab hb' l hl hllam
  have hnodeC : ContDiffOn ℝ ∞ (T.node l) (Icc a' b') :=
    (hΘ.node l).mono fun u hu ↦ ⟨(hmemI u hu).1, (hmemI u hu).2.1⟩
  have hnode1 : ContDiffOn ℝ ∞ (fun u ↦ (T.node l u) 1) (Icc a' b') :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hnodeC
  have hradC : ContDiffOn ℝ ∞ (fun u ↦ g.rad (T.node l u)) (Icc a' b') :=
    (contDiffOn_const.add hnode1).congr fun u _ ↦ rfl
  have hinvC : ContDiffOn ℝ ∞ (fun u ↦ (g.rad (T.node l u))⁻¹) (Icc a' b') := hradC.inv hrad0
  have hκtC : ContDiffOn ℝ ∞ (fun u ↦
      2 * g.rad (T.node l (T.pl.tIn l)) * (T.nbg l u).GamC u * ((g.rad (T.node l u))⁻¹) ^ 4)
      (Icc a' b') :=
    (contDiffOn_const.mul hGC).mul (hinvC.pow 4)
  have hEq : ∀ u ∈ Icc a' b', kappaEff T l u - κc =
      2 * g.rad (T.node l (T.pl.tIn l)) * (T.nbg l u).GamC u * ((g.rad (T.node l u))⁻¹) ^ 4 - κc :=
        fun u hu ↦ by
    rw [kapEff_rows_ring_aux_closed NStar Cr Cg K hK χ₀ hχ η T hT l u (hmemI u hu).1
        (hmemI u hu).2.1 (hrad0 u hu)]
  refine ⟨(hκtC.sub contDiffOn_const).congr hEq, fun m hm x hx ↦ ?_⟩
  obtain rfl : m = 0 := Nat.le_zero.mp hm
  rw [iteratedDerivWithin_zero, hEq x hx]
  have hradIn := hrad (T.pl.tIn l) ⟨le_rfl, htIn.trans (hSF.t_strictMono.monotone (Nat.le_succ k))⟩
  have hrx := hrad x ⟨(hmemI x hx).1, (hmemI x hx).2.2⟩
  have hGx : |(T.nbg l x).GamC x| ≤ CG * b.Gbar0 := hGB x hx
  have hinvx : (g.rad (T.node l x))⁻¹ ≤ 2 / g.r₀ := by
    rw [div_eq_mul_inv, show (2 : ℝ) * g.r₀⁻¹ = (g.r₀ / 2)⁻¹ by rw [inv_div]; ring]
    exact inv_anti₀ (by positivity) hrx.1
  have hinv0 : 0 ≤ (g.rad (T.node l x))⁻¹ := inv_nonneg.mpr (by linarith [hrx.1])
  have hpow : ((g.rad (T.node l x))⁻¹) ^ 4 ≤ (2 / g.r₀) ^ 4 := pow_le_pow_left₀ hinv0 hinvx 4
  have hGb0 : 0 ≤ CG * b.Gbar0 := mul_nonneg hCG0 b.Gbar0_pos.le
  have hmain : |2 * g.rad (T.node l (T.pl.tIn l)) * (T.nbg l x).GamC x *
      ((g.rad (T.node l x))⁻¹) ^ 4| ≤
      2 * (3 * g.r₀ / 2) * (CG * b.Gbar0) * (2 / g.r₀) ^ 4 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (by linarith [hradIn.1] : 0 ≤ g.rad (T.node l (T.pl.tIn l))),
      abs_of_nonneg (pow_nonneg hinv0 4)]
    gcongr
    · exact hradIn.2
  have hW := hWge1 0
  calc |2 * g.rad (T.node l (T.pl.tIn l)) * (T.nbg l x).GamC x * ((g.rad (T.node l x))⁻¹) ^ 4 - κc|
      ≤ |2 * g.rad (T.node l (T.pl.tIn l)) * (T.nbg l x).GamC x * ((g.rad (T.node l x))⁻¹) ^ 4| +
        |κc| := abs_sub _ _
    _ ≤ 2 * (3 * g.r₀ / 2) * (CG * b.Gbar0) * (2 / g.r₀) ^ 4 + κc := by rw [abs_of_pos hκ]; linarith
    _ ≤ (2 * (3 * g.r₀ / 2) * (CG * b.Gbar0) * (2 / g.r₀) ^ 4 + κc) * T.pl.Ufan lam k 0 :=
        le_mul_of_one_le_right (by have := b.Gbar0_pos; positivity) hW

/-- The buoyancy error `EOm` is smooth on each stage with weighted bound `C σ_flat varpiS`, from the
rows of `kappaEff`. -/
theorem eom_of_kap_ring (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (n : ℕ) (hfan : FanBoundsR T n)
    (hKap : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ lam →
        ContDiffOn ℝ ∞ (fun u ↦ kappaEff T l u - κc) (Icc a' b') ∧
        Kit.Weight.Bdd C (fun m ↦ T.pl.Ufan lam k m) n (fun u ↦ kappaEff T l u - κc) (Icc a' b')) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
    b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ lam →
        ContDiffOn ℝ ∞ (EOm T l) (Icc a' b') ∧
        Kit.Weight.Bdd (C * T.pl.sigmaFlat l * T.pl.varpiS l) (fun m ↦ T.pl.Ufan lam k m) n
          (EOm T l) (Icc a' b') := by
  have hκ := hT.kpos
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hcur := SolutionConstruction.fan_currency NStar T.pl hT.toCore
  obtain ⟨hψmono, _, hpos, ⟨Cσ, hσ⟩, -, -, -, _, -, -, -, -⟩ :=
    SolutionConstruction.fan_currency NStar T.pl hT.toCore
  have hCσ : 0 < Cσ := by
    have h := (hσ 0).1
    obtain ⟨hψ0, hϖ0', hσ0⟩ := hpos 0
    by_contra hneg
    push Not at hneg
    nlinarith [mul_pos hσ0 hψ0]
  have hnode : ∀ k i : ℕ, i ≤ k → ContDiffOn ℝ ∞ (T.node i) (Icc (T.pl.tIn i) (T.pl.t (k + 1))) :=
    fun k i _ ↦
    (hΘ.node i).mono fun u hu ↦ ⟨hu.1, lt_of_le_of_lt hu.2 (hSF.t_lt (k + 1))⟩
  obtain ⟨M, hM1, hkit⟩ := fan_kit_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ hnode n hfan hcur
  have hM0 : 0 ≤ M := by linarith
  obtain ⟨CK, hCK0, hKapR⟩ := hKap
  obtain ⟨F1, hF1⟩ : ∃ F1 : ℝ, F1 = M * T.pl.psi0 (0 + 1) := ⟨_, rfl⟩
  obtain ⟨cS, hcS⟩ : ∃ cS : ℝ, cS = (F1 + 1) * (2 ^ n * M * (F1 ^ 2 + 1) + 1) ^ n := ⟨_, rfl⟩
  obtain ⟨cA, hcA⟩ : ∃ cA : ℝ, cA = (2 ^ n * M * M + 1) ^ n := ⟨_, rfl⟩
  obtain ⟨C0, hC0⟩ : ∃ C0 : ℝ, C0 = 2 ^ n * M * (2 ^ n * M * CK * (8 * cA)) * (M * cS) := ⟨_, rfl⟩
  have hF1nn : 0 ≤ F1 := by rw [hF1]; have := (hpos 0).1; positivity
  have hcSnn : 0 ≤ cS := by rw [hcS]; positivity
  have hcAnn : 0 ≤ cA := by rw [hcA]; positivity
  have hC0nn : 0 ≤ C0 := by rw [hC0]; positivity
  refine ⟨C0 * Cσ / κc, by positivity, fun k hk lam hlam a' b' ha' hab hb' l hl hllam ↦ ?_⟩
  have hlk : l ≤ k := hllam.trans hlam
  obtain ⟨-, hsmooth, hWsub, hW0, hτ1, -, -, -, hlogA⟩ := hkit k hk lam hlam a' b' ha' hab hb'
  have htk1 : T.pl.t (k + 1) < T.pl.Tstar := hSF.t_lt (k + 1)
  have htl : T.pl.t l ≤ T.pl.t k := hSF.t_strictMono.monotone hlk
  have htIn : T.pl.tIn l ≤ T.pl.t k := (hSF.t_strictMono.monotone (Nat.sub_le l 1)).trans htl
  have hmemI : ∀ u ∈ Icc a' b', T.pl.tIn l ≤ u ∧ u < T.pl.Tstar ∧ u ≤ T.pl.t (k + 1) := fun u hu ↦
    ⟨htIn.trans (ha'.le.trans hu.1), lt_of_le_of_lt hu.2 (hb'.le.trans_lt htk1), hu.2.trans hb'.le⟩
  have hI : T.pl.t (k + 1) ∈ T.pl.I k := ⟨hSF.t_strictMono.monotone (Nat.le_succ k), le_rfl⟩
  obtain ⟨hIL, -, -, -, -⟩ := hT.older k hk (T.pl.t (k + 1)) hI l hl hlk
  obtain ⟨hdiffC, hdiffB⟩ := hKapR k hk lam hlam a' b' ha' hab hb' l hl hllam
  obtain ⟨hτC, -, hAC, -, -⟩ := hsmooth l hlk
  have hwin : ∀ x ∈ Icc a' b', T.pl.Aflat l / 2 ≤ T.pl.Agrad l x ∧
      T.pl.Agrad l x ≤ 8 * T.pl.Aflat l := fun x hx ↦
    hIL.L.A_window x ⟨(hmemI x hx).1, (hmemI x hx).2.2⟩ (htl.trans (ha'.le.trans hx.1))
  have hAflat : 0 < T.pl.Aflat l := hSF.A_pos l
  obtain ⟨hAB, -⟩ := SolutionConstruction.fan_step_logA_aux_Arow hab hWsub hW0 hAC
      (by positivity : 0 < T.pl.Aflat l / 2) hwin hM0 n
    (hlogA l hllam)
  have hτB :=
    (SolutionConstruction.fan_kit_aux_sincos hab hWsub hW0 hτC
      (by have := (hpos l).1; positivity) n (hτ1 l hllam)).1
  have hsinC : ContDiffOn ℝ ∞ (fun u ↦ Real.sin (T.pl.tauTilt l u)) (Icc a' b') :=
    Real.contDiff_sin.comp_contDiffOn hτC
  have hψle : T.pl.psi0 (l + 1) ≤ T.pl.psi0 (0 + 1) := hψmono 0 l (Nat.zero_le _)
  have hFl0 : 0 ≤ M * T.pl.psi0 (l + 1) := by have := (hpos l).1; positivity
  have hτB' : Kit.Weight.Bdd (M * T.pl.psi0 (l + 1) * cS) (fun i ↦ T.pl.Ufan lam k i) n (fun u ↦
      Real.sin (T.pl.tauTilt l u)) (Icc a' b') := by
    refine hτB.mono le_rfl (mul_le_mul_of_nonneg_left ?_ hFl0) hWsub
    have hle : M * T.pl.psi0 (l + 1) ≤ F1 := by rw [hF1]; exact mul_le_mul_of_nonneg_left hψle hM0
    rw [hcS]
    apply mul_le_mul (by linarith) _ (by positivity) (by rw [hF1]; have := (hpos 0).1; positivity)
    apply pow_le_pow_left₀ (by positivity)
    gcongr
  have hP1 := Kit.Weight.Bdd.mul hab hWsub (hdiffC.of_le (by exact_mod_cast le_top))
      (hAC.of_le (by exact_mod_cast le_top)) hdiffB hAB
  have hP2 := Kit.Weight.Bdd.mul hab hWsub ((hdiffC.mul hAC).of_le (by exact_mod_cast le_top))
      (hsinC.of_le (by exact_mod_cast le_top)) hP1 hτB'
  have hEOmEq : ∀ u ∈ Icc a' b', EOm T l u = (kappaEff T l u - κc) * T.pl.Agrad l u *
      Real.sin (T.pl.tauTilt l u) := fun u _ ↦ rfl
  refine ⟨?_, ?_⟩
  · exact ((hdiffC.mul hAC).mul hsinC).congr hEOmEq
  · refine SolutionConstruction.fan_err_exceptional_aux_G_congr hEOmEq (hP2.mono le_rfl ?_ hWsub)
    have hσl := (hσ l).1
    have hσpos := (hpos l).2.2
    have hsq : T.pl.sigmaFlat l ^ 2 = κc * T.pl.Aflat l := by
      unfold Tower.TowerData.sigmaFlat; rw [Real.sq_sqrt (by positivity)]
    have hkey : T.pl.Aflat l * T.pl.psi0 (l + 1) ≤
        Cσ / κc * (T.pl.sigmaFlat l * T.pl.varpiS l) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
      have : T.pl.Aflat l * T.pl.psi0 (l + 1) * κc =
          T.pl.sigmaFlat l * (T.pl.sigmaFlat l * T.pl.psi0 (l + 1)) := by
        rw [← mul_assoc, ← sq, hsq]; ring
      rw [this]
      calc T.pl.sigmaFlat l * (T.pl.sigmaFlat l * T.pl.psi0 (l + 1)) ≤
            T.pl.sigmaFlat l * (Cσ * T.pl.varpiS l) :=
            mul_le_mul_of_nonneg_left hσl hσpos.le
        _ = Cσ * (T.pl.sigmaFlat l * T.pl.varpiS l) := by ring
    calc 2 ^ n * M * (2 ^ n * M * CK * (8 * T.pl.Aflat l * (2 ^ n * M * M + 1) ^ n)) * (M *
        T.pl.psi0 (l + 1) * cS)
        = C0 * (T.pl.Aflat l * T.pl.psi0 (l + 1)) := by rw [hC0, hcA]; ring
      _ ≤ C0 * (Cσ / κc * (T.pl.sigmaFlat l * T.pl.varpiS l)) :=
        mul_le_mul_of_nonneg_left hkey hC0nn
      _ = C0 * Cσ / κc * T.pl.sigmaFlat l * T.pl.varpiS l := by ring

/-- The fan bounds and the reduced structure at order `1`. -/
theorem reducedRows_ring_zero (NStar Cr Cg : ℝ → ℝ)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hsites : LayersStructGaugeRing Cr Cg K hK χ₀ hχ T 0)
    (hsiteRows : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → SiteRowsRing Cg T C k 0)
    (hET : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ k + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ a') →
        ContDiffOn ℝ ∞ (fun s ↦ Mgrad T l s) (Icc a' b') ∧ ∀ i₁ j₁ : Fin 2,
        Kit.Weight.Bdd (C * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k))
          (fun m ↦ T.pl.Ufan lam k m) 0
          (fun s ↦ inner ℝ (e i₁) ((Mgrad T l s) (e j₁))) (Icc a' b'))
    (hETL : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ k + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ a') →
        ContDiffOn ℝ ∞ (fun s ↦ MgradLayers T l s) (Icc a' b') ∧ ∀ i₁ j₁ : Fin 2,
        Kit.Weight.Bdd (C * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k))
          (fun m ↦ T.pl.Ufan lam k m) (1)
          (fun s ↦ inner ℝ (e i₁) ((MgradLayers T l s) (e j₁))) (Icc a' b'))
    (hETG : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ k + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ a') →
        ContDiffOn ℝ ∞ (fun s ↦ steerG η T l s) (Icc a' b') ∧
        (∀ s ∈ Icc a' b', ∀ i₁ j₁ : Fin 2, |inner ℝ (e i₁) ((steerG η T l s) (e j₁))| ≤ 1e-12) ∧
        ∀ i₁ j₁ : Fin 2,
        Kit.Weight.Bdd (C * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k))
          (fun m ↦ T.pl.Ufan lam k m) (1)
          (fun s ↦ inner ℝ (e i₁) ((steerG η T l s) (e j₁))) (Icc a' b'))
    (hEOm : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ lam →
        ContDiffOn ℝ ∞ (EOm T l) (Icc a' b') ∧
        Kit.Weight.Bdd (C * T.pl.sigmaFlat l * T.pl.varpiS l) (fun m ↦ T.pl.Ufan lam k m) 0
          (EOm T l) (Icc a' b'))
    (hKap : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ lam →
        ContDiffOn ℝ ∞ (fun u ↦ kappaEff T l u - κc) (Icc a' b') ∧
        Kit.Weight.Bdd C (fun m ↦ T.pl.Ufan lam k m) (1) (fun u ↦ kappaEff T l u - κc) (Icc a' b'))
    (hEA : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ k →
        ContDiffOn ℝ ∞ (fun s ↦ MgradG T l s) (Icc a' b') ∧ ∀ i₁ : Fin 2,
        Kit.Weight.Bdd (C * T.pl.psi0 (l + 1) ^ 2 * T.pl.Agrad l a') (fun m ↦ T.pl.Ufan lam k m) (1)
          (fun s ↦ inner ℝ (e i₁) (MgradG T l s)) (Icc a' b')) :
    FanBoundsR T 1 ∧ SolutionConstruction.ReducedStruct T.pl 1 := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hnode : ∀ k i : ℕ, i ≤ k → ContDiffOn ℝ ∞ (T.node i) (Icc (T.pl.tIn i) (T.pl.t (k + 1))) :=
    fun k i _ ↦
    (hΘ.node i).mono fun u hu ↦ ⟨hu.1, lt_of_le_of_lt hu.2 (hSF.t_lt (k + 1))⟩
  have hF := fan_induction_ring NStar Cr Cg hNreg K hK χ₀ hχ η T hT hΘ hCrle hΘ.core hnode 0 hsites
    hsiteRows hET hETL hETG hEOm hKap hEA
  exact ⟨hF, reduced_of_fan_ring T 1 hF⟩

end SolutionConstruction
end Ring
end EulerBlowup
