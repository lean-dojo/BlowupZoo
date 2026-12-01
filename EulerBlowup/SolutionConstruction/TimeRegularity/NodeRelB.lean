/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.SolutionConstruction.FanRing.BaseSmooth
import EulerBlowup.TowerData.CentreWeight

import EulerBlowup.SolutionConstruction.TimeRegularity.NodeRelB.Induction
public import EulerBlowup.SolutionConstruction.TimeRegularity.Thresholds.Record

/-!
# Derivative bounds of the relative node position, second part

Helpers for `nodeRel_deriv_bound`: the graded rows of the relative node position before and after
the birth time `t_m` (`nodeRel_deriv_bound_s_pot_6_aux_pinned`), and the crude step and crude
bounds on its derivatives up to order `j + 2` (`nodeRel_deriv_bound_s_pot_6_aux_crude`). The tower
step with the shift and transport rows is in
`EulerBlowup.SolutionConstruction.TimeRegularity.NodeRelB.TowerStep`, and the induction step
in `EulerBlowup.SolutionConstruction.TimeRegularity.NodeRelB.Induction`.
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

/-- The gauge, the envelope, the node scales and `σ_flat` are nonnegative. -/
private theorem nodeRel_deriv_bound_s_pot_6_aux_letters_nonneg (NStar Cr Cg : ℝ → ℝ)
    {pde : Tower.PDEIface g κc Pr} {Kop : (R2 → ℝ) → R2 → R2}
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde Kop NStar Cr Cg b T)
    (hone : ∀ n, 1 ≤ T.pl.N n)
    (n l : ℕ) (hl : 1 ≤ l) :
    0 ≤ T.gaugeL Cg l ∧ 0 ≤ envU Cg T n l ∧ 0 ≤ T.pl.N l ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l ∧
      0 ≤ Snd Cg T n l ∧ 0 ≤ SndGrow Cg T n l ∧ 0 ≤ T.pl.sigmaFlat l := by
  have hNl : T.pl.N l = (T.pl.P l).N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
  have hN0 : 0 ≤ T.pl.N l := zero_le_one.trans (hone l)
  have hlg : 0 ≤ Real.log (T.pl.N l) := Real.log_nonneg (hone l)
  have hlgP : 0 ≤ Real.log (T.pl.P l).N := by rw [← hNl]; exact hlg
  have hg : 0 ≤ T.gaugeL Cg l := by
    change 0 ≤ (T.pl.P l).gauge (Cg (T.pl.P l).β)
    unfold Layer.LayerParams.gauge
    exact Real.rpow_nonneg hlgP _
  have hσ : 0 ≤ T.pl.sigmaFlat l := by unfold Tower.TowerData.sigmaFlat; exact Real.sqrt_nonneg _
  have hK : 0 ≤ Layer.Kreg n (T.pl.P l).β := by unfold Layer.Kreg; positivity
  have henv : 0 ≤ envU Cg T n l := by
    unfold envU
    exact mul_nonneg (mul_nonneg hK (Real.rpow_nonneg hlg _))
        (pow_nonneg (zero_le_one.trans (hone _)) 3)
  have hrp : ∀ e : ℝ, 0 ≤ T.pl.N l ^ e := fun e ↦ Real.rpow_nonneg hN0 e
  have hRnd : 0 ≤ Rnd Cg T n l := by
    unfold Rnd
    exact add_nonneg henv (mul_nonneg
        (SolutionConstruction.fan_sched_aux_pos NStar T.pl hT.toCore l).1.le hσ)
  refine ⟨hg, henv, mul_nonneg (hrp _) hg, ?_, ?_, hσ⟩
  · unfold Snd
    exact add_nonneg (mul_nonneg (mul_nonneg henv (hrp _)) hg)
        (mul_nonneg (mul_nonneg hσ (hrp _)) hg)
  · unfold SndGrow
    exact mul_nonneg (mul_nonneg hRnd (hrp _)) (pow_nonneg hg 2)

/-- `m0` increases along the tower. -/
private theorem nodeRel_deriv_bound_s_pot_6_aux_m0_mono (NStar Cr Cg : ℝ → ℝ)
    {pde : Tower.PDEIface g κc Pr}
    {Kop : (R2 → ℝ) → R2 → R2}
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde Kop NStar Cr Cg b T) (m l : ℕ)
    (hm : 1 ≤ m) (hml : m ≤ l) :
    (T.pl.P m).m0 ≤ (T.pl.P l).m0 := by
  have hS := (hT.state l (hm.trans hml)).1
  obtain ⟨_, -, h, hh⟩ := hS.beta_dyadic m l hm hml le_rfl
  obtain ⟨hβl, -, -⟩ := hS.beta_dyadic l l (hm.trans hml) le_rfl le_rfl
  have hle : (T.pl.P l).β ≤ (T.pl.P m).β := by
    rw [hh]; exact le_mul_of_one_le_left hβl.le (one_le_pow₀ (by norm_num))
  unfold Layer.LayerParams.m0
  apply Nat.sub_le_sub_right
  apply Nat.floor_le_floor
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)

set_option maxHeartbeats 1000000 in
-- 418381 heartbeats: 49 `omega`, 9 `nlinarith`, 15 `simp`; 569-line proof, 17-line statement
/-- Graded rows of the relative node position: `(Kn Snd) (Kn Rnd)^(j'-1)` after `t_m` and
`(Kn SndGrow) (Kn RndGrow)^(j'-1)` before it. -/
theorem nodeRel_deriv_bound_s_pot_6_aux_pinned (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (j : ℕ) (hj : TimeRegR Cr Cg K hK χ₀ hχ η b T j)
    (hsteer : ∀ j' ≤ j + 1, ∀ k : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar, ∀ i : Fin 2,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦ T.vSt τ y i) t) ≤
        ENNReal.ofReal (EsteerKinR g b η (PsiMax T) (XMax T) j' k))
    (hρ : ∃ Kρ : ℝ, 0 ≤ Kρ ∧ ∀ m : ℕ, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      ‖T.nodeRel m t‖ ≤ Kρ * T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cg m) :
    ∃ Kn : ℝ, 1 ≤ Kn ∧ ∀ m, 1 ≤ m → ∀ j', 1 ≤ j' → j' ≤ j + 2 → j' ≤ Tower.m0β (T.pl.P m).β + 2 →
    ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      (T.pl.t m ≤ t → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn * Snd Cg T (j + 1) m) * (Kn * Rnd Cg T (j + 1) m) ^ (j' - 1)) ∧
      (t < T.pl.t m → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn * SndGrow Cg T (j + 1) m) * (Kn * RndGrow Cg T (j + 1) m) ^ (j' - 1)) := by
  classical
  have hred := fun k (hk : 1 ≤ k) ↦ (hT.state k hk).1
  have hsm : StrictMono T.pl.t := fun a c hac ↦
    (hred (c + 1) (by omega)).t_mono (show a ≤ c + 1 by omega) (show c ≤ c + 1 by omega) hac
  have ht0 : T.pl.t 0 = 0 := (hred 1 le_rfl).t_zero
  obtain ⟨hbdd, htT, -⟩ := Tstar_finite NStar Cr Cg T hT
  obtain ⟨h100, _, hone, hlmono, hsq, _⟩ := junkRatio_eventually_ring_aux_ladder NStar Cr Cg T hT
  have hlog1 : ∀ m, 1 ≤ m → 1 ≤ Real.log (T.pl.N m) := fun m hm ↦ by
    have := hlmono 1 m le_rfl hm; linarith
  have hNmono : ∀ l m, l ≤ m → T.pl.N l ≤ T.pl.N m := fun l m hlm ↦ by grind
  have htIn0 : ∀ m, 0 ≤ T.pl.tIn m := fun m ↦ by
    change 0 ≤ T.pl.t (m - 1); rw [← ht0]; exact hsm.monotone (Nat.zero_le _)
  have hκ : 0 < κc := hT.kpos
  have hm0eq : ∀ m, (T.pl.P m).m0 = Tower.m0β (T.pl.P m).β := fun m ↦ rfl
  have hαS : ∀ m, 1 ≤ m → ContDiffOn ℝ ∞ (T.nodeRel m) (Ico (T.pl.tIn m) T.pl.Tstar) := fun m _ ↦
    ((hΘ.node m).mono fun u hu ↦ ⟨And.left hu, And.right hu⟩).sub (hΘ.xc.mono fun u hu ↦
      ⟨(htIn0 m).trans hu.1, hu.2⟩)
  obtain ⟨Kρ, hKρ0, hρb⟩ := hρ
  obtain ⟨Kc, hKc1, hsites⟩ := hj.sites
  choose Lf Lsf Ls'f Lvf Lv'f hLLL using hsites
  set L : ℕ → ℝ := fun l ↦ if h : 1 ≤ l then Lf l h else 0 with hLdef
  set Ls : ℕ → ℝ := fun l ↦ if h : 1 ≤ l then Lsf l h else 0 with hLsdef
  set Ls' : ℕ → ℝ := fun l ↦ if h : 1 ≤ l then Ls'f l h else 0 with hLs'def
  set Lv : ℕ → ℝ := fun l ↦ if h : 1 ≤ l then Lvf l h else 0 with hLvdef
  set Lv' : ℕ → ℝ := fun l ↦ if h : 1 ≤ l then Lv'f l h else 0 with hLv'def
  have hLTR : ∀ l (_ : 1 ≤ l), LayerTimeRowsRing Cr Cg K hK χ₀ hχ T j l (L l) (Ls l) (Ls' l) (Lv l)
      (Lv' l) := fun l hl ↦ by
    grind
  have hLs0 : ∀ l, 1 ≤ l → 0 ≤ Ls l := fun l hl ↦ by
    simp only [hLsdef, dite_eq_left hl]; exact (hLLL l hl).2.1
  have hLs'0 : ∀ l, 1 ≤ l → 0 ≤ Ls' l := fun l hl ↦ by
    simp only [hLs'def, dite_eq_left hl]; exact (hLLL l hl).2.2.1
  have hLv0 : ∀ l, 1 ≤ l → 0 ≤ Lv l := fun l hl ↦ by
    simp only [hLvdef, dite_eq_left hl]; exact (hLLL l hl).2.2.2.1
  have hLv'0 : ∀ l, 1 ≤ l → 0 ≤ Lv' l := fun l hl ↦ by
    simp only [hLv'def, dite_eq_left hl]; exact (hLLL l hl).2.2.2.2.1
  have hLpin : ∀ l, 1 ≤ l → L l ≤ Kc * envU Cg T j l := fun l hl ↦ by
    simp only [hLdef, dite_eq_left hl]; exact (hLLL l hl).2.2.2.2.2.1
  have hLspin : ∀ l, 1 ≤ l → Ls l ≤ Kc * (envU Cg T j l + T.pl.psi0 (l + 1) * T.pl.sigmaFlat l) :=
    fun l hl ↦ by
    grind
  have hLs'pin : ∀ l, 1 ≤ l → Ls' l ≤ Kc * RndGrow Cg T j l := fun l hl ↦ by grind
  have hLvpin : ∀ l, 1 ≤ l → Lv l ≤ Kc * LvPin Cg T l := fun l hl ↦ by
    simp only [hLvdef, dite_eq_left hl]; exact (hLLL l hl).2.2.2.2.2.2.2.2.1
  have hLv'pin : ∀ l, 1 ≤ l → Lv' l ≤ Kc * LvGrow Cg T l := fun l hl ↦ by
    simp only [hLv'def, dite_eq_left hl]; exact (hLLL l hl).2.2.2.2.2.2.2.2.2.1
  have hL0 : ∀ l, 1 ≤ l → 0 ≤ L l := fun l hl ↦ by
    simp only [hLdef, dite_eq_left hl]
    have hrate : 0 ≤ SolutionConstruction.Reg.rate T.pl Cg l := by
      unfold SolutionConstruction.Reg.rate Tower.TowerData.gaugeJ
      exact add_nonneg (Real.rpow_nonneg (le_trans zero_le_one (hlog1 l hl)) _) (Real.sqrt_nonneg _)
    exact hrate.trans (hLLL l hl).1
  set Cb : ℕ → ℕ → ℝ := fun p k' ↦ max (CbaseRT Pr g b κc T (PsiMax T) (XMax T) p k') 0
  have hCb0 : ∀ p k', 0 ≤ Cb p k' := fun p k' ↦ le_max_right _ _
  set Cbm : ℝ := ∑ p ∈ Finset.range (j + 2), ∑ k' ∈ Finset.range (j + 3), Cb p k'
  have hCbm : ∀ p k', p ≤ j + 1 → k' ≤ j + 2 → Cb p k' ≤ Cbm := by
    intro p k' hp hk'
    calc Cb p k' ≤ ∑ k'' ∈ Finset.range (j + 3), Cb p k'' :=
          Finset.single_le_sum (f := fun k'' ↦ Cb p k'') (fun _ _ ↦ hCb0 _ _)
            (Finset.mem_range.2 (by omega))
      _ ≤ Cbm := Finset.single_le_sum (f := fun p' ↦ ∑ k'' ∈ Finset.range (j + 3), Cb p' k'')
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hCb0 _ _) (Finset.mem_range.2 (by omega))
  have hbase : ∀ j' ≤ j + 1, ∀ k' : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar, ∀ i : Fin 2,
      Analysis.cnormOn (Layer.halfPlaneN g (T.xc t) ∩ Ring3D.halfPlane (3 * g.r₀ / 4)) k'
        (SolutionConstruction.Designed.dtj j' (fun τ y ↦
          if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ y i else 0) t) ≤
          ENNReal.ofReal (Cb j' k') :=
    fun j' hj' k' t ht i ↦ ((hj.base j' hj' k' t ht).2.2 i).trans
      (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  set Est : ℕ → ℕ → ℝ := fun p q ↦ EsteerKinR g b η (PsiMax T) (XMax T) p q
  set X : ℝ := ∑ l ∈ Finset.range (j + 2), XBar T l
  have hXBar0 : ∀ l, 0 ≤ XBar T l := fun l ↦ by unfold XBar; exact le_max_left _ _
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun l _ ↦ hXBar0 l
  have hxrows : ∀ l, 1 ≤ l → l ≤ j + 1 → ∀ t ∈ Ico 0 T.pl.Tstar,
      ‖iteratedDerivWithin l T.xc (Ici 0) t‖ ≤ X := fun l hl hlj t ht ↦
    (hj.node l hl hlj t ht).trans
      (Finset.single_le_sum (f := fun l' ↦ XBar T l') (fun _ _ ↦ hXBar0 _)
        (Finset.mem_range.2 (by omega)))
  set CE : ℝ := (∑ p ∈ Finset.range (j + 2), ∑ q ∈ Finset.range (2 * j + 4), max (Est p q) 0) + X
  have hEstnn : 0 ≤ ∑ p ∈ Finset.range (j + 2), ∑ q ∈ Finset.range (2 * j + 4), max (Est p q) 0 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hCE0 : 0 ≤ CE := add_nonneg hEstnn hX0
  have hXE : X ≤ CE := le_add_of_nonneg_left hEstnn
  have hEst : ∀ p q, p ≤ j + 1 → q ≤ 2 * j + 3 → max (Est p q) 0 ≤ CE := by
    intro p q hp hq
    refine le_trans ?_ (le_add_of_nonneg_right hX0)
    calc max (Est p q) 0 ≤ ∑ q' ∈ Finset.range (2 * j + 4), max (Est p q') 0 :=
          Finset.single_le_sum (f := fun q' ↦ max (Est p q') 0) (fun _ _ ↦ le_max_right _ _)
            (Finset.mem_range.2 (by omega))
      _ ≤ _ := Finset.single_le_sum (f := fun p' ↦
          ∑ q' ∈ Finset.range (2 * j + 4), max (Est p' q') 0)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _) (Finset.mem_range.2 (by omega))
  obtain ⟨Cχ, hCχ0, hcwt⟩ := cwt_rows_ring NStar Cr Cg T hT (j + 1)
  have hϖ0 := cwt_rows_ring_aux_varpiS_nonneg NStar Cr Cg T hT
  obtain ⟨Cϖ, hCϖ0, hϖ⟩ := nodeRel_deriv_bound_s_asm_6_aux_varpiBound NStar Cr Cg T hT
  set E : ℕ → ℝ := fun l ↦ Cχ * T.pl.varpiS (l - 1)
  have hE0 : ∀ l, 1 ≤ l → 0 ≤ E l := fun l _ ↦ mul_nonneg hCχ0 (hϖ0 _)
  have hEpin : ∀ l, 1 ≤ l → 0 ≤ E l ∧
      (2 ≤ l → E l ≤ Cχ * Cϖ * (T.pl.psi0 (l + 1) * T.pl.sigmaFlat l)) := by
    intro l hl
    refine ⟨hE0 l hl, fun h2 ↦ ?_⟩
    have h := hϖ (l - 1) (by omega)
    rw [show l - 1 + 2 = l + 1 by omega, show l - 1 + 1 = l by omega] at h
    calc E l = Cχ * T.pl.varpiS (l - 1) := rfl
      _ ≤ Cχ * (Cϖ * (T.pl.psi0 (l + 1) * T.pl.sigmaFlat l)) := mul_le_mul_of_nonneg_left h hCχ0
      _ = Cχ * Cϖ * (T.pl.psi0 (l + 1) * T.pl.sigmaFlat l) := by ring
  obtain ⟨Kn₀, hKn₀1, hnr⟩ := hj.nodeRel
  have hcr := hj.nodeRelCrude
  choose Ccr hCcr using hcr
  set Ycr : ℕ → ℝ := fun l ↦
      if hl : 1 ≤
      l then
      ∑ i ∈ Finset.Icc 1 (j + 1),
       max (if hi : 1 ≤ i ∧ i ≤ j + 1 then Ccr l hl i hi.1 hi.2 else 0) 0 else 0
    with hYcrdef
  have hYcr0 : ∀ l, 0 ≤ Ycr l := fun l ↦ by
    simp only [hYcrdef]; split_ifs
    · exact Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
    · exact le_rfl
  have hYcr : ∀ l (hl : 1 ≤ l) (i : ℕ) (hi1 : 1 ≤ i) (hij : i ≤ j + 1), ∀ t ∈ Ico 0 T.pl.Tstar,
      T.pl.tIn l ≤ t →
      ‖iteratedDerivWithin i (T.nodeRel l) (Ici (T.pl.tIn l)) t‖ ≤ Ycr l := by
    intro l hl i hi1 hij t ht htin
    have h1 := hCcr l hl i hi1 hij t ht htin
    simp only [hYcrdef, dite_eq_left hl]
    refine h1.trans (le_trans ?_
        (Finset.single_le_sum (f := fun i' ↦
          max (if hi : 1 ≤ i' ∧ i' ≤ j + 1 then Ccr l hl i' hi.1 hi.2 else 0) 0)
      (fun _ _ ↦ le_max_right _ _) (Finset.mem_Icc.2 ⟨hi1, hij⟩)))
    simp only [dite_eq_left (And.intro hi1 hij)]
    exact le_max_left _ _
  obtain ⟨mstar, hmstar⟩ := m0_eventually_ge NStar Cr Cg T hT j
  obtain ⟨SbP, hSbP1, hF6P⟩ :=
    nodeRel_deriv_bound_s_asm_6_aux_F6 NStar Cr Cg K hK χ₀ hχ η T hT hΘ hone (fun m _ ↦ hsq m)
        (hsq 0) hlog1 (j + 1)
  obtain ⟨SbG, hSbG1, hF6G⟩ :=
    nodeRel_deriv_bound_s_asm_6_aux_F6G NStar Cr Cg K hK χ₀ hχ η T hT hΘ hone (fun m _ ↦ hsq m)
        (hsq 0) hlog1 (j + 1)
  obtain ⟨Sbj, hSbj1, hF6j⟩ :=
    nodeRel_deriv_bound_s_asm_6_aux_F6 NStar Cr Cg K hK χ₀ hχ η T hT hΘ hone (fun m _ ↦ hsq m)
        (hsq 0) hlog1 j
  have hAf4 : ∀ l, 1 ≤ l → 1 ≤ T.pl.Aflat4 l := fun l hl ↦
    (fanBridge_dict NStar Cr Cg K hK χ₀ hχ η T hT hΘ.crle hΘ.core l hl l hl le_rfl (T.pl.t l)
      ⟨le_rfl, hsm.monotone (Nat.le_succ l)⟩).2.2.2.1
  obtain ⟨D4, hD40, hF4⟩ :=
    nodeRel_deriv_bound_s_asm_6_aux_F4sum NStar Cr Cg K hK χ₀ hχ η T hT hΘ hone hNmono
        hlog1 hκ.le hAf4 j
  obtain ⟨CL, hCL1, hF2'⟩ :=
    nodeRel_deriv_bound_s_asm_6_aux_F2' NStar Cr Cg K hK χ₀ hχ η T hT hΘ hone hNmono hlog1 j Kc
        (zero_le_one.trans hKc1) L hLpin
  obtain ⟨C8, _, hF8⟩ := nodeRel_deriv_bound_s_asm_6_aux_F8 NStar Cr Cg K hK χ₀ hχ η T hT hΘ
      hone hNmono hlog1 j
  have hLsR : ∀ l, 1 ≤ l → 0 ≤ Ls l ∧ Ls l ≤ Kc * Rnd Cg T j l :=
    fun l hl ↦ ⟨hLs0 l hl, by unfold Rnd; exact hLspin l hl⟩
  obtain ⟨D3P, hD3P0, hF3P⟩ :=
    nodeRel_deriv_bound_s_asm_6_aux_F3Pw NStar Cr Cg K hK χ₀ hχ η T hT hΘ hone (fun m _ ↦ hsq m)
        hNmono hlog1 j (j + 1)
    Ls E Lv Ls' Lv' Kc (Cχ * Cϖ) Kc hKc1 (mul_nonneg hCχ0 hCϖ0) (zero_le_one.trans hKc1) hLsR hEpin
    (fun l hl ↦ ⟨hLv0 l hl, hLvpin l hl⟩) (fun l hl ↦ ⟨hLs'0 l hl, hLs'pin l hl⟩) (fun l hl ↦
      ⟨hLv'0 l hl, hLv'pin l hl⟩)
  have hRG := fun m (hm : 1 ≤ m) ↦
      nodeRel_deriv_bound_s_asm_6_aux_RndGrow_le NStar Cr Cg T hT hΘ.cg hone hlog1 (j + 1) m hm
  have hRGj := fun m (hm : 1 ≤ m) ↦
      nodeRel_deriv_bound_s_asm_6_aux_RndGrow_le NStar Cr Cg T hT hΘ.cg hone hlog1 j m hm
  have hCf0 : ∀ l n', 0 ≤ CfR Cr K hK χ₀ hχ T l n' := fun l n' ↦ by
    obtain ⟨Ccr', h0, -⟩ := Classical.choose_spec (Layer.nthrRatesRing_spec g K hK Pr (T.pl.P l).β
      (max (Cr (T.pl.P l).β) 0) (le_max_right _ _) χ₀ hχ)
    exact (h0 n').1
  have hnuθ : ∀ l, 1 ≤ l → 0 ≤ T.pl.nu l * (T.pl.P l).thetaPark := fun l _ ↦ by
    have hNp : 0 < (T.pl.P l).N := (T.pl.P l).N_pos
    refine mul_nonneg ?_ (le_of_lt
        (by unfold Layer.LayerParams.thetaPark; exact Real.rpow_pos_of_pos hNp _))
    change 0 ≤ T.pl.N l * Real.sqrt (κc / T.pl.Aflat4 l)
    exact mul_nonneg (zero_le_one.trans (hone l)) (Real.sqrt_nonneg _)
  set Y₀ : ℕ → ℝ := fun l ↦
      if j ≤ Tower.m0β (T.pl.P l).β then Kn₀ * max (Snd Cg T j l) 0 else Ycr l with hY₀def
  have hY₀0 : ∀ l, 0 ≤ Y₀ l := fun l ↦ by
    simp only [hY₀def]; split_ifs
    · exact mul_nonneg (zero_le_one.trans hKn₀1) (le_max_right _ _)
    · exact hYcr0 l
  set Yhead : ℝ := ∑ l ∈ Finset.range mstar, T.pl.N l * Ycr l
  have hYhead0 : 0 ≤ Yhead := Finset.sum_nonneg fun l _ ↦
      mul_nonneg (zero_le_one.trans (hone l)) (hYcr0 l)
  set Yb : ℝ := Kn₀ * Sbj + Yhead
  have hYb1 : ∀ l, 1 ≤ l → T.pl.N l * Y₀ l ≤ Yb := by
    intro l hl
    simp only [hY₀def]
    split_ifs with hcap
    · have h1 : max (Snd Cg T j l) 0 ≤ Snd Cg T j l :=
        max_le le_rfl (nodeRel_deriv_bound_s_pot_6_aux_letters_nonneg NStar
          Cr Cg T hT hone j l hl).2.2.2.1
      calc T.pl.N l * (Kn₀ * max (Snd Cg T j l) 0) =
            Kn₀ * (T.pl.N l * max (Snd Cg T j l) 0) := by ring
        _ ≤ Kn₀ * Sbj :=
          mul_le_mul_of_nonneg_left
              (le_trans (mul_le_mul_of_nonneg_left h1 (zero_le_one.trans (hone l))) (hF6j l hl).2.1)
            (zero_le_one.trans hKn₀1)
        _ ≤ Yb := le_add_of_nonneg_right hYhead0
    · have hlm : l < mstar := by by_contra h; push Not at h; exact hcap (hmstar l h)
      calc T.pl.N l * Ycr l ≤ Yhead := Finset.single_le_sum (f := fun l' ↦ T.pl.N l' * Ycr l')
            (fun l' _ ↦ mul_nonneg (zero_le_one.trans (hone l')) (hYcr0 l'))
            (Finset.mem_range.2 hlm)
        _ ≤ Yb :=
          le_add_of_nonneg_left (mul_nonneg (zero_le_one.trans hKn₀1) (zero_le_one.trans hSbj1))
  have hYb0 : ∀ l, 1 ≤ l → Y₀ l ≤ Yb := fun l hl ↦
    (le_mul_of_one_le_left (hY₀0 l) (hone l)).trans (hYb1 l hl)
  have hα₀rows : ∀ l, 1 ≤ l → ∀ l', 1 ≤ l' → l' ≤ j + 1 → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.t l ≤ t →
      ∀ W : ℝ, Kn₀ * Rnd Cg T j l ≤ W →
      ‖iteratedDerivWithin l' (T.nodeRel l) (Ici (T.pl.tIn l)) t‖ ≤ Y₀ l * W ^ l' := by
    intro l hl l' h1 h2 t ht htl W hW
    have htin : T.pl.tIn l ≤ t := (hsm.monotone (Nat.sub_le l 1)).trans htl
    have hW1 : 1 ≤ W := le_trans (by nlinarith [one_le_Rnd NStar Cr Cg T hT hΘ.cg j l hl]) hW
    simp only [hY₀def]
    split_ifs with hcap
    · have h := (hnr l hl l' h1 h2 (by omega) t ht htin).1 htl
      refine h.trans ?_
      have hS0 : Snd Cg T j l ≤ max (Snd Cg T j l) 0 := le_max_left _ _
      have hKR0 : 0 ≤ Kn₀ * Rnd Cg T j l := by nlinarith [one_le_Rnd NStar Cr Cg T hT hΘ.cg j l hl]
      calc Kn₀ * Snd Cg T j l * (Kn₀ * Rnd Cg T j l) ^ (l' - 1) ≤
            Kn₀ * max (Snd Cg T j l) 0 * W ^ (l' - 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hS0 (zero_le_one.trans hKn₀1))
              (pow_le_pow_left₀ hKR0 hW _)
              (pow_nonneg hKR0 _) (mul_nonneg (zero_le_one.trans hKn₀1) (le_max_right _ _))
        _ ≤ Kn₀ * max (Snd Cg T j l) 0 * W ^ l' :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hW1 (Nat.sub_le _ _))
              (mul_nonneg (zero_le_one.trans hKn₀1) (le_max_right _ _))
    · exact (hYcr l hl l' h1 h2 t ht htin).trans
          (le_mul_of_one_le_right (hYcr0 l) (one_le_pow₀ hW1))
  set Cst : ℕ → ℝ → ℝ := fun n Sb ↦
    2 * ((n : ℝ) + 3) ^ n * Sb ^ n * (((n : ℝ) + 3) ^ n * (CE + (n + 1) ^ 2 * CE * (max 1 CE) ^ n) *
      (max 1 CE) ^ n *
        (4 * (Kρ + 1) + (n + 1) ^ 2 * 2 * Sb ^ n)) +
      2 * ((n : ℝ) + 3) ^ n * Sb ^ n * ((4 * (Kρ + 1) + (n + 1) ^ 2 * 2 * Sb ^ n) *
        (Cbm + (((n : ℝ) + 3) ^ n * CL ^ n *
          (1 + ((n : ℝ) + 1) ^ 2 * (max 1 Yb) ^ n) * (max 1 Yb) ^ n) * D4)) with hCstdef
  have hCst0 : ∀ n Sb, 1 ≤ Sb → 0 ≤ Cst n Sb := fun n Sb hSb ↦ by
    have : 0 ≤ Sb := zero_le_one.trans hSb
    simp only [hCstdef]; positivity
  set Cbig : ℝ := (∑ n ∈ Finset.range (j + 2), (Cst n SbP + Cst n SbG)) + D3P +
      Kc ^ (j + 3) with hCbigdef
  have hKcpow0 : 0 ≤ Kc ^ (j + 3) := pow_nonneg (zero_le_one.trans hKc1) _
  have hCstP : ∀ n ≤ j + 1, Cst n SbP + D3P ≤ Cbig := fun n hn ↦ by
    have h1 : Cst n SbP + Cst n SbG ≤ ∑ n' ∈ Finset.range (j + 2), (Cst n' SbP + Cst n' SbG) :=
      Finset.single_le_sum (f := fun n' ↦ Cst n' SbP + Cst n' SbG) (fun n' _ ↦
        add_nonneg (hCst0 n' SbP hSbP1) (hCst0 n' SbG hSbG1))
        (Finset.mem_range.2 (by omega))
    have := hCst0 n SbG hSbG1
    rw [hCbigdef]; linarith
  have hCstG : ∀ n ≤ j + 1, Cst n SbG + Kc ^ (j + 3) ≤ Cbig := fun n hn ↦ by
    have h1 : Cst n SbP + Cst n SbG ≤ ∑ n' ∈ Finset.range (j + 2), (Cst n' SbP + Cst n' SbG) :=
      Finset.single_le_sum (f := fun n' ↦ Cst n' SbP + Cst n' SbG) (fun n' _ ↦
        add_nonneg (hCst0 n' SbP hSbP1) (hCst0 n' SbG hSbG1))
        (Finset.mem_range.2 (by omega))
    have := hCst0 n SbP hSbP1
    rw [hCbigdef]; linarith [hD3P0]
  set K₀ : ℝ := max 1 (Kn₀ * C8)
  have hK₀1 : 1 ≤ K₀ := le_max_left _ _
  set G : ℝ → ℝ := fun K ↦ max K Cbig
  have hG : ∀ K, 1 ≤ K → K ≤ G K := fun K _ ↦ le_max_left _ _
  have h964 : ∀ ks l, 1 ≤ l → l ≤ ks + 1 → ∀ u ∈ Icc (T.pl.t ks) (T.pl.t (ks + 1)),
      ‖T.nodeRel l u‖ ≤ 9 / 64 * g.r₀ := by
    intro ks l hl hlk u hu
    set k : ℕ := max ks 1
    have hreg : T.RunRegular k (T.pl.t (k + 1)) := hT.reg k
    have htk0 : 0 ≤ T.pl.t ks := by rw [← ht0]; exact hsm.monotone (Nat.zero_le _)
    have hkk : T.pl.t (ks + 1) ≤ T.pl.t (k + 1) := hsm.monotone (by omega)
    exact nodeRel_deriv_bound_s_asm_6_aux_F7' NStar Cr Cg K hK χ₀ hχ T hT hΘ hreg l (by omega) u
      ⟨(hsm.monotone (show l - 1 ≤ ks by omega)).trans hu.1, hu.2.trans (hkk.trans (by linarith))⟩
        ⟨htk0.trans hu.1, lt_of_le_of_lt hu.2 (htT _)⟩
  have hP := nodeRel_deriv_bound_s_pot_6_aux_coreW T (fun m ↦
      {t | t ∈ Ico 0 T.pl.Tstar ∧ T.pl.t m ≤ t}) (fun m ks ↦ m ≤ ks)
    (fun m hm n B hB t ht ↦ nodeRel_deriv_bound_s_pot_6_aux_coverFrom T hsm ht0 hbdd htT m m hm
      (by omega) (T.nodeRel m) (hαS m hm) n
      (fun k hk s hs ↦ hB k hk s hs) t ht.1 ht.2)
    (fun m ks hmk u hu ↦
      ⟨⟨(show 0 ≤ T.pl.t ks by rw [← ht0]; exact hsm.monotone (Nat.zero_le _)).trans
        hu.1.le, hu.2.trans (htT _)⟩,
      (hsm.monotone hmk).trans hu.1.le⟩)
    (j + 2) (fun m ↦ if j ≤ Tower.m0β (T.pl.P m).β then Tower.m0β (T.pl.P m).β + 2 else 0)
    (fun m ↦ Snd Cg T (j + 1) m) (fun m ↦ Rnd Cg T (j + 1) m)
    (fun m hm ↦
      (nodeRel_deriv_bound_s_pot_6_aux_letters_nonneg NStar Cr Cg T hT hone (j + 1) m hm).2.2.2.1)
    (fun m hm ↦ one_le_Rnd NStar Cr Cg T hT hΘ.cg (j + 1) m hm) K₀ hK₀1 G hG
    (by
      intro Ki hKi m hm n hnJ hncap ks hmks hrows s hs
      have hcap : j ≤ Tower.m0β (T.pl.P m).β := by by_contra h; rw [ite_eq_right h] at hncap; omega
      rw [ite_eq_left hcap] at hncap
      have hKi1 : 1 ≤ Ki := hK₀1.trans hKi
      have hKiC8 : Kn₀ * C8 ≤ Ki := (le_max_right _ _).trans hKi
      have hRm := one_le_Rnd NStar Cr Cg T hT hΘ.cg (j + 1) m hm
      obtain ⟨hSle, _, hNS2, henv1⟩ := hF6P m hm
      have hstep := nodeRel_deriv_bound_s_pot_6_aux_stepW NStar Cr Cg K hK χ₀ hχ η T hT hΘ j hsm ht0
          htT hone hlog1 m ks hm (by omega) hs n
        (by omega) L Ls Ls' Lv Lv' hL0 hLs0 hLv0 hLTR Cb Cbm hCb0 hCbm hbase Est CE hCE0 hEst hsteer
          X hX0 hXE hxrows E hE0
        (fun l hl ↦ (hcwt l hl).1) Kρ hKρ0 (hρb m hm) (h964 ks) Y₀ Yb Yb hY₀0
          (fun l hl _ ↦ hYb0 l hl) (fun l hl _ ↦ hYb1 l hl)
        (S := Snd Cg T (j + 1) m) (R := Rnd Cg T (j + 1) m) (envU := envU Cg T (j + 1) m)
          (Kin := Ki) (Sb := SbP) (D4 := D4) (D3 := D3P) (CL := CL)
        (nodeRel_deriv_bound_s_pot_6_aux_letters_nonneg NStar Cr Cg T
          hT hone (j + 1) m hm).2.2.2.1 hRm
        (by unfold Rnd; exact le_add_of_nonneg_right (mul_nonneg
          (SolutionConstruction.fan_sched_aux_pos NStar T.pl hT.toCore m).1.le
          (nodeRel_deriv_bound_s_pot_6_aux_letters_nonneg NStar Cr Cg T
             hT hone (j + 1) m hm).2.2.2.2.2)) henv1 hKi1 hSbP1 hSle hD40 hD3P0 hCL1
        (by
          have hnn := nodeRel_deriv_bound_s_pot_6_aux_letters_nonneg NStar Cr Cg T hT
              hone (j + 1) m hm
          change envU Cg T (j + 1) m * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m) ≤
              Snd Cg T (j + 1) m
          unfold Snd
          have h2 : 0 ≤ T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m :=
            mul_nonneg (mul_nonneg hnn.2.2.2.2.2
              (Real.rpow_nonneg (zero_le_one.trans (hone m)) _)) hnn.1
          nlinarith [h2])
        (fun l _ hlm ↦ by
          have h1 : T.pl.N l ≤ T.pl.N (m - 1) := hNmono l (m - 1) (by omega)
          have h2 : T.pl.N (m - 1) ≤ T.pl.N (m - 1) ^ 2 := by nlinarith [hone (m - 1)]
          have hS0 : 0 ≤ Snd Cg T (j + 1) m :=
            (nodeRel_deriv_bound_s_pot_6_aux_letters_nonneg NStar Cr Cg T
                hT hone (j + 1) m hm).2.2.2.1
          calc T.pl.N l * Snd Cg T (j + 1) m ≤ T.pl.N (m - 1) ^ 2 * Snd Cg T (j + 1) m :=
                mul_le_mul_of_nonneg_right (h1.trans h2) hS0
            _ ≤ SbP := hNS2)
        (fun l hl hlm ↦ (hF2' m l hl hlm).trans (le_refl _))
        (hF4 m hm) hnuθ hCf0
        (fun l hl hlm l' h1 h2 t ht ↦ hα₀rows l hl l' h1 (by omega) t
          ⟨(show 0 ≤ T.pl.t ks by rw [← ht0]; exact hsm.monotone (Nat.zero_le _)).trans
                ht.1.le, ht.2.trans (htT _)⟩
          ((hsm.monotone (show l ≤ ks by omega)).trans ht.1.le) (Ki * Rnd Cg T (j + 1) m)
          (by nlinarith [hF8 m l hl hlm, one_le_Rnd NStar Cr Cg T hT hΘ.cg j l hl, hRm]))
        hrows
        (fun l hml _ ↦ by
          rw [hm0eq]
          exact hcap.trans
           (by rw [← hm0eq, ← hm0eq]; exact nodeRel_deriv_bound_s_pot_6_aux_m0_mono NStar
                Cr Cg T hT m l hm hml))
        (by
          have hsplit := hF3P m hm n (by omega) (by omega) (ks + 1) (by omega)
          have hmks2 : m < ks + 2 := by omega
          rw [Finset.sum_eq_sum_Ico_succ_bot hmks2, show ks + 2 = (ks + 1) + 1 from rfl,
              Finset.Ico_add_one_right_eq_Icc]
          refine le_trans (add_le_add ?_ (Finset.sum_le_sum fun l hl ↦ ?_)) hsplit
          · rw [ite_eq_right (by omega : m ≠ ks + 1)]
          · obtain ⟨hl1, _⟩ := Finset.mem_Icc.1 hl
            have hA : 0 ≤ (Ls l + E l) ^ n * Lv l :=
              mul_nonneg (pow_nonneg (add_nonneg (hLs0 l (by omega)) (hE0 l (by omega))) _)
                  (hLv0 l (by omega))
            have hB : 0 ≤ Ls' l ^ (n + 1) * Lv' l :=
              mul_nonneg (pow_nonneg (hLs'0 l (by omega)) _) (hLv'0 l (by omega))
            split_ifs
            · linarith
            · linarith)
      refine hstep.trans ?_
      have hS0 : 0 ≤ Snd Cg T (j + 1) m :=
        (nodeRel_deriv_bound_s_pot_6_aux_letters_nonneg NStar Cr Cg T hT hone (j + 1) m hm).2.2.2.1
      have hKR0 : 0 ≤ Ki * Rnd Cg T (j + 1) m :=
        mul_nonneg (zero_le_one.trans hKi1) (zero_le_one.trans hRm)
      have hGK : Ki ≤ G Ki := le_max_left _ _
      have hGC : Cbig ≤ G Ki := le_max_right _ _
      have hG0 : 0 ≤ G Ki := le_trans (zero_le_one.trans hKi1) hGK
      calc _ ≤ Cbig * Snd Cg T (j + 1) m * (Ki * Rnd Cg T (j + 1) m) ^ n :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCstP n (by omega)) hS0)
              (pow_nonneg hKR0 _)
        _ ≤ G Ki * Snd Cg T (j + 1) m * (G Ki * Rnd Cg T (j + 1) m) ^ n :=
            mul_le_mul (mul_le_mul_of_nonneg_right hGC hS0)
              (pow_le_pow_left₀ hKR0 (mul_le_mul_of_nonneg_right hGK (zero_le_one.trans hRm)) _)
              (pow_nonneg hKR0 _) (mul_nonneg hG0 hS0))
  have hGw := nodeRel_deriv_bound_s_pot_6_aux_coreW T (fun m ↦ Ico (T.pl.t (m - 1)) (T.pl.t m))
      (fun m ks ↦ 1 ≤ m ∧ ks = m - 1)
    (fun m hm n B hB t ht ↦ nodeRel_deriv_bound_s_pot_6_aux_coverOne T hsm htT m hm
      (T.nodeRel m) (hαS m hm) n
      (fun s hs ↦ by
        have := hB (m - 1) ⟨hm, rfl⟩ s
        rw [show m - 1 + 1 = m by omega] at this
        exact this hs) t ht)
    (fun m ks hk u hu ↦ by
      obtain ⟨hm1, hk⟩ := hk
      subst hk
      rw [show m - 1 + 1 = m by omega] at hu
      exact ⟨hu.1.le, hu.2⟩)
    (j + 2) (fun m ↦ if j ≤ Tower.m0β (T.pl.P m).β then Tower.m0β (T.pl.P m).β + 2 else 0)
    (fun m ↦ SndGrow Cg T (j + 1) m) (fun m ↦ RndGrow Cg T (j + 1) m)
    (fun m hm ↦
      (nodeRel_deriv_bound_s_pot_6_aux_letters_nonneg NStar Cr Cg T hT hone (j + 1) m hm).2.2.2.2.1)
    (fun m hm ↦ (hRG m hm).2.1) K₀ hK₀1 G hG
    (by
      intro Ki hKi m hm n hnJ hncap ks hks' hrows s hs
      obtain ⟨-, hks⟩ := hks'
      have hcap : j ≤ Tower.m0β (T.pl.P m).β := by by_contra h; rw [ite_eq_right h] at hncap; omega
      rw [ite_eq_left hcap] at hncap
      have hKi1 : 1 ≤ Ki := hK₀1.trans hKi
      have hKiC8 : Kn₀ * C8 ≤ Ki := (le_max_right _ _).trans hKi
      have hRnd1 := one_le_Rnd NStar Cr Cg T hT hΘ.cg (j + 1) m hm
      have hRm : 1 ≤ RndGrow Cg T (j + 1) m := (hRG m hm).2.1
      have hRR : Rnd Cg T (j + 1) m ≤ RndGrow Cg T (j + 1) m := (hRG m hm).1
      obtain ⟨hSle, _, hNS2, henv1⟩ := hF6G m hm
      have hnn := nodeRel_deriv_bound_s_pot_6_aux_letters_nonneg NStar Cr Cg T hT hone (j + 1) m hm
      have hstep := nodeRel_deriv_bound_s_pot_6_aux_stepW NStar Cr Cg K hK χ₀ hχ η T hT hΘ j hsm ht0
          htT hone hlog1 m ks hm (by omega) hs n
        (by omega) L Ls Ls' Lv Lv' hL0 hLs0 hLv0 hLTR Cb Cbm hCb0 hCbm hbase Est CE hCE0 hEst hsteer
          X hX0 hXE hxrows E hE0
        (fun l hl ↦ (hcwt l hl).1) Kρ hKρ0 (hρb m hm) (h964 ks) Y₀ Yb Yb hY₀0
          (fun l hl _ ↦ hYb0 l hl) (fun l hl _ ↦ hYb1 l hl)
        (S := SndGrow Cg T (j + 1) m) (R := RndGrow Cg T (j + 1) m) (envU := envU Cg T (j + 1) m)
          (Kin := Ki) (Sb := SbG) (D4 := D4) (D3 := Kc ^ (j + 3)) (CL := CL)
        hnn.2.2.2.2.1 hRm
        (le_trans
          (by unfold Rnd; exact le_add_of_nonneg_right
               (mul_nonneg (SolutionConstruction.fan_sched_aux_pos NStar T.pl hT.toCore m).1.le
                 hnn.2.2.2.2.2)) hRR)
        henv1 hKi1 hSbG1 hSle hD40 hKcpow0 hCL1
        (by
          change envU Cg T (j + 1) m * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m) ≤
              SndGrow Cg T (j + 1) m
          unfold SndGrow
          have hN1 := hone m
          have hβ := (T.pl.P m).β_pos
          have hg1 : 1 ≤ T.gaugeL Cg m := by
            change 1 ≤ (T.pl.P m).gauge (Cg (T.pl.P m).β); unfold Layer.LayerParams.gauge
            have hNm : T.pl.N m = (T.pl.P m).N := by
              unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
            have h1 : 1 ≤ Real.log (T.pl.P m).N := by rw [← hNm]; exact hlog1 m hm
            exact Real.one_le_rpow h1 (hΘ.cg _ (T.pl.P m).β_pos).le
          have hpow : T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) ≤
              T.pl.N m ^ (-2 + 11 / 4 * (T.pl.P m).β) :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
          have hgsq : T.gaugeL Cg m ≤ T.gaugeL Cg m ^ 2 := by nlinarith
          have hp0 : 0 ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) :=
            Real.rpow_nonneg (zero_le_one.trans hN1) _
          have henvRnd : envU Cg T (j + 1) m ≤ Rnd Cg T (j + 1) m := by
            unfold Rnd
            exact le_add_of_nonneg_right (mul_nonneg
              (SolutionConstruction.fan_sched_aux_pos NStar T.pl hT.toCore m).1.le hnn.2.2.2.2.2)
          calc envU Cg T (j + 1) m * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m)
              ≤ Rnd Cg T (j + 1) m * (T.pl.N m ^
                (-2 + 11 / 4 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2) :=
                mul_le_mul henvRnd (mul_le_mul hpow hgsq hnn.1 (hp0.trans hpow)) (by positivity)
                  (hnn.2.1.trans henvRnd)
            _ = _ := by ring)
        (fun l _ hlm ↦ by
          have h1 : T.pl.N l ≤ T.pl.N (m - 1) := hNmono l (m - 1) (by omega)
          have h2 : T.pl.N (m - 1) ≤ T.pl.N (m - 1) ^ 2 := by nlinarith [hone (m - 1)]
          calc T.pl.N l * SndGrow Cg T (j + 1) m ≤ T.pl.N (m - 1) ^ 2 * SndGrow Cg T (j + 1) m :=
                mul_le_mul_of_nonneg_right (h1.trans h2) hnn.2.2.2.2.1
            _ ≤ SbG := hNS2)
        (fun l hl hlm ↦ (hF2' m l hl hlm).trans
                (mul_le_mul_of_nonneg_left hRR (zero_le_one.trans hCL1)))
        (hF4 m hm) hnuθ hCf0
        (fun l hl hlm l' h1 h2 t ht ↦ hα₀rows l hl l' h1 (by omega) t
          ⟨(show 0 ≤ T.pl.t ks by rw [← ht0]; exact hsm.monotone (Nat.zero_le _)).trans
                ht.1.le, ht.2.trans (htT _)⟩
          ((hsm.monotone (show l ≤ ks by omega)).trans ht.1.le) (Ki * RndGrow Cg T (j + 1) m)
          (by nlinarith [hF8 m l hl hlm, one_le_Rnd NStar Cr Cg T hT hΘ.cg j l hl, hRnd1, hRR]))
        hrows
        (fun l hml _ ↦ by
          rw [hm0eq]
          exact hcap.trans
           (by rw [← hm0eq, ← hm0eq]; exact nodeRel_deriv_bound_s_pot_6_aux_m0_mono NStar
                Cr Cg T hT m l hm hml))
        (by
          subst hks
          rw [show m - 1 + 2 = m + 1 by omega, Finset.Ico_add_one_right_eq_Icc, Finset.Icc_self,
              Finset.sum_singleton,
            ite_eq_left (show m = m - 1 + 1 by omega)]
          have hLs' := hLs'pin m hm
          have hLv' := hLv'pin m hm
          have hRG0 : 0 ≤ RndGrow Cg T j m := zero_le_one.trans (hRGj m hm).2.1
          have hRGm : RndGrow Cg T j m ≤ RndGrow Cg T (j + 1) m := (hRGj m hm).2.2.1
          have hSG : LvGrow Cg T m * RndGrow Cg T (j + 1) m = SndGrow Cg T (j + 1) m := by
            have hNpos : 0 < T.pl.N m := zero_lt_one.trans_le (hone m)
            have e : T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.pl.N m ^ (3 / 4 * (T.pl.P m).β) =
                T.pl.N m ^ (-2 + 11 / 4 * (T.pl.P m).β) := by
              rw [← Real.rpow_add hNpos]; congr 1; ring
            unfold LvGrow RndGrow SndGrow
            rw [← e]; ring
          have h1 : Ls' m ^ (n + 1) ≤ (Kc * RndGrow Cg T (j + 1) m) ^ (n + 1) :=
            pow_le_pow_left₀ (hLs'0 m hm)
              (hLs'.trans (mul_le_mul_of_nonneg_left hRGm (zero_le_one.trans hKc1))) _
          have hKR0 : 0 ≤ Kc * RndGrow Cg T (j + 1) m :=
            mul_nonneg (zero_le_one.trans hKc1) (zero_le_one.trans hRm)
          calc Ls' m ^ (n + 1) * Lv' m ≤ (Kc * RndGrow Cg T (j + 1) m) ^ (n + 1) *
                (Kc * LvGrow Cg T m) :=
                mul_le_mul h1 hLv' (hLv'0 m hm) (pow_nonneg hKR0 _)
            _ = Kc ^ (n + 2) * (LvGrow Cg T m * RndGrow Cg T (j + 1) m) * RndGrow Cg T (j + 1)
                m ^ n := by ring
            _ = Kc ^ (n + 2) * SndGrow Cg T (j + 1) m * RndGrow Cg T (j + 1) m ^ n := by rw [hSG]
            _ ≤ Kc ^ (j + 3) * SndGrow Cg T (j + 1) m * RndGrow Cg T (j + 1) m ^ n :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hKc1 (by omega)) hnn.2.2.2.2.1)
                  (pow_nonneg (zero_le_one.trans hRm) _))
      refine hstep.trans ?_
      have hS0 := hnn.2.2.2.2.1
      have hKR0' : 0 ≤ Ki * RndGrow Cg T (j + 1) m :=
        mul_nonneg (zero_le_one.trans hKi1) (zero_le_one.trans hRm)
      have hGK : Ki ≤ G Ki := le_max_left _ _
      have hGC : Cbig ≤ G Ki := le_max_right _ _
      have hG0 : 0 ≤ G Ki := le_trans (zero_le_one.trans hKi1) hGK
      calc _ ≤ Cbig * SndGrow Cg T (j + 1) m * (Ki * RndGrow Cg T (j + 1) m) ^ n :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCstG n (by omega)) hS0)
              (pow_nonneg hKR0' _)
        _ ≤ G Ki * SndGrow Cg T (j + 1) m * (G Ki * RndGrow Cg T (j + 1) m) ^ n :=
            mul_le_mul (mul_le_mul_of_nonneg_right hGC hS0)
              (pow_le_pow_left₀ hKR0' (mul_le_mul_of_nonneg_right hGK (zero_le_one.trans hRm)) _)
              (pow_nonneg hKR0' _) (mul_nonneg hG0 hS0))
  have hmonoK : ∀ {A B S R : ℝ}, 0 ≤ A → A ≤ B → 0 ≤ S → 0 ≤ R → ∀ e : ℕ, (A * S) * (A * R) ^ e ≤
      (B * S) * (B * R) ^ e := by
    intro A B S R hA hAB hS hR e
    exact mul_le_mul (mul_le_mul_of_nonneg_right hAB hS)
        (pow_le_pow_left₀ (mul_nonneg hA hR) (mul_le_mul_of_nonneg_right hAB hR) e)
      (pow_nonneg (mul_nonneg hA hR) _) (mul_nonneg (hA.trans hAB) hS)
  have henvmono : ∀ m, 1 ≤ m → envU Cg T j m ≤ envU Cg T (j + 1) m := fun m hm ↦
    nodeRel_deriv_bound_s_asm_6_aux_envU_mono_succ Cg T hone hlog1 j m hm
  have hRndmono : ∀ m, 1 ≤ m → Rnd Cg T j m ≤ Rnd Cg T (j + 1) m := fun m hm ↦ by
    unfold Rnd; linarith [henvmono m hm]
  have hSndmono : ∀ m, 1 ≤ m → Snd Cg T j m ≤ Snd Cg T (j + 1) m := fun m hm ↦ by
    have hnn := nodeRel_deriv_bound_s_pot_6_aux_letters_nonneg NStar Cr Cg T hT hone j m hm
    unfold Snd
    have h0 : 0 ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m :=
      mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (hone m)) _) hnn.1
    have := mul_le_mul_of_nonneg_right (henvmono m hm) h0
    nlinarith [this]
  have hSndGmono : ∀ m, 1 ≤ m → SndGrow Cg T j m ≤ SndGrow Cg T (j + 1) m :=
    fun m hm ↦ (hRGj m hm).2.2.2
  have hRGmono : ∀ m, 1 ≤ m → RndGrow Cg T j m ≤ RndGrow Cg T (j + 1) m :=
    fun m hm ↦ (hRGj m hm).2.2.1
  obtain ⟨KP, hKP, hrowP⟩ := hP
  obtain ⟨KG, hKG, hrowG⟩ := hGw
  have hKP1 : 1 ≤ KP := hK₀1.trans hKP
  have hKG1 : 1 ≤ KG := hK₀1.trans hKG
  refine ⟨max (max KP KG) Kn₀, le_trans hKP1 ((le_max_left _ _).trans (le_max_left _ _)),
      fun m hm j' hj1 hjJ hjc t ht hmt ↦ ?_⟩
  set Kn : ℝ := max (max KP KG) Kn₀
  have hKnP : KP ≤ Kn := (le_max_left _ _).trans (le_max_left _ _)
  have hKnG : KG ≤ Kn := (le_max_right _ _).trans (le_max_left _ _)
  have hKn0 : Kn₀ ≤ Kn := le_max_right _ _
  have hnn := nodeRel_deriv_bound_s_pot_6_aux_letters_nonneg NStar Cr Cg T hT hone (j + 1) m hm
  have hR0 : 0 ≤ Rnd Cg T (j + 1) m :=
    zero_le_one.trans (one_le_Rnd NStar Cr Cg T hT hΘ.cg (j + 1) m hm)
  have hRG0 : 0 ≤ RndGrow Cg T (j + 1) m := zero_le_one.trans (hRG m hm).2.1
  by_cases hcap : j ≤ Tower.m0β (T.pl.P m).β
  · have hjc' : j' ≤ (if j ≤ Tower.m0β (T.pl.P m).β then Tower.m0β (T.pl.P m).β + 2 else 0) := by
      rw [ite_eq_left hcap]; exact hjc
    constructor
    · intro htm
      exact (hrowP m hm j' hj1 hjJ hjc' t ⟨ht, htm⟩).trans
          (hmonoK (zero_le_one.trans hKP1) hKnP hnn.2.2.2.1 hR0 _)
    · intro htm
      exact (hrowG m hm j' hj1 hjJ hjc' t ⟨hmt, htm⟩).trans
          (hmonoK (zero_le_one.trans hKG1) hKnG hnn.2.2.2.2.1 hRG0 _)
  · push Not at hcap
    have hj' : j' ≤ j + 1 := by omega
    have hnnj := nodeRel_deriv_bound_s_pot_6_aux_letters_nonneg NStar Cr Cg T hT hone j m hm
    have hR0j : 0 ≤ Rnd Cg T j m := zero_le_one.trans (one_le_Rnd NStar Cr Cg T hT hΘ.cg j m hm)
    have hRG0j : 0 ≤ RndGrow Cg T j m := zero_le_one.trans (hRGj m hm).2.1
    have h := hnr m hm j' hj1 hj' hjc t ht hmt
    have hK0' : 0 ≤ Kn₀ := zero_le_one.trans hKn₀1
    have hup : ∀ {S S' R R' : ℝ}, 0 ≤ S → S ≤ S' → 0 ≤ R → R ≤ R' →
        (Kn₀ * S) * (Kn₀ * R) ^ (j' - 1) ≤ (Kn * S') * (Kn * R') ^ (j' - 1) :=
      fun {S S' R R'} hS hSS' hR hRR' ↦ by
        calc (Kn₀ * S) * (Kn₀ * R) ^ (j' - 1) ≤ (Kn₀ * S') * (Kn₀ * R') ^ (j' - 1) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hSS' hK0')
                (pow_le_pow_left₀ (mul_nonneg hK0' hR)
                (mul_le_mul_of_nonneg_left hRR' hK0') _) (pow_nonneg (mul_nonneg hK0' hR) _)
                  (mul_nonneg hK0' (hS.trans hSS'))
          _ ≤ (Kn * S') * (Kn * R') ^ (j' - 1) := hmonoK hK0' hKn0 (hS.trans hSS') (hR.trans hRR') _
    exact ⟨fun htm ↦ (h.1 htm).trans (hup hnnj.2.2.2.1 (hSndmono m hm) hR0j (hRndmono m hm)),
      fun htm ↦ (h.2 htm).trans (hup hnnj.2.2.2.2.1 (hSndGmono m hm) hRG0j (hRGmono m hm))⟩

/-- Crude step: a bound on the derivative of order `n + 1` of `nodeRel m` on every open stage. -/
private theorem nodeRel_deriv_bound_s_pot_6_aux_crudeStep (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (j : ℕ)
    (hsm : StrictMono T.pl.t) (ht0 : T.pl.t 0 = 0) (htT : ∀ k, T.pl.t k < T.pl.Tstar)
    (hone : ∀ n, 1 ≤ T.pl.N n)
    (hlog1 : ∀ m, 1 ≤ m → 1 ≤ Real.log (T.pl.N m))
    (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (hn : n ≤ j + 1)
    (L Ls Ls' Lv Lv' : ℕ → ℝ)
    (hLs0 : ∀ l, 1 ≤ l → 0 ≤ Ls l) (hLv0 : ∀ l, 1 ≤ l → 0 ≤ Lv l)
    (hLTR : ∀ l, 1 ≤ l → LayerTimeRowsRing Cr Cg K hK χ₀ hχ T j l (L l) (Ls l)
      (Ls' l) (Lv l) (Lv' l))
    (Cb : ℕ → ℕ → ℝ) (hCb0 : ∀ p k', 0 ≤ Cb p k')
    (hbase : ∀ j' ≤ j + 1, ∀ k' : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar, ∀ i : Fin 2,
      Analysis.cnormOn (Layer.halfPlaneN g (T.xc t) ∩ Ring3D.halfPlane (3 * g.r₀ / 4)) k'
        (SolutionConstruction.Designed.dtj j' (fun τ y ↦
          if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ y i else 0) t) ≤
          ENNReal.ofReal (Cb j' k'))
    (Est : ℕ → ℕ → ℝ)
    (hsteer : ∀ j' ≤ j + 1, ∀ k' : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar, ∀ i : Fin 2,
      Analysis.cnorm k' (SolutionConstruction.Designed.dtj j' (fun τ y ↦ T.vSt τ y i) t) ≤
        ENNReal.ofReal (Est j' k'))
    (X : ℝ) (hX : 0 ≤ X) (hxrows : ∀ l, 1 ≤ l → l ≤ j + 1 → ∀ t ∈ Ico 0 T.pl.Tstar,
      ‖iteratedDerivWithin l T.xc (Ici 0) t‖ ≤ X)
    (E : ℕ → ℝ) (hE0 : ∀ l, 1 ≤ l → 0 ≤ E l)
    (hcwtS : ∀ l, 1 ≤ l → ContDiffOn ℝ ∞ (T.cwt l) (Ico 0 T.pl.Tstar))
    (Kρ : ℝ) (hKρ : 0 ≤ Kρ) (hρm : ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      ‖T.nodeRel m t‖ ≤ Kρ * T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cg m)
    (hρ964 : ∀ ks l, 1 ≤ l → l ≤ ks + 1 → ∀ u ∈ Icc (T.pl.t ks) (T.pl.t (ks + 1)),
      ‖T.nodeRel l u‖ ≤ 9 / 64 * g.r₀)
    (Y₀ : ℕ → ℝ) (hY₀ : ∀ l, 0 ≤ Y₀ l) {Λ : ℝ} (hΛ1 : 1 ≤ Λ)
    (hα₀ : ∀ l, 1 ≤ l → l < m → ∀ l', 1 ≤ l' → l' ≤ n → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.t l ≤ t →
      ‖iteratedDerivWithin l' (T.nodeRel l) (Ici (T.pl.tIn l)) t‖ ≤ Y₀ l * Λ ^ l')
    {Yα : ℝ} (hYα : 0 ≤ Yα)
    (hαrows : ∀ l', 1 ≤ l' → l' ≤ n → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m < t →
      ‖iteratedDerivWithin l' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤ Yα * Λ ^ l')
    (mth : ℕ) (hguard : ∀ l, mth ≤ l → j ≤ (T.pl.P l).m0) (Cv : ℕ → ℝ)
    (hCv : ∀ l, 1 ≤ l → l < mth → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn l < t →
      ‖iteratedDerivWithin n (fun u ↦ T.cwt l u • T.pl.uL l u 0) (Ici 0) t‖ ≤ Cv l)
    (BY : ℝ) (hBY : ∀ ks, m ≤ ks + 1 →
      ∑ l ∈ Finset.Ico m (ks + 2),
        (if l < mth then
          Cv l else (if l = ks + 1 then Ls' l ^ (n + 1) * Lv' l else (Ls l + E l) ^ n * Lv l)) ≤
        BY) :
    ∃ B : ℝ, ∀ ks, m ≤ ks + 1 → ∀ s ∈ Ioo (T.pl.t ks) (T.pl.t (ks + 1)),
      ‖iteratedDerivWithin (n + 1) (T.nodeRel m) (Ici (T.pl.tIn m)) s‖ ≤ B := by
  obtain ⟨thr4, Kc', hKc', hNring⟩ := hΘ.nring
  have hnear0 := (node_near_ring NStar Cr Cg thr4 Kc' hKc' hNring hΘ.cg T hT).2
  have hnear : ∀ t ∈ Ico 0 T.pl.Tstar, ‖T.xc t‖ ≤ 1e-7 * g.r₀ := fun t ht ↦ (hnear0 t ht).1
  have hr := g.r₀_pos
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ1
  have hg1 : 1 ≤ T.gaugeL Cg m := by
    change 1 ≤ (T.pl.P m).gauge (Cg (T.pl.P m).β); unfold Layer.LayerParams.gauge
    have hNm : T.pl.N m = (T.pl.P m).N := by
      unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
    have h1 : 1 ≤ Real.log (T.pl.P m).N := by rw [← hNm]; exact hlog1 m hm
    exact Real.one_le_rpow h1 (hΘ.cg _ (T.pl.P m).β_pos).le
  have hNg0 : 0 < T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cg m :=
    mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le (hone m)) _) (zero_lt_one.trans_le hg1)
  set ρb : ℝ := min ((Kρ + 1) * (T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cg m)) (g.r₀ / 7)
  have hρb0 : 0 < ρb := lt_min (mul_pos (by linarith) hNg0) (by positivity)
  have hρbR : 2 * ρb ≤ g.r₀ / 3 := by
    have := min_le_right ((Kρ + 1) * (T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cg m)) (g.r₀ / 7)
    linarith
  have hRf : (0 : ℝ) < g.r₀ / 3 := by positivity
  have hRf2 : g.r₀ / 3 ≤ g.r₀ / 2 := by linarith
  set Afv : ℕ → ℕ → ℕ → ℝ :=
    fun l p k' ↦ CfR Cr K hK χ₀ hχ T l (p + k') * Real.log (T.pl.N l) ^
        CfR Cr K hK χ₀ hχ T l (p + k') *
    L l ^ p * T.pl.nu l * (T.pl.P l).thetaPark * T.pl.N l ^ ((p + k' : ℕ) : ℝ) with hAfvdef
  set AT : ℕ → ℕ → ℕ → ℝ := fun l p k' ↦ if l = 0 then Cb p k' / Λ ^ p else
    ((n : ℝ) + 3) ^ n * (max (Afv l p k' / Λ ^ p) 0 + ∑ p' ∈ Finset.range p,
        ∑ q ∈ Finset.Icc 1 (p - p'),
      max (Afv l p' (k' + q) / Λ ^ p') 0 * Y₀ l ^ q) * (max 1 (Y₀ l)) ^ p with hATdef
  have hAT0 : ∀ l p k', 0 ≤ AT l p k' := by
    intro l p k'
    simp only [hATdef]
    split_ifs
    · exact div_nonneg (hCb0 p k') (pow_nonneg hΛ0.le _)
    · refine mul_nonneg (mul_nonneg (by positivity) (add_nonneg (le_max_right _ _)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (le_max_right _ _) (pow_nonneg (hY₀ l) _)))) ?_
      exact pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  have hballH : Metric.ball (0 : R2) (g.r₀ / 3) ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) := fun y hy ↦ by
    have := PiLp.norm_apply_le y 1; rw [Real.norm_eq_abs] at this
    change -(3 * g.r₀ / 4) < y 1
    linarith [(abs_lt.1 (lt_of_le_of_lt this (mem_ball_zero_iff.1 hy))).1]
  have hballS : ∀ t ∈ Ico 0 T.pl.Tstar, Metric.ball (0 : R2) (g.r₀ / 3) ⊆
      Layer.halfPlaneN g (T.xc t) ∩ Ring3D.halfPlane (3 * g.r₀ / 4) := by
    intro t ht x hx
    refine ⟨?_, hballH hx⟩
    have hx1 : |x 1| < g.r₀ / 3 := by
      have := PiLp.norm_apply_le x 1
      rw [Real.norm_eq_abs] at this
      exact lt_of_le_of_lt this (mem_ball_zero_iff.1 hx)
    have hc1 : |T.xc t 1| ≤ 1e-7 * g.r₀ := by
      have := PiLp.norm_apply_le (T.xc t) 1
      rw [Real.norm_eq_abs] at this
      exact this.trans (hnear t ht)
    change 0 < g.radN (T.xc t) x
    have h1 := (abs_lt.1 hx1).1; have h2 := (abs_le.1 hc1).1
    simp only [RingGeom.radN, RingGeom.rad, Ring3D.rr, PiLp.add_apply]; nlinarith [hr]
  refine ⟨(2 * (((n : ℝ) + 3) ^ n *
      (4 *
        ((((n : ℝ) + 3) ^ n * (max (Est n 1) 0 + ∑ p ∈ Finset.range n, ∑ q ∈ Finset.Icc 1 (n - p),
            max (Est p (1 + q)) 0 * X ^ q) * (max 1 X) ^ n)) * ρb +
          ∑ p ∈ Finset.range n, ∑ q ∈ Finset.Icc 1 (n - p),
            2 * ((((n : ℝ) + 3) ^ n * (max (Est p q) 0 +
            ∑ p' ∈ Finset.range p, ∑ q' ∈ Finset.Icc 1 (p - p'),
              max (Est p' (q + q')) 0 * X ^ q') * (max 1 X) ^ p)) * Yα ^ q) *
          (max 1 Yα) ^ n * Λ ^ n) +
      ∑ l ∈ Finset.range m, 2 * (((n : ℝ) + 3) ^ n * (4 * AT l n 1 * ρb +
          ∑ p ∈ Finset.range n, ∑ q ∈ Finset.Icc 1 (n - p),
            2 * AT l p q * Yα ^ q) * (max 1 Yα) ^ n * Λ ^ n)) + BY, fun ks hmks s hs ↦ ?_⟩
  set k : ℕ := max ks 1
  have hk1 : 1 ≤ k := le_max_right _ _
  have hksk : ks ≤ k := le_max_left _ _
  obtain ⟨hD, hrun⟩ := hT.run k hk1
  have hNK : T.NodeKinematics k (T.pl.t (k + 1)) := hrun.nodeKin
  have htk0 : 0 ≤ T.pl.t ks := by rw [← ht0]; exact hsm.monotone (Nat.zero_le _)
  have hkk : T.pl.t (ks + 1) ≤ T.pl.t (k + 1) := hsm.monotone (by omega)
  have htT' : T.pl.t (ks + 1) < T.pl.Tstar := htT _
  have htks : T.pl.t ks < T.pl.t (ks + 1) := hsm (by omega)
  have hsT : ∀ u ∈ Ioo (T.pl.t ks) (T.pl.t (ks + 1)), u ∈ Ico 0 T.pl.Tstar :=
    fun u hu ↦ ⟨htk0.trans hu.1.le, hu.2.trans htT'⟩
  have hsTc : ∀ u ∈ Icc (T.pl.t ks) (T.pl.t (ks + 1)), u ∈ Ico 0 T.pl.Tstar :=
    fun u hu ↦ ⟨htk0.trans hu.1, lt_of_le_of_lt hu.2 htT'⟩
  have htInm : T.pl.tIn m ≤ T.pl.t ks := by
    change T.pl.t (m - 1) ≤ T.pl.t ks; exact hsm.monotone (by omega)
  have hreg : T.RunRegular k (T.pl.t (k + 1)) := hT.reg k
  have hαρ : ∀ u ∈ Icc (T.pl.t ks) (T.pl.t (ks + 1)), ‖T.nodeRel m u‖ < ρb := by
    intro u hu
    refine lt_min ?_ ?_
    · have h1 := hρm u (hsTc u hu) (htInm.trans hu.1)
      calc ‖T.nodeRel m u‖ ≤ Kρ * T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cg m := h1
        _ < (Kρ + 1) * (T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cg m) := by nlinarith
    · have := hρ964 ks m hm hmks u hu; linarith
  have hxcS := hΘ.xc
  have hnodeS := hΘ.node m
  have hvs : ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.vSt z.1 z.2 c)
      (Icc 0 (T.pl.t (k + 1)) ×ˢ Layer.halfPlaneN g 0) := by
    intro c
    have h := (contDiffOn_euclidean.1 hreg.vSt) c
    exact h.mono fun z hz ↦ ⟨⟨(Set.mem_prod.1 hz).1.1, (Set.mem_prod.1 hz).1.2.trans (by linarith)⟩,
        (Set.mem_prod.1 hz).2⟩
  have hst := hrun.steering
  have hsteer0 : ∀ u ∈ Icc 0 (T.pl.t (k + 1)), T.vSt u (T.xc u) = 0 := by
    intro u hu
    have huT : u ∈ Ico 0 T.pl.Tstar := ⟨hu.1, lt_of_le_of_lt hu.2 (htT _)⟩
    have hx : ‖T.xc u‖ ≤ g.r₀ / 2 := (hnear u huT).trans (by linarith)
    rw [(hst.2 u hu).1]
    exact (ReducedSystem.vSt_eq_rotation_near_node g η hst.1 T.xc T.pl.ψ u hx).2.1
  have hcutH : ∀ l, 1 ≤ l → l ≤ ks + 1 →
      ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        if T.pl.tIn l ≤ z.1 then T.pl.uL l z.1 z.2 c else 0)
      (Icc (T.pl.t ks) (T.pl.t (ks + 1)) ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    intro l hl hlk c
    obtain ⟨-, -, hU⟩ := fanBridge_layer_cut NStar Cr Cg thr4 Kc' hKc' hNring hΘ.cg K hK
        χ₀ hχ η hΘ.cutR
      T hT hΘ l hl (k + 1) (by omega) (by omega)
    exact (hU c).mono (Set.prod_mono (fun u hu ↦ (hu.2.trans hkk : u ≤ T.pl.t (k + 1))) subset_rfl)
  have hcutS : ∀ l, l < m →
      ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        if T.pl.tIn l ≤ z.1 then T.pl.uL l z.1 z.2 c else 0)
      (Icc (T.pl.t ks) (T.pl.t (ks + 1)) ×ˢ Metric.ball (0 : R2) (g.r₀ / 3)) := by
    intro l hlm c
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · subst h0
      obtain ⟨-, -, hU⟩ := fanBridge_base_jointSmooth NStar Cr Cg K hK χ₀ hχ η T hT
          (T.pl.t (ks + 1)) (lt_of_le_of_lt htk0 htks) htT'
      refine ((hU c).mono (Set.prod_mono
        (fun u hu ↦ ⟨htk0.trans (And.left hu), And.right hu⟩) hballH)).congr
          fun z hz ↦ ?_
      have hz0 : 0 ≤ z.1 := htk0.trans (Set.mem_prod.1 hz).1.1
      have : T.pl.tIn 0 ≤ z.1 := by
        change T.pl.t (0 - 1) ≤ z.1; simp only [Nat.zero_sub]; rw [ht0]; exact hz0
      simp [ite_eq_left this]
    · exact (hcutH l hpos (by omega) c).mono (Set.prod_mono subset_rfl hballH)
  have hyoungS : ∀ l ∈ Finset.Ico m (ks + 2),
      ContDiffOn ℝ ∞ (fun u ↦ T.cwt l u • T.pl.uL l u 0) (Ioo (T.pl.t ks) (T.pl.t (ks + 1))) := by
    intro l hl
    obtain ⟨hml, hlk⟩ := Finset.mem_Ico.1 hl
    have hl1 : 1 ≤ l := hm.trans hml
    have h1 : ContDiffOn ℝ ∞ (T.cwt l) (Ioo (T.pl.t ks) (T.pl.t (ks + 1))) :=
      (hcwtS l hl1).mono fun u hu ↦ hsT u hu
    have h2 := node_deriv_bound_s_pot_6_aux_hUL_layer NStar Cr Cg K hK χ₀ hχ η T hT hΘ l hl1
        k hk1 (by omega)
    exact h1.smul (h2.mono fun u hu ↦
        ⟨lt_of_le_of_lt (show T.pl.t (l - 1) ≤ T.pl.t ks from hsm.monotone (by omega))
          hu.1, hu.2.trans_le hkk⟩)
  have hw : ∀ l, 1 ≤ l → l ≤ ks → ∀ u ∈ Ioo (T.pl.t ks) (T.pl.t (ks + 1)), T.cwt l u = 1 :=
    fun l hl hlk u hu ↦
    cwt_old_eq_one_ring NStar Cr Cg K hK χ₀ hχ η T hT l hl u
      ((hsm.monotone hlk).trans hu.1.le) (hsT u hu).2
  have hw0 : ∀ u, T.cwt 0 u = 1 := fun u ↦ T.cwt_zero_eq u
  have hfvT : ∀ l, l < m → ∀ c : Fin 2, ∀ a' b' : ℝ, T.pl.t ks < a' → a' < b' →
      b' < T.pl.t (ks + 1) →
      ∀ p ≤ n, ∀ k' ≤ n + 1, ∀ t ∈ Icc a' b',
        Analysis.cnormOn (Metric.ball (0 : R2) (g.r₀ / 3)) k'
          (fun x ↦ iteratedDerivWithin p (fun s ↦
            (if T.pl.tIn l ≤ s then T.pl.uL l s x c else 0)) (Icc a' b') t) ≤
          ENNReal.ofReal (AT l p k' * Λ ^ p) := by
    intro l hlm c a' b' hka hab hbk p hp k' hk' t ht
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · subst h0
      have hslice : ∀ x ∈ Metric.ball (0 : R2) (g.r₀ / 3),
          ContDiffOn ℝ ∞ (fun u ↦ (if T.pl.tIn 0 ≤ u then T.pl.uL 0 u x c else 0))
          (Ioo (T.pl.t ks) (T.pl.t (ks + 1))) := fun x hx ↦
        ((hcutS 0 hlm c).comp (contDiffOn_id.prodMk contDiffOn_const) (fun u hu ↦
          ⟨⟨(And.left hu).le, (And.right hu).le⟩, hx⟩)).mono subset_rfl
      have := nodeRel_deriv_bound_s_pot_6_aux_fieldRows (fun τ y ↦
          if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ y c else 0) hab htk0 hka hbk
        (S := fun t ↦ Layer.halfPlaneN g (T.xc t) ∩ Ring3D.halfPlane (3 * g.r₀ / 4))
        (fun t ht ↦ hballS t (hsTc t ⟨hka.le.trans ht.1, (lt_of_le_of_lt ht.2 hbk).le⟩))
          hslice (Cb) n
        (fun p hp k' t ht ↦ hbase p (hp.trans hn) k' t
          (hsTc t ⟨hka.le.trans ht.1, (lt_of_le_of_lt ht.2 hbk).le⟩) c) hΛ0 p hp k' t ht
      simpa [hATdef] using this
    · have hl1 : 1 ≤ l := hpos
      have htInl : T.pl.tIn l < T.pl.t ks := by
        change T.pl.t (l - 1) < T.pl.t ks; exact hsm (by omega)
      have hαl : ContDiffOn ℝ ∞ (T.nodeRel l) (Icc (T.pl.t ks) (T.pl.t (ks + 1))) :=
        ((hΘ.node l).mono
          fun u hu ↦ ⟨htInl.le.trans (And.left hu), lt_of_le_of_lt (And.right hu) htT'⟩).sub
          (hxcS.mono fun u hu ↦ hsTc u hu)
      have h := nodeRel_deriv_bound_s_pot_6_aux_olderRows T l c htk0 htInl
          (hcutH l hl1 (by omega) c) hαl
        (hρ964 ks l hl1 (by omega)) n (Afv l)
        (fun p hp k' t ht ↦ by
          have := (hLTR l hl1).fieldV p (hp.trans hn) k' t (hsT t ht) (htInl.trans ht.1) c
          simpa [hAfvdef] using this)
        (hY₀ l) hΛ1 (fun l' h1 h2 t ht ↦
              hα₀ l hl1 hlm l' h1 h2 t (hsT t ht)
              ((hsm.monotone (show l ≤ ks by omega)).trans ht.1.le))
        (n + 1) a' b' hka hab hbk p hp k' hk' t ht
      have hl0 : l ≠ 0 := by omega
      simpa [hATdef, hl0] using h
  have hyoung : ∀ l ∈ Finset.Ico m (ks + 2),
      ‖iteratedDerivWithin n (fun u ↦ T.cwt l u • T.pl.uL l u 0) (Ici 0) s‖ ≤
      (if l < mth then
        Cv l else (if l = ks + 1 then Ls' l ^ (n + 1) * Lv' l else (Ls l + E l) ^ n * Lv l)) := by
    intro l hl
    obtain ⟨hml, hlk⟩ := Finset.mem_Ico.1 hl
    have hl1 : 1 ≤ l := hm.trans hml
    have htIn : T.pl.tIn l < s :=
      lt_of_le_of_lt (show T.pl.t (l - 1) ≤ T.pl.t ks from hsm.monotone (by omega)) hs.1
    by_cases hhead : l < mth
    · rw [ite_eq_left hhead]; exact hCv l hl1 hhead s (hsT s hs) htIn
    · rw [ite_eq_right hhead]
      push Not at hhead
      have hnv := (hLTR l hl1).nodeVel (hguard l hhead) n hn s (hsT s hs) htIn
      have hLsE : Ls l ^ n ≤ (Ls l + E l) ^ n :=
        pow_le_pow_left₀ (hLs0 l hl1) (by linarith [hE0 l hl1]) n
      by_cases hlive : l = ks + 1
      · rw [ite_eq_left hlive]
        have hslt : s < T.pl.t l := by rw [hlive]; exact hs.2
        exact hnv.2 hslt
      · rw [ite_eq_right hlive]
        have hle : T.pl.t l ≤ s := (hsm.monotone (show l ≤ ks by omega)).trans hs.1.le
        exact (hnv.1 hle).trans (mul_le_mul_of_nonneg_right hLsE (hLv0 l hl1))
  have hTS := nodeRel_deriv_bound_s_pot_6_aux_towerStep T k ks m hksk hm hmks hNK hsm ht0 (htT _) hs
      n hnear hρb0 hRf2 hρbR hαρ
    hYα hΛ1 hxcS hnodeS hvs hsteer0 hcutS hyoungS hw hw0 AT hAT0 hfvT Est
    (fun p hp k' t ht c ↦ hsteer p (hp.trans hn) k' t ht c) X hX (fun l h1 h2 t ht ↦
      hxrows l h1 (h2.trans hn) t ht)
    (fun l ↦
      if l < mth then
      Cv l else (if l = ks + 1 then Ls' l ^ (n + 1) * Lv' l else (Ls l + E l) ^ n * Lv l)) hyoung
    (fun l' h1 h2 t ht ↦ hαrows l' h1 h2 t (hsT t ht) (lt_of_le_of_lt htInm ht.1))
  exact hTS.trans (add_le_add le_rfl (hBY ks hmks))

/-- Crude bounds on the derivatives of the relative node position up to order `j + 2`. -/
theorem nodeRel_deriv_bound_s_pot_6_aux_crude (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (j : ℕ) (hj : TimeRegR Cr Cg K hK χ₀ hχ η b T j)
    (hsteer : ∀ j' ≤ j + 1, ∀ k : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar, ∀ i : Fin 2,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦ T.vSt τ y i) t) ≤
        ENNReal.ofReal (EsteerKinR g b η (PsiMax T) (XMax T) j' k))
    (hρ : ∃ Kρ : ℝ, 0 ≤ Kρ ∧ ∀ m : ℕ, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      ‖T.nodeRel m t‖ ≤ Kρ * T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cg m) :
    ∀ m, 1 ≤ m → ∀ j', 1 ≤ j' → j' ≤ j + 2 → ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤ C := by
  classical
  intro m hm j' hj1 hjJ
  by_cases hlow : j' ≤ j + 1
  · exact hj.nodeRelCrude m hm j' hj1 hlow
  have hjn : j' = (j + 1) + 1 := by omega
  subst hjn
  have hred := fun k (hk : 1 ≤ k) ↦ (hT.state k hk).1
  have hsm : StrictMono T.pl.t := fun a c hac ↦
    (hred (c + 1) (by omega)).t_mono (show a ≤ c + 1 by omega) (show c ≤ c + 1 by omega) hac
  have ht0 : T.pl.t 0 = 0 := (hred 1 le_rfl).t_zero
  obtain ⟨hbdd, htT, -⟩ := Tstar_finite NStar Cr Cg T hT
  obtain ⟨h100, _, hone, hlmono, hsq, _⟩ := junkRatio_eventually_ring_aux_ladder NStar Cr Cg T hT
  have hlog1 : ∀ m, 1 ≤ m → 1 ≤ Real.log (T.pl.N m) := fun m hm ↦ by
    have := hlmono 1 m le_rfl hm; linarith
  have htIn0 : ∀ m, 0 ≤ T.pl.tIn m := fun m ↦ by
    change 0 ≤ T.pl.t (m - 1); rw [← ht0]; exact hsm.monotone (Nat.zero_le _)
  have hαS : ContDiffOn ℝ ∞ (T.nodeRel m) (Ico (T.pl.tIn m) T.pl.Tstar) :=
    ((hΘ.node m).mono fun u hu ↦ ⟨And.left hu, And.right hu⟩).sub (hΘ.xc.mono fun u hu ↦
      ⟨(htIn0 m).trans hu.1, hu.2⟩)
  set n : ℕ := j + 1
  obtain ⟨Kρ, hKρ0, hρb⟩ := hρ
  obtain ⟨Kc, hKc1, hsites⟩ := hj.sites
  choose Lf Lsf Ls'f Lvf Lv'f hLLL using hsites
  set L : ℕ → ℝ := fun l ↦ if h : 1 ≤ l then Lf l h else 0
  set Ls : ℕ → ℝ := fun l ↦ if h : 1 ≤ l then Lsf l h else 0 with hLsdef
  set Ls' : ℕ → ℝ := fun l ↦ if h : 1 ≤ l then Ls'f l h else 0 with hLs'def
  set Lv : ℕ → ℝ := fun l ↦ if h : 1 ≤ l then Lvf l h else 0 with hLvdef
  set Lv' : ℕ → ℝ := fun l ↦ if h : 1 ≤ l then Lv'f l h else 0 with hLv'def
  have hLTR : ∀ l (_ : 1 ≤ l), LayerTimeRowsRing Cr Cg K hK χ₀ hχ T j l (L l) (Ls l) (Ls' l) (Lv l)
      (Lv' l) := fun l hl ↦ by
    grind
  have hLs0 : ∀ l, 1 ≤ l → 0 ≤ Ls l := fun l hl ↦ by
    simp only [hLsdef, dite_eq_left hl]; exact (hLLL l hl).2.1
  have hLs'0 : ∀ l, 1 ≤ l → 0 ≤ Ls' l := fun l hl ↦ by
    simp only [hLs'def, dite_eq_left hl]; exact (hLLL l hl).2.2.1
  have hLv0 : ∀ l, 1 ≤ l → 0 ≤ Lv l := fun l hl ↦ by
    simp only [hLvdef, dite_eq_left hl]; exact (hLLL l hl).2.2.2.1
  have hLv'0 : ∀ l, 1 ≤ l → 0 ≤ Lv' l := fun l hl ↦ by
    simp only [hLv'def, dite_eq_left hl]; exact (hLLL l hl).2.2.2.2.1
  have hLspin : ∀ l, 1 ≤ l → Ls l ≤ Kc * (envU Cg T j l + T.pl.psi0 (l + 1) * T.pl.sigmaFlat l) :=
    fun l hl ↦ by
    grind
  have hLs'pin : ∀ l, 1 ≤ l → Ls' l ≤ Kc * RndGrow Cg T j l := fun l hl ↦ by grind
  have hLvpin : ∀ l, 1 ≤ l → Lv l ≤ Kc * LvPin Cg T l := fun l hl ↦ by
    simp only [hLvdef, dite_eq_left hl]; exact (hLLL l hl).2.2.2.2.2.2.2.2.1
  have hLv'pin : ∀ l, 1 ≤ l → Lv' l ≤ Kc * LvGrow Cg T l := fun l hl ↦ by
    simp only [hLv'def, dite_eq_left hl]; exact (hLLL l hl).2.2.2.2.2.2.2.2.2.1
  set Cb : ℕ → ℕ → ℝ := fun p k' ↦ max (CbaseRT Pr g b κc T (PsiMax T) (XMax T) p k') 0
  have hCb0 : ∀ p k', 0 ≤ Cb p k' := fun p k' ↦ le_max_right _ _
  have hbase : ∀ j' ≤ j + 1, ∀ k' : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar, ∀ i : Fin 2,
      Analysis.cnormOn (Layer.halfPlaneN g (T.xc t) ∩ Ring3D.halfPlane (3 * g.r₀ / 4)) k'
        (SolutionConstruction.Designed.dtj j' (fun τ y ↦
          if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ y i else 0) t) ≤
          ENNReal.ofReal (Cb j' k') :=
    fun j' hj' k' t ht i ↦ ((hj.base j' hj' k' t ht).2.2 i).trans
      (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  set Est : ℕ → ℕ → ℝ := fun p q ↦ EsteerKinR g b η (PsiMax T) (XMax T) p q
  set X : ℝ := ∑ l ∈ Finset.range (j + 2), XBar T l
  have hXBar0 : ∀ l, 0 ≤ XBar T l := fun l ↦ by unfold XBar; exact le_max_left _ _
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun l _ ↦ hXBar0 l
  have hxrows : ∀ l, 1 ≤ l → l ≤ j + 1 → ∀ t ∈ Ico 0 T.pl.Tstar,
      ‖iteratedDerivWithin l T.xc (Ici 0) t‖ ≤ X := fun l hl hlj t ht ↦
    (hj.node l hl hlj t ht).trans
      (Finset.single_le_sum (f := fun l' ↦ XBar T l') (fun _ _ ↦ hXBar0 _)
        (Finset.mem_range.2 (by omega)))
  obtain ⟨Cχ, hCχ0, hcwt⟩ := cwt_rows_ring NStar Cr Cg T hT (j + 1)
  have hϖ0 := cwt_rows_ring_aux_varpiS_nonneg NStar Cr Cg T hT
  obtain ⟨Cϖ, hCϖ0, hϖ⟩ := nodeRel_deriv_bound_s_asm_6_aux_varpiBound NStar Cr Cg T hT
  set E : ℕ → ℝ := fun l ↦ Cχ * T.pl.varpiS (l - 1)
  have hE0 : ∀ l, 1 ≤ l → 0 ≤ E l := fun l _ ↦ mul_nonneg hCχ0 (hϖ0 _)
  have hEpin : ∀ l, 1 ≤ l → 0 ≤ E l ∧
      (2 ≤ l → E l ≤ Cχ * Cϖ * (T.pl.psi0 (l + 1) * T.pl.sigmaFlat l)) := by
    intro l hl
    refine ⟨hE0 l hl, fun h2 ↦ ?_⟩
    have h := hϖ (l - 1) (by omega)
    rw [show l - 1 + 2 = l + 1 by omega, show l - 1 + 1 = l by omega] at h
    calc E l = Cχ * T.pl.varpiS (l - 1) := rfl
      _ ≤ Cχ * (Cϖ * (T.pl.psi0 (l + 1) * T.pl.sigmaFlat l)) := mul_le_mul_of_nonneg_left h hCχ0
      _ = Cχ * Cϖ * (T.pl.psi0 (l + 1) * T.pl.sigmaFlat l) := by ring
  have hcr := hj.nodeRelCrude
  choose Ccr hCcr using hcr
  set Ycr : ℕ → ℝ := fun l ↦
      if hl : 1 ≤
      l then
      ∑ i ∈ Finset.Icc 1 (j + 1),
       max (if hi : 1 ≤ i ∧ i ≤ j + 1 then Ccr l hl i hi.1 hi.2 else 0) 0 else 0
    with hYcrdef
  have hYcr0 : ∀ l, 0 ≤ Ycr l := fun l ↦ by
    simp only [hYcrdef]; split_ifs
    · exact Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
    · exact le_rfl
  have hYcr : ∀ l (hl : 1 ≤ l) (i : ℕ) (hi1 : 1 ≤ i) (hij : i ≤ j + 1), ∀ t ∈ Ico 0 T.pl.Tstar,
      T.pl.tIn l ≤ t →
      ‖iteratedDerivWithin i (T.nodeRel l) (Ici (T.pl.tIn l)) t‖ ≤ Ycr l := by
    intro l hl i hi1 hij t ht htin
    have h1 := hCcr l hl i hi1 hij t ht htin
    simp only [hYcrdef, dite_eq_left hl]
    refine h1.trans (le_trans ?_
        (Finset.single_le_sum (f := fun i' ↦
          max (if hi : 1 ≤ i' ∧ i' ≤ j + 1 then Ccr l hl i' hi.1 hi.2 else 0) 0)
      (fun _ _ ↦ le_max_right _ _) (Finset.mem_Icc.2 ⟨hi1, hij⟩)))
    simp only [dite_eq_left (And.intro hi1 hij)]
    exact le_max_left _ _
  obtain ⟨mstar, hmstar⟩ := m0_eventually_ge NStar Cr Cg T hT j
  set m' : ℕ := max m mstar
  have hm'1 : 1 ≤ m' := hm.trans (le_max_left _ _)
  have hNmono : ∀ l m, l ≤ m → T.pl.N l ≤ T.pl.N m := fun l m hlm ↦ by grind
  have hLsR : ∀ l, 1 ≤ l → 0 ≤ Ls l ∧ Ls l ≤ Kc * Rnd Cg T j l :=
    fun l hl ↦ ⟨hLs0 l hl, by unfold Rnd; exact hLspin l hl⟩
  obtain ⟨D3G, hD3G0, hF3G⟩ :=
    nodeRel_deriv_bound_s_asm_6_aux_F3Tw NStar Cr Cg K hK χ₀ hχ η T hT hΘ hone (fun m _ ↦ hsq m)
        hNmono hlog1 j (j + 1)
    Ls E Lv Ls' Lv' Kc (Cχ * Cϖ) Kc hKc1 (mul_nonneg hCχ0 hCϖ0) (zero_le_one.trans hKc1) hLsR hEpin
    (fun l hl ↦ ⟨hLv0 l hl, hLvpin l hl⟩) (fun l hl ↦ ⟨hLs'0 l hl, hLs'pin l hl⟩) (fun l hl ↦
      ⟨hLv'0 l hl, hLv'pin l hl⟩)
  have hcrv : ∀ l, 1 ≤ l → ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn l < t →
      ‖iteratedDerivWithin n (fun s ↦ T.cwt l s • T.pl.uL l s 0) (Ici 0) t‖ ≤ C := by
    intro l hl
    obtain ⟨C, hC⟩ := (hLTR l hl).nodeVelCrude n le_rfl
    exact ⟨max C 0, le_max_right _ _, fun t ht htin ↦ (hC t ht htin).trans (le_max_left _ _)⟩
  choose Cv hCv0 hCv using hcrv
  set Cvf : ℕ → ℝ := fun l ↦ if h : 1 ≤ l then Cv l h else 0 with hCvfdef
  have hCvf0 : ∀ l, 0 ≤ Cvf l := fun l ↦ by
    simp only [hCvfdef]; split_ifs with h; exacts [hCv0 l h, le_rfl]
  set BY : ℝ := (∑ l ∈ Finset.range m', Cvf l) +
      D3G * (Snd Cg T (j + 1) m' * Rnd Cg T (j + 1) m' ^ n + SndGrow Cg T (j + 1) m' *
        RndGrow Cg T (j + 1) m' ^ n)
  have h964 : ∀ ks l, 1 ≤ l → l ≤ ks + 1 → ∀ u ∈ Icc (T.pl.t ks) (T.pl.t (ks + 1)),
      ‖T.nodeRel l u‖ ≤ 9 / 64 * g.r₀ := by
    intro ks l hl hlk u hu
    set k : ℕ := max ks 1
    have hreg : T.RunRegular k (T.pl.t (k + 1)) := hT.reg k
    have htk0 : 0 ≤ T.pl.t ks := by rw [← ht0]; exact hsm.monotone (Nat.zero_le _)
    have hkk : T.pl.t (ks + 1) ≤ T.pl.t (k + 1) := hsm.monotone (by omega)
    exact nodeRel_deriv_bound_s_asm_6_aux_F7' NStar Cr Cg K hK χ₀ hχ T hT hΘ hreg l (by omega) u
      ⟨(hsm.monotone (show l - 1 ≤ ks by omega)).trans hu.1, hu.2.trans (hkk.trans (by linarith))⟩
        ⟨htk0.trans hu.1, lt_of_le_of_lt hu.2 (htT _)⟩
  have hBY : ∀ ks, m ≤ ks + 1 →
      ∑ l ∈ Finset.Ico m (ks + 2),
        (if l < m' then
          Cvf l else (if l = ks + 1 then Ls' l ^ (n + 1) * Lv' l else (Ls l + E l) ^ n * Lv l)) ≤
        BY := by
    intro ks _
    have hT0 : ∀ l, 1 ≤ l → 0 ≤ (Ls l + E l) ^ n * Lv l + Ls' l ^ (n + 1) * Lv' l := fun l hl1 ↦
      add_nonneg (mul_nonneg (pow_nonneg (add_nonneg (hLs0 l hl1) (hE0 l hl1)) _) (hLv0 l hl1))
        (mul_nonneg (pow_nonneg (hLs'0 l hl1) _) (hLv'0 l hl1))
    have hsplit : ∑ l ∈ Finset.Ico m (ks + 2),
        (if l < m' then
          Cvf l else (if l = ks + 1 then Ls' l ^ (n + 1) * Lv' l else (Ls l + E l) ^ n * Lv l)) ≤
        (∑ l ∈ Finset.range m', Cvf l) + ∑ l ∈ Finset.Icc m' (ks + 1),
          ((Ls l + E l) ^ n * Lv l + Ls' l ^ (n + 1) * Lv' l) := by
      have hterm : ∀ l ∈ Finset.Ico m (ks + 2),
          (if l < m' then
            Cvf l else (if l = ks + 1 then Ls' l ^ (n + 1) * Lv' l else (Ls l + E l) ^ n * Lv l)) ≤
          (if l ∈ Finset.range m' then Cvf l else 0) +
            (if l ∈ Finset.Icc m' (ks +
              1) then ((Ls l + E l) ^ n * Lv l + Ls' l ^ (n + 1) * Lv' l) else 0) := by
        intro l hl
        obtain ⟨hml, hlk⟩ := Finset.mem_Ico.1 hl
        have hl1 : 1 ≤ l := hm.trans hml
        by_cases hh : l < m'
        · rw [ite_eq_left hh, ite_eq_left (Finset.mem_range.2 hh)]
          have :
              0 ≤
              (if l ∈ Finset.Icc m' (ks +
                1) then ((Ls l + E l) ^ n * Lv l + Ls' l ^ (n + 1) * Lv' l) else 0) := by
            split_ifs
            · exact hT0 l hl1
            · exact le_rfl
          linarith
        · rw [ite_eq_right hh, ite_eq_right (show l ∉ Finset.range m' by simpa using hh),
              ite_eq_left (Finset.mem_Icc.2 ⟨by omega, by omega⟩), zero_add]
          have hA : 0 ≤ (Ls l + E l) ^ n * Lv l :=
            mul_nonneg (pow_nonneg (add_nonneg (hLs0 l hl1) (hE0 l hl1)) _) (hLv0 l hl1)
          have hB : 0 ≤ Ls' l ^ (n + 1) * Lv' l :=
            mul_nonneg (pow_nonneg (hLs'0 l hl1) _) (hLv'0 l hl1)
          split_ifs
          · linarith
          · linarith
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_add_distrib]
      refine add_le_add ?_ ?_
      · rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun l hl ↦ (Finset.mem_filter.1 hl).2)
            (fun l _ _ ↦ hCvf0 l)
      · rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun l hl ↦ (Finset.mem_filter.1 hl).2)
          (fun l hl _ ↦ hT0 l (hm'1.trans (Finset.mem_Icc.1 hl).1))
    refine hsplit.trans (add_le_add le_rfl ?_)
    rcases Nat.lt_or_ge (ks + 1) m' with hlt | _
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      have hnn' := nodeRel_deriv_bound_s_pot_6_aux_letters_nonneg NStar Cr Cg T hT hone
          (j + 1) m' hm'1
      have hR := one_le_Rnd NStar Cr Cg T hT hΘ.cg (j + 1) m' hm'1
      have hRG :=
        (nodeRel_deriv_bound_s_asm_6_aux_RndGrow_le NStar Cr Cg T hT hΘ.cg hone
            hlog1 (j + 1) m' hm'1).2.1
      have := hnn'.2.2.2.1; have := hnn'.2.2.2.2.1
      positivity
    · exact hF3G m' hm'1 n
          (by have := hmstar m' (le_max_right _ _); rw [← show (T.pl.P m').m0 =
               Tower.m0β (T.pl.P m').β from rfl] at this ⊢; omega)
        (le_refl _) (ks + 1)
  obtain ⟨B, hB⟩ := nodeRel_deriv_bound_s_pot_6_aux_crudeStep NStar Cr Cg K hK χ₀ hχ η T hT hΘ j hsm
      ht0 htT hone hlog1 m hm n le_rfl
    L Ls Ls' Lv Lv' hLs0 hLv0 hLTR Cb hCb0 hbase Est hsteer X hX0 hxrows E hE0
      (fun l hl ↦ (hcwt l hl).1)
    Kρ hKρ0 (hρb m hm) h964 Ycr hYcr0 (Λ := 1) le_rfl
    (fun l hl _ l' h1 h2 t ht htl ↦ by
      rw [one_pow, mul_one]
      exact hYcr l hl l' h1 (by omega) t ht ((hsm.monotone (Nat.sub_le l 1)).trans htl))
    (hYcr0 m) (fun l' h1 h2 t ht htin ↦ by
      rw [one_pow, mul_one]; exact hYcr m hm l' h1 (by omega) t ht htin.le)
    m' (fun l hl ↦ by have := hmstar l ((le_max_right _ _).trans hl); exact this) Cvf
    (fun l hl _ t ht htin ↦ by
      simp only [hCvfdef, dite_eq_left hl]; exact hCv l hl t ht htin) BY hBY
  refine ⟨B, fun t ht hmt ↦ ?_⟩
  exact nodeRel_deriv_bound_s_pot_6_aux_cover T hsm ht0 hbdd htT m hm (T.nodeRel m) hαS
      (n + 1) hB t ht hmt

end SolutionConstruction
end Ring
end EulerBlowup
