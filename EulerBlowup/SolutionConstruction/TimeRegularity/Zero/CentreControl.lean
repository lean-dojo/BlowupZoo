/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.SolutionConstruction.TimeRegularity.Readout.Amplitudes

public import EulerBlowup.SolutionConstruction.TimeRegularity.Zero.ReducedRows
public import EulerBlowup.Layer.TimeRates.ShearDecomp
public import EulerBlowup.SolutionConstruction.LayerRows.NodeVel.Constants

/-!
# Bounds on the centre, the control and the node component

Bounds by `PsiBar` and `XBar` up to order `n` give bounds by the monotone maxima `PsiMax` and
`XMax` (`timeRegR_zero_aux_ctrlMax`, `timeRegR_zero_aux_xcMax`), and the centre stays in the unit
disc and moves at speed at most `1` (`timeRegR_zero_aux_xc0`, `timeRegR_zero_aux_xc1`). The normal
node component is at most `N^(-1+β) P` before `t_m` and `N^(-1+3β/2) P + N^(-2)` after
(`timeRegR_zero_aux_PhiG`, `timeRegR_zero_aux_PhiP`), using a Taylor bound on the background
velocity at the node. Every layer lies above the thresholds `NStar`, `NthrDispValRing` and
`NthrSiteAmpsRing` (`timeRegR_zero_aux_thrD`, `timeRegR_zero_aux_thrA`).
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

/-- Taylor bound `|f y - f a - Df(a)(y - a)| ≤ 2 C ρ |y - a|` on a ball where `|D²f| ≤ C`. -/
private theorem timeRegR_zero_aux_taylor (f : R2 → R2) (ρ C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ x ∈ Metric.closedBall (0 : R2) ρ, DifferentiableAt ℝ f x)
    (hf' : ∀ x ∈ Metric.closedBall (0 : R2) ρ, DifferentiableAt ℝ (fderiv ℝ f) x)
    (hC2 : ∀ x ∈ Metric.closedBall (0 : R2) ρ, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C)
    (a y : R2) (ha : a ∈ Metric.closedBall (0 : R2) ρ) (hy : y ∈ Metric.closedBall (0 : R2) ρ) :
    ‖f y - f a - fderiv ℝ f a (y - a)‖ ≤ 2 * C * ρ * ‖y - a‖ := by
  have hconv : Convex ℝ (Metric.closedBall (0 : R2) ρ) := convex_closedBall 0 ρ
  have hD : ∀ x ∈ Metric.closedBall (0 : R2) ρ, ‖fderiv ℝ f x - fderiv ℝ f a‖ ≤
      C * ‖x - a‖ := fun x hx ↦
    hconv.norm_image_sub_le_of_norm_fderiv_le hf' hC2 ha hx
  set L := fderiv ℝ f a with hL
  have hg : ∀ x ∈ Metric.closedBall (0 : R2) ρ, DifferentiableAt ℝ (fun x ↦ f x - L x) x :=
    fun x hx ↦
    (hf x hx).sub L.differentiableAt
  have hgb : ∀ x ∈ Metric.closedBall (0 : R2) ρ, ‖fderiv ℝ (fun x ↦ f x - L x) x‖ ≤ 2 * C * ρ := by
    intro x hx
    rw [fderiv_fun_sub (hf x hx) L.differentiableAt, ContinuousLinearMap.fderiv]
    have hxa : ‖x - a‖ ≤ 2 * ρ := by
      have h1 := norm_sub_le x a
      rw [Metric.mem_closedBall, dist_zero_right] at hx ha
      linarith
    calc ‖fderiv ℝ f x - L‖ ≤ C * ‖x - a‖ := hD x hx
      _ ≤ C * (2 * ρ) := mul_le_mul_of_nonneg_left hxa hC
      _ = 2 * C * ρ := by ring
  have h := hconv.norm_image_sub_le_of_norm_fderiv_le hg hgb ha hy
  have heq : f y - f a - L (y - a) = (f y - L y) - (f a - L a) := by rw [map_sub]; abel
  rw [heq]; exact h

/-- `|ξ_m| ≤ N_m P_m` after the birth of layer `m`. -/
private theorem timeRegR_zero_aux_xi_le (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (m : ℕ) (hm : 1 ≤ m) (t : ℝ)
    (ht : t ∈ Ico 0 T.pl.Tstar)
    (htin : T.pl.tIn m ≤ t) : ‖T.pl.xi m t‖ ≤ T.pl.N m * T.gaugeL Cg m := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hm0 : m ≠ 0 := by omega
  have hNm : T.pl.N m = (T.pl.P m).N := by unfold Tower.TowerData.N; rw [ite_eq_right hm0]
  obtain ⟨k, -, hk2⟩ := nodeVelW2_prefix_aux_locate NStar Cr Cg T hT t ht
  have htk : t < T.pl.t (max (k + 1) m) :=
    hk2.trans_le (hSF.t_strictMono.monotone (le_max_left _ _))
  have hI : T.pl.t (max (k + 1) m) ∈ T.pl.I (max (k + 1) m) :=
    ⟨le_rfl, hSF.t_strictMono.monotone (Nat.le_succ _)⟩
  obtain ⟨-, -, hpde, -, -⟩ :=
    hT.older (max (k + 1) m) (hm.trans (le_max_right _ _)) _ hI m hm (le_max_right _ _)
  obtain ⟨R, hKin, -, K₄, hRH, -⟩ := hpde
  have hera : t ∈ Icc (T.pl.tIn m) (T.pl.t (max (k + 1) m)) := ⟨htin, htk.le⟩
  have hstr := (hRH.stretch t hera).2
  have hγ : (T.pl.P m).gammaStar ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) := hRH.gauge.gammaStar
  have hψ0 : 0 < (T.pl.P m).psi0 := hRH.gauge.psi0_pos
  have hβ := (T.pl.P m).β_pos
  have hβ' := (T.pl.P m).β_le
  have hlog1 : 1 ≤ Real.log (T.pl.P m).N := hRH.gauge.one_le_log_N
  have hCrCg : (T.pl.P m).gauge (Cr (T.pl.P m).β) ≤ T.gaugeL Cg m := by
    change Real.log (T.pl.P m).N ^ Cr (T.pl.P m).β ≤ Real.log (T.pl.P m).N ^ Cg (T.pl.P m).β
    exact Real.rpow_le_rpow_of_exponent_le hlog1 (hΘ.crle _ hβ hβ')
  have hxiN : ‖R.xiN t‖ ≤ T.gaugeL Cg m := by
    refine hstr.trans (le_trans ?_ (hγ.trans hCrCg))
    unfold Layer.LayerParams.gammaStar
    exact div_le_div_of_nonneg_right (by norm_num) hψ0.le
  obtain ⟨-, -, hxi⟩ := readout_two_points_ring_ident_aux T m hm _ R hKin t hera
  have hNpos : 0 < (T.pl.P m).N := Real.exp_pos _
  rw [← hxi, hNm]; unfold Layer.NodeRecipeKin.xi
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hNpos]
  exact mul_le_mul_of_nonneg_left hxiN hNpos.le

/-- The Taylor remainder of the background velocity at the node, paired with `ξ_m`, is at most
`Kt N_m^(-2)`. -/
theorem timeRegR_zero_aux_tay0 (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hgrad0 : ∃ Kg : ℝ, 0 ≤ Kg ∧ ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)),
        DifferentiableAt ℝ (T.Vlt m t) x ∧ ‖fderiv ℝ (T.Vlt m t) x‖ ≤ Kg * T.gaugeL Cg m ^ 2)
    (hhess0 : ∃ Kg : ℝ, 0 ≤ Kg ∧ ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)),
        DifferentiableAt ℝ (fderiv ℝ (T.Vlt m t)) x ∧ ‖fderiv ℝ (fderiv ℝ (T.Vlt m t)) x‖ ≤
          Kg * T.gaugeL Cg m ^ 3) :
    ∃ Kt : ℝ, 0 ≤ Kt ∧ ∀ m : ℕ, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      |inner ℝ (T.pl.xi m t) ((T.nbg m t).U t (-T.nodeRel m t) - (T.nbg m t).U t 0 -
          fderiv ℝ ((T.nbg m t).U t) 0 (-T.nodeRel m t))| ≤
        Kt * T.pl.N m ^ (-(2 : ℝ)) := by
  obtain ⟨Kg, _, hgrad⟩ := hgrad0
  obtain ⟨Kh, hKh0, hhess⟩ := hhess0
  refine ⟨4 * Kh, by positivity, fun m hm t ht htin ↦ ?_⟩
  have hm0 : m ≠ 0 := by omega
  have hNm : T.pl.N m = (T.pl.P m).N := by unfold Tower.TowerData.N; rw [ite_eq_right hm0]
  have hβ := (T.pl.P m).β_pos
  have hβ' := (T.pl.P m).β_le
  have hthr : SolutionConstruction.NthrReg Pr Cg (T.pl.P m).β ≤ T.pl.N m :=
    (hΘ.nreg _ hβ).trans (hT.thresholds m hm)
  have hG : T.gaugeL Cg m ≤ T.pl.N m ^ ((T.pl.P m).β / 4) := by
    change Real.log (T.pl.P m).N ^ Cg (T.pl.P m).β ≤ _
    rw [← hNm]; exact (SolutionConstruction.nthrReg_spec Pr Cg (T.pl.P m).β (T.pl.N m) hβ hthr).2
  have hNe : Real.exp 1 ≤ T.pl.N m := by
    have hSF := staircase_facts_ring NStar Cr Cg T hT
    have hI : T.pl.t m ∈ T.pl.I m := ⟨le_rfl, (hSF.t_strictMono (Nat.lt_succ_self m)).le⟩
    obtain ⟨-, -, hpde, -, -⟩ := hT.older m hm (T.pl.t m) hI m hm le_rfl
    obtain ⟨R, -, -, K₄, hRH, -⟩ := hpde
    rw [hNm]; exact hRH.gauge.N_ge
  have hN1 : 1 ≤ T.pl.N m := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hNpos : 0 < T.pl.N m := by linarith
  have hG0 : 0 ≤ T.gaugeL Cg m := by
    change 0 ≤ Real.log (T.pl.P m).N ^ Cg (T.pl.P m).β
    exact Real.rpow_nonneg (Real.log_nonneg (by rw [← hNm]; exact hN1)) _
  set d : R2 := T.nodeRel m t with hd
  set f : R2 → R2 := T.Vlt m t with hf
  set ρ : ℝ := 2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)
  have hρ0 : 0 ≤ ρ := by positivity
  have hd1 : ‖d‖ ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m :=
    nodeVelW2_prefix_dist1 NStar Cr Cg T hT m hm t ⟨htin, ht.2⟩
  have hd2 : ‖d‖ ≤ T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β) := by
    refine hd1.trans ?_
    calc T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m
        ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.pl.N m ^ ((T.pl.P m).β / 4) :=
          mul_le_mul_of_nonneg_left hG (Real.rpow_nonneg hNpos.le _)
      _ = T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β) := by
          rw [← Real.rpow_add hNpos]; ring_nf
  have hdball : d ∈ Metric.closedBall (0 : R2) ρ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have : 0 ≤ T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β) := Real.rpow_nonneg hNpos.le _
    linarith
  have h0ball : (0 : R2) ∈ Metric.closedBall (0 : R2) ρ := Metric.mem_closedBall_self hρ0
  obtain ⟨v, hU⟩ : ∃ v : R2, ∀ x, (T.nbg m t).U t x = f (d + x) - v :=
    ⟨derivWithin (T.node m) (Icc (T.pl.tIn m) t) t, fun x ↦ by
      simp only [Tower.TowerData.nbg, min_self, max_eq_left htin, hf, hd]⟩
  have hUfun : (T.nbg m t).U t = fun x ↦ f (d + x) - v := funext hU
  have hDU : fderiv ℝ ((T.nbg m t).U t) 0 = fderiv ℝ f d := by
    rw [hUfun, fderiv_sub_const, fderiv_comp_add_left, add_zero]
  have hexpr : (T.nbg m t).U t (-d) - (T.nbg m t).U t 0 - fderiv ℝ ((T.nbg m t).U t) 0 (-d) =
      f 0 - f d - fderiv ℝ f d (-d) := by
    rw [hU, hU, hDU, add_neg_cancel, add_zero]; abel
  have htay := timeRegR_zero_aux_taylor f ρ (Kh * T.gaugeL Cg m ^ 3) (by positivity)
    (fun x hx ↦ (hgrad m hm t ht htin x hx).1) (fun x hx ↦ (hhess m hm t ht htin x hx).1)
    (fun x hx ↦ (hhess m hm t ht htin x hx).2) d 0 hdball h0ball
  rw [zero_sub, norm_neg] at htay
  have hxi := timeRegR_zero_aux_xi_le NStar Cr Cg K hK χ₀ hχ η T hT hΘ m hm t ht htin
  rw [hexpr]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have hG5 : T.gaugeL Cg m ^ 5 ≤ T.pl.N m ^ ((T.pl.P m).β / 4 * (5 : ℕ)) := by
    calc T.gaugeL Cg m ^ 5 ≤ (T.pl.N m ^ ((T.pl.P m).β / 4)) ^ 5 := pow_le_pow_left₀ hG0 hG 5
      _ = T.pl.N m ^ ((T.pl.P m).β / 4 * (5 : ℕ)) := by
        rw [Real.rpow_mul hNpos.le, Real.rpow_natCast]
  have hprod : T.pl.N m * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β) * T.pl.N m ^
      (-2 + 2 * (T.pl.P m).β) =
      T.pl.N m ^ (1 + (-2 + 9 / 4 * (T.pl.P m).β) + (-2 + 2 * (T.pl.P m).β)) := by
    conv_rhs => rw [Real.rpow_add hNpos, Real.rpow_add hNpos, Real.rpow_one]
  have hkey : T.gaugeL Cg m ^ 5 * (T.pl.N m * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β) * T.pl.N m ^
      (-2 + 2 * (T.pl.P m).β)) ≤
      T.pl.N m ^ (-(2 : ℝ)) := by
    rw [hprod]
    calc T.gaugeL Cg m ^ 5 * T.pl.N m ^ (1 + (-2 + 9 / 4 * (T.pl.P m).β) + (-2 + 2 * (T.pl.P m).β))
        ≤ T.pl.N m ^ ((T.pl.P m).β / 4 * (5 : ℕ)) * T.pl.N m ^
          (1 + (-2 + 9 / 4 * (T.pl.P m).β) + (-2 + 2 * (T.pl.P m).β)) :=
          mul_le_mul_of_nonneg_right hG5 (Real.rpow_nonneg hNpos.le _)
      _ = T.pl.N m ^ ((T.pl.P m).β / 4 * (5 : ℕ) +
          (1 + (-2 + 9 / 4 * (T.pl.P m).β) + (-2 + 2 * (T.pl.P m).β))) := by
          cas
      _ ≤ T.pl.N m ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith)
  calc ‖T.pl.xi m t‖ * ‖f 0 - f d - (fderiv ℝ f d) (-d)‖
      ≤ (T.pl.N m * T.gaugeL Cg m) * (2 * (Kh * T.gaugeL Cg m ^ 3) * ρ * ‖d‖) :=
        mul_le_mul hxi htay (norm_nonneg _) (by positivity)
    _ ≤ (T.pl.N m * T.gaugeL Cg m) * (2 * (Kh * T.gaugeL Cg m ^ 3) * ρ *
          (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m)) := by gcongr
    _ = 4 * Kh * (T.gaugeL Cg m ^ 5 *
          (T.pl.N m * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β) * T.pl.N m ^
            (-2 + 2 * (T.pl.P m).β))) := by
        linarith
    _ ≤ 4 * Kh * T.pl.N m ^ (-(2 : ℝ)) := by gcongr

/-- After `t_m` the normal node component is at most `N^(-1+3β/2) P + N^(-2)`. -/
theorem timeRegR_zero_aux_PhiP (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) :
    ∀ m : ℕ, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.t m ≤ t →
      |inner ℝ (T.pl.xi m t) (T.nodeRel m t)| ≤ T.pl.N m ^ (-1 + 3 / 2 * (T.pl.P m).β) *
          T.gaugeL Cg m + T.pl.N m ^ (-(2 : ℝ)) := by
  intro m hm t ht htm
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  obtain ⟨-, -, hone, -, hsq, -⟩ := junkRatio_eventually_ring_aux_ladder NStar Cr Cg T hT
  have hm0 : m ≠ 0 := by omega
  have hNm : T.pl.N m = (T.pl.P m).N := by unfold Tower.TowerData.N; rw [ite_eq_right hm0]
  have hNm' : T.pl.N (m + 1) = (T.pl.P (m + 1)).N := by
    unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
  have hβ := (T.pl.P m).β_pos
  have hβ' := (T.pl.P m).β_le
  have hβ1 := (T.pl.P (m + 1)).β_pos
  have hβ1' := (T.pl.P (m + 1)).β_le
  have hN1 : 1 ≤ T.pl.N m := hone m
  have hNpos : 0 < T.pl.N m := by linarith
  have hN1' : 1 ≤ T.pl.N (m + 1) := hone (m + 1)
  have hNpos' : 0 < T.pl.N (m + 1) := by linarith
  have htin : T.pl.tIn m ≤ t := le_trans (hSF.t_strictMono.monotone (Nat.sub_le m 1)) htm
  have htin' : T.pl.tIn (m + 1) ≤ t := by
    change T.pl.t (m + 1 - 1) ≤ t; rw [Nat.add_sub_cancel]; exact htm
  obtain ⟨k, -, hk2⟩ := nodeVelW2_prefix_aux_locate NStar Cr Cg T hT t ht
  have htk : t < T.pl.t (max (k + 1) m) :=
    hk2.trans_le (hSF.t_strictMono.monotone (le_max_left _ _))
  have hI : T.pl.t (max (k + 1) m) ∈ T.pl.I (max (k + 1) m) :=
    ⟨le_rfl, hSF.t_strictMono.monotone (Nat.le_succ _)⟩
  have hLn :=
    (hT.older (max (k + 1) m) (hm.trans (le_max_right _ _)) _ hI m hm (le_max_right _ _)).1.Lnode
  have hsn := hLn.sep_normal t ⟨htin, htk.le⟩ htin'
  have hdist : ‖T.nodeRel (m + 1) t‖ ≤ T.pl.N (m + 1) ^ (-2 + 2 * (T.pl.P (m + 1)).β) *
      T.gaugeL Cg (m + 1) :=
    nodeVelW2_prefix_dist1 NStar Cr Cg T hT (m + 1) (by omega) t ⟨htin', ht.2⟩
  have hxi := timeRegR_zero_aux_xi_le NStar Cr Cg K hK χ₀ hχ η T hT hΘ m hm t ht htin
  have hG : T.gaugeL Cg m ≤ T.pl.N m ^ ((T.pl.P m).β / 4) := by
    change Real.log (T.pl.P m).N ^ Cg (T.pl.P m).β ≤ _
    rw [← hNm]; exact (SolutionConstruction.nthrReg_spec Pr Cg (T.pl.P m).β (T.pl.N m) hβ
        ((hΘ.nreg _ hβ).trans (hT.thresholds m hm))).2
  have hG' : T.gaugeL Cg (m + 1) ≤ T.pl.N (m + 1) ^ ((T.pl.P (m + 1)).β / 4) := by
    change Real.log (T.pl.P (m + 1)).N ^ Cg (T.pl.P (m + 1)).β ≤ _
    rw [← hNm']
    exact (SolutionConstruction.nthrReg_spec Pr Cg (T.pl.P (m + 1)).β (T.pl.N (m + 1)) hβ1
        ((hΘ.nreg _ hβ1).trans (hT.thresholds (m + 1) (by omega)))).2
  have hdec : T.nodeRel m t = -T.sepVec m t + T.nodeRel (m + 1) t := by
    simp only [Tower.TowerData.nodeRel, Tower.TowerData.sepVec]; abel
  have hin : inner ℝ (T.pl.xi m t) (T.nodeRel m t) =
      -inner ℝ (T.pl.xi m t) (T.sepVec m t) + inner ℝ (T.pl.xi m t) (T.nodeRel (m + 1) t) := by
    rw [hdec, inner_add_right, inner_neg_right]
  have h1 : |inner ℝ (T.pl.xi m t) (T.sepVec m t)| ≤ T.Nprime m t * |T.sepPerp m t| := by
    have hNp : T.Nprime m t = ‖T.pl.xi m t‖ := rfl
    by_cases hz : T.Nprime m t = 0
    · have hξ : T.pl.xi m t = 0 := by rwa [hNp, norm_eq_zero] at hz
      rw [hξ, inner_zero_left, abs_zero, hz, zero_mul]
    · have hpos : 0 < T.Nprime m t := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      have : T.sepPerp m t = (T.Nprime m t)⁻¹ * inner ℝ (T.pl.xi m t) (T.sepVec m t) := by
        change inner ℝ ((T.Nprime m t)⁻¹ • T.pl.xi m t) (T.sepVec m t) = _
        rw [real_inner_smul_left]
      rw [this, abs_mul, abs_of_pos (inv_pos.2 hpos), ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
  have h2 : |inner ℝ (T.pl.xi m t) (T.nodeRel (m + 1) t)| ≤ T.pl.N m ^ (-(2 : ℝ)) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hA : ‖T.pl.xi m t‖ ≤ T.pl.N m ^ (1 + (T.pl.P m).β / 4) := by
      refine hxi.trans ?_
      rw [Real.rpow_add hNpos, Real.rpow_one]
      exact mul_le_mul_of_nonneg_left hG hNpos.le
    have hB : ‖T.nodeRel (m + 1) t‖ ≤ T.pl.N (m + 1) ^ (-(7 / 4 : ℝ)) := by
      refine hdist.trans ?_
      calc T.pl.N (m + 1) ^ (-2 + 2 * (T.pl.P (m + 1)).β) * T.gaugeL Cg (m + 1)
          ≤ T.pl.N (m + 1) ^ (-2 + 2 * (T.pl.P (m + 1)).β) * T.pl.N (m + 1) ^
            ((T.pl.P (m + 1)).β / 4) :=
            mul_le_mul_of_nonneg_left hG' (Real.rpow_nonneg hNpos'.le _)
        _ = T.pl.N (m + 1) ^ (-2 + 2 * (T.pl.P (m + 1)).β + (T.pl.P (m + 1)).β / 4) := by
          rw [← Real.rpow_add hNpos']
        _ ≤ T.pl.N (m + 1) ^ (-(7 / 4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN1' (by linarith)
    have hC : T.pl.N (m + 1) ^ (-(7 / 4 : ℝ)) ≤ T.pl.N m ^ (-(7 / 2 : ℝ)) := by
      have hsq' : T.pl.N m ^ (2 : ℝ) ≤ T.pl.N (m + 1) := by rw [Real.rpow_two]; exact hsq m
      calc T.pl.N (m + 1) ^ (-(7 / 4 : ℝ)) ≤ (T.pl.N m ^ (2 : ℝ)) ^ (-(7 / 4 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hsq' (by norm_num)
        _ = T.pl.N m ^ (-(7 / 2 : ℝ)) := by rw [← Real.rpow_mul hNpos.le]; norm_num
    calc ‖T.pl.xi m t‖ * ‖T.nodeRel (m + 1) t‖ ≤ T.pl.N m ^ (1 + (T.pl.P m).β / 4) * T.pl.N m ^
          (-(7 / 2 : ℝ)) :=
          mul_le_mul hA (hB.trans hC) (norm_nonneg _) (Real.rpow_nonneg hNpos.le _)
      _ = T.pl.N m ^ (1 + (T.pl.P m).β / 4 + -(7 / 2 : ℝ)) := by rw [← Real.rpow_add hNpos]
      _ ≤ T.pl.N m ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  rw [hin]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  exact add_le_add (h1.trans hsn) h2

/-- Every layer is above `NStar`. -/
theorem timeRegR_zero_aux_NP (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) (m : ℕ) (hm : 1 ≤ m) : NStar (T.pl.P m).β ≤
      (T.pl.P m).N := by
  have hNm : T.pl.N m = (T.pl.P m).N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
  rw [← hNm]; exact hT.thresholds m hm

/-- Every layer is above the displacement value threshold `NthrDispValRing`. -/
theorem timeRegR_zero_aux_thrD (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T)
    (hNdispValR : ∀ β : ℝ, 0 < β →
      NthrDispValRing g K hK Pr β (max (Cr β) 0) (max (Cg β) 0) (le_max_right _ _)
      (le_max_right _ _) χ₀ hχ
      (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ) ≤ NStar β) :
    ∀ m, 1 ≤ m → NthrDispValRing g K hK Pr (T.pl.P m).β (max (Cr (T.pl.P m).β) 0)
      (max (Cg (T.pl.P m).β) 0) (le_max_right _ _) (le_max_right _ _) χ₀ hχ
      (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ) ≤ (T.pl.P m).N :=
  fun m hm ↦ (hNdispValR _ (T.pl.P m).β_pos).trans (timeRegR_zero_aux_NP NStar Cr Cg T hT m hm)

/-- Every layer is above the site amplitude threshold `NthrSiteAmpsRing`. -/
theorem timeRegR_zero_aux_thrA (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) (n : ℕ)
    (hNsaR : ∀ (n : ℕ) (β : ℝ) (hβ : 0 < β), n ≤ Tower.m0β β + 2 →
      NthrSiteAmpsRing g Pr β (Cr β) hβ n ≤ NStar β) :
    ∀ m, 1 ≤ m → n ≤ (T.pl.P m).m0 →
      NthrSiteAmpsRing g Pr (T.pl.P m).β (Cr (T.pl.P m).β) (T.pl.P m).β_pos n ≤ (T.pl.P m).N :=
  fun m hm hn ↦
    (hNsaR n _ (T.pl.P m).β_pos
      (by have : (T.pl.P m).m0 = Tower.m0β (T.pl.P m).β := rfl; omega)).trans
    (timeRegR_zero_aux_NP NStar Cr Cg T hT m hm)

/-- `CprofR^3 ≤ log N_m` for every layer. -/
theorem timeRegR_zero_aux_prof (NStar Cr Cg : ℝ → ℝ) (η : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T)
    (hNprofR : ∀ β : ℝ, 0 < β →
      NthrProfR Pr g b T.pl.base.N0 (fun j' k ↦ CsteerKinR g η j' k) β ≤ NStar β) :
    ∀ m, 1 ≤ m → CprofR Pr g b T.pl.base.N0 (fun j' k ↦ CsteerKinR g η j' k) (T.pl.P m).β ^ 3 ≤
      Real.log (T.pl.N m) := by
  intro m hm
  have hNm : T.pl.N m = (T.pl.P m).N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
  rw [hNm]
  exact (NthrProfR_spec Pr g b T.pl.base.N0 _ (T.pl.P m).β
      ((hNprofR _ (T.pl.P m).β_pos).trans (timeRegR_zero_aux_NP NStar Cr Cg T hT m hm))).1

/-- A derivative of `ψ` bounded by `C` is at most `PsiBar T j'`. -/
theorem timeRegR_zero_aux_le_PsiBar (T : Tower.TowerData g κc Pr) (j' : ℕ) (C : ℝ)
    (hC : ∀ t ∈ Ico 0 T.pl.Tstar, |iteratedDerivWithin j' T.pl.ψ (Ici 0) t| ≤ C) :
    ∀ t ∈ Ico 0 T.pl.Tstar, |iteratedDerivWithin j' T.pl.ψ (Ici 0) t| ≤ PsiBar T j' := by
  intro t ht
  refine le_trans ?_ (le_max_right _ _)
  exact le_csSup ⟨C, by rintro _ ⟨s, hs, rfl⟩; exact hC s hs⟩ ⟨t, ht, rfl⟩

/-- A derivative of `xc` bounded by `C` is at most `XBar T j'`. -/
theorem timeRegR_zero_aux_le_XBar (T : Tower.TowerData g κc Pr) (j' : ℕ) (C : ℝ)
    (hC : ∀ t ∈ Ico 0 T.pl.Tstar, ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤ C) :
    ∀ t ∈ Ico 0 T.pl.Tstar, ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤ XBar T j' := by
  intro t ht
  refine le_trans ?_ (le_max_right _ _)
  exact le_csSup ⟨C, by rintro _ ⟨s, hs, rfl⟩; exact hC s hs⟩ ⟨t, ht, rfl⟩

/-- `supUpTo F m a` increases with `m`. -/
private theorem timeRegR_zero_aux_supUpTo_mono (F : ℕ → ℝ) (a : ℝ) :
    Monotone (fun m ↦ supUpTo F m a) := by
  intro m m' h
  refine max_le_max ?_ le_rfl
  exact Finset.sup'_le _ _ fun l hl ↦
      Finset.le_sup' F (Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hl) (by omega)))

/-- `PsiMax` is monotone. -/
theorem timeRegR_zero_aux_PsiMax_mono (T : Tower.TowerData g κc Pr) : Monotone (PsiMax T) :=
  timeRegR_zero_aux_supUpTo_mono (PsiBar T) 1

/-- `XMax` is monotone. -/
theorem timeRegR_zero_aux_XMax_mono (T : Tower.TowerData g κc Pr) : Monotone (XMax T) :=
  timeRegR_zero_aux_supUpTo_mono (XBar T) 0

/-- Bounds by `PsiBar` up to order `n` give bounds by `PsiMax`. -/
theorem timeRegR_zero_aux_ctrlMax (T : Tower.TowerData g κc Pr) (n : ℕ)
    (h : ∀ j' ≤ n, ∀ t ∈ Ico 0 T.pl.Tstar,
      |iteratedDerivWithin j' T.pl.ψ (Ici 0) t| ≤ PsiBar T j') :
    ∀ j' ≤ n, ∀ t ∈ Ico 0 T.pl.Tstar, |iteratedDerivWithin j' T.pl.ψ (Ici 0) t| ≤ PsiMax T j' :=
  fun j' hj' t ht ↦ (h j' hj' t ht).trans (apply_le_supUpTo (PsiBar T) j' 1 j' le_rfl)

/-- Bounds by `XBar` up to order `n` give bounds by `XMax`. -/
theorem timeRegR_zero_aux_xcMax (T : Tower.TowerData g κc Pr) (n : ℕ)
    (h : ∀ j' ≤ n, ∀ t ∈ Ico 0 T.pl.Tstar, ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤ XBar T j') :
    ∀ j' ≤ n, ∀ t ∈ Ico 0 T.pl.Tstar, ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤ XMax T j' :=
  fun j' hj' t ht ↦ (h j' hj' t ht).trans (apply_le_supUpTo (XBar T) j' 0 j' le_rfl)

/-- The centre stays in the unit disc. -/
theorem timeRegR_zero_aux_xc0 (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀)
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) : ∀ τ ∈ Ico 0 T.pl.Tstar, ‖T.xc τ‖ ≤ 1 := by
  intro τ hτ
  have hR : T.StateRed Cg 1 := (hT.state 1 le_rfl).1
  obtain ⟨n, hnI, hnlt⟩ := layerRes_frame_stage_aux NStar Cr Cg T hT τ hτ
  have hRn : T.StateRed Cg (n + 1) := (hT.state (n + 1) (by omega)).1
  have hsm : ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t (n + 1))) := hRn.xc_smooth
  have hxc_le : ‖T.xc τ‖ ≤ T.dTot 0 τ := by
    have h := om_moment_zero_ftc_aux T.xc (T.pl.t (n + 1)) τ hτ.1 hnlt hsm hR.xc_zero
    unfold EulerBlowup.Ring.Tower.TowerData.dTot EulerBlowup.Ring.Tower.TowerData.xcDot nodeVel
    exact h
  have hd := hT.dtot n τ hnI
  have hN1 : T.pl.N 1 = (T.pl.P 1).N := by simp [Tower.TowerData.N]
  have hβ := (T.pl.P 1).β_pos
  have hβ' := (T.pl.P 1).β_le
  obtain ⟨-, -, hone, -⟩ := junkRatio_eventually_ring_aux_ladder NStar Cr Cg T hT
  have hN1' : 1 ≤ T.pl.N 1 := hone 1
  have hNpos : 0 < T.pl.N 1 := by linarith
  have hG : T.gaugeL Cg 1 ≤ T.pl.N 1 ^ ((T.pl.P 1).β / 4) := by
    change Real.log (T.pl.P 1).N ^ Cg (T.pl.P 1).β ≤ _
    rw [← hN1]; exact (SolutionConstruction.nthrReg_spec Pr Cg (T.pl.P 1).β (T.pl.N 1) hβ
        ((hΘ.nreg _ hβ).trans (hT.thresholds 1 le_rfl))).2
  calc ‖T.xc τ‖ ≤ T.dTot 0 τ := hxc_le
    _ ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1 := hd
    _ ≤ T.pl.N 1 ^ (-2 + 2 * (T.pl.P 1).β) * T.pl.N 1 ^ ((T.pl.P 1).β / 4) :=
        mul_le_mul_of_nonneg_left hG (Real.rpow_nonneg hNpos.le _)
    _ = T.pl.N 1 ^ (-2 + 2 * (T.pl.P 1).β + (T.pl.P 1).β / 4) := by rw [← Real.rpow_add hNpos]
    _ ≤ T.pl.N 1 ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1' (by linarith)
    _ = 1 := Real.rpow_zero _

/-- `XBar T 0 ≤ 1` and `XBar T 1 ≤ 1`. -/
private theorem timeRegR_zero_aux_XBar_le_one (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀)
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hXc1 : ∀ t ∈ Ico 0 T.pl.Tstar, ‖iteratedDerivWithin 1 T.xc (Ici 0) t‖ ≤ 1) :
    XBar T 0 ≤ 1 ∧ XBar T 1 ≤ 1 := by
  obtain ⟨-, htlt, -⟩ := Tstar_finite NStar Cr Cg T hT
  have hne : (Ico 0 T.pl.Tstar).Nonempty := ⟨0, le_rfl, by
    have := htlt 0; have h0 : T.pl.t 0 = 0 := (hT.state 1 le_rfl).1.t_zero; linarith⟩
  have hx0 := timeRegR_zero_aux_xc0 NStar Cr Cg K hK χ₀ hχ T hT hΘ
  constructor
  · refine max_le zero_le_one (csSup_le (hne.image _) ?_)
    rintro _ ⟨t, ht, rfl⟩
    simpa only [iteratedDerivWithin_zero] using hx0 t ht
  · refine max_le zero_le_one (csSup_le (hne.image _) ?_)
    rintro _ ⟨t, ht, rfl⟩
    exact hXc1 t ht

/-- `XBar T 1 + 1 ≤ N 0` and `XMax T 1 + 1 ≤ N 0`. -/
theorem timeRegR_zero_aux_node_base (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀)
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hXc1 : ∀ t ∈ Ico 0 T.pl.Tstar, ‖iteratedDerivWithin 1 T.xc (Ici 0) t‖ ≤ 1) :
    XBar T 1 + 1 ≤ T.pl.N 0 ∧ XMax T 1 + 1 ≤ T.pl.N 0 := by
  obtain ⟨h0, h1⟩ := timeRegR_zero_aux_XBar_le_one NStar Cr Cg K hK χ₀ hχ T hT hΘ hXc1
  have hN0 : T.pl.N 0 = T.pl.base.N0 := by simp [Tower.TowerData.N]
  have h158 : (158 : ℝ) ≤ T.pl.N 0 := by
    rw [hN0]
    have hn := hT.base.normalisation
    have hge := hT.base.N0_ge
    have h316 : (316 : ℝ) ≤ Real.sqrt (κc * T.pl.base.A0) := by
      rw [hn, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  have hM : XMax T 1 ≤ 1 := by
    refine max_le (Finset.sup'_le _ _ fun l hl ↦ ?_) zero_le_one
    have hl' : l ≤ 1 := by have := Finset.mem_range.1 hl; omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hl' with rfl | rfl
    · exact h0
    · exact h1
  constructor <;> linarith

/-- The centre moves at speed at most `1`. -/
theorem timeRegR_zero_aux_xc1 (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hss : ∀ k : ℕ, ∀ u ∈ Icc 0 (T.pl.t (k + 1)),
      ‖T.xcDot u‖ ≤ 16 * T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1 ^ 2) :
    ∀ t ∈ Ico 0 T.pl.Tstar, ‖iteratedDerivWithin 1 T.xc (Ici 0) t‖ ≤ 1 := by
  intro t ht
  obtain ⟨n, -, hnlt⟩ := layerRes_frame_stage_aux NStar Cr Cg T hT t ht
  have h1 : ‖iteratedDerivWithin 1 T.xc (Ici 0) t‖ ≤
      16 * T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1 ^ 2 := by
    have h := hss n t ⟨ht.1, hnlt.le⟩
    unfold EulerBlowup.Ring.Tower.TowerData.xcDot nodeVel at h
    rwa [iteratedDerivWithin_one]
  refine h1.trans ?_
  have hN1 : T.pl.N 1 = (T.pl.P 1).N := by simp [Tower.TowerData.N]
  have hb : T.betaL 1 = (T.pl.P 1).β := rfl
  obtain ⟨hβpos, hβle, -⟩ := (hT.state 1 le_rfl).1.beta_dyadic 1 1 le_rfl le_rfl le_rfl
  obtain ⟨h100, -, hone, -, -, -⟩ := junkRatio_eventually_ring_aux_ladder NStar Cr Cg T hT
  have hNge1 : 1 ≤ T.pl.N 1 := hone 1
  have hNpos : 0 < T.pl.N 1 := by linarith
  have hN16 : 16 ≤ T.pl.N 1 := by
    have hexp : Real.exp 100 ≤ T.pl.N 1 := (Real.le_log_iff_exp_le hNpos).1 h100
    have h101 : (100 : ℝ) + 1 ≤ Real.exp 100 := Real.add_one_le_exp 100
    linarith
  have hthr : SolutionConstruction.NthrReg Pr Cg (T.pl.P 1).β ≤ (T.pl.P 1).N := by
    rw [← hN1]; exact (hΘ.nreg _ hβpos).trans (hT.thresholds 1 le_rfl)
  have hG : T.gaugeL Cg 1 ≤ T.pl.N 1 ^ ((T.pl.P 1).β / 4) := by
    change Real.log (T.pl.P 1).N ^ Cg (T.pl.P 1).β ≤ _
    rw [hN1]; exact (SolutionConstruction.nthrReg_spec Pr Cg (T.pl.P 1).β (T.pl.P 1).N hβpos hthr).2
  have hG0 : 0 ≤ T.gaugeL Cg 1 := by
    change 0 ≤ Real.log (T.pl.P 1).N ^ Cg (T.pl.P 1).β
    have : 1 ≤ (T.pl.P 1).N := by rw [← hN1]; exact hNge1
    exact Real.rpow_nonneg (Real.log_nonneg this) _
  rw [hb]
  set β := (T.pl.P 1).β
  set N := T.pl.N 1
  have hG2 : T.gaugeL Cg 1 ^ 2 ≤ (N ^ (β / 4)) ^ 2 := pow_le_pow_left₀ hG0 hG 2
  calc 16 * N ^ (-2 + 2 * β) * T.gaugeL Cg 1 ^ 2
      ≤ 16 * N ^ (-2 + 2 * β) * (N ^ (β / 4)) ^ 2 := mul_le_mul_of_nonneg_left hG2 (by positivity)
    _ = 16 * (N ^ (-2 + 2 * β) * (N ^ (β / 4) * N ^ (β / 4))) := by ring
    _ = 16 * N ^ (-2 + 5 / 2 * β) := by
        rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos,
          show -2 + 2 * β + (β / 4 + β / 4) = -2 + 5 / 2 * β by ring]
    _ ≤ 16 * N ^ (-1 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)) (by norm_num)
    _ ≤ 1 := by
        rw [Real.rpow_neg_one]
        rw [mul_inv_le_iff₀ hNpos]; linarith

/-- Before `t_m` the normal node component is at most `N^(-1+β) P`. -/
theorem timeRegR_zero_aux_PhiG (Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hng : ∀ m : ℕ, 1 ≤ m → T.LnodeGrow Cg m (T.pl.tIn m) (T.pl.t m)) :
    ∀ m : ℕ, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t → t < T.pl.t m →
      |inner ℝ (T.pl.xi m t) (T.nodeRel m t)| ≤ T.pl.N m ^ (-1 + (T.pl.P m).β) * T.gaugeL Cg m := by
  intro m hm t _ htIn htm
  exact (hng m hm).phase le_rfl t ⟨htIn, htm.le⟩

/-- `Snd` and `SndGrow` are at most `CS N^(-2+4β) P`. -/
theorem timeRegR_zero_aux_S4 (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (n : ℕ) :
    ∃ CS : ℝ, 0 ≤ CS ∧ ∀ m : ℕ, 1 ≤ m →
      Snd Cg T n m ≤ CS * (T.pl.N m ^ (-(2 : ℝ) + 4 * (T.pl.P m).β) *
        (T.pl.P m).gauge (Cg (T.pl.P m).β)) ∧
      SndGrow Cg T n m ≤ CS * (T.pl.N m ^ (-(2 : ℝ) + 4 * (T.pl.P m).β) *
        (T.pl.P m).gauge (Cg (T.pl.P m).β)) := by
  obtain ⟨C1, hC1, h1⟩ := Snd_le_scale4_parked_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hΘ.crle n
  obtain ⟨C2, _, h2⟩ := Snd_le_scale4_grow_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg
      hΘ.crle hΘ.cg n
  refine ⟨max C1 C2, le_max_of_le_left hC1, fun m hm ↦ ?_⟩
  have hSR : T.StateRed Cg (m + 1) := (hT.state (m + 1) (by omega)).1
  have htm1 : T.pl.t m < T.pl.t (m + 1) :=
    hSR.t_mono (show m ≤ m + 1 by omega) (show m + 1 ≤ m + 1 from le_rfl) (by omega)
  have hI : T.pl.t m ∈ T.pl.I m := ⟨le_rfl, htm1.le⟩
  obtain ⟨-, -, hpde, -, -⟩ := hT.older m hm (T.pl.t m) hI m hm le_rfl
  obtain ⟨R₁, -, -, Kc, hRH, -⟩ := hpde
  obtain ⟨_, hgCrG, hG1⟩ :=
    timeReg_layer_ampRows_ring_s_cyl_6_aux_gaugeCr_le NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg
      hΘ.crle hΘ.cg m hm
  have hγm : 10 / T.pl.psi0 m ≤ T.gaugeL Cg m := le_trans hRH.gauge.gammaStar hgCrG
  have hm0 : m ≠ 0 := by omega
  have hNm : T.pl.N m = (T.pl.P m).N := by
    change (if m = 0 then T.pl.base.N0 else (T.pl.P m).N) = _; rw [ite_eq_right hm0]
  have hNpos : 0 < T.pl.N m := by rw [hNm]; linarith [hRH.gauge.N_ge, Real.exp_pos 1]
  have hX0 : 0 ≤ T.pl.N m ^ (-(2 : ℝ) + 4 * (T.pl.P m).β) * (T.pl.P m).gauge (Cg (T.pl.P m).β) :=
    mul_nonneg (Real.rpow_nonneg hNpos.le _) (zero_le_one.trans hG1)
  have e2 : (-2 + 4 * (T.pl.P m).β) = (-(2 : ℝ) + 4 * (T.pl.P m).β) := by norm_num
  constructor
  · have h := h1 m hm
    change envU Cg T n m * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m +
        T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m ≤ _
    refine h.trans ?_
    change C1 * (T.pl.N m ^ (-2 + 4 * (T.pl.P m).β) * T.gaugeL Cg m) ≤
      max C1 C2 * (T.pl.N m ^ (-(2 : ℝ) + 4 * (T.pl.P m).β) * T.gaugeL Cg m)
    rw [e2]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hX0
  · have h := h2 m hm hγm
    refine h.trans ?_
    change C2 * (T.pl.N m ^ (-2 + 4 * (T.pl.P m).β) * T.gaugeL Cg m) ≤
      max C1 C2 * (T.pl.N m ^ (-(2 : ℝ) + 4 * (T.pl.P m).β) * T.gaugeL Cg m)
    rw [e2]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hX0

/-- The slow rate at the end of the burn in is at most `8/5`. -/
theorem timeRegR_zero_aux_ramp85 (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) (hϖ : ∀ k, T.pl.varpiS k ≤ 8 / 5 * T.pl.N k) :
    ∀ m, 1 ≤ m → T.pl.slow (m - 1) (T.pl.tIn m + (T.pl.N (m - 1))⁻¹) ≤ 8 / 5 := by
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hman := (hT.state (k + 1) (by omega)).1.man_mem (k + 1) (by omega) le_rfl
  simp only [Nat.add_sub_cancel] at hman
  have htIn : T.pl.tIn (k + 1) = T.pl.t k := by rfl
  obtain ⟨-, -, hone, -, -, -⟩ := junkRatio_eventually_ring_aux_ladder NStar Cr Cg T hT
  have hN : 0 < T.pl.N k := lt_of_lt_of_le one_pos (hone k)
  have hϖ0 : 0 ≤ T.pl.varpiS k := cwt_rows_ring_aux_varpiS_nonneg NStar Cr Cg T hT k
  have hdt : T.pl.tIn (k + 1) + (T.pl.N k)⁻¹ - T.pl.manStart (k + 1) ≤ (T.pl.N k)⁻¹ := by grind
  change T.pl.psi0 (k + 1) * Real.sqrt (κc * T.pl.Agrad k (T.pl.manStart (k + 1))) *
      (T.pl.tIn (k + 1) + (T.pl.N k)⁻¹ - T.pl.manStart (k + 1)) ≤ 8 / 5
  have hϖeq : T.pl.psi0 (k + 1) * Real.sqrt (κc * T.pl.Agrad k (T.pl.manStart (k + 1))) =
      T.pl.varpiS k := rfl
  rw [hϖeq]
  calc T.pl.varpiS k * (T.pl.tIn (k + 1) + (T.pl.N k)⁻¹ - T.pl.manStart (k + 1))
      ≤ T.pl.varpiS k * (T.pl.N k)⁻¹ := mul_le_mul_of_nonneg_left hdt hϖ0
    _ ≤ 8 / 5 * T.pl.N k * (T.pl.N k)⁻¹ := mul_le_mul_of_nonneg_right (hϖ k) (inv_nonneg.2 hN.le)
    _ = 8 / 5 := by field_simp

end SolutionConstruction
end Ring
end EulerBlowup
