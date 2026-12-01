/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Original.Kit.MixedBounds
import BoussinesqBlowup.Original.Kit.ParamLinearOp
import BoussinesqBlowup.Original.StageStep.StepRecords.RunFacts.ParkingTime
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.ExponentialBounds
import PDE.DistributionTheory.TestFunction.IntegrationByParts
import PDE.FDeriv.PartialDeriv.Support

public import BoussinesqBlowup.Original.SolutionConstruction.TimeRegularity.TimeRegLayer
import CAS.CEGA
public import BoussinesqBlowup.Original.TowerData.Ledger

/-!
# Uniform time rows and the tail threshold

`NthrTail`, chosen by `nthrTail_eventually`, is the threshold above which `j + 1` time derivatives
at the structured rate cost less than the smallness of a layer, so that the tail of the layers
sums. The `designed_residual_rows_zero_aux_...` lemmas collect the support, integral and `C^k`
facts on the built layers, the base and the stirrer, and write the designed residuals before `t K`
as finite sums of the ledger pieces of the switched layers. Uniform time rows pass to sums,
products, spatial partials and transport terms (`designed_residual_rows_aux_ur_...`), and hold for
each switched layer and for the stirrer fields.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace SolutionConstruction

open Layer Tower

variable {κ : ℝ} {Pr : Profiles}

open Reg PDE

/-- For large `N`, `j + 1` time derivatives at the structured rate cost less than the layer's
smallness: `(Kreg (log N)^E Nprev^3)^(j + 1) (J + 2) N^(-1/4) ≤ N^(-1/8)` whenever `Nprev` is at
most the gauge and `j ≤ m0`. -/
theorem nthrTail_eventually (Pr : Profiles) (Cg : ℝ → ℝ) (β : ℝ) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ (Nprev : ℝ), 1 ≤ Nprev → Nprev ≤ Real.log N ^ Cg β →
    ∀ j ≤ Tower.m0β β,
      (Layer.Kreg j β * Real.log N ^ EregS7 Pr Cg j β * Nprev ^ 3) ^ (j + 1) *
        ((((Tower.Jβ β : ℕ) : ℝ) + 2) * N ^ (-(1 / 4 : ℝ))) ≤
        N ^ (-(1 / 8 : ℝ)) := by
  obtain ⟨A, a, hA0, ha0, hunit⟩ := nthrReg_eventually_aux_unit Pr Cg β
  have E1 := Tower.absExplicit_eventually_evt_aux (a * (Tower.m0β β + 1)) (1 / 8)
    ((A + 1) ^ (Tower.m0β β + 1) * ((((Tower.Jβ β : ℕ) : ℝ) + 2))) (by norm_num) (by positivity)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (E1.and (Filter.eventually_ge_atTop (3 : ℝ)))
  refine ⟨N₀, fun N hN Nprev h1 h2 j hj ↦ ?_⟩
  obtain ⟨e1, hN3⟩ := hN₀ N hN
  have hNpos : 0 < N := by linarith
  have hlog1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hNpos]
    have := Real.exp_one_lt_d9; linarith
  have hlog0 : 0 ≤ Real.log N := by linarith
  have hu := hunit N hN3 Nprev h1 h2 j hj
  set u := Layer.Kreg j β * Real.log N ^ EregS7 Pr Cg j β * Nprev ^ 3
  have hLa1 : 1 ≤ Real.log N ^ a := Real.one_le_rpow hlog1 ha0
  have hJ : (0 : ℝ) ≤ ((Tower.Jβ β : ℕ) : ℝ) + 2 := by positivity
  have hq : 0 ≤ N ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hNpos.le _
  have hpow : u ^ (j + 1) ≤ (A + 1) ^ (Tower.m0β β + 1) * Real.log N ^ (a * (Tower.m0β β + 1)) := by
    calc u ^ (j + 1) ≤ |u| ^ (j + 1) := by rw [← abs_pow]; exact le_abs_self _
      _ ≤ (|u| + 1) ^ (j + 1) := by gcongr; linarith
      _ ≤ (|u| + 1) ^ (Tower.m0β β + 1) := pow_le_pow_right₀ (by linarith [abs_nonneg u]) (by omega)
      _ ≤ ((A + 1) * Real.log N ^ a) ^ (Tower.m0β β + 1) := by
          gcongr
          nlinarith [hu, hLa1, hA0]
      _ = (A + 1) ^ (Tower.m0β β + 1) * Real.log N ^ (a * (Tower.m0β β + 1)) := by
          rw [mul_pow, ← Real.rpow_natCast (Real.log N ^ a), ← Real.rpow_mul hlog0];
              push_cast; ring_nf
  calc u ^ (j + 1) * ((((Tower.Jβ β : ℕ) : ℝ) + 2) * N ^ (-(1 / 4 : ℝ)))
      ≤ ((A + 1) ^ (Tower.m0β β + 1) * Real.log N ^ (a * (Tower.m0β β + 1))) *
        ((((Tower.Jβ β : ℕ) : ℝ) + 2) * N ^ (-(1 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_right hpow (mul_nonneg hJ hq)
    _ = ((A + 1) ^ (Tower.m0β β + 1) * (((Tower.Jβ β : ℕ) : ℝ) + 2) * Real.log N ^
        (a * (Tower.m0β β + 1))) *
        N ^ (-(1 / 4 : ℝ)) := by ring
    _ ≤ N ^ (1 / 8 : ℝ) * N ^ (-(1 / 4 : ℝ)) := mul_le_mul_of_nonneg_right e1 hq
    _ = N ^ (-(1 / 8 : ℝ)) := by rw [← Real.rpow_add hNpos]; norm_num

/-- The tail threshold chosen by `nthrTail_eventually`. -/
def NthrTail (Pr : Profiles) (Cg : ℝ → ℝ) (β : ℝ) : ℝ :=
  if 0 < β then Classical.choose (nthrTail_eventually Pr Cg β) else 0

/-- Above `NthrTail` the bound of `nthrTail_eventually` holds. -/
theorem nthrTail_spec (Pr : Profiles) (Cg : ℝ → ℝ) (β N : ℝ) (hβ : 0 < β)
    (hN : NthrTail Pr Cg β ≤ N) :
    ∀ (Nprev : ℝ), 1 ≤ Nprev → Nprev ≤ Real.log N ^ Cg β → ∀ j ≤ Tower.m0β β,
      (Layer.Kreg j β * Real.log N ^ EregS7 Pr Cg j β * Nprev ^ 3) ^ (j + 1) *
        ((((Tower.Jβ β : ℕ) : ℝ) + 2) * N ^ (-(1 / 4 : ℝ))) ≤
        N ^ (-(1 / 8 : ℝ)) := by
  unfold NthrTail at hN
  simp only [hβ, ↓reduceIte] at hN
  exact Classical.choose_spec (nthrTail_eventually Pr Cg β) N hN

/-- A perpendicular gradient is divergence free. -/
private theorem designed_residual_rows_zero_aux_div_perpGrad (φ : R2 → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (x : R2) :
    div2 (perpGrad φ) x = 0 := by
  have hdf : Differentiable ℝ (fderiv ℝ φ) :=
    (contDiff_infty_iff_fderiv.mp hφ).2.differentiable (by simp)
  have h0 : (fun y ↦ (perpGrad φ y) 0) = fun y ↦ -(pd 1 φ y) := by funext y; simp [perpGrad, e]
  have h1 : (fun y ↦ (perpGrad φ y) 1) = fun y ↦ pd 0 φ y := by funext y; simp [perpGrad, e]
  have hmix : ∀ i j : Fin 2, pd i (fun y ↦ pd j φ y) x = fderiv ℝ (fderiv ℝ φ) x (e i) (e j) := by
    intro i j
    change fderiv ℝ (fun y ↦ fderiv ℝ φ y (e j)) x (e i) = _
    rw [fderiv_clm_apply (hdf x) (differentiableAt_const _)]
    simp
  have hsymm : IsSymmSndFDerivAt ℝ φ x :=
    hφ.contDiffAt.isSymmSndFDerivAt
      (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
  have hneg : pd 0 (fun y ↦ -(pd 1 φ y)) x = -(pd 0 (fun y ↦ pd 1 φ y) x) := by
    change fderiv ℝ (fun y ↦ -(pd 1 φ y)) x (e 0) = _
    rw [show (fun y ↦ -(pd 1 φ y)) = -(fun y ↦ pd 1 φ y) from rfl, fderiv_neg]
    rfl
  unfold div2
  rw [h0, h1, hneg, hmix 0 1, hmix 1 0, hsymm (e 0) (e 1)]
  ring

/-- The Laplacian of a compactly supported smooth function integrates to zero. -/
private theorem designed_residual_rows_zero_aux_int_lap (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) : ∫ x, lap g x = 0 := by
  have hpd : ∀ i, ContDiff ℝ ∞ (pd i g) := fun i ↦ contDiff_top_partialDeriv (i := i) hg
  have hpdc : ∀ i, HasCompactSupport (pd i g) := fun i ↦ hc.fderiv_apply (𝕜 := ℝ) (e i)
  have hint : ∀ i, Integrable (pd i (pd i g)) := fun i ↦
    (contDiff_top_partialDeriv (i := i) (hpd i)).continuous.integrable_of_hasCompactSupport
      ((hpdc i).fderiv_apply (𝕜 := ℝ) (e i))
  unfold lap
  have h0 : ∫ x, pd 0 (pd 0 g) x = 0 :=
    PDE.DistributionTheory.integral_partialDeriv_eq_zero_of_hasCompactSupport 0
        ((hpd 0).of_le (by norm_cast)) (hpdc 0)
  have h1 : ∫ x, pd 1 (pd 1 g) x = 0 :=
    PDE.DistributionTheory.integral_partialDeriv_eq_zero_of_hasCompactSupport 1
        ((hpd 1).of_le (by norm_cast)) (hpdc 1)
  rw [integral_add (hint 0) (hint 1), h0, h1, add_zero]

/-- The curl of a compactly supported smooth field integrates to zero. -/
private theorem designed_residual_rows_zero_aux_int_curl (v : R2 → R2)
    (hv : ∀ i, ContDiff ℝ ∞ (fun y ↦ v y i))
    (hc : ∀ i, HasCompactSupport (fun y ↦ v y i)) : ∫ x, curl2 v x = 0 := by
  have hint : ∀ i j, Integrable (pd i (fun y ↦ v y j)) := fun i j ↦
    (contDiff_top_partialDeriv (i := i) (hv j)).continuous.integrable_of_hasCompactSupport
      ((hc j).fderiv_apply (𝕜 := ℝ) (e i))
  unfold curl2
  have h0 : ∫ x, pd 0 (fun y ↦ v y 1) x = 0 :=
    PDE.DistributionTheory.integral_partialDeriv_eq_zero_of_hasCompactSupport 0
        ((hv 1).of_le (by norm_cast)) (hc 1)
  have h1 : ∫ x, pd 1 (fun y ↦ v y 0) x = 0 :=
    PDE.DistributionTheory.integral_partialDeriv_eq_zero_of_hasCompactSupport 1
        ((hv 0).of_le (by norm_cast)) (hc 0)
  rw [integral_sub (hint 0 1) (hint 1 0), h0, h1, sub_zero]

/-- Transport by a divergence free field of a compactly supported function integrates to zero. -/
theorem designed_residual_rows_zero_aux_int_advect (u : R2 → R2) (g : R2 → ℝ)
    (hu : ∀ i, ContDiff ℝ ∞ (fun y ↦ u y i))
    (hdiv : ∀ x, div2 u x = 0) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
      ∫ x, advect u g x = 0 := by
  have hint : ∀ i, Integrable (fun x ↦ u x i * pd i g x) := fun i ↦
    ((hu i).continuous.mul
      (contDiff_top_partialDeriv (i := i) hg).continuous).integrable_of_hasCompactSupport
      ((hc.fderiv_apply (𝕜 := ℝ) (e i)).mul_left)
  have hibp : ∀ i, ∫ x, u x i * pd i g x = - ∫ x, pd i (fun y ↦ u y i) x * g x := by
    intro i
    have h := lerayQ_ker_auxIBP g (fun y ↦ u y i) hg hc (hu i) i
    have e1 : (fun x ↦ u x i * pd i g x) = fun x ↦ pd i g x * u x i := by funext x; ring
    calc ∫ x, u x i * pd i g x = -(- ∫ x, pd i g x * u x i) := by rw [e1]; ring
      _ = -(∫ x, g x * pd i (fun y ↦ u y i) x) := by rw [h]
      _ = - ∫ x, pd i (fun y ↦ u y i) x * g x := by
        congr 1; exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  unfold advect
  rw [integral_add (hint 0) (hint 1), hibp 0, hibp 1]
  have h5 : (fun x ↦ pd 0 (fun y ↦ u y 0) x * g x) = fun x ↦ -(pd 1 (fun y ↦ u y 1) x * g x) := by
    funext x
    have h := hdiv x
    unfold div2 at h
    linear_combination g x * h
  have h6 : ∫ x, pd 0 (fun y ↦ u y 0) x * g x = - ∫ x, pd 1 (fun y ↦ u y 1) x * g x := by
    rw [h5, integral_neg]
  rw [h6]; ring

/-- A compactly supported function vanishes outside some ball. -/
theorem designed_residual_rows_zero_aux_radius (g : R2 → ℝ) (hc : HasCompactSupport g) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ x : R2, r < ‖x‖ → x ∉ tsupport g := by
  obtain ⟨r, hr⟩ := hc.isCompact.isBounded.subset_closedBall (0 : R2)
  refine ⟨max r 0, le_max_right _ _, fun x hx hmem ↦ ?_⟩
  have h := hr hmem
  rw [Metric.mem_closedBall, dist_zero_right] at h
  linarith [le_max_left r 0]

/-- `γ⋆ ℓ ≤ 1` for every built layer. -/
private theorem designed_residual_rows_zero_aux_gammaell (NStar Cg : ℝ → ℝ) (Kexp : ℕ)
    (hNdom : ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (m : ℕ) (hm : 1 ≤ m) :
    (T.P m).gammaStar * (T.P m).ell ≤ 1 := by
  obtain ⟨-, hg1, hγ, -, hgN, -, -, -⟩ :=
    parked_sum_two_points_aux_layer NStar Cg Kexp hNdom T hT m hm
  have hN : T.N m = (T.P m).N := by unfold TowerData.N; rw [ite_eq_right (by omega)]
  rw [hN] at hgN
  have hNpos : 0 < (T.P m).N := Real.exp_pos _
  have hN1 : 1 ≤ (T.P m).N := by
    have hmono := theta_bounded_mono_aux NStar Cg T hT
    have hI : T.t m ∈ T.I m := ⟨le_rfl, hmono (by omega)⟩
    obtain ⟨-, -, ⟨R, _, _, K, _, hG, -⟩, -⟩ := hT.older m hm (T.t m) hI m hm le_rfl
    linarith [hG.N_ge, Real.add_one_le_exp (1 : ℝ)]
  have hell : (T.P m).ell ≤ (T.P m).N ^ (-((T.P m).β / 2)) := by
    unfold LayerParams.ell
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [(T.P m).β_pos])
  calc (T.P m).gammaStar * (T.P m).ell ≤ (T.P m).gauge (Cg (T.P m).β) * (T.P m).N ^
        (-((T.P m).β / 2)) :=
        mul_le_mul hγ hell (Real.rpow_nonneg hNpos.le _) (by linarith)
    _ ≤ 0.0064 := hgN
    _ ≤ 1 := by norm_num

/-- Every built layer is smooth and compactly supported at every time, in temperature and vorticity.
-/
theorem designed_residual_rows_zero_aux_layer (NStar Cg : ℝ → ℝ) (Kexp : ℕ)
    (hNdom : ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (m : ℕ) (hm : 1 ≤ m) (τ : ℝ)
    (hτin : T.tIn m ≤ τ)
    (hτ : τ < T.Tstar) :
    (∀ x : R2, 1 < ‖x‖ → x ∉ tsupport Pr.χc → T.θL m τ x = 0 ∧ T.omL m τ x = 0) ∧
    ∫ x, T.omL m τ x = 0 ∧
    T.uL m τ = biotSavart (T.omL m τ) ∧
    ContDiff ℝ ∞ (T.θL m τ) ∧ ContDiff ℝ ∞ (T.omL m τ) ∧
    HasCompactSupport (T.θL m τ) ∧ HasCompactSupport (T.omL m τ) := by
  have hmono := theta_bounded_mono_aux NStar Cg T hT
  obtain ⟨hbdd, -, -, -⟩ := Tstar_le NStar Cg T hT
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, τ < T.t k₀ := by
    unfold TowerData.Tstar at hτ; exact (lt_ciSup_iff hbdd).1 hτ
  obtain ⟨k', hk'⟩ : ∃ k', k' = max k₀ m + 1 := ⟨_, rfl⟩
  have hk1 : 1 ≤ k' := by omega
  have hk2 : 2 ≤ k' + 1 := by omega
  have hmk : m ≤ k' + 1 := by omega
  have htk' : τ ≤ T.t (k' + 1) := le_trans hk₀.le (hmono (by omega))
  obtain ⟨hD, hrun⟩ := hT.run k' hk1
  have hI : T.t (k' + 1) ∈ T.I (k' + 1) := ⟨le_rfl, hmono (by omega)⟩
  obtain ⟨-, -, ⟨R, hKin, _, K, _, _, -⟩, -⟩ :=
    hT.older (k' + 1) (by omega) (T.t (k' + 1)) hI m hm hmk
  obtain ⟨tv, hSO⟩ := hT.sizes (k' + 1) (by omega) (T.t (k' + 1)) hI m hm hmk R hKin
  have hera : τ ∈ Icc (T.bg m (T.t (k' + 1))).tIn (T.bg m (T.t (k' + 1))).τ := ⟨hτin, htk'⟩
  have hreal := hrun.realised m hm hmk R hKin τ ⟨hτin, htk'⟩
  have hθf : T.θL m τ = Layer.thetaLayer Pr (T.P m) R (T.N (m - 1)) τ := funext fun x ↦ (hreal x).1
  have hωf : T.omL m τ = Layer.omegaLayer Pr (T.P m) R (T.N (m - 1)) τ :=
    funext fun x ↦ (hreal x).2.1
  have huf : T.uL m τ = Layer.uLayer Pr (T.P m) R (T.N (m - 1)) τ := funext fun x ↦ (hreal x).2.2
  have hγℓ := designed_residual_rows_zero_aux_gammaell NStar Cg Kexp hNdom T hT m hm
  obtain ⟨hcθ, hcω, -⟩ := bg_coeff_smooth_aux_layer_cut NStar Cg hNuni T hT m hm (k' + 1) hk2 hmk
  have hsl : ∀ (G : ℝ → R2 → ℝ),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.tIn m ≤ z.1 then G z.1 z.2 else 0)
      (Iic (T.t (k' + 1)) ×ˢ univ) → ContDiff ℝ ∞ (G τ) := by
    intro G hGc
    have h := hGc.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun y ↦
        ⟨(htk' : τ ∈ Iic (T.t (k' + 1))), mem_univ y⟩)
    convert h using 1
    funext y; simp [hτin]
  have hθs : ContDiff ℝ ∞ (T.θL m τ) := hsl (T.θL m) hcθ
  have hωs : ContDiff ℝ ∞ (T.omL m τ) := hsl (T.omL m) hcω
  have hsθ := hSO.supp_th τ hera
  have hsω := hSO.supp_om τ hera
  have hball1 : ∀ x : R2, 1 < ‖x‖ →
      x ∉ Metric.closedBall (0 : R2) ((T.P m).gammaStar * (T.P m).ell) := by
    intro x hx hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    linarith
  have hθc : HasCompactSupport (T.θL m τ) := by
    rw [hθf]
    exact IsCompact.of_isClosed_subset (isCompact_closedBall _ _) (isClosed_tsupport _) hsθ
  have hωc : HasCompactSupport (T.omL m τ) := by
    rw [hωf]
    exact IsCompact.of_isClosed_subset ((isCompact_closedBall _ _).union Pr.hχc.compact)
        (isClosed_tsupport _) hsω
  refine ⟨fun x hx hxc ↦ ⟨?_, ?_⟩, ?_, ?_, hθs, hωs, hθc, hωc⟩
  · rw [hθf]
    exact image_eq_zero_of_notMem_tsupport (fun h ↦ hball1 x hx (hsθ h))
  · rw [hωf]
    refine image_eq_zero_of_notMem_tsupport (fun h ↦ ?_)
    rcases hsω h with h1 | h1
    · exact hball1 x hx h1
    · exact hxc h1
  · rw [hωf]; exact hSO.meanZero τ hera
  · rw [huf, hωf]; rfl

/-- The base stream function is smooth. -/
private theorem designed_residual_rows_zero_aux_basePsi_smooth (T : TowerData κ Pr) (τ : ℝ) :
    ContDiff ℝ ∞ (T.basePsi τ) := by
  unfold TowerData.basePsi
  have hin : ContDiff ℝ ∞ (fun x : R2 ↦ inner ℝ (T.xi 0 τ) x) := contDiff_const.inner ℝ contDiff_id
  exact ((contDiff_const.mul (Real.contDiff_cos.comp hin)).mul
      (Pr.hχ.smooth.comp (stepFacts_suppliers_aux_rot_contDiff _)))

/-- The base layer vanishes outside a fixed ball before `Tstar`, is smooth, compactly supported and
has divergence free velocity. -/
theorem designed_residual_rows_zero_aux_base (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ τ : ℝ, 0 ≤ τ → τ < T.Tstar →
      (∀ x : R2, r < ‖x‖ → T.θL 0 τ x = 0 ∧ T.omL 0 τ x = 0 ∧ T.uL 0 τ x = 0) ∧
      ∫ x, T.omL 0 τ x = 0 ∧ (∀ x, div2 (T.uL 0 τ) x = 0) ∧
      ContDiff ℝ ∞ (T.θL 0 τ) ∧ ContDiff ℝ ∞ (T.omL 0 τ) ∧
      (∀ i, ContDiff ℝ ∞ (fun y ↦ T.uL 0 τ y i)) ∧
      HasCompactSupport (T.θL 0 τ) ∧ HasCompactSupport (T.omL 0 τ) := by
  obtain ⟨r, hr0, hr⟩ := designed_residual_rows_zero_aux_radius Pr.χ0 Pr.hχ.compact
  refine ⟨r, hr0, fun τ hτ0 hτ ↦ ?_⟩
  have hτ' : τ < (τ + T.Tstar) / 2 := by linarith
  obtain ⟨hjθ, hjω, hju⟩ :=
    bg_coeff_smooth_aux_base_jointSmooth NStar Cg T hT ((τ + T.Tstar) / 2) (by linarith)
    (by linarith)
  have hmem : τ ∈ Icc 0 ((τ + T.Tstar) / 2) := ⟨hτ0, hτ'.le⟩
  have hslice : ∀ (G : ℝ → R2 → ℝ),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ G z.1 z.2) (Icc 0 ((τ + T.Tstar) / 2) ×ˢ univ) →
      ContDiff ℝ ∞ (G τ) := fun G hG ↦
    hG.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun y ↦ ⟨hmem, mem_univ y⟩)
  have hθs : ContDiff ℝ ∞ (T.θL 0 τ) := hslice (T.θL 0) hjθ
  have hωs : ContDiff ℝ ∞ (T.omL 0 τ) := hslice (T.omL 0) hjω
  have hus : ∀ i, ContDiff ℝ ∞ (fun y ↦ T.uL 0 τ y i) :=
    fun i ↦ hslice (fun t y ↦ T.uL 0 t y i) (hju i)
  have hU : IsOpen {x : R2 | r < ‖x‖} := isOpen_lt continuous_const continuous_norm
  have hχ0 : ∀ x : R2, r < ‖x‖ → Pr.χ0 (rot (-(T.ψ τ)) x) = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    apply hr
    rwa [TowerEstimates.TowerData.siteJets_base_aux_norm_rot]
  have hθ0 : ∀ x : R2, r < ‖x‖ → T.θL 0 τ x = 0 := by
    intro x hx
    rw [hT.base.theta0 τ hτ0 x, hχ0 x hx, mul_zero]
  have hΨ0 : ∀ x ∈ {x : R2 | r < ‖x‖}, T.basePsi τ x = 0 := by
    intro x hx
    unfold TowerData.basePsi
    rw [hχ0 x hx, mul_zero]
  have hu0f : T.uL 0 τ = perpGrad (T.basePsi τ) := funext fun x ↦ hT.base.u0 τ hτ0 x
  have hu0 : ∀ x : R2, r < ‖x‖ → T.uL 0 τ x = 0 := by
    intro x hx
    rw [hu0f]
    simp [perpGrad, Layer.pd_eq_zero_of_eqOn_zero hU hΨ0 _ x hx]
  have hω0f : T.omL 0 τ = curl2 (T.uL 0 τ) := funext fun x ↦ hT.base.om0 τ hτ0 x
  have hω0 : ∀ x : R2, r < ‖x‖ → T.omL 0 τ x = 0 := by
    intro x hx
    rw [hω0f]
    unfold curl2
    rw [Layer.pd_eq_zero_of_eqOn_zero hU (fun y hy ↦ by simp [hu0 y hy]) _ x hx,
      Layer.pd_eq_zero_of_eqOn_zero hU (fun y hy ↦ by simp [hu0 y hy]) _ x hx, sub_zero]
  have hcs : ∀ (g : R2 → ℝ), (∀ x : R2, r < ‖x‖ → g x = 0) → HasCompactSupport g := by
    intro g hg
    refine HasCompactSupport.intro (isCompact_closedBall (0 : R2) r) (fun x hx ↦ hg x ?_)
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact hx
  have hθc := hcs _ hθ0
  have hωc := hcs _ hω0
  have huc : ∀ i, HasCompactSupport (fun y ↦ T.uL 0 τ y i) :=
    fun i ↦ hcs _ (fun x hx ↦ by simp [hu0 x hx])
  refine ⟨fun x hx ↦ ⟨hθ0 x hx, hω0 x hx, hu0 x hx⟩, ?_, ?_, hθs, hωs, hus, hθc, hωc⟩
  · rw [hω0f]; exact designed_residual_rows_zero_aux_int_curl _ hus huc
  · intro x; rw [hu0f]; exact designed_residual_rows_zero_aux_div_perpGrad _
        (designed_residual_rows_zero_aux_basePsi_smooth T τ) x

/-- The stirrer fields vanish outside a fixed ball, the stirrer vorticity has mean zero and the
stirrer velocity is divergence free and smooth. -/
theorem designed_residual_rows_zero_aux_steer (T : TowerData κ Pr) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ τ : ℝ,
      (∀ x : R2, r < ‖x‖ → T.omSt τ x = 0 ∧ T.uSt τ x = 0) ∧
      ∫ x, T.omSt τ x = 0 ∧ (∀ x, div2 (T.uSt τ) x = 0) ∧
      ContDiff ℝ ∞ (T.omSt τ) ∧ (∀ i, ContDiff ℝ ∞ (fun y ↦ T.uSt τ y i)) ∧
      HasCompactSupport (T.omSt τ) := by
  obtain ⟨r, hr0, hr⟩ := designed_residual_rows_zero_aux_radius Pr.H Pr.hH.compact
  have hH := Pr.hH.smooth
  have hpds : ∀ i : Fin 2, ContDiff ℝ ∞ (pd i Pr.H) := fun i ↦ contDiff_top_partialDeriv (i := i) hH
  have hlap : ContDiff ℝ ∞ (lap Pr.H) := by
    unfold lap
    exact (contDiff_top_partialDeriv (i := 0) (hpds 0)).add
        (contDiff_top_partialDeriv (i := 1) (hpds 1))
  have hpg : ∀ i, ContDiff ℝ ∞ (fun y ↦ perpGrad Pr.H y i) := by
    intro i
    have h : ContDiff ℝ ∞ (perpGrad Pr.H) := by
      unfold perpGrad
      exact ((hpds 1).neg.smul contDiff_const).add ((hpds 0).smul contDiff_const)
    exact contDiff_euclidean.1 h i
  have hU : IsOpen {x : R2 | r < ‖x‖} := isOpen_lt continuous_const continuous_norm
  have hHz : ∀ x ∈ {x : R2 | r < ‖x‖}, Pr.H x = 0 :=
    fun x hx ↦ image_eq_zero_of_notMem_tsupport (hr x hx)
  have hpdz : ∀ i, ∀ x ∈ {x : R2 | r < ‖x‖}, pd i Pr.H x = 0 :=
    fun i x hx ↦ Layer.pd_eq_zero_of_eqOn_zero hU hHz i x hx
  have hlapz : ∀ x : R2, r < ‖x‖ → lap Pr.H x = 0 := by
    intro x hx
    unfold lap
    rw [Layer.pd_eq_zero_of_eqOn_zero hU (hpdz 0) _ x hx,
        Layer.pd_eq_zero_of_eqOn_zero hU (hpdz 1) _ x hx, add_zero]
  have hpgz : ∀ x : R2, r < ‖x‖ → perpGrad Pr.H x = 0 := by
    intro x hx
    simp [perpGrad, hpdz 0 x hx, hpdz 1 x hx]
  refine ⟨r, hr0, fun τ ↦ ⟨fun x hx ↦ ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
  · unfold TowerData.omSt; rw [hlapz x hx, mul_zero]
  · unfold TowerData.uSt; rw [hpgz x hx, smul_zero]
  · unfold TowerData.omSt
    rw [integral_const_mul, designed_residual_rows_zero_aux_int_lap Pr.H hH Pr.hH.compact, mul_zero]
  · intro x
    have hd : ∀ i, Differentiable ℝ (fun y ↦ perpGrad Pr.H y i) :=
      fun i ↦ (hpg i).differentiable (by simp)
    have hcomp : ∀ i, (fun y ↦ T.uSt τ y i) = fun y ↦ deriv T.ψ τ * perpGrad Pr.H y i := by
      intro i; funext y; simp [TowerData.uSt]
    have hpdmul : ∀ i, pd i (fun y ↦ deriv T.ψ τ * perpGrad Pr.H y i) x =
        deriv T.ψ τ * pd i (fun y ↦ perpGrad Pr.H y i) x := by
      intro i
      change fderiv ℝ (fun y ↦ deriv T.ψ τ * perpGrad Pr.H y i) x (e i) =
          deriv T.ψ τ * fderiv ℝ (fun y ↦ perpGrad Pr.H y i) x (e i)
      rw [fderiv_const_mul ((hd i) x)]
      rfl
    have h0 := designed_residual_rows_zero_aux_div_perpGrad Pr.H hH x
    unfold div2 at h0 ⊢
    rw [hcomp 0, hcomp 1, hpdmul 0, hpdmul 1, ← mul_add, h0, mul_zero]
  · unfold TowerData.omSt; exact contDiff_const.mul hlap
  · intro i
    have hcomp : (fun y ↦ T.uSt τ y i) = fun y ↦ deriv T.ψ τ * perpGrad Pr.H y i := by rfl
    rw [hcomp]; exact contDiff_const.mul (hpg i)
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : R2) r) (fun x hx ↦ ?_)
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    unfold TowerData.omSt; rw [hlapz x hx, mul_zero]

/-- Transport is bilinear. -/
theorem designed_residual_rows_zero_aux_advect_add (u v : R2 → R2) (f g : R2 → ℝ) (x : R2)
    (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    advect (fun y ↦ u y + v y) (fun y ↦ f y + g y) x = advect u f x + advect u g x + advect v f x +
      advect v g x := by
  have hpd : ∀ i, pd i (fun y ↦ f y + g y) x = pd i f x + pd i g x := by
    intro i
    change fderiv ℝ (fun y ↦ f y + g y) x (e i) = fderiv ℝ f x (e i) + fderiv ℝ g x (e i)
    rw [fderiv_fun_add hf hg]; rfl
  simp only [advect, hpd, PiLp.add_apply]
  ring

/-- For a smooth function the derivative within a set at an interior time is the derivative. -/
theorem designed_residual_rows_zero_aux_dw_eq (g : ℝ → ℝ) (s : ℝ)
    (hg : ContDiffOn ℝ ∞ g (Iic s))
    (t : ℝ) (hts : t < s)
    (S : Set ℝ) (hS : UniqueDiffWithinAt ℝ S t) : derivWithin g S t = deriv g t := by
  have hd : DifferentiableAt ℝ g t :=
    ((hg.differentiableOn (by simp)) t (hts.le : t ∈ Iic s)).differentiableAt (Iic_mem_nhds hts)
  exact hd.derivWithin hS

/-- At a time before `t K` the designed residuals are the finite sums of the ledger pieces of the
switched layers, plus the stirrer residual for the vorticity. -/
theorem designed_residual_rows_zero_aux_total (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (t : ℝ) (ht : t ∈ Ico 0 T.Tstar)
    (K : ℕ) (hK2 : 2 ≤ K)
    (hK : t < T.t K) :
    (∀ x : R2, Designed.fTheta T t x = ∑ m ∈ Finset.range (K + 1),
      Tower.fTheta T.uSt (fun i τ y ↦ if T.tIn i ≤ τ then T.uL i τ y else 0)
        (fun i τ y ↦ if T.tIn i ≤ τ then T.θL i τ y else 0) m t x) ∧
    (∀ x : R2, Designed.fOmega T t x = (∑ m ∈ Finset.range (K + 1),
      Tower.fOmega κ T.uSt T.omSt (fun i τ y ↦ if T.tIn i ≤ τ then T.uL i τ y else 0)
        (fun i τ y ↦ if T.tIn i ≤ τ then T.θL i τ y else 0)
        (fun i τ y ↦ if T.tIn i ≤ τ then T.omL i τ y else 0) m t x) +
          Tower.fSteer T.uSt T.omSt t x) := by
  obtain ⟨-, -, _, -⟩ := Tstar_le NStar Cg T hT
  have ht00 : T.tIn 0 = 0 := by
    change T.t (0 - 1) = 0; rw [Nat.zero_sub]; exact (hT.state 1 le_rfl).1.t_zero
  have hτ' : t < (t + T.Tstar) / 2 := by linarith [ht.2]
  obtain ⟨hbθ, hbω, _⟩ := bg_coeff_smooth_aux_base_jointSmooth NStar Cg T hT ((t + T.Tstar) / 2)
      (by linarith [ht.1])
    (by linarith [ht.2])
  obtain ⟨hdψ, hdeq⟩ := bg_coeff_smooth_aux_steer NStar Cg T hT ((t + T.Tstar) / 2)
      (by linarith [ht.1]) (by linarith [ht.2])
  have hnhd : Icc 0 ((t + T.Tstar) / 2) ∈ 𝓝[Ici (0 : ℝ)] t := by
    have h1 : Ici (0 : ℝ) ∩ Iio ((t + T.Tstar) / 2) ∈ 𝓝[Ici (0 : ℝ)] t :=
      Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hτ'))
    exact Filter.mem_of_superset h1 (fun s hs ↦ ⟨hs.1, hs.2.le⟩)
  have hmem : t ∈ Icc 0 ((t + T.Tstar) / 2) := ⟨ht.1, hτ'.le⟩
  have hnhd' : Ici (0 : ℝ) ∩ Iio ((t + T.Tstar) / 2) ∈ 𝓝[Ici (0 : ℝ)] t :=
    Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hτ'))
  have hcutd : ∀ i, i < K + 1 → ∀ x : R2,
      (DifferentiableWithinAt ℝ (fun τ ↦
        (fun i τ y ↦ if T.tIn i ≤ τ then T.θL i τ y else 0) i τ x) (Ici 0) t ∧
       DifferentiableWithinAt ℝ (fun τ ↦
         (fun i τ y ↦ if T.tIn i ≤ τ then T.omL i τ y else 0) i τ x) (Ici 0) t) ∧
      (DifferentiableAt ℝ ((fun i τ y ↦ if T.tIn i ≤ τ then T.θL i τ y else 0) i t) x ∧
       DifferentiableAt ℝ ((fun i τ y ↦ if T.tIn i ≤ τ then T.omL i τ y else 0) i t) x) := by
    intro i hi x
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      have hon : ∀ τ : ℝ, τ ∈ Ici (0 : ℝ) → T.tIn 0 ≤ τ := fun τ hτ ↦ by rw [ht00]; exact hτ
      have h1 : DifferentiableWithinAt ℝ (fun τ ↦ T.θL 0 τ x) (Ici 0) t :=
        (((hbθ.comp (contDiffOn_id.prodMk contDiffOn_const)
          (fun s hs ↦ ⟨hs, mem_univ x⟩)).differentiableOn (by simp)) t
          hmem).mono_of_mem_nhdsWithin hnhd
      have h2 : DifferentiableWithinAt ℝ (fun τ ↦ T.omL 0 τ x) (Ici 0) t :=
        (((hbω.comp (contDiffOn_id.prodMk contDiffOn_const)
          (fun s hs ↦ ⟨hs, mem_univ x⟩)).differentiableOn (by simp)) t
          hmem).mono_of_mem_nhdsWithin hnhd
      have h3 : ContDiff ℝ ∞ (T.θL 0 t) :=
        hbθ.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun y ↦ ⟨hmem, mem_univ y⟩)
      have h4 : ContDiff ℝ ∞ (T.omL 0 t) :=
        hbω.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun y ↦ ⟨hmem, mem_univ y⟩)
      refine ⟨⟨h1.congr (fun τ hτ ↦ by simp [hon τ hτ]) (by simp [hon t ht.1]),
        h2.congr (fun τ hτ ↦ by simp [hon τ hτ]) (by simp [hon t ht.1])⟩, ?_, ?_⟩
      · have e : (fun y ↦ if T.tIn 0 ≤ t then T.θL 0 t y else 0) =
            T.θL 0 t := by funext y; simp [hon t ht.1]
        change DifferentiableAt ℝ (fun y ↦ if T.tIn 0 ≤ t then T.θL 0 t y else 0) x
        rw [e]; exact h3.differentiable (by simp) x
      · have e : (fun y ↦ if T.tIn 0 ≤ t then T.omL 0 t y else 0) =
            T.omL 0 t := by funext y; simp [hon t ht.1]
        change DifferentiableAt ℝ (fun y ↦ if T.tIn 0 ≤ t then T.omL 0 t y else 0) x
        rw [e]; exact h4.differentiable (by simp) x
    · obtain ⟨hcθ, hcω, -⟩ := bg_coeff_smooth_aux_layer_cut NStar Cg hNuni T hT i hpos
          K hK2 (by omega)
      have hsl_t : ∀ (G : ℝ → R2 → ℝ),
          ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.tIn i ≤ z.1 then G z.1 z.2 else 0)
          (Iic (T.t K) ×ˢ univ) →
          DifferentiableWithinAt ℝ (fun τ ↦ if T.tIn i ≤ τ then G τ x else 0) (Ici 0) t ∧
          DifferentiableAt ℝ (fun y ↦ if T.tIn i ≤ t then G t y else 0) x := by
        intro G hGc
        have h1 : ContDiffOn ℝ ∞ (fun τ ↦ if T.tIn i ≤ τ then G τ x else 0) (Iic (T.t K)) :=
          hGc.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦ ⟨hs, mem_univ x⟩)
        have h2 : DifferentiableAt ℝ (fun τ ↦ if T.tIn i ≤ τ then G τ x else 0) t :=
          ((h1.differentiableOn (by simp)) t (hK.le : t ∈ Iic (T.t K))).differentiableAt
            (Iic_mem_nhds hK)
        have h3 : ContDiff ℝ ∞ (fun y ↦ if T.tIn i ≤ t then G t y else 0) :=
          hGc.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun y ↦
            ⟨(hK.le : t ∈ Iic (T.t K)), mem_univ y⟩)
        exact ⟨h2.differentiableWithinAt, h3.differentiable (by simp) x⟩
      exact ⟨⟨(hsl_t (T.θL i) hcθ).1, (hsl_t (T.omL i) hcω).1⟩, (hsl_t (T.θL i) hcθ).2,
          (hsl_t (T.omL i) hcω).2⟩
  obtain ⟨rst, -, hsteer⟩ := designed_residual_rows_zero_aux_steer T
  have hst_t : ∀ x : R2, DifferentiableWithinAt ℝ (fun τ ↦ T.omSt τ x) (Ici 0) t := by
    intro x
    have h1 : DifferentiableWithinAt ℝ (fun τ ↦
        derivWithin T.ψ (Icc 0 ((t + T.Tstar) / 2)) τ * lap Pr.H x) (Ici 0) t :=
      (((hdψ.differentiableOn (by simp)) t hmem).mono_of_mem_nhdsWithin hnhd).mul_const _
    refine h1.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hnhd'] with τ hτ
      show T.omSt τ x = _
      unfold TowerData.omSt; rw [hdeq τ ⟨hτ.1, hτ.2⟩]
    · show T.omSt t x = _
      unfold TowerData.omSt; rw [hdeq t ⟨ht.1, hτ'⟩]
  obtain ⟨-, -, -, hst_s, -, -⟩ := hsteer t
  have hst_x : ∀ x : R2, DifferentiableAt ℝ (T.omSt t) x := fun x ↦ hst_s.differentiable (by simp) x
  have hθnear : ∀ τ : ℝ, τ < T.t K → ∀ y : R2, Designed.theta T τ y =
      Tower.thetaLt (fun i τ y ↦ if T.tIn i ≤ τ then T.θL i τ y else 0) (K + 1) τ y := by
    intro τ hτ y
    change (∑' m : ℕ, _) = ∑ i ∈ Finset.range (K + 1), _
    exact tsum_switched_eq_sum_range NStar Cg T hT K τ hτ (fun m ↦ T.θL m τ y)
  have hωnear : ∀ τ : ℝ, τ < T.t K → ∀ y : R2, Designed.omega T τ y =
      Tower.omegaLt T.omSt (fun i τ y ↦ if T.tIn i ≤ τ then T.omL i τ y else 0) (K + 1) τ y := by
    intro τ hτ y
    change T.omSt τ y + (∑' m : ℕ, _) = T.omSt τ y + ∑ i ∈ Finset.range (K + 1), _
    rw [tsum_switched_eq_sum_range NStar Cg T hT K τ hτ (fun m ↦ T.omL m τ y)]
  have hvel : Designed.vel T t =
      Tower.velLt T.uSt (fun i τ y ↦ if T.tIn i ≤ τ then T.uL i τ y else 0)
      (K + 1) t := by
    funext y
    change T.uSt t y + (∑' m : ℕ, _) = T.uSt t y + ∑ i ∈ Finset.range (K + 1), _
    rw [tsum_switched_eq_sum_range NStar Cg T hT K t hK (fun m ↦ T.uL m t y)]
  have hθt : Designed.theta T t =
      Tower.thetaLt (fun i τ y ↦ if T.tIn i ≤ τ then T.θL i τ y else 0) (K + 1) t :=
    funext (hθnear t hK)
  have hωt : Designed.omega T t =
      Tower.omegaLt T.omSt (fun i τ y ↦ if T.tIn i ≤ τ then T.omL i τ y else 0) (K + 1) t :=
    funext (hωnear t hK)
  have hnear : Iio (T.t K) ∈ 𝓝[Ici (0 : ℝ)] t := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hK)
  have hpdtθ : ∀ x : R2, pdt (Designed.theta T) t x =
      pdt (Tower.thetaLt (fun i τ y ↦ if T.tIn i ≤ τ then T.θL i τ y else 0) (K + 1)) t x := by
    intro x
    unfold pdt
    apply Filter.EventuallyEq.derivWithin_eq
    · filter_upwards [hnear] with τ hτ
      exact hθnear τ hτ x
    · exact hθnear t hK x
  have hpdtω : ∀ x : R2, pdt (Designed.omega T) t x =
      pdt (Tower.omegaLt T.omSt (fun i τ y ↦ if T.tIn i ≤ τ then T.omL i τ y else 0) (K + 1))
        t x := by
    intro x
    unfold pdt
    apply Filter.EventuallyEq.derivWithin_eq
    · filter_upwards [hnear] with τ hτ
      exact hωnear τ hτ x
    · exact hωnear t hK x
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [Tower.sum_fTheta_eq T.uSt _ _ (K + 1) t x (fun i hi ↦ (hcutd i hi x).1.1)
        (fun i hi ↦ (hcutd i hi x).2.1)]
    unfold Designed.fTheta
    rw [hpdtθ x, hvel, hθt]
  · rw [Tower.sum_fOmega_eq κ T.uSt T.omSt _ _ _ (K + 1) t x (fun i hi ↦ (hcutd i hi x).1.2)
      (fun i hi ↦ (hcutd i hi x).2.2) (fun i hi ↦ (hcutd i hi x).2.1) (hst_t x) (hst_x x)]
    unfold Designed.fOmega
    rw [hpdtω x, hvel, hωt, hθt]
    ring

/-- The `C^k` norm is subadditive on smooth functions. -/
theorem designed_residual_rows_zero_aux_cnorm_add (k : ℕ) (f g : R2 → ℝ) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) :
    Analysis.cnorm k (fun x ↦ f x + g x) ≤ Analysis.cnorm k f + Analysis.cnorm k g :=
  Analysis.cnorm_add_le (hf.of_le (by exact_mod_cast le_top)) (hg.of_le (by exact_mod_cast le_top))

/-- The `C^k` norm scales with `|c|`. -/
private theorem designed_residual_rows_zero_aux_cnorm_smul (k : ℕ) (c : ℝ) (f : R2 → ℝ) :
    Analysis.cnorm k (fun x ↦ c * f x) ≤ ENNReal.ofReal |c| * Analysis.cnorm k f := by
  unfold Analysis.cnorm
  refine iSup₂_le fun w hw ↦ iSup_le fun x ↦ ?_
  have e : iteratedPartialDeriv w (fun x ↦ c * f x) x = c * iteratedPartialDeriv w f x := by
    rw [Analysis.iterPartial_const_mul c f w]
  rw [e, nnNorm_mul, ENNReal.coe_mul]
  have hc : ((‖c‖₊ : NNReal) : ENNReal) = ENNReal.ofReal |c| := by
    rw [← Real.norm_eq_abs, ofReal_norm]; rfl
  rw [hc]
  exact mul_le_mul' le_rfl (le_iSup₂_of_le (f := fun w (_ : w.length ≤ k) ↦
    ⨆ y : R2, ((‖iteratedPartialDeriv w f y‖₊ : NNReal) : ENNReal)) w hw
    (le_iSup (fun y : R2 ↦ ((‖iteratedPartialDeriv w f y‖₊ : NNReal) : ENNReal)) x))

/-- The `C^k` norm of a curl is at most the velocity norm of order `k + 1`. -/
theorem designed_residual_rows_zero_aux_cnorm_curl (k : ℕ) (v : R2 → R2)
    (hv : ∀ i, ContDiff ℝ ∞ (fun y ↦ v y i)) :
    Analysis.cnorm k (curl2 v) ≤ Layer.velCnorm (k + 1) v := by
  have hpds : ∀ i j, ContDiff ℝ ∞ (pd i (fun y ↦ v y j)) :=
    fun i j ↦ contDiff_top_partialDeriv (i := i) (hv j)
  have e : curl2 v = fun x ↦ pd 0 (fun y ↦ v y 1) x + (-1) * pd 1 (fun y ↦ v y 0) x := by
    funext x; simp only [curl2]; ring
  rw [e]
  unfold Layer.velCnorm
  calc Analysis.cnorm k (fun x ↦ pd 0 (fun y ↦ v y 1) x + (-1) * pd 1 (fun y ↦ v y 0) x)
      ≤ Analysis.cnorm k (pd 0 (fun y ↦ v y 1)) + Analysis.cnorm k (fun x ↦
        (-1) * pd 1 (fun y ↦ v y 0) x) :=
        designed_residual_rows_zero_aux_cnorm_add k _ _ (hpds 0 1) (contDiff_const.mul (hpds 1 0))
    _ ≤ Analysis.cnorm (k + 1) (fun y ↦ v y 1) + ENNReal.ofReal |(-1 : ℝ)| *
        Analysis.cnorm (k + 1) (fun y ↦ v y 0) :=
        add_le_add (cm24_cnorm_pd_le k _ 0)
          ((designed_residual_rows_zero_aux_cnorm_smul k (-1) _).trans
            (mul_le_mul' le_rfl (cm24_cnorm_pd_le k _ 1)))
    _ = Analysis.cnorm (k + 1) (fun x ↦ v x 0) + Analysis.cnorm (k + 1) (fun x ↦ v x 1) := by cas

/-- The switched layers vanish outside a fixed ball before `Tstar`. -/
theorem designed_residual_rows_zero_aux_cut_vanish (NStar Cg : ℝ → ℝ) (Kexp : ℕ)
    (hNdom : ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (i : ℕ) (τ : ℝ), τ < T.Tstar → ∀ x : R2, ρ < ‖x‖ →
      (if T.tIn i ≤ τ then T.θL i τ x else 0) = 0 ∧
      (if T.tIn i ≤ τ then T.omL i τ x else 0) = 0 := by
  obtain ⟨rb, _, hbase⟩ := designed_residual_rows_zero_aux_base NStar Cg T hT
  obtain ⟨rc, _, hrc⟩ := designed_residual_rows_zero_aux_radius Pr.χc Pr.hχc.compact
  have ht00 : T.tIn 0 = 0 := by
    change T.t (0 - 1) = 0; rw [Nat.zero_sub]; exact (hT.state 1 le_rfl).1.t_zero
  refine ⟨max (max 1 rc) rb + 1, by positivity, fun i τ hτ x hx ↦ ?_⟩
  by_cases hin : T.tIn i ≤ τ
  · simp only [ite_eq_left hin]
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      have hτ0 : 0 ≤ τ := by rw [ht00] at hin; exact hin
      obtain ⟨hb0, -⟩ := hbase τ hτ0 hτ
      have h := hb0 x (by linarith [le_max_right (max 1 rc) rb])
      exact ⟨h.1, h.2.1⟩
    · have h := (designed_residual_rows_zero_aux_layer NStar Cg Kexp hNdom hNuni
          T hT i hpos τ hin hτ).1 x
        (by linarith [le_max_left (max 1 rc) rb, le_max_left 1 rc])
        (hrc x (by linarith [le_max_left (max 1 rc) rb, le_max_right 1 rc]))
      exact h
  · simp only [ite_eq_right hin, and_self]

/-- Each switched layer is jointly smooth up to every `T₂ < Tstar`. -/
private theorem designed_residual_rows_zero_aux_cut_joint (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (i : ℕ) (T₂ : ℝ) (hT₂0 : 0 < T₂)
    (hT₂ : T₂ < T.Tstar) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.tIn i ≤ z.1 then T.θL i z.1 z.2 else 0)
      (Icc 0 T₂ ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.tIn i ≤ z.1 then T.omL i z.1 z.2 else 0)
      (Icc 0 T₂ ×ˢ univ) ∧
    ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.tIn i ≤ z.1 then T.uL i z.1 z.2 c else 0)
      (Icc 0 T₂ ×ˢ univ) := by
  have hmono := theta_bounded_mono_aux NStar Cg T hT
  obtain ⟨hbdd, -, -, -⟩ := Tstar_le NStar Cg T hT
  have ht00 : T.tIn 0 = 0 := by
    change T.t (0 - 1) = 0; rw [Nat.zero_sub]; exact (hT.state 1 le_rfl).1.t_zero
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0
    obtain ⟨hbθ, hbω, hbu⟩ := bg_coeff_smooth_aux_base_jointSmooth NStar Cg T hT T₂ hT₂0 hT₂
    have hon : ∀ z : ℝ × R2, z ∈ Icc 0 T₂ ×ˢ (univ : Set R2) → T.tIn 0 ≤ z.1 := fun z hz ↦ by
      rw [ht00]; exact hz.1.1
    exact ⟨hbθ.congr (fun z hz ↦ by simp [hon z hz]), hbω.congr (fun z hz ↦ by simp [hon z hz]),
      fun c ↦ (hbu c).congr (fun z hz ↦ by simp [hon z hz])⟩
  · obtain ⟨k₀, hk₀⟩ : ∃ k₀, T₂ < T.t k₀ := by
      unfold TowerData.Tstar at hT₂; exact (lt_ciSup_iff hbdd).1 hT₂
    obtain ⟨hcθ, hcω, hcu⟩ :=
      bg_coeff_smooth_aux_layer_cut NStar Cg hNuni T hT i hpos (max k₀ i + 2) (by omega) (by omega)
    have hsub : Icc 0 T₂ ×ˢ (univ : Set R2) ⊆ Iic (T.t (max k₀ i + 2)) ×ˢ univ :=
      prod_mono (fun s hs ↦ le_trans hs.2 (le_trans hk₀.le (hmono (by omega)))) subset_rfl
    exact ⟨hcθ.mono hsub, hcω.mono hsub, fun c ↦ (hcu c).mono hsub⟩

/-- The velocity norms increase with the order. -/
theorem designed_residual_rows_zero_aux_velCnorm_mono {i k : ℕ} (hik : i ≤ k)
    (v : R2 → R2) :
    Layer.velCnorm i v ≤ Layer.velCnorm k v := by
  unfold Layer.velCnorm
  exact add_le_add (Kit.integral_iteratedDerivWithin_comm_aux_mono hik _)
      (Kit.integral_iteratedDerivWithin_comm_aux_mono hik _)

/-- Before its entry a layer's ledger pieces vanish. -/
theorem designed_residual_rows_zero_aux_zero (T : TowerData κ Pr) (m : ℕ) (t : ℝ)
    (hin : ¬ T.tIn m ≤ t) (x : R2) :
    Tower.fTheta T.uSt (fun i τ y ↦ if T.tIn i ≤ τ then T.uL i τ y else 0)
        (fun i τ y ↦ if T.tIn i ≤ τ then T.θL i τ y else 0) m t x = 0 ∧
    Tower.fOmega κ T.uSt T.omSt (fun i τ y ↦ if T.tIn i ≤ τ then T.uL i τ y else 0)
        (fun i τ y ↦ if T.tIn i ≤ τ then T.θL i τ y else 0) (fun i τ y ↦
          if T.tIn i ≤ τ then T.omL i τ y else 0) m t x = 0 := by
  have hlt : t < T.tIn m := not_le.mp hin
  have hpdt : ∀ (G : ℝ → R2 → ℝ), pdt (fun τ y ↦ if T.tIn m ≤ τ then G τ y else 0) t x = 0 := by
    intro G
    unfold pdt
    have hev : (fun τ ↦ if T.tIn m ≤ τ then G τ x else 0) =ᶠ[𝓝[Ici 0] t] (fun _ ↦ (0 : ℝ)) := by
      have hm : Iio (T.tIn m) ∈ 𝓝[Ici (0 : ℝ)] t := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)
      filter_upwards [hm] with τ hτ
      exact ite_eq_right (not_le.mpr hτ)
    rw [hev.derivWithin_eq (ite_eq_right hin), derivWithin_fun_const]
    rfl
  have hfun : ∀ (G : ℝ → R2 → ℝ), (fun y ↦ if T.tIn m ≤ t then G t y else 0) = fun _ ↦
      0 := fun G ↦ by
    grind
  have hvel : (fun y ↦ if T.tIn m ≤ t then T.uL m t y else 0) x = 0 := ite_eq_right hin
  have hadv0 : ∀ (u : R2 → R2), advect u (fun _ : R2 ↦ (0 : ℝ)) x = 0 := by
    intro u; simp [advect, pd]
  have hadv0' : ∀ (g : R2 → ℝ), advect (fun y ↦ if T.tIn m ≤ t then T.uL m t y else 0) g x = 0 := by
    intro g; unfold advect; rw [hvel]; simp
  constructor
  · change pdt (fun τ y ↦ if T.tIn m ≤ τ then T.θL m τ y else 0) t x +
      advect (Tower.velLt T.uSt (fun i τ y ↦ if T.tIn i ≤ τ then T.uL i τ y else 0) (m + 1) t)
        (fun y ↦ if T.tIn m ≤ t then T.θL m t y else 0) x +
      advect (fun y ↦ if T.tIn m ≤ t then T.uL m t y else 0)
        (Tower.thetaLt (fun i τ y ↦ if T.tIn i ≤ τ then T.θL i τ y else 0) m t) x = 0
    rw [hpdt, hfun, hadv0, hadv0']; ring
  · change pdt (fun τ y ↦ if T.tIn m ≤ τ then T.omL m τ y else 0) t x +
      advect (Tower.velLt T.uSt (fun i τ y ↦ if T.tIn i ≤ τ then T.uL i τ y else 0) (m + 1) t)
        (fun y ↦ if T.tIn m ≤ t then T.omL m t y else 0) x +
      advect (fun y ↦ if T.tIn m ≤ t then T.uL m t y else 0)
        (Tower.omegaLt T.omSt (fun i τ y ↦ if T.tIn i ≤ τ then T.omL i τ y else 0) m t) x -
      κ * pd 0 (fun y ↦ if T.tIn m ≤ t then T.θL m t y else 0) x = 0
    rw [hpdt, hfun (T.omL m), hadv0, hadv0', hfun (T.θL m)]
    simp [pd]

/-- `m ≤ 2^(m - 1)` for `m ≥ 1`. -/
private theorem designed_residual_rows_zero_aux_two_pow : ∀ m : ℕ, 1 ≤ m →
    (m : ℝ) ≤ 2 ^ (m - 1) := by
  intro m hm
  induction m with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; norm_num
    · have h := ih hpos
      have e : n + 1 - 1 = (n - 1) + 1 := by omega
      rw [e, pow_succ]
      push_cast
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hpos
      linarith

/-- `3 N m^(-1/4) ≤ 3 e^(-79 m)`. -/
theorem designed_residual_rows_zero_aux_tail (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T) (m : ℕ) (hm : 1 ≤ m) :
    3 * T.N m ^ (-(1 / 4 : ℝ)) ≤ 3 * Real.exp (-79) ^ m := by
  have hlog := theta_bounded_logN_aux NStar Cg T hT m hm
  have hN : T.N m = (T.P m).N := by unfold TowerData.N; rw [ite_eq_right (by omega)]
  have hNpos : 0 < T.N m := by rw [hN]; exact Real.exp_pos _
  have h2 := designed_residual_rows_zero_aux_two_pow m hm
  have h1 : T.N m ^ (-(1 / 4 : ℝ)) = Real.exp (-(1 / 4) * Real.log (T.N m)) := by
    rw [Real.rpow_def_of_pos hNpos]; ring_nf
  rw [h1, ← Real.exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  nlinarith

/-- For every order `k` there is a layer from which on `k + 1 ≤ m0`. -/
theorem designed_residual_rows_zero_aux_escal (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T) (k : ℕ) :
    ∃ n₀ : ℕ, ∀ m, n₀ ≤ m → k + 1 ≤ (T.P m).m0 := by
  obtain ⟨-, hm0⟩ := Escalation.beta_tendsto_zero NStar κ T.frakA T.rho (fun n ↦ (T.P n).β)
    (Tstar_le_gap_aux NStar T hT.toCore) hT.halving
  have hev := Filter.tendsto_atTop.1 hm0 ((k : ℝ) + 1)
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨n₀, fun m hm ↦ ?_⟩
  have h := hn₀ m hm
  have e : Escalation.m0 ((T.P m).β) = (T.P m).m0 := rfl
  rw [e] at h
  exact_mod_cast h

/-- The zero function has zero `C^k` norm. -/
theorem designed_residual_rows_zero_aux_cnorm_zero (k : ℕ) :
    Analysis.cnorm k (fun _ : R2 ↦ (0 : ℝ)) ≤
    ENNReal.ofReal 0 :=
  Analysis.cnorm_le_of_forall_le (fun w _ x ↦ by rw [Analysis.iterPartial_zero w]; simp)

/-- A function vanishing on `[0, T₂)` has zero derivatives there. -/
theorem designed_residual_rows_aux_evz (g : ℝ → ℝ) (T₂ t : ℝ) (ht : t ∈ Ico 0 T₂)
    (hg : ∀ s ∈ Ico 0 T₂, g s = 0) (j : ℕ) :
    iteratedDerivWithin j g (Ici 0) t = 0 := by
  have hev : g =ᶠ[𝓝[Ici (0 : ℝ)] t] (fun _ ↦ (0 : ℝ)) := by
    have hnhd : Ici (0 : ℝ) ∩ Iio T₂ ∈ 𝓝[Ici (0 : ℝ)] t :=
      Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2))
    filter_upwards [hnhd] with s hs
    exact hg s ⟨hs.1, hs.2⟩
  rw [hev.iteratedDerivWithin_eq (hg t ht), iteratedDerivWithin_const]
  split_ifs <;> rfl

/-- A smooth function vanishing before `t` has zero derivatives at `t`. -/
theorem designed_residual_rows_aux_flat (g : ℝ → ℝ) (t τ₁ : ℝ) (ht0 : 0 < t) (ht : t < τ₁)
    (hg : ContDiffOn ℝ ∞ g (Icc 0 τ₁))
    (hz : ∀ s ∈ Ico 0 t, g s = 0) (j : ℕ) : iteratedDerivWithin j g (Icc 0 τ₁) t = 0 := by
  have hτ₁ : 0 < τ₁ := ht0.trans ht
  have hU : UniqueDiffOn ℝ (Icc 0 τ₁) := uniqueDiffOn_Icc hτ₁
  have hzero : ∀ s ∈ Ico 0 t, iteratedDerivWithin j g (Icc 0 τ₁) s = 0 := by
    intro s hs
    have hev : g =ᶠ[𝓝[Icc (0 : ℝ) τ₁] s] (fun _ ↦ (0 : ℝ)) := by
      have hnhd : Icc (0 : ℝ) τ₁ ∩ Iio t ∈ 𝓝[Icc (0 : ℝ) τ₁] s :=
        Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs.2))
      filter_upwards [hnhd] with s' hs'
      exact hz s' ⟨hs'.1.1, hs'.2⟩
    rw [hev.iteratedDerivWithin_eq (hz s hs), iteratedDerivWithin_const]
    split_ifs <;> rfl
  have hcont : ContinuousOn (iteratedDerivWithin j g (Icc 0 τ₁)) (Icc 0 τ₁) :=
    hg.continuousOn_iteratedDerivWithin (by exact_mod_cast le_top) hU
  have htmem : t ∈ Icc 0 τ₁ := ⟨ht0.le, ht.le⟩
  have h1 : Tendsto (iteratedDerivWithin j g (Icc 0 τ₁)) (𝓝[Ico 0 t] t)
      (𝓝 (iteratedDerivWithin j g (Icc 0 τ₁) t)) :=
    ((hcont t htmem).mono (fun s hs ↦ ⟨And.left hs, (And.right hs).le.trans ht.le⟩)).tendsto
  have h2 : Tendsto (iteratedDerivWithin j g (Icc 0 τ₁)) (𝓝[Ico 0 t] t) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hzero s hs).symm
  have : (𝓝[Ico (0 : ℝ) t] t).NeBot := by
    apply mem_closure_iff_nhdsWithin_neBot.1
    rw [closure_Ico ht0.ne]
    exact ⟨ht0.le, le_rfl⟩
  exact tendsto_nhds_unique h1 h2

/-- `N m^(-1/8) ≤ e^(-79 m / 2)`. -/
theorem designed_residual_rows_aux_tail2 (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T) (m : ℕ) :
    T.N m ^ (-(1 / 8 : ℝ)) ≤ Real.exp (-(79 / 2)) ^ m := by
  -- At `m = 0` the right side is `1` and `N 0 = N0 ≥ sqrt (κ A0) / 2 ≥ 1`.
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hκA : (1e5 : ℝ) ≤ κ * T.base.A0 := (hT.state 1 le_rfl).1.S7_base
    have h100 : (100 : ℝ) ≤ Real.sqrt (κ * T.base.A0) :=
      le_trans ((Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)) (Real.sqrt_le_sqrt hκA)
    have hN01 : 1 ≤ T.N 0 := by
      have := hT.base.N0_ge
      unfold TowerData.N; rw [ite_eq_left (by rfl)]; linarith
    rw [pow_zero]
    exact Real.rpow_le_one_of_one_le_of_nonpos hN01 (by norm_num)
  have h4 := designed_residual_rows_zero_aux_tail NStar Cg T hT m hm
  have h4' : T.N m ^ (-(1 / 4 : ℝ)) ≤ Real.exp (-79) ^ m := by linarith
  have hN : 0 < T.N m := by unfold TowerData.N; rw [ite_eq_right (by omega)]; exact Real.exp_pos _
  have e1 : T.N m ^ (-(1 / 8 : ℝ)) = Real.sqrt (T.N m ^ (-(1 / 4 : ℝ))) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN.le]; norm_num
  have e2 : Real.exp (-(79 / 2)) ^ m = Real.sqrt (Real.exp (-79) ^ m) := by
    have e3 : Real.exp (-79) = Real.exp (-(79 / 2)) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e3, ← pow_mul, mul_comm, pow_mul, Real.sqrt_sq (pow_nonneg (Real.exp_pos _).le _)]
  rw [e1, e2]
  exact Real.sqrt_le_sqrt h4'

/-- The sum of `e^(-79 m / 2)` over any finite set of layers is at most `2`. -/
theorem designed_residual_rows_aux_geom2 (S : Finset ℕ) :
    ∑ m ∈ S, Real.exp (-(79 / 2)) ^ m ≤ 2 := by
  have hr0 : 0 ≤ Real.exp (-(79 / 2)) := (Real.exp_pos _).le
  have hr1 : Real.exp (-(79 / 2)) ≤ 1 / 2 := by cega
  have hsum : Summable (fun m : ℕ ↦ Real.exp (-(79 / 2)) ^ m) :=
    summable_geometric_of_lt_one hr0 (by linarith)
  calc ∑ m ∈ S, Real.exp (-(79 / 2)) ^ m ≤ ∑' m : ℕ,
        Real.exp (-(79 / 2)) ^ m := hsum.sum_le_tsum S (fun m _ ↦ pow_nonneg hr0 m)
    _ = (1 - Real.exp (-(79 / 2)))⁻¹ := by rw [tsum_geometric_of_lt_one hr0 (by linarith)]
    _ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith

/-- Uniform time rows for the zero field. -/
private theorem designed_residual_rows_aux_ur_zero (Tst : ℝ) (jm : ℕ) :
    ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) (fun _ _ ↦ (0 : ℝ)) ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun _ ↦ iteratedDerivWithin i (fun _ ↦ (0 : ℝ)) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k) := by
  refine ⟨fun _ _ ↦ 0, fun _ _ ↦ le_rfl, fun τ₁ _ _ ↦ ⟨?_, fun i _ k τ _ ↦ ?_⟩⟩
  · exact contDiffOn_const
  · have e : (fun _ : R2 ↦ iteratedDerivWithin i (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 τ₁) τ) =
        fun _ ↦ 0 := by
      norm_num
    rw [e]; exact designed_residual_rows_zero_aux_cnorm_zero k

/-- Uniform time rows pass to sums. -/
theorem designed_residual_rows_aux_ur_add (Tst : ℝ) (jm : ℕ) (F G : ℝ → R2 → ℝ)
    (hF : ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) F ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ F s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k))
    (hG : ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) G ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ G s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k)) :
    ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) (fun τ x ↦ F τ x + G τ x) ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ F s x + G s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k) := by
  obtain ⟨A, hA0, hA⟩ := hF
  obtain ⟨B, hB0, hB⟩ := hG
  refine ⟨fun i k ↦ A i k + B i k, fun i k ↦ add_nonneg (hA0 i k) (hB0 i k), fun τ₁ h0 h1 ↦ ?_⟩
  obtain ⟨hFs, hFr⟩ := hA τ₁ h0 h1
  obtain ⟨hGs, hGr⟩ := hB τ₁ h0 h1
  have hU : UniqueDiffOn ℝ (Icc 0 τ₁) := uniqueDiffOn_Icc h0
  refine ⟨hFs.add hGs, fun i hi k τ hτ ↦ ?_⟩
  have e : (fun x ↦ iteratedDerivWithin i (fun s ↦ F s x + G s x) (Icc 0 τ₁) τ) =
      fun x ↦ iteratedDerivWithin i (fun s ↦ F s x) (Icc 0 τ₁) τ +
        iteratedDerivWithin i (fun s ↦ G s x) (Icc 0 τ₁) τ := by
    funext x
    exact iteratedDerivWithin_fun_add hτ hU
        (((timeRows_mul_fun_aux_tslice h0 F hFs x) τ hτ).of_le (by exact_mod_cast le_top))
      (((timeRows_mul_fun_aux_tslice h0 G hGs x) τ hτ).of_le (by exact_mod_cast le_top))
  rw [e, ENNReal.ofReal_add (hA0 i k) (hB0 i k)]
  exact (designed_residual_rows_zero_aux_cnorm_add k _ _
      (timeRows_mul_fun_aux_xsmooth h0 F hFs i τ hτ)
    (timeRows_mul_fun_aux_xsmooth h0 G hGs i τ hτ)).trans (add_le_add (hFr i hi k τ hτ)
      (hGr i hi k τ hτ))

/-- Uniform time rows pass to finite sums. -/
theorem designed_residual_rows_aux_ur_sum (Tst : ℝ) (jm : ℕ) (S : Finset ℕ) (F : ℕ → ℝ → R2 → ℝ)
    (hF : ∀ m ∈ S, ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) (F m) ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ F m s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k)) :
    ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) (fun τ x ↦ ∑ m ∈ S, F m τ x) ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ ∑ m ∈ S, F m s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact designed_residual_rows_aux_ur_zero Tst jm
  | insert a s ha ih =>
    have e : (fun τ x ↦ ∑ m ∈ insert a s, F m τ x) = fun τ x ↦ F a τ x + ∑ m ∈ s, F m τ x := by
      grind
    have e2 : ∀ x τ₁ τ i, iteratedDerivWithin i (fun s' ↦ ∑ m ∈ insert a s, F m s' x) (Icc 0 τ₁) τ =
        iteratedDerivWithin i (fun s' ↦ F a s' x + ∑ m ∈ s, F m s' x) (Icc 0 τ₁) τ := by grind
    simp only [e, e2]
    exact designed_residual_rows_aux_ur_add Tst jm (F a) (fun τ x ↦ ∑ m ∈ s, F m τ x)
      (hF a (Finset.mem_insert_self a s)) (ih (fun m hm ↦ hF m (Finset.mem_insert_of_mem hm)))

/-- Uniform time rows pass to constant multiples. -/
theorem designed_residual_rows_aux_ur_const_mul (Tst : ℝ) (jm : ℕ) (c : ℝ) (F : ℝ → R2 → ℝ)
    (hF : ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) F ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ F s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k)) :
    ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) (fun τ x ↦ c * F τ x) ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ c * F s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k) := by
  obtain ⟨A, hA0, hA⟩ := hF
  refine ⟨fun i k ↦ |c| * A i k, fun i k ↦ mul_nonneg (abs_nonneg c) (hA0 i k), fun τ₁ h0 h1 ↦ ?_⟩
  obtain ⟨hFs, hFr⟩ := hA τ₁ h0 h1
  refine ⟨contDiffOn_const.mul hFs, fun i hi k τ hτ ↦ ?_⟩
  have e : (fun x ↦ iteratedDerivWithin i (fun s ↦ c * F s x) (Icc 0 τ₁) τ) =
      fun x ↦ c * iteratedDerivWithin i (fun s ↦ F s x) (Icc 0 τ₁) τ := by norm_num
  rw [e, ENNReal.ofReal_mul (abs_nonneg c)]
  exact (designed_residual_rows_zero_aux_cnorm_smul k c _).trans
      (mul_le_mul_right (hFr i hi k τ hτ) _)

/-- Uniform time rows pass to spatial partials. -/
theorem designed_residual_rows_aux_ur_pd (Tst : ℝ) (jm : ℕ) (c : Fin 2) (F : ℝ → R2 → ℝ)
    (hF : ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) F ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ F s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k)) :
    ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) (fun τ x ↦ pd c (F τ) x) ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ pd c (F s) x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k) := by
  obtain ⟨A, hA0, hA⟩ := hF
  refine ⟨fun i k ↦ A i (k + 1), fun i k ↦ hA0 i (k + 1), fun τ₁ h0 h1 ↦ ?_⟩
  obtain ⟨hFs, hFr⟩ := hA τ₁ h0 h1
  refine ⟨contDiffOn_pd F τ₁ hFs c, fun i hi k τ hτ ↦ ?_⟩
  have e : (fun x ↦ iteratedDerivWithin i (fun s ↦ pd c (F s) x) (Icc 0 τ₁) τ) =
      pd c (fun y ↦ iteratedDerivWithin i (fun s ↦ F s y) (Icc 0 τ₁) τ) := by
    funext x
    exact Kit.norm_iteratedFDerivWithin_le_of_mixed_aux_comm 0 τ₁ h0
        (fun z ↦ F z.1 z.2) hFs c i τ hτ x
  rw [e]
  exact (cm24_cnorm_pd_le k _ c).trans (hFr i hi (k + 1) τ hτ)

/-- Uniform time rows pass to products. -/
theorem designed_residual_rows_aux_ur_mul (Tst : ℝ) (jm : ℕ) (F G : ℝ → R2 → ℝ)
    (hF : ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) F ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ F s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k))
    (hG : ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) G ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ G s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k)) :
    ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) (fun τ x ↦ F τ x * G τ x) ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ F s x * G s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k) := by
  obtain ⟨A, hA0, hA⟩ := hF
  obtain ⟨B, hB0, hB⟩ := hG
  refine ⟨fun i' k ↦ ∑ i ∈ Finset.range (i' + 1), (i'.choose i : ℝ) * 2 ^ k * A i k * B (i' - i) k,
    fun i' k ↦ Finset.sum_nonneg fun i _ ↦ by have := hA0 i k; have := hB0 (i' - i) k; positivity,
      fun τ₁ h0 h1 ↦ ?_⟩
  obtain ⟨hFs, hFr⟩ := hA τ₁ h0 h1
  obtain ⟨hGs, hGr⟩ := hB τ₁ h0 h1
  obtain ⟨hs, hr⟩ := timeRows_mul_fun h0 F G hFs hGs jm (fun i k _ ↦ A i k) (fun i k _ ↦ B i k)
    (fun i k _ ↦ hA0 i k) (fun i k _ ↦ hB0 i k) (fun i hi k t ht ↦ hFr i hi k t ht)
      (fun i hi k t ht ↦ hGr i hi k t ht)
  exact ⟨hs, fun i hi k τ hτ ↦ by simpa only [rowConv] using hr i hi k τ hτ⟩

/-- Uniform time rows pass to transport terms. -/
theorem designed_residual_rows_aux_ur_advect (Tst : ℝ) (jm : ℕ) (V : ℝ → R2 → R2) (G : ℝ → R2 → ℝ)
    (hV : ∀ c : Fin 2, ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) (fun τ x ↦ V τ x c) ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ V s x c) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k))
    (hG : ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) G ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ G s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k)) :
    ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) (fun τ x ↦ advect (V τ) (G τ) x) ∧ ∀ i ≤ jm, ∀ (k : ℕ),
        ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦
          iteratedDerivWithin i (fun s ↦ advect (V s) (G s) x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k) := by
  have h := designed_residual_rows_aux_ur_add Tst jm _ _
    (designed_residual_rows_aux_ur_mul Tst jm _ _ (hV 0)
      (designed_residual_rows_aux_ur_pd Tst jm 0 G hG))
    (designed_residual_rows_aux_ur_mul Tst jm _ _ (hV 1)
      (designed_residual_rows_aux_ur_pd Tst jm 1 G hG))
  simpa only [advect] using h

/-- Bounds on the derivatives within `[0, ∞)` give uniform time rows. -/
theorem designed_residual_rows_aux_ur_of_dtj (Tst : ℝ) (jm : ℕ) (F : ℝ → R2 → ℝ)
    (hs : ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst → Layer.EnvSmooth (Icc 0 τ₁) F)
    (hr : ∃ C : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ C i k) ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ t ∈ Ico 0 Tst,
      Analysis.cnorm k (Designed.dtj i F t) ≤ ENNReal.ofReal (C i k)) :
    ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) F ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ F s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k) := by
  obtain ⟨C, hC0, hC⟩ := hr
  refine ⟨C, hC0, fun τ₁ h0 h1 ↦ ⟨hs τ₁ h0 h1, fun i hi k τ hτ ↦ ?_⟩⟩
  have h2 : τ₁ < (τ₁ + Tst) / 2 := by linarith
  have hF2 := hs ((τ₁ + Tst) / 2) (by linarith) (by linarith)
  have e : (fun x ↦ iteratedDerivWithin i (fun s ↦ F s x) (Icc 0 τ₁) τ) = Designed.dtj i F τ := by
    funext x
    exact Analysis.iteratedDerivWithin_Icc_eq_Ici_of_lt (fun s ↦ F s x) τ₁ _ h0 h2
        (timeRows_mul_fun_aux_tslice (by linarith) F hF2 x) i τ hτ
  rw [e]
  exact hC i hi k τ ⟨hτ.1, lt_of_le_of_lt hτ.2 h1⟩

/-- Uniform time rows of order `jm + 1` give rows of order `jm` for the time derivative. -/
theorem designed_residual_rows_aux_ur_pdt (Tst : ℝ) (jm : ℕ) (F : ℝ → R2 → ℝ)
    (hF : ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) F ∧ ∀ i ≤ jm + 1, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ F s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k)) :
    ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) (fun τ x ↦ pdt F τ x) ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ pdt F s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k) := by
  obtain ⟨A, hA0, hA⟩ := hF
  refine ⟨fun i k ↦ A (i + 1) k, fun i k ↦ hA0 (i + 1) k, fun τ₁ h0 h1 ↦ ?_⟩
  have h2 : τ₁ < (τ₁ + Tst) / 2 := by linarith
  obtain ⟨hF2, -⟩ := hA ((τ₁ + Tst) / 2) (by linarith) (by linarith)
  obtain ⟨_, hr1⟩ := hA τ₁ h0 h1
  refine ⟨contDiffOn_pdt F _ τ₁ h2 hF2, fun i hi k τ hτ ↦ ?_⟩
  have e : (fun x ↦ iteratedDerivWithin i (fun s ↦ pdt F s x) (Icc 0 τ₁) τ) =
      fun x ↦ iteratedDerivWithin (i + 1) (fun s ↦ F s x) (Icc 0 τ₁) τ := by
    funext x
    have hg := timeRows_mul_fun_aux_tslice (by linarith) F hF2 x
    have heq : EqOn (fun s ↦ pdt F s x) (derivWithin (fun s ↦ F s x) (Icc 0 τ₁)) (Icc 0 τ₁) := by
      intro s hs
      change derivWithin (fun s' ↦ F s' x) (Ici 0) s = _
      rw [← iteratedDerivWithin_one,
          ← Analysis.iteratedDerivWithin_Icc_eq_Ici_of_lt (fun s' ↦ F s' x) τ₁ _ h0
          h2 hg 1 s hs, iteratedDerivWithin_one]
    rw [iteratedDerivWithin_congr heq hτ, ← iteratedDerivWithin_succ']
  rw [e]
  exact hr1 (i + 1) (by omega) k τ hτ

/-- Uniform time rows give smooth and bounded time derivatives within `[0, ∞)`. -/
theorem designed_residual_rows_aux_ur_dtj (Tst : ℝ) (jm : ℕ) (F : ℝ → R2 → ℝ) (A : ℕ → ℕ → ℝ)
    (hA : ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) F ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ F s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k)) :
    ∀ t ∈ Ico 0 Tst, ∀ i ≤ jm, ContDiff ℝ ∞ (Designed.dtj i F t) ∧
    ∀ k : ℕ, Analysis.cnorm k (Designed.dtj i F t) ≤ ENNReal.ofReal (A i k) := by
  intro t ht i hi
  have h2 : t < (t + Tst) / 2 := by linarith [ht.2]
  obtain ⟨hs, hr⟩ := hA ((t + Tst) / 2) (by linarith [ht.1, ht.2]) (by linarith [ht.2])
  have e : Designed.dtj i F t = fun x ↦
      iteratedDerivWithin i (fun s ↦ F s x) (Icc 0 ((t + Tst) / 2)) t :=
    funext fun x ↦ (Analysis.iteratedDerivWithin_Icc_eq_Ici (fun s ↦ F s x) _ t h2 i).symm
  rw [e]
  exact ⟨timeRows_mul_fun_aux_xsmooth (by linarith [ht.1, ht.2]) F hs i t ⟨ht.1, h2.le⟩, fun k ↦
      hr i hi k t ⟨ht.1, h2.le⟩⟩

/-- Uniformly smooth families are smooth in time within `[0, ∞)`. -/
theorem designed_residual_rows_aux_ur_cdwa (Tst : ℝ) (F : ℝ → R2 → ℝ)
    (hs : ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst → Layer.EnvSmooth (Icc 0 τ₁) F) :
    ∀ t ∈ Ico 0 Tst, ∀ x : R2, ContDiffWithinAt ℝ ∞ (fun s ↦ F s x) (Ici 0) t := by
  intro t ht x
  have h2 : t < (t + Tst) / 2 := by linarith [ht.2]
  have hF := hs ((t + Tst) / 2) (by linarith [ht.1, ht.2]) (by linarith [ht.2])
  have h := (timeRows_mul_fun_aux_tslice (by linarith [ht.1, ht.2]) F hF x) t ⟨ht.1, h2.le⟩
  apply h.mono_of_mem_nhdsWithin
  have hnhd' : Ici (0 : ℝ) ∩ Iio ((t + Tst) / 2) ∈ 𝓝[Ici (0 : ℝ)] t :=
    Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h2))
  exact Filter.mem_of_superset hnhd' (fun s hs ↦ ⟨hs.1, hs.2.le⟩)

/-- `TimeReg` gives constants for the time derivatives of every switched layer. -/
private theorem designed_residual_rows_aux_rowsC (Cg : ℝ → ℝ) (T : TowerData κ Pr) (n : ℕ)
    (hR : TimeReg Cg T n) :
    ∃ C : ℕ → ℕ → ℕ → ℝ, (∀ i j' k, 0 ≤ C i j' k) ∧ ∀ (i : ℕ), ∀ j' ≤ n, ∀ (k : ℕ),
      ∀ t ∈ Ico 0 T.Tstar,
      Analysis.cnorm k (Designed.dtj j' (fun τ y ↦ if T.tIn i ≤ τ then T.θL i τ y else 0) t) ≤
        ENNReal.ofReal (C i j' k) ∧
      Analysis.cnorm k (Designed.dtj j' (fun τ y ↦ if T.tIn i ≤ τ then T.omL i τ y else 0) t) ≤
        ENNReal.ofReal (C i j' k) ∧
      ∀ c : Fin 2, Analysis.cnorm k
        (Designed.dtj j' (fun τ y ↦ if T.tIn i ≤ τ then T.uL i τ y c else 0) t) ≤
        ENNReal.ofReal (C i j' k) := by
  have h : ∀ i j' k, ∃ C : ℝ, 0 ≤ C ∧ (j' ≤ n → ∀ t ∈ Ico 0 T.Tstar,
      Analysis.cnorm k (Designed.dtj j' (fun τ y ↦ if T.tIn i ≤ τ then T.θL i τ y else 0) t) ≤
        ENNReal.ofReal C ∧
      Analysis.cnorm k (Designed.dtj j' (fun τ y ↦ if T.tIn i ≤ τ then T.omL i τ y else 0) t) ≤
        ENNReal.ofReal C ∧
      ∀ c : Fin 2, Analysis.cnorm k
        (Designed.dtj j' (fun τ y ↦ if T.tIn i ≤ τ then T.uL i τ y c else 0) t) ≤
        ENNReal.ofReal C) := by
    intro i j' k
    by_cases hj : j' ≤ n
    · rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0
        obtain ⟨C, hC0, hC⟩ := hR.base j' hj k
        exact ⟨C, hC0, fun _ ↦ hC⟩
      · obtain ⟨C, hC0, hC⟩ := hR.layers_plain i hpos j' hj k
        exact ⟨C, hC0, fun _ ↦ hC⟩
    · exact ⟨0, le_rfl, fun h' ↦ absurd h' hj⟩
  choose C hC0 hC using h
  exact ⟨C, hC0, fun i j' hj k t ht ↦ hC i j' k hj t ht⟩

/-- Uniform time rows for each switched layer from `TimeReg`. -/
theorem designed_residual_rows_aux_ur_cut (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (n : ℕ) (hR : TimeReg Cg T n) (l : ℕ) :
    (∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < T.Tstar →
      Layer.EnvSmooth (Icc 0 τ₁) (fun τ y ↦ if T.tIn l ≤ τ then T.θL l τ y else 0) ∧
      ∀ i ≤ n, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦
          if T.tIn l ≤ s then T.θL l s x else 0) (Icc 0 τ₁) τ) ≤ ENNReal.ofReal (A i k)) ∧
    (∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < T.Tstar →
      Layer.EnvSmooth (Icc 0 τ₁) (fun τ y ↦ if T.tIn l ≤ τ then T.omL l τ y else 0) ∧
      ∀ i ≤ n, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦
          if T.tIn l ≤ s then T.omL l s x else 0) (Icc 0 τ₁) τ) ≤ ENNReal.ofReal (A i k)) ∧
    ∀ c : Fin 2, ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < T.Tstar →
      Layer.EnvSmooth (Icc 0 τ₁) (fun τ y ↦ if T.tIn l ≤ τ then T.uL l τ y c else 0) ∧
      ∀ i ≤ n, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦
          if T.tIn l ≤ s then T.uL l s x c else 0) (Icc 0 τ₁) τ) ≤ ENNReal.ofReal (A i k) := by
  obtain ⟨C, hC0, hC⟩ := designed_residual_rows_aux_rowsC Cg T n hR
  have hj := fun τ₁ (h0 : 0 < τ₁) (h1 : τ₁ < T.Tstar) ↦
      designed_residual_rows_zero_aux_cut_joint NStar Cg hNuni T hT l τ₁ h0 h1
  refine ⟨?_, ?_, fun c ↦ ?_⟩
  · exact designed_residual_rows_aux_ur_of_dtj T.Tstar n (fun τ y ↦
        if T.tIn l ≤ τ then T.θL l τ y else 0) (fun τ₁ h0 h1 ↦ (hj τ₁ h0 h1).1)
      ⟨fun j' k ↦ C l j' k, fun j' k ↦ hC0 l j' k, fun j' hj' k t ht ↦ (hC l j' hj' k t ht).1⟩
  · exact designed_residual_rows_aux_ur_of_dtj T.Tstar n (fun τ y ↦
        if T.tIn l ≤ τ then T.omL l τ y else 0) (fun τ₁ h0 h1 ↦ (hj τ₁ h0 h1).2.1)
      ⟨fun j' k ↦ C l j' k, fun j' k ↦ hC0 l j' k, fun j' hj' k t ht ↦ (hC l j' hj' k t ht).2.1⟩
  · exact designed_residual_rows_aux_ur_of_dtj T.Tstar n (fun τ y ↦
        if T.tIn l ≤ τ then T.uL l τ y c else 0) (fun τ₁ h0 h1 ↦ (hj τ₁ h0 h1).2.2 c)
      ⟨fun j' k ↦ C l j' k, fun j' k ↦ hC0 l j' k, fun j' hj' k t ht ↦ (hC l j' hj' k t ht).2.2 c⟩

/-- The stirrer profiles `∇^⊥ H` and `ΔH` are smooth, compactly supported and have bounded `C^k`
norms. -/
private theorem designed_residual_rows_aux_Hb (Pr : Profiles) :
    ∃ Hb : ℕ → ℝ, (∀ k, 0 ≤ Hb k) ∧ (∀ c : Fin 2, ContDiff ℝ ∞ (fun y ↦ perpGrad Pr.H y c)) ∧
    ContDiff ℝ ∞ (lap Pr.H) ∧
      (∀ c : Fin 2, HasCompactSupport (fun y ↦ perpGrad Pr.H y c)) ∧ HasCompactSupport (lap Pr.H) ∧
      ∀ k, (∀ c : Fin 2, Analysis.cnorm k (fun y ↦ perpGrad Pr.H y c) ≤ ENNReal.ofReal (Hb k)) ∧
        Analysis.cnorm k (lap Pr.H) ≤ ENNReal.ofReal (Hb k) := by
  have hH := Pr.hH.smooth
  have hpg_s : ∀ c, ContDiff ℝ ∞ (fun y ↦ perpGrad Pr.H y c) := by
    intro c
    have h : ContDiff ℝ ∞ (perpGrad Pr.H) := by
      unfold perpGrad
      exact (((contDiff_top_partialDeriv (i := 1) hH).neg).smul contDiff_const).add
          ((contDiff_top_partialDeriv (i := 0) hH).smul contDiff_const)
    exact contDiff_euclidean.1 h c
  have hpg_c : ∀ c, HasCompactSupport (fun y ↦ perpGrad Pr.H y c) := by
    intro c
    refine HasCompactSupport.intro Pr.hH.compact (fun x hx ↦ ?_)
    simp [perpGrad, lerayQ_ker_auxPdZero Pr.H x hx]
  have hlap_s : ContDiff ℝ ∞ (lap Pr.H) := by
    unfold lap
    exact (contDiff_top_partialDeriv (i := 0) (contDiff_top_partialDeriv (i := 0) hH)).add
      (contDiff_top_partialDeriv (i := 1) (contDiff_top_partialDeriv (i := 1) hH))
  have hlap_c : HasCompactSupport (lap Pr.H) := by
    refine HasCompactSupport.intro Pr.hH.compact (fun x hx ↦ ?_)
    have h1 : ∀ i, x ∉ tsupport (pd i Pr.H) := fun i h ↦ hx (PDE.tsupport_partialDeriv_subset i h)
    unfold lap
    rw [lerayQ_ker_auxPdZero _ x (h1 0) 0, lerayQ_ker_auxPdZero _ x (h1 1) 1, add_zero]
  have hfin1 : ∀ k c, Analysis.cnorm k (fun y ↦ perpGrad Pr.H y c) ≠ ⊤ := fun k c ↦
    (Analysis.cnorm_lt_top ((hpg_s c).of_le (by exact_mod_cast le_top)) (hpg_c c)).ne
  have hfin2 : ∀ k, Analysis.cnorm k (lap Pr.H) ≠ ⊤ := fun k ↦
    (Analysis.cnorm_lt_top (hlap_s.of_le (by exact_mod_cast le_top)) hlap_c).ne
  refine ⟨fun k ↦ (∑ c : Fin 2, (Analysis.cnorm k (fun y ↦ perpGrad Pr.H y c)).toReal) +
      (Analysis.cnorm k (lap Pr.H)).toReal,
    fun k ↦ by positivity, hpg_s, hlap_s, hpg_c, hlap_c, fun k ↦ ⟨fun c ↦ ?_, ?_⟩⟩
  · rw [← ENNReal.ofReal_toReal (hfin1 k c)]
    apply ENNReal.ofReal_le_ofReal
    have h1 := Finset.single_le_sum (f := fun c : Fin 2 ↦
        (Analysis.cnorm k (fun y ↦ perpGrad Pr.H y c)).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ c)
    have h2 : 0 ≤ (Analysis.cnorm k (lap Pr.H)).toReal := ENNReal.toReal_nonneg
    linarith
  · rw [← ENNReal.ofReal_toReal (hfin2 k)]
    apply ENNReal.ofReal_le_ofReal
    have h1 : 0 ≤ ∑ c : Fin 2, (Analysis.cnorm k (fun y ↦ perpGrad Pr.H y c)).toReal :=
      Finset.sum_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)
    linarith

/-- The stirrer speed is jointly smooth and its derivatives are those of `ψ` shifted by one. -/
private theorem designed_residual_rows_aux_dpsi (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T)
    (τ₁ : ℝ) (h0 : 0 < τ₁) (h1 : τ₁ < T.Tstar) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ deriv T.ψ z.1) (Icc 0 τ₁ ×ˢ univ) ∧
    ∀ (i : ℕ), ∀ τ ∈ Icc 0 τ₁, iteratedDerivWithin i (deriv T.ψ) (Icc 0 τ₁) τ =
      iteratedDerivWithin (i + 1) T.ψ (Ici 0) τ := by
  have hT₂ : τ₁ < (τ₁ + T.Tstar) / 2 := by linarith
  have hT₂' : (τ₁ + T.Tstar) / 2 < T.Tstar := by linarith
  have hT₂0 : 0 < (τ₁ + T.Tstar) / 2 := by linarith
  obtain ⟨hdψ, hdeq⟩ := bg_coeff_smooth_aux_steer NStar Cg T hT ((τ₁ + T.Tstar) / 2) hT₂0 hT₂'
  have hψ := bg_coeff_smooth_aux_psi_smooth NStar Cg T hT ((τ₁ + T.Tstar) / 2) hT₂'
  constructor
  · have h : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ derivWithin T.ψ (Icc 0 ((τ₁ + T.Tstar) / 2)) z.1)
        (Icc 0 τ₁ ×ˢ univ) :=
      hdψ.comp contDiffOn_fst (fun z hz ↦ ⟨hz.1.1, hz.1.2.trans hT₂.le⟩)
    exact h.congr (fun z hz ↦ hdeq z.1 ⟨hz.1.1, lt_of_le_of_lt hz.1.2 hT₂⟩)
  · intro i τ hτ
    have heq : EqOn (deriv T.ψ) (derivWithin T.ψ (Icc 0 τ₁)) (Icc 0 τ₁) := by
      intro s hs
      rw [hdeq s ⟨hs.1, lt_of_le_of_lt hs.2 hT₂⟩, ← iteratedDerivWithin_one,
          ← iteratedDerivWithin_one,
        Analysis.iteratedDerivWithin_Icc_eq_of_le T.ψ τ₁ _ h0 hT₂.le hψ 1 s hs]
    rw [iteratedDerivWithin_congr heq hτ, ← iteratedDerivWithin_succ',
      Analysis.iteratedDerivWithin_Icc_eq_Ici_of_lt T.ψ τ₁ _ h0 hT₂ hψ (i + 1) τ hτ]

/-- Uniform time rows for `ψ'(t) g (x)`. -/
private theorem designed_residual_rows_aux_ur_psi_mul (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T) (n : ℕ) (Ψ : ℝ)
    (hΨ : ∀ j' ≤ n + 1, ∀ t ∈ Ico 0 T.Tstar, |iteratedDerivWithin j' T.ψ (Ici 0) t| ≤ Ψ)
    (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g) (Hb : ℕ → ℝ) (hHb0 : ∀ k, 0 ≤ Hb k)
    (hgb : ∀ k, Analysis.cnorm k g ≤ ENNReal.ofReal (Hb k)) :
    ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < T.Tstar →
      Layer.EnvSmooth (Icc 0 τ₁) (fun τ x ↦ deriv T.ψ τ * g x) ∧ ∀ i ≤ n, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ deriv T.ψ s * g x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k) := by
  refine ⟨fun _ k ↦ |Ψ| * Hb k, fun _ k ↦ mul_nonneg (abs_nonneg Ψ) (hHb0 k), fun τ₁ h0 h1 ↦ ?_⟩
  obtain ⟨hdψ, hdi⟩ := designed_residual_rows_aux_dpsi NStar Cg T hT τ₁ h0 h1
  refine ⟨hdψ.mul (hg.comp_contDiffOn contDiffOn_snd), fun i hi k τ hτ ↦ ?_⟩
  have e : (fun x ↦ iteratedDerivWithin i (fun s ↦ deriv T.ψ s * g x) (Icc 0 τ₁) τ) =
      fun x ↦ iteratedDerivWithin (i + 1) T.ψ (Ici 0) τ * g x := by cas
  rw [e, ENNReal.ofReal_mul (abs_nonneg Ψ)]
  refine (designed_residual_rows_zero_aux_cnorm_smul k _ g).trans ?_
  have hτ' : τ ∈ Ico 0 T.Tstar := ⟨hτ.1, lt_of_le_of_lt hτ.2 h1⟩
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal
      ((hΨ (i + 1) (by omega) τ hτ').trans (le_abs_self Ψ))) (hgb k)

/-- Uniform time rows for the stirrer velocity and vorticity. -/
theorem designed_residual_rows_aux_ur_steer (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T) (n : ℕ) (Ψ : ℝ)
    (hΨ : ∀ j' ≤ n + 1, ∀ t ∈ Ico 0 T.Tstar, |iteratedDerivWithin j' T.ψ (Ici 0) t| ≤ Ψ) :
    (∀ c : Fin 2, ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < T.Tstar →
      Layer.EnvSmooth (Icc 0 τ₁) (fun τ x ↦ T.uSt τ x c) ∧ ∀ i ≤ n, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ T.uSt s x c) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k)) ∧
    ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < T.Tstar →
      Layer.EnvSmooth (Icc 0 τ₁) T.omSt ∧ ∀ i ≤ n, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ T.omSt s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k) := by
  obtain ⟨Hb, hHb0, hpg_s, hlap_s, -, -, hHb⟩ := designed_residual_rows_aux_Hb Pr
  constructor
  · intro c
    obtain ⟨A, hA0, hA⟩ := designed_residual_rows_aux_ur_psi_mul NStar Cg T hT n Ψ hΨ
        (fun y ↦ perpGrad Pr.H y c) (hpg_s c) Hb hHb0
      (fun k ↦ (hHb k).1 c)
    refine ⟨A, hA0, fun τ₁ h0 h1 ↦ ?_⟩
    obtain ⟨hs, hr⟩ := hA τ₁ h0 h1
    refine ⟨?_, fun i hi k τ hτ ↦ ?_⟩
    · exact hs.congr (fun z _ ↦ by simp [TowerData.uSt])
    · have e2 : (fun x ↦ iteratedDerivWithin i (fun s ↦ T.uSt s x c) (Icc 0 τ₁) τ) =
          fun x ↦ iteratedDerivWithin i (fun s ↦ deriv T.ψ s * perpGrad Pr.H x c) (Icc 0 τ₁) τ := by
        rfl
      rw [e2]; exact hr i hi k τ hτ
  · exact designed_residual_rows_aux_ur_psi_mul NStar Cg T hT n Ψ hΨ (lap Pr.H) hlap_s Hb hHb0
        (fun k ↦ (hHb k).2)

/-- Uniform time rows pass along equalities of fields. -/
theorem designed_residual_rows_aux_ur_congr (Tst : ℝ) (jm : ℕ) (F G : ℝ → R2 → ℝ) (h : F = G)
    (hF : ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) F ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ F s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k)) :
    ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) G ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ G s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k) := by
  subst h; exact hF

/-- Uniform time rows of a higher order give rows of a lower order. -/
theorem designed_residual_rows_aux_ur_le (Tst : ℝ) (jm jm' : ℕ) (hle : jm ≤ jm') (F : ℝ → R2 → ℝ)
    (hF : ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) F ∧ ∀ i ≤ jm', ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ F s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k)) :
    ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) F ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ F s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k) := by
  obtain ⟨A, hA0, hA⟩ := hF
  exact ⟨A, hA0, fun τ₁ h0 h1 ↦
      ⟨(hA τ₁ h0 h1).1, fun i hi k τ hτ ↦ (hA τ₁ h0 h1).2 i (hi.trans hle) k τ hτ⟩⟩

end SolutionConstruction
end BoussinesqBlowup
