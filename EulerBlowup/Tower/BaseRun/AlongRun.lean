/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.StageStep.NextStage.Bootstrap
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.ScheduleSizes
import EulerBlowup.Evolution.PDE.BackgroundRows.Propagators
import EulerBlowup.StageStep.NextStage.RecipeRow.RecipeHyps

import EulerBlowup.Tower.BaseRun.ChildRecords
import EulerBlowup.Tower.BaseRun.NodeDrift
import CAS.CEGA
public import EulerBlowup.Tower.BaseRun.Nodes.NodeBounds
import EulerBlowup.Layer.TimeRates.Corrector.TimeRows

/-!
# Facts along every base run

`base_alongRun_ring` proves `BaseAlongRun` for a base prefix: every partial run that has not
overshot its crossing satisfies the stage rows, keeps the centre and the nodes confined, keeps the
stretching, buoyancy and phase errors small and carries the run facts `BaseRunFactsAt`. The proof
follows the first time a confinement bound would fail, with `base_growing_ring` giving the stage
rows along the run.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff

namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup

open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring

/-- The rotation `J` has norm at most 1. -/
private theorem norm_Jop_le_one : ‖Evolution.Jop‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
    rw [Evolution.Cof_deriv_along_aux_Jop_apply, frame2D_facts_aux_norm_perp, one_mul]

/-- Derivative of the ring steering velocity at a point `n` near the centre: a scaled rotation plus
a correction from the radial dependence of `1/r`. -/
private theorem hasFDerivAt_vSt_near_centre (g : RingGeom) (η : ℝ → ℝ)
    (hη : ReducedSystem.SteerCutoff η)
    (xc : ℝ → R2) (ψ : ℝ → ℝ)
    (t : ℝ) (hxc : ‖xc t‖ ≤ g.r₀ / 2) (n : R2) (hn : ‖n - xc t‖ ≤ g.R₀ / 2) (hr₁ : 0 < g.rad n) :
    HasFDerivAt (ReducedSystem.vSt g η xc ψ t)
      ((deriv ψ t * g.rad (xc t) * (g.rad n)⁻¹) • Evolution.Jop +
        ((deriv ψ t * g.rad (xc t)) •
          ((-(g.rad n ^ 2)⁻¹) • (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ))).smulRight
          (Evolution.Jop (n - xc t))) n := by
  have hR := g.R₀_pos
  obtain ⟨hform, -, -, -⟩ := ReducedSystem.vSt_eq_rotation_near_node g η hη xc ψ t hxc
  set S : Set R2 := Metric.closedBall (xc t) (g.R₀ / 2) with hS
  have hrc : g.rc xc t = g.rad (xc t) := rfl
  have hrad : ∀ y : R2, g.rad y = g.rad (xc t) + (y - xc t) 1 := fun y ↦ by
    change g.r₀ + y 1 = g.r₀ + (xc t) 1 + (y - xc t) 1
    rw [PiLp.sub_apply]; ring
  have heq : EqOn (ReducedSystem.vSt g η xc ψ t) (fun y ↦
      (deriv ψ t * g.rad (xc t) * (g.rad y)⁻¹) • Evolution.Jop (y - xc t)) S := by
    intro y hy
    have h := hform (y - xc t) (by rwa [Metric.mem_closedBall, dist_eq_norm] at hy)
    rw [add_sub_cancel, hrc] at h
    change ReducedSystem.vSt g η xc ψ t y = (deriv ψ t * g.rad (xc t) * (g.rad y)⁻¹) •
        Evolution.Jop (y - xc t)
    rw [h, base_nodeline_offset_le_aux_rotJ, ← Evolution.Cof_deriv_along_aux_Jop_apply, hrad y]
    congr 1
    ring
  have hinv : HasFDerivAt (fun y : R2 ↦ (g.rad y)⁻¹)
      ((-(g.rad n ^ 2)⁻¹) • (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ)) n :=
    (hasDerivAt_inv (ne_of_gt hr₁)).comp_hasFDerivAt n (base_node_s_pot_10_aux2 g n)
  have hs : HasFDerivAt (fun y : R2 ↦ deriv ψ t * g.rad (xc t) * (g.rad y)⁻¹)
      ((deriv ψ t * g.rad (xc t)) •
        ((-(g.rad n ^ 2)⁻¹) • (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ))) n := by fun_prop
  have hJ : HasFDerivAt (fun y : R2 ↦ Evolution.Jop (y - xc t)) Evolution.Jop n := by
    simpa only [map_sub] using Evolution.Jop.hasFDerivAt.sub_const (Evolution.Jop (xc t))
  have hnS : n ∈ S := by rwa [hS, Metric.mem_closedBall, dist_eq_norm]
  have hud : UniqueDiffWithinAt ℝ S n := uniqueDiffOn_convex (convex_closedBall _ _)
    (by rw [interior_closedBall _ (by positivity)]; exact ⟨xc t, Metric.mem_ball_self (by
      positivity)⟩) n hnS
  have h := (((ReducedSystem.vSt_localized_divFree g η hη xc ψ t hxc).1.1.differentiable
    (by simp)) n).hasFDerivAt
  rwa [hud.eq h.hasFDerivWithinAt ((hs.smul hJ).hasFDerivWithinAt.congr' heq hnS)] at h

/-- The steering gradient at `n` differs from `ψ' J` by at most `|ψ'| ‖n - x_c‖ (1/r + r_c/r²)`. -/
private theorem norm_steer_fderiv_sub_le (a rc r₁ : ℝ)
    (hrc : 0 < rc) (hr₁ : 0 < r₁)
    (z : R2) (hz : rc + z 1 = r₁) :
    ‖((a * rc * r₁⁻¹) • Evolution.Jop +
        ((a * rc) • ((-(r₁ ^ 2)⁻¹) • (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ))).smulRight
          (Evolution.Jop z)) - a • Evolution.Jop‖
      ≤ |a| * ‖z‖ * (1 / r₁ + rc / r₁ ^ 2) := by
  have hz1 : |z 1| ≤ ‖z‖ := Layer.time_rates_force_corr_ring_s_cyl_1_aux_abs1 z
  have hJn := norm_Jop_le_one
  have hPn := base_siteJets_ring_proj_norm_aux
  rw [add_sub_right_comm, show (a * rc * r₁⁻¹) • Evolution.Jop - a • Evolution.Jop =
    (a * (rc * r₁⁻¹ - 1)) • Evolution.Jop by module]
  refine (norm_add_le _ _).trans ((add_le_add ?_ ?_).trans_eq (mul_add _ _ _).symm)
  · rw [norm_smul, Real.norm_eq_abs, abs_mul, show rc * r₁⁻¹ - 1 = -(z 1) / r₁ by
      field_simp; linarith, abs_div, abs_neg, abs_of_pos hr₁]
    calc |a| * (|z 1| / r₁) * ‖Evolution.Jop‖ ≤ |a| * (‖z‖ / r₁) * 1 := by gcongr
      _ = |a| * ‖z‖ * (1 / r₁) := by ring
  · rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, abs_of_pos hrc, abs_neg, abs_inv,
      abs_of_pos (by positivity : 0 < r₁ ^ 2), Evolution.Cof_deriv_along_aux_Jop_apply,
      frame2D_facts_aux_norm_perp]
    calc |a| * rc * ((r₁ ^ 2)⁻¹ * ‖(EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ)‖) * ‖z‖
        ≤ |a| * rc * ((r₁ ^ 2)⁻¹ * 1) * ‖z‖ := by gcongr
      _ = |a| * ‖z‖ * (rc / r₁ ^ 2) := by ring

/-- Derivative of the base layer velocity at a point where the profile is 1. -/
private theorem hasFDerivAt_vOfPsi_baseWave {g : RingGeom} (Pr : Profiles)
    (b : RingBaseParams g)
    (Ω N₀ c : ℝ) (ξ n : R2)
    (hf1 : ∀ᶠ y in 𝓝 n, Pr.f (b.ell0⁻¹ • y) = 1) (hr : 0 < g.rad n) :
    HasFDerivAt (vOfPsi g (fun y ↦
      Ω / N₀ ^ 2 * g.r₀ * Real.cos (N₀ * (inner ℝ ξ y + c)) * Pr.f (b.ell0⁻¹ • y)))
      ((((g.rad n)⁻¹ * (Ω / N₀ ^ 2 * g.r₀ * N₀)) •
        (Real.cos (N₀ * (inner ℝ ξ n + c)) • (N₀ • innerSL ℝ ξ)) +
         Real.sin (N₀ * (inner ℝ ξ n + c)) • ((Ω / N₀ ^ 2 * g.r₀ * N₀) • ((-(g.rad n ^ 2)⁻¹) •
           (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ)))).smulRight (perp ξ)) n := by
  obtain ⟨hXd, -, _⟩ := base_node_s_pot_10_aux1 ξ c
  set Ψ : R2 → ℝ := fun y ↦
      Ω / N₀ ^ 2 * g.r₀ * Real.cos (N₀ * (inner ℝ ξ y + c)) * Pr.f (b.ell0⁻¹ • y) with hΨ
  have hΦd : ∀ y : R2, HasFDerivAt (fun z : R2 ↦
      Ω / N₀ ^ 2 * g.r₀ * Real.cos (N₀ * (inner ℝ ξ z + c)))
      ((Ω / N₀ ^ 2 * g.r₀) • (-Real.sin (N₀ * (inner ℝ ξ y + c)) • (N₀ • innerSL ℝ ξ))) y := fun y ↦
    ((Real.hasDerivAt_cos _).comp_hasFDerivAt y ((hXd y).const_mul N₀)).const_mul _
  have hgrad : ∀ y : R2, (∀ᶠ z in 𝓝 y, Pr.f (b.ell0⁻¹ • z) = 1) → ∀ i : Fin 2,
      pd i Ψ y = (Ω / N₀ ^ 2 * g.r₀) * (-Real.sin (N₀ * (inner ℝ ξ y + c)) * (N₀ * ξ i)) := by
    intro y hy i
    have hev : Ψ =ᶠ[𝓝 y] fun z : R2 ↦ Ω / N₀ ^ 2 * g.r₀ * Real.cos (N₀ * (inner ℝ ξ z + c)) := by
      filter_upwards [hy] with z hz
      simp only [hΨ, hz, mul_one]
    rw [pd, hev.fderiv_eq, (hΦd y).fderiv]
    simp [e, EuclideanSpace.inner_single_right]
  have hev : vOfPsi g Ψ =ᶠ[𝓝 n]
      fun y ↦ ((g.rad y)⁻¹ * (Ω / N₀ ^ 2 * g.r₀ * N₀) * Real.sin (N₀ * (inner ℝ ξ y + c))) •
        perp ξ := by
    filter_upwards [hf1.eventually_nhds] with y hy
    change -((Ring3D.rr g.r₀ y)⁻¹) • perpGrad Ψ y = _
    rw [perpGrad, hgrad y hy 0, hgrad y hy 1, show Ring3D.rr g.r₀ y = g.rad y from rfl]
    ext j
    fin_cases j <;> simp only [Fin.isValue, neg_mul, mul_neg, neg_neg, e, neg_smul, smul_add,
      smul_neg, Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
      PiLp.single_eq_same, PiLp.single_eq_of_ne, smul_eq_mul, mul_one, mul_zero, ne_eq,
      zero_ne_one, one_ne_zero, not_false_eq_true, add_zero, zero_add, neg_zero, perp,
      neg_inj] <;> ring
  have hinv : HasFDerivAt (fun y : R2 ↦ (g.rad y)⁻¹)
      ((-(g.rad n ^ 2)⁻¹) • (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ)) n :=
    (hasDerivAt_inv (ne_of_gt hr)).comp_hasFDerivAt n (base_node_s_pot_10_aux2 g n)
  have hsin : HasFDerivAt (fun y : R2 ↦ Real.sin (N₀ * (inner ℝ ξ y + c)))
      (Real.cos (N₀ * (inner ℝ ξ n + c)) • (N₀ • innerSL ℝ ξ)) n :=
    (Real.hasDerivAt_sin _).comp_hasFDerivAt n ((hXd n).const_mul N₀)
  exact (((hinv.mul_const _).mul hsin).smul_const (perp ξ)).congr_of_eventuallyEq hev

/-- The base layer velocity gradient differs from the shear `Ω ξ^⊥⟨ξ, ·⟩` by at most
`|Ω| (|r₀/r - 1| + r₀/r (1 - cos) + r₀/(N₀ r²) |sin|)`. -/
private theorem norm_baseWave_fderiv_sub_shear_le (g : RingGeom)
    (Ω N₀ c : ℝ) (hN : 0 < N₀)
    (ξ n : R2) (hξ : ‖ξ‖ = 1)
    (hr : 0 < g.rad n) :
    ‖(((g.rad n)⁻¹ * (Ω / N₀ ^ 2 * g.r₀ * N₀)) •
      (Real.cos (N₀ * (inner ℝ ξ n + c)) • (N₀ • innerSL ℝ ξ)) +
         Real.sin (N₀ * (inner ℝ ξ n + c)) • ((Ω / N₀ ^ 2 * g.r₀ * N₀) • ((-(g.rad n ^ 2)⁻¹) •
           (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ)))).smulRight (perp ξ)
      - Ω • (innerSL ℝ ξ).smulRight (perp ξ)‖
      ≤ |Ω| * (|g.r₀ / g.rad n - 1| + g.r₀ / g.rad n * (1 - Real.cos (N₀ * (inner ℝ ξ n + c))) +
          g.r₀ / (N₀ * g.rad n ^ 2) * |Real.sin (N₀ * (inner ℝ ξ n + c))|) := by
  set r₁ : ℝ := g.rad n
  set φ : ℝ := N₀ * (inner ℝ ξ n + c)
  set P : R2 →L[ℝ] ℝ := (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) with hP
  have hr0 := g.r₀_pos
  have hpn : ‖perp ξ‖ = 1 := by rw [frame2D_facts_aux_norm_perp, hξ]
  have hcos : 0 ≤ 1 - Real.cos φ := by linarith [Real.cos_le_one φ]
  set ℓ : R2 →L[ℝ] ℝ := ((r₁⁻¹ * (Ω / N₀ ^ 2 * g.r₀ * N₀)) • (Real.cos φ • (N₀ • innerSL ℝ ξ)) +
      Real.sin φ • ((Ω / N₀ ^ 2 * g.r₀ * N₀) • ((-(r₁ ^ 2)⁻¹) • P))) - Ω • innerSL ℝ ξ with hℓ
  have hop : ((r₁⁻¹ * (Ω / N₀ ^ 2 * g.r₀ * N₀)) • (Real.cos φ • (N₀ • innerSL ℝ ξ)) +
        Real.sin φ • ((Ω / N₀ ^ 2 * g.r₀ * N₀) • ((-(r₁ ^ 2)⁻¹) • P))).smulRight (perp ξ)
      - Ω • (innerSL ℝ ξ).smulRight (perp ξ) = ℓ.smulRight (perp ξ) := by
    apply ContinuousLinearMap.ext; intro w
    simp only [hℓ, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      add_apply, smul_smul, sub_smul, smul_eq_mul]
  rw [hop, ContinuousLinearMap.norm_smulRight_apply, hpn, mul_one]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  have hiw : |inner ℝ ξ w| ≤ ‖w‖ := by simpa [hξ] using abs_real_inner_le_norm ξ w
  have hw1 : |P w| ≤ ‖w‖ := Layer.time_rates_force_corr_ring_s_cyl_1_aux_abs1 w
  have hval : ℓ w = Ω * (g.r₀ / r₁ * Real.cos φ - 1) * inner ℝ ξ w -
      (Ω * (g.r₀ / (N₀ * r₁ ^ 2)) * Real.sin φ) * P w := by
    simp only [hℓ, sub_apply, add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp
    ring
  rw [Real.norm_eq_abs, hval]
  have hA : |g.r₀ / r₁ * Real.cos φ - 1| ≤ |g.r₀ / r₁ - 1| + g.r₀ / r₁ * (1 - Real.cos φ) := by
    rw [show g.r₀ / r₁ * Real.cos φ - 1 = (g.r₀ / r₁ - 1) - g.r₀ / r₁ * (1 - Real.cos φ) by ring]
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (mul_nonneg (by positivity) hcos)])
  calc _ ≤ |Ω * (g.r₀ / r₁ * Real.cos φ - 1) * inner ℝ ξ w| + |Ω * (g.r₀ / (N₀ * r₁ ^ 2)) *
        Real.sin φ * P w| := abs_sub _ _
    _ ≤ |Ω| * (|g.r₀ / r₁ - 1| + g.r₀ / r₁ * (1 - Real.cos φ)) * ‖w‖ +
        |Ω| * (g.r₀ / (N₀ * r₁ ^ 2)) * |Real.sin φ| * ‖w‖ := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_pos (by positivity : 0 < g.r₀ / (N₀ * r₁ ^ 2))]
      gcongr
    _ = _ := by ring

/-- Gradient error at node 1: the node background gradient of layer 1 differs from the steering
rotation plus the base shear by at most a rotation term in `‖x₁ - x_c‖` and base shear terms in the
radius ratio and the base phase at node 1. -/
private theorem norm_nbg_D_sub_le {g : RingGeom} {Pr : Profiles} (Cg : ℝ → ℝ)
    (b : RingBaseParams g) (η : ℝ → ℝ) (T' : TowerData g b.kapC Pr) (t₁ : ℝ)
    (hst : T'.SteerAlongRun η t₁) (hB' : T'.BaseOKRing Cg b) (t : ℝ) (ht : t ∈ Icc 0 t₁)
    (htin : T'.pl.tIn 1 ≤ t) (ρ : ℝ) (hρc : ‖T'.xc t‖ ≤ ρ) (hρ1 : ‖T'.node 1 t‖ ≤ ρ)
    (hρR : 4 * ρ ≤ g.R₀) (hρℓ : ρ ≤ b.ell0 / 4) :
    ‖(T'.nbg 1 t₁).D t - ((deriv T'.pl.ψ t) • Evolution.Jop +
        (T'.pl.Om0 t) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T'.pl.ψ t)))
          (perp (frameE2 (T'.pl.ψ t))))‖
      ≤ |deriv T'.pl.ψ t| * ‖T'.nodeRel 1 t‖ *
            (1 / g.rad (T'.node 1 t) + g.rad (T'.xc t) / g.rad (T'.node 1 t) ^ 2) +
        |T'.pl.Om0 t| * (|g.r₀ / g.rad (T'.node 1 t) - 1| +
          (g.r₀ / g.rad (T'.node 1 t)) *
            (T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 t) (T'.nodeRel 1 t) + T'.basePhaseOff t)) ^ 2 /
              2 +
          (g.r₀ / (T'.pl.base.N0 * g.rad (T'.node 1 t) ^ 2)) *
            |T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 t) (T'.nodeRel 1 t) + T'.basePhaseOff t)|) := by
  have hr₀ := g.r₀_pos
  have hR₀ := g.R₀_pos
  have hRr := g.R₀_le
  have hN0 : 0 < T'.pl.base.N0 := T'.pl.base.N0_pos
  set n : R2 := T'.node 1 t
  set z₀ : R2 := T'.nodeRel 1 t
  set ξ : R2 := T'.pl.xiN 0 t with hξ
  have hz₀def : z₀ = n - T'.xc t := rfl
  have hξE : ξ = frameE2 (T'.pl.ψ t) := by simp [hξ, Tower.TowerData.xiN]
  have hξn : ‖ξ‖ = 1 := by
    rw [hξE]; exact BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
  rw [← hξE]
  have hxc1 : |T'.xc t 1| ≤ ρ := (Layer.time_rates_force_corr_ring_s_cyl_1_aux_abs1 _).trans hρc
  have hn1 : |n 1| ≤ ρ := (Layer.time_rates_force_corr_ring_s_cyl_1_aux_abs1 _).trans hρ1
  have hrcpos : 0 < g.rad (T'.xc t) := by
    change 0 < g.r₀ + T'.xc t 1; have := (abs_le.mp hxc1).1; linarith
  have hr₁pos : 0 < g.rad n := by change 0 < g.r₀ + n 1; have := (abs_le.mp hn1).1; linarith
  have hz₀R : ‖n - T'.xc t‖ ≤ g.R₀ / 2 := (norm_sub_le _ _).trans (by linarith)
  have hrz : g.rad (T'.xc t) + z₀ 1 = g.rad n := by
    change g.r₀ + T'.xc t 1 + z₀ 1 = g.r₀ + n 1
    rw [hz₀def, PiLp.sub_apply]; ring
  obtain ⟨hη, hStEq⟩ := hst
  have hDS := hasFDerivAt_vSt_near_centre g η hη T'.xc T'.pl.ψ t (by linarith) n hz₀R hr₁pos
  have hL0 := hB'.layer0 t ht.1
  set c : ℝ := T'.basePhaseOff t
  set Ψ0 : R2 → ℝ := fun y ↦ T'.pl.Om0 t / T'.pl.base.N0 ^ 2 * g.r₀ *
      Real.cos (T'.pl.base.N0 * (inner ℝ ξ (y - T'.xc t) + c)) * Pr.f (b.ell0⁻¹ • y)
  have hu0 : ∀ y, T'.pl.uL 0 t (y - T'.xc t) = vOfPsi g Ψ0 y := fun y ↦ hL0.2.1 y
  set c' : ℝ := c - inner ℝ ξ (T'.xc t) with hc'
  have hφeq : ∀ y : R2, inner ℝ ξ (y - T'.xc t) + c = inner ℝ ξ y + c' := fun y ↦ by
    rw [hc', inner_sub_right]; ring
  have hΨ0' : Ψ0 = fun y ↦ T'.pl.Om0 t / T'.pl.base.N0 ^ 2 * g.r₀ *
      Real.cos (T'.pl.base.N0 * (inner ℝ ξ y + c')) * Pr.f (b.ell0⁻¹ • y) := by
    funext y
    change T'.pl.Om0 t / T'.pl.base.N0 ^ 2 * g.r₀ *
        Real.cos (T'.pl.base.N0 * (inner ℝ ξ (y - T'.xc t) + c)) *
        Pr.f (b.ell0⁻¹ • y) = _
    rw [hφeq y]
  have hf1 : ∀ᶠ y in 𝓝 n, Pr.f (b.ell0⁻¹ • y) = 1 := by
    have hℓ := b.ell0_pos
    filter_upwards [Metric.ball_mem_nhds n (by positivity : 0 < b.ell0 / 4)] with y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    refine Pr.hf.eq_one _ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hℓ), inv_mul_le_iff₀ hℓ]
    linarith [norm_le_norm_add_norm_sub' y n]
  have hDB := hasFDerivAt_vOfPsi_baseWave Pr b (T'.pl.Om0 t) T'.pl.base.N0 c' ξ n hf1 hr₁pos
  rw [← hΨ0'] at hDB
  set vq : R2 := derivWithin (T'.node 1) (Icc (T'.pl.tIn 1) t₁) t
  set F : R2 → R2 := fun y ↦ ReducedSystem.vSt g η T'.xc T'.pl.ψ t y + vOfPsi g Ψ0 y
  have hFd : HasFDerivAt F _ n := hDS.add hDB
  have hUfun : (T'.nbg 1 t₁).U t = fun x ↦ F (n + x) - vq := by
    funext x
    have h1 : min t t₁ = t := min_eq_left ht.2
    have h2 : max (min t t₁) (T'.pl.tIn 1) = t := by rw [h1]; exact max_eq_left htin
    change T'.Vlt 1 (min t t₁) (T'.nodeRel 1 (max (min t t₁) (T'.pl.tIn 1)) + x) -
      derivWithin (T'.node 1) (Icc (T'.pl.tIn 1) t₁) (max (min t t₁) (T'.pl.tIn 1)) = _
    rw [h2, h1]
    change T'.vStS t (z₀ + x) + ∑ i ∈ Finset.range 1, T'.pl.uL i t (z₀ + x) - vq = F (n + x) - vq
    rw [Finset.sum_range_one]
    have e1 : T'.xc t + (z₀ + x) = n + x := by rw [hz₀def]; abel
    have e2 : z₀ + x = (n + x) - T'.xc t := by rw [hz₀def]; abel
    change T'.vSt t (T'.xc t + (z₀ + x)) + T'.pl.uL 0 t (z₀ + x) - vq = _
    rw [(hStEq t ht).1, e1, e2, hu0]
  have hD : (T'.nbg 1 t₁).D t = fderiv ℝ F n := by
    unfold Layer.Background.D
    rw [hUfun, fderiv_sub_const, fderiv_comp_add_left, add_zero]
  rw [hD, hFd.fderiv, ← hz₀def]
  have hsb := norm_steer_fderiv_sub_le (deriv T'.pl.ψ t) (g.rad (T'.xc t))
      (g.rad n) hrcpos hr₁pos z₀ hrz
  have hlb := norm_baseWave_fderiv_sub_shear_le g (T'.pl.Om0 t) T'.pl.base.N0 c' hN0 ξ n hξn hr₁pos
  have hφn : T'.pl.base.N0 * (inner ℝ ξ n + c') =
      T'.pl.base.N0 * (inner ℝ ξ (n - T'.xc t) + c) := by rw [hφeq n]
  conv at hlb => rhs; rw [hφn, ← hz₀def]
  set φ := T'.pl.base.N0 * (inner ℝ ξ z₀ + c)
  refine le_trans (le_of_eq ?_ |>.trans (norm_add_le _ _))
    (add_le_add hsb (hlb.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))))
  · congr 1; abel
  · linarith [mul_le_mul_of_nonneg_left (show 1 - Real.cos φ ≤ φ ^ 2 / 2 by
      linarith [Real.one_sub_sq_div_two_le_cos (x := φ)]) (by positivity : 0 ≤ g.r₀ / g.rad n),
      mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := φ))
        (by positivity : 0 ≤ g.r₀ / (T'.pl.base.N0 * g.rad n ^ 2))]

/-- `N^(-2+2/80) G G' ≤ 10⁻⁷` for `log N ≥ 17` and `G, G' ≤ N^(1/320)`. -/
private theorem rpow_mul_mul_le_of_log_ge (N G G' : ℝ) (hL : 17 ≤ Real.log N) (hN : 0 < N)
    (hG' : 0 ≤ G') (hGle : G ≤ N ^ ((1 / 80 : ℝ) / 4)) (hG'le : G' ≤ N ^ ((1 / 80 : ℝ) / 4)) :
    N ^ (-2 + 2 * (1 / 80 : ℝ)) * G * G' ≤ 1e-7 := by
  have hN7 : (1e7 : ℝ) ≤ N := by
    have h17 : (1e7 : ℝ) ≤ Real.exp 17 := by cega
    exact h17.trans ((Real.exp_le_exp.2 hL).trans_eq (Real.exp_log hN))
  calc N ^ (-2 + 2 * (1 / 80 : ℝ)) * G * G' ≤
        N ^ (-2 + 2 * (1 / 80 : ℝ)) * N ^ ((1 / 80 : ℝ) / 4) * N ^ ((1 / 80 : ℝ) / 4) := by gcongr
    _ = N ^ (-(63 / 32) : ℝ) := by rw [← Real.rpow_add hN, ← Real.rpow_add hN]; norm_num
    _ ≤ N ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    _ ≤ 1e-7 := by
      rw [Real.rpow_neg_one, inv_le_comm₀ hN (by norm_num)]; exact le_trans (by norm_num) hN7

/-- If the square of a sum of nonnegative terms, the first at least `158`, is at most `L`, each term
is at most `L`, and `L ≥ 17`. -/
private theorem le_of_sum_sq_le {a b c d e f h L : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hh : 0 ≤ h) (ha1 : 158 ≤ a)
    (hL : (a + b + c + d + e + f + h) ^ 2 ≤ L) :
    2 ≤ L ∧ a ≤ L ∧ b ≤ L ∧ c ≤ L ∧ d ≤ L ∧ e ≤ L ∧ f ≤ L ∧ 17 ≤ L := by
  have hSS : a + b + c + d + e + f + h ≤ (a + b + c + d + e + f + h) ^ 2 := by nlinarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith⟩

/-- A partial base run up to `t₁` restricts to a partial base run up to every `s ∈ (0, t₁]`. -/
private theorem base_partialRun_restrict {g : RingGeom} {Pr : Profiles} (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Cg : ℝ → ℝ) (b : RingBaseParams g) (T₀ : TowerData g b.kapC Pr) (hB₀ : T₀.BaseOKRing Cg b)
    (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁)
    (hB' : T'.BaseOKRing Cg b) (s : ℝ) (hs : s ∈ Ioc 0 t₁) :
    T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev s :=
  Tower.isPartialRun_restrict Kop hK χ₀ hχ η T₀ T' b 0 c t₁ s hrun
    (Set.subsingleton_of_forall_eq 0 (fun _ hi ↦ Nat.le_zero.mp hi) |>.monotoneOn _)
    hB₀.t_zero.ge ⟨hB₀.t_zero.le.trans hs.1.le, hs.2⟩
    (base_drive_ring_s_cyl_5_aux_psiDiff Cg b Kop hK χ₀ hχ η T₀ T' c _ t₁ hrun hB' s
      ⟨hs.1.le, hs.2⟩)

/-- Stage rows of layer 1 along the base run: under the growing facts and the phase regime, the
stage PDE predicate of layer 1 holds at every time of the run. -/
private theorem base_growing_ring (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (Cg : ℝ → ℝ)
    (b : RingBaseParams g) (p : Tower.BaseParams)
    (hnorm : b.kapC * p.A0 = 1e5) (hN0 : Real.sqrt (b.kapC * p.A0) / 2 ≤ p.N0)
    (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁)
    (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁)
    (hB' : T'.BaseOKRing Cg b) (hreg : T'.RunRegular 0 t₁)
    (Cd : ℝ → ℝ) (hCgCd : ∀ β : ℝ, Cg β ≤ Cd β)
    (hSLd : T₀.gaugeL Cd 1 ≤ T₀.pl.N 1 ^ (T₀.betaL 1 / 4))
    (ρ : ℝ) (hρ : 0 ≤ ρ ∧ 4 * ρ ≤ g.R₀)
    (hρCd : ρ ≤ T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cd 1)
    (hconf : ∀ u ∈ Icc 0 t₁, ‖T'.xc u‖ ≤ ρ ∧ T'.dTot 0 u ≤ ρ ∧ ‖T'.node 1 u‖ ≤ ρ ∧
      ‖T'.nodeRel 1 u‖ ≤ ρ ∧
      |inner ℝ (T'.pl.xi 1 u) (T'.nodeRel 1 u)| ≤ T'.pl.N 1 ^ (1 - T'.betaL 1) * ρ)
    (Cε : ℝ → ℝ) (Nrow NStar : ℝ → ℝ)
    (hrows : (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b).rows Cg Cε Nrow NStar)
          (hNrow : Nrow (1 / 80) ≤ T₀.pl.N 1)
    (hNA : (p.N0 + p.A0 + Real.sqrt (b.kapC * p.A0) + b.Gbar0 + g.r₀ + g.r₀⁻¹ + b.ell0⁻¹) ^ 2 ≤
          Real.log (T₀.pl.N 1))
    (hLnode0 : ∀ s ∈ Icc 0 t₁, T'.Lnode0 Cd 0 s)
    (hOm0 : ∀ u ∈ Icc 0 t₁, |T'.pl.Om0 u| ≤ 33 / 10 * Real.sqrt (b.kapC * T'.pl.base.A0))
    (hdψ : ∀ u ∈ Icc 0 t₁, |deriv T'.pl.ψ u| ≤ Real.log (T₀.pl.N 1))
    (Kc : Layer.S4Const) (hTera : t₁ ≤ Kc.Tera)
    (hKcP : Kc.P = T₀.gaugeL Cg 1)
    (hnode1 : ∀ s ∈ Icc 0 t₁, ∀ u ∈ Icc 0 s, |(T'.nbg 1 s).mu u| ≤ ρ ∧
          |(T'.nbg 1 s).kappaC u / b.kapC - 1| ≤ ρ ∧
      |T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 u) (T'.node 1 u - T'.xc u) + T'.basePhaseOff u)| ≤ ρ)
    (hgauge : ∀ s ∈ Icc 0 t₁, Layer.GaugeHyp b.kapC (T'.pl.P 1) (T'.nbg 1 s).toBackground Kc
          (T'.pl.N 0) (Cg (T'.pl.P 1).β))
    (hH1 : ∀ s ∈ Ioc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
          T'.IsKinOnRing 1 s R →
      (∀ u ∈ Icc 0 s, ∀ x : R2, T'.pl.uL 1 u x =
          Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) →
      ∀ s' ∈ Icc 0 s, ∀ u ∈ Icc 0 s, s' ≤ u → ‖R.Rhat u s'‖ * R.growth s' ≤ Kc.CR' * R.growth u)
    (hH2 : ∀ s ∈ Ioc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
          T'.IsKinOnRing 1 s R →
      (∀ u ∈ Icc 0 s, ∀ x : R2, T'.pl.uL 1 u x =
          Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) →
      (∀ s' ∈ Icc 0 s, ∀ u ∈ Icc 0 s, ‖R.Phi u s'‖ ≤ (T'.pl.P 1).gammaStar) ∧
          (∀ u ∈ Icc 0 s, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN u‖ ∧
            ‖R.xiN u‖ ≤ 6.5 / (T'.pl.P 1).psi0))
    (hgrowth : ∀ s ∈ Ioc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
          T'.IsKinOnRing 1 s R →
      (∀ u ∈ Icc 0 s, ∀ x : R2, T'.pl.uL 1 u x =
          Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) →
      ∀ u ∈ Icc 0 s, 0 < R.growth u)
    (hamp : ∀ s ∈ Ioc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
          T'.IsKinOnRing 1 s R →
      (∀ u ∈ Icc 0 s, ∀ x : R2, T'.pl.uL 1 u x =
          Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) →
      ∀ u ∈ Icc 0 s, 0 ≤ R.growth u ∧ R.growth u * (T'.pl.P 1).thetaSeed ≤
          32 * (T'.pl.P 1).thetaPark)
    (hphase : ∀ s ∈ Ioc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
          T'.IsKinOnRing 1 s R →
      (∀ u ∈ Icc 0 s, ∀ x : R2, T'.pl.uL 1 u x =
          Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) →
      ∀ u ∈ Icc 0 s, Layer.PhaseRegimeRing g (R.X u) (T'.pl.P 1).M (T'.pl.P 1).gammaStar Kc.CX
          ((T'.pl.P 1).gammaStar * (T'.pl.P 1).ell)) :
    ∀ s ∈ Ioc 0 t₁, (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b).stagePDE T' Cg 1 s := by
  intro s hs
  obtain ⟨hP, hN1, ⟨hβT, hbL0⟩, hgL, ⟨hbase', hbp⟩, ⟨htIn, -, -⟩, -, -, -,
    ⟨-, -, -, -, -, hκ⟩⟩ :=
    base_alongRun_ring_s_ba_1_aux_pins Kop hK χ₀ hχ η Cg b p T₀ Λ₁ hT₀ T' c t₁ hrun hB'
  have hsI : s ∈ Icc 0 t₁ := ⟨hs.1.le, hs.2⟩
  have hI : ∀ u ∈ Icc (T'.pl.tIn 1) s, u ∈ Icc 0 t₁ := fun u hu ↦
    ⟨by rw [← htIn]; exact hu.1, hu.2.trans hs.2⟩
  have hβ1 : (T'.pl.P 1).β = 1 / 80 := hβT.trans hbL0
  have hrunS := base_partialRun_restrict Kop hK χ₀ hχ η Cg b T₀ hT₀.baseOK T' c t₁ hrun hB' s hs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsteerS, hrealS, hkinS, hUKS⟩ := id hrunS
  obtain ⟨hwf, hμc, -, -⟩ := nbg_regular_along_run g b.kapC Pr Kop hK χ₀ hχ η b T₀ T' 0 c (1 / 80)
    (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev s hrunS (hreg.mono hs.2) 1 le_rfl le_rfl
    (by rw [htIn]; exact hs.1)
  obtain ⟨R, hR, -, -, hid, -, -, -⟩ := hrealS 1 le_rfl le_rfl
  have hid' : ∀ u ∈ Icc 0 s, ∀ x : R2, T'.pl.uL 1 u x =
      Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u) := fun u hu ↦
    hid u (by rwa [htIn])
  have hJ : ∀ u ∈ Icc (T'.pl.tIn 1) s, u ∈ Icc 0 s := fun u hu ↦ by rwa [htIn] at hu
  have hNP : (T'.pl.P 1).N = T'.pl.N 1 := by simp [Tower.TowerData.N]
  have h316 := Real.sqrt_le_sqrt (show (316 : ℝ) ^ 2 ≤ b.kapC * p.A0 by rw [hnorm]; norm_num)
  rw [Real.sqrt_sq (by norm_num)] at h316
  rw [← hN1] at hNA
  obtain ⟨hL2, hLN0, hLA0, hLsq, hLG, hLr, hLri, hL17⟩ :=
    le_of_sum_sq_le (by linarith [p.A0_ge]) (Real.sqrt_nonneg _) b.Gbar0_pos.le g.r₀_pos.le
      (inv_nonneg.2 g.r₀_pos.le) (inv_nonneg.2 b.ell0_pos.le) (by linarith) hNA
  have hNd : T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cd 1 =
      T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cd 1 := by rw [hN1, hβT, hgL]
  have hA : T'.RowAnteRing Kop hK χ₀ hχ (fun T τ ↦ T.SteerAlongRun η τ) Cg Cd Nrow b 0 1 s := by
    unfold TowerData.RowAnteRing
    refine ⟨le_rfl, baseOKRing_exponent_irrel T' Cg Cd b hB', by rw [hβ1, hN1]; exact hNrow,
      (T'.pl.P 1).β_pos, (T'.pl.P 1).β_le, htIn.ge, fun i hi ↦ ?_,
      ⟨hL2, by rw [hbase', hbp]; exact hLN0, by rw [hbase', hbp]; exact hLA0,
        by rw [hbase', hbp]; exact hLsq, hLG, hLr, hLri,
        fun u hu ↦ (hOm0 u (hI u hu)).trans_eq (by norm_num)⟩,
      fun u hu ↦ by rw [hN1]; exact hdψ u (hI u hu), hsteerS, fun _ hi him ↦ by omega, hUKS,
      fun _ hi him ↦ by omega, le_rfl, hkinS, fun _ hj hjm ↦ by omega, hLnode0 s hsI,
      fun u hu ↦ (hconf u (hI u hu)).2.2.2.1.trans (hρCd.trans_eq hNd.symm), hCgCd,
      fun j hj1 hj2 ↦ ?_, fun u hu ↦ (hconf u ⟨hu.1, hu.2.trans hs.2⟩).1.trans (by linarith [hρ.2]),
      fun u hu ↦ (hconf u (hI u hu)).2.2.1.trans (by linarith [hρ.2]), hkinS.centre_cont,
      fun u hu ↦ (hconf u ⟨hu.1, hu.2.trans hs.2⟩).2.1.trans (hρCd.trans_eq hNd.symm)⟩
    · obtain rfl : i = 0 := by omega
      exact le_rfl
    · obtain rfl : j = 1 := le_antisymm hj2 hj1
      rw [hgL, hN1, hP]; exact hSLd
  obtain ⟨hH4, hGlob, hr0, hmu⟩ := pdeR_growing_ring_s_unq_3_aux_rows_of_ante Kop hK χ₀ hχ _ b Cg
    Cd Nrow hrows.1 T' 0 1 s hA Kc (by rw [hKcP, hgL])
  obtain ⟨had, hbd⟩ := pdeR_row4_interval_form_s_asm_2_aux_exact_smooth hwf (T'.pl.P 1) hκ.ne'
    (Evolution.reg_solOp_size_aux_M _) R hR.exact
  have hsG : s ≤ T₀.gaugeL Cd 1 := by
    rw [← hgL]
    exact (hs.2.trans (hTera.trans (hgauge s hsI).Tera)).trans
      (pdeR_growing_ring_s_asm_4_aux_gauge_mono _ (by rw [hNP]; linarith) (hCgCd _))
  have hN0pos : 0 < T₀.pl.N 1 := by rw [← hN1, ← hNP]; exact Real.exp_pos _
  have hL17' : 17 ≤ Real.log (T₀.pl.N 1) := by rw [← hN1]; exact hL17
  have hSLd' : T₀.gaugeL Cd 1 ≤ T₀.pl.N 1 ^ ((1 / 80 : ℝ) / 4) := by rw [← hbL0]; exact hSLd
  have hρs : ρ * s ≤ 1e-7 := (mul_le_mul hρCd hsG hs.1.le (hρ.1.trans hρCd)).trans (by
    rw [hbL0]; exact rpow_mul_mul_le_of_log_ge (T₀.pl.N 1) _ _ hL17' hN0pos
      (hs.1.le.trans hsG) hSLd' hSLd')
  have hρ7 : ρ ≤ 1e-7 := hρCd.trans (by
    rw [← mul_one (_ * T₀.gaugeL Cd 1), hbL0]
    exact rpow_mul_mul_le_of_log_ge (T₀.pl.N 1) _ _ hL17' hN0pos zero_le_one hSLd'
      (Real.one_le_rpow ((Real.log_nonneg_iff hN0pos).1 (by linarith)) (by norm_num)))
  have hmuI : ∫ t in (T'.nbg 1 s).tIn..(T'.nbg 1 s).τ, |(T'.nbg 1 s).mu t| ≤ 1e-7 := by
    change ∫ t in (T'.pl.tIn 1)..s, |(T'.nbg 1 s).mu t| ≤ 1e-7
    rw [htIn]
    refine (Real.le_norm_self _).trans ((intervalIntegral.norm_integral_le_of_norm_le_const
      fun t ht ↦ ?_).trans (by rw [sub_zero, abs_of_pos hs.1]; exact hρs))
    rw [Set.uIoc_of_le hs.1.le] at ht
    rw [Real.norm_eq_abs, abs_abs]; exact (hnode1 s hsI t ⟨ht.1.le, ht.2⟩).1
  have hRH : Layer.RecipeHyp (T'.pl.P 1) R Kc (T'.pl.N (1 - 1)) (Cg (T'.pl.P 1).β) :=
    recipeHyp_on_era T' 1 s R Kc (Cg (T'.pl.P 1).β) hwf
      (fun u hu ↦ hphase s hs R hR hid' u (hJ u hu))
      ⟨fun s' hs' u hu ↦ (hH2 s hs R hR hid').1 s' (hJ s' hs') u (hJ u hu),
        fun u hu ↦ (hH2 s hs R hR hid').2 u (hJ u hu)⟩
      (fun u hu x hx ↦ (Layer.FgParts_reg_ring_aux_hp g _ (hwf.node_ok u hu)).2.1 (by
        rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hx; linarith [g.one_le_R₀]))
      hH4 (fun s' hs' u hu hsu ↦ hH1 s hs R hR hid' s' (hJ s' hs') u (hJ u hu) hsu)
      (by rw [htIn]; linarith [hTera, hs.2, hs.1])
      ⟨had, hbd, pdeR_row4_interval_form_s_asm_2_aux_mu_smooth T' 1 s (by rw [htIn]; exact hs.1)
        (by rw [htIn])
        ((hreg.nodes 1 le_rfl).mono (Icc_subset_Icc le_rfl hs.2)) (fun u hu ↦
          hreg.nodesOK 1 le_rfl u ⟨hu.1, hu.2.trans hs.2⟩)⟩
      hR.exact (fun u hu ↦ hgrowth s hs R hR hid' u (hJ u hu))
      (fun u hu ↦ ((pdeR_row4_interval_form_s_asm_2_aux_imu_abs_le_small (T'.nbg 1 s) hμc u
        hu).trans hmuI).trans (by norm_num)) (hgauge s hsI) hr0 hmu
  refine ⟨R, hR, fun u hu ↦ hamp s hs R hR hid' u (hJ u hu), Kc, hRH, hGlob, ρ,
    hρ7.trans (by norm_num), pdeR_row4_interval_form_s_asm_2_aux_dressHyp_of_exact R hκ
      hR.exact (fun t ht ↦ (hnode1 s hsI t (hJ t ht)).2.1) hμc
      (by change T'.pl.tIn 1 ≤ s; rw [htIn]; exact hs.1.le) hmuI⟩

/-- Continuity bootstrap for the ten confinement bounds along a regular base run that agrees with
the prefix: they hold on the free window `[0, M]`, and if they improve to half their margins at
every `t ∈ [M, τ]` up to which they hold, they hold up to a little beyond `τ`. -/
private theorem base_bounds_extend {g : RingGeom} {Pr : Profiles} (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Cg : ℝ → ℝ) (b : RingBaseParams g) (p : Tower.BaseParams) (T₀ : TowerData g b.kapC Pr)
    (Λ₁ : ℝ) (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁)
    (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ τ ρc ρn SF aF φF VF : ℝ)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁)
    (hB' : T'.BaseOKRing Cg b) (hreg : T'.RunRegular 0 t₁)
    (hag : Evolution.RunsAgreeUpTo T₀ T' 0 (T₀.pl.manStart 1)) (hMτ : T₀.pl.manStart 1 ≤ τ)
    (hτ : τ ≤ t₁) (hρc : 0 < ρc) (hρn : 0 < ρn) (hSF : 0 < SF) (haF : 0 < aF) (hφF : 0 < φF)
    (hVF : 0 < VF)
    (himp : ∀ t ∈ Icc (T₀.pl.manStart 1) τ, (∀ u ∈ Icc 0 t, ‖T'.xc u‖ ≤ ρc ∧ T'.dTot 0 u ≤ ρc ∧
      ‖T'.node 1 u‖ ≤ ρc + ρn ∧ ‖T'.nodeRel 1 u‖ ≤ ρn ∧ ‖T'.xcDot u‖ ≤ SF ∧
      |deriv T'.pl.ψ u| ≤ 2 ∧ |inner ℝ (T'.pl.xi 1 u) (T'.nodeRel 1 u)| ≤ aF ∧
      |inner ℝ (T'.pl.xiN 0 u) (T'.node 1 u - T'.xc u) + T'.basePhaseOff u| ≤ φF ∧
      ‖T'.nodeRel 0 u‖ ≤ ρn ∧ ‖T'.xcDot u‖ ≤ VF) →
      ‖T'.xc t‖ ≤ ρc / 2 ∧ T'.dTot 0 t ≤ ρc / 2 ∧ ‖T'.node 1 t‖ ≤ (ρc + ρn) / 2 ∧
      ‖T'.nodeRel 1 t‖ ≤ ρn / 2 ∧ ‖T'.xcDot t‖ ≤ SF / 2 ∧ |deriv T'.pl.ψ t| ≤ 1 ∧
      |inner ℝ (T'.pl.xi 1 t) (T'.nodeRel 1 t)| ≤ aF / 2 ∧
      |inner ℝ (T'.pl.xiN 0 t) (T'.node 1 t - T'.xc t) + T'.basePhaseOff t| ≤ φF / 2 ∧
      ‖T'.nodeRel 0 t‖ ≤ ρn / 2 ∧ ‖T'.xcDot t‖ ≤ VF / 2) :
    ∃ ε > 0, ∀ u ∈ Icc 0 t₁, u < τ + ε → ‖T'.xc u‖ ≤ ρc ∧ T'.dTot 0 u ≤ ρc ∧
      ‖T'.node 1 u‖ ≤ ρc + ρn ∧ ‖T'.nodeRel 1 u‖ ≤ ρn ∧ ‖T'.xcDot u‖ ≤ SF ∧
      |deriv T'.pl.ψ u| ≤ 2 ∧ |inner ℝ (T'.pl.xi 1 u) (T'.nodeRel 1 u)| ≤ aF ∧
      |inner ℝ (T'.pl.xiN 0 u) (T'.node 1 u - T'.xc u) + T'.basePhaseOff u| ≤ φF ∧
      ‖T'.nodeRel 0 u‖ ≤ ρn ∧ ‖T'.xcDot u‖ ≤ VF := by
  set M := T₀.pl.manStart 1
  obtain ⟨-, -, -, -, -, ⟨htIn, -, -⟩, ⟨hman', -, hM⟩, -⟩ :=
    base_alongRun_ring_s_ba_1_aux_pins Kop hK χ₀ hχ η Cg b p T₀ Λ₁ hT₀ T' c t₁ hrun hB'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hψ, -, -, -, -, -, hkin, -⟩ := id hrun
  have hrunM := base_partialRun_restrict Kop hK χ₀ hχ η Cg b T₀ hT₀.baseOK T' c t₁ hrun hB' M
    ⟨hM, hMτ.trans hτ⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hstM, -, hkinM, -⟩ := id hrunM
  have hψ0 : ∀ u ∈ Icc 0 M, T'.pl.ψ u = 0 := fun u hu ↦
    (hag.1.1 u hu.2).symm.trans (hT₀.psi_zero u hu).1
  have hdψ : ∀ s ∈ Icc 0 M, deriv T'.pl.ψ s = 0 := fun s hs ↦ by
    rw [← (base_drive_ring_s_cyl_5_aux_psiDiff Cg b Kop hK χ₀ hχ η T₀ T' c _ _ hrunM hB' s
      hs).derivWithin (uniqueDiffOn_Icc hM s hs), derivWithin_congr hψ0 (hψ0 s hs),
      derivWithin_fun_const, Pi.zero_apply]
  have hFW := base_alongRun_ring_s_ba_2_aux_freeWindow b Cg η T' hB' _ hM hman'.ge hkinM hstM hdψ
    fun s hs x ↦ ((hag.1.2.1 0 le_rfl s ⟨by change T₀.pl.t 0 ≤ s; rw [hT₀.t_zero]; exact hs.1,
      hs.2⟩) x).2.2.symm.trans ((hT₀.inert s hs).2.1 x)
  have h0 : ∀ u ∈ Icc 0 M, ‖T'.xc u‖ ≤ ρc ∧ T'.dTot 0 u ≤ ρc ∧ ‖T'.node 1 u‖ ≤ ρc + ρn ∧
      ‖T'.nodeRel 1 u‖ ≤ ρn ∧ ‖T'.xcDot u‖ ≤ SF ∧ |deriv T'.pl.ψ u| ≤ 2 ∧
      |inner ℝ (T'.pl.xi 1 u) (T'.nodeRel 1 u)| ≤ aF ∧
      |inner ℝ (T'.pl.xiN 0 u) (T'.node 1 u - T'.xc u) + T'.basePhaseOff u| ≤ φF ∧
      ‖T'.nodeRel 0 u‖ ≤ ρn ∧ ‖T'.xcDot u‖ ≤ VF := fun u hu ↦ by
    obtain ⟨hx, hxd, hdT, hn1, hnR, hph, -⟩ := hFW u hu
    obtain ⟨-, hnR0⟩ := base_alongRun_ring_s_for_2_aux_fw_node0 η Cg b T' hB' _ hkinM hstM hdψ u hu
    simp only [hx, hxd, hdT, hn1, hnR, hph, hnR0, hdψ u hu, sub_self, inner_zero_right,
      add_zero, norm_zero, neg_zero, abs_zero]
    exact ⟨hρc.le, hρc.le, by positivity, hρn.le, hSF.le, zero_le_two, haF.le, hφF.le, hρn.le,
      hVF.le⟩
  have hxc : ContinuousOn T'.xc (Icc 0 t₁) := hreg.site.continuousOn
  have hn1 : ContinuousOn (T'.node 1) (Icc 0 t₁) := by
    simpa only [htIn] using (hreg.nodes 1 le_rfl).continuousOn
  have hr1 : ContinuousOn (T'.nodeRel 1) (Icc 0 t₁) := hn1.sub hxc
  have htIn0 : T'.pl.tIn 0 = 0 := hB'.t_zero
  have hr0 : ContinuousOn (T'.nodeRel 0) (Icc 0 t₁) :=
    (by simpa only [htIn0] using (hreg.nodes 0 (Nat.zero_le _)).continuousOn : ContinuousOn
      (T'.node 0) _).sub hxc
  have hxi : ContinuousOn (T'.pl.xi 1) (Icc 0 t₁) := by
    simpa only [htIn] using hreg.xi 1 le_rfl le_rfl
  have hdot : ContinuousOn T'.xcDot (Icc 0 t₁) := hkin.centre_cont
  have ht₁ : 0 < t₁ := hM.trans_le (hMτ.trans hτ)
  have hU := uniqueDiffOn_Icc ht₁
  have hψ' : ContinuousOn (fun u ↦ deriv T'.pl.ψ u) (Icc 0 t₁) :=
    (hψ.continuousOn_derivWithin hU (by simp)).congr fun u hu ↦
      ((base_drive_ring_s_cyl_5_aux_psiDiff Cg b Kop hK χ₀ hχ η T₀ T' c _ t₁ hrun hB' u
        hu).derivWithin (hU u hu)).symm
  have hdT : ContinuousOn (fun u ↦ T'.dTot 0 u) (Icc 0 t₁) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := MeasureTheory.volume)
      (a := (0 : ℝ)) (b := t₁) (f := fun u ↦ ‖T'.xcDot u‖)
      (by rw [uIcc_of_le ht₁.le]; exact hdot.norm.integrableOn_Icc)
    rw [uIcc_of_le ht₁.le] at h
    unfold TowerData.dTot
    exact h
  have hc0 : ContinuousOn T'.basePhaseOff (Icc 0 t₁) := fun u hu ↦
    ((base_stepFacts_ring_s_pot_4_aux_basePhaseOff T' t₁ hψ.continuousOn hdot).2 u
      hu).continuousWithinAt
  have hxiN : ContinuousOn (fun u ↦ Layer.frameE2 (T'.pl.ψ u)) (Icc 0 t₁) :=
    (by unfold Layer.frameE2; fun_prop : Continuous fun a : ℝ ↦ Layer.frameE2 a).comp_continuousOn
      hψ.continuousOn
  have hph : ContinuousOn (fun u ↦ |inner ℝ (T'.pl.xiN 0 u) (T'.node 1 u - T'.xc u) +
      T'.basePhaseOff u|) (Icc 0 t₁) := ((hxiN.inner (hn1.sub hxc)).add hc0).abs
  have hin : ContinuousOn (fun u ↦ |inner ℝ (T'.pl.xi 1 u) (T'.nodeRel 1 u)|) (Icc 0 t₁) :=
    (hxi.inner hr1).abs
  have hpers : ∀ t ∈ Icc 0 t₁, ‖T'.xc t‖ ≤ ρc / 2 ∧ T'.dTot 0 t ≤ ρc / 2 ∧
      ‖T'.node 1 t‖ ≤ (ρc + ρn) / 2 ∧ ‖T'.nodeRel 1 t‖ ≤ ρn / 2 ∧ ‖T'.xcDot t‖ ≤ SF / 2 ∧
      |deriv T'.pl.ψ t| ≤ 1 ∧ |inner ℝ (T'.pl.xi 1 t) (T'.nodeRel 1 t)| ≤ aF / 2 ∧
      |inner ℝ (T'.pl.xiN 0 t) (T'.node 1 t - T'.xc t) + T'.basePhaseOff t| ≤ φF / 2 ∧
      ‖T'.nodeRel 0 t‖ ≤ ρn / 2 ∧ ‖T'.xcDot t‖ ≤ VF / 2 → ∀ᶠ s in 𝓝[Icc 0 t₁] t,
      ‖T'.xc s‖ ≤ ρc ∧ T'.dTot 0 s ≤ ρc ∧ ‖T'.node 1 s‖ ≤ ρc + ρn ∧ ‖T'.nodeRel 1 s‖ ≤ ρn ∧
      ‖T'.xcDot s‖ ≤ SF ∧ |deriv T'.pl.ψ s| ≤ 2 ∧ |inner ℝ (T'.pl.xi 1 s) (T'.nodeRel 1 s)| ≤ aF ∧
      |inner ℝ (T'.pl.xiN 0 s) (T'.node 1 s - T'.xc s) + T'.basePhaseOff s| ≤ φF ∧
      ‖T'.nodeRel 0 s‖ ≤ ρn ∧ ‖T'.xcDot s‖ ≤ VF := by
    rintro t ht ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    have hl : ∀ {f : ℝ → ℝ} (B : ℝ), ContinuousOn f (Icc 0 t₁) → f t < B →
        ∀ᶠ s in 𝓝[Icc 0 t₁] t, f s ≤ B := fun _ hf h ↦
      ((hf t ht).eventually_lt_const h).mono fun _ ↦ le_of_lt
    filter_upwards [hl ρc hxc.norm (by linarith), hl ρc hdT (by linarith),
      hl (ρc + ρn) hn1.norm (by linarith), hl ρn hr1.norm (by linarith),
      hl SF hdot.norm (by linarith), hl 2 hψ'.abs (by linarith), hl aF hin (by linarith),
      hl φF hph (by linarith), hl ρn hr0.norm (by linarith),
      hl VF hdot.norm (by linarith)] with s q1 q2 q3 q4 q5 q6 q7 q8 q9 q10
    exact ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩
  have hind : ∀ u ∈ Icc 0 τ, ‖T'.xc u‖ ≤ ρc ∧ T'.dTot 0 u ≤ ρc ∧ ‖T'.node 1 u‖ ≤ ρc + ρn ∧
      ‖T'.nodeRel 1 u‖ ≤ ρn ∧ ‖T'.xcDot u‖ ≤ SF ∧ |deriv T'.pl.ψ u| ≤ 2 ∧
      |inner ℝ (T'.pl.xi 1 u) (T'.nodeRel 1 u)| ≤ aF ∧
      |inner ℝ (T'.pl.xiN 0 u) (T'.node 1 u - T'.xc u) + T'.basePhaseOff u| ≤ φF ∧
      ‖T'.nodeRel 0 u‖ ≤ ρn ∧ ‖T'.xcDot u‖ ≤ VF := by
    refine theoremH_bootstrap_aux_induction 0 τ _ (fun t ht hprev ↦ ?_) fun t ht hcur ↦ ?_
    · rcases le_or_gt t M with htM | htM
      · exact h0 t ⟨ht.1, htM⟩
      have : (𝓝[Ico 0 t] t).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico (hM.trans htM).ne]
        exact ⟨ht.1, le_rfl⟩
      have hl : ∀ {f : ℝ → ℝ} {B : ℝ}, ContinuousOn f (Icc 0 t₁) → (∀ s ∈ Ico 0 t, f s ≤ B) →
          f t ≤ B := fun hf h ↦ le_of_tendsto ((hf t ⟨ht.1, ht.2.trans hτ⟩).mono (s := Ico 0 t)
            fun s hs ↦ ⟨hs.1, hs.2.le.trans (ht.2.trans hτ)⟩) (eventually_nhdsWithin_of_forall h)
      exact ⟨hl hxc.norm fun s hs ↦ (hprev s hs).1, hl hdT fun s hs ↦ (hprev s hs).2.1,
        hl hn1.norm fun s hs ↦ (hprev s hs).2.2.1, hl hr1.norm fun s hs ↦ (hprev s hs).2.2.2.1,
        hl hdot.norm fun s hs ↦ (hprev s hs).2.2.2.2.1,
        hl hψ'.abs fun s hs ↦ (hprev s hs).2.2.2.2.2.1,
        hl hin fun s hs ↦ (hprev s hs).2.2.2.2.2.2.1,
        hl hph fun s hs ↦ (hprev s hs).2.2.2.2.2.2.2.1,
        hl hr0.norm fun s hs ↦ (hprev s hs).2.2.2.2.2.2.2.2.1,
        hl hdot.norm fun s hs ↦ (hprev s hs).2.2.2.2.2.2.2.2.2⟩
    · rcases lt_or_ge t M with htM | htM
      · exact ⟨M - t, sub_pos.2 htM, fun s hs _ ↦ h0 s ⟨ht.1.trans hs.1, by linarith [hs.2]⟩⟩
      obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1
        (hpers t ⟨ht.1, ht.2.le.trans hτ⟩ (himp t ⟨htM, ht.2.le⟩ hcur))
      refine ⟨ε, hε, fun s hs hsτ ↦ hsub ⟨?_, ht.1.trans hs.1, hsτ.trans hτ⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2]
  have hτ0 : 0 ≤ τ := hM.le.trans hMτ
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1
    (hpers τ ⟨hτ0, hτ⟩ (himp τ ⟨hMτ, le_rfl⟩ hind))
  refine ⟨ε, hε, fun u hu hlt ↦ (le_or_gt u τ).elim (fun h ↦ hind u ⟨hu.1, h⟩) fun h ↦
    hsub ⟨?_, hu⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 h)]; linarith

/-- Readouts along a base run from the confinement bounds on `[0, τ]`: the run facts at radius
`ρ`, continuity of `ẋ_c` and of `μ`, a `C¹` buoyancy, and the stretching, buoyancy and
gradient-error bounds `μ₁`, `κ₁` and `E`. -/
private theorem base_readouts_of_bounds {g : RingGeom} {Pr : Profiles} (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (hη : ReducedSystem.SteerCutoff η) (Cg : ℝ → ℝ) (b : RingBaseParams g) (p : Tower.BaseParams)
    (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁)
    (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (τ : ℝ)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev τ)
    (hB' : T'.BaseOKRing Cg b) (hτ : 0 < τ) (ρ ρc ρn SF aF φF VF ΩB μ1 κ1 E : ℝ)
    (hρℓ : ρ ≤ b.ell0 / 4) (hρc : 0 ≤ ρc) (hρn : 0 ≤ ρn) (hρcn : ρc + ρn ≤ ρ)
    (hρcr : ρc ≤ g.r₀ / 2) (hφF : 0 ≤ φF) (haF : aF ≤ T₀.pl.N 1 ^ (1 - T₀.betaL 1) * ρ)
    (hVF : VF ≤ ρ * (g.r₀ / 2)) (hVFτ : VF * τ ≤ ρ) (hΩB : b.kapC * p.A0 * τ ≤ ΩB)
    (hreads : μ1 ≤ ρ ∧ κ1 ≤ ρ ∧ p.N0 * φF ≤ ρ)
    (hμ1 : μ1 = 2 * (2 * ((g.r₀ + ρc) / (g.r₀ / 4)) * ρn + 8 / 7 * ΩB * (p.N0 * φF / p.N0)) / g.r₀)
    (hκ1 : κ1 = p.A0 / p.N0 * (p.N0 * φF) / b.Gbar0 * (1 + 5.1 * ((ρc + ρn) / g.r₀)) +
      5.1 * ((ρc + ρn) / g.r₀))
    (hE : E = 2 * ρ * (4 / g.r₀) +
      ΩB * (2 * ρ / g.r₀ + (p.N0 * φF) ^ 2 + 2 * (p.N0 * φF) / (p.N0 * g.r₀)))
    (hF : ∀ u ∈ Icc 0 τ, ‖T'.xc u‖ ≤ ρc ∧ T'.dTot 0 u ≤ ρc ∧ ‖T'.node 1 u‖ ≤ ρc + ρn ∧
      ‖T'.nodeRel 1 u‖ ≤ ρn ∧ ‖T'.xcDot u‖ ≤ SF ∧ |deriv T'.pl.ψ u| ≤ 2 ∧
      |inner ℝ (T'.pl.xi 1 u) (T'.nodeRel 1 u)| ≤ aF ∧
      |inner ℝ (T'.pl.xiN 0 u) (T'.node 1 u - T'.xc u) + T'.basePhaseOff u| ≤ φF ∧
      ‖T'.nodeRel 0 u‖ ≤ ρn ∧ ‖T'.xcDot u‖ ≤ VF) :
    (∀ s ∈ Icc 0 τ, T'.muBar s ≤ ρ ∧ ‖T'.xc s‖ ≤ ρ ∧ T'.dTot 0 s ≤ ρ ∧
      ‖T'.node 1 s‖ ≤ ρ ∧ ‖T'.nodeRel 1 s‖ ≤ ρ ∧
      |(T'.nbg 1 τ).mu s| ≤ ρ ∧ |(T'.nbg 1 τ).imu s| ≤ ρ * τ ∧
      |(T'.nbg 1 τ).kappaC s / b.kapC - 1| ≤ ρ ∧
      |T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 s) (T'.node 1 s - T'.xc s) + T'.basePhaseOff s)| ≤
        ρ ∧
      |inner ℝ (T'.pl.xi 1 s) (T'.nodeRel 1 s)| ≤ T'.pl.N 1 ^ (1 - T'.betaL 1) * ρ) ∧
    (∀ s ∈ Icc 0 τ, ‖T'.node 0 s‖ ≤ ρ ∧ |T'.basePhaseOff s| ≤ ρ) ∧
    ContinuousOn T'.xcDot (Icc 0 τ) ∧ ContinuousOn (T'.nbg 1 τ).mu (Icc 0 τ) ∧
    ContDiffOn ℝ 1 (fun s ↦ (T'.nbg 1 τ).kappaC s) (Icc 0 τ) ∧
    (∀ t' ∈ Icc 0 τ, |(T'.nbg 1 τ).mu t'| ≤ μ1 ∧ |(T'.nbg 1 τ).imu t'| ≤ μ1 * τ) ∧
    (∀ t' ∈ Icc 0 τ, |(T'.nbg 1 τ).kappaC t' / b.kapC - 1| ≤ κ1) ∧
    ∀ s ∈ Icc 0 τ, ‖(T'.nbg 1 τ).D s - ((deriv T'.pl.ψ s) • Evolution.Jop +
      (T'.pl.Om0 s) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T'.pl.ψ s)))
        (perp (frameE2 (T'.pl.ψ s))))‖ ≤ E := by
  obtain ⟨-, hN1, ⟨hβ1, -⟩, -, ⟨hbase', hbp⟩, ⟨htIn, -, -⟩, ⟨hman', -, hmanpos⟩, -, -,
    ⟨-, -, -, hA0, -, hκ⟩⟩ :=
    base_alongRun_ring_s_ba_1_aux_pins Kop hK χ₀ hχ η Cg b p T₀ Λ₁ hT₀ T' c τ hrun hB'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hψsm, -, -, -, hst, -, hkin, -⟩ := id hrun
  have hr := g.r₀_pos
  have hR := g.R₀_pos
  have hN0 := T'.pl.base.N0_pos
  have hρ : 0 ≤ ρ := by linarith
  have h4ρ : 4 * ρ ≤ g.R₀ := by linarith [b.ell0_le]
  have hψd := base_drive_ring_s_cyl_5_aux_psiDiff Cg b Kop hK χ₀ hχ η T₀ T' c _ τ hrun hB'
  have hxc : ∀ u ∈ Icc 0 τ, ‖T'.xc u‖ ≤ ρc := fun u hu ↦ (hF u hu).1
  have hn1 : ∀ u ∈ Icc 0 τ, ‖T'.node 1 u‖ ≤ ρc + ρn := fun u hu ↦ (hF u hu).2.2.1
  have hnR : ∀ u ∈ Icc 0 τ, ‖T'.nodeRel 1 u‖ ≤ ρn := fun u hu ↦ (hF u hu).2.2.2.1
  have hψ2 : ∀ u ∈ Icc 0 τ, |deriv T'.pl.ψ u| ≤ 2 := fun u hu ↦ (hF u hu).2.2.2.2.2.1
  have hV : ∀ u ∈ Icc 0 τ, ‖T'.xcDot u‖ ≤ VF := fun u hu ↦ (hF u hu).2.2.2.2.2.2.2.2.2
  have hφ : ∀ s ∈ Icc 0 τ, |T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 s) (T'.node 1 s - T'.xc s) +
      T'.basePhaseOff s)| ≤ T'.pl.base.N0 * φF := fun s hs ↦ by
    rw [abs_mul, abs_of_pos hN0]; exact mul_le_mul_of_nonneg_left (hF s hs).2.2.2.2.2.2.2.1 hN0.le
  have hΩB0 : 0 ≤ ΩB := le_trans (by positivity) hΩB
  have hOm : ∀ s ∈ Icc 0 τ, |T'.pl.Om0 s| ≤ ΩB := fun s hs ↦ by
    refine (base_alongRun_ring_s_unq_3_aux_Om0_bound T' (T'.pl.manStart 1) s
      (by rw [hman']; exact hmanpos.le) hs.1 (by rw [hbase', hbp]; positivity)
      (fun t' ht' ↦ hB'.free_window t' (by rwa [hB'.manStart1] at ht'))
      (hψsm.continuousOn.mono (Icc_subset_Icc_right hs.2))).trans ?_
    rw [hbase', hbp]
    exact (mul_le_mul_of_nonneg_left (max_le hτ.le (by linarith [hs.2, hman' ▸ hmanpos]))
      (by positivity)).trans hΩB
  obtain ⟨hrd, hmuC, hκC1⟩ := base_alongRun_ring_s_nr_2_aux_node1reads η hη Cg b T' hB' τ hτ hkin
    hst 2 ΩB ρc ρn (ρc + ρn) (T'.pl.base.N0 * φF) (by norm_num) hΩB0 hρc hρn (hρcn.trans hρℓ)
    (by linarith [b.ell0_le]) hψd hψ2 hOm hxc hn1 hnR hφ
    (base_alongRun_ring_s_nr_2_aux_GamC1 Cg b T' hB' τ hτ hkin (hψsm.of_le (by norm_num)) _
      (hρcn.trans hρℓ) hn1)
  have hμ : ∀ t' ∈ Icc 0 τ, |(T'.nbg 1 τ).mu t'| ≤ μ1 ∧ |(T'.nbg 1 τ).imu t'| ≤ μ1 * τ :=
    fun t' ht' ↦ by
    obtain ⟨h1, h2, -, -⟩ := hrd t' ht'
    rw [hbase', hbp, ← hμ1] at h1 h2
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left ht'.2 ((abs_nonneg _).trans h1))⟩
  have hκ' : ∀ t' ∈ Icc 0 τ, |(T'.nbg 1 τ).kappaC t' / b.kapC - 1| ≤ κ1 := fun t' ht' ↦ by
    have h := (hrd t' ht').2.2.1; rwa [hbase', hbp, ← hκ1] at h
  have hD := fun s (hs : s ∈ Icc 0 τ) ↦ norm_nbg_D_sub_le Cg b η T' τ hst hB' s hs
    (by rw [htIn]; exact hs.1) ρ ((hxc s hs).trans (by linarith))
    ((hn1 s hs).trans hρcn) h4ρ hρℓ
  obtain ⟨-, hE'⟩ := base_alongRun_ring_s_unq_3_aux_epsDΩ b T' τ 2 ρ (T'.pl.base.N0 * φF) ΩB
    T'.basePhaseOff _ (by norm_num) hρ h4ρ (by positivity) hΩB0 hD hψ2
    (fun s hs ↦ (hnR s hs).trans (by linarith)) (fun s hs ↦ (hxc s hs).trans (by linarith))
    (fun s hs ↦ (hn1 s hs).trans hρcn) hOm hφ
  rw [hbase', hbp, ← hE] at hE'
  have hrc : ∀ s ∈ Icc 0 τ, g.r₀ / 2 ≤ T'.rc s := fun s hs ↦ by
    have := (abs_le.mp ((Layer.time_rates_force_corr_ring_s_cyl_1_aux_abs1 _).trans
      ((hxc s hs).trans hρcr))).1
    change g.r₀ / 2 ≤ g.r₀ + T'.xc s 1; linarith
  have hφ0 : ∀ s ∈ Icc 0 τ, |T'.basePhaseOff s| ≤ VF * s := by
    obtain ⟨h0, hd⟩ := base_stepFacts_ring_s_pot_4_aux_basePhaseOff T' τ hψsm.continuousOn
      hkin.centre_cont
    refine base_alongRun_ring_s_tr_5_aux_lin_bound _ _ τ VF hd (fun u hu ↦ ?_) h0
    have h1 : ‖T'.pl.xiN 0 u‖ = 1 :=
      BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
    exact (abs_real_inner_le_norm _ _).trans (by rw [h1, one_mul]; exact hV u hu)
  refine ⟨fun s hs ↦ ⟨?_, (hxc s hs).trans (by linarith), (hF s hs).2.1.trans (by linarith),
    (hn1 s hs).trans hρcn, (hnR s hs).trans (by linarith), (hμ s hs).1.trans hreads.1,
    (hμ s hs).2.trans (mul_le_mul_of_nonneg_right hreads.1 hτ.le), (hκ' s hs).trans hreads.2.1,
    (hφ s hs).trans (by rw [hbase', hbp]; exact hreads.2.2),
    (hF s hs).2.2.2.2.2.2.1.trans (by rw [hN1, hβ1]; exact haF)⟩, fun s hs ↦ ⟨?_,
    (hφ0 s hs).trans ((mul_le_mul_of_nonneg_left hs.2 ((norm_nonneg _).trans (hV s hs))).trans
      hVFτ)⟩, hkin.centre_cont, hmuC, hκC1, hμ, hκ', hE'⟩
  · unfold TowerData.muBar
    rw [div_le_iff₀ (by linarith [hrc s hs])]
    exact (hV s hs).trans (hVF.trans (mul_le_mul_of_nonneg_left (hrc s hs) hρ))
  · have e : T'.node 0 s = T'.xc s + T'.nodeRel 0 s := by unfold TowerData.nodeRel; abel
    rw [e]; exact (norm_add_le _ _).trans (by linarith [hxc s hs, (hF s hs).2.2.2.2.2.2.2.2.1])

set_option maxHeartbeats 1000000 in
-- 456967 heartbeats: 26 `linarith`, 19 `positivity`, 8 `gcongr`; 401-line proof, 330-line statement
/-- Facts along every base run: for a base prefix with the cell conditions, `BaseAlongRun` holds
with all three confinement radii equal to `N₁^(-2+2β₁) P₁`. -/
theorem base_alongRun_ring (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (hη : ReducedSystem.SteerCutoff η)
    (Cg Cε : ℝ → ℝ)
    (Cd : ℝ → ℝ) (b : RingBaseParams g) (hW : LandingWindowsW) (p : Tower.BaseParams)
    (T₀ : TowerData g b.kapC Pr)
    (Λ₁ : ℝ) (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁)
    (Nrow NStar : ℝ → ℝ)
    (hrows : (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b).rows Cg Cε Nrow NStar)
    (hNrow : Nrow (1 / 80) ≤ T₀.pl.N 1)
    (hthrNvl : NvlNthrRingOf g Kop hK Pr (1 / 80) (Cg (1 / 80)) χ₀ hχ ≤ T₀.pl.N 1)
    (hNA : (p.N0 + p.A0 + Real.sqrt (b.kapC * p.A0) + b.Gbar0 + g.r₀ + g.r₀⁻¹ + b.ell0⁻¹) ^ 2 ≤
      Real.log (T₀.pl.N 1))
    (hcore : T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cd 1 ≤ min (b.ell0 / 4) (g.R₀ / 2))
    (hthin : T₀.pl.N 1 ^ (-1 + 2 * T₀.betaL 1) * T₀.gaugeL Cd 1 ≤ 1)
    (hSLd : T₀.gaugeL Cd 1 ≤ T₀.pl.N 1 ^ (T₀.betaL 1 / 4))
    (hLΛ : 80 * (p.firstFreeLength - 1) ≤ Real.log (T₀.pl.N 1))
    (Cv : ℝ → ℝ) (hCgCv : ∀ β : ℝ, Cg β ≤ Cv β) (hCvCd : ∀ β : ℝ, Cv β ≤ Cd β) (thrL : ℝ)
    (hthrL : thrL ≤ T₀.pl.N 1)
    (hLnode0 : ∀ (T' : TowerData g b.kapC Pr) (s : ℝ), 0 ≤ s → thrL ≤ T'.pl.N 1 →
      s ≤ Real.log (T'.pl.N 1) →
      T'.gaugeL Cd 1 ≤ T'.pl.N 1 ^ ((T'.pl.P 1).β / 4) → T'.BaseOKRing Cd b →
      T'.SteerAlongRun η s → T'.NodeKinematics 0 s →
      (∀ u ∈ Icc 0 s, HasDerivWithinAt T'.pl.ψ (deriv T'.pl.ψ u) (Icc 0 s) u ∧
        |deriv T'.pl.ψ u| ≤ 1) →
      (∀ u ∈ Icc 0 s, |T'.pl.Om0 u| ≤ 3.3 * Real.sqrt (b.kapC * T'.pl.base.A0)) →
      IntervalIntegrable (fun u ↦ ‖T'.xcDot u‖) MeasureTheory.volume 0 s →
      T'.pl.base.N0 ^ 2 ≤ T'.pl.N 1 →
      (∀ j, 1 ≤ j → j ≤ 0 → T'.pl.N j ^ 2 ≤ T'.pl.N (j + 1)) →
      (∀ u ∈ Icc 0 s, ‖T'.xcDot u‖ ≤ 16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cv 1 ^ 2) →
      (∀ u ∈ Icc (T'.pl.tIn 1) s, ‖T'.nodeRel 1 u‖ ≤
        T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cd 1) →
      T'.Lnode0 Cd 0 s)
    (Kψ : ℝ)
    (hdpsi : ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
        (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁ →
      T'.BaseOKRing Cg b → T'.RunRegular 0 t₁ → t₁ ≤ T'.pl.manStart 1 + 4 / T'.pl.varpiS 0 →
      Evolution.RunsAgreeUpTo T₀ T' 0 (min t₁ (T₀.pl.manStart 1)) →
      ∀ (μbar κbar εD : ℝ), (∀ t' ∈ Icc 0 t₁, |(T'.nbg 1 t₁).mu t'| ≤ μbar ∧
        |(T'.nbg 1 t₁).imu t'| ≤ μbar * t₁) →
      (∀ t' ∈ Icc 0 t₁, |(T'.nbg 1 t₁).kappaC t' / b.kapC - 1| ≤ κbar) →
      ContDiffOn ℝ 1 (fun s ↦ (T'.nbg 1 t₁).kappaC s) (Icc 0 t₁) →
      (∀ s ∈ Icc 0 t₁,
        ‖(T'.nbg 1 t₁).D s - ((deriv T'.pl.ψ s) • Evolution.Jop +
          (T'.pl.Om0 s) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T'.pl.ψ s)))
            (perp (frameE2 (T'.pl.ψ s))))‖ ≤ εD) →
      ∀ (Bξ εL : ℝ), 1 ≤ Bξ → 0 ≤ εL → εL ≤ 1 / 2 →
      (∀ s ∈ Icc 0 t₁, ‖T'.pl.xiN 1 s‖ ≤ Bξ) →
      (∀ s ∈ Icc 0 t₁, |inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) - 1| ≤ εL) →
      ∀ (κδ' : ℝ), 0 ≤ κδ' → κδ' ≤ 1 →
      (∀ s ∈ Icc 0 t₁, ∃ cG : ℝ, |cG - 1| ≤ κδ' ∧ (T'.nbg 1 t₁).G s =
        (cG * (T'.pl.base.Theta0 * T'.pl.base.N0)) • T'.pl.xiN 0 s) →
      (0 ≤ μbar ∧ 0 ≤ κbar ∧ 0 ≤ εD ∧ 4 * (μbar * t₁ + κbar) + 4 * εL + 4 * κδ' ≤ 0.0008 ∧
        24 * μbar * t₁ + 8 * Bξ * (1 + 2 * Bξ) * εD / Real.sqrt (b.kapC * T'.pl.base.A0) ≤ 0.0002 ∧
        εD * t₁ * 8 ≤ T'.pl.psi0 1 * 1e-3) →
      ∀ u ∈ Icc 0 t₁, |deriv T'.pl.ψ u| ≤ Kψ)
    (Kc : Layer.S4Const) (KX : ℝ)
    (hKX : ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
        (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁ →
      T'.BaseOKRing Cg b → c.D ≤ rbD2 → T'.RunRegular 0 t₁ →
      t₁ ≤ T'.pl.manStart 1 + 4 / T'.pl.varpiS 0 →
      Evolution.RunsAgreeUpTo T₀ T' 0 (min t₁ (T₀.pl.manStart 1)) →
      ∀ (ρ : ℝ), (0 ≤ ρ ∧ 4 * ρ ≤ g.R₀) → (4 * ρ ≤ b.ell0) →
      (∀ u ∈ Icc 0 t₁, ‖T'.xc u‖ ≤ ρ ∧ T'.dTot 0 u ≤ ρ ∧ ‖T'.node 1 u‖ ≤ ρ ∧ ‖T'.nodeRel 1 u‖ ≤ ρ ∧
        |inner ℝ (T'.pl.xi 1 u) (T'.nodeRel 1 u)| ≤ T'.pl.N 1 ^ (1 - T'.betaL 1) * ρ) →
      (∀ s ∈ Ioc 0 t₁, (∀ u ∈ Icc 0 s, |(T'.nbg 1 s).mu u| ≤ 1 ∧ |(T'.nbg 1 s).imu u| ≤ 1 * s) ∧
        ContinuousOn (T'.nbg 1 s).mu (Icc 0 s)) →
      (∀ s ∈ Icc 0 t₁, (DifferentiableAt ℝ T'.pl.ψ s ∧ |deriv T'.pl.ψ s| ≤ 1) ∧
        |T'.pl.Om0 s| ≤ 33 / 10 * Real.sqrt (b.kapC * T'.pl.base.A0) ∧
        ((2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN 1 s‖ ∧ ‖T'.pl.xiN 1 s‖ ≤ 8 / T'.pl.psi0 1)) →
      ∀ s ∈ Ioc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
            T'.IsKinOnRing 1 s R → ∀ u ∈ Icc 0 s, ‖R.Xt u‖ ≤ KX)
    (hTera : T₀.pl.manStart 1 + 4 / T₀.pl.varpiS 0 ≤ Kc.Tera)
    (hKcP : Kc.P = T₀.gaugeL Cg 1)
    (hellCX : (T₀.pl.P 1).gammaStar * (T₀.pl.P 1).ell ≤
            Layer.ell0Ring g (T₀.pl.P 1).gammaStar Kc.CX)
    (hgauge : ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
            (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁ → T'.BaseOKRing Cg b →
      ∀ s ∈ Icc 0 t₁, Layer.GaugeHyp b.kapC (T'.pl.P 1) (T'.nbg 1 s).toBackground Kc (T'.pl.N 0)
            (Cg (T'.pl.P 1).β))
    (hH1 : ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
            (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁ →
      T'.BaseOKRing Cg b → T'.RunRegular 0 t₁ →
      (T'.pl.P 1).gammaStar * (T'.pl.P 1).ell ≤ Layer.ell0Ring g (T'.pl.P 1).gammaStar Kc.CX →
      t₁ ≤ T'.pl.manStart 1 + 4 / T'.pl.varpiS 0 →
      Evolution.RunsAgreeUpTo T₀ T' 0 (min t₁ (T₀.pl.manStart 1)) →
      ∀ (ρ' : ℝ), 0 ≤ ρ' → 4 * ρ' ≤ g.R₀ →
      (∀ u ∈ Icc 0 t₁, ‖T'.xc u‖ ≤ ρ' ∧ T'.dTot 0 u ≤ ρ' ∧ ‖T'.node 1 u‖ ≤ ρ' ∧
            ‖T'.nodeRel 1 u‖ ≤ ρ' ∧
        |inner ℝ (T'.pl.xi 1 u) (T'.nodeRel 1 u)| ≤ T'.pl.N 1 ^ (1 - T'.betaL 1) * ρ') →
      Tower.BaseDrive T₀.pl T'.pl t₁ →
            (∀ u ∈ Icc 0 t₁, T'.pl.manStart 1 ≤ u → T'.pl.childC 0 u ≤ 5.5) →
      (∀ u ∈ Icc 0 t₁, |inner ℝ (perp (T'.pl.xiN 1 u)) (T'.pl.xiN 0 u) - 1| ≤ 1e-4) →
      ∀ (εD : ℝ), 0 ≤ εD →
      (∀ s ∈ Icc 0 t₁,
        ‖(T'.nbg 1 t₁).D s - ((deriv T'.pl.ψ s) • Evolution.Jop +
          (T'.pl.Om0 s) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T'.pl.ψ s)))
            (perp (frameE2 (T'.pl.ψ s))))‖ ≤ εD) →
      εD * t₁ * (1 + Real.sqrt (b.kapC * T'.pl.base.A0) * t₁) ≤ T'.pl.psi0 1 ^ 2 * 1e-6 →
      (∀ u ∈ Icc (T'.pl.manStart 1) t₁, 0 ≤ T'.pl.ψ u ∧ T'.pl.ψ u ≤ 1.35 * T'.pl.psi0 1) →
      (∀ s ∈ Ioc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
            T'.IsKinOnRing 1 s R → ∀ u ∈ Icc 0 s, ‖R.Xt u‖ ≤ KX) →
      ∀ (dR : ReducedSystem.Dressing), dR.IsC1 → dR.InRealizedBigBox →
      (T'.pl.manStart 1 ≤ t₁ → ReducedSystem.SolvesDressedRs (T'.pl.psi0 1) dR (fun s ↦
            T'.pl.ψ (T'.pl.ofSlow 0 s) / T'.pl.psi0 1)
        (T'.pl.zOf 0) 0 (T'.pl.slow 0 t₁)) →
      (∀ sv : ℝ, 0 < sv →
            (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
              (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
            overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
            T'.pl.ofSlow 0 sv ≤ t₁ → 1 ≤ sv) →
      (∀ u ∈ Icc (T'.pl.manStart 1) t₁,
            (∃ s' ∈ Icc 0 (T'.pl.slow 0 u),
              overTilt (T'.pl.psi0 1) (flatControl s') (T'.pl.childC 0 (T'.pl.ofSlow 0 s')) = 1) →
        T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ≤ T'.pl.childC 0 u) →
      c.D ≤ rbD2 →
      (∀ sv : ℝ, 0 < sv →
            (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
              (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
            overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
            T'.pl.slow 0 t₁ ≤ sv + c.D) →
      ∀ (μbar : ℝ), 0 ≤ μbar → μbar * t₁ ≤ 1e-4 →
            (∀ s ∈ Icc 0 t₁, ∀ u ∈ Icc 0 s, |(T'.nbg 1 s).mu u| ≤ μbar) →
      (∀ s ∈ Icc 0 t₁, (T'.nbg 1 s).sigma b.kapC = Real.sqrt (b.kapC * T'.pl.base.A0)) →
      T'.pl.varpiS 0 = T'.pl.psi0 1 * Real.sqrt (b.kapC * T'.pl.base.A0) → T'.pl.levelScale 0 = 1 →
      (∀ u ∈ Icc 0 t₁, 0 ≤ T'.pl.growth 1 u ∧ T'.pl.growth 1 u * (T'.pl.P 1).thetaSeed ≤
            32 * (T'.pl.P 1).thetaPark) →
      (∀ s ∈ Icc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
            T'.IsKinOnRing 1 s R →
      (∀ u ∈ Icc 0 s, ∀ x : R2, T'.pl.uL 1 u x =
            Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) →
        ∀ u ∈ Icc 0 s, 0 < R.growth u) →
      ∀ s ∈ Ioc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
            T'.IsKinOnRing 1 s R →
        Layer.FirstOrderHypRing R (T'.pl.N 1) →
      (∀ u ∈ Icc 0 s, ∀ x : R2, T'.pl.uL 1 u x =
            Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) →
        ∀ s' ∈ Icc 0 s, ∀ u ∈ Icc 0 s, s' ≤ u → ‖R.Rhat u s'‖ * R.growth s' ≤ Kc.CR' * R.growth u)
    (hphase : ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
            (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁ →
      T'.BaseOKRing Cg b → T'.RunRegular 0 t₁ →
      (T'.pl.P 1).gammaStar * (T'.pl.P 1).ell ≤ Layer.ell0Ring g (T'.pl.P 1).gammaStar Kc.CX →
      t₁ ≤ T'.pl.manStart 1 + 4 / T'.pl.varpiS 0 →
      Evolution.RunsAgreeUpTo T₀ T' 0 (min t₁ (T₀.pl.manStart 1)) →
      ∀ (ρ' : ℝ), 0 ≤ ρ' → 4 * ρ' ≤ g.R₀ →
      (∀ u ∈ Icc 0 t₁, ‖T'.xc u‖ ≤ ρ' ∧ T'.dTot 0 u ≤ ρ' ∧ ‖T'.node 1 u‖ ≤ ρ' ∧
            ‖T'.nodeRel 1 u‖ ≤ ρ' ∧
        |inner ℝ (T'.pl.xi 1 u) (T'.nodeRel 1 u)| ≤ T'.pl.N 1 ^ (1 - T'.betaL 1) * ρ') →
      Tower.BaseDrive T₀.pl T'.pl t₁ →
            (∀ u ∈ Icc 0 t₁, T'.pl.manStart 1 ≤ u → T'.pl.childC 0 u ≤ 5.5) →
      (∀ u ∈ Icc 0 t₁, |inner ℝ (perp (T'.pl.xiN 1 u)) (T'.pl.xiN 0 u) - 1| ≤ 1e-4) →
      ∀ (εD : ℝ), 0 ≤ εD →
      (∀ s ∈ Icc 0 t₁,
        ‖(T'.nbg 1 t₁).D s - ((deriv T'.pl.ψ s) • Evolution.Jop +
          (T'.pl.Om0 s) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T'.pl.ψ s)))
            (perp (frameE2 (T'.pl.ψ s))))‖ ≤ εD) →
      εD * t₁ * (1 + Real.sqrt (b.kapC * T'.pl.base.A0) * t₁) ≤ T'.pl.psi0 1 ^ 2 * 1e-6 →
      (∀ u ∈ Icc (T'.pl.manStart 1) t₁, 0 ≤ T'.pl.ψ u ∧ T'.pl.ψ u ≤ 1.35 * T'.pl.psi0 1) →
      (∀ s ∈ Ioc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
            T'.IsKinOnRing 1 s R → ∀ u ∈ Icc 0 s, ‖R.Xt u‖ ≤ KX) →
      ∀ (dR : ReducedSystem.Dressing), dR.IsC1 → dR.InRealizedBigBox →
      (T'.pl.manStart 1 ≤ t₁ → ReducedSystem.SolvesDressedRs (T'.pl.psi0 1) dR (fun s ↦
            T'.pl.ψ (T'.pl.ofSlow 0 s) / T'.pl.psi0 1)
        (T'.pl.zOf 0) 0 (T'.pl.slow 0 t₁)) →
      (∀ sv : ℝ, 0 < sv →
            (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
              (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
            overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
            T'.pl.ofSlow 0 sv ≤ t₁ → 1 ≤ sv) →
      (∀ u ∈ Icc (T'.pl.manStart 1) t₁,
            (∃ s' ∈ Icc 0 (T'.pl.slow 0 u),
              overTilt (T'.pl.psi0 1) (flatControl s') (T'.pl.childC 0 (T'.pl.ofSlow 0 s')) = 1) →
        T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ≤ T'.pl.childC 0 u) →
      c.D ≤ rbD2 →
      (∀ sv : ℝ, 0 < sv →
            (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
              (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
            overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
            T'.pl.slow 0 t₁ ≤ sv + c.D) →
      ∀ (μbar : ℝ), 0 ≤ μbar → μbar * t₁ ≤ 1e-4 →
            (∀ s ∈ Icc 0 t₁, ∀ u ∈ Icc 0 s, |(T'.nbg 1 s).mu u| ≤ μbar) →
      (∀ s ∈ Icc 0 t₁, (T'.nbg 1 s).sigma b.kapC = Real.sqrt (b.kapC * T'.pl.base.A0)) →
      T'.pl.varpiS 0 = T'.pl.psi0 1 * Real.sqrt (b.kapC * T'.pl.base.A0) → T'.pl.levelScale 0 = 1 →
      (∀ u ∈ Icc 0 t₁, 0 ≤ T'.pl.growth 1 u ∧ T'.pl.growth 1 u * (T'.pl.P 1).thetaSeed ≤
            32 * (T'.pl.P 1).thetaPark) →
      (∀ s ∈ Icc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
            T'.IsKinOnRing 1 s R →
      (∀ u ∈ Icc 0 s, ∀ x : R2, T'.pl.uL 1 u x =
            Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) →
        ∀ u ∈ Icc 0 s, 0 < R.growth u) →
      ∀ s ∈ Ioc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
            T'.IsKinOnRing 1 s R →
        Layer.FirstOrderHypRing R (T'.pl.N 1) →
      (∀ u ∈ Icc 0 s, ∀ x : R2, T'.pl.uL 1 u x =
            Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) →
        ∀ u ∈ Icc 0 s, Layer.PhaseRegimeRing g (R.X u) (T'.pl.P 1).M (T'.pl.P 1).gammaStar Kc.CX
            ((T'.pl.P 1).gammaStar * (T'.pl.P 1).ell))
    (hH2 : ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
            (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁ →
      T'.BaseOKRing Cg b → T'.RunRegular 0 t₁ →
      (T'.pl.P 1).gammaStar * (T'.pl.P 1).ell ≤ Layer.ell0Ring g (T'.pl.P 1).gammaStar Kc.CX →
      t₁ ≤ T'.pl.manStart 1 + 4 / T'.pl.varpiS 0 →
      Evolution.RunsAgreeUpTo T₀ T' 0 (min t₁ (T₀.pl.manStart 1)) →
      ∀ (ρ' : ℝ), 0 ≤ ρ' → 4 * ρ' ≤ g.R₀ →
      (∀ u ∈ Icc 0 t₁, ‖T'.xc u‖ ≤ ρ' ∧ T'.dTot 0 u ≤ ρ' ∧ ‖T'.node 1 u‖ ≤ ρ' ∧
            ‖T'.nodeRel 1 u‖ ≤ ρ' ∧
        |inner ℝ (T'.pl.xi 1 u) (T'.nodeRel 1 u)| ≤ T'.pl.N 1 ^ (1 - T'.betaL 1) * ρ') →
      Tower.BaseDrive T₀.pl T'.pl t₁ →
            (∀ u ∈ Icc 0 t₁, T'.pl.manStart 1 ≤ u → T'.pl.childC 0 u ≤ 5.5) →
      (∀ u ∈ Icc 0 t₁, |inner ℝ (perp (T'.pl.xiN 1 u)) (T'.pl.xiN 0 u) - 1| ≤ 1e-4) →
      ∀ (εD : ℝ), 0 ≤ εD →
      (∀ s ∈ Icc 0 t₁,
        ‖(T'.nbg 1 t₁).D s - ((deriv T'.pl.ψ s) • Evolution.Jop +
          (T'.pl.Om0 s) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T'.pl.ψ s)))
            (perp (frameE2 (T'.pl.ψ s))))‖ ≤ εD) →
      εD * t₁ * (1 + Real.sqrt (b.kapC * T'.pl.base.A0) * t₁) ≤ T'.pl.psi0 1 ^ 2 * 1e-6 →
      (∀ u ∈ Icc (T'.pl.manStart 1) t₁, 0 ≤ T'.pl.ψ u ∧ T'.pl.ψ u ≤ 1.35 * T'.pl.psi0 1) →
      (∀ s ∈ Ioc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
            T'.IsKinOnRing 1 s R → ∀ u ∈ Icc 0 s, ‖R.Xt u‖ ≤ KX) →
      ∀ (dR : ReducedSystem.Dressing), dR.IsC1 → dR.InRealizedBigBox →
      (T'.pl.manStart 1 ≤ t₁ → ReducedSystem.SolvesDressedRs (T'.pl.psi0 1) dR (fun s ↦
            T'.pl.ψ (T'.pl.ofSlow 0 s) / T'.pl.psi0 1)
        (T'.pl.zOf 0) 0 (T'.pl.slow 0 t₁)) →
      (∀ sv : ℝ, 0 < sv →
            (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
              (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
            overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
            T'.pl.ofSlow 0 sv ≤ t₁ → 1 ≤ sv) →
      (∀ u ∈ Icc (T'.pl.manStart 1) t₁,
            (∃ s' ∈ Icc 0 (T'.pl.slow 0 u),
              overTilt (T'.pl.psi0 1) (flatControl s') (T'.pl.childC 0 (T'.pl.ofSlow 0 s')) = 1) →
        T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ≤ T'.pl.childC 0 u) →
      c.D ≤ rbD2 →
      (∀ sv : ℝ, 0 < sv →
            (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
              (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
            overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
            T'.pl.slow 0 t₁ ≤ sv + c.D) →
      ∀ (μbar : ℝ), 0 ≤ μbar → μbar * t₁ ≤ 1e-4 →
            (∀ s ∈ Icc 0 t₁, ∀ u ∈ Icc 0 s, |(T'.nbg 1 s).mu u| ≤ μbar) →
      (∀ s ∈ Icc 0 t₁, (T'.nbg 1 s).sigma b.kapC = Real.sqrt (b.kapC * T'.pl.base.A0)) →
      T'.pl.varpiS 0 = T'.pl.psi0 1 * Real.sqrt (b.kapC * T'.pl.base.A0) → T'.pl.levelScale 0 = 1 →
      (∀ u ∈ Icc 0 t₁, 0 ≤ T'.pl.growth 1 u ∧ T'.pl.growth 1 u * (T'.pl.P 1).thetaSeed ≤
            32 * (T'.pl.P 1).thetaPark) →
      (∀ s ∈ Icc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
            T'.IsKinOnRing 1 s R →
      (∀ u ∈ Icc 0 s, ∀ x : R2, T'.pl.uL 1 u x =
            Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) →
        ∀ u ∈ Icc 0 s, 0 < R.growth u) →
      ∀ s ∈ Ioc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
            T'.IsKinOnRing 1 s R →
        Layer.FirstOrderHypRing R (T'.pl.N 1) →
      (∀ u ∈ Icc 0 s, ∀ x : R2, T'.pl.uL 1 u x =
            Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) →
        (∀ s' ∈ Icc 0 s, ∀ u ∈ Icc 0 s, ‖R.Phi u s'‖ ≤ (T'.pl.P 1).gammaStar) ∧
          (∀ u ∈ Icc 0 s, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN u‖ ∧
            ‖R.xiN u‖ ≤ 6.5 / (T'.pl.P 1).psi0))
    (hAmpWin : ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b T' c t₁
        (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cd 1)
            (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cd 1)
        (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cd 1)
            (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cd 1) →
      (∀ u ∈ Icc 0 t₁, 0 ≤ T'.pl.growth 1 u ∧ T'.pl.growth 1 u * (T'.pl.P 1).thetaSeed ≤
            32 * (T'.pl.P 1).thetaPark) ∧
        (∀ s ∈ Icc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
            T'.IsKinOnRing 1 s R →
        (∀ u ∈ Icc 0 s, ∀ x : R2, T'.pl.uL 1 u x =
            Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) →
          ∀ u ∈ Icc 0 s, 0 < R.growth u))
    (hsvc : ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b T' c t₁
        (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cd 1)
            (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cd 1)
        (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cd 1)
            (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cd 1) →
      ∀ sv : ℝ, 0 < sv →
            (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
              (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
        overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
            T'.pl.ofSlow 0 sv ≤ t₁ → 1 ≤ sv)
    (hw : ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
            (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁ → T'.BaseOKRing Cg b →
      Evolution.RunsAgreeUpTo T₀ T' 0 (T₀.pl.manStart 1) →
      0 ≤ T'.pl.levelScale 0 * T'.pl.whatD 1 (T'.pl.manStart 1) /
            T'.pl.growth 1 (T'.pl.manStart 1) ∧
      T'.pl.levelScale 0 * T'.pl.whatD 1 (T'.pl.manStart 1) /
            T'.pl.growth 1 (T'.pl.manStart 1) ≤ 3 / 2)
    (hCpost : ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b T' c t₁
        (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cd 1)
            (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cd 1)
        (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cd 1)
            (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cd 1) →
      ∀ u ∈ Icc (T'.pl.manStart 1) t₁,
        (∃ s' ∈ Icc 0 (T'.pl.slow 0 u),
            overTilt (T'.pl.psi0 1) (flatControl s') (T'.pl.childC 0 (T'.pl.ofSlow 0 s')) = 1) →
        T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ≤ T'.pl.childC 0 u)
    (hψL : (T₀.pl.psi0 1)⁻¹ ≤ Real.log (T₀.pl.N 1)) (hCg8 : 8 / (1 / 80) + 4 ≤ Cg (1 / 80))
    (hxiT1 : ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
            (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁ → T'.RunRegular 0 t₁ →
      ∀ u ∈ Icc 0 t₁, HasDerivWithinAt (T'.pl.xi 1)
        (-(ContinuousLinearMap.adjoint (fderiv ℝ (T'.Vlt 1 u) (T'.nodeRel 1 u))) (T'.pl.xi 1 u))
            (Icc 0 t₁) u)
    (hcensus : (max (CshRingOf g Kop hK Pr (1 / 80) (Cg (1 / 80)) χ₀ hχ) 0 * Real.log (T₀.pl.N 1) ^
            max (CshRingOf g Kop hK Pr (1 / 80) (Cg (1 / 80)) χ₀ hχ) 0 +
        max (NvlCRingOf g Kop hK Pr (1 / 80) (Cg (1 / 80)) χ₀ hχ) 0 * Real.log (T₀.pl.N 1) ^
            max (NvlCRingOf g Kop hK Pr (1 / 80) (Cg (1 / 80)) χ₀ hχ) 0 + 1) ^ 2 *
        T₀.gaugeL Cg 1 ^ 2 * (1 + (p.firstFreeLength + 4 / T₀.pl.psi0 1)) ^ 4 *
            (1 + 5 / T₀.pl.psi0 1) ^ 2 *
            Real.log (T₀.pl.N 1) ^ 2 ≤ T₀.gaugeL Cd 1 / 2)
    (hcensusV : (max (CshRingOf g Kop hK Pr (1 / 80) (Cg (1 / 80)) χ₀ hχ) 0 * Real.log (T₀.pl.N 1) ^
            max (CshRingOf g Kop hK Pr (1 / 80) (Cg (1 / 80)) χ₀ hχ) 0 +
        max (NvlCRingOf g Kop hK Pr (1 / 80) (Cg (1 / 80)) χ₀ hχ) 0 * Real.log (T₀.pl.N 1) ^
            max (NvlCRingOf g Kop hK Pr (1 / 80) (Cg (1 / 80)) χ₀ hχ) 0 + 1) *
        T₀.gaugeL Cg 1 * (1 + (p.firstFreeLength + 4 / T₀.pl.psi0 1)) ^ 2 *
            (1 + 5 / T₀.pl.psi0 1) * 4 ≤
            T₀.gaugeL Cv 1) :
    T₀.BaseAlongRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b
      (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cd 1)
            (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cd 1)
      (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cd 1) := by
  have hr := g.r₀_pos
  have hB₀ : T₀.BaseOKRing Cg b := hT₀.baseOK
  have hbp : T₀.pl.base = p := hT₀.base
  have hN1def : T₀.pl.N 1 = (T₀.pl.P 1).N := by
    unfold Tower.TowerData.N; rw [ite_eq_right one_ne_zero]
  have hN1pos : 0 < T₀.pl.N 1 := by rw [hN1def]; exact Real.exp_pos _
  have hβ01 : T₀.betaL 1 = 1 / 80 := hB₀.beta1
  have hβ01' : (T₀.pl.P 1).β = 1 / 80 := hB₀.beta1
  have hlogN1 : 1 ≤ Real.log (T₀.pl.N 1) := (one_le_pow₀ (by
    linarith [p.N0_pos, p.A0_ge, Real.sqrt_nonneg (b.kapC * p.A0), b.Gbar0_pos,
      inv_nonneg.2 hr.le, inv_nonneg.2 b.ell0_pos.le])).trans hNA
  have hlogP : 1 ≤ Real.log (T₀.pl.P 1).N := hN1def ▸ hlogN1
  have hGpos : ∀ C : ℝ → ℝ, 0 < T₀.gaugeL C 1 := fun C ↦ Real.rpow_pos_of_pos (by linarith) _
  set ρ : ℝ := T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cd 1 with hρdef
  have hρ0 : 0 < ρ := mul_pos (Real.rpow_pos_of_pos hN1pos _) (hGpos Cd)
  have hρℓ : ρ ≤ b.ell0 / 4 := hcore.trans (min_le_left _ _)
  have hρR : ρ ≤ g.R₀ / 2 := hcore.trans (min_le_right _ _)
  have h4ρR : 4 * ρ ≤ g.R₀ := by linarith [b.ell0_le, g.R₀_pos]
  have hκA : b.kapC * p.A0 = 1e5 := by have h := hB₀.normalisation; rwa [hbp] at h
  have hκpos : 0 < b.kapC := by
    have := b.Gbar0_pos; change 0 < kappa0 g b.Gbar0; unfold kappa0; positivity
  have hψ0 : T₀.pl.psi0 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    unfold Tower.TowerData.psi0 Layer.LayerParams.psi0; rw [hB₀.units1, hB₀.steer1, hbp, hκA]
  have hψ0T : 0 < T₀.pl.psi0 1 := by rw [hψ0]; positivity
  -- the constants of the confinement bounds and their numerical facts
  obtain ⟨T1, hT1def⟩ : ∃ T1 : ℝ, T1 = T₀.pl.manStart 1 + 4 / T₀.pl.varpiS 0 := ⟨_, rfl⟩
  have hT1eq : T1 = (p.firstFreeLength + 4 / T₀.pl.psi0 1) / Real.sqrt (b.kapC * p.A0) := by
    have : 0 < Real.sqrt (b.kapC * p.A0) := by rw [hκA]; positivity
    rw [hT1def, hT₀.manStart, show T₀.pl.varpiS 0 = T₀.pl.psi0 1 * Real.sqrt (b.kapC * p.A0) by
      unfold Tower.TowerData.varpiS; rw [chain_drive_man_budget_aux_Agrad0, hbp]]
    field_simp
  obtain ⟨ρc, hρcdef⟩ : ∃ ρc : ℝ, ρc = ρ * min g.r₀ 1 / 16 := ⟨_, rfl⟩
  obtain ⟨ρn, hρndef⟩ : ∃ ρn : ℝ, ρn = ρ * min g.r₀ 1 / 64 := ⟨_, rfl⟩
  obtain ⟨Gg, hGgdef⟩ : ∃ Gg : ℝ, Gg = T₀.gaugeL Cg 1 := ⟨_, rfl⟩
  obtain ⟨Gv, hGvdef⟩ : ∃ Gv : ℝ, Gv = T₀.gaugeL Cv 1 := ⟨_, rfl⟩
  obtain ⟨Cl, hCldef⟩ : ∃ Cl : ℝ, Cl = max (NvlCRingOf g Kop hK Pr (1 / 80) (Cg (1 / 80)) χ₀ hχ) 0 *
      Real.log (T₀.pl.N 1) ^ max (NvlCRingOf g Kop hK Pr (1 / 80) (Cg (1 / 80)) χ₀ hχ) 0 := ⟨_, rfl⟩
  obtain ⟨SF, hSFdef⟩ : ∃ SF : ℝ, SF = 16 * T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * Gv ^ 2 := ⟨_, rfl⟩
  obtain ⟨aF, haFdef⟩ : ∃ aF : ℝ, aF = 2 * (8 * T₀.pl.N 1 / T₀.pl.psi0 1) *
      (8 * Gg ^ 3 * ρn ^ 2 + Cl * Gg * T₀.pl.N 1 ^ (-2 + T₀.betaL 1)) * T1 := ⟨_, rfl⟩
  obtain ⟨φF, hφFdef⟩ : ∃ φF : ℝ, φF = 32 * ρn ^ 2 * T1 / g.r₀ := ⟨_, rfl⟩
  obtain ⟨VF, hVFdef⟩ : ∃ VF : ℝ, VF = ρ * min g.r₀ 1 / (16 * T1) := ⟨_, rfl⟩
  obtain ⟨ΩB, hΩBdef⟩ : ∃ ΩB : ℝ, ΩB = b.kapC * p.A0 * T1 := ⟨_, rfl⟩
  obtain ⟨U, hUdef⟩ : ∃ U : ℝ, U = Cl * Gg * (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) +
      T₀.pl.N 1 ^ T₀.betaL 1 * (Real.sqrt 2 * aF / T₀.pl.N 1) +
      2 * T₀.pl.N 1 ^ (-T₀.betaL 1) * ρn) := ⟨_, rfl⟩
  obtain ⟨μ1, hμ1def⟩ : ∃ μ1 : ℝ, μ1 = 2 * (2 * ((g.r₀ + ρc) / (g.r₀ / 4)) * ρn +
      8 / 7 * ΩB * (p.N0 * φF / p.N0)) / g.r₀ := ⟨_, rfl⟩
  obtain ⟨κ1, hκ1def⟩ : ∃ κ1 : ℝ, κ1 = p.A0 / p.N0 * (p.N0 * φF) / b.Gbar0 *
      (1 + 5.1 * ((ρc + ρn) / g.r₀)) + 5.1 * ((ρc + ρn) / g.r₀) := ⟨_, rfl⟩
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = 2 * ρ * (4 / g.r₀) + ΩB * (2 * ρ / g.r₀ + (p.N0 * φF) ^ 2 +
      2 * (p.N0 * φF) / (p.N0 * g.r₀)) := ⟨_, rfl⟩
  obtain ⟨Ω3, hΩ3def⟩ : ∃ Ω3 : ℝ, Ω3 = 33 / 10 * Real.sqrt (b.kapC * p.A0) := ⟨_, rfl⟩
  have hGbar : b.Gbar0 = b.kapC * g.r₀ ^ 3 / 2 := by
    rw [show b.kapC = 2 * b.Gbar0 / g.r₀ ^ 3 from rfl]; field_simp
  have hNUML : (p.N0 + p.A0 + Real.sqrt (b.kapC * p.A0) + b.kapC * g.r₀ ^ 3 / 2 +
      g.r₀ + g.r₀⁻¹ + b.ell0⁻¹) ^ 2 ≤ Real.log (T₀.pl.N 1) := by rw [← hGbar]; exact hNA
  have hGg1 : 1 ≤ Gg := hGgdef ▸ Real.one_le_rpow hlogP (by
    rw [hβ01']; linarith only [hCg8, show (8 : ℝ) / (1 / 80) + 4 = 644 by norm_num])
  have hGg0 : 0 < Gg := by linarith
  have hGgv : Gg ≤ Gv := hGgdef ▸ hGvdef ▸ base_nodes_ring_aux_gaugeL_mono T₀ 1 hlogP (hCgCv _)
  have hGvd : Gv ≤ T₀.gaugeL Cd 1 := hGvdef ▸ base_nodes_ring_aux_gaugeL_mono T₀ 1 hlogP (hCvCd _)
  have hσ5 : Real.sqrt (b.kapC * p.A0) = Real.sqrt 1e5 := by rw [hκA]
  have hψ100T : T₀.pl.psi0 1 ≤ 1 / 100 := by rw [hψ0]; exact base_drive_aux_psi0_small
  have hN0ge : Real.sqrt (b.kapC * p.A0) / 2 ≤ p.N0 := by have h := hB₀.N0_ge; rwa [hbp] at h
  have hκA0 : 0 ≤ b.kapC * p.A0 := by rw [hκA]; norm_num
  have hQ1 := (base_alongRun_ring_s_unq_3_aux_guard
    (CshRingOf g Kop hK Pr (1 / 80) (Cg (1 / 80)) χ₀ hχ) _ hlogN1).2
  obtain ⟨hrawCl, hCl0'⟩ := base_alongRun_ring_s_unq_3_aux_guard
    (NvlCRingOf g Kop hK Pr (1 / 80) (Cg (1 / 80)) χ₀ hχ) _ hlogN1
  rw [← hCldef] at hrawCl
  have hCl0 : 0 ≤ Cl := hCldef ▸ hCl0'
  rw [← hGgdef] at hcensus hcensusV
  rw [← hGvdef] at hcensusV
  have hκ1p : κ1 = p.A0 / p.N0 * (p.N0 * φF) / (b.kapC * g.r₀ ^ 3 / 2) *
      (1 + 5.1 * ((ρc + ρn) / g.r₀)) + 5.1 * ((ρc + ρn) / g.r₀) := by rw [hκ1def, hGbar]
  obtain ⟨-, -, -, -, hT1pos, hT1L, hN0L, hU0, -, hρ94, hρ16, hρ1ρ, -, -, hT1one, -, -, hρ1,
      -, -, -, -, -, -, -, -, -, -, hρn64, -⟩ :=
    base_alongRun_ring_s_tr_5_aux_num_n0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hβ01 hN1pos hNUML hGg1 hGgv
      hGvd hCl0' hthin hSLd hσ5 hκpos hψ0T hψ100T hψL hT₀.two_le hLΛ hN0ge p.A0_ge hr g.R₀_le
      b.ell0_pos b.ell0_le hcore ρ T1 ρc ρn Cl aF U φF hρdef hT1eq hρcdef hρndef hCldef haFdef
      hUdef hφFdef
  have hn4 := base_alongRun_ring_s_tr_5_aux_num_n4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hβ01 hN1pos hNUML
    hGg1 hGgv hGvd hQ1 hCl0' hcensus hthin hSLd hσ5 hκpos hψ0T hψ100T hψL hT₀.two_le hLΛ hN0ge
    p.A0_ge hr g.R₀_le b.ell0_pos b.ell0_le hcore ρ T1 ρc ρn Cl aF U φF hρdef hT1eq hρcdef hρndef
    hCldef haFdef hUdef hφFdef
  obtain ⟨n5_0, n5_1, n5_2, n5_3, n5_4, n5_5, -⟩ := base_alongRun_ring_s_tr_5_aux_num_n5 _ _ _ _ 0
    _ _ _ _ _ _ _ _ _ _ _ hβ01 hN1pos hNUML hGg1 hGgv hGvd hCl0' hthin hSLd hσ5 hκA hκpos hψ0T
    hψ100T hψL hT₀.two_le hLΛ hN0ge p.A0_ge hr g.R₀_le b.ell0_pos b.ell0_le hcore ρ T1 ρc ρn Cl aF
    U φF ΩB μ1 κ1 E hρdef hT1eq hρcdef hρndef hCldef haFdef hUdef hφFdef hΩBdef hμ1def hκ1p hEdef
  have hn6 := base_alongRun_ring_s_tr_5_aux_num_n6 _ _ _ _ 0 _ _ _ _ _ _ _ _ _ _ _ hβ01 hN1pos hNUML
    hGg1 hGgv hGvd hCl0' hthin hSLd hσ5 hκA hκpos hψ0T hψ100T hψL hT₀.two_le hLΛ hN0ge p.A0_ge hr
    g.R₀_le b.ell0_pos b.ell0_le hcore ρ T1 ρc ρn Cl aF U φF ΩB μ1 κ1 E hρdef hT1eq hρcdef hρndef
    hCldef haFdef hUdef hφFdef hΩBdef hμ1def hκ1p hEdef
  obtain ⟨⟨hn15, -⟩, hn23, hn23'⟩ := base_alongRun_ring_s_tr_5_aux_num_n15 _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ hβ01 hN1pos hNUML hGg1 hGgv hGvd hQ1 hCl0' hcensus hcensusV hthin hSLd hσ5 hκpos hψ0T
    hψ100T hψL hT₀.two_le hLΛ hN0ge p.A0_ge hr g.R₀_le b.ell0_pos b.ell0_le hcore ρ T1 ρc ρn Cl aF
    U φF hρdef hT1eq hρcdef hρndef hCldef haFdef hUdef hφFdef Ω3 (4 / g.r₀ * 1 * ρn ^ 2) hΩ3def rfl
  obtain ⟨hn7, hρ3, -⟩ := base_alongRun_ring_s_tr_5_aux_num_n7 _ _ _ _ 0 _ _ _ _ _ _ _ _ _ _ _ hβ01
    hN1pos hNUML hGg1 hGgv hGvd hCl0' hthin hSLd hσ5 hκA hκpos hψ0T hψ100T hψL hT₀.two_le hLΛ hN0ge
    p.A0_ge hr g.R₀_le b.ell0_pos b.ell0_le hcore ρ T1 ρc ρn Cl aF U φF ΩB μ1 κ1 E hρdef hT1eq
    hρcdef hρndef hCldef haFdef hUdef hφFdef hΩBdef hμ1def hκ1p hEdef
  have hmr : 0 < min g.r₀ 1 := lt_min hr one_pos
  have hρc0 : 0 < ρc := by rw [hρcdef]; positivity
  have hρn0 : 0 < ρn := by rw [hρndef]; positivity
  have hφF0 : 0 < φF := by rw [hφFdef]; positivity
  have hρcρ : ρc ≤ ρ := by linarith
  have hρnρ : ρn ≤ ρ := by linarith
  have hρcr2 : ρc ≤ g.r₀ / 2 := by linarith [g.R₀_le]
  have hρcℓ : ρc ≤ b.ell0 / 4 := by linarith
  have hρcr8 : ρc ≤ g.r₀ / 8 := by linarith [g.R₀_le]
  have hρ1ℓ : ρc + ρn ≤ b.ell0 / 4 := by linarith
  have hρ1r8 : ρc + ρn ≤ g.r₀ / 8 := by linarith [g.R₀_le]
  have hρ1R : ρc + ρn ≤ g.R₀ / 2 := by linarith
  have hVF0 : 0 < VF := by rw [hVFdef]; positivity
  have hSF0 : 0 < SF := by rw [hSFdef, hGvdef]; have := hGpos Cv; positivity
  have haF0 : 0 < aF := by rw [haFdef]; positivity
  have hΩ3_0 : 0 ≤ Ω3 := by rw [hΩ3def]; positivity
  have hVFr : VF ≤ ρ * (g.r₀ / 2) := by
    rw [hVFdef, div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (min_le_left g.r₀ 1) hρ0.le, mul_nonneg hρ0.le hr.le,
      mul_nonneg (mul_nonneg hρ0.le hr.le) (sub_nonneg.2 hT1one)]
  have hVFT : VF * T1 ≤ ρ := by
    rw [hVFdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (min_le_right g.r₀ 1) (mul_nonneg hρ0.le hT1pos.le),
      mul_nonneg hρ0.le hT1pos.le]
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = 8 / 7 * Ω3 * (U * T1) + U := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := by rw [hVdef]; positivity
  have hVSF : V ≤ SF / 2 := by rw [hVdef, hSFdef]; linarith
  have hVVF : V ≤ VF / 2 := by
    rw [hVdef, hVFdef, div_div, le_div_iff₀ (by positivity)]; rw [hρcdef] at hn23; linarith
  have hε0 : 0 ≤ 4 / g.r₀ * 1 * ρn ^ 2 := by positivity
  have hn0V : (2 * (4 / g.r₀ * 1 * ρn ^ 2) + U + V) * T1 ≤ ρn / 2 := by
    rw [hVdef]; linarith [mul_nonneg (mul_nonneg (mul_nonneg hΩ3_0 hε0) hT1pos.le) hT1pos.le]
  have hφT : 4 / g.r₀ * 1 * ρn ^ 2 * T1 ≤ φF / 2 := by
    rw [hφFdef, show 4 / g.r₀ * 1 * ρn ^ 2 * T1 = 4 * (ρn ^ 2 * T1 / g.r₀) by ring,
      show 32 * ρn ^ 2 * T1 / g.r₀ / 2 = 16 * (ρn ^ 2 * T1 / g.r₀) by ring]
    linarith [(by positivity : 0 ≤ ρn ^ 2 * T1 / g.r₀)]
  obtain ⟨Bξ, hBξdef⟩ : ∃ Bξ : ℝ, Bξ = T₀.pl.N 1 * (8 / T₀.pl.psi0 1) := ⟨_, rfl⟩
  have hBξ0 : 0 ≤ Bξ := by rw [hBξdef]; positivity
  have haT : Bξ * (8 * Gg ^ 3 * ρn ^ 2 + Cl * Gg * T₀.pl.N 1 ^ (-2 + T₀.betaL 1)) * T1 =
      aF / 2 := by rw [haFdef, hBξdef]; ring
  have hsmall : ∀ τ, 0 ≤ τ → τ ≤ T1 → 0 ≤ μ1 ∧ 0 ≤ κ1 ∧ 0 ≤ E ∧ 0 ≤ ρ ∧ ρ ≤ 1 ∧
      4 * (μ1 * τ + κ1) + 4 * (E * (8 / T₀.pl.psi0 1) * τ) + 4 * ρ ≤ 0.0008 ∧
      E * (8 / T₀.pl.psi0 1) * τ ≤ 1e-4 ∧
      24 * μ1 * τ + 8 * (8 / T₀.pl.psi0 1) * (1 + 16 / T₀.pl.psi0 1) * E /
        Real.sqrt (b.kapC * p.A0) ≤ 0.0002 ∧
      E * τ * 8 ≤ T₀.pl.psi0 1 * 1e-4 ∧
      E * τ * (1 + Real.sqrt (b.kapC * p.A0) * τ) ≤ T₀.pl.psi0 1 ^ 2 * 1e-6 := fun τ h0 h1 ↦ by
    obtain ⟨-, n6b, -, n6d, n6e, n6f, -⟩ := hn6 τ h0 h1
    exact ⟨n5_3, n5_4, n5_5, hρ0.le, hρ1, (hn7 τ h0 h1).1, n6b, n6d, n6e, n6f⟩
  -- the ten bounds improve to half their margins along the run
  have hkey : ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
        (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁ → T'.BaseOKRing Cg b → c.D ≤ rbD2 →
      t₁ ≤ T'.pl.manStart 1 + 4 / T'.pl.varpiS 0 → T'.RunRegular 0 t₁ →
      Evolution.RunsAgreeUpTo T₀ T' 0 (T₀.pl.manStart 1) → t₁ ≤ T'.pl.t 1 →
      (∀ sv : ℝ, Evolution.Crossed T' 0 sv → T'.pl.slow 0 t₁ ≤ sv + c.D + 1 / 20) →
      (∀ sv : ℝ, Evolution.Crossed T' 0 sv → T'.pl.slow 0 t₁ ≤ sv + c.D) →
      ∀ τ ∈ Icc (T₀.pl.manStart 1) t₁, (∀ u ∈ Icc 0 τ, ‖T'.xc u‖ ≤ ρc ∧ T'.dTot 0 u ≤ ρc ∧
        ‖T'.node 1 u‖ ≤ ρc + ρn ∧ ‖T'.nodeRel 1 u‖ ≤ ρn ∧ ‖T'.xcDot u‖ ≤ SF ∧
        |deriv T'.pl.ψ u| ≤ 2 ∧ |inner ℝ (T'.pl.xi 1 u) (T'.nodeRel 1 u)| ≤ aF ∧
        |inner ℝ (T'.pl.xiN 0 u) (T'.node 1 u - T'.xc u) + T'.basePhaseOff u| ≤ φF ∧
        ‖T'.nodeRel 0 u‖ ≤ ρn ∧ ‖T'.xcDot u‖ ≤ VF) →
      (∀ u ∈ Icc 0 τ, ‖T'.xc u‖ ≤ ρc / 2 ∧ T'.dTot 0 u ≤ ρc / 2 ∧
        ‖T'.node 1 u‖ ≤ (ρc + ρn) / 2 ∧ ‖T'.nodeRel 1 u‖ ≤ ρn / 2 ∧ ‖T'.xcDot u‖ ≤ SF / 2 ∧
        |deriv T'.pl.ψ u| ≤ 1 ∧ |inner ℝ (T'.pl.xi 1 u) (T'.nodeRel 1 u)| ≤ aF / 2 ∧
        |inner ℝ (T'.pl.xiN 0 u) (T'.node 1 u - T'.xc u) + T'.basePhaseOff u| ≤ φF / 2 ∧
        ‖T'.nodeRel 0 u‖ ≤ ρn / 2 ∧ ‖T'.xcDot u‖ ≤ VF / 2) ∧
      (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b).stagePDE T' Cg 1 τ ∧
      MonotoneOn (T'.pl.growth 1) (Icc 0 (min τ (T'.pl.ofSlow 0 (8 / 5)))) ∧
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b T' c τ ρ ρ ρ ρ := by
    intro T' c t₁ hrun hB' hcD hhor hreg hagm' ht1 hov hsl τ ⟨hmτ, hτ1⟩ hF
    obtain ⟨hP1, hN1, ⟨hβ1', -⟩, hgL, ⟨hbase', -⟩, ⟨htIn, -, -⟩, ⟨hman', -, hmanpos⟩,
      ⟨hψ0', -, hψpos, hψle⟩, ⟨hϖ', -, hϖpos⟩, -⟩ :=
      base_alongRun_ring_s_ba_1_aux_pins Kop hK χ₀ hχ η Cg b p T₀ Λ₁ hT₀ T' c t₁ hrun hB'
    have hτpos : 0 < τ := hmanpos.trans_le hmτ
    have hτT1 : τ ≤ T1 := hτ1.trans (by rw [hT1def, ← hman', ← hϖ']; exact hhor)
    have hrunτ := base_partialRun_restrict Kop hK χ₀ hχ η Cg b T₀ hB₀ T' c t₁ hrun hB' τ
      ⟨hτpos, hτ1⟩
    have hregτ := hreg.mono hτ1
    have hhorτ := hτ1.trans hhor
    have hagmτ : Evolution.RunsAgreeUpTo T₀ T' 0 (min τ (T₀.pl.manStart 1)) := by
      rwa [min_eq_right hmτ]
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hstτ, hrealτ, hkinτ, -⟩ := id hrunτ
    have hψdτ := base_drive_ring_s_cyl_5_aux_psiDiff Cg b Kop hK χ₀ hχ η T₀ T' c _ τ hrunτ hB'
    have hman0 : 0 ≤ T'.pl.manStart 1 := by rw [hman']; exact hmanpos.le
    have hslowτ : T'.pl.slow 0 τ ≤ T'.pl.slow 0 t₁ := by
      unfold Tower.TowerData.slow
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hτ1 _)
        (mul_nonneg (by simpa using hψpos.le) (Real.sqrt_nonneg _))
    -- readouts, stage equations and the run facts at `τ`
    obtain ⟨hcf, hn0, hxcd, hmuC, hκC1, hμτ, hκτ, hE⟩ := base_readouts_of_bounds Kop hK χ₀ hχ η
      hη Cg b p T₀ Λ₁ hT₀ T' c τ hrunτ hB' hτpos ρ ρc ρn SF aF φF VF ΩB μ1 κ1 E hρℓ hρc0.le
      hρn0.le hρ1ρ hρcr2 hφF0.le hn4 hVFr ((mul_le_mul_of_nonneg_left hτT1 hVF0.le).trans hVFT)
      ((mul_le_mul_of_nonneg_left hτT1 hκA0).trans hΩBdef.ge) ⟨n5_0, n5_1, n5_2⟩ hμ1def hκ1def
      hEdef hF
    have hconf : ∀ u ∈ Icc 0 τ, ‖T'.xc u‖ ≤ ρ ∧ T'.dTot 0 u ≤ ρ ∧ ‖T'.node 1 u‖ ≤ ρ ∧
        ‖T'.nodeRel 1 u‖ ≤ ρ ∧
        |inner ℝ (T'.pl.xi 1 u) (T'.nodeRel 1 u)| ≤ T'.pl.N 1 ^ (1 - T'.betaL 1) * ρ :=
      fun u hu ↦ by
      obtain ⟨-, h1, h2, h3, h4, -, -, -, -, h5⟩ := hcf u hu; exact ⟨h1, h2, h3, h4, h5⟩
    have hsm := hsmall τ hτpos.le hτT1
    have hη10 := (hn6 τ hτpos.le hτT1).2.2.1
    rw [← hψ0', ← hbp, ← hbase'] at hsm hη10
    obtain ⟨hgN, ⟨dR, εR, ηR, hdR, hRB, hAB, hεR, hηR, hsol, hz0⟩, hBD, hC55, hstretch, hOm33, -,
        hψ1, -, hlev4, hexc⟩ :=
      base_alongRun_ring_s_ba_2_aux_driveChain Cg b Kop hK χ₀ hχ η T₀ T' c hW τ hB₀
        (fun t' ht' ↦ (hT₀.psi_zero t' ht').1)
        (fun t' ht' ↦ ⟨(hT₀.frozen t' ht').2.2.2.1, (hT₀.frozen t' ht').2.1, (hT₀.frozen t' ht').1⟩)
        hrunτ hB' hregτ hhorτ hmτ hagm' (fun sv hsv ↦ hslowτ.trans (hov sv hsv)) Kψ hdpsi ρ hρℓ
        hρR (fun s hs ↦ (hconf s hs).2.2.1) μ1 κ1 E ρ hμτ hκτ hκC1 hE
        (fun s hs ↦ (hcf s hs).2.2.2.2.2.2.2.2.1) hsm hη10
    have hLn0 : ∀ s ∈ Icc 0 τ, T'.Lnode0 Cd 0 s :=
      base_alongRun_ring_s_ba_1_aux_Lnode0 η Cg Cv Cd b T' thrL τ hLnode0 hτpos.le
        (by rwa [hN1]) (by rw [hN1]; exact hτT1.trans hT1L) (by rw [hgL Cd, hN1, hP1]; exact hSLd)
        hB' hstτ hkinτ hψdτ hψ1 hOm33 (by rw [hbase', hbp, hN1]; exact hN0L)
        (fun u hu ↦ by rw [hN1, hβ1', hgL Cv, ← hGvdef, ← hSFdef]; exact (hF u hu).2.2.2.2.1)
        (fun u hu ↦ by rw [hN1, hβ1', hgL Cd]; exact (hconf u hu).2.2.2.1)
    have hNbgAt : ∀ s ∈ Ioc 0 τ, (T'.nbg 1 s).WellFormed ∧
        ContinuousOn (T'.nbg 1 s).mu (Icc (T'.pl.tIn 1) s) := fun s hs ↦
      (nbg_regular_along_run g b.kapC Pr Kop hK χ₀ hχ η b T₀ T' 0 c (1 / 80) (T₀.pl.P 1).Λ
        (T₀.pl.P 1).aPrev s (base_partialRun_restrict Kop hK χ₀ hχ η Cg b T₀ hB₀ T' c t₁ hrun hB'
          s ⟨hs.1, hs.2.trans hτ1⟩) (hreg.mono (hs.2.trans hτ1)) 1 le_rfl le_rfl
        (by rw [htIn]; exact hs.1)).imp_right And.left
    have hsub := base_alongRun_ring_s_for_2_aux_subhorizon T' τ htIn hkinτ μ1 κ1 ρ n5_3
      (fun u hu ↦ (hμτ u hu).1) hκτ (fun s hs ↦ (hcf s hs).2.2.2.2.2.2.2.2.1)
    have hsubimu := base_alongRun_ring_s_for_2_aux_subhorizon_imu T' τ htIn hkinτ μ1
      (fun u hu ↦ (hμτ u hu).1)
    have hmuRows : ∀ s ∈ Ioc 0 τ, (∀ u ∈ Icc 0 s, |(T'.nbg 1 s).mu u| ≤ 1 ∧
        |(T'.nbg 1 s).imu u| ≤ 1 * s) ∧ ContinuousOn (T'.nbg 1 s).mu (Icc 0 s) := fun s hs ↦
      ⟨fun u hu ↦ ⟨(hsub s ⟨hs.1.le, hs.2⟩ u hu).1.trans (n5_0.trans hρ1),
        (hsubimu s ⟨hs.1.le, hs.2⟩ u hu).trans (mul_le_mul (n5_0.trans hρ1) hu.2 hu.1 zero_le_one)⟩,
        by simpa only [htIn] using (hNbgAt s hs).2⟩
    have hPre : T₀.BaseRunFactsPre (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b
        T' c τ ρ ρ ρ ρ :=
      { run := hrunτ, baseOK := hB', D_le := hcD, horizon := hhorτ, regular := hregτ,
        manStart_le := hmτ, agree := hagm', le_t1 := hτ1.trans ht1,
        nonneg := ⟨hρ0.le, hρ0.le, hρ0.le, hρ0.le⟩, le_one := ⟨hρ1, hρ1, hρ1⟩, core := hcore,
        conf := hcf, muRows := hmuRows, xcDot_cont := hxcd, mu_cont := hmuC, kapC_C1 := hκC1,
        budget := ⟨μ1, κ1, E, hμτ, hκτ, hE, hsm⟩, gNode := hgN,
        close := fun s hs ↦ by
          obtain ⟨-, -, -, -, -, -, h7, h8, h9, -⟩ := hcf s hs
          exact ⟨h7.trans (hn7 τ hτpos.le hτT1).2, h8.trans hρ3, h9.trans hρ3⟩,
        psi0_pos := hψpos, psi0_le := hψle, varpi_pos := hϖpos, node0 := hn0 }
    have hAt : T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b
        T' c τ ρ ρ ρ ρ :=
      { pre := hPre, drive := hBD, childC_le := hC55,
        crossMargin := fun sv hsv ↦ hslowτ.trans (hov sv hsv),
        slowLand := fun sv hsv ↦ hslowτ.trans (hsl sv hsv),
        dpsi_le := fun s hs ↦ ⟨hψdτ s hs, hψ1 s hs⟩, om0_le := hOm33, stretch := hstretch,
        level := hlev4, dressed := ⟨dR, εR, ηR, hdR, hRB, hAB, hεR, hηR, hsol, hz0⟩,
        growth_manStart := by
          rw [(hB'.free_growth _ ⟨hman0, le_rfl⟩).1]
          exact Real.cosh_pos _ }
    obtain ⟨hH1', hH2', hgrowth', hamp', hphase'⟩ :=
      base_alongRun_ring_s_nr_2_aux_H1apply g Pr Kop hK χ₀ hχ η Cg Cd b T₀ Kc KX hH1 hphase hH2
        hsvc hCpost T' c τ hrunτ hB' hregτ (by rw [hP1]; exact hellCX) hhorτ hagmτ hcD hAt ρ
        hρ0.le hcore hconf hBD hC55 hlev4
        (fun u hu ↦ hexc u ⟨hman0.trans hu.1, hu.2⟩ hu.1)
        (hKX T' c τ hrunτ hB' hcD hregτ hhorτ hagmτ ρ ⟨hρ0.le, h4ρR⟩ (by linarith) hconf hmuRows
          fun s hs ↦ ⟨⟨hψdτ s hs, hψ1 s hs⟩, hOm33 s hs, hstretch s hs⟩)
        dR hdR hRB (fun _ ↦ hsol) μ1 n5_3 (hn6 τ hτpos.le hτT1).2.2.2.2.2.2.2
        (fun s hs u hu ↦ (hsub s hs u hu).1)
        (base_alongRun_ring_s_pot_0_aux_levelScale1 Cg b T' hB' (by rw [hman']; exact hmanpos)
          hψpos hz0) (hAmpWin T' c τ hAt) hNbgAt
    have hpdeτ : T'.StagePDEAtRing Cg 1 τ := base_growing_ring g Pr Kop hK χ₀ hχ η Cg b p hκA hN0ge
      T₀ Λ₁ hT₀ T' c τ hrunτ hB' hregτ Cd (fun β ↦ (hCgCv β).trans (hCvCd β)) hSLd ρ
      ⟨hρ0.le, h4ρR⟩ le_rfl hconf Cε Nrow NStar hrows hNrow hNA hLn0 hOm33
      (fun u hu ↦ (hψ1 u hu).trans hlogN1) Kc (hτT1.trans (hT1def.trans_le hTera)) hKcP
      (fun s hs u hu ↦ by
        obtain ⟨h1, h2, h3⟩ := hsub s hs u hu; exact ⟨h1.trans n5_0, h2.trans n5_1, h3⟩)
      (hgauge T' c τ hrunτ hB') hH1' hH2' hgrowth' hamp' hphase' τ ⟨hτpos, le_rfl⟩
    -- auxiliary field estimates: the velocity of layer 1 at the centre
    obtain ⟨R, hR, -, -, hid, -, -, -⟩ := (hrealτ 1 le_rfl le_rfl : T'.RealisedAtRing Kop χ₀ 1 τ)
    have hcen := base_alongRun_ring_s_nr_2_aux_census Kop hK χ₀ hχ Cg T' τ htIn
      (by rw [hP1, hβ01']; linarith only [hCg8]) (by rw [hP1, hβ01']; norm_num)
      (by rw [hP1, hβ01', ← hN1def]; exact hthrNvl) hpdeτ R hR
      (fun u hu x ↦ hid u (by rw [htIn]; exact hu) x) ρn (fun u hu ↦ (hF u hu).2.2.2.1)
      (by rw [hN1, hP1, hβ01', ← hβ01]; exact hρnρ.trans hρ94)
    have hN1p : 0 < T'.pl.N 1 := hN1 ▸ hN1pos
    have hxi : ∀ u, T'.pl.xi 1 u = T'.pl.N 1 • T'.pl.xiN 1 u := fun u ↦ rfl
    have hsite : ∀ u ∈ Icc 0 τ, ‖T'.pl.uL 1 u 0‖ ≤ U ∧
        |inner ℝ (Tower.unitVec (T'.pl.xi 1 u)) (T'.pl.uL 1 u 0)| ≤
          Cl * Gg * T₀.pl.N 1 ^ (-2 + T₀.betaL 1) := fun u hu ↦ by
      have hα : |inner ℝ (Tower.unitVec (T'.pl.xi 1 u)) (T'.nodeRel 1 u)| ≤
          Real.sqrt 2 * aF / T₀.pl.N 1 := by
        have h := (hF u hu).2.2.2.2.2.2.1
        rw [hxi, real_inner_smul_left, abs_mul, abs_of_pos hN1p] at h
        rw [hxi, BoussinesqBlowup.TowerEstimates.TowerData.logAgrad_hasDeriv_aux_unitVec_smul _
          hN1p, ← hN1, mul_div_assoc]
        exact (base_alongRun_ring_s_pot_0_aux_unit_inner_rpow _ _ (hstretch u hu).1).trans
          (by gcongr; rwa [le_div_iff₀ hN1p, mul_comm])
      obtain ⟨h1, h2⟩ := hcen u hu
      rw [hP1, hβ01', hN1, hgL Cg, ← hGgdef] at h1 h2
      refine ⟨h1.trans ?_, h2.trans ?_⟩
      · rw [hUdef, hβ01]; gcongr
      · rw [hβ01]; gcongr
    have hids := base_alongRun_ring_s_for_2_aux_centre_ids η hη Cg b T' hB' τ hτpos hkinτ hstτ ρc
      hρcr2 hρcℓ hρcr8 fun u hu ↦ (hF u hu).1
    have hu1 : ∀ u ∈ Icc 0 τ, ‖T'.cwt 1 u • T'.pl.uL 1 u 0‖ ≤ U := fun u hu ↦ by
      obtain ⟨-, -, -, -, hc0, hc1⟩ := hids u hu
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
      exact (mul_le_mul hc1 (hsite u hu).1 (norm_nonneg _) zero_le_one).trans_eq (one_mul U)
    have hnormal : ∀ u ∈ Icc 0 τ, |inner ℝ (T'.pl.xi 1 u) (T'.xcDot u - T'.Vlt 1 u 0)| ≤
        ‖T'.pl.xi 1 u‖ * (Cl * Gg * T₀.pl.N 1 ^ (-2 + T₀.betaL 1)) := fun u hu ↦ by
      obtain ⟨hxcd, hV0', -, -, hc0, hc1⟩ := hids u hu
      rw [show T'.xcDot u - T'.Vlt 1 u 0 = T'.cwt 1 u • T'.pl.uL 1 u 0 by rw [hxcd, hV0']; abel,
        real_inner_smul_right, abs_mul, abs_of_nonneg hc0]
      have hxin : 0 < ‖T'.pl.xi 1 u‖ := by
        rw [hxi, norm_smul, Real.norm_eq_abs, abs_of_pos hN1p]
        exact mul_pos hN1p ((Real.rpow_pos_of_pos (by norm_num) _).trans_le (hstretch u hu).1)
      have h := (hsite u hu).2
      rw [base_alongRun_ring_s_pot_0_aux_unit_inner, div_le_iff₀ hxin] at h
      exact (mul_le_mul hc1 h (abs_nonneg _) zero_le_one).trans_eq (by ring)
    -- drift of the centre and the nodes, then the improved bounds
    have hψ1' : ∀ u ∈ Icc 0 τ, HasDerivWithinAt T'.pl.ψ (deriv T'.pl.ψ u) (Icc 0 τ) u ∧
        |deriv T'.pl.ψ u| ≤ 1 := fun u hu ↦ ⟨(hψdτ u hu).hasDerivAt.hasDerivWithinAt, hψ1 u hu⟩
    have hgeom := base_alongRun_ring_s_for_2_aux_geom η hη Cg b T' hB' τ hτpos hkinτ hstτ 1 Ω3 U
      ρc ρn (ρc + ρn) zero_le_one hΩ3_0 hU0 hρc0.le hρ1ℓ hρ1r8 hρcℓ hρcr8 hρ1R hψ1'
      (fun u hu ↦ (hOm33 u hu).trans_eq (by rw [hΩ3def, hbase', hbp])) hu1
      (fun u hu ↦ (hF u hu).1) (fun u hu ↦ (hF u hu).2.2.2.1) fun u hu ↦ (hF u hu).2.2.1
    have hVb : ∀ u ∈ Icc 0 τ, ‖T'.xcDot u‖ ≤ V := fun u hu ↦
      (hgeom u hu).2.2.2.2.1.trans (by rw [hVdef]; gcongr; exact hu.2.trans hτT1)
    have hgeom0 := base_alongRun_ring_s_for_2_aux_geom0 η hη Cg b T' hB' τ hτpos hkinτ hstτ 1 U V
      ρc ρn zero_le_one hρc0.le hρcℓ hρcr8 hρ1R hψ1' hu1 hVb (fun u hu ↦ (hF u hu).1)
      fun u hu ↦ (hF u hu).2.2.2.2.2.2.2.2.1
    have halpha := base_alongRun_ring_s_pot_0_aux_alphaN T' τ hτpos hkinτ htIn
      (hxiT1 T' c τ hrunτ hregτ) ρn (T'.gaugeL Cg 1) ρn Bξ (Cl * Gg * T₀.pl.N 1 ^ (-2 + T₀.betaL 1))
      (by rw [hgL Cg]; exact (hGpos Cg).le) hρn0.le (by positivity) hBξ0 le_rfl
      (base_alongRun_ring_s_pot_0_aux_C2pack Cg T' τ htIn hpdeτ ρn hρn0.le (by linarith)
        (by linarith) fun u hu ↦ (hF u hu).2.2.2.1) (fun u hu ↦ (hF u hu).2.2.2.1)
      (fun u hu ↦ by
        rw [hxi, norm_smul, Real.norm_eq_abs, abs_of_pos hN1p, hBξdef, ← hN1, ← hψ0']
        exact mul_le_mul_of_nonneg_left (hstretch u hu).2 hN1p.le) hnormal
    refine ⟨fun u hu ↦ ?_, hpdeτ, base_alongRun_ring_s_nr_2_aux_monotone g Pr Kop hK χ₀ hχ η Cg b
      hW T₀ T' c τ hrunτ hB' hψpos hψle hϖpos (hw T' c τ hrunτ hB' hagm') (hsvc T' c τ hAt) dR hdR
      hRB fun _ ↦ hsol, hAt⟩
    obtain ⟨-, hX1, -, hnR, -, hxcu, hdTu⟩ := hgeom u hu
    have hu0 : 0 ≤ u := hu.1
    have huT : u ≤ T1 := hu.2.trans hτT1
    have hA : (8 / 7 * Ω3 * U * τ + U) * u ≤ ρc / 2 := (base_alongRun_ring_s_unq_3_aux_monoT
      (8 / 7 * Ω3 * U) U u τ T1 (by positivity) hU0 hu.1 hu.2 hτT1).trans hn23
    have hxc' := hxcu.trans hA
    have hnR' : ‖T'.nodeRel 1 u‖ ≤ ρn / 2 := hnR.trans (le_trans (by gcongr) hn23')
    refine ⟨hxc', hdTu.trans hA, ?_, hnR', (hVb u hu).trans hVSF,
      hψ1 u hu, (halpha u hu).trans ?_, hX1.trans (le_trans (by gcongr) hφT),
      (hgeom0 u hu).1.trans (le_trans (by gcongr) hn0V), (hVb u hu).trans hVVF⟩
    · rw [show T'.node 1 u = T'.xc u + T'.nodeRel 1 u by unfold TowerData.nodeRel; abel]
      exact (norm_add_le _ _).trans (by linarith)
    · rw [hgL Cg, ← hGgdef, ← haT]; gcongr
  refine ⟨⟨hρ0.le, hρ0.le, hρ0.le⟩, hcore, fun T' c t₁ hrun hB' hcD hhor hreg hagm ht1 hms hov hsl ↦
    ?_, ?_⟩
  · have hagm' : Evolution.RunsAgreeUpTo T₀ T' 0 (T₀.pl.manStart 1) := by
      rwa [min_eq_right hms] at hagm
    have hk := hkey T' c t₁ hrun hB' hcD hhor hreg hagm' ht1 hov hsl
    obtain ⟨ε, hε, hF⟩ := base_bounds_extend Kop hK χ₀ hχ η Cg b p T₀ Λ₁ hT₀ T' c t₁ t₁ ρc ρn SF aF
      φF VF hrun hB' hreg hagm' hms le_rfl hρc0 hρn0 hSF0 haF0 hφF0 hVF0 fun t ht hF ↦
      (hk t ht hF).1 t ⟨hT₀.manStart_pos.le.trans ht.1, le_rfl⟩
    obtain ⟨-, hst, hmono, hAt⟩ := hk t₁ ⟨hms, le_rfl⟩ fun u hu ↦ hF u hu (by linarith [hu.2])
    rw [min_eq_left ht1]
    refine ⟨hst, hmono, fun s hs ↦ ?_, hAt.pre.xcDot_cont, hAt.pre.mu_cont, hAt.pre.kapC_C1, hAt,
      hAt.pre.budget⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hAt.pre.conf s hs
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hAt.pre.node0 s hs⟩
  intro T' c tmax hrun hB' hcD hhor hreg hagm h1lt hms1 hov hpin
  obtain ⟨-, -, -, -, ⟨hbase', -⟩, -, ⟨hman', -, hmanpos⟩, ⟨hψ0', -, hψpos, -⟩, ⟨hϖ', -, -⟩, -⟩ :=
    base_alongRun_ring_s_ba_1_aux_pins Kop hK χ₀ hχ η Cg b p T₀ Λ₁ hT₀ T' c tmax hrun hB'
  have ht1pos : 0 < T'.pl.t 1 := hmanpos.trans_le hms1
  have hms : T₀.pl.manStart 1 ≤ tmax := hms1.trans h1lt.le
  have hagm' : Evolution.RunsAgreeUpTo T₀ T' 0 (T₀.pl.manStart 1) := by
    rwa [min_eq_right hms] at hagm
  have hslow1 : T'.pl.slow 0 (T'.pl.t 1) ≤ T'.pl.slow 0 tmax := by
    unfold Tower.TowerData.slow
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right h1lt.le _)
      (mul_nonneg (by simpa using hψpos.le) (Real.sqrt_nonneg _))
  have hk := hkey T' c (T'.pl.t 1) (base_partialRun_restrict Kop hK χ₀ hχ η Cg b T₀ hB₀ T' c tmax
    hrun hB' _ ⟨ht1pos, h1lt.le⟩) hB' hcD (h1lt.le.trans hhor) (hreg.mono h1lt.le) hagm' le_rfl
    (fun sv hsv ↦ hslow1.trans (hov sv hsv)) hpin
  obtain ⟨ε, hε, hF⟩ := base_bounds_extend Kop hK χ₀ hχ η Cg b p T₀ Λ₁ hT₀ T' c tmax (T'.pl.t 1) ρc
    ρn SF aF φF VF hrun hB' hreg hagm' hms1 h1lt.le hρc0 hρn0 hSF0 haF0 hφF0 hVF0 fun t ht hF ↦
    (hk t ht hF).1 t ⟨hmanpos.le.trans ht.1, le_rfl⟩
  obtain ⟨-, hst1, -, hAt1⟩ := hk (T'.pl.t 1) ⟨hms1, le_rfl⟩ fun u hu ↦
    hF u ⟨hu.1, hu.2.trans h1lt.le⟩ (by linarith [hu.2])
  refine ⟨ε, hε, hAt1, fun t₁ ht₁ hlt ↦ ?_⟩
  have ht₁pos : 0 < t₁ := ht1pos.trans_le ht₁.1
  have hτT1 : t₁ ≤ T1 := ht₁.2.trans (by rw [hT1def, ← hman', ← hϖ']; exact hhor)
  obtain ⟨hcf, hn0, hc1, hc2, hc3, hμ, hκ, hD⟩ := base_readouts_of_bounds Kop hK χ₀ hχ η hη Cg b
    p T₀ Λ₁ hT₀ T' c t₁ (base_partialRun_restrict Kop hK χ₀ hχ η Cg b T₀ hB₀ T' c tmax hrun hB' _
      ⟨ht₁pos, ht₁.2⟩) hB' ht₁pos ρ ρc ρn SF aF φF VF ΩB μ1 κ1 E hρℓ hρc0.le hρn0.le hρ1ρ hρcr2
    hφF0.le hn4 hVFr ((mul_le_mul_of_nonneg_left hτT1 hVF0.le).trans hVFT)
    ((mul_le_mul_of_nonneg_left hτT1 hκA0).trans hΩBdef.ge) ⟨n5_0, n5_1, n5_2⟩ hμ1def hκ1def
    hEdef fun u hu ↦ hF u ⟨hu.1, hu.2.trans ht₁.2⟩ (hu.2.trans_lt hlt)
  have hsm := hsmall t₁ ht₁pos.le hτT1
  rw [← hψ0', ← hbp, ← hbase'] at hsm
  refine ⟨hst1, fun s hs ↦ ?_, hc1, hc2, hc3, μ1, κ1, E, hμ, hκ, hD, hsm⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hcf s hs
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hn0 s hs⟩

end EulerBlowup.Ring.Tower
