/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import EulerBlowup.Evolution.PDE.GrowingRow

/-!
# Row 11 for the parked layers

For a parked layer the velocity gradient near the centre is minus the shear `Ω shearCLM ξ` up to a
small error (`row11_Lnode_parked_ring_s_ba_2_aux_residShear`), which bounds the velocity of layer
`m` at its node and its increment to the next node. With the Duhamel formula for the separation of
the nodes (`row11_Lnode_parked_ring_s_ba_1_aux_duhamel`, `row11_Lnode_parked_ring_s_ba_1_aux_sep`),
the parked layer satisfies `Lnode` from its insertion on (row 11, `row11_Lnode_parked_ring`). We
also define the frequency floors `row11Floor` and `row13Floor`, the constant `curvConstX2` and the
exponent `rowShareExp`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

/-- The second-order constant of the phase jet bound `Layer.exists_hnorm_Xt_homog_le` at order
`⌈1/β²⌉`. -/
@[expose]
def curvConstX2 (β : ℝ) : ℝ := (Classical.choose (Layer.exists_hnorm_Xt_homog_le ⌈1 / β ^ 2⌉₊)) 2

/-- Taylor bound on a ball: with `‖D² f‖ ≤ M` on the closed ball of radius `ρ`,
`‖f(x + s) - f x - Df(x) s‖ ≤ M ‖s‖²/2` for `x` and `x + s` in the ball. -/
private theorem row11_Lnode_parked_ring_s_ba_2_aux_taylor2 {f : R2 → R2} {ρ M : ℝ}
    (hf : ∀ x ∈ Metric.closedBall (0 : R2) ρ,
      DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (fderiv ℝ f) x ∧ ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M)
    {x s : R2} (hx : x ∈ Metric.closedBall (0 : R2) ρ)
    (hxs : x + s ∈ Metric.closedBall (0 : R2) ρ) :
    ‖f (x + s) - f x - fderiv ℝ f x s‖ ≤ 1 / 2 * M * ‖s‖ ^ 2 := by
  have hconv : Convex ℝ (Metric.closedBall (0 : R2) ρ) := convex_closedBall 0 ρ
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • s ∈ Metric.closedBall (0 : R2) ρ :=
    fun t ht ↦ hconv.add_smul_mem hx hxs ht
  have hlip : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ f (x + t • s) - fderiv ℝ f x‖ ≤ M * (t * ‖s‖) := by
    intro t ht
    have h := hconv.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ f) (fun y hy ↦ (hf y hy).2.1)
      (fun y hy ↦ (hf y hy).2.2) hx (hseg t ht)
    rwa [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at h
  set φ : ℝ → R2 := fun t ↦ f (x + t • s) - f x - t • (fderiv ℝ f x s) with hφ
  have hφderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ (fderiv ℝ f (x + t • s) s - fderiv ℝ f x s) t := by
    intro t ht
    have hd : DifferentiableAt ℝ f (x + t • s) := (hf _ (hseg t ht)).1
    have h1 : HasDerivAt (fun t : ℝ ↦ x + t • s) s t := by
      have h := ((hasDerivAt_id t).smul_const s).const_add x
      rwa [one_smul] at h
    have h2 : HasDerivAt (fun t : ℝ ↦ f (x + t • s)) (fderiv ℝ f (x + t • s) s) t :=
      hd.hasFDerivAt.comp_hasDerivAt t h1
    have h3 : HasDerivAt (fun t : ℝ ↦ t • (fderiv ℝ f x s)) (fderiv ℝ f x s) t := by
      have h := (hasDerivAt_id t).smul_const (fderiv ℝ f x s)
      rwa [one_smul] at h
    exact (h2.sub_const (f x)).sub h3
  have hB : ∀ t ∈ Icc (0 : ℝ) 1, ‖φ t‖ ≤ 1 / 2 * M * ‖s‖ ^ 2 * t ^ 2 := by
    intro t ht
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := φ)
      (f' := fun t ↦ fderiv ℝ f (x + t • s) s - fderiv ℝ f x s) (a := 0) (b := 1)
      (B := fun t ↦ 1 / 2 * M * ‖s‖ ^ 2 * t ^ 2) (B' := fun t ↦ M * ‖s‖ ^ 2 * t) ?_ ?_ ?_ ?_ ?_ ht
    · exact fun t ht ↦ (hφderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hφderiv t (Ico_subset_Icc_self ht)).hasDerivWithinAt
    · simp [hφ]
    · intro t
      have h : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      exact (h.const_mul (1 / 2 * M * ‖s‖ ^ 2)).congr_deriv (by ring)
    · intro t ht
      calc ‖fderiv ℝ f (x + t • s) s - fderiv ℝ f x s‖
          = ‖(fderiv ℝ f (x + t • s) - fderiv ℝ f x) s‖ := rfl
        _ ≤ ‖fderiv ℝ f (x + t • s) - fderiv ℝ f x‖ * ‖s‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * (t * ‖s‖) * ‖s‖ := by gcongr; exact hlip t (Ico_subset_Icc_self ht)
        _ = M * ‖s‖ ^ 2 * t := by ring
  have h1 := hB 1 ⟨zero_le_one, le_rfl⟩
  simp only [hφ, one_smul, one_pow, mul_one] at h1
  exact h1

/-- Taylor remainder of the background velocity between consecutive nodes: it is at most
`4 P_m³ ‖x_{m+1} - x_m‖²` when both nodes stay within `2 N_m^(-2+9β/4)` of the centre. -/
private theorem row11_Lnode_parked_ring_s_ba_2_aux_taylorRem {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles}
    (Cr : ℝ → ℝ) (T : TowerData g κc Pr)
    (m : ℕ) (ts : ℝ) (htt : T.pl.tIn m ≤ T.pl.tIn (m + 1))
    (hC2V : ∀ u ∈ Icc (T.pl.tIn m) ts,
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)),
      DifferentiableAt ℝ (T.Vlt m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T.Vlt m u)) x ∧
      ‖fderiv ℝ (T.Vlt m u) x‖ ≤ 4 * T.gaugeL Cr m ^ 2 ∧ ‖fderiv ℝ (fderiv ℝ (T.Vlt m u)) x‖ ≤
        8 * T.gaugeL Cr m ^ 3)
    (hcont : ∀ u ∈ Icc (T.pl.tIn (m + 1)) ts,
      ‖T.nodeRel m u‖ ≤ 2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β) ∧
      ‖T.nodeRel (m + 1) u‖ ≤ 2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)) :
    ∀ u ∈ Icc (T.pl.tIn (m + 1)) ts,
      ‖T.Vlt m u (T.nodeRel (m + 1) u) - T.Vlt m u (T.nodeRel m u) -
        (T.nbg m u).D u (T.sepVec m u)‖ ≤
        4 * T.gaugeL Cr m ^ 3 * ‖T.sepVec m u‖ ^ 2 := by
  intro u hu
  have hu' : u ∈ Icc (T.pl.tIn m) ts := ⟨htt.trans hu.1, hu.2⟩
  have hsep : T.nodeRel m u + T.sepVec m u = T.nodeRel (m + 1) u := by
    simp only [Tower.TowerData.nodeRel, Tower.TowerData.sepVec]; abel
  rw [row11_Lnode_ring_s_unq_2_aux_D T m u hu'.1, ← hsep]
  have hx : T.nodeRel m u ∈
      Metric.closedBall (0 : R2) (2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)) := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact (hcont u hu).1
  have hxs : T.nodeRel m u + T.sepVec m u ∈
      Metric.closedBall (0 : R2) (2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)) := by
    rw [hsep, Metric.mem_closedBall, dist_zero_right]; exact (hcont u hu).2
  have h := row11_Lnode_parked_ring_s_ba_2_aux_taylor2 (f := T.Vlt m u) (M := 8 * T.gaugeL Cr m ^ 3)
    (fun x hx' ↦ ⟨(hC2V u hu' x hx').1, (hC2V u hu' x hx').2.1, (hC2V u hu' x hx').2.2.2⟩) hx hxs
  calc ‖T.Vlt m u (T.nodeRel m u + T.sepVec m u) - T.Vlt m u (T.nodeRel m u) -
          fderiv ℝ (T.Vlt m u) (T.nodeRel m u) (T.sepVec m u)‖
        ≤ 1 / 2 * (8 * T.gaugeL Cr m ^ 3) * ‖T.sepVec m u‖ ^ 2 := h
    _ = 4 * T.gaugeL Cr m ^ 3 * ‖T.sepVec m u‖ ^ 2 := by ring

/-- `shearCLM ξ y = (⟪ξ, y⟫/‖ξ‖²) ξ^⊥`. -/
private theorem row11_Lnode_parked_ring_s_ba_2_aux_shearCLM_apply (ξ y : R2) :
    Layer.shearCLM ξ y = ((‖ξ‖ ^ 2)⁻¹ * inner ℝ ξ y) • Layer.perp ξ := by
  simp only [Layer.shearCLM, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, smul_smul]

/-- The shear `shearCLM ξ y` is orthogonal to `ξ` and has length `|⟪ξ̂, y⟫|`. -/
private theorem row11_Lnode_parked_ring_s_ba_2_aux_shear_pairing (ξ y : R2) :
    inner ℝ ξ (Layer.shearCLM ξ y) = 0 ∧ ‖Layer.shearCLM ξ y‖ = |inner ℝ (‖ξ‖⁻¹ • ξ) y| := by
  have hnorm := Tower.frame2D_facts_aux_norm_perp ξ
  have hperp := Tower.frame2D_facts_aux_inner_self_perp ξ
  rw [row11_Lnode_parked_ring_s_ba_2_aux_shearCLM_apply]
  refine ⟨by rw [inner_smul_right, hperp, mul_zero], ?_⟩
  rw [norm_smul, hnorm, real_inner_smul_left, Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_inv,
    abs_of_nonneg (sq_nonneg ‖ξ‖), abs_norm]
  rcases eq_or_ne ‖ξ‖ 0 with h0 | hne
  · simp [h0]
  · field_simp

/-- For a parked layer the velocity gradient near the centre is minus the shear `Ω shearCLM ξ` up to
`C_sh (log N)^(C_sh) σ N^(-3β/2)`. -/
theorem row11_Lnode_parked_ring_s_ba_2_aux_residShear {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles}
    (K : KOp) (χ₀ : R2 → ℝ) (T : TowerData g κc Pr) (m : ℕ) (hm : m ≠ 0)
    (s : ℝ) (htin : T.pl.tIn m ≤ T.pl.tIn (m + 1))
    (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m s)) (tv Csh : ℝ) (Csz : ℕ → ℝ)
    (hSO : Layer.StageOutputRing K Pr (T.pl.P m) (T.nbg m s) R (T.pl.N (m - 1)) χ₀
      tv (T.pl.t m) Csz Csh)
    (hσ : Layer.sigmaNext κc Pr (T.pl.P m) R (T.pl.N (m - 1)) (T.pl.t m) = T.pl.sigmaFlat m)
    (hxiN : ∀ u ∈ Icc (T.pl.tIn m) s, R.xiN u = T.pl.xiN m u)
    (hdiff : ∀ u ∈ Icc (T.pl.tIn (m + 1)) s, ∀ δ : R2, ‖δ‖ ≤
      T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β) →
      DifferentiableAt ℝ (Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ u) δ) :
    ∀ u ∈ Icc (T.pl.tIn (m + 1)) s, ∀ δ : R2, ‖δ‖ ≤ T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β) →
      DifferentiableAt ℝ (Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ u) δ ∧
      ‖fderiv ℝ (Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ u) δ +
          R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m s) (T.pl.N (m - 1))) (T.pl.P m).thetaSeed u •
            Layer.shearCLM (T.pl.xi m u)‖ ≤
        Csh * Real.log (T.pl.N m) ^ Csh * T.pl.sigmaFlat m * T.pl.N m ^
          (-(3 * (T.pl.P m).β / 2)) := by
  have hpark : T.pl.t m ≤ T.pl.tIn (m + 1) := by rfl
  intro u hu δ hδ
  have hNm : T.pl.N m = (T.pl.P m).N := by simp [Tower.TowerData.N, hm]
  have hu1 : u ∈ Icc (T.pl.t m) (T.nbg m s).τ := ⟨hpark.trans hu.1, hu.2⟩
  have hu0 : u ∈ Icc (T.pl.tIn m) s := ⟨htin.trans hu.1, hu.2⟩
  have hδ' : ‖δ‖ ≤ (T.pl.P m).N ^ (-2 + 9 / 4 * (T.pl.P m).β) := by rw [← hNm]; exact hδ
  have h := hSO.node_resid_shear u hu1 δ hδ'
  have hxi : R.xi (T.pl.P m).N u = T.pl.xi m u := by
    change (T.pl.P m).N • R.xiN u = T.pl.N m • T.pl.xiN m u
    rw [hNm, hxiN u hu0]
  rw [hσ, hxi] at h
  refine ⟨hdiff u hu δ hδ, ?_⟩
  rw [hNm]
  exact h

/-- Increment of the own velocity of layer `m` between its node and the next node: with the gradient
within `C` of minus the shear, `‖u_m(x_{m+1}) - u_m(x_m) + Ω shear(δ)‖ ≤ C ‖δ‖`. -/
private theorem row11_Lnode_parked_ring_s_ba_2_aux_ownIncrement {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles}
    (K : KOp) (χ₀ : R2 → ℝ) (T : TowerData g κc Pr) (m : ℕ)
    (s : ℝ) (htin : T.pl.tIn m ≤ T.pl.tIn (m + 1))
    (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m s)) (Ω : ℝ → ℝ) (C ρ : ℝ)
    (hres : ∀ u ∈ Icc (T.pl.tIn (m + 1)) s, ∀ δ : R2, ‖δ‖ ≤ ρ →
      DifferentiableAt ℝ (Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ u) δ ∧
      ‖fderiv ℝ (Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ u) δ +
        Ω u • Layer.shearCLM (T.pl.xi m u)‖ ≤ C)
    (huL : ∀ t' ∈ Icc (T.pl.tIn m) s, ∀ x, T.pl.uL m t' x =
      Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ t' (x - T.nodeRel m t')) :
    ∀ u ∈ Icc (T.pl.tIn (m + 1)) s, ‖T.sepVec m u‖ ≤ ρ →
      ‖T.pl.uL m u (T.nodeRel (m + 1) u) - T.pl.uL m u (T.nodeRel m u) +
        Ω u • Layer.shearCLM (T.pl.xi m u) (T.sepVec m u)‖ ≤
        C * ‖T.sepVec m u‖ := by
  intro u hu hsep
  have hu0 : u ∈ Icc (T.pl.tIn m) s := ⟨htin.trans hu.1, hu.2⟩
  have hδ : T.nodeRel (m + 1) u - T.nodeRel m u = T.sepVec m u := by
    simp only [Tower.TowerData.nodeRel, Tower.TowerData.sepVec]; abel
  set v := Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ u
  set L : R2 →L[ℝ] R2 := Ω u • Layer.shearCLM (T.pl.xi m u)
  have h1 : T.pl.uL m u (T.nodeRel (m + 1) u) = v (T.sepVec m u) := by rw [huL u hu0, hδ]
  have h0 : T.pl.uL m u (T.nodeRel m u) = v 0 := by rw [huL u hu0, sub_self]
  rw [h1, h0]
  have hconv : Convex ℝ (Metric.closedBall (0 : R2) ρ) := convex_closedBall 0 ρ
  have hmem0 : (0 : R2) ∈ Metric.closedBall (0 : R2) ρ := by
    rw [Metric.mem_closedBall, dist_self]; exact (norm_nonneg _).trans hsep
  have hmemδ : T.sepVec m u ∈ Metric.closedBall (0 : R2) ρ := by
    rwa [Metric.mem_closedBall, dist_zero_right]
  have hg : ∀ z ∈ Metric.closedBall (0 : R2) ρ, DifferentiableAt ℝ (fun z ↦ v z + L z) z :=
    fun z hz ↦
    (hres u hu z (by rwa [Metric.mem_closedBall, dist_zero_right] at hz)).1.add L.differentiableAt
  have hgb : ∀ z ∈ Metric.closedBall (0 : R2) ρ, ‖fderiv ℝ (fun z ↦ v z + L z) z‖ ≤ C := by
    intro z hz
    have hz' : ‖z‖ ≤ ρ := by rwa [Metric.mem_closedBall, dist_zero_right] at hz
    rw [fderiv_fun_add (hres u hu z hz').1 L.differentiableAt, L.fderiv]
    exact (hres u hu z hz').2
  have h := hconv.norm_image_sub_le_of_norm_fderiv_le hg hgb hmem0 hmemδ
  rw [map_zero, add_zero, sub_zero] at h
  calc ‖v (T.sepVec m u) - v 0 + L (T.sepVec m u)‖ = ‖v (T.sepVec m u) + L (T.sepVec m u) -
        v 0‖ := by abel_nf
    _ ≤ C * ‖T.sepVec m u‖ := h

/-- Velocity of layer `m` at its own node: at most `C_sh (log N)^(C_sh) σ N^(-2+3β/2)`, and
`C_sh (log N)^(C_sh) σ N^(-2+β/2)` across the crests. -/
private theorem row11_Lnode_parked_ring_s_ba_2_aux_ownNodeValue {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles}
    (K : KOp) (χ₀ : R2 → ℝ) (T : TowerData g κc Pr) (m : ℕ) (hm : m ≠ 0)
    (s : ℝ) (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m s)) (tv Csh : ℝ) (Csz : ℕ → ℝ)
    (hSO : Layer.StageOutputRing K Pr (T.pl.P m) (T.nbg m s) R (T.pl.N (m - 1)) χ₀
      tv (T.pl.t m) Csz Csh)
    (hσ : Layer.sigmaNext κc Pr (T.pl.P m) R (T.pl.N (m - 1)) (T.pl.t m) = T.pl.sigmaFlat m)
    (hxiN : ∀ u ∈ Icc (T.pl.tIn m) s, R.xiN u = T.pl.xiN m u)
    (huL : ∀ t' ∈ Icc (T.pl.tIn m) s, ∀ x, T.pl.uL m t' x =
      Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ t' (x - T.nodeRel m t')) :
    ∀ u ∈ Icc (T.pl.tIn m) s,
      ‖T.pl.uL m u (T.nodeRel m u)‖ ≤ Csh * Real.log (T.pl.N m) ^ Csh * T.pl.sigmaFlat m *
        T.pl.N m ^ (-2 + 3 * (T.pl.P m).β / 2) ∧
      |inner ℝ (‖T.pl.xi m u‖⁻¹ • T.pl.xi m u) (T.pl.uL m u (T.nodeRel m u))| ≤
        Csh * Real.log (T.pl.N m) ^ Csh * T.pl.sigmaFlat m * T.pl.N m ^
          (-2 + (T.pl.P m).β / 2) := by
  intro u hu
  have hNm : T.pl.N m = (T.pl.P m).N := by simp [Tower.TowerData.N, hm]
  have hNpos : 0 < (T.pl.P m).N := (T.pl.P m).N_pos
  have h0 : T.pl.uL m u (T.nodeRel m u) =
      Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ u 0 := by
    rw [huL u hu, sub_self]
  have hu' : u ∈ Icc (T.nbg m s).tIn (T.nbg m s).τ := hu
  have h1 := hSO.site_vel u hu'
  have h2 := hSO.node_vel_normal u hu' 0 (by rw [norm_zero]; exact Real.rpow_nonneg hNpos.le _)
  have hxi : R.xi (T.pl.P m).N u = T.pl.xi m u := by
    change (T.pl.P m).N • R.xiN u = T.pl.N m • T.pl.xiN m u
    rw [hNm, hxiN u hu]
  rw [hσ, hxi, ← hNm] at h2
  rw [hσ, ← hNm] at h1
  rw [h0]
  exact ⟨h1, h2⟩

/-- The velocity gradient of the node background at time `u` does not depend on the horizon. -/
theorem row11_Lnode_parked_ring_s_pr_1_aux_D_horizon {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : TowerData g κc Pr) (m : ℕ) (τ₁ τ₂ u : ℝ)
    (h1 : u ≤ τ₁) (h2 : u ≤ τ₂) : (T.nbg m τ₁).D u = (T.nbg m τ₂).D u :=
  (K0c_nbg_clamp T m τ₁ u h1).1.trans (K0c_nbg_clamp T m τ₂ u h2).1.symm

/-- Propagator facts for layer `m`: `Φ` solves `Φ' = D Φ` from the identity, is invertible, has the
cocycle form, and is at most `10/ψ₀` on the window. -/
private theorem row11_Lnode_parked_ring_s_pr_1_aux_Phi_props {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles}
    (T : TowerData g κc Pr) (m : ℕ) (s : ℝ)
    (hab : T.pl.tIn m ≤ s) (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m s))
    (hR : T.IsKinOnRing m s R)
    (hcoc : ∀ r ∈ Icc (T.pl.tIn m) s, ∀ t' ∈ Icc (T.pl.tIn m) s,
      IsUnit (T.pl.Phi m r (T.pl.tIn m)) ∧
      T.pl.Phi m t' r = (T.pl.Phi m t' (T.pl.tIn m)).comp
        (Ring.inverse (T.pl.Phi m r (T.pl.tIn m))))
    (hH2 : ∀ u ∈ Icc (T.pl.tIn m) s, T.pl.H2m m u) :
    (∀ t ∈ Icc (T.pl.tIn m) s, HasDerivWithinAt (fun τ ↦ T.pl.Phi m τ (T.pl.tIn m))
        (((T.nbg m t).D t).comp (T.pl.Phi m t (T.pl.tIn m))) (Icc (T.pl.tIn m) s) t) ∧
    T.pl.Phi m (T.pl.tIn m) (T.pl.tIn m) = ContinuousLinearMap.id ℝ R2 ∧
    (∀ u ∈ Icc (T.pl.tIn m) s, IsUnit (T.pl.Phi m u (T.pl.tIn m))) ∧
    (∀ t ∈ Icc (T.pl.tIn m) s, ∀ u ∈ Icc (T.pl.tIn m) s,
        T.pl.Phi m t u = (T.pl.Phi m t (T.pl.tIn m)).comp
          (Ring.inverse (T.pl.Phi m u (T.pl.tIn m)))) ∧
    (∀ t ∈ Icc (T.pl.tIn m) s, ∀ u ∈ Icc (T.pl.tIn m) s, ‖T.pl.Phi m t u‖ ≤ 10 / T.pl.psi0 m) := by
  have hflow := K7_phi_isLinPropagator_ring T m s R hR
  have ha : T.pl.tIn m ∈ Icc (T.pl.tIn m) s := ⟨le_rfl, hab⟩
  refine ⟨fun t ht ↦ hflow.eqn _ ha t ht, hflow.init _ ha, fun u hu ↦ (hcoc u hu u hu).1,
    fun t ht u hu ↦ (hcoc u hu t ht).2, fun t ht u hu ↦ (hH2 s ⟨hab, le_rfl⟩).1 u hu t ht⟩

/-- For dual transported `ξ` and `s' = D s + w`, `⟪ξ, s⟫` changes by `∫ ⟪ξ, w⟫`. -/
private theorem row11_Lnode_parked_ring_s_ba_1_aux_pairing (D : ℝ → (R2 →L[ℝ] R2)) (ξ s w : ℝ → R2)
    (a a' b : ℝ) (ha' : a' ∈ Icc a b)
    (hξ : Tower.IsDualTransported D (Icc a b) ξ)
    (hs : ∀ t ∈ Icc a' b, HasDerivWithinAt s (D t (s t) + w t) (Icc a' b) t)
    (hw : IntervalIntegrable w volume a' b) :
    ∀ t ∈ Icc a' b, inner ℝ (ξ t) (s t) - inner ℝ (ξ a') (s a') = ∫ u in a'..t,
      inner ℝ (ξ u) (w u) := by
  intro t ht
  have hab : a' ≤ b := ha'.2
  have hI : Icc a' b ⊆ Icc a b := Icc_subset_Icc_left ha'.1
  have hξ' : ∀ τ ∈ Icc a' b, HasDerivWithinAt ξ (-(ContinuousLinearMap.adjoint (D τ)) (ξ τ))
      (Icc a' b) τ :=
    fun τ hτ ↦ (hξ τ (hI hτ)).mono hI
  have hf : ∀ τ ∈ Icc a' b, HasDerivWithinAt (fun τ ↦ inner ℝ (ξ τ) (s τ)) (inner ℝ (ξ τ) (w τ))
      (Icc a' b) τ := by
    intro τ hτ
    have h1 := (hξ' τ hτ).inner ℝ (hs τ hτ)
    refine h1.congr_deriv ?_
    rw [inner_add_right, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
    ring
  have hξc : ContinuousOn ξ (Icc a' b) := fun τ hτ ↦ (hξ' τ hτ).continuousWithinAt
  have hfc : ContinuousOn (fun τ ↦ inner ℝ (ξ τ) (s τ)) (Icc a' b) :=
    fun τ hτ ↦ (hf τ hτ).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc a' b)).exists_bound_of_continuousOn hξc
  have hsub : uIcc a' t ⊆ uIcc a' b := by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2
  have hw_t : IntervalIntegrable w volume a' t := hw.mono_set hsub
  have hint : IntervalIntegrable (fun u ↦ inner ℝ (ξ u) (w u)) volume a' t := by
    refine (hw_t.norm.const_mul C).mono_fun' ?_ ?_
    · have hmξ : AEStronglyMeasurable ξ (volume.restrict (uIoc a' t)) := by
        rw [uIoc_of_le ht.1]
        exact (hξc.mono (Ioc_subset_Icc_self.trans
            (Icc_subset_Icc_right ht.2))).aestronglyMeasurable
          measurableSet_Ioc
      exact hmξ.inner (𝕜 := ℝ) hw_t.def'.aestronglyMeasurable
    · rw [uIoc_of_le ht.1]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hC u ⟨hu.1.le, hu.2.trans ht.2⟩) (norm_nonneg _))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
    (hfc.mono (Icc_subset_Icc_right ht.2))
    (fun x hx ↦ ((hf x ⟨hx.1.le, hx.2.le.trans ht.2⟩).hasDerivAt
      (Icc_mem_nhds hx.1 (hx.2.trans_le ht.2))).hasDerivWithinAt) hint
  rw [hftc]

/-- For dual transported `ξ` and `s' = D s + w`, `|⟪ξ, s⟫| ≤ |⟪ξ, s⟫(a')| + ∫ |⟪ξ, w⟫|`. -/
private theorem row11_Lnode_parked_ring_s_ba_1_aux_pairing_le (D : ℝ → (R2 →L[ℝ] R2))
    (ξ s w : ℝ → R2)
    (a a' b : ℝ) (ha' : a' ∈ Icc a b)
    (hξ : Tower.IsDualTransported D (Icc a b) ξ)
    (hs : ∀ t ∈ Icc a' b, HasDerivWithinAt s (D t (s t) + w t) (Icc a' b) t)
    (hw : IntervalIntegrable w volume a' b) :
    ∀ t ∈ Icc a' b, |inner ℝ (ξ t) (s t)| ≤ |inner ℝ (ξ a') (s a')| + ∫ u in a'..t,
      |inner ℝ (ξ u) (w u)| := by
  intro t ht
  have h := row11_Lnode_parked_ring_s_ba_1_aux_pairing D ξ s w a a' b ha' hξ hs hw t ht
  have e : inner ℝ (ξ t) (s t) = inner ℝ (ξ a') (s a') + ∫ u in a'..t, inner ℝ (ξ u) (w u) := by
    linarith
  rw [e]
  refine (abs_add_le _ _).trans ?_
  gcongr
  exact intervalIntegral.abs_integral_le_integral_abs ht.1

/-- The inverse of an invertible propagator solves `(Φ⁻¹)' = -Φ⁻¹ D`. -/
private theorem row11_Lnode_parked_ring_s_ba_1_aux_inv_deriv (D : ℝ → (R2 →L[ℝ] R2))
    (Φ : ℝ → ℝ → (R2 →L[ℝ] R2)) (a b : ℝ)
    (hΦa : ∀ t ∈ Icc a b, HasDerivWithinAt (fun τ ↦ Φ τ a) ((D t).comp (Φ t a)) (Icc a b) t)
    (hunit : ∀ u ∈ Icc a b, IsUnit (Φ u a)) :
    ∀ u ∈ Icc a b, HasDerivWithinAt (fun τ ↦ Ring.inverse (Φ τ a))
      (-((Ring.inverse (Φ u a)).comp (D u))) (Icc a b) u := by
  intro u hu
  obtain ⟨x, hx⟩ := hunit u hu
  have h0 := hasFDerivAt_ringInverse (𝕜 := ℝ) x
  rw [hx] at h0
  have h1 := h0.comp_hasDerivWithinAt u (hΦa u hu)
  refine h1.congr_deriv ?_
  rw [neg_apply, ContinuousLinearMap.mulLeftRight_apply, ← hx, Ring.inverse_unit]
  congr 1
  change (↑x⁻¹ : R2 →L[ℝ] R2) * (D u * ↑x) * ↑x⁻¹ = ↑x⁻¹ * D u
  rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]

/-- Duhamel formula: `s(t) = Φ(t, a') s(a') + ∫ Φ(t, u) w(u) du` for `s' = D s + w`. -/
private theorem row11_Lnode_parked_ring_s_ba_1_aux_duhamel (D : ℝ → (R2 →L[ℝ] R2))
    (Φ : ℝ → ℝ → (R2 →L[ℝ] R2)) (s w : ℝ → R2)
    (a a' b : ℝ) (ha' : a' ∈ Icc a b)
    (hΦa : ∀ t ∈ Icc a b, HasDerivWithinAt (fun τ ↦ Φ τ a) ((D t).comp (Φ t a)) (Icc a b) t)
    (hunit : ∀ u ∈ Icc a b, IsUnit (Φ u a))
    (hcoc : ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, Φ t u = (Φ t a).comp (Ring.inverse (Φ u a)))
    (hs : ∀ t ∈ Icc a' b, HasDerivWithinAt s (D t (s t) + w t) (Icc a' b) t)
    (hw : IntervalIntegrable w volume a' b) :
    ∀ t ∈ Icc a' b, s t = Φ t a' (s a') + ∫ u in a'..t, Φ t u (w u) := by
  intro t ht
  have hI : Icc a' b ⊆ Icc a b := Icc_subset_Icc_left ha'.1
  have htI : t ∈ Icc a b := hI ht
  have hΨ : ∀ u ∈ Icc a' b, HasDerivWithinAt (fun τ ↦ Ring.inverse (Φ τ a))
      (-((Ring.inverse (Φ u a)).comp (D u))) (Icc a' b) u :=
    fun u hu ↦ (row11_Lnode_parked_ring_s_ba_1_aux_inv_deriv D Φ a b hΦa hunit u (hI hu)).mono hI
  have hy : ∀ u ∈ Icc a' b, HasDerivWithinAt (fun τ ↦ (Ring.inverse (Φ τ a)) (s τ))
      ((Ring.inverse (Φ u a)) (w u)) (Icc a' b) u := by
    intro u hu
    have h := (hΨ u hu).clm_apply (hs u hu)
    refine h.congr_deriv ?_
    simp only [neg_apply, ContinuousLinearMap.coe_comp, Function.comp_apply, map_add]
    abel
  have hΨc : ContinuousOn (fun τ ↦ Ring.inverse (Φ τ a)) (Icc a' b) :=
    fun u hu ↦ (hΨ u hu).continuousWithinAt
  have hyc : ContinuousOn (fun τ ↦ (Ring.inverse (Φ τ a)) (s τ)) (Icc a' b) :=
    fun u hu ↦ (hy u hu).continuousWithinAt
  obtain ⟨K, hK⟩ := (isCompact_Icc : IsCompact (Icc a' b)).exists_bound_of_continuousOn hΨc
  have hsub : uIcc a' t ⊆ uIcc a' b := by
    rw [uIcc_of_le ht.1, uIcc_of_le ha'.2]; exact Icc_subset_Icc_right ht.2
  have hw_t : IntervalIntegrable w volume a' t := hw.mono_set hsub
  have hΨw : IntervalIntegrable (fun u ↦ (Ring.inverse (Φ u a)) (w u)) volume a' t := by
    refine (hw_t.norm.const_mul K).mono_fun' ?_ ?_
    · have hmΨ : AEStronglyMeasurable (fun τ ↦ Ring.inverse (Φ τ a))
          (volume.restrict (uIoc a' t)) := by
        rw [uIoc_of_le ht.1]
        exact (hΨc.mono (Ioc_subset_Icc_self.trans
            (Icc_subset_Icc_right ht.2))).aestronglyMeasurable
          measurableSet_Ioc
      exact Continuous.comp_aestronglyMeasurable₂ (g := fun (L : R2 →L[ℝ] R2) (v : R2) ↦ L v)
        isBoundedBilinearMap_apply.continuous hmΨ hw_t.def'.aestronglyMeasurable
    · rw [uIoc_of_le ht.1]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact ((Ring.inverse (Φ u a)).le_opNorm (w u)).trans
        (mul_le_mul_of_nonneg_right (hK u ⟨hu.1.le, hu.2.trans ht.2⟩) (norm_nonneg _))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
    (hyc.mono (Icc_subset_Icc_right ht.2))
    (fun x hx ↦ ((hy x ⟨hx.1.le, hx.2.le.trans ht.2⟩).hasDerivAt
      (Icc_mem_nhds hx.1 (hx.2.trans_le ht.2))).hasDerivWithinAt) hΨw
  obtain ⟨x, hx⟩ := hunit t htI
  have hid : (Φ t a).comp (Ring.inverse (Φ t a)) = ContinuousLinearMap.id ℝ R2 := by
    rw [← hx, Ring.inverse_unit]; exact Units.mul_inv x
  have hst : s t = Φ t a ((Ring.inverse (Φ t a)) (s t)) := by
    have := congrArg (fun L : R2 →L[ℝ] R2 ↦ L (s t)) hid
    simpa using this.symm
  have hyt : (Ring.inverse (Φ t a)) (s t) = (Ring.inverse (Φ a' a)) (s a') + ∫ u in a'..t,
      (Ring.inverse (Φ u a)) (w u) := by
    rw [hftc]; abel
  rw [hst, hyt, map_add, ← ContinuousLinearMap.intervalIntegral_comp_comm (Φ t a) hΨw]
  congr 1
  · rw [hcoc t htI a' ha']; rfl
  · refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le ht.1] at hu
    rw [hcoc t htI u (hI ⟨hu.1, hu.2.trans ht.2⟩)]; rfl

/-- From Duhamel with `‖Φ‖ ≤ M`: `‖s(t)‖ ≤ M ‖s(a')‖ + M ∫ ‖w‖`. -/
private theorem row11_Lnode_parked_ring_s_ba_1_aux_duhamel_le (D : ℝ → (R2 →L[ℝ] R2))
    (Φ : ℝ → ℝ → (R2 →L[ℝ] R2)) (s w : ℝ → R2)
    (a a' b M : ℝ) (ha' : a' ∈ Icc a b)
    (hΦa : ∀ t ∈ Icc a b, HasDerivWithinAt (fun τ ↦ Φ τ a) ((D t).comp (Φ t a)) (Icc a b) t)
    (hunit : ∀ u ∈ Icc a b, IsUnit (Φ u a))
    (hcoc : ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, Φ t u = (Φ t a).comp (Ring.inverse (Φ u a)))
    (hM : ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, ‖Φ t u‖ ≤ M)
    (hs : ∀ t ∈ Icc a' b, HasDerivWithinAt s (D t (s t) + w t) (Icc a' b) t)
    (hw : IntervalIntegrable w volume a' b) :
    ∀ t ∈ Icc a' b, ‖s t‖ ≤ M * ‖s a'‖ + M * ∫ u in a'..t, ‖w u‖ := by
  intro t ht
  have hI : Icc a' b ⊆ Icc a b := Icc_subset_Icc_left ha'.1
  have htI : t ∈ Icc a b := hI ht
  have hduh := row11_Lnode_parked_ring_s_ba_1_aux_duhamel D Φ s w a a' b ha' hΦa hunit
      hcoc hs hw t ht
  have hsub : uIcc a' t ⊆ uIcc a' b := by
    rw [uIcc_of_le ht.1, uIcc_of_le ha'.2]; exact Icc_subset_Icc_right ht.2
  have hw_t : IntervalIntegrable w volume a' t := hw.mono_set hsub
  have hbound : ‖∫ u in a'..t, Φ t u (w u)‖ ≤ M * ∫ u in a'..t, ‖w u‖ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1
        (Filter.Eventually.of_forall fun u hu ↦ ?_) (hw_t.norm.const_mul M)
    exact ((Φ t u).le_opNorm (w u)).trans
      (mul_le_mul_of_nonneg_right (hM t htI u (hI ⟨hu.1.le, hu.2.trans ht.2⟩)) (norm_nonneg _))
  rw [hduh]
  refine (norm_add_le _ _).trans (add_le_add ?_ hbound)
  exact ((Φ t a').le_opNorm (s a')).trans
      (mul_le_mul_of_nonneg_right (hM t htI a' ha') (norm_nonneg _))

/-- The node separation of a parked layer grows at most like `(10/ψ₀)(‖δ(t_in(m + 1))‖ + ∫ ‖w‖)`. -/
private theorem row11_Lnode_parked_ring_s_ba_1_aux_sep {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr)
    (m : ℕ) (s : ℝ) (w : ℝ → R2) (hIn : T.pl.tIn m ≤ T.pl.tIn (m + 1)) (hs : T.pl.tIn (m + 1) ≤ s)
    (hΦa : ∀ t ∈ Icc (T.pl.tIn m) s, HasDerivWithinAt (fun τ ↦ T.pl.Phi m τ (T.pl.tIn m))
      (((T.nbg m t).D t).comp (T.pl.Phi m t (T.pl.tIn m))) (Icc (T.pl.tIn m) s) t)
    (hunit : ∀ u ∈ Icc (T.pl.tIn m) s, IsUnit (T.pl.Phi m u (T.pl.tIn m)))
    (hcoc : ∀ t ∈ Icc (T.pl.tIn m) s, ∀ u ∈ Icc (T.pl.tIn m) s,
      T.pl.Phi m t u = (T.pl.Phi m t (T.pl.tIn m)).comp (Ring.inverse (T.pl.Phi m u (T.pl.tIn m))))
    (hH2 : T.pl.H2m m s)
    (hsODE : ∀ u ∈ Icc (T.pl.tIn (m + 1)) s,
      HasDerivWithinAt (T.sepVec m) ((T.nbg m u).D u (T.sepVec m u) + w u)
        (Icc (T.pl.tIn (m + 1)) s) u)
    (hw : IntervalIntegrable w MeasureTheory.volume (T.pl.tIn (m + 1)) s) :
    ∀ u ∈ Icc (T.pl.tIn (m + 1)) s,
      ‖T.sepVec m u‖ ≤ (10 / T.pl.psi0 m) *
        (‖T.sepVec m (T.pl.tIn (m + 1))‖ + ∫ r in (T.pl.tIn (m + 1))..u, ‖w r‖) := by
  intro u hu
  have h := row11_Lnode_parked_ring_s_ba_1_aux_duhamel_le (fun t ↦ (T.nbg m t).D t)
      (T.pl.Phi m) (T.sepVec m) w
    (T.pl.tIn m) (T.pl.tIn (m + 1)) s (10 / T.pl.psi0 m) ⟨hIn, hs⟩ hΦa hunit hcoc
    (fun t ht r hr ↦ hH2.1 r hr t ht) hsODE hw u hu
  rw [mul_add]; exact h

/-- The phase offset `⟪ξ_m, δ⟫` of a parked layer changes by at most `∫ |⟪ξ_m, w⟫|`. -/
private theorem row11_Lnode_parked_ring_s_ba_1_aux_sep_normal {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr)
    (m : ℕ) (s : ℝ) (w : ℝ → R2) (hIn : T.pl.tIn m ≤ T.pl.tIn (m + 1)) (hs : T.pl.tIn (m + 1) ≤ s)
    (hξ : Tower.IsDualTransported (fun u ↦ (T.nbg m u).D u) (Icc (T.pl.tIn m) s) (T.pl.xi m))
    (hsODE : ∀ u ∈ Icc (T.pl.tIn (m + 1)) s,
      HasDerivWithinAt (T.sepVec m) ((T.nbg m u).D u (T.sepVec m u) + w u)
        (Icc (T.pl.tIn (m + 1)) s) u)
    (hw : IntervalIntegrable w MeasureTheory.volume (T.pl.tIn (m + 1)) s) :
    ∀ u ∈ Icc (T.pl.tIn (m + 1)) s,
      |inner ℝ (T.pl.xi m u) (T.sepVec m u)| ≤
          |inner ℝ (T.pl.xi m (T.pl.tIn (m + 1))) (T.sepVec m (T.pl.tIn (m + 1)))| +
        ∫ r in (T.pl.tIn (m + 1))..u, |inner ℝ (T.pl.xi m r) (w r)| :=
  row11_Lnode_parked_ring_s_ba_1_aux_pairing_le (fun u ↦ (T.nbg m u).D u) (T.pl.xi m) (T.sepVec m) w
    (T.pl.tIn m) (T.pl.tIn (m + 1)) s ⟨hIn, hs⟩ hξ hsODE hw

set_option maxHeartbeats 1600000 in
-- 729103 heartbeats: 73 `linarith`, 27 `positivity`, 10 `simp`; 676-line proof, 45-line statement
/-- Row 11 for a parked layer: under the row hypotheses, with bounded shear, the node near the
centre up to the next insertion and the next node close, the parked layer `m` satisfies `Lnode` from
its insertion to `s`. -/
theorem row11_Lnode_parked_ring (g : RingGeom) (κc : ℝ) (Pr : Layer.Profiles) (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) :
    ∀ (Cr Cd Cgh : ℝ → ℝ), (∀ β, 0 < β → β ≤ 1 / 80 →
      |Cd β| + 2 * |Cr β| + |CshRingOf g K hK Pr β (Cr β) χ₀ hχ| + 6 ≤ Cgh β) →
    ∃ thr : ℝ → ℝ, ∀ (T : Tower.TowerData g κc Pr) (Cg : ℝ → ℝ) (k m : ℕ), 1 ≤ m → m + 1 ≤ k →
    ∀ (s : ℝ), T.pl.tIn m ≤ s →
    T.pl.tIn m ≤ T.pl.tIn (m + 1) → 0 ≤ T.pl.tIn (m + 1) →
    (0 < (T.pl.P m).β ∧ (T.pl.P m).β ≤ 1 / 80) → thr (T.pl.P m).β ≤ T.pl.N m →
    thr (T.pl.P (m + 1)).β ≤ T.pl.N (m + 1) →
    (∀ β, Cr β ≤ Cg β) → T.gaugeL Cg m ≤ T.pl.N m ^ ((T.pl.P m).β / 4) →
    T.gaugeL Cg 1 ≤ T.pl.N 1 ^ ((T.pl.P 1).β / 4) →
    (∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m s)), T.IsKinOnRing m s R →
      (∃ Kc : Layer.S4Const, Layer.RecipeHyp (T.pl.P m) R Kc (T.pl.N (m - 1)) (Cr (T.pl.P m).β)) →
      (∃ ε : ℝ, ε ≤ 1e-5 ∧ Layer.DressHyp R ε) →
      Tower.IsDualTransported (fun u ↦ (T.nbg m u).D u) (Icc (T.pl.tIn m) s) (T.pl.xi m) →
      T.StageSizesAtRing K hK χ₀ hχ Cr m s → (∀ u ∈ Icc (T.pl.tIn m) s, T.pl.H2m m u) →
      ContinuousOn (fun u ↦ Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ u 0)
        (Icc (T.pl.tIn m) s) →
      (∀ u ∈ Icc (T.pl.tIn m) s,
        ∀ x ∈ Metric.closedBall (0 : R2) (2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)),
        DifferentiableAt ℝ (T.Vlt m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T.Vlt m u)) x ∧
        ‖fderiv ℝ (T.Vlt m u) x‖ ≤ 4 * T.gaugeL Cr m ^ 2 ∧ ‖fderiv ℝ (fderiv ℝ (T.Vlt m u)) x‖ ≤
          8 * T.gaugeL Cr m ^ 3) →
      (∀ u ∈ Icc (T.pl.tIn (m + 1)) s, ‖T.nodeRel m u‖ ≤ T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)) →
      T.NodeKinematics k s → (∀ u ∈ Icc (T.pl.tIn m) s, T.muBar u ≤ 7e-9) →
      (∀ u ∈ Icc 0 s, T.dTot 0 u ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1) →
      (T.pl.tIn (m + 1) ≤ s →
        ‖T.sepVec m (T.pl.tIn (m + 1))‖ ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cd m ∧
        |inner ℝ (T.pl.xi m (T.pl.tIn (m + 1))) (T.sepVec m (T.pl.tIn (m + 1)))| ≤
            T.pl.N m ^ (-1 + (T.pl.P m).β) * T.gaugeL Cd m) →
      T.pl.t m ≤ T.pl.tIn (m + 1) → T.pl.t (m + 1) ≤ s → s - T.pl.tIn m ≤ 2 * Real.log (T.pl.N m) →
      (Real.exp 1 ≤ T.pl.N m ∧ 1 ≤ T.gaugeL Cr m ∧ 0 < T.pl.sigmaFlat m ∧
            1 ≤ T.pl.sigmaFlat m * T.pl.N m ∧ 0 < T.pl.psi0 m ∧
        T.pl.sigmaFlat m ≤ 6 * T.pl.N m ^ ((T.pl.P m).β / 2) * T.gaugeL Cr m ∧
            (T.pl.psi0 m)⁻¹ ≤ T.gaugeL Cr m) →
      (∀ r ∈ Icc (T.pl.tIn m) s, ∀ t' ∈ Icc (T.pl.tIn m) s,
        IsUnit (T.pl.Phi m r (T.pl.tIn m)) ∧
        T.pl.Phi m t' r = (T.pl.Phi m t' (T.pl.tIn m)).comp
            (Ring.inverse (T.pl.Phi m r (T.pl.tIn m)))) →
      (∀ u ∈ Icc (T.pl.tIn (m + 1)) s, |T.pl.Omega m u| ≤ 3.3 * T.pl.sigmaFlat m) →
      (∀ u ∈ Icc (T.pl.tIn m) (T.pl.tIn (m + 1)), ‖T.nodeRel m u‖ ≤
            T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cgh m) →
      (∀ u ∈ Icc (T.pl.tIn (m + 1)) s, ‖T.nodeRel (m + 1) u‖ ≤ T.pl.N m ^ (-2 + 2 * T.betaL m)) →
      T.Lnode Cgh m (T.pl.tIn m) s) := by
  intro Cr Cd Cgh hF
  refine ⟨fun β ↦ if hb : 0 < β then
      max (max (Real.exp (max 100 |CshRingOf g K hK Pr β (Cr β) χ₀ hχ|)) (2 / g.r₀ + 1))
        (max
          (max (Classical.choose (Layer.polylog_absorb 208 (4 * |Cr β| + 1)
            (β / 4) (by positivity)))
                  (Classical.choose (Layer.polylog_absorb 312
                    (|CshRingOf g K hK Pr β (Cr β) χ₀ hχ| + 2 * |Cr β| + 3)
                    (β / 4) (by positivity))))
             (Classical.choose (Layer.polylog_absorb 80000 (|Cd β| + 2 * |Cr β| +
               |CshRingOf g K hK Pr β (Cr β) χ₀ hχ| + 5) (β / 4)
               (by positivity))))
    else 0, ?_⟩
  intro T Cg k m hm hmk s hs htin h0 hβ hthr _hthr1 _ hGq _hGq1 R hkin hRH hdress hxiT hsz hH2 _
      hV hcont9 hNK _ _
    hdat hpark _ hlife hGA hPhi hΩm hpre hchild
  have hm0 : m ≠ 0 := by omega
  simp only [dite_eq_left hβ.1] at hthr
  set Csh : ℝ := CshRingOf g K hK Pr (T.pl.P m).β (Cr (T.pl.P m).β) χ₀ hχ
  have hNm : T.pl.N m = (T.pl.P m).N := by simp [Tower.TowerData.N, hm0]
  obtain ⟨hNe, hG1, hσ0, hσN, _, hσle, hψ0le⟩ := hGA
  have hNpos : 0 < T.pl.N m := lt_of_lt_of_le (Real.exp_pos 1) hNe
  have hN1 : 1 ≤ T.pl.N m := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hthrA := ((le_max_left _ _).trans (le_max_left _ _)).trans hthr
  have hthrR : 2 / g.r₀ + 1 ≤ T.pl.N m := ((le_max_right _ _).trans (le_max_left _ _)).trans hthr
  have hthrP1 := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hthr)
  have hthrP2 := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hthr)
  have hthrP3 := (le_max_right _ _).trans ((le_max_right _ _).trans hthr)
  have hlog : max 100 |Csh| ≤ Real.log (T.pl.N m) := by
    have h := Real.log_le_log (Real.exp_pos _) hthrA
    rwa [Real.log_exp] at h
  have hL60 : 100 ≤ Real.log (T.pl.N m) := (le_max_left _ _).trans hlog
  have hLC : |Csh| ≤ Real.log (T.pl.N m) := (le_max_right _ _).trans hlog
  have hL1 : 1 ≤ Real.log (T.pl.N m) := by linarith
  have hL3 : 3 ≤ Real.log (T.pl.N m) := by linarith
  set L : ℝ := Real.log (T.pl.N m) with hLdef
  have hL0 : 0 ≤ L := by linarith
  have hpoly1 : 208 * L ^ (4 * |Cr (T.pl.P m).β| + 1) ≤ T.pl.N m ^ ((T.pl.P m).β / 4) :=
    Classical.choose_spec (Layer.polylog_absorb 208 (4 * |Cr (T.pl.P m).β| + 1) ((T.pl.P m).β / 4)
      (by linarith [hβ.1])) _ hthrP1
  have hpoly2 : 312 * L ^ (|Csh| + 2 * |Cr (T.pl.P m).β| + 3) ≤ T.pl.N m ^ ((T.pl.P m).β / 4) :=
    Classical.choose_spec (Layer.polylog_absorb 312 (|Csh| + 2 * |Cr (T.pl.P m).β| + 3)
      ((T.pl.P m).β / 4) (by linarith [hβ.1])) _ hthrP2
  have hpoly3 : 80000 * L ^ (|Cd (T.pl.P m).β| + 2 * |Cr (T.pl.P m).β| + |Csh| + 5) ≤
      T.pl.N m ^ ((T.pl.P m).β / 4) :=
    Classical.choose_spec (Layer.polylog_absorb 80000 (|Cd (T.pl.P m).β| +
      2 * |Cr (T.pl.P m).β| + |Csh| + 5) ((T.pl.P m).β / 4)
      (by linarith [hβ.1])) _ hthrP3
  have hGr : T.gaugeL Cr m = L ^ (Cr (T.pl.P m).β) := by
    simp [Tower.TowerData.gaugeL, Layer.LayerParams.gauge, hNm, hLdef]
  have hGh : T.gaugeL Cgh m = L ^ (Cgh (T.pl.P m).β) := by
    simp [Tower.TowerData.gaugeL, Layer.LayerParams.gauge, hNm, hLdef]
  have hGd : T.gaugeL Cd m = L ^ (Cd (T.pl.P m).β) := by
    simp [Tower.TowerData.gaugeL, Layer.LayerParams.gauge, hNm, hLdef]
  have hF' := hF (T.pl.P m).β hβ.1 hβ.2
  have hmonoL : ∀ a b : ℝ, a ≤ b → L ^ a ≤ L ^ b :=
    fun a b hab ↦ Real.rpow_le_rpow_of_exponent_le hL1 hab
  have hLpow0 : ∀ a : ℝ, 0 ≤ L ^ a := fun a ↦ Real.rpow_nonneg hL0 a
  have hG0 : 0 ≤ T.gaugeL Cr m := by linarith
  have hGh0 : 0 ≤ T.gaugeL Cgh m := by rw [hGh]; exact hLpow0 _
  have hGd0 : 0 ≤ T.gaugeL Cd m := by rw [hGd]; exact hLpow0 _
  set E : ℝ := |Cd (T.pl.P m).β| + 2 * |Cr (T.pl.P m).β| + |Csh| + 5 with hE
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hGhE : L * L ^ E ≤ T.gaugeL Cgh m := by
    rw [hGh, show L * L ^ E = L ^ (E + 1) by rw [Real.rpow_add_one (by linarith) E, mul_comm]]
    exact hmonoL _ _ (by linarith [hF', hE])
  have hGle : T.gaugeL Cr m ≤ L ^ |Cr (T.pl.P m).β| := by rw [hGr]; exact hmonoL _ _ (le_abs_self _)
  have hGdle : T.gaugeL Cd m ≤ L ^ |Cd (T.pl.P m).β| := by
    rw [hGd]; exact hmonoL _ _ (le_abs_self _)
  set A : ℝ := |Csh * L ^ Csh| + 3 with hA
  have hA3 : 3 ≤ A := by rw [hA]; linarith [abs_nonneg (Csh * L ^ Csh)]
  have hAabs : |Csh * L ^ Csh| ≤ A := by rw [hA]; linarith
  have hCA' : Csh * L ^ Csh ≤ A := (le_abs_self _).trans hAabs
  have hAle : A ≤ L ^ (|Csh| + 2) := by
    have h1 : |Csh * L ^ Csh| ≤ L ^ (|Csh| + 1) := by
      rw [abs_mul, abs_of_nonneg (hLpow0 _), Real.rpow_add_one (by linarith), mul_comm]
      exact mul_le_mul (hmonoL _ _ (le_abs_self _)) hLC (abs_nonneg _) (hLpow0 _)
    have h2 : (3 : ℝ) ≤ L ^ (|Csh| + 1) := by
      calc (3 : ℝ) ≤ L := hL3
        _ = L ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := hmonoL _ _ (by linarith [abs_nonneg Csh])
    calc A = |Csh * L ^ Csh| + 3 := hA
      _ ≤ 2 * L ^ (|Csh| + 1) := by linarith
      _ ≤ L * L ^ (|Csh| + 1) := mul_le_mul_of_nonneg_right (by linarith) (hLpow0 _)
      _ = L ^ (|Csh| + 2) := by
        rw [show |Csh| + 2 = (|Csh| + 1) + 1 by ring,
            Real.rpow_add_one (by linarith) (|Csh| + 1), mul_comm]
  have hCA : Csh * L ^ Csh ≤ T.gaugeL Cgh m := by
    refine hCA'.trans (hAle.trans ?_)
    rw [hGh]; exact hmonoL _ _
        (by linarith [abs_nonneg (Cd (T.pl.P m).β), abs_nonneg (Cr (T.pl.P m).β), hF'])
  obtain ⟨R'', hkin'', tv, hSO, hσ'', hΩ'', _, _, huL, hsmooth''⟩ := hsz
  have hxiN : ∀ u ∈ Icc (T.pl.tIn m) s, R''.xiN u = T.pl.xiN m u :=
    fun u hu ↦ (hkin''.xiN_eq u hu).symm
  have hv : ∀ u ∈ Icc (T.pl.tIn m) s, T.vNode m u = T.pl.uL m u (T.nodeRel m u) := fun u _ ↦ rfl
  have hxiHat : ∀ u, T.xiHat m u = (‖T.pl.xi m u‖)⁻¹ • T.pl.xi m u := fun u ↦ rfl
  have hownAll : T.pl.t m ≤ s → ∀ u ∈ Icc (T.pl.tIn m) s,
      ‖T.pl.uL m u (T.nodeRel m u)‖ ≤ Csh * L ^ Csh * T.pl.sigmaFlat m * T.pl.N m ^
        (-2 + 3 * (T.pl.P m).β / 2) ∧
      |inner ℝ (‖T.pl.xi m u‖⁻¹ • T.pl.xi m u) (T.pl.uL m u (T.nodeRel m u))| ≤
        Csh * L ^ Csh * T.pl.sigmaFlat m * T.pl.N m ^ (-2 + (T.pl.P m).β / 2) :=
    fun hT ↦ row11_Lnode_parked_ring_s_ba_2_aux_ownNodeValue K χ₀ T m hm0 s R'' tv Csh _ hSO
          (hσ'' hT) hxiN huL
  have hσ0' : 0 ≤ T.pl.sigmaFlat m := hσ0.le
  have hvel : T.pl.t m ≤ s → ∀ u ∈ Icc (T.pl.tIn m) s,
      ‖T.vNode m u‖ ≤ T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 3 / 2 * T.betaL m) * T.gaugeL Cgh m := by
    intro hT u hu
    rw [hv u hu]
    calc _ ≤ Csh * L ^ Csh * T.pl.sigmaFlat m * T.pl.N m ^
          (-2 + 3 * (T.pl.P m).β / 2) := (hownAll hT u hu).1
      _ = (Csh * L ^ Csh) * (T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 3 / 2 * T.betaL m)) := by
          simp only [Tower.TowerData.betaL]; ring_nf
      _ ≤ T.gaugeL Cgh m * (T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 3 / 2 * T.betaL m)) :=
          mul_le_mul_of_nonneg_right hCA (mul_nonneg hσ0' (Real.rpow_nonneg hNpos.le _))
      _ = _ := by ring
  have hveln : T.pl.t m ≤ s → ∀ u ∈ Icc (T.pl.tIn m) s, |inner ℝ (T.xiHat m u) (T.vNode m u)| ≤
      T.pl.sigmaFlat m * T.pl.N m ^ (-2 + T.betaL m / 2) * T.gaugeL Cgh m := by
    intro hT u hu
    rw [hv u hu, hxiHat u]
    calc _ ≤ Csh * L ^ Csh * T.pl.sigmaFlat m * T.pl.N m ^
          (-2 + (T.pl.P m).β / 2) := (hownAll hT u hu).2
      _ = (Csh * L ^ Csh) * (T.pl.sigmaFlat m * T.pl.N m ^ (-2 + T.betaL m / 2)) := by cas
      _ ≤ T.gaugeL Cgh m * (T.pl.sigmaFlat m * T.pl.N m ^ (-2 + T.betaL m / 2)) :=
          mul_le_mul_of_nonneg_right hCA (mul_nonneg hσ0' (Real.rpow_nonneg hNpos.le _))
      _ = _ := by ring
  have hveln' : T.pl.t m ≤ s → ∀ u ∈ Icc (T.pl.tIn m) s, |inner ℝ (T.xiHat m u) (T.vNode m u)| ≤
      T.pl.sigmaFlat m * T.pl.N m ^ (-2 + T.betaL m) * T.gaugeL Cgh m := by
    intro hT u hu
    refine (hveln hT u hu).trans ?_
    have hexp : T.pl.N m ^ (-2 + T.betaL m / 2) ≤ T.pl.N m ^ (-2 + T.betaL m) := by
      simp only [Tower.TowerData.betaL]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hβ.1])
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hσ0') hGh0
  set N : ℝ := T.pl.N m
  set ρ : ℝ := N ^ (-2 + 9 / 4 * (T.pl.P m).β) with hρdef
  set Ne2 : ℝ := N ^ (-2 + 2 * (T.pl.P m).β) with hNe2def
  set G : ℝ := T.gaugeL Cr m
  set Gd : ℝ := T.gaugeL Cd m
  set σ : ℝ := T.pl.sigmaFlat m with hσdef
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hNpos _
  have hNe20 : 0 < Ne2 := Real.rpow_pos_of_pos hNpos _
  have hG1' : 1 ≤ G := hG1
  have hNe2ρ : Ne2 ≤ ρ := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hβ.1])
  have hβL : T.betaL m = (T.pl.P m).β := rfl
  obtain ⟨hΦa, -, hunit, hcoc', -⟩ :=
    row11_Lnode_parked_ring_s_pr_1_aux_Phi_props T m s hs R hkin hPhi hH2
  set w : ℝ → R2 := fun u ↦ T.Vlt (m + 1) u (T.nodeRel (m + 1) u) - T.Vlt m u (T.nodeRel m u) -
      (T.nbg m u).D u (T.sepVec m u)
    with hwdef
  have hsODE : ∀ u ∈ Icc (T.pl.tIn (m + 1)) s,
      HasDerivWithinAt (T.sepVec m) ((T.nbg m u).D u (T.sepVec m u) + w u)
        (Icc (T.pl.tIn (m + 1)) s) u := by
    intro u hu
    have h1 := hNK.nodes (m + 1) (by omega) u hu (h0.trans hu.1)
    have h2 := (hNK.nodes m (by omega) u ⟨htin.trans hu.1, hu.2⟩ (h0.trans hu.1)).mono
        (Icc_subset_Icc_left htin)
    have h := h1.sub h2
    have e : (T.node (m + 1) - T.node m) = T.sepVec m := by funext t; rfl
    have hval : (T.nbg m u).D u (T.sepVec m u) + w u = T.Vlt (m + 1) u (T.nodeRel (m + 1) u) -
        T.Vlt m u (T.nodeRel m u) := by
      cas
    rw [hval, ← e]; exact h
  have hVsucc : ∀ u x, T.Vlt (m + 1) u x = T.Vlt m u x + T.pl.uL m u x := by
    intro u x; unfold Tower.TowerData.Vlt; rw [Finset.sum_range_succ]; abel
  have hwsplit : ∀ u, w u =
      (T.Vlt m u (T.nodeRel (m + 1) u) - T.Vlt m u (T.nodeRel m u) -
        (T.nbg m u).D u (T.sepVec m u)) +
      T.pl.uL m u (T.nodeRel (m + 1) u) := by
    intro u; rw [hwdef]; simp only []; rw [hVsucc]; abel
  obtain ⟨Kc, hRH'⟩ := hRH
  have hNsmall : (T.pl.N m)⁻¹ ≤ g.r₀ / 2 := by
    rw [inv_le_comm₀ hNpos (by linarith [g.r₀_pos])]
    have : (g.r₀ / 2)⁻¹ = 2 / g.r₀ := by rw [inv_div]
    linarith [this ▸ hthrR]
  obtain ⟨-, hcw, hcD, -, hdiffv⟩ :=
    row11_Lnode_ring_s_unq_2_aux_cont K χ₀ T m s hNK (by omega) R'' hs htin h0 hβ.2 hN1
    hNsmall hRH'.wf (fun u hu ↦ (hsmooth'' u hu).2.2) huL
  have hsepC : ContinuousOn (T.sepVec m) (Icc (T.pl.tIn (m + 1)) s) :=
    fun u hu ↦ (hsODE u hu).continuousWithinAt
  have hrel : ∀ u, T.nodeRel m u + T.sepVec m u = T.nodeRel (m + 1) u := by
    intro u; unfold Tower.TowerData.nodeRel Tower.TowerData.sepVec; abel
  have hrel' : ∀ u, T.nodeRel (m + 1) u - T.nodeRel m u = T.sepVec m u := by
    intro u; unfold Tower.TowerData.nodeRel Tower.TowerData.sepVec; abel
  have huLsep : ∀ u ∈ Icc (T.pl.tIn (m + 1)) s,
      T.pl.uL m u (T.nodeRel (m + 1) u) =
        Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u (T.sepVec m u) := by
    intro u hu; rw [huL u ⟨htin.trans hu.1, hu.2⟩, hrel']
  have hwC : ContinuousOn w (Icc (T.pl.tIn (m + 1)) s) := by
    refine ((hcw.sub (hcD.clm_apply hsepC)).congr fun u hu ↦ ?_)
    simp only [Pi.sub_apply]
    rw [hwsplit u, huLsep u hu, ← hrel u]
    abel
  have hΩabs : ∀ u ∈ Icc (T.pl.tIn (m + 1)) s,
      |R''.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m s) (T.pl.N (m - 1))) (T.pl.P m).thetaSeed u| ≤
          9.9 * σ := by
    intro u hu
    have hu' : u ∈ Icc (T.pl.tIn m) s := ⟨htin.trans hu.1, hu.2⟩
    obtain ⟨εr, -, hD⟩ := hdress
    have hμi : |(T.nbg m s).imu u| ≤ 1e-7 := R1primeRowRing_above_s_pot_0_aux_imu _ hD hu'
    have hsgn : |Tower.TowerData.sgnAmp| = 1 := by norm_num [Tower.TowerData.sgnAmp]
    have h3 : |R''.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m s) (T.pl.N (m - 1)))
        (T.pl.P m).thetaSeed u| ≤ 3 * |T.pl.Omega m u| := by
      refine row11_Lnode_ring_s_unq_2_aux_conj _ _ _ hμi (abs_nonneg _) ?_
      exact Or.inl (by rw [hΩ'' hm u hu', abs_mul, abs_mul, hsgn, one_mul, Real.abs_exp])
    have := hΩm u hu
    rw [hσdef]; linarith
  set Cres : ℝ := Csh * L ^ Csh * σ * N ^ (-(3 * (T.pl.P m).β / 2)) with hCres
  have hres := row11_Lnode_parked_ring_s_ba_2_aux_residShear K χ₀ T m hm0 s htin
      R'' tv Csh _ hSO
  have hincr : T.pl.t m ≤ s → ∀ u ∈ Icc (T.pl.tIn (m + 1)) s, ‖T.sepVec m u‖ ≤ ρ →
      ‖T.pl.uL m u (T.nodeRel (m + 1) u) - T.pl.uL m u (T.nodeRel m u) +
          R''.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m s) (T.pl.N (m - 1)))
            (T.pl.P m).thetaSeed u •
            Layer.shearCLM (T.pl.xi m u) (T.sepVec m u)‖ ≤ Cres * ‖T.sepVec m u‖ := by
    intro hT
    exact row11_Lnode_parked_ring_s_ba_2_aux_ownIncrement K χ₀ T m s htin R'' _ Cres ρ
      (fun u hu δ hδ ↦ by have h := hres (hσ'' hT) hxiN hdiffv u hu δ hδ; rw [hCres]; exact h) huL
  have htay : ∀ u ∈ Icc (T.pl.tIn (m + 1)) s,
      ‖T.Vlt m u (T.nodeRel (m + 1) u) - T.Vlt m u (T.nodeRel m u) -
        (T.nbg m u).D u (T.sepVec m u)‖ ≤
        4 * G ^ 3 * ‖T.sepVec m u‖ ^ 2 := by
    refine row11_Lnode_parked_ring_s_ba_2_aux_taylorRem Cr T m s htin hV fun u hu ↦ ⟨?_, ?_⟩
    · exact (hcont9 u hu).trans (by linarith [hρ0.le])
    · have h := hchild u hu
      simp only [Tower.TowerData.betaL] at h
      exact h.trans (hNe2ρ.trans (by linarith [hρ0.le]))
  have hξ : ∀ u ∈ Icc (T.pl.tIn m) s, (2 : ℝ) ^ (-(1 / 2 : ℝ)) * N ≤ ‖T.pl.xi m u‖ ∧
      ‖T.pl.xi m u‖ ≤ 6.5 * N / T.pl.psi0 m :=
    fun u hu ↦ (hH2 s ⟨hs, le_rfl⟩).2 u hu
  have hξ0 : ∀ u ∈ Icc (T.pl.tIn m) s, T.pl.xi m u ≠ 0 := by
    intro u hu
    have hp : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) * N := by positivity
    exact norm_pos_iff.1 (lt_of_lt_of_le hp (hξ u hu).1)
  have hξle : ∀ u ∈ Icc (T.pl.tIn m) s, ‖T.pl.xi m u‖ ≤ 6.5 * N * G := by
    intro u hu
    have h := (hξ u hu).2
    have hG : (T.pl.psi0 m)⁻¹ ≤ G := hψ0le
    calc ‖T.pl.xi m u‖ ≤ 6.5 * N / T.pl.psi0 m := h
      _ = 6.5 * N * (T.pl.psi0 m)⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ 6.5 * N * G := mul_le_mul_of_nonneg_left hG (by positivity)
  have hξge : ∀ u ∈ Icc (T.pl.tIn m) s, N / 2 ≤ ‖T.pl.xi m u‖ := by
    intro u hu
    have h := (hξ u hu).1
    have h2 : (1/2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by cega
    calc N / 2 = (1/2) * N := by ring
      _ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) * N := mul_le_mul_of_nonneg_right h2 hNpos.le
      _ ≤ _ := h
  have hinn : ∀ u ∈ Icc (T.pl.tIn m) s, ∀ v : R2,
      inner ℝ (T.pl.xi m u) v = ‖T.pl.xi m u‖ * inner ℝ (‖T.pl.xi m u‖⁻¹ • T.pl.xi m u) v := by
    intro u hu v
    rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hξ0 u hu)), one_mul]
  have hNpow : ∀ a b : ℝ, N ^ a * N ^ b = N ^ (a + b) := fun a b ↦ (Real.rpow_add hNpos a b).symm
  have hNmono : ∀ a b : ℝ, a ≤ b → N ^ a ≤ N ^ b :=
    fun a b h ↦ Real.rpow_le_rpow_of_exponent_le hN1 h
  have hN0 : ∀ a : ℝ, 0 ≤ N ^ a := fun a ↦ Real.rpow_nonneg hNpos.le a
  have hσG : σ ≤ 6 * N ^ ((T.pl.P m).β / 2) * G := hσle
  have hσ0'' : 0 ≤ σ := hσ0'
  have hA0 : 0 ≤ A := by linarith
  have hCshA : Csh * L ^ Csh * σ ≤ A * σ := mul_le_mul_of_nonneg_right hCA' hσ0''
  set M : ℝ := L ^ (|Cd (T.pl.P m).β| + |Cr (T.pl.P m).β| + |Csh| + 2) with hM
  have hM1 : 1 ≤ M := by rw [hM]; exact Real.one_le_rpow hL1 (by positivity)
  have hGM : G ≤ M :=
    hGle.trans (hmonoL _ _ (by linarith [abs_nonneg (Cd (T.pl.P m).β), abs_nonneg Csh]))
  have hGdM : Gd ≤ M :=
    hGdle.trans (hmonoL _ _ (by linarith [abs_nonneg (Cr (T.pl.P m).β), abs_nonneg Csh]))
  have hAGM : A * G ≤ M := by
    calc A * G ≤ L ^ (|Csh| + 2) * L ^ |Cr (T.pl.P m).β| := mul_le_mul hAle hGle hG0 (hLpow0 _)
      _ = L ^ (|Csh| + 2 + |Cr (T.pl.P m).β|) := by rw [← Real.rpow_add (by linarith)]
      _ ≤ M := hmonoL _ _ (by linarith [abs_nonneg (Cd (T.pl.P m).β)])
  have hGGdM : G * Gd ≤ M := by
    calc G * Gd ≤ L ^ |Cr (T.pl.P m).β| * L ^ |Cd (T.pl.P m).β| := mul_le_mul hGle hGdle
          hGd0 (hLpow0 _)
      _ = L ^ (|Cr (T.pl.P m).β| + |Cd (T.pl.P m).β|) := by rw [← Real.rpow_add (by linarith)]
      _ ≤ M := hmonoL _ _ (by linarith [abs_nonneg Csh])
  have hML : M * L ^ (|Cr (T.pl.P m).β| + 1) = L ^ (E - 2) := by
    rw [hM, ← Real.rpow_add (by linarith)]; congr 1; rw [hE]; ring
  have hG4 : G ^ 4 ≤ L ^ (4 * |Cr (T.pl.P m).β|) := by
    calc G ^ 4 ≤ (L ^ |Cr (T.pl.P m).β|) ^ 4 := by gcongr
      _ = L ^ (4 * |Cr (T.pl.P m).β|) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]; norm_num; ring_nf
  have hLG4 : 52 * L * G ^ 4 ≤ N ^ ((T.pl.P m).β / 4) := by
    calc 52 * L * G ^ 4 ≤ 208 * (L * L ^ (4 * |Cr (T.pl.P m).β|)) := by
          have := mul_le_mul_of_nonneg_left hG4 hL0; nlinarith [this,
              mul_nonneg hL0 (pow_nonneg hG0 4)]
      _ = 208 * L ^ (4 * |Cr (T.pl.P m).β| + 1) := by
        rw [Real.rpow_add_one (by linarith), mul_comm L]
      _ ≤ _ := hpoly1
  have hLAG2 : 78 * L * A * G ^ 2 ≤ N ^ ((T.pl.P m).β / 4) / 4 := by
    have h1 : A * G ^ 2 ≤ L ^ (|Csh| + 2) * L ^ (2 * |Cr (T.pl.P m).β|) := by
      have hG2 : G ^ 2 ≤ L ^ (2 * |Cr (T.pl.P m).β|) := by
        calc G ^ 2 ≤ (L ^ |Cr (T.pl.P m).β|) ^ 2 := by gcongr
          _ = L ^ (2 * |Cr (T.pl.P m).β|) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]; norm_num; ring_nf
      exact mul_le_mul hAle hG2 (sq_nonneg _) (hLpow0 _)
    have h2 : L * (L ^ (|Csh| + 2) * L ^ (2 * |Cr (T.pl.P m).β|)) =
        L ^ (|Csh| + 2 * |Cr (T.pl.P m).β| + 3) := by
      rw [← Real.rpow_add (by linarith), show |Csh| + 2 * |Cr (T.pl.P m).β| + 3 =
          (|Csh| + 2 + 2 * |Cr (T.pl.P m).β|) + 1 by ring,
        Real.rpow_add_one (by linarith), mul_comm L]
    calc 78 * L * A * G ^ 2 = 78 * (L * (A * G ^ 2)) := by ring
      _ ≤ 78 * (L * (L ^ (|Csh| + 2) * L ^ (2 * |Cr (T.pl.P m).β|))) := by gcongr
      _ = 78 * L ^ (|Csh| + 2 * |Cr (T.pl.P m).β| + 3) := by rw [h2]
      _ ≤ N ^ ((T.pl.P m).β / 4) / 4 := by linarith [hpoly2]
  obtain ⟨Qsep, hQsep⟩ : ∃ Qsep : ℝ, Qsep =
      10 * G * (Gd + 2 * L * (1 + 12 * (A * G) + 118.8 * (G * Gd + 3 * G))) := ⟨_, rfl⟩
  have hQsep0 : 0 ≤ Qsep := by rw [hQsep]; positivity
  have hQsepM : Qsep ≤ 9790 * L ^ (E - 2) := by
    have h1 : 1 + 12 * (A * G) + 118.8 * (G * Gd + 3 * G) ≤ 489 * M := by
      linarith [hM1, hAGM, hGGdM, hGM]
    have h2 : Gd + 2 * L * (1 + 12 * (A * G) + 118.8 * (G * Gd + 3 * G)) ≤ 979 * L * M := by
      have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * L)
      have h4 : M ≤ L * M := le_mul_of_one_le_left (by linarith) hL1
      linarith [hGdM, h3, h4]
    calc Qsep = 10 * G * (Gd + 2 * L * (1 + 12 * (A * G) + 118.8 * (G * Gd + 3 * G))) := hQsep
      _ ≤ 10 * L ^ |Cr (T.pl.P m).β| * (979 * L * M) :=
        mul_le_mul (by linarith only [hGle]) h2 (by positivity) (by positivity)
      _ = 9790 * (M * (L ^ |Cr (T.pl.P m).β| * L)) := by ring
      _ = 9790 * (M * L ^ (|Cr (T.pl.P m).β| + 1)) := by rw [Real.rpow_add_one (by linarith)]
      _ = 9790 * L ^ (E - 2) := by rw [hML]
  have hEm2 : L ^ (E - 2) ≤ L ^ E := hmonoL _ _ (by linarith)
  have hQbar : 2 * Qsep ≤ N ^ ((T.pl.P m).β / 4) := by
    linarith only [hQsepM, hEm2, hpoly3, hLpow0 E]
  have hQGh : L * Qsep ≤ T.gaugeL Cgh m := by
    have h1 : L * Qsep ≤ 9790 * L ^ (E - 1) := by
      calc L * Qsep ≤ L * (9790 * L ^ (E - 2)) := mul_le_mul_of_nonneg_left hQsepM hL0
        _ = 9790 * (L ^ (E - 2) * L) := by ring
        _ = 9790 * L ^ (E - 1) := by rw [← Real.rpow_add_one (by linarith)]; ring_nf
    have h2 : 9790 * L ^ (E - 1) ≤ L * L ^ E := by
      have hL2 : (9790 : ℝ) ≤ L ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ):ℝ) by norm_num, Real.rpow_natCast, sq]
        calc (9790 : ℝ) ≤ 100 * 100 := by norm_num
          _ ≤ L * L := mul_le_mul hL60 hL60 (by norm_num) hL0
      calc 9790 * L ^ (E - 1) ≤
            L ^ (2 : ℝ) * L ^ (E - 1) := mul_le_mul_of_nonneg_right hL2 (hLpow0 _)
        _ = L ^ (E + 1) := by rw [← Real.rpow_add (by linarith)]; ring_nf
        _ = L * L ^ E := by rw [Real.rpow_add_one (by linarith), mul_comm]
    exact h1.trans (h2.trans hGhE)
  have hNmul : ∀ a : ℝ, N * N ^ a = N ^ (a + 1) := fun a ↦ by
    rw [Real.rpow_add_one hNpos.ne', mul_comm]
  have hρ2 : ρ ^ 2 = N ^ (-4 + 9 / 2 * (T.pl.P m).β) := by
    rw [hρdef, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; push_cast; ring
  have hρNe : ρ = Ne2 * N ^ ((T.pl.P m).β / 4) := by rw [hρdef, hNe2def, hNpow]; congr 1; ring
  have t1 : 52 * L * G ^ 4 * (N * ρ ^ 2) ≤ N ^ (-1 + 3 / 2 * (T.pl.P m).β) := by
    have e : N * ρ ^ 2 = N ^ (-3 + 9 / 2 * (T.pl.P m).β) := by rw [hρ2, hNmul]; congr 1; ring
    rw [e]
    calc 52 * L * G ^ 4 * N ^ (-3 + 9 / 2 * (T.pl.P m).β) ≤
          N ^ ((T.pl.P m).β / 4) * N ^ (-3 + 9 / 2 * (T.pl.P m).β) :=
          mul_le_mul_of_nonneg_right hLG4 (hN0 _)
      _ = N ^ ((T.pl.P m).β / 4 + (-3 + 9 / 2 * (T.pl.P m).β)) := hNpow _ _
      _ ≤ _ := hNmono _ _ (by linarith [hβ.2])
  have t2 : 13 * L * A * G * σ * (N * N ^ (-(3 * (T.pl.P m).β / 2)) * ρ) ≤
      N ^ (-1 + 3 / 2 * (T.pl.P m).β) / 4 := by
    have e : N * N ^ (-(3 * (T.pl.P m).β / 2)) * ρ = N ^ (-1 + 3 / 4 * (T.pl.P m).β) := by
      rw [hNmul, hρdef, hNpow]; congr 1; ring
    rw [e]
    have h1 : 13 * L * A * G * σ ≤ 78 * L * A * G ^ 2 * N ^ ((T.pl.P m).β / 2) := by
      have := mul_le_mul_of_nonneg_left hσG (by positivity : (0 : ℝ) ≤ 13 * L * A * G)
      calc 13 * L * A * G * σ ≤ 13 * L * A * G * (6 * N ^ ((T.pl.P m).β / 2) * G) := this
        _ = 78 * L * A * G ^ 2 * N ^ ((T.pl.P m).β / 2) := by ring
    calc 13 * L * A * G * σ * N ^ (-1 + 3 / 4 * (T.pl.P m).β)
        ≤ 78 * L * A * G ^ 2 * N ^ ((T.pl.P m).β / 2) * N ^ (-1 + 3 / 4 * (T.pl.P m).β) :=
          mul_le_mul_of_nonneg_right h1 (hN0 _)
      _ = (78 * L * A * G ^ 2) *
          (N ^ ((T.pl.P m).β / 2) * N ^ (-1 + 3 / 4 * (T.pl.P m).β)) := by ring
      _ ≤ (N ^ ((T.pl.P m).β / 4) / 4) *
          (N ^ ((T.pl.P m).β / 2) * N ^ (-1 + 3 / 4 * (T.pl.P m).β)) :=
          mul_le_mul_of_nonneg_right hLAG2 (by positivity)
      _ = N ^ ((T.pl.P m).β / 4 + ((T.pl.P m).β / 2 + (-1 + 3 / 4 * (T.pl.P m).β))) / 4 := by
        rw [hNpow, div_mul_eq_mul_div, hNpow]
      _ = N ^ (-1 + 3 / 2 * (T.pl.P m).β) / 4 := by congr 2; ring
  have t3 : 13 * L * A * G * σ * (N * N ^ (-2 + (T.pl.P m).β / 2)) ≤
      N ^ (-1 + 3 / 2 * (T.pl.P m).β) / 4 := by
    rw [hNmul]
    have h1 : 13 * L * A * G * σ ≤ 78 * L * A * G ^ 2 * N ^ ((T.pl.P m).β / 2) := by
      have := mul_le_mul_of_nonneg_left hσG (by positivity : (0 : ℝ) ≤ 13 * L * A * G)
      calc 13 * L * A * G * σ ≤ 13 * L * A * G * (6 * N ^ ((T.pl.P m).β / 2) * G) := this
        _ = 78 * L * A * G ^ 2 * N ^ ((T.pl.P m).β / 2) := by ring
    calc 13 * L * A * G * σ * N ^ (-2 + (T.pl.P m).β / 2 + 1)
        ≤ 78 * L * A * G ^ 2 * N ^ ((T.pl.P m).β / 2) * N ^ (-2 + (T.pl.P m).β / 2 + 1) :=
          mul_le_mul_of_nonneg_right h1 (hN0 _)
      _ = (78 * L * A * G ^ 2) *
          (N ^ ((T.pl.P m).β / 2) * N ^ (-2 + (T.pl.P m).β / 2 + 1)) := by ring
      _ ≤ (N ^ ((T.pl.P m).β / 4) / 4) *
          (N ^ ((T.pl.P m).β / 2) * N ^ (-2 + (T.pl.P m).β / 2 + 1)) :=
          mul_le_mul_of_nonneg_right hLAG2 (by positivity)
      _ = N ^ ((T.pl.P m).β / 4 + ((T.pl.P m).β / 2 + (-2 + (T.pl.P m).β / 2 + 1))) / 4 := by
        rw [hNpow, div_mul_eq_mul_div, hNpow]
      _ ≤ N ^ (-1 + 3 / 2 * (T.pl.P m).β) / 4 := by
          have := hNmono ((T.pl.P m).β / 4 + ((T.pl.P m).β / 2 + (-2 + (T.pl.P m).β / 2 + 1)))
              (-1 + 3 / 2 * (T.pl.P m).β)
            (by linarith [hβ.1])
          linarith
  obtain ⟨Wp, hWp⟩ : ∃ Wp : ℝ, Wp =
      6.5 * N * G * (4 * G ^ 3 * ρ ^ 2 + A * σ * N ^ (-(3 * (T.pl.P m).β / 2)) * ρ +
      A * σ * N ^ (-2 + (T.pl.P m).β / 2)) := ⟨_, rfl⟩
  have hWp0 : 0 ≤ Wp := by rw [hWp]; positivity
  have hWp_small : 2 * L * Wp ≤ 3 * N ^ (-1 + 3 / 2 * (T.pl.P m).β) := by
    have e : 2 * L * Wp = 52 * L * G ^ 4 * (N * ρ ^ 2) + 13 * L * A * G * σ *
        (N * N ^ (-(3 * (T.pl.P m).β / 2)) * ρ) +
        13 * L * A * G * σ * (N * N ^ (-2 + (T.pl.P m).β / 2)) := by rw [hWp]; ring
    rw [e]; linarith [t1, t2, t3, hN0 (-1 + 3 / 2 * (T.pl.P m).β)]
  obtain ⟨W1, hW1⟩ : ∃ W1 : ℝ, W1 = 1 + 12 * (A * G) + 118.8 * (G * Gd + 3 * G) := ⟨_, rfl⟩
  have hQW : Qsep = 10 * G * (Gd + 2 * L * W1) := by rw [hW1]; exact hQsep
  have s1 : 4 * G ^ 3 * ρ ^ 2 ≤ Ne2 := by
    have hG3 : 4 * G ^ 3 ≤ N ^ ((T.pl.P m).β / 4) := by
      have h34 : G ^ 3 ≤ G ^ 4 := by
        calc G ^ 3 = G ^ 3 * 1 := by ring
          _ ≤ G ^ 3 * G := mul_le_mul_of_nonneg_left hG1' (by positivity)
          _ = G ^ 4 := by ring
      have hL52 : 52 * G ^ 4 ≤ 52 * L * G ^ 4 := by
        have h := le_mul_of_one_le_left (pow_nonneg hG0 4) hL1; linarith only [h]
      linarith only [h34, hL52, hLG4, pow_nonneg hG0 4]
    calc 4 * G ^ 3 * ρ ^ 2 ≤ N ^ ((T.pl.P m).β / 4) * ρ ^ 2 := mul_le_mul_of_nonneg_right hG3
          (by positivity)
      _ = N ^ ((T.pl.P m).β / 4 + (-4 + 9 / 2 * (T.pl.P m).β)) := by rw [hρ2, hNpow]
      _ ≤ N ^ (-2 + 2 * (T.pl.P m).β) := hNmono _ _ (by linarith only [hβ.1, hβ.2])
  have s2 : A * σ * N ^ (-2 + 3 * (T.pl.P m).β / 2) ≤ 6 * (A * G) * Ne2 := by
    calc A * σ * N ^ (-2 + 3 * (T.pl.P m).β / 2) ≤ A * (6 * N ^ ((T.pl.P m).β / 2) * G) * N ^
          (-2 + 3 * (T.pl.P m).β / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσG hA0) (hN0 _)
      _ = 6 * (A * G) * (N ^ ((T.pl.P m).β / 2) * N ^ (-2 + 3 * (T.pl.P m).β / 2)) := by ring
      _ = 6 * (A * G) * Ne2 := by rw [hNpow, hNe2def]; congr 2; ring
  have s3 : A * σ * N ^ (-(3 * (T.pl.P m).β / 2)) * ρ ≤ 6 * (A * G) * Ne2 := by
    calc A * σ * N ^ (-(3 * (T.pl.P m).β / 2)) * ρ
        ≤ A * (6 * N ^ ((T.pl.P m).β / 2) * G) * N ^ (-(3 * (T.pl.P m).β / 2)) * ρ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσG hA0) (hN0 _)) hρ0.le
      _ = 6 * (A * G) * (N ^ ((T.pl.P m).β / 2) * N ^ (-(3 * (T.pl.P m).β / 2)) * ρ) := by ring
      _ = 6 * (A * G) * N ^ (-2 + 5 / 4 * (T.pl.P m).β) := by
        rw [hNpow, hρdef, hNpow]; congr 2; ring
      _ ≤ 6 * (A * G) * Ne2 := mul_le_mul_of_nonneg_left (hNmono _ _ (by linarith only [hβ.1]))
          (by positivity)
  have key : ∀ (ha : T.pl.tIn (m + 1) ≤ s), ∀ t ∈ Icc (T.pl.tIn (m + 1)) s,
      (∀ u ∈ Icc (T.pl.tIn (m + 1)) t, ‖T.sepVec m u‖ ≤ ρ) →
      ∀ u ∈ Icc (T.pl.tIn (m + 1)) t,
        |inner ℝ (T.pl.xi m u) (T.sepVec m u)| ≤ N ^ (-1 + 3 / 2 * (T.pl.P m).β) * (Gd + 3) ∧
        ‖T.sepVec m u‖ ≤ Ne2 * Qsep := by
    intro ha t ht hap
    have hT : T.pl.t m ≤ s := hpark.trans ha
    obtain ⟨hd1, hd2⟩ := hdat ha
    have hwI : IntervalIntegrable w MeasureTheory.volume (T.pl.tIn (m + 1)) s :=
      hwC.intervalIntegrable_of_Icc ha
    have hsepRaw := row11_Lnode_parked_ring_s_ba_1_aux_sep T m s w htin ha hΦa hunit hcoc'
        (hH2 s ⟨hs, le_rfl⟩) hsODE hwI
    have hperpRaw := row11_Lnode_parked_ring_s_ba_1_aux_sep_normal T m s w htin ha hxiT hsODE hwI
    have hwpt : ∀ r ∈ Icc (T.pl.tIn (m + 1)) t,
        |inner ℝ (T.pl.xi m r) (w r)| ≤ Wp ∧
        ‖w r‖ ≤ 4 * G ^ 3 * ρ ^ 2 + A * σ * N ^ (-2 + 3 * (T.pl.P m).β / 2) +
            A * σ * N ^ (-(3 * (T.pl.P m).β / 2)) * ρ +
            9.9 * σ * |inner ℝ (‖T.pl.xi m r‖⁻¹ • T.pl.xi m r) (T.sepVec m r)| := by
      intro r hr
      have hrs : r ∈ Icc (T.pl.tIn (m + 1)) s := ⟨hr.1, hr.2.trans ht.2⟩
      have hrm : r ∈ Icc (T.pl.tIn m) s := ⟨htin.trans hr.1, hrs.2⟩
      have hsr : ‖T.sepVec m r‖ ≤ ρ := hap r hr
      have hs0 : 0 ≤ ‖T.sepVec m r‖ := norm_nonneg _
      obtain ⟨Ω, hΩdef⟩ : ∃ Ω : ℝ, Ω =
          R''.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m s) (T.pl.N (m - 1)))
          (T.pl.P m).thetaSeed r := ⟨_, rfl⟩
      obtain ⟨tay, htaydef⟩ : ∃ tay : R2, tay = T.Vlt m r (T.nodeRel (m + 1) r) -
          T.Vlt m r (T.nodeRel m r) - (T.nbg m r).D r (T.sepVec m r) :=
        ⟨_, rfl⟩
      obtain ⟨inc, hincdef⟩ : ∃ inc : R2, inc = T.pl.uL m r (T.nodeRel (m + 1) r) -
          T.pl.uL m r (T.nodeRel m r) +
          Ω • Layer.shearCLM (T.pl.xi m r) (T.sepVec m r) := ⟨_, rfl⟩
      obtain ⟨v0, hv0def⟩ : ∃ v0 : R2, v0 = T.pl.uL m r (T.nodeRel m r) := ⟨_, rfl⟩
      have hwdec : w r = tay + v0 + inc - Ω • Layer.shearCLM (T.pl.xi m r) (T.sepVec m r) := by
        rw [hwsplit r, htaydef, hv0def, hincdef]; abel
      have htayb : ‖tay‖ ≤ 4 * G ^ 3 * ρ ^ 2 := by
        rw [htaydef]
        refine (htay r hrs).trans ?_
        have : ‖T.sepVec m r‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hs0 hsr 2
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have hincb : ‖inc‖ ≤ A * σ * N ^ (-(3 * (T.pl.P m).β / 2)) * ρ := by
        rw [hincdef, hΩdef]
        refine (hincr hT r hrs hsr).trans ?_
        have h1 : Cres ≤ A * σ * N ^ (-(3 * (T.pl.P m).β / 2)) := by
          rw [hCres]; exact mul_le_mul_of_nonneg_right hCshA (hN0 _)
        exact mul_le_mul h1 hsr hs0 (by positivity)
      have hv0n : |inner ℝ (‖T.pl.xi m r‖⁻¹ • T.pl.xi m r) v0| ≤
          A * σ * N ^ (-2 + (T.pl.P m).β / 2) := by
        rw [hv0def]; exact ((hownAll hT r hrm).2).trans (mul_le_mul_of_nonneg_right hCshA (hN0 _))
      have hv0b : ‖v0‖ ≤ A * σ * N ^ (-2 + 3 * (T.pl.P m).β / 2) := by
        rw [hv0def]; exact ((hownAll hT r hrm).1).trans (mul_le_mul_of_nonneg_right hCshA (hN0 _))
      obtain ⟨hsh0, hshn⟩ := row11_Lnode_parked_ring_s_ba_2_aux_shear_pairing
          (T.pl.xi m r) (T.sepVec m r)
      have hξr := hξle r hrm
      have hξr0 : 0 ≤ ‖T.pl.xi m r‖ := norm_nonneg _
      refine ⟨?_, ?_⟩
      · have e1 : inner ℝ (T.pl.xi m r) (w r) = inner ℝ (T.pl.xi m r) (tay + inc) +
            inner ℝ (T.pl.xi m r) v0 := by
          rw [hwdec, inner_sub_right, inner_smul_right, hsh0, mul_zero, sub_zero, inner_add_right,
              inner_add_right, inner_add_right]
          ring
        rw [e1]
        have h1 : |inner ℝ (T.pl.xi m r) (tay + inc)| ≤ ‖T.pl.xi m r‖ * (‖tay‖ + ‖inc‖) :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) hξr0)
        have h2 : |inner ℝ (T.pl.xi m r) v0| ≤
            ‖T.pl.xi m r‖ * (A * σ * N ^ (-2 + (T.pl.P m).β / 2)) := by
          rw [hinn r hrm v0, abs_mul, abs_of_nonneg hξr0]
          exact mul_le_mul_of_nonneg_left hv0n hξr0
        calc |inner ℝ (T.pl.xi m r) (tay + inc) + inner ℝ (T.pl.xi m r) v0|
            ≤ |inner ℝ (T.pl.xi m r) (tay + inc)| + |inner ℝ (T.pl.xi m r) v0| := abs_add_le _ _
          _ ≤ ‖T.pl.xi m r‖ * (‖tay‖ + ‖inc‖) +
              ‖T.pl.xi m r‖ * (A * σ * N ^ (-2 + (T.pl.P m).β / 2)) := add_le_add h1 h2
          _ = ‖T.pl.xi m r‖ * (‖tay‖ + ‖inc‖ + A * σ * N ^ (-2 + (T.pl.P m).β / 2)) := by ring
          _ ≤ (6.5 * N * G) * (4 * G ^ 3 * ρ ^ 2 + A * σ * N ^ (-(3 * (T.pl.P m).β / 2)) * ρ +
              A * σ * N ^ (-2 + (T.pl.P m).β / 2)) :=
              mul_le_mul hξr (by linarith only [htayb, hincb]) (by positivity) (by positivity)
          _ = Wp := by rw [hWp]
      · have hsh : ‖Ω • Layer.shearCLM (T.pl.xi m r) (T.sepVec m r)‖ ≤
            9.9 * σ * |inner ℝ (‖T.pl.xi m r‖⁻¹ • T.pl.xi m r) (T.sepVec m r)| := by
          rw [norm_smul, Real.norm_eq_abs, hshn, hΩdef]
          exact mul_le_mul_of_nonneg_right (hΩabs r hrs) (abs_nonneg _)
        calc ‖w r‖ = ‖tay + v0 + inc -
              Ω • Layer.shearCLM (T.pl.xi m r) (T.sepVec m r)‖ := by rw [hwdec]
          _ ≤ ‖tay‖ + ‖v0‖ + ‖inc‖ + ‖Ω • Layer.shearCLM (T.pl.xi m r) (T.sepVec m r)‖ := by
              refine (norm_sub_le _ _).trans ?_
              linarith only [(norm_add₃_le : ‖tay + v0 + inc‖ ≤ ‖tay‖ + ‖v0‖ + ‖inc‖)]
          _ ≤ _ := by linarith only [htayb, hv0b, hincb, hsh]
    have hlen : ∀ u ∈ Icc (T.pl.tIn (m + 1)) t, u - T.pl.tIn (m + 1) ≤ 2 * L := by
      intro u hu; linarith only [hu.2, ht.2, hlife, htin]
    have pair : ∀ u ∈ Icc (T.pl.tIn (m + 1)) t,
        |inner ℝ (T.pl.xi m u) (T.sepVec m u)| ≤ N ^ (-1 + 3 / 2 * (T.pl.P m).β) * (Gd + 3) := by
      intro u hu
      have hus : u ∈ Icc (T.pl.tIn (m + 1)) s := ⟨hu.1, hu.2.trans ht.2⟩
      have hI : ∫ r in (T.pl.tIn (m + 1))..u, |inner ℝ (T.pl.xi m r) (w r)| ≤
          Wp * (u - T.pl.tIn (m + 1)) := by
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := T.pl.tIn (m + 1))
            (b := u) (C := Wp)
          (f := fun r ↦ |inner ℝ (T.pl.xi m r) (w r)|) (fun r hr ↦ by
            rw [uIoc_of_le hu.1] at hr
            rw [Real.norm_eq_abs, abs_abs]; exact (hwpt r ⟨hr.1.le, hr.2.trans hu.2⟩).1)
        rw [Real.norm_eq_abs, abs_of_nonneg
            (by linarith only [hu.1] : (0 : ℝ) ≤ u - T.pl.tIn (m + 1))] at hb
        exact (le_abs_self _).trans hb
      have hNe1 : N ^ (-1 + (T.pl.P m).β) ≤ N ^ (-1 + 3 / 2 * (T.pl.P m).β) :=
        hNmono _ _ (by linarith only [hβ.1])
      calc |inner ℝ (T.pl.xi m u) (T.sepVec m u)|
          ≤ |inner ℝ (T.pl.xi m (T.pl.tIn (m + 1))) (T.sepVec m (T.pl.tIn (m + 1)))| +
              ∫ r in (T.pl.tIn (m + 1))..u, |inner ℝ (T.pl.xi m r) (w r)| := hperpRaw u hus
        _ ≤ N ^ (-1 + (T.pl.P m).β) * Gd + Wp * (u - T.pl.tIn (m + 1)) := add_le_add hd2 hI
        _ ≤ N ^ (-1 + 3 / 2 * (T.pl.P m).β) * Gd + Wp * (2 * L) :=
            add_le_add (mul_le_mul_of_nonneg_right hNe1 hGd0)
              (mul_le_mul_of_nonneg_left (hlen u hu) hWp0)
        _ ≤ N ^ (-1 + 3 / 2 * (T.pl.P m).β) * Gd + 3 * N ^ (-1 + 3 / 2 * (T.pl.P m).β) := by
          linarith only [hWp_small]
        _ = N ^ (-1 + 3 / 2 * (T.pl.P m).β) * (Gd + 3) := by ring
    have tang : ∀ u ∈ Icc (T.pl.tIn (m + 1)) t, ‖T.sepVec m u‖ ≤ Ne2 * Qsep := by
      intro u hu
      have hus : u ∈ Icc (T.pl.tIn (m + 1)) s := ⟨hu.1, hu.2.trans ht.2⟩
      have hwr : ∀ r ∈ Icc (T.pl.tIn (m + 1)) t, ‖w r‖ ≤ Ne2 * W1 := by
        intro r hr
        have hrm : r ∈ Icc (T.pl.tIn m) s := ⟨htin.trans hr.1, hr.2.trans ht.2⟩
        have hξr0 : 0 < ‖T.pl.xi m r‖ := norm_pos_iff.2 (hξ0 r hrm)
        have hdp : |inner ℝ (‖T.pl.xi m r‖⁻¹ • T.pl.xi m r) (T.sepVec m r)| ≤
            2 * N ^ (-2 + 3 / 2 * (T.pl.P m).β) * (Gd + 3) := by
          have e : |inner ℝ (‖T.pl.xi m r‖⁻¹ • T.pl.xi m r) (T.sepVec m r)| =
              |inner ℝ (T.pl.xi m r) (T.sepVec m r)| / ‖T.pl.xi m r‖ := by cas
          rw [e, div_le_iff₀ hξr0]
          have hp := pair r hr
          have hx := hξge r hrm
          calc |inner ℝ (T.pl.xi m r) (T.sepVec m r)| ≤
                N ^ (-1 + 3 / 2 * (T.pl.P m).β) * (Gd + 3) := hp
            _ = 2 * N ^ (-2 + 3 / 2 * (T.pl.P m).β) * (Gd + 3) * (N / 2) := by
                rw [show -1 + 3 / 2 * (T.pl.P m).β =
                    (-2 + 3 / 2 * (T.pl.P m).β) + 1 by ring, ← hNmul]; ring
            _ ≤ 2 * N ^ (-2 + 3 / 2 * (T.pl.P m).β) * (Gd + 3) * ‖T.pl.xi m r‖ :=
                mul_le_mul_of_nonneg_left hx (by positivity)
        have s4 : 9.9 * σ * |inner ℝ (‖T.pl.xi m r‖⁻¹ • T.pl.xi m r) (T.sepVec m r)| ≤
            118.8 * (G * Gd + 3 * G) * Ne2 := by
          calc 9.9 * σ * |inner ℝ (‖T.pl.xi m r‖⁻¹ • T.pl.xi m r) (T.sepVec m r)|
              ≤ 9.9 * (6 * N ^ ((T.pl.P m).β / 2) * G) *
                (2 * N ^ (-2 + 3 / 2 * (T.pl.P m).β) * (Gd + 3)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hσG (by norm_num)) hdp (abs_nonneg _)
                  (by positivity)
            _ = 118.8 * (G * Gd + 3 * G) *
                (N ^ ((T.pl.P m).β / 2) * N ^ (-2 + 3 / 2 * (T.pl.P m).β)) := by ring
            _ = 118.8 * (G * Gd + 3 * G) * Ne2 := by rw [hNpow, hNe2def]; congr 2; ring
        calc ‖w r‖ ≤ 4 * G ^ 3 * ρ ^ 2 + A * σ * N ^ (-2 + 3 * (T.pl.P m).β / 2) +
              A * σ * N ^ (-(3 * (T.pl.P m).β / 2)) * ρ +
              9.9 * σ * |inner ℝ (‖T.pl.xi m r‖⁻¹ • T.pl.xi m r) (T.sepVec m r)| := (hwpt r hr).2
          _ ≤ Ne2 + 6 * (A * G) * Ne2 + 6 * (A * G) * Ne2 + 118.8 * (G * Gd + 3 * G) * Ne2 := by
            linarith only [s1, s2, s3, s4]
          _ = Ne2 * W1 := by rw [hW1]; ring
      have hI : ∫ r in (T.pl.tIn (m + 1))..u, ‖w r‖ ≤ Ne2 * W1 * (u - T.pl.tIn (m + 1)) := by
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := T.pl.tIn (m + 1))
            (b := u) (C := Ne2 * W1)
          (f := fun r ↦ ‖w r‖) (fun r hr ↦ by
            rw [uIoc_of_le hu.1] at hr
            rw [norm_norm]; exact hwr r ⟨hr.1.le, hr.2.trans hu.2⟩)
        rw [Real.norm_eq_abs, abs_of_nonneg
            (by linarith only [hu.1] : (0 : ℝ) ≤ u - T.pl.tIn (m + 1))] at hb
        exact (le_abs_self _).trans hb
      have hW10 : 0 ≤ Ne2 * W1 := by rw [hW1]; positivity
      have hψG : 10 / T.pl.psi0 m ≤ 10 * G := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hψ0le (by norm_num)
      calc ‖T.sepVec m u‖ ≤ (10 / T.pl.psi0 m) *
            (‖T.sepVec m (T.pl.tIn (m + 1))‖ + ∫ r in (T.pl.tIn (m + 1))..u, ‖w r‖) :=
            hsepRaw u hus
        _ ≤ (10 * G) * (Ne2 * Gd + Ne2 * W1 * (2 * L)) := by
            refine mul_le_mul hψG (add_le_add hd1
                (hI.trans (mul_le_mul_of_nonneg_left (hlen u hu) hW10)))
              (add_nonneg (norm_nonneg _)
                (intervalIntegral.integral_nonneg hu.1 fun r _ ↦ norm_nonneg _)) (by positivity)
        _ = Ne2 * Qsep := by rw [hQW]; ring
    exact fun u hu ↦ ⟨pair u hu, tang u hu⟩
  have hGdE : Gd ≤ L ^ E :=
    hGdM.trans (hmonoL _ _ (by linarith only [hE, abs_nonneg (Cr (T.pl.P m).β)]))
  have hbar : ∀ (ha : T.pl.tIn (m + 1) ≤ s), ∀ u ∈ Icc (T.pl.tIn (m + 1)) s,
      ‖T.sepVec m u‖ ≤ ρ / 2 := by
    intro ha
    obtain ⟨hd1, -⟩ := hdat ha
    refine row11_Lnode_ring_s_cyl_0_aux_barrier (T.sepVec m) (T.pl.tIn (m + 1)) s ρ ha
        hρ0 hsepC ?_ ?_
    · refine hd1.trans ?_
      rw [hρNe]
      have h2 : Gd * 2 ≤ N ^ ((T.pl.P m).β / 4) := by linarith only [hGdE, hpoly3, hLpow0 E]
      have h3 := mul_le_mul_of_nonneg_left h2 hNe20.le
      linarith only [h3]
    · intro t ht hap u hu
      refine ((key ha t ht hap u hu).2).trans ?_
      rw [hρNe]
      have h3 := mul_le_mul_of_nonneg_left hQbar hNe20.le
      linarith only [h3]
  have hall : ∀ (ha : T.pl.tIn (m + 1) ≤ s), ∀ u ∈ Icc (T.pl.tIn (m + 1)) s,
      |inner ℝ (T.pl.xi m u) (T.sepVec m u)| ≤ N ^ (-1 + 3 / 2 * (T.pl.P m).β) * (Gd + 3) ∧
          ‖T.sepVec m u‖ ≤ Ne2 * Qsep :=
    fun ha u hu ↦ key ha s ⟨ha, le_rfl⟩ (fun v hv ↦
          (hbar ha v hv).trans (by linarith only [hρ0])) u hu
  have hQle : Qsep ≤ T.gaugeL Cgh m := (le_mul_of_one_le_left hQsep0 hL1).trans hQGh
  have hGd3 : N ^ (-1 + 3 / 2 * (T.pl.P m).β) * (Gd + 3) ≤
      N ^ (-1 + 3 / 2 * T.betaL m) * T.gaugeL Cgh m := by
    rw [hβL]
    refine mul_le_mul_of_nonneg_left ?_ (hN0 _)
    have hLE1 : 1 ≤ L ^ E := Real.one_le_rpow hL1 hE0
    have h5 : 4 * L ^ E ≤ L * L ^ E :=
      mul_le_mul_of_nonneg_right (by linarith only [hL60]) (hLpow0 E)
    have h4 : Gd + 3 ≤ L * L ^ E := by linarith only [hGdE, hLE1, h5]
    exact h4.trans hGhE
  have hsepC' : ∀ u ∈ Icc (T.pl.tIn m) s, T.pl.tIn (m + 1) ≤ u →
      ‖T.sepVec m u‖ ≤ T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cgh m := by
    intro u hu hau
    rw [hβL]
    exact ((hall (hau.trans hu.2) u ⟨hau, hu.2⟩).2).trans (mul_le_mul_of_nonneg_left hQle hNe20.le)
  have hsepN : ∀ u ∈ Icc (T.pl.tIn m) s, T.pl.tIn (m + 1) ≤ u →
      T.Nprime m u * |T.sepPerp m u| ≤ T.pl.N m ^ (-1 + 3 / 2 * T.betaL m) * T.gaugeL Cgh m := by
    intro u hu hau
    have e : T.Nprime m u * |T.sepPerp m u| = |inner ℝ (T.pl.xi m u) (T.sepVec m u)| := by
      unfold Tower.TowerData.sepPerp Tower.TowerData.xiHat Tower.TowerData.Nprime
      rw [hinn u hu (T.sepVec m u), abs_mul, abs_of_nonneg (norm_nonneg _)]
    rw [e]
    exact ((hall (hau.trans hu.2) u ⟨hau, hu.2⟩).1).trans hGd3
  have hdist : ∀ u ∈ Icc (T.pl.tIn m) s, ‖T.nodeRel m u‖ ≤
      T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cgh m := by
    intro u hu
    rcases le_or_gt (T.pl.tIn (m + 1)) u with hau | hua
    · have h1 : ‖T.nodeRel (m + 1) u‖ ≤ Ne2 := by have h := hchild u ⟨hau, hu.2⟩; rwa [hβL] at h
      have h2 := (hall (hau.trans hu.2) u ⟨hau, hu.2⟩).2
      rw [hβL]
      have hroom : 1 + Qsep ≤ T.gaugeL Cgh m := by
        have hLE1 : 1 ≤ L ^ E := Real.one_le_rpow hL1 hE0
        have hGh100 : 100 ≤ T.gaugeL Cgh m := by
          have : 100 * 1 ≤ L * L ^ E := mul_le_mul hL60 hLE1 (by norm_num) hL0
          linarith only [this, hGhE]
        have h100 : 100 * Qsep ≤ T.gaugeL Cgh m :=
          (mul_le_mul_of_nonneg_right hL60 hQsep0).trans hQGh
        linarith only [hGh100, h100, hQsep0]
      calc ‖T.nodeRel m u‖ = ‖T.nodeRel (m + 1) u -
            T.sepVec m u‖ := by rw [← hrel' u, sub_sub_cancel]
        _ ≤ ‖T.nodeRel (m + 1) u‖ + ‖T.sepVec m u‖ := norm_sub_le _ _
        _ ≤ Ne2 + Ne2 * Qsep := add_le_add h1 h2
        _ = Ne2 * (1 + Qsep) := by ring
        _ ≤ Ne2 * T.gaugeL Cgh m := mul_le_mul_of_nonneg_left hroom hNe20.le
    · exact hpre u ⟨hu.1, hua.le⟩
  exact ⟨hvel, hveln', hveln, hsepN, hsepC', hdist⟩

section NodeRowsIface
variable (g : RingGeom) (κc : ℝ) (Pr : Layer.Profiles) (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (b : RingBaseParams g) (Cr Cd E₀ Nrow : ℝ → ℝ)

/-- The frequency floor of row 11, chosen from `row11_Lnode_ring`. -/
@[expose] def row11Floor : ℝ → ℝ := Classical.choose (row11_Lnode_ring g κc Pr K hK χ₀ hχ Cr Cd)

/-- Explicit lower bound `|Cd| + 2|Cr| + |C_sh| + 6` for the row 11 gauge exponent. -/
@[expose]
def row11Floor0 : ℝ → ℝ := fun β ↦ |Cd β| + 2 * |Cr β| + |CshRingOf g K hK Pr β (Cr β) χ₀ hχ| + 6

/-- The gauge floor of row 13, chosen from `row13_growing_ring`. -/
@[expose] def row13Floor : ℝ → ℝ := Classical.choose (row13_growing_ring g κc Pr K hK χ₀ hχ Cr)

/-- Gauge exponent of the row share: `(2⌈1/β²⌉ + 8) Cr β` plus logarithmic room for the phase
curvature constant and `⌈1/β²⌉ + 2`. -/
@[expose] def rowShareExp (Cr : ℝ → ℝ) : ℝ → ℝ := fun β ↦
  (2 * (⌈1 / β ^ 2⌉₊ : ℝ) + 8) * Cr β
    + Real.logb 4 (16 * ((⌈1 / β ^ 2⌉₊ : ℝ) + 1) ^ 4 * max 1 (curvConstX2 β))
    + ((⌈1 / β ^ 2⌉₊ : ℝ) + 2)

end NodeRowsIface
end Tower
end EulerBlowup.Ring
