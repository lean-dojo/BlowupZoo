/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Basic
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.TimeRegLayer.LayerRows
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import PDE.Analysis.Normed.PiLp.CoordinateProjection

public import EulerBlowup.SolutionConstruction.LayerRows.AmpRows.Inputs

/-!
# Time rows of the layer amplitudes

The amplitude generator `ampGen` of a ring layer has time rows on the window after the switch on
and on the late window (`timeReg_layer_ampRows_ring`), assembled from the rows of the wave vector,
the dressing coefficients `a` and `b`, the numerator `⟨ξ^⊥, G⟩` and `1 / |ξ|²` of a node recipe.
Also here are the time rows of a function read along a smooth path (`transportH_val_ring`) and the
bound `bbarOnWindow3_ring`. The rows of the amplitude generator from its coefficients and the
inputs read off the tower are in `EulerBlowup.SolutionConstruction.LayerRows.AmpRows.Inputs`.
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

/-- The powers `L^i` with `L ≥ 1` are submultiplicative weights. -/
private theorem timeReg_layer_ampRows_ring_s_ar_1_aux_powW (L : ℝ) (hL : 1 ≤ L) :
    Kit.Weight.SubMult 1 (fun i ↦ L ^ i) :=
  ⟨fun n ↦ pow_pos (lt_of_lt_of_le zero_lt_one hL) n, fun m n ↦ by rw [one_mul, pow_add]⟩

/-- Rows of a vector path give rows of each coordinate. -/
private theorem timeReg_layer_ampRows_ring_s_ar_1_aux_coordRows {a b : ℝ} (hab : a < b)
    (v : ℝ → R2) (n : ℕ)
    (F : ℝ) (W : ℕ → ℝ)
    (hv : ContDiffOn ℝ ∞ v (Icc a b))
    (hr : ∀ i ≤ n, ∀ t ∈ Icc a b, ‖iteratedDerivWithin i v (Icc a b) t‖ ≤ F * W i) (c : Fin 2) :
    ContDiffOn ℝ ∞ (fun s ↦ v s c) (Icc a b) ∧ Kit.Weight.Bdd F W n (fun s ↦ v s c) (Icc a b) := by
  have hU := uniqueDiffOn_Icc hab
  refine ⟨(EuclideanSpace.proj c : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hv, fun i hi t ht ↦ ?_⟩
  have hcd : ContDiffWithinAt ℝ i v (Icc a b) t := (hv t ht).of_le (by exact_mod_cast le_top)
  rw [← Real.norm_eq_abs, ← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
    show (fun s ↦ v s c) = (EuclideanSpace.proj c : R2 →L[ℝ] ℝ) ∘ v from rfl]
  calc ‖iteratedFDerivWithin ℝ i ((EuclideanSpace.proj c : R2 →L[ℝ] ℝ) ∘ v) (Icc a b) t‖
      ≤ ‖(EuclideanSpace.proj c : R2 →L[ℝ] ℝ)‖ * ‖iteratedFDerivWithin ℝ i v (Icc a b) t‖ :=
        (EuclideanSpace.proj c : R2 →L[ℝ] ℝ).norm_iteratedFDerivWithin_comp_left hcd hU ht le_rfl
    _ ≤ 1 * (F * W i) := by
        rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
        exact mul_le_mul (PiLp.norm_proj_le c : ‖(EuclideanSpace.proj c : R2 →L[ℝ] ℝ)‖ ≤ 1)
          (hr i hi t ht) (norm_nonneg _) zero_le_one
    _ = F * W i := one_mul _

/-- Rows of the wave vector of a node recipe and of its coordinates. -/
private theorem timeReg_layer_ampRows_ring_s_ar_1_aux_xiCoordRows (p : Layer.LayerParams) {κ : ℝ}
    {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ p.M B) (K₄ : Layer.S4Const) (Nprev C : ℝ)
    (hRH : Layer.RecipeHyp p R K₄ Nprev C)
    (j : ℕ) (L : ℝ) (hBT : Layer.BgTimeDataRing κ p B K₄ j L) :
    ContDiffOn ℝ ∞ (fun s ↦ R.xiN s) (Icc B.tIn B.τ) ∧
    (∀ i ≤ j, ∀ t ∈ Icc B.tIn B.τ, ‖iteratedDerivWithin i (fun s ↦ R.xiN s) (Icc B.tIn B.τ) t‖ ≤
      (Layer.rowG 18 j * p.gauge C) * L ^ i) ∧
    ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ R.xiN s c) (Icc B.tIn B.τ) ∧
      Kit.Weight.Bdd (Layer.rowG 18 j * p.gauge C) (fun i ↦ L ^ i) j (fun s ↦ R.xiN s c)
        (Icc B.tIn B.τ) := by
  have hτ := hRH.wf.tIn_lt
  have hG0 : 0 ≤ p.gauge C := zero_le_one.trans (hRH.gauge.Aflat.1.trans hRH.gauge.Aflat.2)
  have hL0 : 0 ≤ L := zero_le_one.trans (K₄.P_one.trans hBT.planar.P_le)
  have hrgmono : ∀ m ≤ j, Layer.rowG 18 m ≤ Layer.rowG 18 j := fun m hm ↦ by
    unfold Layer.rowG
    exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (by omega) 2)
  obtain ⟨hξs, hξr⟩ := Layer.timeRows_kin_ring_s_unq_4_aux_xi p R K₄ Nprev C hRH j L hBT
  have hr : ∀ i ≤ j, ∀ t ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin i (fun s ↦ R.xiN s) (Icc B.tIn B.τ) t‖ ≤
      (Layer.rowG 18 j * p.gauge C) * L ^ i :=
    fun i hi t ht ↦ (hξr i (by omega) t ht).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hrgmono i hi) hG0) (pow_nonneg hL0 i))
  exact ⟨hξs, hr, fun c ↦ timeReg_layer_ampRows_ring_s_ar_1_aux_coordRows hτ (fun s ↦ R.xiN s) j
      (Layer.rowG 18 j * p.gauge C) (fun i ↦ L ^ i) hξs hr c⟩

/-- Rows of the dressing coefficient `b` of a node recipe. -/
private theorem timeReg_layer_ampRows_ring_s_ar_1_aux_bRows (p : Layer.LayerParams) {κ : ℝ}
    {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ p.M B) (K₄ : Layer.S4Const) (Nprev C : ℝ)
    (hRH : Layer.RecipeHyp p R K₄ Nprev C)
    (j : ℕ) (L : ℝ) (hBT : Layer.BgTimeDataRing κ p B K₄ j L) :
    ContDiffOn ℝ ∞ R.b (Icc B.tIn B.τ) ∧
    ∀ a ≤ j, ∀ s ∈ Icc B.tIn B.τ,
      |iteratedDerivWithin a R.b (Icc B.tIn B.τ) s| ≤
          (2 ^ j * Layer.rowG 18 j) * p.gauge C ^ 3 * L ^ a := by
  have hτ := hRH.wf.tIn_lt
  have hκ0 : 0 < κ := hRH.gauge.kappa.1
  have hG1 : 1 ≤ p.gauge C := hRH.gauge.Aflat.1.trans hRH.gauge.Aflat.2
  have hG0 : 0 ≤ p.gauge C := zero_le_one.trans hG1
  have hκinv : κ⁻¹ ≤ p.gauge C := by
    have h := hRH.gauge.kappa.2.2
    have hg : 0 < (p.gauge C)⁻¹ := inv_pos.2 (zero_lt_one.trans_le hG1)
    calc κ⁻¹ ≤ ((p.gauge C)⁻¹)⁻¹ := inv_anti₀ hg h
      _ = p.gauge C := inv_inv _
  have hP : K₄.P ≤ p.gauge C := hRH.gauge.P
  have hP1 : 1 ≤ K₄.P := K₄.P_one
  have hL1 : 1 ≤ L := hP1.trans hBT.planar.P_le
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hW := timeReg_layer_ampRows_ring_s_ar_1_aux_powW L hL1
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  refine ⟨hRH.coefSmooth.2.1, ?_⟩
  have hκs : ContDiffOn ℝ ∞ B.kappaC (Icc B.tIn B.τ) := hBT.smoothKappaC
  have hκB : Kit.Weight.Bdd K₄.P (fun i ↦ L ^ i) j B.kappaC (Icc B.tIn B.τ) :=
    fun i hi t ht ↦ hBT.dtKappaC i hi t ht
  obtain ⟨hξ0s, hξ0B⟩ :=
    (timeReg_layer_ampRows_ring_s_ar_1_aux_xiCoordRows p R K₄ Nprev C hRH j L hBT).2.2 0
  have hprod := Kit.Weight.Bdd.mul hτ hW (hκs.of_le (hle j)) (hξ0s.of_le (hle j)) hκB hξ0B
  have hcm := Kit.Weight.Bdd.const_mul hτ κ⁻¹ ((hκs.mul hξ0s).of_le (hle j)) hprod
  have hEq : Set.EqOn R.b (fun t ↦ κ⁻¹ * (B.kappaC t * R.xiN t 0)) (Icc B.tIn B.τ) := by
    intro t ht
    have h := (hRH.exact t ht).2
    change R.b t = κ⁻¹ * (B.kappaC t * R.b0 t)
    rw [← h, ← mul_assoc, inv_mul_cancel₀ hκ0.ne', one_mul]
  intro a ha s hs
  rw [iteratedDerivWithin_congr hEq hs]
  refine (hcm a ha s hs).trans ?_
  rw [abs_of_pos (inv_pos.2 hκ0)]
  have hc : κ⁻¹ * (2 ^ j * 1 * K₄.P * (Layer.rowG 18 j * p.gauge C)) ≤
      (2 ^ j * Layer.rowG 18 j) * p.gauge C ^ 3 := by
    have hrg0 : (0 : ℝ) ≤ 2 ^ j * Layer.rowG 18 j := by unfold Layer.rowG; positivity
    calc κ⁻¹ * (2 ^ j * 1 * K₄.P * (Layer.rowG 18 j * p.gauge C))
        = (2 ^ j * Layer.rowG 18 j) * (κ⁻¹ * K₄.P * p.gauge C) := by ring
      _ ≤ (2 ^ j * Layer.rowG 18 j) * (p.gauge C * p.gauge C * p.gauge C) := by
          refine mul_le_mul_of_nonneg_left ?_ hrg0
          exact mul_le_mul_of_nonneg_right (mul_le_mul hκinv hP (zero_le_one.trans hP1) hG0) hG0
      _ = (2 ^ j * Layer.rowG 18 j) * p.gauge C ^ 3 := by ring
  exact mul_le_mul_of_nonneg_right hc (pow_nonneg hL0 a)

/-- Rows of the numerator `⟨ξ^⊥, G⟩`. -/
private theorem timeReg_layer_ampRows_ring_s_ar_1_aux_numRows (p : Layer.LayerParams) {κ : ℝ}
    {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ p.M B) (K₄ : Layer.S4Const) (Nprev C : ℝ)
    (hRH : Layer.RecipeHyp p R K₄ Nprev C)
    (j : ℕ) (L : ℝ) (hBT : Layer.BgTimeDataRing κ p B K₄ j L) :
    ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (perp (R.xiN s)) (B.G s)) (Icc B.tIn B.τ) ∧
    Kit.Weight.Bdd (2 ^ (j + 3) * Layer.rowG 18 j * p.gauge C ^ 3) (fun i ↦ L ^ i) j
      (fun s ↦ inner ℝ (perp (R.xiN s)) (B.G s)) (Icc B.tIn B.τ) := by
  have hτ := hRH.wf.tIn_lt
  have hG1 : 1 ≤ p.gauge C := hRH.gauge.Aflat.1.trans hRH.gauge.Aflat.2
  have hG0 : 0 ≤ p.gauge C := zero_le_one.trans hG1
  have hP : K₄.P ≤ p.gauge C := hRH.gauge.P
  have hP0 : 0 ≤ K₄.P := zero_le_one.trans K₄.P_one
  have hL1 : 1 ≤ L := K₄.P_one.trans hBT.planar.P_le
  have hW := timeReg_layer_ampRows_ring_s_ar_1_aux_powW L hL1
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  have hξ := (timeReg_layer_ampRows_ring_s_ar_1_aux_xiCoordRows p R K₄ Nprev C hRH j L hBT).2.2
  have hGc : ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ B.G s c) (Icc B.tIn B.τ) ∧
      Kit.Weight.Bdd (4 * K₄.P ^ 2) (fun i ↦ L ^ i) j (fun s ↦ B.G s c) (Icc B.tIn B.τ) :=
    fun c ↦ timeReg_layer_ampRows_ring_s_ar_1_aux_coordRows hτ (fun s ↦ B.G s) j (4 * K₄.P ^ 2)
      (fun i ↦ L ^ i) hBT.planar.smoothG
      (fun i hi t ht ↦ hBT.planar.dtG' i hi t ht) c
  set X : ℝ := Layer.rowG 18 j * p.gauge C with hX
  have hfun : (fun s ↦ inner ℝ (perp (R.xiN s)) (B.G s)) =
      fun s ↦ (-1) * (R.xiN s 1 * B.G s 0) + R.xiN s 0 * B.G s 1 := by
    funext s; rw [timeReg_layer_ampRows_ring_s_pot_12_aux_perp_inner]; ring
  have h10 := Kit.Weight.Bdd.mul hτ hW (((hξ 1).1).of_le (hle j)) (((hGc 0).1).of_le (hle j))
      (hξ 1).2 (hGc 0).2
  have h10' := Kit.Weight.Bdd.const_mul hτ (-1) ((((hξ 1).1).mul (hGc 0).1).of_le (hle j)) h10
  have h01 := Kit.Weight.Bdd.mul hτ hW (((hξ 0).1).of_le (hle j)) (((hGc 1).1).of_le (hle j))
      (hξ 0).2 (hGc 1).2
  have hsum :=
    Kit.Weight.Bdd.add hτ ((contDiffOn_const.mul (((hξ 1).1).mul (hGc 0).1)).of_le (hle j))
    ((((hξ 0).1).mul (hGc 1).1).of_le (hle j)) h10' h01
  rw [hfun]
  refine ⟨(contDiffOn_const.mul (((hξ 1).1).mul (hGc 0).1)).add (((hξ 0).1).mul (hGc 1).1), ?_⟩
  refine Kit.Weight.Bdd.mono hsum le_rfl ?_ hW
  have hrg0 : (0 : ℝ) ≤ Layer.rowG 18 j := by unfold Layer.rowG; positivity
  have hP2 : K₄.P ^ 2 ≤ p.gauge C ^ 2 := pow_le_pow_left₀ hP0 hP 2
  calc |(-1 : ℝ)| * (2 ^ j * 1 * X * (4 * K₄.P ^ 2)) + 2 ^ j * 1 * X * (4 * K₄.P ^ 2)
      = 2 ^ (j + 3) * Layer.rowG 18 j * (p.gauge C * K₄.P ^ 2) := by rw [abs_neg, abs_one, hX]; ring
    _ ≤ 2 ^ (j + 3) * Layer.rowG 18 j * (p.gauge C * p.gauge C ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP2 hG0) (by positivity)
    _ = 2 ^ (j + 3) * Layer.rowG 18 j * p.gauge C ^ 3 := by ring

/-- Rows of `|ξ|²`, which stays at least `1/2`. -/
private theorem timeReg_layer_ampRows_ring_s_ar_1_aux_xiSqRows (p : Layer.LayerParams) {κ : ℝ}
    {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ p.M B) (K₄ : Layer.S4Const) (Nprev C : ℝ)
    (hRH : Layer.RecipeHyp p R K₄ Nprev C)
    (j : ℕ) (L : ℝ) (hBT : Layer.BgTimeDataRing κ p B K₄ j L) :
    ContDiffOn ℝ ∞ (fun s ↦ ‖R.xiN s‖ ^ 2) (Icc B.tIn B.τ) ∧
    Kit.Weight.Bdd (2 ^ (j + 1) * (Layer.rowG 18 j * p.gauge C) ^ 2) (fun i ↦ L ^ i) j
      (fun s ↦ ‖R.xiN s‖ ^ 2) (Icc B.tIn B.τ) ∧
    ∀ s ∈ Icc B.tIn B.τ, (1 / 2 : ℝ) ≤ |‖R.xiN s‖ ^ 2| := by
  have hτ := hRH.wf.tIn_lt
  have hL1 : 1 ≤ L := K₄.P_one.trans hBT.planar.P_le
  have hW := timeReg_layer_ampRows_ring_s_ar_1_aux_powW L hL1
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  have hξ := (timeReg_layer_ampRows_ring_s_ar_1_aux_xiCoordRows p R K₄ Nprev C hRH j L hBT).2.2
  set X : ℝ := Layer.rowG 18 j * p.gauge C with hX
  have hfun : (fun s ↦ ‖R.xiN s‖ ^ 2) = fun s ↦ R.xiN s 0 * R.xiN s 0 + R.xiN s 1 * R.xiN s 1 := by
    funext s; exact timeReg_layer_ampRows_ring_s_pot_12_aux_norm_sq (R.xiN s)
  have h00 := Kit.Weight.Bdd.mul hτ hW (((hξ 0).1).of_le (hle j)) (((hξ 0).1).of_le (hle j))
      (hξ 0).2 (hξ 0).2
  have h11 := Kit.Weight.Bdd.mul hτ hW (((hξ 1).1).of_le (hle j)) (((hξ 1).1).of_le (hle j))
      (hξ 1).2 (hξ 1).2
  have hsum := Kit.Weight.Bdd.add hτ ((((hξ 0).1).mul (hξ 0).1).of_le (hle j))
      ((((hξ 1).1).mul (hξ 1).1).of_le (hle j)) h00 h11
  refine ⟨?_, ?_, ?_⟩
  · rw [hfun]; exact (((hξ 0).1).mul (hξ 0).1).add (((hξ 1).1).mul (hξ 1).1)
  · rw [hfun]; exact Kit.Weight.Bdd.mono hsum le_rfl (le_of_eq (by rw [hX]; ring)) hW
  · intro s hs
    have h := (hRH.stretch s hs).1
    have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by norm_num) _
    have hsq : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / 2 := by cas
    rw [abs_of_nonneg (by positivity), ← hsq]
    exact pow_le_pow_left₀ h0 h 2

/-- Rows of `1 / |ξ|²`. -/
private theorem timeReg_layer_ampRows_ring_s_ar_1_aux_invXiSqRows (p : Layer.LayerParams) {κ : ℝ}
    {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ p.M B) (K₄ : Layer.S4Const) (Nprev C : ℝ)
    (hRH : Layer.RecipeHyp p R K₄ Nprev C)
    (j : ℕ) (L : ℝ) (hBT : Layer.BgTimeDataRing κ p B K₄ j L) :
    ContDiffOn ℝ ∞ (fun s ↦ (‖R.xiN s‖ ^ 2)⁻¹) (Icc B.tIn B.τ) ∧
    Kit.Weight.Bdd (2 * (2 ^ (2 * j + 2) * Layer.rowG 18 j ^ 2) ^ j * p.gauge C ^ (2 * j))
      (fun i ↦ L ^ i) j
      (fun s ↦ (‖R.xiN s‖ ^ 2)⁻¹) (Icc B.tIn B.τ) := by
  have hτ := hRH.wf.tIn_lt
  have hG1 : 1 ≤ p.gauge C := hRH.gauge.Aflat.1.trans hRH.gauge.Aflat.2
  have hL1 : 1 ≤ L := K₄.P_one.trans hBT.planar.P_le
  have hW := timeReg_layer_ampRows_ring_s_ar_1_aux_powW L hL1
  obtain ⟨hqs, hqB, hqδ⟩ :=
    timeReg_layer_ampRows_ring_s_ar_1_aux_xiSqRows p R K₄ Nprev C hRH j L hBT
  set X : ℝ := Layer.rowG 18 j * p.gauge C with hX
  have hrg1 : (1 : ℝ) ≤ Layer.rowG 18 j := by unfold Layer.rowG; exact one_le_pow₀ (by norm_num)
  have hX1 : 1 ≤ X := by rw [hX]; nlinarith
  have hq0 : ∀ s ∈ Icc B.tIn B.τ, ‖R.xiN s‖ ^ 2 ≠ 0 := fun s hs h ↦ by grind
  refine ⟨hqs.inv hq0, ?_⟩
  have hinv := timeReg_layer_ampRows_ring_s_pot_12_aux_invRowsPoly 1 (2 ^ (j + 1) * X ^ 2) (1 / 2)
      (by norm_num) zero_le_one (by positivity) j
    (fun i ↦ L ^ i) hW (by simp) hτ (fun s ↦ ‖R.xiN s‖ ^ 2) hqs hqδ hqB
  refine Kit.Weight.Bdd.mono hinv le_rfl ?_ hW
  have hA : (2 : ℝ) ^ j * 1 * (2 ^ (j + 1) * X ^ 2) / (1 / 2) = 2 ^ (2 * j + 2) * X ^ 2 := by ring
  have hA1 : (1 : ℝ) ≤ 2 ^ (2 * j + 2) * X ^ 2 := by
    have h2 : (1 : ℝ) ≤ 2 ^ (2 * j + 2) := one_le_pow₀ (by norm_num)
    nlinarith [one_le_pow₀ (n := 2) hX1]
  rw [hA, max_eq_right hA1]
  have : (2 : ℝ) ^ (2 * j + 2) * X ^ 2 = (2 ^ (2 * j + 2) * Layer.rowG 18 j ^ 2) *
      p.gauge C ^ 2 := by
    rw [hX]; ring
  rw [this, mul_pow, ← pow_mul]
  apply le_of_eq; field_simp

/-- Rows of the dressing coefficient `a` of a node recipe. -/
private theorem timeReg_layer_ampRows_ring_s_ar_1_aux_aRows (p : Layer.LayerParams) {κ : ℝ}
    {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ p.M B) (K₄ : Layer.S4Const) (Nprev C : ℝ)
    (hRH : Layer.RecipeHyp p R K₄ Nprev C)
    (j : ℕ) (L : ℝ) (hBT : Layer.BgTimeDataRing κ p B K₄ j L) :
    ContDiffOn ℝ ∞ R.a (Icc B.tIn B.τ) ∧
    ∀ a ≤ j, ∀ s ∈ Icc B.tIn B.τ,
      |iteratedDerivWithin a R.a (Icc B.tIn B.τ) s| ≤
        (2 ^ (2 * j + 4) * Layer.rowG 18 j * (2 ^ (2 * j + 2) * Layer.rowG 18 j ^ 2) ^ j) *
          p.gauge C ^
          (2 * j + 3) * L ^ a := by
  have hτ := hRH.wf.tIn_lt
  have hA1 : 1 ≤ B.Aflat := hRH.gauge.Aflat.1
  have hA0 : 0 < B.Aflat := zero_lt_one.trans_le hA1
  have hG1 : 1 ≤ p.gauge C := hRH.gauge.Aflat.1.trans hRH.gauge.Aflat.2
  have hL1 : 1 ≤ L := K₄.P_one.trans hBT.planar.P_le
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hW := timeReg_layer_ampRows_ring_s_ar_1_aux_powW L hL1
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  obtain ⟨hns, hnB⟩ := timeReg_layer_ampRows_ring_s_ar_1_aux_numRows p R K₄ Nprev C hRH j L hBT
  obtain ⟨hrs, hrB⟩ := timeReg_layer_ampRows_ring_s_ar_1_aux_invXiSqRows p R K₄ Nprev C hRH j L hBT
  have hprod := Kit.Weight.Bdd.mul hτ hW (hns.of_le (hle j)) (hrs.of_le (hle j)) hnB hrB
  have hcm := Kit.Weight.Bdd.const_mul hτ (-(B.Aflat)⁻¹) ((hns.mul hrs).of_le (hle j)) hprod
  refine ⟨hRH.coefSmooth.1, ?_⟩
  have hEq : Set.EqOn R.a (fun t ↦
      -(B.Aflat)⁻¹ * (inner ℝ (perp (R.xiN t)) (B.G t) * (‖R.xiN t‖ ^ 2)⁻¹)) (Icc B.tIn B.τ) := by
    intro t ht
    have h := (hRH.exact t ht).1
    change R.a t = -(B.Aflat)⁻¹ * (inner ℝ (perp (R.xiN t)) (B.G t) * (‖R.xiN t‖ ^ 2)⁻¹)
    rw [h]
    change -(inner ℝ (perp (R.xiN t)) (B.G t)) / (‖R.xiN t‖ ^ 2 * B.Aflat) = _
    rw [div_eq_mul_inv, mul_inv]; ring
  intro a ha s hs
  rw [iteratedDerivWithin_congr hEq hs]
  refine (hcm a ha s hs).trans ?_
  have hc1 : |-(B.Aflat)⁻¹| ≤ 1 := by
    rw [abs_neg, abs_of_pos (inv_pos.2 hA0)]; exact inv_le_one_of_one_le₀ hA1
  have hrg0 : (0 : ℝ) ≤ Layer.rowG 18 j := by unfold Layer.rowG; positivity
  have hbig : 0 ≤ 2 ^ j * 1 * (2 ^ (j + 3) * Layer.rowG 18 j * p.gauge C ^ 3) *
      (2 * (2 ^ (2 * j + 2) * Layer.rowG 18 j ^ 2) ^ j * p.gauge C ^ (2 * j)) := by positivity
  calc |-(B.Aflat)⁻¹| * (2 ^ j * 1 * (2 ^ (j + 3) * Layer.rowG 18 j * p.gauge C ^ 3) *
        (2 * (2 ^ (2 * j + 2) * Layer.rowG 18 j ^ 2) ^ j * p.gauge C ^ (2 * j))) * L ^ a
      ≤ 1 * (2 ^ j * 1 * (2 ^ (j + 3) * Layer.rowG 18 j * p.gauge C ^ 3) *
        (2 * (2 ^ (2 * j + 2) * Layer.rowG 18 j ^ 2) ^ j * p.gauge C ^ (2 * j))) * L ^ a :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 hbig) (pow_nonneg hL0 a)
    _ = (2 ^ (2 * j + 4) * Layer.rowG 18 j * (2 ^ (2 * j + 2) * Layer.rowG 18 j ^ 2) ^ j) *
        p.gauge C ^
        (2 * j + 3) * L ^ a := by
        ring

/-- Crude rows of the amplitude generator of a node recipe. -/
private theorem timeReg_layer_ampRows_ring_s_ar_1_aux_ampRowsCrude (p : Layer.LayerParams) {κ : ℝ}
    {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ p.M B) (K₄ : Layer.S4Const) (Nprev C : ℝ)
    (hRH : Layer.RecipeHyp p R K₄ Nprev C)
    (j : ℕ) (L : ℝ) (hBT : Layer.BgTimeDataRing κ p B K₄ j L) :
    ContDiffOn ℝ ∞ (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) ∧
    ∀ a ≤ j, ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
        (2 ^ (2 * j + 4) * Layer.rowG 18 j * (2 ^ (2 * j + 2) * Layer.rowG 18 j ^ 2) ^ j +
          2 ^ j * Layer.rowG 18 j) *
          p.gauge C ^ (2 * j + 3) * L ^ a := by
  have hτ := hRH.wf.tIn_lt
  have hG1 : 1 ≤ p.gauge C := hRH.gauge.Aflat.1.trans hRH.gauge.Aflat.2
  have hL0 : 0 ≤ L := zero_le_one.trans (K₄.P_one.trans hBT.planar.P_le)
  obtain ⟨has, haB⟩ := timeReg_layer_ampRows_ring_s_ar_1_aux_aRows p R K₄ Nprev C hRH j L hBT
  obtain ⟨hbs, hbB⟩ := timeReg_layer_ampRows_ring_s_ar_1_aux_bRows p R K₄ Nprev C hRH j L hBT
  set Ca : ℝ := 2 ^ (2 * j + 4) * Layer.rowG 18 j *
      (2 ^ (2 * j + 2) * Layer.rowG 18 j ^ 2) ^ j with hCa
  set Cb : ℝ := 2 ^ j * Layer.rowG 18 j with hCb
  set P : R2 →L[ℝ] R2 := (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0)
  set Q : R2 →L[ℝ] R2 := (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 1)
  have hfun : (fun s ↦ Layer.ampGen (R.a s) (R.b s)) = fun s ↦ R.a s • P + R.b s • Q := by
    funext s; exact timeReg_layer_aux_ampGen_affine (R.a s) (R.b s)
  have hfr : Kit.Weight.Bdd (Ca * p.gauge C ^ (2 * j + 3)) (fun i ↦ L ^ i) j R.a (Icc B.tIn B.τ) :=
    fun a ha s hs ↦ haB a ha s hs
  have hgr : Kit.Weight.Bdd (Cb * p.gauge C ^ 3) (fun i ↦ L ^ i) j R.b (Icc B.tIn B.τ) :=
    fun a ha s hs ↦ hbB a ha s hs
  obtain ⟨hsm, hrows⟩ := timeReg_layer_ampRows_ring_s_pot_12_aux_affW R.a R.b P Q hτ j
      (fun i ↦ L ^ i) (Ca * p.gauge C ^ (2 * j + 3)) (Cb * p.gauge C ^ 3)
    has hbs hfr hgr
  rw [hfun]
  refine ⟨hsm, fun a ha s hs ↦ (hrows a ha s hs).trans ?_⟩
  have hPn : ‖P‖ ≤ 1 := timeReg_layer_ampRows_ring_s_pot_12_aux_projSmul_norm 1 0
  have hQn : ‖Q‖ ≤ 1 := timeReg_layer_ampRows_ring_s_pot_12_aux_projSmul_norm 0 1
  have hCa0 : 0 ≤ Ca := by rw [hCa]; unfold Layer.rowG; positivity
  have hCb0 : 0 ≤ Cb := by rw [hCb]; unfold Layer.rowG; positivity
  have h3 : p.gauge C ^ 3 ≤ p.gauge C ^ (2 * j + 3) := pow_le_pow_right₀ hG1 (by omega)
  have hA0 : 0 ≤ Ca * p.gauge C ^ (2 * j + 3) := by positivity
  calc (Ca * p.gauge C ^ (2 * j + 3) * ‖P‖ + Cb * p.gauge C ^ 3 * ‖Q‖) * L ^ a
      ≤ (Ca * p.gauge C ^ (2 * j + 3) * 1 + Cb * p.gauge C ^ (2 * j + 3) * 1) * L ^ a := by
        refine mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hPn hA0) ?_)
            (pow_nonneg hL0 a)
        exact mul_le_mul (mul_le_mul_of_nonneg_left h3 hCb0) hQn (norm_nonneg _) (by positivity)
    _ = (Ca + Cb) * p.gauge C ^ (2 * j + 3) * L ^ a := by ring

/-- The recipe gauge powers are at most the tower gauge powers. -/
private theorem timeReg_layer_ampRows_ring_s_ar_1_aux_gaugeCr_le (Cr Cg : ℝ → ℝ)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (T : Tower.TowerData g κc Pr) (m : ℕ) (t' : ℝ)
    (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const)
    (hRH : Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β)) (q : ℕ) :
    0 ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) ∧ (T.pl.P m).gauge (Cr (T.pl.P m).β) ^ q ≤
      T.gaugeL Cg m ^ q := by
  have hG1 : 1 ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) := hRH.gauge.Aflat.1.trans hRH.gauge.Aflat.2
  have hlog : 1 ≤ Real.log (T.pl.P m).N := hRH.gauge.one_le_log_N
  have hg : (T.pl.P m).gauge (Cr (T.pl.P m).β) ≤ T.gaugeL Cg m := by
    change Real.log (T.pl.P m).N ^ Cr (T.pl.P m).β ≤ Real.log (T.pl.P m).N ^ Cg (T.pl.P m).β
    exact Real.rpow_le_rpow_of_exponent_le hlog (hCrle _ (T.pl.P m).β_pos (T.pl.P m).β_le)
  exact ⟨zero_le_one.trans hG1, pow_le_pow_left₀ (zero_le_one.trans hG1) hg q⟩

/-- The crude amplitude rows on the era with the tower gauge. -/
private theorem timeReg_layer_ampRows_ring_s_ar_1_aux_ampRowsCrudeT (Cr Cg : ℝ → ℝ)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (T : Tower.TowerData g κc Pr) (n m : ℕ) (L t' : ℝ)
    (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const)
    (hRH : Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β))
    (hBT : Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₄ n L) :
    ContDiffOn ℝ ∞ (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc (T.pl.tIn m) t') ∧
    ∀ a ≤ n, ∀ s ∈ Icc (T.pl.tIn m) t',
      ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc (T.pl.tIn m) t') s‖ ≤
        (2 ^ (2 * n + 4) * Layer.rowG 18 n * (2 ^ (2 * n + 2) * Layer.rowG 18 n ^ 2) ^ n +
          2 ^ n * Layer.rowG 18 n) *
          T.gaugeL Cg m ^ (2 * n + 3) * L ^ a := by
  obtain ⟨hsm, hr⟩ := timeReg_layer_ampRows_ring_s_ar_1_aux_ampRowsCrude (T.pl.P m) R K₄
      (T.pl.N (m - 1)) (Cr (T.pl.P m).β) hRH n L hBT
  obtain ⟨-, hq⟩ := timeReg_layer_ampRows_ring_s_ar_1_aux_gaugeCr_le Cr Cg hCrle T m t' R K₄
      hRH (2 * n + 3)
  have hL0 : 0 ≤ L := zero_le_one.trans (K₄.P_one.trans hBT.planar.P_le)
  have hK0 : (0 : ℝ) ≤ 2 ^ (2 * n + 4) * Layer.rowG 18 n *
      (2 ^ (2 * n + 2) * Layer.rowG 18 n ^ 2) ^ n +
      2 ^ n * Layer.rowG 18 n := by
    unfold Layer.rowG; positivity
  refine ⟨hsm, fun a ha s hs ↦ (hr a ha s hs).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hK0) (pow_nonneg hL0 a)

/-- Rows restrict to subintervals. -/
private theorem timeReg_layer_ampRows_ring_s_ar_1_aux_subRows {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] (f : ℝ → F') {a b a' b' : ℝ}
    (ha : a ≤ a') (hb : b' ≤ b) (hf : ContDiffOn ℝ ∞ f (Icc a b))
    (n : ℕ) (c : ℕ → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hr : ∀ i ≤ n, ∀ t ∈ Icc a b, ‖iteratedDerivWithin i f (Icc a b) t‖ ≤ c i) :
    ∀ i ≤ n, ∀ t ∈ Icc a' b', ‖iteratedDerivWithin i f (Icc a' b') t‖ ≤ c i := by
  intro i hi t ht
  have htab : t ∈ Icc a b := ⟨ha.trans ht.1, ht.2.trans hb⟩
  rcases lt_or_ge a' b' with hlt | hge
  · rw [iteratedDerivWithin_Icc_subset (i := i) hlt ha hb hf ht]; exact hr i hi t htab
  · have hEq : Icc a' b' = {t} := by grind
    rw [hEq]
    cases i with
    | zero =>
      have h := hr 0 (Nat.zero_le _) t htab
      rw [iteratedDerivWithin_zero] at h ⊢
      exact h
    | succ k =>
      have hacc : ¬AccPt t (𝓟 ({t} : Set ℝ)) := by
        rw [accPt_principal_iff_nhdsWithin, sdiff_self, nhdsWithin_empty]; exact fun h ↦ h.ne rfl
      rw [iteratedDerivWithin_succ, derivWithin_zero_of_not_accPt hacc, norm_zero]
      exact hc _

/-- Assembly of the amplitude rows after the switch on. -/
private theorem timeReg_layer_ampRows_ring_s_ar_1_aux_assembly (Cr Cg : ℝ → ℝ)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (T : Tower.TowerData g κc Pr) (n m : ℕ) (L t' : ℝ)
    (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const)
    (hRH : Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β))
    (hBT : Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₄ n L)
    (htm : T.pl.t m ≤ t') (K₀ : ℝ) (hK₀ : 1 ≤ K₀) (Kl : ℝ)
    (hlate : ∀ a ≤ n, ∀ s ∈ Icc (T.pl.t m) t',
      ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc (T.pl.t m) t') s‖ ≤
        (Kl * T.gaugeL Cg m ^ (3 : ℕ)) * L ^ a) :
    (∀ a ≤ n, ∀ s ∈ Icc (T.pl.t m) t',
      ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc (T.pl.t m) t') s‖ ≤
        (max (2 ^ (2 * n + 4) * Layer.rowG 18 n * (2 ^ (2 * n + 2) * Layer.rowG 18 n ^ 2) ^ n +
          2 ^ n * Layer.rowG 18 n) Kl * K₀ * T.gaugeL Cg m ^ (3 : ℕ)) * L ^ a) ∧
    (∀ a ≤ n, ∀ s ∈ Icc (T.pl.tIn m + (T.pl.N (m - 1))⁻¹) (T.pl.t m),
      ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s))
        (Icc (T.pl.tIn m + (T.pl.N (m - 1))⁻¹) (T.pl.t m)) s‖ ≤
        (max (2 ^ (2 * n + 4) * Layer.rowG 18 n * (2 ^ (2 * n + 2) * Layer.rowG 18 n ^ 2) ^ n +
          2 ^ n * Layer.rowG 18 n) Kl * K₀ * T.gaugeL Cg m ^ (2 * n + 3)) * L ^ a) := by
  set Kg : ℝ := (2 ^ (2 * n + 4) * Layer.rowG 18 n * (2 ^ (2 * n + 2) * Layer.rowG 18 n ^ 2) ^ n +
      2 ^ n * Layer.rowG 18 n) with hKg
  have hKg0 : 0 ≤ Kg := by rw [hKg]; unfold Layer.rowG; positivity
  have hL0 : 0 ≤ L := zero_le_one.trans (K₄.P_one.trans hBT.planar.P_le)
  obtain ⟨_, -⟩ := timeReg_layer_ampRows_ring_s_ar_1_aux_gaugeCr_le Cr Cg hCrle T m t' R K₄ hRH 0
  have hgL0 : 0 ≤ T.gaugeL Cg m := by
    obtain ⟨h0, h1⟩ := timeReg_layer_ampRows_ring_s_ar_1_aux_gaugeCr_le Cr Cg hCrle T
        m t' R K₄ hRH 1
    rw [pow_one, pow_one] at h1; exact h0.trans h1
  have hN1 : 1 ≤ T.pl.N (m - 1) := hRH.gauge.Nprev.1
  have hNi : 0 ≤ (T.pl.N (m - 1))⁻¹ := inv_nonneg.2 (zero_le_one.trans hN1)
  obtain ⟨hsm, hrows⟩ := timeReg_layer_ampRows_ring_s_ar_1_aux_ampRowsCrudeT Cr Cg hCrle T n m L
      t' R K₄ hRH hBT
  refine ⟨fun a ha s hs ↦ (hlate a ha s hs).trans ?_, fun a ha s hs ↦ ?_⟩
  · refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hL0 a)
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hgL0 3)
    calc Kl = Kl * 1 := (mul_one _).symm
      _ ≤ max Kg Kl * K₀ := mul_le_mul (le_max_right _ _) hK₀ zero_le_one
          (hKg0.trans (le_max_left _ _))
  · have hsub := timeReg_layer_ampRows_ring_s_ar_1_aux_subRows (fun s ↦
        Layer.ampGen (R.a s) (R.b s))
        (le_add_of_nonneg_right hNi) htm hsm n
      (fun i ↦ Kg * T.gaugeL Cg m ^ (2 * n + 3) * L ^ i) (fun i ↦ by positivity) hrows a ha s hs
    refine hsub.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hL0 a)
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hgL0 _)
    calc Kg = Kg * 1 := (mul_one _).symm
      _ ≤ max Kg Kl * K₀ := mul_le_mul (le_max_left _ _) hK₀ zero_le_one
          (hKg0.trans (le_max_left _ _))

/-- A time between `t_m` and `t_(k₁+1)` lies in some later stage. -/
private theorem timeReg_layer_ampRows_ring_s_ar_1_aux_locate (T : Tower.TowerData g κc Pr)
    (hsm : StrictMono T.pl.t) (m k₁ : ℕ) {u : ℝ}
    (hmu : T.pl.t m ≤ u) (hu : u ≤ T.pl.t (k₁ + 1)) : ∃ k : ℕ, m ≤ k ∧
    u ∈ Ico (T.pl.t k) (T.pl.t (k + 1)) := by
  classical
  have hex : ∃ k : ℕ, u < T.pl.t (k + 1) := ⟨k₁ + 1, lt_of_le_of_lt hu (hsm (by omega))⟩
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
  · have h : u < T.pl.t (Nat.find hex + 1) := Nat.find_spec hex
    have : m < Nat.find hex + 1 := hsm.lt_iff_lt.1 (lt_of_le_of_lt hmu h)
    omega
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0]; exact (hsm.monotone (Nat.zero_le m)).trans hmu
    · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at hmin
      exact not_lt.1 hmin

/-- The amplitude rows on the late window after `t_m`, of size `Kl P³ L^a`. -/
private theorem timeReg_layer_ampRows_ring_s_ar_1_aux_lateWindow (NStar Cr Cg : ℝ → ℝ)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (n : ℕ)
    (Kn : ℝ) (hKn : 1 ≤ Kn)
    (hnodeRel : ∀ m, 1 ≤ m → ∀ j', 1 ≤ j' → j' ≤ n + 1 → j' ≤ Tower.m0β (T.pl.P m).β + 2 →
      ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      (T.pl.t m ≤ t → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn * Snd Cg T n m) * (Kn * Rnd Cg T n m) ^ (j' - 1)) ∧
      (t < T.pl.t m → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn * SndGrow Cg T n m) * (Kn * RndGrow Cg T n m) ^ (j' - 1)))
    (hgen : T.pl.GenRows n) :
    ∃ Kl : ℝ, 0 ≤ Kl ∧ ∀ (m : ℕ), 1 ≤ m → n ≤ (T.pl.P m).m0 → ∀ (K₀ : ℝ), 1 ≤ K₀ →
      (∀ l, 1 ≤ l → l < m → ∃ L Ls Ls' Lv Lv' : ℝ, SolutionConstruction.Reg.rate T.pl Cg l ≤ L ∧
        L ≤ K₀ * envU Cg T n l ∧
        LayerTimeRowsRing Cr Cg K hK χ₀ hχ T n l L Ls Ls' Lv Lv') →
      ∀ (L : ℝ), 1 ≤ L → Kn * Rnd Cg T n m + T.pl.varpiS (m - 1) ≤ L →
      (∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
        ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
        T.IsKinOnRing m t' R → Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
        Layer.AmpBound (T.pl.P m) R →
        Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ → T.pl.N (m - 1) ≤ K₄.P →
        Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₄ n L) →
      ∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
        ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
        T.IsKinOnRing m t' R → Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
        Layer.AmpBound (T.pl.P m) R →
        Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ → T.pl.N (m - 1) ≤ K₄.P →
        ∀ a ≤ n, ∀ s ∈ Icc (T.pl.t m) t',
          ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc (T.pl.t m) t') s‖ ≤
            (Kl * T.gaugeL Cg m ^ (3 : ℕ)) * L ^ a := by
  classical
  have hsf := staircase_facts_ring NStar Cr Cg T hT
  have hmono : Monotone T.pl.t := hsf.t_strictMono.monotone
  have hκ : 0 < κc := hT.kpos
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  have hKn0 : 0 ≤ Kn := zero_le_one.trans hKn
  obtain ⟨CA, hCA0, haGen⟩ :=
    timeReg_layer_ampRows_ring_s_cyl_6_aux_aGen_rate NStar Cr Cg K hK χ₀ hχ η T hT n hgen
  obtain ⟨Cδ₆, hCδ₆0, hSc4⟩ := Snd_le_scale4_parked_ring NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle n
  obtain ⟨CE₅, hCE₅0, hErowsK⟩ := timeReg_layer_ampRows_ring_s_pot_12_aux_ErowsK (g := g)
      (κc := κc) (Pr := Pr) n
  obtain ⟨KE, hKEdef⟩ : ∃ KE : ℝ, KE = CE₅ * ((n : ℝ) + 1) * (1 + 2 * (Kn * Cδ₆)) ^ n := ⟨_, rfl⟩
  have hKE0 : 0 ≤ KE := by rw [hKEdef]; have := mul_nonneg hKn0 hCδ₆0; positivity
  obtain ⟨K₄, hK₄1, hN2⟩ :=
    timeReg_layer_ampRows_ring_s_cyl_6_aux_CEEb_le NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle hCg n
  have hrowG0 : 0 ≤ Layer.rowG 18 n := by unfold Layer.rowG; positivity
  have hKg00 :
      (0 : ℝ) ≤ (2 ^ (2 * 0 + 4) * Layer.rowG 18 0 * (2 ^ (2 * 0 + 2) * Layer.rowG 18 0 ^ 2) ^ 0 +
      2 ^ 0 * Layer.rowG 18 0) := by unfold Layer.rowG; positivity
  refine ⟨CA + K₄ * KE * Kn + 2 ^ n * Layer.rowG 18 n +
      (2 ^ (2 * 0 + 4) * Layer.rowG 18 0 * (2 ^ (2 * 0 + 2) * Layer.rowG 18 0 ^ 2) ^ 0 +
        2 ^ 0 * Layer.rowG 18 0), by positivity, ?_⟩
  intro m hm hcap K₀ _ _ L hL1 hclk hlic k₁ hk₁ t' ht' R K₄' hKin hH hAmp hGl hNP a ha s hs
  have hcap' : n + 1 ≤ Tower.m0β (T.pl.P m).β + 2 := by
    have : Tower.m0β (T.pl.P m).β = (T.pl.P m).m0 := rfl
    omega
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hβ : 0 < (T.pl.P m).β := (T.pl.P m).β_pos
  have ht'I : t' ∈ Icc (T.pl.t k₁) (T.pl.t (k₁ + 1)) := ht'
  have htm : T.pl.t m ≤ t' := (hmono hk₁).trans ht'I.1
  have htIn₁ : T.pl.tIn m ≤ T.pl.t m := by
    change T.pl.t (m - 1) ≤ T.pl.t m; exact hmono (Nat.sub_le m 1)
  have htInlt : T.pl.tIn m < T.pl.t m := by
    change T.pl.t (m - 1) < T.pl.t m; exact hsf.t_strictMono (by omega)
  have htIn0 : 0 ≤ T.pl.tIn m := by
    change 0 ≤ T.pl.t (m - 1); rw [← hsf.t_zero]; exact hmono (Nat.zero_le _)
  have hT2 : T.pl.t (k₁ + 2) < T.pl.Tstar := hsf.t_lt (k₁ + 2)
  have ht'2 : t' < T.pl.t (k₁ + 2) := lt_of_le_of_lt ht'I.2 (hsf.t_strictMono (by omega))
  have ht'T : t' < T.pl.Tstar := ht'2.trans hT2
  have hera' : T.pl.tIn m < t' := lt_of_lt_of_le htInlt htm
  obtain ⟨_, hgCrCg, hgL1⟩ :=
    timeReg_layer_ampRows_ring_s_cyl_6_aux_gaugeCr_le NStar Cr Cg K hK χ₀ hχ η T hT
        hNreg hCrle hCg m hm
  have hgL0 : 0 ≤ T.gaugeL Cg m := zero_le_one.trans hgL1
  have hgL3 : 1 ≤ T.gaugeL Cg m ^ 3 := one_le_pow₀ hgL1
  obtain ⟨K₅, hK₅P, -, -, -, hH5, hGl5, hNP5⟩ :=
    timeReg_layer_ampRows_ring_s_pot_12_aux_kinConstRaise R K₄' (T.pl.N (m - 1))
      (Cr (T.pl.P m).β) hH hGl
  have hBg := hlic k₁ hk₁ t' ht' R K₅ hKin hH5 hAmp hGl5 hNP5
  have hgauge1 : 1 ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) := by rw [← hK₅P]; exact K₅.P_one
  have hgauge0 : 0 ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) := zero_le_one.trans hgauge1
  have hκinv : κc⁻¹ ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) := by
    have h := hH5.gauge.kappa.2.2
    have hg : 0 < ((T.pl.P m).gauge (Cr (T.pl.P m).β))⁻¹ := inv_pos.2 (zero_lt_one.trans_le hgauge1)
    calc κc⁻¹ ≤ (((T.pl.P m).gauge (Cr (T.pl.P m).β))⁻¹)⁻¹ := inv_anti₀ hg h
      _ = (T.pl.P m).gauge (Cr (T.pl.P m).β) := inv_inv _
  have hKl3 : ∀ x : ℝ, x ≤ (CA + K₄ * KE * Kn + 2 ^ n * Layer.rowG 18 n) * T.gaugeL Cg m ^ 3 →
      x ≤ (CA + K₄ * KE * Kn + 2 ^ n * Layer.rowG 18 n +
        (2 ^ (2 * 0 + 4) * Layer.rowG 18 0 * (2 ^ (2 * 0 + 2) * Layer.rowG 18 0 ^ 2) ^ 0 +
          2 ^ 0 * Layer.rowG 18 0)) * T.gaugeL Cg m ^ (3 : ℕ) := by
    intro x hx
    refine hx.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hgL0 3))
    linarith
  rcases eq_or_lt_of_le htm with heq | htmlt
  · have hs0 : s = t' := le_antisymm hs.2 (heq ▸ hs.1)
    have hEq : Icc (T.pl.t m) t' = {s} := by rw [heq, Set.Icc_self, hs0]
    rw [hEq]
    cases a with
    | zero =>
      have hBg0 : Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₄' 0 L :=
        Layer.bgTimeDataRing_mono (hlic k₁ hk₁ t' ht' R K₄' hKin hH hAmp hGl hNP) (Nat.zero_le n)
      obtain ⟨-, hr0⟩ := timeReg_layer_ampRows_ring_s_ar_1_aux_ampRowsCrudeT Cr Cg hCrle T 0 m L
          t' R K₄' hH hBg0
      have hsera : s ∈ Icc (T.pl.tIn m) t' := ⟨htIn₁.trans hs.1, hs.2⟩
      have h := hr0 0 le_rfl s hsera
      have hKG0le :
          (2 ^ (2 * 0 + 4) * Layer.rowG 18 0 * (2 ^ (2 * 0 + 2) * Layer.rowG 18 0 ^ 2) ^ 0 +
          2 ^ 0 * Layer.rowG 18 0) * T.gaugeL Cg m ^ (2 * 0 + 3) * L ^ 0 ≤
          (CA + K₄ * KE * Kn + 2 ^ n * Layer.rowG 18 n +
            (2 ^ (2 * 0 + 4) * Layer.rowG 18 0 * (2 ^ (2 * 0 + 2) * Layer.rowG 18 0 ^ 2) ^ 0 +
              2 ^ 0 * Layer.rowG 18 0)) * T.gaugeL Cg m ^ (3 : ℕ) * L ^ 0 := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hL0 0)
        rw [show (2 * 0 + 3 : ℕ) = 3 from rfl]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hgL0 3)
        have : 0 ≤ K₄ * KE * Kn := by positivity
        have : 0 ≤ (2 : ℝ) ^ n * Layer.rowG 18 n := by positivity
        linarith
      rw [iteratedDerivWithin_zero] at h ⊢
      exact h.trans hKG0le
    | succ k =>
      have hacc : ¬AccPt s (𝓟 ({s} : Set ℝ)) := by
        rw [accPt_principal_iff_nhdsWithin, sdiff_self, nhdsWithin_empty]; exact fun h ↦ h.ne rfl
      rw [iteratedDerivWithin_succ, derivWithin_zero_of_not_accPt hacc, norm_zero]
      positivity
  have htInT : T.pl.tIn m < T.pl.Tstar := hera'.trans ht'T
  have hc0 := hΘ.core (T.pl.tIn m) htIn0 htInT
  have hred : ∀ k, 1 ≤ k → T.StateRed Cg k := fun k hk ↦ (hT.state k hk).1
  have hdiff : ∀ i < m, DifferentiableAt ℝ (T.pl.θL i (T.pl.tIn m)) 0 := by
    intro i hi
    obtain ⟨Cε, -, hjets⟩ := hT.jets
    exact (hjets i (T.pl.tIn m) (show T.pl.t i ≤ T.pl.t (m - 1) from hmono (by omega)) htInT).diffθ
  have hins : T.node m (T.pl.tIn m) = T.xc (T.pl.tIn m) :=
    (hred k₁ (by omega)).node_ins m hm (by omega)
  obtain ⟨hAf, -, -⟩ := Tower.K0e_nbg_Aflat T m t' hera'.le hc0.fderiv
      hc0.differentiableAt hdiff hins
  have hA1 : 1 ≤ T.pl.Aflat4 m := by rw [← hAf]; exact hH5.gauge.Aflat.1
  have hW : Kit.Weight.SubMult 1 (fun a ↦ L ^ a) := timeReg_layer_ampRows_ring_s_ar_1_aux_powW L hL1
  have hW0 : (1 : ℝ) ≤ (fun a : ℕ ↦ L ^ a) 0 := by simp
  have hLW : ∀ a ≤ n, L ^ a ≤ 1 * (fun a : ℕ ↦ L ^ a) a := fun a _ ↦ by simp
  obtain ⟨hξs, hX, hlo, hκs, hP⟩ :=
    timeReg_layer_ampRows_ring_s_pot_12_aux_bbarInputsW3 Cr T n m t' R hKin K₅ hH5 L hBg
    htIn₁ htmlt le_rfl (fun a ↦ L ^ a) 1 hLW
  have hRnd1 := one_le_Rnd NStar Cr Cg T hT hCg n m hm
  have hϖL : T.pl.varpiS (m - 1) ≤ L := by
    have : 0 ≤ Kn * Rnd Cg T n m := mul_nonneg hKn0 (zero_le_one.trans hRnd1)
    linarith
  have hϖ0 : 0 ≤ T.pl.varpiS (m - 1) := (hFS.pos (m - 1)).2.le
  have hψ1 : T.pl.psi0 m ≤ 1 := by
    have h := hH5.gauge.psi0_le
    unfold Tower.TowerData.psi0; linarith
  have has : ContDiffOn ℝ ∞ (T.pl.aGen m) (Icc (T.pl.t m) t') :=
    (timeReg_layer_ampRows_ring_s_pot_12_aux_aGenSmoothEra NStar Cr Cg K hK χ₀ hχ η T hT
      hΘ m hm k₁ hk₁ t' ht').mono (Icc_subset_Icc htIn₁ le_rfl)
  have hA : Kit.Weight.Bdd CA (fun a ↦ L ^ a) n (T.pl.aGen m) (Icc (T.pl.t m) t') := by
    intro a' ha' u hu
    have hI2 : T.pl.t (k₁ + 2) ∈ T.pl.I (k₁ + 1) := ⟨hmono (by omega), le_rfl⟩
    have hAera : ContDiffOn ℝ ∞ (T.pl.aGen m) (Ici (T.pl.tIn m) ∩ Iio (T.pl.t (k₁ + 2))) :=
      (timeReg_layer_ampRows_ring_s_pot_12_aux_aGenSmoothEra NStar Cr Cg K hK χ₀ hχ η T hT hΘ m hm
        (k₁ + 1) (by omega) _ hI2).mono
        (fun u hu ↦ ⟨hu.1, hu.2.le⟩)
    rw [timeReg_layer_ampRows_ring_s_cyl_7_aux_rowsEra (T.pl.aGen m) htIn₁ htmlt ht'2 hAera a' u hu]
    have hutin : T.pl.tIn m < u := lt_of_lt_of_le htInlt hu.1
    have hev : Ici (T.pl.tIn m) =ᶠ[𝓝 u] Ici (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hutin] with w hw
      apply propext
      exact ⟨fun _ ↦ (htIn0.trans hw.le : (0 : ℝ) ≤ w), fun _ ↦ (le_of_lt hw : T.pl.tIn m ≤ w)⟩
    have hset : iteratedDerivWithin a' (T.pl.aGen m) (Ici (T.pl.tIn m)) u =
        iteratedDerivWithin a' (T.pl.aGen m) (Ici 0) u := by
      unfold iteratedDerivWithin; rw [iteratedFDerivWithin_congr_set hev]
    rw [hset]
    obtain ⟨k, hmk, huk⟩ := timeReg_layer_ampRows_ring_s_ar_1_aux_locate T hsf.t_strictMono m k₁
        hu.1 (hu.2.trans ht'I.2)
    have huT : u < T.pl.Tstar := lt_of_le_of_lt (hu.2.trans ht'I.2) (hsf.t_lt (k₁ + 1))
    have h := haGen a' ha' k (hm.trans hmk) m hm hmk u huk huT
    refine h.trans ?_
    change CA * T.pl.psi0 m * T.pl.varpiS (m - 1) ^ a' ≤ CA * L ^ a'
    calc CA * T.pl.psi0 m * T.pl.varpiS (m - 1) ^ a' ≤ CA * 1 * L ^ a' :=
          mul_le_mul (mul_le_mul_of_nonneg_left hψ1 hCA0) (pow_le_pow_left₀ hϖ0 hϖL a')
            (pow_nonneg hϖ0 _) (by positivity)
      _ = CA * L ^ a' := by ring
  have hU1 : 1 ≤ envU Cg T n m :=
    (Snd_scale4_ring_aux_gaugePow_le_envU NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle hCg n m hm
      (Snd_scale4_ring_aux_hE4 (Pr := Pr) Cg n (T.pl.P m).β)).1
  have hLgR : Kn * Rnd Cg T n m ≤ L := by linarith
  obtain ⟨hnodeSm, hrelSm, hδ0, hyδ⟩ :=
    timeReg_layer_ampRows_ring_s_pot_12_aux_nodeRelP NStar Cr Cg K hK χ₀ hχ η T hT hΘ
        hNreg hCrle n Kn hKn
    hnodeRel m hm hcap' k₁ hk₁ t' ht' L hL1 hLgR hU1
  have hInle : ∀ l, l < m → T.pl.tIn l ≤ T.pl.tIn m := fun l hl ↦ by
    change T.pl.t (l - 1) ≤ T.pl.t (m - 1); exact hmono (by omega)
  have hTh := timeReg_layer_ampRows_ring_s_pot_12_aux_bg_thJoint NStar Cr Cg thr4 Kc hKc hNring
      hCg K hK χ₀ hχ η
    hΘ.cutR T hT hΘ hT.base m k₁ hk₁ t' htIn0 hera' ht'2 hT2 hInle hnodeSm hrelSm
  have hKK : n + 2 ≤ (T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2) := by omega
  have hcoreW : ∀ s ∈ Icc (T.pl.t m) t', HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc s) :=
    fun s hs ↦
    hΘ.core s (htIn0.trans (htIn₁.trans hs.1)) (lt_of_le_of_lt hs.2 ht'T)
  have hrowsTh : ∀ i ≤ n, ∀ t ∈ Icc (T.pl.tIn m) t',
      ∀ k ≤ (T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2),
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ (T.nbg m t').Th s x)
        (Icc (T.pl.tIn m) t') t) ≤
        ENNReal.ofReal ((T.pl.P m).gauge (Cr (T.pl.P m).β) ^ (k + 1) * L ^ i) := by
    intro i hi t ht k hk
    have h := hBg.planar.dtThG i hi t ht k hk
    rwa [hK₅P] at h
  have hρle1 : T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cg m ≤ 1 := by
    have h := timeReg_layer_ampRows_ring_s_cyl_6_aux_scaleMono NStar Cr Cg K hK χ₀ hχ η T hT
        hNreg hCrle hCg m hm
    refine h.trans ?_
    obtain ⟨hNe, -, -, hgauge, -, -⟩ :=
      Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle 1 le_rfl
    have hN1pos : 0 < T.pl.N 1 := lt_of_lt_of_le (Real.exp_pos 1) hNe
    have hN1ge1 : 1 ≤ T.pl.N 1 := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
    have hβ1' : (T.pl.P 1).β ≤ 1 / 80 := (T.pl.P 1).β_le
    unfold Tower.TowerData.gaugeL Tower.TowerData.betaL
    calc T.pl.N 1 ^ (-2 + 2 * (T.pl.P 1).β) * (T.pl.P 1).gauge (Cg (T.pl.P 1).β)
        ≤ T.pl.N 1 ^ (-2 + 2 * (T.pl.P 1).β) * T.pl.N 1 ^ ((T.pl.P 1).β / 4) :=
          mul_le_mul_of_nonneg_left hgauge (Real.rpow_nonneg hN1pos.le _)
      _ = T.pl.N 1 ^ (-2 + 2 * (T.pl.P 1).β + (T.pl.P 1).β / 4) := by rw [← Real.rpow_add hN1pos]
      _ ≤ T.pl.N 1 ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1ge1 (by linarith)
      _ = 1 := Real.rpow_zero _
  have hd1 : ∀ s ∈ Icc (T.pl.t m) t', ‖T.nodeRel m s‖ ≤ 1 := fun s hs ↦
    (((hT.older k₁ (hm.trans hk₁) t' ht' m hm hk₁).1).Lnode.dist s
      ⟨htIn₁.trans hs.1, hs.2⟩).trans hρle1
  obtain ⟨hNe, -, -, hgaugeR, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle m hm
  have hNpos : 0 < T.pl.N m := lt_of_lt_of_le (Real.exp_pos 1) hNe
  have hN1 : 1 ≤ T.pl.N m := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hsmall1 : T.pl.N m ^ (-2 + 4 * (T.pl.P m).β) * T.gaugeL Cg m ≤ 1 := by
    have hβ80 : (T.pl.P m).β ≤ 1 / 80 := (T.pl.P m).β_le
    unfold Tower.TowerData.gaugeL
    calc T.pl.N m ^ (-2 + 4 * (T.pl.P m).β) * (T.pl.P m).gauge (Cg (T.pl.P m).β)
        ≤ T.pl.N m ^ (-2 + 4 * (T.pl.P m).β) * T.pl.N m ^ ((T.pl.P m).β / 4) :=
          mul_le_mul_of_nonneg_left hgaugeR (Real.rpow_nonneg hNpos.le _)
      _ = T.pl.N m ^ (-2 + 4 * (T.pl.P m).β + (T.pl.P m).β / 4) := by rw [← Real.rpow_add hNpos]
      _ ≤ T.pl.N m ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = 1 := Real.rpow_zero _
  have hσ0 : 0 ≤ T.pl.sigmaFlat m := Real.sqrt_nonneg _
  obtain ⟨Eb, hEbdef⟩ : ∃ Eb : ℝ, Eb =
      (KE * (T.pl.P m).gauge (Cr (T.pl.P m).β) ^ (n + 3) *
        (Kn * ((envU Cg T n m + T.pl.sigmaFlat m) * T.pl.N m ^
          (-2 + 2 * T.betaL m) * T.gaugeL Cg m))) := ⟨_, rfl⟩
  have hEpack :
      (∀ c : Fin 2, ContDiffOn ℝ ∞ (fun s ↦
        ((T.nbg m t').G s - T.pl.Glt m s) c) (Icc (T.pl.t m) t')) ∧
      ∀ c : Fin 2, Kit.Weight.Bdd Eb (fun a ↦ L ^ a) n (fun s ↦ ((T.nbg m t').G s - T.pl.Glt m s) c)
        (Icc (T.pl.t m) t') := by
    have hE := fun c ↦ hErowsK T m t' (T.pl.t m) htIn₁ htmlt hTh _ hKK
        ((T.pl.P m).gauge (Cr (T.pl.P m).β)) L
      hgauge1 hL0 hrowsTh hcoreW (hrelSm.mono (Icc_subset_Icc htIn₁ le_rfl)) L hL1 le_rfl _ hδ0 hd1
      (fun c' ↦ hyδ (T.pl.t m) le_rfl htmlt c') c
    refine ⟨fun c ↦ (hE c).1, fun c a ha u hu ↦ ((hE c).2 a ha u hu).trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hL0 _)
    rw [hEbdef, hKEdef]
    have hsumg : ∑ q ∈ Finset.range (n + 1), (T.pl.P m).gauge (Cr (T.pl.P m).β) ^ (q + 3) ≤
        ((n : ℝ) + 1) * (T.pl.P m).gauge (Cr (T.pl.P m).β) ^ (n + 3) := by
      have h := Finset.sum_le_card_nsmul (Finset.range (n + 1)) (fun q ↦
          (T.pl.P m).gauge (Cr (T.pl.P m).β) ^ (q + 3))
        ((T.pl.P m).gauge (Cr (T.pl.P m).β) ^ (n + 3)) (fun q hq ↦
          pow_le_pow_right₀ hgauge1 (by have := Finset.mem_range.1 hq; omega))
      simp only [Finset.card_range, nsmul_eq_mul] at h
      exact_mod_cast h
    have hδ0' : 0 ≤ Kn * Snd Cg T n m := hδ0.le
    have hδC : Kn * Snd Cg T n m ≤ Kn * Cδ₆ := by
      have hSp : Snd Cg T n m ≤ Cδ₆ * (T.pl.N m ^ (-2 + 4 * (T.pl.P m).β) * T.gaugeL Cg m) := by
        have h := hSc4 m hm; unfold Snd; exact h
      calc Kn * Snd Cg T n m ≤ Kn *
            (Cδ₆ *
              (T.pl.N m ^ (-2 + 4 * (T.pl.P m).β) * T.gaugeL Cg m)) := mul_le_mul_of_nonneg_left
            hSp hKn0
        _ ≤ Kn * (Cδ₆ * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsmall1 hCδ₆0) hKn0
        _ = Kn * Cδ₆ := by ring
    have hpowδ : (1 + 2 * (Kn * Snd Cg T n m)) ^ n ≤ (1 + 2 * (Kn * Cδ₆)) ^ n :=
      pow_le_pow_left₀ (by linarith) (by linarith) n
    have hSO : Kn * Snd Cg T n m ≤
        Kn * ((envU Cg T n m + T.pl.sigmaFlat m) * T.pl.N m ^
          (-2 + 2 * T.betaL m) * T.gaugeL Cg m) := by
      apply mul_le_mul_of_nonneg_left _ hKn0
      unfold Snd
      have hβL : T.betaL m = (T.pl.P m).β := rfl
      rw [hβL]
      have hp2 : T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [(T.pl.P m).β_pos])
      have hb : T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m ≤
          T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp2 hσ0) hgL0
      calc envU Cg T n m * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m +
            T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m
          ≤ envU Cg T n m * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m +
            T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m := by linarith
        _ = (envU Cg T n m + T.pl.sigmaFlat m) * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) *
            T.gaugeL Cg m := by ring
    calc CE₅ * (∑ q ∈ Finset.range (n + 1), (T.pl.P m).gauge (Cr (T.pl.P m).β) ^ (q + 3)) *
          (1 + 2 * (Kn * Snd Cg T n m)) ^ n * (Kn * Snd Cg T n m)
        ≤ CE₅ * (((n : ℝ) + 1) * (T.pl.P m).gauge (Cr (T.pl.P m).β) ^ (n + 3)) *
          (1 + 2 * (Kn * Cδ₆)) ^ n *
            (Kn * ((envU Cg T n m + T.pl.sigmaFlat m) * T.pl.N m ^
              (-2 + 2 * T.betaL m) * T.gaugeL Cg m)) := by
          have a1 : CE₅ * (∑ q ∈ Finset.range (n + 1),
              (T.pl.P m).gauge (Cr (T.pl.P m).β) ^ (q + 3)) ≤
              CE₅ * (((n : ℝ) + 1) * (T.pl.P m).gauge (Cr (T.pl.P m).β) ^ (n + 3)) :=
                mul_le_mul_of_nonneg_left hsumg hCE₅0
          have a0 : 0 ≤ CE₅ * (∑ q ∈ Finset.range (n + 1),
              (T.pl.P m).gauge (Cr (T.pl.P m).β) ^ (q + 3)) :=
            mul_nonneg hCE₅0 (Finset.sum_nonneg fun q _ ↦ pow_nonneg hgauge0 _)
          have p0 : 0 ≤ (1 + 2 * (Kn * Snd Cg T n m)) ^ n := pow_nonneg (by linarith) _
          exact mul_le_mul (mul_le_mul a1 hpowδ p0 (a0.trans a1)) hSO hδ0'
              (mul_nonneg (a0.trans a1) (p0.trans hpowδ))
      _ = CE₅ * ((n : ℝ) + 1) * (1 + 2 * (Kn * Cδ₆)) ^ n *
          (T.pl.P m).gauge (Cr (T.pl.P m).β) ^ (n + 3) *
            (Kn * ((envU Cg T n m + T.pl.sigmaFlat m) * T.pl.N m ^
              (-2 + 2 * T.betaL m) * T.gaugeL Cg m)) := by ring
  obtain ⟨hEs, hE'⟩ := hEpack
  have hXb0 : 0 ≤ (Layer.rowG 18 n * (T.pl.P m).gauge (Cr (T.pl.P m).β) * 1) := by positivity
  have hξlo : (0 : ℝ) < ((2 : ℝ) ^ (-(1 / 2 : ℝ))) := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨CE, Cκ, _, _, hCE, hCκ, hbbarRows⟩ :=
    timeReg_layer_ampRows_ring_s_pot_12_aux_bbarRowsP (κc := κc) (g := g) (Pr := Pr) n 1
    (Layer.rowG 18 n * (T.pl.P m).gauge (Cr (T.pl.P m).β) * 1) ((2 : ℝ) ^ (-(1 / 2 : ℝ)))
      le_rfl hXb0 hξlo hκ
  obtain ⟨-, hrows⟩ := hbbarRows T m hm t' R hKin hAf hA1 htIn₁ htmlt le_rfl hW hW0 hξs hX hlo CA
      has hA Eb hEs hE'
    ((T.pl.P m).gauge (Cr (T.pl.P m).β) * 1) hκs (by rw [← hK₅P]; exact hP)
  have h := hrows a ha s hs
  refine h.trans (mul_le_mul_of_nonneg_right (hKl3 _ ?_) (pow_nonneg hL0 a))
  have h1 : CA ≤ CA * T.gaugeL Cg m ^ 3 := le_mul_of_one_le_right hCA0 hgL3
  have h2 : CE * Eb ≤ K₄ * KE * Kn * T.gaugeL Cg m ^ 3 := by
    have h := hN2 m hm hcap' Kn KE hKn0 hKE0
    rw [hCE, hEbdef]
    exact h.trans (le_mul_of_one_le_right (by positivity) hgL3)
  have h3 : Cκ * ((T.pl.P m).gauge (Cr (T.pl.P m).β) * 1) ≤
      2 ^ n * Layer.rowG 18 n * T.gaugeL Cg m ^ 3 := by
    rw [hCκ]
    have hg3 : (T.pl.P m).gauge (Cr (T.pl.P m).β) ^ 3 ≤ T.gaugeL Cg m ^ 3 :=
      pow_le_pow_left₀ hgauge0 hgCrCg 3
    calc 2 ^ n * 1 * κc⁻¹ * (Layer.rowG 18 n * (T.pl.P m).gauge (Cr (T.pl.P m).β) * 1) *
          ((T.pl.P m).gauge (Cr (T.pl.P m).β) * 1)
        = 2 ^ n * Layer.rowG 18 n * (κc⁻¹ * (T.pl.P m).gauge (Cr (T.pl.P m).β) *
          (T.pl.P m).gauge (Cr (T.pl.P m).β)) := by ring
      _ ≤ 2 ^ n * Layer.rowG 18 n *
          ((T.pl.P m).gauge (Cr (T.pl.P m).β) * (T.pl.P m).gauge (Cr (T.pl.P m).β) *
            (T.pl.P m).gauge (Cr (T.pl.P m).β)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκinv hgauge0) hgauge0
      _ = 2 ^ n * Layer.rowG 18 n * (T.pl.P m).gauge (Cr (T.pl.P m).β) ^ 3 := by ring
      _ ≤ 2 ^ n * Layer.rowG 18 n * T.gaugeL Cg m ^ 3 :=
        mul_le_mul_of_nonneg_left hg3 (by positivity)
  calc CA + CE * Eb + Cκ * ((T.pl.P m).gauge (Cr (T.pl.P m).β) * 1)
      ≤ CA * T.gaugeL Cg m ^ 3 + K₄ * KE * Kn * T.gaugeL Cg m ^ 3 + 2 ^ n * Layer.rowG 18 n *
        T.gaugeL Cg m ^ 3 := by linarith
    _ = (CA + K₄ * KE * Kn + 2 ^ n * Layer.rowG 18 n) * T.gaugeL Cg m ^ 3 := by ring

/-- The time rows of the amplitude generator of a ring layer: on the window after the switch on, of
size `Kb K₀ P^(2n+3) L^a`, and on the late window. -/
theorem timeReg_layer_ampRows_ring (NStar Cr Cg : ℝ → ℝ)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (n : ℕ)
    (Kn : ℝ) (hKn : 1 ≤ Kn)
    (hnodeRel : ∀ m, 1 ≤ m → ∀ j', 1 ≤ j' → j' ≤ n + 1 → j' ≤ Tower.m0β (T.pl.P m).β + 2 →
      ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      (T.pl.t m ≤ t → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn * Snd Cg T n m) * (Kn * Rnd Cg T n m) ^ (j' - 1)) ∧
      (t < T.pl.t m → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn * SndGrow Cg T n m) * (Kn * RndGrow Cg T n m) ^ (j' - 1)))
    (hgen : T.pl.GenRows n) :
    ∃ Kb : ℝ, 0 ≤ Kb ∧ ∀ (m : ℕ), 1 ≤ m → n ≤ (T.pl.P m).m0 → ∀ (K₀ : ℝ), 1 ≤ K₀ →
      (∀ l, 1 ≤ l → l < m → ∃ L Ls Ls' Lv Lv' : ℝ, SolutionConstruction.Reg.rate T.pl Cg l ≤ L ∧
        L ≤ K₀ * envU Cg T n l ∧
        LayerTimeRowsRing Cr Cg K hK χ₀ hχ T n l L Ls Ls' Lv Lv') →
      ∀ (L : ℝ), 1 ≤ L → Kn * Rnd Cg T n m + T.pl.varpiS (m - 1) ≤ L →
      (∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
        ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
        T.IsKinOnRing m t' R → Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
        Layer.AmpBound (T.pl.P m) R →
        Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ → T.pl.N (m - 1) ≤ K₄.P →
        Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₄ n L) →
      ∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
        ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
        T.IsKinOnRing m t' R → Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
        Layer.AmpBound (T.pl.P m) R →
        Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ → T.pl.N (m - 1) ≤ K₄.P →
        (∀ a ≤ n, ∀ s ∈ Icc (T.pl.t m) t',
          ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc (T.pl.t m) t') s‖ ≤
            (Kb * K₀ * T.gaugeL Cg m ^ (3 : ℕ)) * L ^ a) ∧
        (∀ a ≤ n, ∀ s ∈ Icc (T.pl.tIn m + (T.pl.N (m - 1))⁻¹) (T.pl.t m),
          ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s))
            (Icc (T.pl.tIn m + (T.pl.N (m - 1))⁻¹) (T.pl.t m)) s‖ ≤
            (Kb * K₀ * T.gaugeL Cg m ^ (2 * n + 3)) * L ^ a) := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  obtain ⟨Kl, hKl0, hlate⟩ :=
    timeReg_layer_ampRows_ring_s_ar_1_aux_lateWindow NStar Cr Cg hNreg K hK χ₀ hχ η thr4 Kc hKc
        hNring hCg hCrle T hT hΘ n Kn hKn hnodeRel hgen
  refine ⟨max (2 ^ (2 * n + 4) * Layer.rowG 18 n * (2 ^ (2 * n + 2) * Layer.rowG 18 n ^ 2) ^ n +
      2 ^ n * Layer.rowG 18 n) Kl, le_max_of_le_right hKl0, ?_⟩
  intro m hm hcap K₀ hK₀ hpre L hL1 hclk hlic k₁ hk₁ t' ht' R K₄ hKin hRH hAmp hGl hNP
  have ht'I : t' ∈ Icc (T.pl.t k₁) (T.pl.t (k₁ + 1)) := ht'
  have htm : T.pl.t m ≤ t' := (hSF.t_strictMono.monotone hk₁).trans ht'I.1
  exact timeReg_layer_ampRows_ring_s_ar_1_aux_assembly Cr Cg hCrle T n m L t' R K₄ hRH
      (hlic k₁ hk₁ t' ht' R K₄ hKin hRH hAmp hGl hNP) htm K₀ hK₀ Kl
    (hlate m hm hcap K₀ hK₀ hpre L hL1 hclk hlic k₁ hk₁ t' ht' R K₄ hKin hRH hAmp hGl hNP)

/-- Explicit bound of the amplitude generator rows on the late window in terms of the gauge and the
error rows. -/
theorem bbarOnWindow3_ring (Cr : ℝ → ℝ) (T : Tower.TowerData g κc Pr) (hκ : 0 < κc)
    (n l : ℕ) (hl : 1 ≤ l) (k : ℕ) (L : ℝ)
    (hbgm : ∀ (R : Layer.NodeRecipeKin κc (T.pl.P l).M (T.nbg l (T.pl.t (k + 1))))
      (K₄ : Layer.S4Const),
      T.IsKinOnRing l (T.pl.t (k + 1)) R →
      Layer.RecipeHyp (T.pl.P l) R K₄ (T.pl.N (l - 1)) (Cr (T.pl.P l).β) →
      Layer.AmpBound (T.pl.P l) R →
      Layer.S4GlobalHypRing (T.nbg l (T.pl.t (k + 1))) (T.pl.P l) K₄ → T.pl.N (l - 1) ≤ K₄.P →
      Layer.BgTimeDataRing κc (T.pl.P l) (T.nbg l (T.pl.t (k + 1))) K₄ n L)
    (R : Layer.NodeRecipeKin κc (T.pl.P l).M (T.nbg l (T.pl.t (k + 1))))
    (hKin : T.IsKinOnRing l (T.pl.t (k + 1)) R)
    (K₄ : Layer.S4Const) (hH : Layer.RecipeHyp (T.pl.P l) R K₄ (T.pl.N (l - 1)) (Cr (T.pl.P l).β))
    (hAmp : Layer.AmpBound (T.pl.P l) R)
    (hGl : Layer.S4GlobalHypRing (T.nbg l (T.pl.t (k + 1))) (T.pl.P l) K₄)
    (hAf : (T.nbg l (T.pl.t (k + 1))).Aflat = T.pl.Aflat4 l) (hA1 : 1 ≤ T.pl.Aflat4 l)
    (Lg : ℝ) (hLLg : L ≤ Lg)
    {t₁ : ℝ} (ht₁ : T.pl.tIn l ≤ t₁) (ht₁' : t₁ < T.pl.t (k + 1))
    (Ab : ℝ) (has : ContDiffOn ℝ ∞ (T.pl.aGen l) (Icc t₁ (T.pl.t (k + 1))))
    (hA : Kit.Weight.Bdd Ab (fun a ↦ Lg ^ a) n (T.pl.aGen l) (Icc t₁ (T.pl.t (k + 1))))
    (Eb : ℝ) (hEs : ∀ c : Fin 2,
      ContDiffOn ℝ ∞ (fun s ↦ ((T.nbg l (T.pl.t (k + 1))).G s - T.pl.Glt l s) c)
      (Icc t₁ (T.pl.t (k + 1))))
    (hE : ∀ c : Fin 2, Kit.Weight.Bdd Eb (fun a ↦ Lg ^ a) n (fun s ↦
      ((T.nbg l (T.pl.t (k + 1))).G s - T.pl.Glt l s) c)
      (Icc t₁ (T.pl.t (k + 1)))) :
      ContDiffOn ℝ ∞ (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ (T.pl.t (k + 1))) ∧
      ∀ a ≤ n, ∀ s ∈ Icc t₁ (T.pl.t (k + 1)),
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ (T.pl.t (k + 1))) s‖ ≤
          (Ab +
            (2 ^ n * 1 * (2 ^ n * 1 * (Layer.rowG 18 n * (T.pl.P l).gauge (Cr (T.pl.P l).β) * 1) +
            2 ^ n * 1 * (Layer.rowG 18 n * (T.pl.P l).gauge (Cr (T.pl.P l).β) * 1)) *
                  ((max 1
                    (2 ^ n * 1 * (2 ^ n * 1 *
                      (Layer.rowG 18 n * (T.pl.P l).gauge (Cr (T.pl.P l).β) * 1) *
                      (Layer.rowG 18 n * (T.pl.P l).gauge (Cr (T.pl.P l).β) * 1) +
                      2 ^ n * 1 * (Layer.rowG 18 n * (T.pl.P l).gauge (Cr (T.pl.P l).β) * 1) *
                      (Layer.rowG 18 n * (T.pl.P l).gauge (Cr (T.pl.P l).β) * 1)) /
                    ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2)) ^ n / ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2)) * Eb +
            (2 ^ n * 1 * κc⁻¹ * (Layer.rowG 18 n * (T.pl.P l).gauge (Cr (T.pl.P l).β) * 1)) *
              ((T.pl.P l).gauge (Cr (T.pl.P l).β) * 1)) * Lg ^ a := by
  obtain ⟨K₅, hK₅P, -, -, -, hH5, hGl5, hNP⟩ :=
    timeReg_layer_ampRows_ring_s_pot_12_aux_kinConstRaise R K₄ (T.pl.N (l - 1))
      (Cr (T.pl.P l).β) hH hGl
  have hBg := hbgm R K₅ hKin hH5 hAmp hGl5 hNP
  have hL1 : 1 ≤ L := le_trans K₅.P_one hBg.planar.P_le
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hLg1 : 1 ≤ Lg := hL1.trans hLLg
  have hLg0 : 0 < Lg := lt_of_lt_of_le zero_lt_one hLg1
  have hW : Kit.Weight.SubMult 1 (fun a ↦ Lg ^ a) :=
    ⟨fun a ↦ pow_pos hLg0 a, fun i j ↦ by rw [one_mul, pow_add]⟩
  have hW0 : (1 : ℝ) ≤ (fun a : ℕ ↦ Lg ^ a) 0 := by simp
  have hLW : ∀ a ≤ n, L ^ a ≤ 1 * (fun a : ℕ ↦ Lg ^ a) a := fun a _ ↦ by
    rw [one_mul]; exact pow_le_pow_left₀ hL0 hLLg a
  obtain ⟨hξs, hX, hlo, hκs, hP⟩ :=
    timeReg_layer_ampRows_ring_s_pot_12_aux_bbarInputsW3 Cr T n l (T.pl.t (k + 1)) R
        hKin K₅ hH5 L hBg
    ht₁ ht₁' le_rfl (fun a ↦ Lg ^ a) 1 hLW
  have hg0 : 0 ≤ (T.pl.P l).gauge (Cr (T.pl.P l).β) :=
    zero_le_one.trans (K₅.P_one.trans hH5.gauge.P)
  have hXb0 : 0 ≤ Layer.rowG 18 n * (T.pl.P l).gauge (Cr (T.pl.P l).β) * 1 := by
    have : 0 ≤ Layer.rowG 18 n := by unfold Layer.rowG; positivity
    positivity
  have hξlo : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨CE, Cκ, -, -, hCE, hCκ, hmain⟩ :=
    timeReg_layer_ampRows_ring_s_pot_12_aux_bbarRowsP (κc := κc) (g := g) (Pr := Pr) n 1
    (Layer.rowG 18 n * (T.pl.P l).gauge (Cr (T.pl.P l).β) * 1) ((2 : ℝ) ^ (-(1 / 2 : ℝ)))
      le_rfl hXb0 hξlo hκ
  obtain ⟨hsm, hrows⟩ := hmain T l hl (T.pl.t (k + 1)) R hKin hAf hA1 ht₁ ht₁' le_rfl hW hW0 hξs hX
      hlo Ab has hA Eb hEs hE
    ((T.pl.P l).gauge (Cr (T.pl.P l).β) * 1) hκs (by rw [← hK₅P]; exact hP)
  refine ⟨hsm, fun a ha s hs ↦ ?_⟩
  have h := hrows a ha s hs
  rw [hCE, hCκ] at h
  exact h

/-- Rows of `s ↦ f(s, e(s))` along a small smooth path `e` from the mixed rows of `f`. -/
theorem transportH_val_ring (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {a b : ℝ}, a < b → ∀ (f : ℝ → R2 → ℝ) (S : Set R2), IsOpen S →
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a b ×ˢ S) →
    ∀ (P L Lg : ℝ), 0 ≤ P → 0 ≤ L → 1 ≤ Lg → L ≤ Lg →
    (∀ p ≤ j, ∀ k ≤ j, ∀ t ∈ Icc a b,
      Analysis.cnormOn S k (fun x ↦ iteratedDerivWithin p (fun s ↦ f s x) (Icc a b) t) ≤
        ENNReal.ofReal (P ^ (k + 1) * L ^ p)) →
    ∀ (e : ℝ → R2), ContDiffOn ℝ ∞ e (Icc a b) → ∀ (ρ : ℝ), 0 < ρ →
    (∀ s ∈ Icc a b, ∀ x ∈ Metric.ball (0 : R2) ρ, x + e s ∈ S) →
    ∀ (δ : ℝ), 0 < δ → δ ≤ 1 →
    (∀ c' : Fin 2, Kit.Weight.Bdd δ (fun l ↦ Lg ^ l) j (fun s ↦ e s c') (Icc a b)) →
    ∀ i ≤ j, ∀ t ∈ Icc a b,
      |iteratedDerivWithin i (fun s ↦ f s (e s)) (Icc a b) t| ≤
          C * (∑ q ∈ Finset.range (j + 1), P ^ (q + 1)) * Lg ^ i := by
  obtain ⟨C, hC0, hT⟩ := rowTransportOn_ring j 0
  refine ⟨C * (j + 1) * 3 ^ j, by positivity, ?_⟩
  intro a b hab f S hS hf P L Lg hP hL hLg hLLg hrows e he ρ hρ hprobe δ hδ hδ1 heB i hi t ht
  have hLg0 : 0 < Lg := lt_of_lt_of_le one_pos hLg
  set T₁ : ℝ := Lg * (b - a) with hT₁def
  have hT₁ : 0 < T₁ := mul_pos hLg0 (by linarith)
  set ψ : ℝ → ℝ := fun τ ↦ a + τ / Lg with hψdef
  have hψmaps : MapsTo ψ (Icc 0 T₁) (Icc a b) := by
    intro τ hτ
    refine ⟨by simp only [hψdef]; linarith [div_nonneg hτ.1 hLg0.le], ?_⟩
    simp only [hψdef]
    have : τ / Lg ≤ b - a := by rw [div_le_iff₀ hLg0, hT₁def] at *; linarith [hτ.2]
    linarith
  have hψsm : ContDiff ℝ ∞ ψ := contDiff_const.add (contDiff_id.div_const _)
  have hφψ : ∀ s, ψ (Lg * (s - a)) = s := fun s ↦ by simp only [hψdef]; field_simp; ring
  have hψφ : ∀ τ, Lg * (ψ τ - a) = τ := fun τ ↦ by simp only [hψdef]; field_simp; ring
  have haff := SolutionConstruction.lever_excursion_rows_aux_affine Lg a b T₁ hLg0 hab hT₁def
  have hφmem : ∀ s ∈ Icc a b, Lg * (s - a) ∈ Icc 0 T₁ := fun s hs ↦
    ⟨mul_nonneg hLg0.le (by linarith [hs.1]),
      by rw [hT₁def]; exact mul_le_mul_of_nonneg_left (by linarith [hs.2]) hLg0.le⟩
  set ft : ℝ → R2 → ℝ := fun τ x ↦ f (ψ τ) x with hftdef
  set et : ℝ → R2 := fun τ ↦ e (ψ τ) with hetdef
  have hft : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ft z.1 z.2) (Icc 0 T₁ ×ˢ S) :=
    hf.comp ((hψsm.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun z hz ↦ ⟨hψmaps hz.1, hz.2⟩)
  have het : ContDiffOn ℝ ∞ et (Icc 0 T₁) := he.comp hψsm.contDiffOn hψmaps
  have hrowsT : ∀ p ≤ j, ∀ k ≤ 0 + j, ∀ τ ∈ Icc 0 T₁,
      Analysis.cnormOn S k (fun x ↦ iteratedDerivWithin p (fun σ ↦ ft σ x) (Icc 0 T₁) τ) ≤
        ENNReal.ofReal (P ^ (k + 1) * (1 : ℝ) ^ p) := by
    intro p hp k hk τ hτ
    have hτt : ψ τ ∈ Icc a b := hψmaps hτ
    have hpt : ∀ x ∈ S, iteratedDerivWithin p (fun σ ↦ ft σ x) (Icc 0 T₁) τ =
        (Lg ^ p)⁻¹ * iteratedDerivWithin p (fun s ↦ f s x) (Icc a b) (ψ τ) := by
      intro x hx
      have hfx : ContDiffOn ℝ ∞ (fun s ↦ f s x) (Icc a b) :=
        hf.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦ ⟨hs, hx⟩)
      have hpx : ContDiffOn ℝ ∞ (fun σ ↦ ft σ x) (Icc 0 T₁) := hfx.comp hψsm.contDiffOn hψmaps
      have h1 := haff p (fun σ ↦ ft σ x) hpx (ψ τ) hτt
      have hfun : (fun s ↦ ft (Lg * (s - a)) x) = fun s ↦ f s x := by
        funext s; simp only [hftdef, hφψ]
      rw [hfun, hψφ] at h1
      rw [h1, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hLg0.ne'), one_mul]
    rw [BoussinesqBlowup.Evolution.cnormOn_congr hS (g := fun x ↦
        (Lg ^ p)⁻¹ * iteratedDerivWithin p (fun s ↦ f s x) (Icc a b) (ψ τ)) hpt k]
    refine (BoussinesqBlowup.Evolution.cnormOn_const_mul_le ((Lg ^ p)⁻¹)
        (hrows p hp k (by omega) (ψ τ) hτt)).trans ?_
    rw [abs_of_pos (by positivity), one_pow, mul_one]
    apply ENNReal.ofReal_le_ofReal
    rw [inv_mul_le_iff₀ (by positivity)]
    have hLp : L ^ p ≤ Lg ^ p := pow_le_pow_left₀ hL hLLg p
    have hP0 : 0 ≤ P ^ (k + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hLp hP0]
  have hcoordB : ∀ c' : Fin 2, ∀ l ≤ j, ∀ τ ∈ Icc 0 T₁,
      |iteratedDerivWithin l (fun σ ↦ et σ c') (Icc 0 T₁) τ| ≤ δ := by
    intro c' l hl τ hτ
    have hτt : ψ τ ∈ Icc a b := hψmaps hτ
    have hcs : ContDiffOn ℝ ∞ (fun s ↦ e s c') (Icc a b) :=
      (EuclideanSpace.proj (𝕜 := ℝ) c').contDiff.comp_contDiffOn he
    have hpx : ContDiffOn ℝ ∞ (fun σ ↦ et σ c') (Icc 0 T₁) := hcs.comp hψsm.contDiffOn hψmaps
    have h1 := haff l (fun σ ↦ et σ c') hpx (ψ τ) hτt
    have hfun : (fun s ↦ et (Lg * (s - a)) c') = fun s ↦ e s c' := by
      funext s; simp only [hetdef, hφψ]
    rw [hfun, hψφ] at h1
    have hder : iteratedDerivWithin l (fun σ ↦ et σ c') (Icc 0 T₁) τ =
        (Lg ^ l)⁻¹ * iteratedDerivWithin l (fun s ↦ e s c') (Icc a b) (ψ τ) := by
      cas
    have h2 := heB c' l hl (ψ τ) hτt
    rw [hder, abs_mul, abs_inv, abs_of_pos (pow_pos hLg0 l), inv_mul_le_iff₀ (pow_pos hLg0 l)]
    linarith
  have hetNa : ∀ l, 1 ≤ l → l ≤ j →
      ∀ τ ∈ Icc 0 T₁, ‖iteratedDerivWithin l et (Icc 0 T₁) τ‖ ≤ 2 * δ := by
    intro l _ hlj τ hτ
    have e0 := Layer.timeRows_quad_pres_aux_proj hT₁ _ het l _ hτ 0
    have e1 := Layer.timeRows_quad_pres_aux_proj hT₁ _ het l _ hτ 1
    have h0 := hcoordB 0 l hlj τ hτ
    have h1 := hcoordB 1 l hlj τ hτ
    rw [← e0] at h0; rw [← e1] at h1
    calc ‖iteratedDerivWithin l et (Icc 0 T₁) τ‖ ≤ |iteratedDerivWithin l et (Icc 0 T₁) τ 0| +
          |iteratedDerivWithin l et (Icc 0 T₁) τ 1| :=
          norm_le_abs_add_abs _
      _ ≤ 2 * δ := by linarith
  have hprobeT : ∀ τ ∈ Icc 0 T₁, ∀ x ∈ Metric.ball (0 : R2) ρ, x + et τ ∈ S :=
    fun τ hτ x hx ↦ hprobe (ψ τ) (hψmaps hτ) x hx
  have htr := hT hT₁ ft et S (Metric.ball (0 : R2) ρ) hS Metric.isOpen_ball hprobeT hft het
    (fun p k ↦ P ^ (k + 1) * (1 : ℝ) ^ p) (fun p k ↦ by positivity) hrowsT (2 * δ) (by positivity)
      hetNa i hi 0 le_rfl
    (Lg * (t - a)) (hφmem t ht)
  simp only [zero_add] at htr
  have hB : 0 ≤ C * (∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (i + 1),
      P ^ (q + 1) * (1 : ℝ) ^ p) * (1 + 2 * δ) ^ i := by
    positivity
  have hpt := Analysis.abs_iteratedPartialDeriv_le_of_cnormOn hB htr [] (by simp) 0
      (Metric.mem_ball_self hρ)
  simp only [iteratedPartialDeriv_word, zero_add] at hpt
  have hg : ContDiffOn ℝ ∞ (fun σ ↦ ft σ (et σ)) (Icc 0 T₁) :=
    hft.comp (contDiffOn_id.prodMk het) (fun σ hσ ↦
      ⟨hσ, by simpa using hprobeT σ hσ 0 (Metric.mem_ball_self hρ)⟩)
  have h1 := haff i (fun σ ↦ ft σ (et σ)) hg t ht
  have hfun : (fun s ↦ ft (Lg * (s - a)) (et (Lg * (s - a)))) = fun s ↦ f s (e s) := by grind
  rw [hfun] at h1
  rw [h1, abs_mul, abs_of_pos (pow_pos hLg0 i)]
  have hsum : ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (i + 1), P ^ (q + 1) * (1 : ℝ) ^ p ≤
      (j + 1) * ∑ q ∈ Finset.range (j + 1), P ^ (q + 1) := by
    simp only [one_pow, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hin : ∑ q ∈ Finset.range (i + 1), P ^ (q + 1) ≤ ∑ q ∈ Finset.range (j + 1), P ^ (q + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun q _ _ ↦ by positivity
    have hQ0 : 0 ≤ ∑ q ∈ Finset.range (j + 1), P ^ (q + 1) :=
      Finset.sum_nonneg fun q _ ↦ by positivity
    have hij : ((i : ℝ) + 1) ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hi
    push_cast
    nlinarith [Finset.sum_nonneg (fun q (_ : q ∈ Finset.range (i + 1)) ↦
        (by positivity : (0 : ℝ) ≤ P ^ (q + 1)))]
  have h3 : (1 + 2 * δ) ^ i ≤ 3 ^ j := by
    calc (1 + 2 * δ) ^ i ≤ 3 ^ i := pow_le_pow_left₀ (by positivity) (by linarith) i
      _ ≤ 3 ^ j := pow_le_pow_right₀ (by norm_num) hi
  have hLi : 0 < Lg ^ i := pow_pos hLg0 i
  calc Lg ^ i * |iteratedDerivWithin i (fun σ ↦ ft σ (et σ)) (Icc 0 T₁) (Lg * (t - a))|
      ≤ Lg ^ i * (C * (∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (i + 1),
        P ^ (q + 1) * (1 : ℝ) ^ p) * (1 + 2 * δ) ^ i) :=
        mul_le_mul_of_nonneg_left hpt hLi.le
    _ ≤ Lg ^ i * (C * ((j + 1) * ∑ q ∈ Finset.range (j + 1), P ^ (q + 1)) * 3 ^ j) := by
        apply mul_le_mul_of_nonneg_left _ hLi.le
        apply mul_le_mul (mul_le_mul_of_nonneg_left hsum hC0) h3 (by positivity) (by positivity)
    _ = C * (j + 1) * 3 ^ j * (∑ q ∈ Finset.range (j + 1), P ^ (q + 1)) * Lg ^ i := by ring

end SolutionConstruction
end Ring
end EulerBlowup
