/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.SmoothODE
import Mathlib.Analysis.Calculus.ContDiff.Bounds

public import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanStep
import BoussinesqBlowup.Lit.PotentialTheory
public import BoussinesqBlowup.Layer.TimeRates.Shear.StructuredShear

/-!
# The time rows of a layer from the fan bounds

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `ReducedStruct`: The time regularity of the reduced data at order `n`: bounded derivatives of
  `Strue` up to `n`, of the child tilt in slow time up to `n + 1`, of the dressing errors below `n`,
  and smoothness of both.
* `timeReg_layer_aux_ampGen_affine`: The amplitude generator is affine in its two coefficients.
* `timeReg_layer_genRowsT_of_core`: The generator rows of a planar tower bound the amplitude
  generators uniformly after the manoeuvre starts: up to order `n` by one constant `C`, the constant
  of the generator rows times the sum over the orders up to `n` of the bounds on the fan sums.
* `timeReg_layer_aux_transfer_open`: Iterated derivatives within `[0, ∞)` at interior points equal
  those of any function agreeing on the interval.
* `timeReg_layer_aux_transfer_sub`: The same transfer to a subinterval.
* `timeReg_layer_aux_smooth_shear`: The unit shear, the unit vector and the perpendicular of a
  smooth nonvanishing path are smooth.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace SolutionConstruction

open Layer Tower

variable {κ : ℝ} {Pr : Profiles}

open Reg

/-- The time regularity of the reduced data at order `n`: bounded derivatives of `Strue` up to `n`,
of the child tilt in slow time up to `n + 1`, of the dressing errors below `n`, and smoothness of
both. -/
structure ReducedStruct (T : TowerData κ Pr) (n : ℕ) : Prop where
  /-- Bounded derivatives of `Strue`. -/
  strue : ∃ Cpi : ℝ, ∀ i ≤ n, ∀ k, 1 ≤ k → ∀ t ∈ Ico (T.t k) (T.t (k + 1)), t < T.Tstar →
    |iteratedDerivWithin i (T.Strue k) (Ici 0) t| ≤ Cpi
  /-- Bounded slow time derivatives of the child tilt. -/
  childC : ∃ Cpi : ℝ, ∀ i ≤ n + 1, ∀ k, ∀ s ∈ Icc 0 (T.slow k (T.t (k + 1))),
    |iteratedDerivWithin i (fun s' ↦ T.childC k (T.ofSlow k s'))
        (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ Cpi
  /-- Bounded slow time derivatives of the dressing errors. -/
  dress : ∃ Cpi : ℝ, ∀ i, i + 1 ≤ n → ∀ k, ∀ s ∈ Icc 0 (T.slow k (T.t (k + 1))),
        T.ofSlow k s < T.Tstar →
    |iteratedDerivWithin i (T.realEps1 k) (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ Cpi ∧
    |iteratedDerivWithin i (T.realEps2 k) (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ Cpi ∧
    |iteratedDerivWithin i (T.realEps3 k) (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ Cpi ∧
    |iteratedDerivWithin i (T.realLam k) (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ Cpi ∧
    |iteratedDerivWithin i (T.realEta k) (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ Cpi
  /-- `Strue` is smooth on each stage. -/
  strue_smooth : ∀ k, 1 ≤ k → ContDiffOn ℝ ∞ (T.Strue k) (Icc (T.t k) (T.t (k + 1)))
  /-- The child tilt is smooth in slow time. -/
  childC_smooth : ∀ k, ContDiffOn ℝ ∞ (fun s ↦ T.childC k (T.ofSlow k s))
        (Icc 0 (T.slow k (T.t (k + 1))))

/-- The amplitude generator is affine in its two coefficients. -/
theorem timeReg_layer_aux_ampGen_affine (a b : ℝ) :
    Layer.ampGen a b = a • (EuclideanSpace.proj (1 : Fin 2)).smulRight (e 0) +
      b • (EuclideanSpace.proj (0 : Fin 2)).smulRight (e 1) := by
  unfold Layer.ampGen
  congr 1 <;> (ext x i; simp [ContinuousLinearMap.smulRight_apply, smul_smul, mul_comm])

/-- The generator rows of a planar tower bound the amplitude generators uniformly after the
manoeuvre starts: up to order `n` by one constant `C`, the constant of the generator rows times
the sum over the orders up to `n` of the bounds on the fan sums. -/
theorem timeReg_layer_genRowsT_of_core {NStar : ℝ → ℝ} {T : TowerData κ Pr}
    (hT : TowerSpecCore NStar T)
    (hSF : StaircaseFacts T) (n : ℕ) (hgen : T.GenRows n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m, 1 ≤ m → ∀ k', m ≤ k' → ∀ a ≤ n,
      ∀ s ∈ Icc (T.manStart (m + 1)) (T.t (k' + 1)),
        |iteratedDerivWithin a (T.aGen m) (Ici 0) s| ≤ C := by
  obtain ⟨Cgen, hC⟩ := hgen
  have hFS := fan_sched NStar T hT
  choose Ξf hΞf using hFS.xi_sum
  have hΞf0 : ∀ a, 0 ≤ Ξf a := fun a ↦ by simpa using hΞf a 0
  set Ξ : ℝ := ∑ a ∈ Finset.range (n + 1), Ξf a
  have hΞa : ∀ a ≤ n, Ξf a ≤ Ξ := fun a ha ↦
    Finset.single_le_sum (f := Ξf) (fun i _ ↦ hΞf0 i) (Finset.mem_range.2 (by omega))
  have hterm0 : ∀ m' a, 0 ≤ T.psi0 (m' + 1) * T.varpiS m' ^ a := fun m' a ↦
    mul_nonneg (hFS.pos m').1.le (pow_nonneg (hFS.pos m').2.le _)
  have hpart : ∀ a l k, ∑ m' ∈ Finset.Icc l k, T.psi0 (m' + 1) * T.varpiS m' ^ a ≤ Ξf a := by
    intro a l k
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) fun x _ _ ↦ hterm0 x a)
        (hΞf a (k + 1))
    rw [Finset.mem_Icc] at hx; exact Finset.mem_range.2 (by omega)
  refine ⟨max Cgen 0 * Ξ, mul_nonneg (le_max_right _ _) (Finset.sum_nonneg fun a _ ↦ hΞf0 a), ?_⟩
  intro m hm k' _ a ha s hs
  have htm : T.t m < T.manStart (m + 1) := by
    have := ((hT.state (m + 1) (by omega)).man_mem (m + 1) (by omega) le_rfl).1
    simpa using this
  obtain ⟨k, hmk, _, hsk⟩ : ∃ k, m ≤ k ∧ k ≤ k' + 1 ∧ s ∈ Ico (T.t k) (T.t (k + 1)) := by
    classical
    have hlt2 : s < T.t (k' + 2) := hs.2.trans_lt (hSF.t_strictMono (by omega))
    have hex : ∃ j, s < T.t j := ⟨k' + 2, hlt2⟩
    have hj₀s : s < T.t (Nat.find hex) := Nat.find_spec hex
    have hj₀le : Nat.find hex ≤ k' + 2 := Nat.find_le hlt2
    have hmj : m + 1 ≤ Nat.find hex := by
      by_contra h
      push Not at h
      have : T.t (Nat.find hex) ≤ T.t m := hSF.t_strictMono.monotone (by omega)
      linarith [hs.1]
    refine ⟨Nat.find hex - 1, by omega, by omega, ?_, ?_⟩
    · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      push Not at hmin; exact hmin
    · rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega]; exact hj₀s
  have hk1 : 1 ≤ k := hm.trans hmk
  have hsT : s < T.Tstar := hsk.2.trans (hSF.t_lt (k + 1))
  have hrow := (hC a ha k hk1 m hm hmk s hsk hsT).2
  calc |iteratedDerivWithin a (T.aGen m) (Ici 0) s|
      ≤ Cgen * ∑ m' ∈ Finset.Icc (m - 1) k, T.psi0 (m' + 1) * T.varpiS m' ^ a := hrow
    _ ≤ max Cgen 0 * ∑ m' ∈ Finset.Icc (m - 1) k, T.psi0 (m' + 1) * T.varpiS m' ^ a :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Finset.sum_nonneg fun x _ ↦ hterm0 x a)
    _ ≤ max Cgen 0 * Ξ := mul_le_mul_of_nonneg_left ((hpart a _ _).trans (hΞa a ha))
        (le_max_right _ _)

/-- Iterated derivatives within `[0, ∞)` at interior points equal those of any function agreeing on
the interval. -/
theorem timeReg_layer_aux_transfer_open {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] (f g : ℝ → F')
    (a b t : ℝ) (ha : 0 ≤ a) (ht : t ∈ Ioo a b) (hfg : EqOn f g (Icc a b)) (j : ℕ) :
    iteratedDerivWithin j f (Ici 0) t = iteratedDerivWithin j g (Icc a b) t := by
  have hset : (Ici (0 : ℝ) : Set ℝ) =ᶠ[𝓝 t] (Icc a b : Set ℝ) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    apply propext
    exact ⟨fun _ ↦ ⟨hu.1.le, hu.2.le⟩, fun _ ↦ (ha.trans hu.1.le : (0 : ℝ) ≤ u)⟩
  have h1 : iteratedDerivWithin j f (Ici 0) t = iteratedDerivWithin j f (Icc a b) t := by
    unfold iteratedDerivWithin; rw [iteratedFDerivWithin_congr_set hset]
  rw [h1]
  exact iteratedDerivWithin_congr hfg ⟨ht.1.le, ht.2.le⟩

/-- The same transfer to a subinterval. -/
theorem timeReg_layer_aux_transfer_sub {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] (f g : ℝ → F')
    (a t₁ b t : ℝ) (ha : 0 ≤ a) (h1 : a < t₁) (ht : t ∈ Icc t₁ b) (htb : t < b)
    (hfg : EqOn f g (Icc a b))
    (hg : ContDiffOn ℝ ∞ g (Icc a b)) (j : ℕ) :
    iteratedDerivWithin j f (Ici 0) t = iteratedDerivWithin j g (Icc t₁ b) t := by
  rw [timeReg_layer_aux_transfer_open f g a b t ha ⟨h1.trans_le ht.1, htb⟩ hfg j]
  have ht1b : t₁ < b := lt_of_le_of_lt ht.1 htb
  unfold iteratedDerivWithin
  rw [iteratedFDerivWithin_subset (Icc_subset_Icc h1.le le_rfl) (uniqueDiffOn_Icc ht1b)
      (uniqueDiffOn_Icc (h1.trans ht1b))
    (hg.of_le (by exact_mod_cast le_top)) ht]

/-- The unit shear, the unit vector and the perpendicular of a smooth nonvanishing path are smooth.
-/
theorem timeReg_layer_aux_smooth_shear {a b : ℝ} (ξ : ℝ → R2) (hξ : ContDiffOn ℝ ∞ ξ (Icc a b))
    (hne : ∀ s ∈ Icc a b, ξ s ≠ 0) :
    ContDiffOn ℝ ∞ (fun s ↦ Layer.shearCLM (ξ s)) (Icc a b) ∧
    ContDiffOn ℝ ∞ (fun s ↦ ‖ξ s‖⁻¹ • ξ s) (Icc a b) ∧
    ∀ {v : ℝ → R2}, ContDiffOn ℝ ∞ v (Icc a b) → ContDiffOn ℝ ∞ (fun s ↦ perp (v s)) (Icc a b) := by
  have hnorm : ContDiffOn ℝ ∞ (fun s ↦ ‖ξ s‖) (Icc a b) := hξ.norm ℝ hne
  have hnorm0 : ∀ s ∈ Icc a b, ‖ξ s‖ ≠ 0 := fun s hs ↦ norm_ne_zero_iff.2 (hne s hs)
  obtain ⟨Lp, hLp⟩ := timeRows_props_aux_perpL
  have hperp : ∀ {v : ℝ → R2}, ContDiffOn ℝ ∞ v (Icc a b) →
      ContDiffOn ℝ ∞ (fun s ↦ perp (v s)) (Icc a b) := by
    intro v hv
    exact (Lp.contDiff.comp_contDiffOn hv).congr fun s _ ↦ (hLp (v s)).symm
  refine ⟨?_, (hnorm.inv hnorm0).smul hξ, hperp⟩
  have hfun : (fun s ↦ Layer.shearCLM (ξ s)) = fun s ↦ ∑ i : Fin 2, ∑ k : Fin 2,
      ((‖ξ s‖ ^ 2)⁻¹ * (ξ s k * perp (ξ s) i)) • (innerSL ℝ (e k : R2)).smulRight (e i : R2) := by
    funext s; exact Layer.xiShear_timeRows_aux_entries _
  rw [hfun]
  refine ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun k _ ↦ ?_
  have hk : ContDiffOn ℝ ∞ (fun s ↦ ξ s k) (Icc a b) :=
    (EuclideanSpace.proj k : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hξ
  have hi : ContDiffOn ℝ ∞ (fun s ↦ perp (ξ s) i) (Icc a b) :=
    (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn (hperp hξ)
  have hc : ContDiffOn ℝ ∞ (fun s ↦ (‖ξ s‖ ^ 2)⁻¹ * (ξ s k * perp (ξ s) i)) (Icc a b) :=
    ((hnorm.pow 2).inv fun s hs ↦ pow_ne_zero 2 (hnorm0 s hs)).mul (hk.mul hi)
  exact hc.smul contDiffOn_const

end SolutionConstruction
end BoussinesqBlowup
