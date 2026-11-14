/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import BoussinesqBlowup.Evolution.MemberRuns.HistoryFields
import BoussinesqBlowup.StageStep.TheoremH.ChainStep.ClosedHalf
import BoussinesqBlowup.TowerEstimates.TheoremR.Rates
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanBounds
import CAS.CEGA

/-!
# The fan identities and the fan kit

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `fan_ident_aux_slit`: A nonzero vector with tilt below `π` lies in the slit plane after rotation
  by `conj i`.
* `fan_frame_aux_unit`: `unitVec v = (-sin τ, cos τ)` with `τ` the tilt of `v`.
* `fan_frame_aux_shear_smul`: The unit shear along `c w` is the unit shear along `w` for `c ≠ 0`.
* `fan_frame_aux_shear_apply`: The unit shear along `w` maps `x` to `⟨ŵ, x⟩ ŵ^⊥`.
* `fan_frame`: The frame of layer `l`: its unit wave vector in terms of its tilt, and the entries of
  any matrix in that frame written with `cos (2 τ)` and `sin (2 τ)`.
* `fan_kit_aux_deriv`: A weighted bound of order `n + 1` gives a weighted bound of order `n` on the
  derivative, with shifted weights.
* `fan_kit_aux_sincos`: Weighted bounds on `f` give weighted bounds on `sin f` and `cos f` for
  submultiplicative weights.
* `fan_kit_aux_ode`: A solution of `q' = h q` with weighted bounds on `h` and a bound on `q` has
  weighted bounds of the same order.
* `fan_kit_aux_glue`: Bounds on every subinterval of `(c, b₀)` give the bound within `[0, ∞)` on
  `[c, b₀)`.
* `fan_kit_aux_read`: Row bounds within `[0, ∞)` give a weighted bound on a subinterval.
* `fan_kit_aux_readE`: Row bounds within `[0, ∞)` give the same bounds within a subinterval, for
  vector valued functions.
* `fan_kit_aux_finmax`: A monotone family of properties with a witness for each index has one
  witness for all indices up to `n`.
* `fan_kit_aux_dsub`: The iterated derivative of a difference is the difference of the iterated
  derivatives.
* `fan_kit_aux_cmono`: The constant of `fan_kit_aux_sincos` is monotone in `F`.
* `fan_kit_aux_dyad_smooth`: The unit shear along `(-sin τ, cos τ)` is smooth in `τ`.
* `fan_kit_aux_quad`: A bilinear form in coordinates.
* `fan_kit_aux_entry`: The iterated derivatives of a matrix entry are at most those of the matrix.
* `fan_kit_aux_Jdiag`: `⟨v̂, J v̂⟩ = 0`.
* `fan_kit_aux_Jframe`: `⟨v̂, J v̂^⊥⟩ = -1`.
* `fan_kit_aux_trig_cancel`: A trigonometric identity for the difference of two fan rates.
* `fan_kit_aux_toRate`: A weighted bound with an extra factor `ρ` turns into a bound with the
  weights `ρ W ≤ W'`.
* `fan_kit_of_rows`: The fan kit of a planar tower from its fan rows, for a site error field `E`
  with rows where `G` holds.
* `fan_read1_aux_ventry`: The iterated derivatives of a vector coordinate are at most those of the
  vector.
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

/-- A nonzero vector with tilt below `π` lies in the slit plane after rotation by `conj i`. -/
theorem fan_ident_aux_slit (v : R2) (hv : v ≠ 0)
    (hτ : Complex.arg ((⟨v 0, v 1⟩ : ℂ) * (starRingEnd ℂ) Complex.I) < Real.pi) :
    (⟨v 0, v 1⟩ : ℂ) * (starRingEnd ℂ) Complex.I ∈ Complex.slitPlane := by
  obtain ⟨-, -, hn⟩ := Tower.lever_tilt_eq_excursion_aux_geom v
  rw [Complex.mem_slitPlane_iff_arg]
  refine ⟨hτ.ne, fun h0 ↦ hv ?_⟩
  have : ‖v‖ = 0 := by rw [← hn, h0, norm_zero]
  exact norm_eq_zero.1 this

/-- `cos τ = v_1 / ‖v‖` for the tilt `τ` of `v`. -/
private theorem fan_frame_aux_cos (v : R2) (hv : v ≠ 0) :
    Real.cos (Complex.arg ((⟨v 0, v 1⟩ : ℂ) * (starRingEnd ℂ) Complex.I)) = v 1 / ‖v‖ := by
  have h := Tower.lever_tilt_eq_excursion_aux_cos v hv
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  field_simp
  linarith

/-- `unitVec v = (-sin τ, cos τ)` with `τ` the tilt of `v`. -/
theorem fan_frame_aux_unit (v : R2) (hv : v ≠ 0) :
    unitVec v = (-Real.sin (Complex.arg ((⟨v 0, v 1⟩ : ℂ) * (starRingEnd ℂ) Complex.I))) • e 0 +
      Real.cos (Complex.arg ((⟨v 0, v 1⟩ : ℂ) * (starRingEnd ℂ) Complex.I)) • e 1 := by
  rw [fan_ident_aux_sin v, fan_frame_aux_cos v hv]
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  ext i
  fin_cases i <;> simp [unitVec, e] <;> field_simp

/-- The unit shear along `c w` is the unit shear along `w` for `c ≠ 0`. -/
theorem fan_frame_aux_shear_smul (c : ℝ) (hc : c ≠ 0) (w : R2) : Layer.shearCLM (c • w) =
    Layer.shearCLM w := by
  by_cases hw : w = 0
  · simp [hw]
  · have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
    ext x i
    simp only [Layer.shearCLM, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_smul_left, conj_trivial, Tower.frame2D_facts_aux_perp_smul, norm_smul, Real.norm_eq_abs,
        PiLp.smul_apply,
      smul_eq_mul, mul_pow, sq_abs]
    field_simp

/-- The unit shear along `w` maps `x` to `⟨ŵ, x⟩ ŵ^⊥`. -/
theorem fan_frame_aux_shear_apply (w x : R2) (hw : w ≠ 0) :
    Layer.shearCLM w x = inner ℝ (unitVec w) x • perp (unitVec w) := by
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  simp only [Layer.shearCLM, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    unitVec, inner_smul_left, conj_trivial, Tower.frame2D_facts_aux_perp_smul, smul_smul, one_div]
  congr 1
  field_simp

/-- The frame of layer `l`: its unit wave vector in terms of its tilt, and the entries of any matrix
in that frame written with `cos (2 τ)` and `sin (2 τ)`. -/
theorem fan_frame (T : TowerData κ Pr) (l l' : ℕ) (u : ℝ) (h0 : T.xiN l u ≠ 0)
    (h0' : T.xiN l' u ≠ 0)
    (E : R2 →L[ℝ] R2) :
    unitVec (T.xiN l u) = (-Real.sin (T.tauTilt l u)) • e 0 + Real.cos (T.tauTilt l u) • e 1 ∧
    inner ℝ (unitVec (T.xiN l u)) (Layer.shearCLM (T.xi l' u) (perp (unitVec (T.xiN l u)))) =
      -(Real.sin (T.tauTilt l' u - T.tauTilt l u) ^ 2) ∧
    inner ℝ (unitVec (T.xiN l u)) (Layer.shearCLM (T.xi l' u) (unitVec (T.xiN l u))) =
      -(Real.sin (T.tauTilt l' u - T.tauTilt l u) * Real.cos (T.tauTilt l' u - T.tauTilt l u)) ∧
    inner ℝ (unitVec (T.xiN l u)) (E (perp (unitVec (T.xiN l u)))) =
      (inner ℝ (e 0) (E (e 1)) - inner ℝ (e 1) (E (e 0))) / 2
        + (inner ℝ (e 0) (E (e 0)) - inner ℝ (e 1) (E (e 1))) / 2 * Real.sin (2 * T.tauTilt l u)
        - (inner ℝ (e 0) (E (e 1)) + inner ℝ (e 1) (E (e 0))) / 2 * Real.cos (2 * T.tauTilt l u) ∧
    inner ℝ (unitVec (T.xiN l u)) (E (unitVec (T.xiN l u))) =
      (inner ℝ (e 0) (E (e 0)) + inner ℝ (e 1) (E (e 1))) / 2
        - (inner ℝ (e 0) (E (e 0)) - inner ℝ (e 1) (E (e 1))) / 2 * Real.cos (2 * T.tauTilt l u)
        - (inner ℝ (e 0) (E (e 1)) + inner ℝ (e 1) (E (e 0))) / 2 *
          Real.sin (2 * T.tauTilt l u) := by
  have hNl' : 0 < T.N l' := TowerEstimates.TowerData.amp_ode_aux_N_pos T l'
  set s := Real.sin (T.tauTilt l u)
  set c := Real.cos (T.tauTilt l u)
  set s' := Real.sin (T.tauTilt l' u)
  set c' := Real.cos (T.tauTilt l' u)
  have hu : unitVec (T.xiN l u) = (-s) • e 0 + c • e 1 := fan_frame_aux_unit _ h0
  have hu' : unitVec (T.xiN l' u) = (-s') • e 0 + c' • e 1 := fan_frame_aux_unit _ h0'
  have hsh : Layer.shearCLM (T.xi l' u) = Layer.shearCLM (T.xiN l' u) := by
    change Layer.shearCLM (T.N l' • T.xiN l' u) = _
    exact fan_frame_aux_shear_smul _ hNl'.ne' _
  have hu0 : unitVec (T.xiN l u) 0 = -s := by rw [hu]; simp [e]
  have hu1 : unitVec (T.xiN l u) 1 = c := by rw [hu]; simp [e]
  have hu'0 : unitVec (T.xiN l' u) 0 = -s' := by rw [hu']; simp [e]
  have hu'1 : unitVec (T.xiN l' u) 1 = c' := by rw [hu']; simp [e]
  have hp0 : perp (unitVec (T.xiN l u)) 0 = -c := by
    rw [(Tower.frame2D_facts_aux_perp_coord _).1, hu1]
  have hp1 : perp (unitVec (T.xiN l u)) 1 = -s := by
    rw [(Tower.frame2D_facts_aux_perp_coord _).2, hu0]
  have hp'0 : perp (unitVec (T.xiN l' u)) 0 = -c' := by
    rw [(Tower.frame2D_facts_aux_perp_coord _).1, hu'1]
  have hp'1 : perp (unitVec (T.xiN l' u)) 1 = -s' := by
    rw [(Tower.frame2D_facts_aux_perp_coord _).2, hu'0]
  have hE : ∀ x : R2, E x = (x 0) • E (e 0) + (x 1) • E (e 1) := by
    intro x
    have hx : x = (x 0) • e 0 + (x 1) • e 1 := by ext i; fin_cases i <;> simp [e]
    conv_lhs => rw [hx]
    rw [map_add, map_smul, map_smul]
  have hsd : Real.sin (T.tauTilt l' u - T.tauTilt l u) = s' * c - c' * s := by rw [Real.sin_sub]
  have hcd : Real.cos (T.tauTilt l' u - T.tauTilt l u) = c' * c + s' * s := by rw [Real.cos_sub]
  have h2s : Real.sin (2 * T.tauTilt l u) = 2 * s * c := by rw [Real.sin_two_mul]
  have h2c : Real.cos (2 * T.tauTilt l u) = c ^ 2 - s ^ 2 := by
    rw [Real.cos_two_mul, Real.cos_sq']; ring
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  refine ⟨hu, ?_, ?_, ?_, ?_⟩
  · rw [hsh, fan_frame_aux_shear_apply _ _ h0', inner_smul_right,
        BoussinesqBlowup.inner_coord,
      BoussinesqBlowup.inner_coord, hu'0, hu'1, hp0, hp1, hu0, hu1, hp'0, hp'1, hsd]
    ring
  · rw [hsh, fan_frame_aux_shear_apply _ _ h0', inner_smul_right,
        BoussinesqBlowup.inner_coord,
      BoussinesqBlowup.inner_coord, hu'0, hu'1, hu0, hu1, hp'0, hp'1, hsd, hcd]
    ring
  · rw [hE (perp (unitVec (T.xiN l u))), hp0, hp1, inner_add_right, inner_smul_right,
        inner_smul_right,
      hu, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
        inner_smul_left, h2s, h2c]
    simp only [conj_trivial, neg_mul]
    linear_combination (inner ℝ (e 0) (E (e 1)) - inner ℝ (e 1) (E (e 0))) / 2 * hsc
  · rw [hE (unitVec (T.xiN l u)), hu0, hu1, inner_add_right, inner_smul_right, inner_smul_right,
      hu, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
        inner_smul_left, h2s, h2c]
    simp only [conj_trivial, neg_mul]
    linear_combination (inner ℝ (e 0) (E (e 0)) + inner ℝ (e 1) (E (e 1))) / 2 * hsc

/-- A weighted bound of order `n + 1` gives a weighted bound of order `n` on the derivative, with
shifted weights. -/
theorem fan_kit_aux_deriv {F : ℝ} {W : ℕ → ℝ} {n : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (hF : Kit.Weight.Bdd F W (n + 1) f (Icc a b)) :
      Kit.Weight.Bdd F (fun m ↦ W (m + 1)) n (derivWithin f (Icc a b)) (Icc a b) := by
  intro m hm x hx
  have h := hF (m + 1) (by omega) x hx
  rwa [iteratedDerivWithin_succ'] at h

/-- Weighted bounds on `f` give weighted bounds on `sin f` and `cos f` for submultiplicative
weights. -/
theorem fan_kit_aux_sincos {K F : ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hW : Kit.Weight.SubMult K W)
    (hW0 : 1 ≤ W 0) (hfC : ContDiffOn ℝ ∞ f (Icc a b)) (hF0 : 0 ≤ F) :
    ∀ n, Kit.Weight.Bdd F W n f (Icc a b) →
      Kit.Weight.Bdd (F * ((F + 1) * (2 ^ n * K * (F ^ 2 + 1) + 1) ^ n)) W n
        (fun x ↦ Real.sin (f x)) (Icc a b) ∧
      Kit.Weight.Bdd ((F + 1) * (2 ^ n * K * (F ^ 2 + 1) + 1) ^ n) W n (fun x ↦ Real.cos (f x))
        (Icc a b) := by
  have hK := hW.K_pos
  have hU := uniqueDiffOn_Icc hab
  have hdf : ∀ x ∈ Icc a b, HasDerivWithinAt f (derivWithin f (Icc a b) x) (Icc a b) x := fun x hx ↦
    ((hfC.differentiableOn (by simp)) x hx).hasDerivWithinAt
  have hdS : ∀ x ∈ Icc a b, HasDerivWithinAt (fun x ↦ Real.sin (f x))
      (Real.cos (f x) * derivWithin f (Icc a b) x) (Icc a b) x := fun x hx ↦ (hdf x hx).sin
  have hdC : ∀ x ∈ Icc a b, HasDerivWithinAt (fun x ↦ Real.cos (f x))
      (-(Real.sin (f x)) * derivWithin f (Icc a b) x) (Icc a b) x := fun x hx ↦ by
    have := (hdf x hx).cos; simpa [neg_mul] using this
  have hSC : ContDiffOn ℝ ∞ (fun x ↦ Real.sin (f x)) (Icc a b) :=
    Real.contDiff_sin.comp_contDiffOn hfC
  have hCC : ContDiffOn ℝ ∞ (fun x ↦ Real.cos (f x)) (Icc a b) :=
    Real.contDiff_cos.comp_contDiffOn hfC
  have hnSC : ContDiffOn ℝ ∞ (fun x ↦ -Real.sin (f x)) (Icc a b) := hSC.neg
  have hdfC : ContDiffOn ℝ ∞ (derivWithin f (Icc a b)) (Icc a b) :=
    hfC.derivWithin hU (by norm_cast)
  intro n
  induction n with
  | zero =>
    intro hF
    have h0f : ∀ x ∈ Icc a b, |f x| ≤ F * W 0 := fun x hx ↦ by simpa using hF 0 (by omega) x hx
    simp only [pow_zero, mul_one]
    constructor
    · intro m hm x hx
      have hm0 : m = 0 := by omega
      subst hm0
      simp only [iteratedDerivWithin_zero]
      calc |Real.sin (f x)| ≤ |f x| := Real.abs_sin_le_abs
        _ ≤ F * W 0 := h0f x hx
        _ ≤ F * (F + 1) * W 0 := by
          nlinarith [mul_nonneg (mul_nonneg hF0 hF0) (by linarith : (0 : ℝ) ≤ W 0)]
    · intro m hm x _
      have hm0 : m = 0 := by omega
      subst hm0
      simp only [iteratedDerivWithin_zero]
      calc |Real.cos (f x)| ≤ 1 := Real.abs_cos_le_one _
        _ ≤ (F + 1) * W 0 := by nlinarith
  | succ n ih =>
    intro hF
    have hFn : Kit.Weight.Bdd F W n f (Icc a b) := fun m hm x hx ↦ hF m (by omega) x hx
    obtain ⟨hS, hC⟩ := ih hFn
    have hF' : Kit.Weight.Bdd F (fun m ↦ W (m + 1)) n (derivWithin f (Icc a b)) (Icc a b) :=
      fan_kit_aux_deriv hF
    set c : ℝ := (F + 1) * (2 ^ n * K * (F ^ 2 + 1) + 1) ^ n with hc
    have hc1 : 1 ≤ c := by
      have : (1 : ℝ) ≤ (2 ^ n * K * (F ^ 2 + 1) + 1) ^ n :=
        one_le_pow₀
          (by nlinarith [mul_nonneg (mul_nonneg (pow_pos two_pos n).le hK.le)
               (by positivity : (0 : ℝ) ≤ F ^ 2 + 1)])
      nlinarith
    have h0f : ∀ x ∈ Icc a b, |f x| ≤ F * W 0 := fun x hx ↦ by simpa using hF 0 (by omega) x hx
    have hP1 := Kit.Weight.Bdd.mul_shift hab hW (hCC.of_le (by norm_cast; exact le_top))
        (hdfC.of_le (by norm_cast; exact le_top)) hC hF'
    have hSn : Kit.Weight.Bdd (F * c) W n (fun x ↦ -Real.sin (f x)) (Icc a b) := by
      intro m hm x hx
      have := hS m hm x hx
      rwa [iteratedDerivWithin_fun_neg, abs_neg]
    have hP2 := Kit.Weight.Bdd.mul_shift hab hW (hnSC.of_le (by norm_cast; exact le_top))
        (hdfC.of_le (by norm_cast; exact le_top)) hSn hF'
    set c' : ℝ := (F + 1) * (2 ^ (n + 1) * K * (F ^ 2 + 1) + 1) ^ (n + 1) with hc'
    set g : ℝ := 2 ^ (n + 1) * K * (F ^ 2 + 1) + 1 with hg
    have hg1 : (1 : ℝ) ≤ g := by cas
    have hbase : 2 ^ n * K * (F ^ 2 + 1) + 1 ≤ g := by
      have h2n : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ one_le_two (Nat.le_succ n)
      have hm :=
        mul_le_mul_of_nonneg_right h2n (mul_nonneg hK.le (by positivity : (0 : ℝ) ≤ F ^ 2 + 1))
      calc 2 ^ n * K * (F ^ 2 + 1) + 1 = 2 ^ n * (K * (F ^ 2 + 1)) + 1 := by ring
        _ ≤ 2 ^ (n + 1) * (K * (F ^ 2 + 1)) + 1 := by linarith
        _ = g := by rw [hg]; ring
    have hcg : g * c ≤ c' := by
      have h2 : (2 ^ n * K * (F ^ 2 + 1) + 1) ^ n ≤ g ^ n :=
        pow_le_pow_left₀ (by positivity) hbase n
      calc g * c = (F + 1) * (g * (2 ^ n * K * (F ^ 2 + 1) + 1) ^ n) := by rw [hc]; ring
        _ ≤ (F + 1) * (g * g ^ n) := by
            apply mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h2 (by linarith)) (by linarith)
        _ = c' := by rw [hc', ← pow_succ']
    have hA : 2 ^ n * K * c * F ≤ F * c' := by
      have : 2 ^ n * K ≤ g := by nlinarith
      calc 2 ^ n * K * c * F = F * (2 ^ n * K * c) := by ring
        _ ≤ F * (g * c) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (by linarith)) hF0
        _ ≤ F * c' := mul_le_mul_of_nonneg_left hcg hF0
    have hA2 : 2 ^ n * K * (F * c) * F ≤ c' := by
      have : 2 ^ n * K * F ^ 2 ≤ g := by nlinarith
      calc 2 ^ n * K * (F * c) * F = (2 ^ n * K * F ^ 2) * c := by ring
        _ ≤ g * c := mul_le_mul_of_nonneg_right this (by linarith)
        _ ≤ c' := hcg
    have hcc' : c ≤ c' := le_trans (by nlinarith) hcg
    constructor
    · refine Kit.Weight.Bdd.of_deriv hab hdS ?_ (fun x hx ↦
          (Real.abs_sin_le_abs.trans ((h0f x hx).trans ?_)))
      · intro m hm x hx
        exact (hP1 m hm x hx).trans (mul_le_mul_of_nonneg_right hA (hW.pos _).le)
      · have : F ≤ F * c' := by nlinarith
        nlinarith [hW.pos 0]
    · refine Kit.Weight.Bdd.of_deriv hab hdC ?_ (fun x _ ↦ ?_)
      · intro m hm x hx
        exact (hP2 m hm x hx).trans (mul_le_mul_of_nonneg_right hA2 (hW.pos _).le)
      · calc |Real.cos (f x)| ≤ 1 := Real.abs_cos_le_one _
          _ ≤ c' * W 0 := by nlinarith

/-- A solution of `q' = h q` with weighted bounds on `h` and a bound on `q` has weighted bounds of
the same order. -/
theorem fan_kit_aux_ode {K H Q : ℝ} {W : ℕ → ℝ} {q h : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hW : Kit.Weight.SubMult K W)
    (hqC : ContDiffOn ℝ ∞ q (Icc a b)) (hhC : ContDiffOn ℝ ∞ h (Icc a b))
    (hq : ∀ x ∈ Icc a b, HasDerivWithinAt q (h x * q x) (Icc a b) x) (hH : 0 ≤ H)
    (h0 : ∀ x ∈ Icc a b, |q x| ≤ Q * W 0) (n : ℕ)
    (hh : ∀ m, m + 1 ≤ n → ∀ x ∈ Icc a b, |iteratedDerivWithin m h (Icc a b) x| ≤ H * W (m + 1)) :
    Kit.Weight.Bdd (Q * (2 ^ n * K * H + 1) ^ n) W n q (Icc a b) := by
  rcases n with _ | n
  · intro m hm x hx
    have hm0 : m = 0 := by omega
    subst hm0
    simpa using h0 x hx
  · have hh' : Kit.Weight.Bdd H (fun m ↦ W (m + 1)) n h (Icc a b) := fun m hm x hx ↦
        hh m (by omega) x hx
    have h1 := fan_kit_aux_ode1 hab hW hqC hhC hq hH h0 n hh'
    have hK := hW.K_pos
    have hQ : 0 ≤ Q := by
      have := (abs_nonneg _).trans (h0 a ⟨le_rfl, hab.le⟩)
      exact nonneg_of_mul_nonneg_left this (hW.pos 0)
    refine fun m hm x hx ↦ (h1 m hm x hx).trans (mul_le_mul_of_nonneg_right ?_ (hW.pos m).le)
    apply mul_le_mul_of_nonneg_left _ hQ
    apply pow_le_pow_left₀ (by positivity)
    have h2n : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ one_le_two (Nat.le_succ n)
    nlinarith [mul_le_mul_of_nonneg_right h2n (mul_nonneg hK.le hH)]

/-- Bounds on every subinterval of `(c, b₀)` give the bound within `[0, ∞)` on `[c, b₀)`. -/
theorem fan_kit_aux_glue {f : ℝ → ℝ} {a₀ c b₀ B : ℝ} {i : ℕ} (ha : 0 ≤ a₀)
    (hac : a₀ < c) (hcb : c < b₀)
    (hf : ContDiffOn ℝ ∞ f (Icc a₀ b₀))
    (hB : ∀ a b, c < a → a < b → b < b₀ →
      ∀ x ∈ Icc a b, |iteratedDerivWithin i f (Icc a b) x| ≤ B) :
    ∀ x ∈ Ico c b₀, |iteratedDerivWithin i f (Ici 0) x| ≤ B := by
  set g : ℝ → ℝ := fun y ↦ iteratedDerivWithin i f (Icc a₀ b₀) y
  have hgc : ContinuousOn g (Icc a₀ b₀) :=
    hf.continuousOn_iteratedDerivWithin (by norm_cast; exact le_top)
      (uniqueDiffOn_Icc (hac.trans hcb))
  have hev : ∀ y ∈ Ioo a₀ b₀, Icc a₀ b₀ =ᶠ[nhds y] Ici 0 := by
    intro y hy
    have h1 : Ioo a₀ b₀ ∈ nhds y := Ioo_mem_nhds hy.1 hy.2
    filter_upwards [h1] with z hz
    simp only [eq_iff_iff]
    exact ⟨fun _ ↦ (ha.trans hz.1.le : (0 : ℝ) ≤ z), fun _ ↦ ⟨hz.1.le, hz.2.le⟩⟩
  have hgI : ∀ y ∈ Ioo a₀ b₀, iteratedDerivWithin i f (Ici 0) y = g y := fun y hy ↦
    (iteratedDerivWithin_congr_set (hev y hy) i).symm
  have hint : ∀ x ∈ Ioo c b₀, |g x| ≤ B := by
    intro x hx
    set a := (c + x) / 2
    set b := (x + b₀) / 2
    have hca : c < a := by simp only [a]; linarith [hx.1]
    have hab : a < b := by simp only [a, b]; linarith [hx.1, hx.2]
    have hbb : b < b₀ := by simp only [b]; linarith [hx.2]
    have hxab : x ∈ Icc a b :=
      ⟨by simp only [a]; linarith [hx.1], by simp only [b]; linarith [hx.2]⟩
    have h := hB a b hca hab hbb x hxab
    rwa [iteratedDerivWithin_Icc_subset hab (by linarith) hbb.le hf hxab] at h
  intro x hx
  rcases eq_or_lt_of_le hx.1 with heq | hlt
  · subst heq
    rw [hgI c ⟨hac, hcb⟩]
    have hcw : ContinuousWithinAt g (Ioo c b₀) c :=
      ((hgc c ⟨hac.le, hcb.le⟩).mono (fun y hy ↦ ⟨(hac.trans hy.1).le, hy.2.le⟩))
    have hmem : c ∈ closure (Ioo c b₀) := by rw [closure_Ioo hcb.ne]; exact ⟨le_rfl, hcb.le⟩
    have : (nhdsWithin c (Ioo c b₀)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hmem
    have hlim : Filter.Tendsto (fun y ↦ |g y|) (nhdsWithin c (Ioo c b₀)) (nhds |g c|) :=
      (continuous_abs.tendsto _).comp hcw.tendsto
    exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun y hy ↦ hint y hy)
  · rw [hgI x ⟨hac.trans hlt, hx.2⟩]; exact hint x ⟨hlt, hx.2⟩

/-- Row bounds within `[0, ∞)` give a weighted bound on a subinterval. -/
theorem fan_kit_aux_read {f : ℝ → ℝ} {a₀ b₀ a b F : ℝ} {W : ℕ → ℝ} {n : ℕ}
    (hf : ContDiffOn ℝ ∞ f (Icc a₀ b₀)) (h₀ : 0 ≤ a₀) (ha : a₀ < a) (hab : a < b) (hb : b < b₀)
    (hrow : ∀ i ≤ n, ∀ x ∈ Icc a b, |iteratedDerivWithin i f (Ici 0) x| ≤ F * W i) :
    Kit.Weight.Bdd F W n f (Icc a b) := by
  intro i hi x hx
  have hev : Icc a₀ b₀ =ᶠ[nhds x] Ici 0 := by
    have h1 : Ioo a₀ b₀ ∈ nhds x := Ioo_mem_nhds (by linarith [hx.1]) (by linarith [hx.2])
    filter_upwards [h1] with z hz
    simp only [eq_iff_iff]
    exact ⟨fun _ ↦ (h₀.trans hz.1.le : (0 : ℝ) ≤ z), fun _ ↦ ⟨hz.1.le, hz.2.le⟩⟩
  rw [iteratedDerivWithin_Icc_subset hab ha.le hb.le hf hx, iteratedDerivWithin_congr_set hev]
  exact hrow i hi x hx

/-- Row bounds within `[0, ∞)` give the same bounds within a subinterval, for vector valued
functions. -/
theorem fan_kit_aux_readE {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}
    {a₀ b₀ a b : ℝ}
    {B : ℕ → ℝ} {n : ℕ} (hf : ContDiffOn ℝ ∞ f (Icc a₀ b₀)) (h₀ : 0 ≤ a₀) (ha : a₀ < a)
    (hab : a < b) (hb : b < b₀)
    (hrow : ∀ i ≤ n, ∀ x ∈ Icc a b, ‖iteratedDerivWithin i f (Ici 0) x‖ ≤ B i) :
    ∀ i ≤ n, ∀ x ∈ Icc a b, ‖iteratedDerivWithin i f (Icc a b) x‖ ≤ B i := by
  intro i hi x hx
  have hev : Icc a₀ b₀ =ᶠ[nhds x] Ici 0 := by
    have h1 : Ioo a₀ b₀ ∈ nhds x := Ioo_mem_nhds (by linarith [hx.1]) (by linarith [hx.2])
    filter_upwards [h1] with z hz
    simp only [eq_iff_iff]
    exact ⟨fun _ ↦ (h₀.trans hz.1.le : (0 : ℝ) ≤ z), fun _ ↦ ⟨hz.1.le, hz.2.le⟩⟩
  rw [iteratedDerivWithin_Icc_subset hab ha.le hb.le hf hx, iteratedDerivWithin_congr_set hev]
  exact hrow i hi x hx

/-- A monotone family of properties with a witness for each index has one witness for all indices up
to `n`. -/
theorem fan_kit_aux_finmax (P : ℕ → ℝ → Prop) (hmono : ∀ i C C', C ≤ C' → P i C → P i C')
    (h : ∀ i, ∃ C, P i C)
    (n : ℕ) : ∃ C, 0 ≤ C ∧ ∀ i ≤ n, P i C := by
  induction n with
  | zero =>
    obtain ⟨C, hC⟩ := h 0
    exact ⟨max C 0, le_max_right _ _, fun i hi ↦ by grind⟩
  | succ n ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    obtain ⟨C', hC'⟩ := h (n + 1)
    refine ⟨max C C', hC0.trans (le_max_left _ _), fun i hi ↦ ?_⟩
    rcases Nat.lt_or_ge i (n + 1) with hlt | hge
    · exact hmono i C _ (le_max_left _ _) (hC i (by omega))
    · have : i = n + 1 := by omega
      subst this; exact hmono _ C' _ (le_max_right _ _) hC'

/-- The iterated derivative of a difference is the difference of the iterated derivatives. -/
theorem fan_kit_aux_dsub {f g : ℝ → ℝ} {s : Set ℝ} {x : ℝ} {n : ℕ} (hx : x ∈ s)
    (h : UniqueDiffOn ℝ s)
    (hf : ContDiffWithinAt ℝ n f s x) (hg : ContDiffWithinAt ℝ n g s x) :
    iteratedDerivWithin n (fun z ↦ f z - g z) s x = iteratedDerivWithin n f s x -
      iteratedDerivWithin n g s x :=
  iteratedDerivWithin_sub hx h hf hg

/-- The constant of `fan_kit_aux_sincos` is monotone in `F`. -/
theorem fan_kit_aux_cmono (a : ℕ) {K F G : ℝ} (hK : 0 ≤ K) (hF : 0 ≤ F) (hFG : F ≤ G) :
    (F + 1) * (2 ^ a * K * (F ^ 2 + 1) + 1) ^ a ≤ (G + 1) * (2 ^ a * K * (G ^ 2 + 1) + 1) ^ a := by
  have h1 : F ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ hF hFG 2
  have h2 : 2 ^ a * K * (F ^ 2 + 1) + 1 ≤ 2 ^ a * K * (G ^ 2 + 1) + 1 := by
    nlinarith [mul_nonneg (pow_pos two_pos a).le hK]
  have h3 : (0 : ℝ) ≤ 2 ^ a * K * (F ^ 2 + 1) + 1 := by positivity
  exact mul_le_mul (by linarith) (pow_le_pow_left₀ h3 h2 a) (pow_nonneg h3 a) (by linarith)

/-- The unit shear along `(-sin τ, cos τ)` is smooth in `τ`. -/
theorem fan_kit_aux_dyad_smooth : ContDiff ℝ ∞ (fun τ : ℝ ↦
    (innerSL ℝ ((-Real.sin τ) • e 0 + Real.cos τ • e 1 : R2)).smulRight
      (perp ((-Real.sin τ) • e 0 + Real.cos τ • e 1))) := by
  have hu : ContDiff ℝ ∞ (fun τ : ℝ ↦ ((-Real.sin τ) • e 0 + Real.cos τ • e 1 : R2)) :=
    (Real.contDiff_sin.neg.smul contDiff_const).add (Real.contDiff_cos.smul contDiff_const)
  have hp : ContDiff ℝ ∞ (fun τ : ℝ ↦ perp (((-Real.sin τ) • e 0 + Real.cos τ • e 1 : R2))) := by
    have : (fun τ : ℝ ↦ perp (((-Real.sin τ) • e 0 + Real.cos τ • e 1 : R2))) =
        fun τ ↦ (-Real.cos τ) • e 0 + (-Real.sin τ) • e 1 := by
      funext τ; ext i; fin_cases i <;> simp [perp, e]
    rw [this]
    exact (Real.contDiff_cos.neg.smul contDiff_const).add
        (Real.contDiff_sin.neg.smul contDiff_const)
  have hL : ContDiff ℝ ∞ (fun τ : ℝ ↦ innerSL ℝ ((-Real.sin τ) • e 0 + Real.cos τ • e 1 : R2)) :=
    (innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ).contDiff.comp hu
  exact (ContinuousLinearMap.smulRightL ℝ R2 R2).isBoundedBilinearMap.contDiff.comp₂ hL hp

/-- A bilinear form in coordinates. -/
theorem fan_kit_aux_quad (E : R2 →L[ℝ] R2) (v w : R2) :
    inner ℝ v (E w) = v 0 * (w 0 * inner ℝ (e 0) (E (e 0)) + w 1 * inner ℝ (e 0) (E (e 1))) +
      v 1 * (w 0 * inner ℝ (e 1) (E (e 0)) + w 1 * inner ℝ (e 1) (E (e 1))) := by
  have hw : w = (w 0) • e 0 + (w 1) • e 1 := by ext i; fin_cases i <;> simp [e]
  conv_lhs => rw [hw]
  rw [map_add, map_smul, map_smul, BoussinesqBlowup.inner_coord]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, BoussinesqBlowup.inner_coord]
  simp [e]

/-- The iterated derivatives of a matrix entry are at most those of the matrix. -/
theorem fan_kit_aux_entry {E : ℝ → (R2 →L[ℝ] R2)} {s : Set ℝ} {x : ℝ} {n : ℕ}
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hE : ContDiffWithinAt ℝ n E s x) (i j : Fin 2) :
    |iteratedDerivWithin n (fun t ↦ inner ℝ (e i) (E t (e j))) s x| ≤
        ‖iteratedDerivWithin n E s x‖ := by
  set L : (R2 →L[ℝ] R2) →L[ℝ] ℝ :=
    (innerSL ℝ (e i : R2)).comp ((ContinuousLinearMap.apply ℝ R2 (e j))) with hL
  have hfun : (fun t ↦ inner ℝ (e i) (E t (e j))) = fun t ↦ L (E t) := by rfl
  rw [hfun, Layer.timeRows_Xt_aux_clm L hE hs hx]
  have hei : ‖(e i : R2)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [e]
  have hej : ‖(e j : R2)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [e]
  calc |L (iteratedDerivWithin n E s x)| =
        ‖L (iteratedDerivWithin n E s x)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖L‖ * ‖iteratedDerivWithin n E s x‖ := L.le_opNorm _
    _ ≤ 1 * ‖iteratedDerivWithin n E s x‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        rw [hL]
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        have h1 : ‖innerSL ℝ (e i : R2)‖ ≤ 1 := by rw [innerSL_apply_norm, hei]
        have h2 : ‖ContinuousLinearMap.apply ℝ R2 (e j)‖ ≤ 1 := by
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
          rw [ContinuousLinearMap.apply_apply, one_mul]
          calc ‖f (e j)‖ ≤ ‖f‖ * ‖(e j : R2)‖ := f.le_opNorm _
            _ = ‖f‖ := by rw [hej, mul_one]
        calc ‖innerSL ℝ (e i : R2)‖ * ‖ContinuousLinearMap.apply ℝ R2 (e j)‖ ≤ 1 * 1 :=
              mul_le_mul h1 h2 (ContinuousLinearMap.opNorm_nonneg _) zero_le_one
          _ = 1 := one_mul _
    _ = ‖iteratedDerivWithin n E s x‖ := one_mul _

/-- `⟨v̂, J v̂⟩ = 0`. -/
theorem fan_kit_aux_Jdiag (v : R2) : inner ℝ (unitVec v) (Jop (unitVec v)) = 0 := by
  rw [TowerEstimates.classM_rates_J_aux, Tower.frame2D_facts_aux_inner_self_perp]

/-- `⟨v̂, J v̂^⊥⟩ = -1`. -/
theorem fan_kit_aux_Jframe (v : R2) (hv : v ≠ 0) :
    inner ℝ (unitVec v) (Jop (perp (unitVec v))) = -1 := by
  rw [TowerEstimates.classM_rates_J_aux, Layer.perp_perp,
      inner_neg_right,
    real_inner_self_eq_norm_sq, Tower.frame2D_facts_aux_unit_norm v hv]
  norm_num

/-- A trigonometric identity for the difference of two fan rates. -/
theorem fan_kit_aux_trig_cancel (r d s Ω τk τl τq : ℝ) :
    (r + d * Real.sin (2 * τk) - s * Real.cos (2 * τk) + Ω * -(Real.sin (τq - τk) ^ 2)) -
      (r + d * Real.sin (2 * τl) - s * Real.cos (2 * τl) + Ω * -(Real.sin (τq - τl) ^ 2)) =
    Real.sin (τk - τl) * (2 * (d * Real.cos (τk + τl) + s * Real.sin (τk + τl)) +
      Ω * Real.sin (2 * τq - (τk + τl))) := by
  have e1 : Real.sin (2 * τk) - Real.sin (2 * τl) =
      2 * Real.cos (τk + τl) * Real.sin (τk - τl) := by
    rw [show 2 * τk = (τk + τl) + (τk - τl) by ring, show 2 * τl = (τk + τl) - (τk - τl) by ring]
    generalize τk + τl = u
    generalize τk - τl = v
    rw [Real.sin_add, Real.sin_sub]; ring
  have e2 : Real.cos (2 * τk) - Real.cos (2 * τl) =
      -2 * Real.sin (τk + τl) * Real.sin (τk - τl) := by
    rw [show 2 * τk = (τk + τl) + (τk - τl) by ring, show 2 * τl = (τk + τl) - (τk - τl) by ring]
    generalize τk + τl = u
    generalize τk - τl = v
    rw [Real.cos_add, Real.cos_sub]; ring
  have e3 : Real.sin (τq - τk) ^ 2 - Real.sin (τq - τl) ^ 2 =
      -(Real.sin (2 * τq - (τk + τl)) * Real.sin (τk - τl)) := by
    rw [show 2 * τq - (τk + τl) = (τq - τk) + (τq - τl) by ring, show τk - τl =
        (τq - τl) - (τq - τk) by ring]
    generalize τq - τk = A
    generalize τq - τl = B
    rw [Real.sin_add, Real.sin_sub]
    linear_combination (-(Real.sin A ^ 2)) * Real.sin_sq_add_cos_sq B +
        (Real.sin B ^ 2) * Real.sin_sq_add_cos_sq A
  linear_combination d * e1 - s * e2 - Ω * e3

/-- A weighted bound with an extra factor `ρ` turns into a bound with the weights `ρ W ≤ W'`. -/
theorem fan_kit_aux_toRate {F ρ : ℝ} {W W' : ℕ → ℝ} {n : ℕ} {f : ℝ → ℝ} {s : Set ℝ}
    (hF : Kit.Weight.Bdd (F * ρ) W n f s)
    (hF0 : 0 ≤ F) (hρ : ∀ i ≤ n, ρ * W i ≤ W' i) : Kit.Weight.Bdd F W' n f s := by
  intro m hm x hx
  calc |iteratedDerivWithin m f s x| ≤ F * ρ * W m := hF m hm x hx
    _ = F * (ρ * W m) := by ring
    _ ≤ F * W' m := mul_le_mul_of_nonneg_left (hρ m hm) hF0

/-- The fan kit of a planar tower from its fan rows, for a site error field `E` with rows where `G`
holds. -/
theorem fan_kit_of_rows (NStar : ℝ → ℝ) (T : TowerData κ Pr) (hT : TowerSpecCore NStar T)
    (hSF : StaircaseFacts T)
    (E : ℕ → ℝ → R2 →L[ℝ] R2) (G : ℕ → ℕ → ℝ → Prop) (n : ℕ)
    (hold : ∀ k, 1 ≤ k → ∀ t' ∈ T.I k, ∀ m, 1 ≤ m → m ≤ k → T.IntervalL m (T.tIn m) t')
    (hxi : ∀ k, 1 ≤ k → ∀ l, 1 ≤ l → l ≤ k + 1 → ∀ y ∈ Icc (T.tIn l) (T.t (k + 1)), T.xiN l y ≠ 0)
    (hsiteD : ∀ k, 1 ≤ k → ∀ l', l' ≤ k → ∀ a₂, T.t l' ≤ a₂ →
      ContDiffOn ℝ ∞ (Reg.siteD T l') (Icc a₂ (T.t (k + 1))))
    (hEsm : ∀ k, 1 ≤ k → ∀ l', l' ≤ k → ∀ a₂ b₂, T.t k < a₂ → a₂ < b₂ → b₂ < T.t (k + 1) →
      ContDiffOn ℝ ∞ (E l') (Icc a₂ b₂))
    (hpos : ∀ l, 0 < T.psi0 (l + 1) ∧ 0 < T.varpiS l ∧ 0 < T.sigmaFlat l)
    (hU : ∃ C : ℝ, ∀ l k, l ≤ k → Kit.Weight.SubMult C (fun i ↦ T.Ufan l k i))
    (hcur_eq : ∀ l k i, l ≤ k → T.psi0 (l + 1) * T.Ufan l k i = ∑ m ∈ Finset.Icc l k,
      T.psi0 (m + 1) * T.varpiS m ^ i)
    (hterm : ∀ l k i, l ≤ k → ∀ m ∈ Finset.Icc l k, T.psi0 (m + 1) * T.varpiS m ^ i ≤
      T.psi0 (l + 1) * T.Ufan l k i)
    (htilt : ∃ C : ℝ, ∀ i ≤ n, ∀ k, 1 ≤ k → ∀ l, l ≤ k →
      ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), t' < T.Tstar →
      |iteratedDerivWithin i (T.tauTilt l) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc l k,
          T.psi0 (m + 1) * T.varpiS m ^ i)
    (hshear : ∃ C : ℝ, ∀ i ≤ n, ∀ k, 1 ≤ k → ∀ l, l ≤ k →
          ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), t' < T.Tstar →
      |iteratedDerivWithin i (T.Omega l) (Ici 0) t'| ≤ C * T.sigmaFlat l * T.Ufan l k i)
    (hlogA : ∃ C : ℝ, ∀ i, 1 ≤ i → i ≤ n → ∀ k, 1 ≤ k → ∀ l, l ≤ k →
          ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), t' < T.Tstar →
      |iteratedDerivWithin i (fun x ↦ Real.log (T.Agrad l x)) (Ici 0) t'| ≤ C * T.Ufan l k i)
    (herr : ∃ C : ℝ, ∀ i ≤ n, ∀ k, 1 ≤ k → ∀ l', 1 ≤ l' → l' ≤ k →
          ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), t' < T.Tstar →
      G k l' t' → ‖iteratedDerivWithin i (E l') (Ici 0) t'‖ ≤
          C * T.psi0 (l' + 1) * T.varpiS l' * T.Ufan l' k i)
    (hsmooth : ∀ k, 1 ≤ k → ∃ a < T.t k, (∀ l, l ≤ k →
      ContDiffOn ℝ ∞ (T.tauTilt l) (Icc a (T.t (k + 1))) ∧
          ContDiffOn ℝ ∞ (T.Omega l) (Icc a (T.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (T.Agrad l) (Icc a (T.t (k + 1))) ∧
          ContDiffOn ℝ ∞ (fun x ↦ ‖T.xiN l x‖) (Icc a (T.t (k + 1)))) ∧
    ContDiffOn ℝ ∞ (T.Strue k) (Icc a (T.t (k + 1)))) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.t k < a' → a' < b' →
          b' < T.t (k + 1) →
      (∀ l', l' ≤ k + 1 → ∀ y ∈ Icc a' b', T.xiN l' y ≠ 0) ∧
      (∀ l', l' ≤ k → ContDiffOn ℝ ∞ (T.tauTilt l') (Icc a' b') ∧
          ContDiffOn ℝ ∞ (T.Omega l') (Icc a' b') ∧
        ContDiffOn ℝ ∞ (T.Agrad l') (Icc a' b') ∧ ContDiffOn ℝ ∞ (Reg.siteD T l') (Icc a' b') ∧
        ContDiffOn ℝ ∞ (E l') (Icc a' b')) ∧
      Kit.Weight.SubMult M (fun i ↦ T.Ufan lam k i) ∧ 1 ≤ T.Ufan lam k 0 ∧
      (∀ l', l' ≤ lam → Kit.Weight.Bdd (M * T.psi0 (l' + 1)) (fun i ↦ T.Ufan lam k i) n
          (T.tauTilt l') (Icc a' b')) ∧
      (∀ l', lam ≤ l' → l' ≤ k →
        Kit.Weight.Bdd (M * T.psi0 (lam + 1)) (fun i ↦ T.Ufan lam k i) n
          (T.tauTilt l') (Icc a' b')) ∧
      (∀ l', l' ≤ lam → Kit.Weight.Bdd (M * T.sigmaFlat l') (fun i ↦ T.Ufan lam k i) n
          (T.Omega l') (Icc a' b')) ∧
      (∀ l', 1 ≤ l' → l' ≤ lam → l' ≤ k → (∀ y ∈ Icc a' b', G k l' y) → ∀ i j : Fin 2,
        Kit.Weight.Bdd (M * T.psi0 (l' + 1) * T.varpiS l') (fun i ↦ T.Ufan lam k i) n
          (fun s ↦ inner ℝ (e i) ((E l' s) (e j))) (Icc a' b')) ∧
      (∀ l', l' ≤ lam → ∀ m, m + 1 ≤ n → ∀ y ∈ Icc a' b',
        |iteratedDerivWithin m (derivWithin (fun x ↦ Real.log (T.Agrad l' x)) (Icc a' b'))
            (Icc a' b') y| ≤
          M * T.Ufan lam k (m + 1)) := by
  obtain ⟨CU, hU⟩ := hU
  obtain ⟨C1, h1⟩ := htilt
  obtain ⟨C2, h2⟩ := hshear
  obtain ⟨C3, h3⟩ := hlogA
  obtain ⟨C5, h5⟩ := herr
  obtain ⟨CM, hM⟩ := (fan_sched NStar T hT).U_mono
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = 1 + |C1| + |C2| + |C3| + |C5| + |CM| + |CU| := ⟨_, rfl⟩
  have ha1 := abs_nonneg C1
  have ha2 := abs_nonneg C2
  have ha3 := abs_nonneg C3
  have ha5 := abs_nonneg C5
  have haM := abs_nonneg CM
  have haU := abs_nonneg CU
  have hM0 : 0 ≤ M := by linarith
  have hC1M : |C1| ≤ M := by rw [hMdef]; linarith
  have hC2M : |C2| ≤ M := by rw [hMdef]; linarith
  have hC3M : |C3| ≤ M := by rw [hMdef]; linarith
  have hC5M : |C5| ≤ M := by rw [hMdef]; linarith
  have hCMM : |CM| ≤ M := by rw [hMdef]; linarith
  have hCUM : CU ≤ M := by rw [hMdef]; linarith [le_abs_self CU]
  refine ⟨M ^ 2, by nlinarith, ?_⟩
  intro k hk lam hlam a' b' hka hab hbk
  have hψ : ∀ m, 0 < T.psi0 (m + 1) := fun m ↦ (hpos m).1
  have hϖ : ∀ m, 0 < T.varpiS m := fun m ↦ (hpos m).2.1
  have hσp : ∀ m, 0 < T.sigmaFlat m := fun m ↦ (hpos m).2.2
  have hUK : Kit.Weight.SubMult CU (fun i ↦ T.Ufan lam k i) := hU lam k hlam
  have hUKM : Kit.Weight.SubMult (M ^ 2) (fun i ↦ T.Ufan lam k i) :=
    ⟨hUK.pos, fun m n ↦ (hUK.mul_le m n).trans
      (mul_le_mul_of_nonneg_right (by nlinarith) (hUK.pos _).le)⟩
  have hU0 : 1 ≤ T.Ufan lam k 0 := by
    have h := hterm lam k 0 hlam lam (Finset.mem_Icc.2 ⟨le_rfl, hlam⟩)
    rw [pow_zero, mul_one] at h
    exact le_of_mul_le_mul_left (by linarith) (hψ lam)
  have hmono : ∀ l', l' ≤ lam → ∀ i, T.Ufan l' k i ≤ M * T.Ufan lam k i := by
    intro l' hl' i
    calc T.Ufan l' k i ≤ CM * T.Ufan lam k i := hM l' lam k i hl' hlam
      _ ≤ |CM| * T.Ufan lam k i := mul_le_mul_of_nonneg_right (le_abs_self _) (hUK.pos i).le
      _ ≤ M * T.Ufan lam k i := mul_le_mul_of_nonneg_right hCMM (hUK.pos i).le
  have hcurmono : ∀ l', lam ≤ l' → l' ≤ k → ∀ i, T.psi0 (l' + 1) * T.Ufan l' k i ≤
      T.psi0 (lam + 1) * T.Ufan lam k i := by
    intro l' h1' h2' i
    rw [hcur_eq l' k i h2', hcur_eq lam k i hlam]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc h1' le_rfl)
    intro m _ _; exact mul_nonneg (hψ m).le (pow_nonneg (hϖ m).le _)
  have htk1 : T.t (k + 1) < T.Tstar := hSF.t_lt (k + 1)
  have htk0 : 0 < T.t k := by
    have := hSF.t_strictMono (show 0 < k by omega); rwa [hSF.t_zero] at this
  have hJ : ∀ y ∈ Icc a' b', y ∈ Ioo (T.t k) (T.t (k + 1)) ∧ y < T.Tstar ∧
      y ∈ Ico (T.t k) (T.t (k + 1)) :=
    fun y hy ↦ ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, by linarith [hy.2],
      ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  obtain ⟨a₂, ha₂⟩ : ∃ a₂ : ℝ, a₂ = (T.t k + a') / 2 := ⟨_, rfl⟩
  have ha₂k : T.t k < a₂ := by rw [ha₂]; linarith
  have ha₂a : a₂ < a' := by rw [ha₂]; linarith
  have ha₂0 : 0 ≤ a₂ := by linarith
  obtain ⟨b₂, hb₂⟩ : ∃ b₂ : ℝ, b₂ = (b' + T.t (k + 1)) / 2 := ⟨_, rfl⟩
  have hb₂b : b' < b₂ := by rw [hb₂]; linarith
  have hb₂k : b₂ < T.t (k + 1) := by rw [hb₂]; linarith
  obtain ⟨a₀, ha₀, hsm, -⟩ := hsmooth k hk
  have hsub₂ : Icc a₂ (T.t (k + 1)) ⊆ Icc a₀ (T.t (k + 1)) := Icc_subset_Icc (by linarith) le_rfl
  have hsubJ : Icc a' b' ⊆ Icc a₂ (T.t (k + 1)) := Icc_subset_Icc ha₂a.le hbk.le
  have hsubJ' : Icc a' b' ⊆ Icc a₂ b₂ := Icc_subset_Icc ha₂a.le hb₂b.le
  have hUJ := uniqueDiffOn_Icc hab
  have hτC₂ : ∀ l', l' ≤ k → ContDiffOn ℝ ∞ (T.tauTilt l') (Icc a₂ (T.t (k + 1))) :=
    fun l' hl' ↦ (hsm l' hl').1.mono hsub₂
  have hΩC₂ : ∀ l', l' ≤ k → ContDiffOn ℝ ∞ (T.Omega l') (Icc a₂ (T.t (k + 1))) :=
    fun l' hl' ↦ (hsm l' hl').2.1.mono hsub₂
  have hAC₂ : ∀ l', l' ≤ k → ContDiffOn ℝ ∞ (T.Agrad l') (Icc a₂ (T.t (k + 1))) :=
    fun l' hl' ↦ (hsm l' hl').2.2.1.mono hsub₂
  have hEC₂ : ∀ l', l' ≤ k → ContDiffOn ℝ ∞ (E l') (Icc a₂ b₂) :=
    fun l' hl' ↦ hEsm k hk l' hl' a₂ b₂ ha₂k (by linarith) hb₂k
  have hSC₂ : ∀ l', l' ≤ k → ContDiffOn ℝ ∞ (Reg.siteD T l') (Icc a₂ (T.t (k + 1))) := fun l' hl' ↦
    hsiteD k hk l' hl' a₂ ((hSF.t_strictMono.monotone hl').trans ha₂k.le)
  have hne : ∀ l', l' ≤ k + 1 → ∀ y ∈ Icc a' b', T.xiN l' y ≠ 0 := by
    intro l' hl' y hy
    rcases Nat.eq_zero_or_pos l' with h0 | hpos'
    · subst h0; intro h; have h1' := (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T y).1
      rw [h, norm_zero] at h1'; exact zero_ne_one h1'
    · exact hxi k hk l' hpos' hl' y
        ⟨(hSF.t_strictMono.monotone (show l' - 1 ≤ k by omega)).trans
          (hJ y hy).2.2.1, (hJ y hy).1.2.le⟩
  have hApos : ∀ l', l' ≤ k → ∀ y ∈ Icc a₂ (T.t (k + 1)), 0 < T.Agrad l' y := by
    intro l' hl' y hy
    have hyI : y ∈ T.I k := ⟨by linarith [hy.1], hy.2⟩
    rcases Nat.eq_zero_or_pos l' with hl0 | hl1
    · subst hl0
      rw [(TowerEstimates.TowerData.RInputs.prelim_aux_base_data T y).2.2.1]; exact lt_of_lt_of_le
          (by norm_num) T.base.A0_ge
    · have := (hold k hk y hyI l' hl1 hl').A_window y
        ⟨(hSF.t_strictMono.monotone (show l' - 1 ≤ k by omega)).trans (by linarith [hy.1]), le_rfl⟩
        ((hSF.t_strictMono.monotone hl').trans (by linarith [hy.1]))
      linarith [hSF.A_pos l', this.1]
  have hlogC₂ : ∀ l', l' ≤ k →
      ContDiffOn ℝ ∞ (fun x ↦ Real.log (T.Agrad l' x)) (Icc a₂ (T.t (k + 1))) :=
    fun l' hl' ↦ (hAC₂ l' hl').log fun y hy ↦ (hApos l' hl' y hy).ne'
  refine ⟨hne, fun l' hl' ↦
      ⟨(hτC₂ l' hl').mono hsubJ, (hΩC₂ l' hl').mono hsubJ, (hAC₂ l' hl').mono hsubJ,
    (hSC₂ l' hl').mono hsubJ, (hEC₂ l' hl').mono hsubJ'⟩, hUKM, hU0, ?_, ?_, ?_, ?_, ?_⟩
  · intro l' hl'
    refine fan_kit_aux_read (hτC₂ l' (by omega)) ha₂0 ha₂a hab hbk fun i hi y hy ↦ ?_
    have h := h1 i hi k hk l' (by omega) y (hJ y hy).2.2 (hJ y hy).2.1
    rw [← hcur_eq l' k i (by omega)] at h
    have hUi := (hU l' k (by omega)).pos i
    calc |iteratedDerivWithin i (T.tauTilt l') (Ici 0) y| ≤
          C1 * (T.psi0 (l' + 1) * T.Ufan l' k i) := h
      _ ≤ |C1| * (T.psi0 (l' + 1) * T.Ufan l' k i) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg (hψ l').le hUi.le)
      _ ≤ M * (T.psi0 (l' + 1) * (M * T.Ufan lam k i)) :=
          mul_le_mul hC1M (mul_le_mul_of_nonneg_left (hmono l' hl' i) (hψ l').le)
            (mul_nonneg (hψ l').le hUi.le) hM0
      _ = M ^ 2 * T.psi0 (l' + 1) * T.Ufan lam k i := by ring
  · intro l' h1' h2'
    refine fan_kit_aux_read (hτC₂ l' h2') ha₂0 ha₂a hab hbk fun i hi y hy ↦ ?_
    have h := h1 i hi k hk l' h2' y (hJ y hy).2.2 (hJ y hy).2.1
    rw [← hcur_eq l' k i h2'] at h
    have hUi := (hU l' k h2').pos i
    calc |iteratedDerivWithin i (T.tauTilt l') (Ici 0) y| ≤
          C1 * (T.psi0 (l' + 1) * T.Ufan l' k i) := h
      _ ≤ |C1| * (T.psi0 (l' + 1) * T.Ufan l' k i) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg (hψ l').le hUi.le)
      _ ≤ M * (T.psi0 (lam + 1) * T.Ufan lam k i) :=
        mul_le_mul hC1M (hcurmono l' h1' h2' i) (mul_nonneg (hψ l').le hUi.le) hM0
      _ ≤ M ^ 2 * (T.psi0 (lam + 1) * T.Ufan lam k i) :=
          mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg (hψ lam).le (hUK.pos i).le)
      _ = M ^ 2 * T.psi0 (lam + 1) * T.Ufan lam k i := by ring
  · intro l' hl'
    refine fan_kit_aux_read (hΩC₂ l' (by omega)) ha₂0 ha₂a hab hbk fun i hi y hy ↦ ?_
    have h := h2 i hi k hk l' (by omega) y (hJ y hy).2.2 (hJ y hy).2.1
    have hUi := (hU l' k (by omega)).pos i
    calc |iteratedDerivWithin i (T.Omega l') (Ici 0) y| ≤ C2 * T.sigmaFlat l' * T.Ufan l' k i := h
      _ ≤ |C2| * T.sigmaFlat l' * T.Ufan l' k i :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (hσp l').le) hUi.le
      _ ≤ M * T.sigmaFlat l' * (M * T.Ufan lam k i) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hC2M (hσp l').le) (hmono l' hl' i) hUi.le
            (mul_nonneg hM0 (hσp l').le)
      _ = M ^ 2 * T.sigmaFlat l' * T.Ufan lam k i := by ring
  · intro l' hpos hl' hl'k hG i j m hm y hy
    have hEsm := hEC₂ l' hl'k
    have hrow := fan_kit_aux_readE hEsm ha₂0 ha₂a hab hb₂b
      (B := fun i ↦ C5 * T.psi0 (l' + 1) * T.varpiS l' * T.Ufan l' k i) (n := n)
      (fun i hi y hy ↦ h5 i hi k hk l' hpos hl'k y (hJ y hy).2.2 (hJ y hy).2.1 (hG y hy))
    have hUm := (hU l' k hl'k).pos m
    calc |iteratedDerivWithin m (fun s ↦ inner ℝ (e i) ((E l' s) (e j))) (Icc a' b') y|
        ≤ ‖iteratedDerivWithin m (E l') (Icc a' b') y‖ :=
          fan_kit_aux_entry hUJ hy (((hEsm.mono hsubJ').contDiffWithinAt hy).of_le
            (by norm_cast; exact le_top)) i j
      _ ≤ C5 * T.psi0 (l' + 1) * T.varpiS l' * T.Ufan l' k m := hrow m hm y hy
      _ ≤ |C5| * T.psi0 (l' + 1) * T.varpiS l' * T.Ufan l' k m := by
          apply mul_le_mul_of_nonneg_right _ hUm.le
          exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_abs_self _) (hψ l').le) (hϖ l').le
      _ ≤ M * T.psi0 (l' + 1) * T.varpiS l' * (M * T.Ufan lam k m) := by
          apply mul_le_mul _ (hmono l' hl' m) hUm.le
              (mul_nonneg (mul_nonneg hM0 (hψ l').le) (hϖ l').le)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC5M (hψ l').le) (hϖ l').le
      _ = M ^ 2 * T.psi0 (l' + 1) * T.varpiS l' * T.Ufan lam k m := by ring
  · intro l' hl' m hm y hy
    have heq : iteratedDerivWithin m (derivWithin (fun x ↦ Real.log (T.Agrad l' x)) (Icc a' b'))
        (Icc a' b') y =
        iteratedDerivWithin (m + 1) (fun x ↦ Real.log (T.Agrad l' x)) (Icc a' b') y := by
      rw [iteratedDerivWithin_succ']
    rw [heq, iteratedDerivWithin_Icc_subset hab ha₂a.le hbk.le (hlogC₂ l' (by omega)) hy]
    have hev : Icc a₂ (T.t (k + 1)) =ᶠ[nhds y] Ici 0 := by
      have h1' : Ioo a₂ (T.t (k + 1)) ∈ nhds y :=
        Ioo_mem_nhds (by linarith [hy.1]) (by linarith [hy.2])
      filter_upwards [h1'] with z hz
      simp only [eq_iff_iff]
      exact ⟨fun _ ↦ (by linarith [hz.1] : (0 : ℝ) ≤ z), fun _ ↦ ⟨hz.1.le, hz.2.le⟩⟩
    rw [iteratedDerivWithin_congr_set hev]
    have := h3 (m + 1) (by omega) (by omega) k hk l' (by omega) y (hJ y hy).2.2 (hJ y hy).2.1
    have hUm := (hU l' k (by omega)).pos (m + 1)
    calc |iteratedDerivWithin (m + 1) (fun x ↦ Real.log (T.Agrad l' x)) (Ici 0) y| ≤
          C3 * T.Ufan l' k (m + 1) := this
      _ ≤ |C3| * T.Ufan l' k (m + 1) := mul_le_mul_of_nonneg_right (le_abs_self _) hUm.le
      _ ≤ M * (M * T.Ufan lam k (m + 1)) := mul_le_mul hC3M (hmono l' hl' _) hUm.le hM0
      _ = M ^ 2 * T.Ufan lam k (m + 1) := by ring

/-- The iterated derivatives of a vector coordinate are at most those of the vector. -/
theorem fan_read1_aux_ventry {v : ℝ → R2} {s : Set ℝ} {x : ℝ} {n : ℕ}
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hv : ContDiffWithinAt ℝ n v s x) (i : Fin 2) :
    |iteratedDerivWithin n (fun t ↦ inner ℝ (e i) (v t)) s x| ≤ ‖iteratedDerivWithin n v s x‖ := by
  have hfun : (fun t ↦ inner ℝ (e i) (v t)) = fun t ↦
      (innerSL ℝ (e i : R2)) (v t) := by funext t; simp
  rw [hfun, Layer.timeRows_Xt_aux_clm (innerSL ℝ (e i : R2)) hv hs hx]
  have hei : ‖(e i : R2)‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e]
  calc |(innerSL ℝ (e i : R2)) (iteratedDerivWithin n v s x)| =
        ‖(innerSL ℝ (e i : R2)) (iteratedDerivWithin n v s x)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ‖innerSL ℝ (e i : R2)‖ * ‖iteratedDerivWithin n v s x‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖iteratedDerivWithin n v s x‖ := by rw [innerSL_apply_norm, hei, one_mul]

end SolutionConstruction
end BoussinesqBlowup
