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
import BoussinesqBlowup.Layer.Iteration.ExactEquation

public import BoussinesqBlowup.Layer.TimeRates.NodesB.PieceRows
import BoussinesqBlowup.Layer.Strain
import CAS.CEGA
import BoussinesqBlowup.Lit.PotentialTheory

/-!
# Time rows of the wave vector shear and the sharp cross term

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `xiShear_timeRows_aux_time`: A smooth function of time alone, seen as a field constant in space,
  has node rows `A` as soon as its time derivatives are at most `A j 0 t` and `A` is nonnegative.
* `xiShear_timeRows_aux_comp`: For a smooth curve `ξ` in the plane, the components of `ξ` and of
  `ξ^⊥` are smooth, and their time derivatives are the components of the time derivatives of `ξ` and
  of their rotations.
* `xiShear_timeRows_aux_entries`: The shear matrix in coordinates: `shear(ξ) = ∑_(i, k) |ξ|⁻² ξ_k
  (ξ^⊥)_i E_ik`, where `E_ik` is the elementary map `v ↦ ⟨e_k, v⟩ e_i`.
* `xiShear_timeRows`: Time rows of the shear matrix of a moving wave vector.
* `site_cross_sharp_aux_shear`: The shear matrix of `ξ` kills `ξ^⊥`: `shear(ξ) ξ^⊥ = 0`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup
namespace Layer

open PDE

/-- A smooth function of time alone, seen as a field constant in space, has node rows `A` as soon as
its time derivatives are at most `A j 0 t` and `A` is nonnegative. Its space derivatives vanish. -/
theorem xiShear_timeRows_aux_time {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Icc a b)) {jm : ℕ}
    {A : ℕ → ℕ → ℝ → ℝ} (hA : ∀ j ≤ jm, ∀ t ∈ Icc a b,
      |iteratedDerivWithin j f (Icc a b) t| ≤ A j 0 t)
    (hA0 : ∀ j m t, 0 ≤ A j m t) (mt : ℕ) : NodeTimeRows (Icc a b) (fun t _ ↦ f t) jm mt A := by
  refine ⟨⟨1, one_pos, hf.comp contDiffOn_fst fun z hz ↦ hz.1⟩, fun w hw j' hj' t ht ↦ ?_⟩
  rcases w with _ | ⟨i, w⟩
  · simpa [iteratedPartialDeriv_word] using hA j' hj' t ht
  · have h0 : (fun s : ℝ ↦ iteratedPartialDeriv (i :: w) (fun _ : R2 ↦ f s) 0) = fun _ ↦ 0 := by
      funext s; rw [Evolution.cnormOn_const_le_aux (f s) i w]
    rw [h0, iteratedDerivWithin_const]
    simpa using hA0 j' (i :: w).length t

/-- For a smooth curve `ξ` in the plane, the components of `ξ` and of `ξ^⊥` are smooth, and their
time derivatives are the components of the time derivatives of `ξ` and of their rotations. -/
theorem xiShear_timeRows_aux_comp {a b : ℝ} (hab : a < b) (ξ : ℝ → R2)
    (hξs : ContDiffOn ℝ ∞ ξ (Icc a b))
    (k : Fin 2) (j : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
    ContDiffOn ℝ ∞ (fun s ↦ ξ s k) (Icc a b) ∧ ContDiffOn ℝ ∞ (fun s ↦ perp (ξ s) k) (Icc a b) ∧
    iteratedDerivWithin j (fun s ↦ ξ s k) (Icc a b) t = (iteratedDerivWithin j ξ (Icc a b) t) k ∧
    iteratedDerivWithin j (fun s ↦ perp (ξ s) k) (Icc a b) t =
      perp (iteratedDerivWithin j ξ (Icc a b) t) k := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  obtain ⟨Lp, hLp⟩ := timeRows_props_aux_perpL
  have hclm : ∀ (Lm : R2 →L[ℝ] ℝ), ContDiffOn ℝ ∞ (fun s ↦ Lm (ξ s)) (Icc a b) ∧
      iteratedDerivWithin j (fun s ↦ Lm (ξ s)) (Icc a b) t =
        Lm (iteratedDerivWithin j ξ (Icc a b) t) := by
    intro Lm
    refine ⟨Lm.contDiff.comp_contDiffOn hξs, ?_⟩
    have hfn : ContDiffWithinAt ℝ (j : ℕ) ξ (Icc a b) t :=
      (hξs t ht).of_le (by exact_mod_cast le_top)
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
      show (fun y ↦ Lm (ξ y)) = Lm ∘ ξ from rfl,
      ContinuousLinearMap.iteratedFDerivWithin_comp_left Lm hfn hU ht le_rfl]
    rfl
  have h1 := hclm (EuclideanSpace.proj k)
  have h2 := hclm ((EuclideanSpace.proj k).comp Lp)
  have e1 : (fun s ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) k) (ξ s)) = fun s ↦ ξ s k := rfl
  have e2 : (fun s ↦ ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) k).comp Lp) (ξ s)) = fun s ↦
      perp (ξ s) k := by
    cas
  rw [e1] at h1; rw [e2] at h2
  refine ⟨h1.1, h2.1, h1.2, ?_⟩
  rw [h2.2]; simp [hLp]

/-- The shear matrix in coordinates: `shear(ξ) = ∑_(i, k) |ξ|⁻² ξ_k (ξ^⊥)_i E_ik`, where `E_ik` is
the elementary map `v ↦ ⟨e_k, v⟩ e_i`. -/
theorem xiShear_timeRows_aux_entries (ξ : R2) :
    shearCLM ξ = ∑ i : Fin 2, ∑ k : Fin 2, ((‖ξ‖ ^ 2)⁻¹ * (ξ k * perp ξ i)) •
      (innerSL ℝ (e k : R2)).smulRight (e i : R2) := by
  apply ContinuousLinearMap.ext; intro v
  have hin : ∀ w : R2, inner ℝ w v = w 0 * v 0 + w 1 * v 1 := fun w ↦ by
    simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
  have he0 : inner ℝ (e 0 : R2) v = v 0 := by rw [hin]; simp [e]
  have he1 : inner ℝ (e 1 : R2) v = v 1 := by rw [hin]; simp [e]
  have hp : perp ξ = perp ξ 0 • e 0 + perp ξ 1 • e 1 := eq_smul_e_add_smul_e _
  simp only [shearCLM, smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, Fin.sum_univ_two, he0, he1, hin ξ]
  conv_lhs => rw [hp]
  simp only [smul_add, smul_smul]
  module

/-- The elementary map `v ↦ ⟨e_k, v⟩ e_i` has norm at most one. -/
private theorem xiShear_timeRows_aux_unit (i k : Fin 2) :
    ‖(innerSL ℝ (e k : R2)).smulRight (e i : R2)‖ ≤ 1 := by
  rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
  have he : ∀ j : Fin 2, ‖(e j : R2)‖ = 1 := fun j ↦ by simp [e]
  rw [he, he, mul_one]

/-- Time rows of the shear matrix of a moving wave vector. Let `ξ` be smooth and nonzero on `[a, b]`
with `‖∂ₜ^j ξ‖ ≤ rowG c j L ^ j |ξ|` for `j ≤ jm` and `c ≥ 2`. Then `|ξ|⁻²` is smooth with `j`-th
time derivative at most `|ξ|⁻² rowG c j (18 c ^ 12 L) ^ j`, each entry `|ξ|⁻² ξ_k (ξ^⊥)_i` has node
rows `9 c ^ 12 rowG c j (18 c ^ 12 L) ^ j`, and `shear(ξ)` has `FunTimeRows` with rows
`36 c ^ 12 rowG c j (18 c ^ 12 L) ^ j`. -/
theorem xiShear_timeRows {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 2 ≤ c) {jm : ℕ} {L : ℝ}
    (hL : 0 ≤ L) (ξ : ℝ → R2)
    (hξs : ContDiffOn ℝ ∞ ξ (Icc a b)) (hξ0 : ∀ t ∈ Icc a b, ξ t ≠ 0)
    (hξ : ∀ j ≤ jm, ∀ t ∈ Icc a b, ‖iteratedDerivWithin j ξ (Icc a b) t‖ ≤
      rowG c j * L ^ j * ‖ξ t‖) :
    (ContDiffOn ℝ ∞ (fun s ↦ (‖ξ s‖ ^ 2)⁻¹) (Icc a b) ∧
      ∀ j ≤ jm, ∀ t ∈ Icc a b,
        |iteratedDerivWithin j (fun s ↦ (‖ξ s‖ ^ 2)⁻¹) (Icc a b) t| ≤
            (‖ξ t‖ ^ 2)⁻¹ * (rowG c j * (18 * c ^ 12 * L) ^ j)) ∧
    (∀ (i k : Fin 2), NodeTimeRows (Icc a b) (fun t _ ↦ (‖ξ t‖ ^ 2)⁻¹ * (ξ t k * perp (ξ t) i)) jm 0
      (fun j m _ ↦ 9 * c ^ 12 * 1 ^ m * (rowG c j * (18 * c ^ 12 * L) ^ j))) ∧
    FunTimeRows (Icc a b) (fun t ↦ shearCLM (ξ t)) jm (fun j ↦
            36 * c ^ 12 * (rowG c j * (18 * c ^ 12 * L) ^ j)) := by
  have hc1 : 1 ≤ c := by linarith
  have hrow : ∀ j, 0 ≤ rowG c j := fun j ↦ by unfold rowG; positivity
  have hnpos : ∀ t ∈ Icc a b, 0 < ‖ξ t‖ := fun t ht ↦ norm_pos_iff.2 (hξ0 t ht)
  set nrm : ℝ → ℝ := fun t ↦ ‖ξ t‖ with hnrm
  have hnrm0 : ∀ t, 0 ≤ nrm t := fun t ↦ norm_nonneg _
  have hcompR : ∀ k : Fin 2, NodeTimeRows (Icc a b) (fun t _ ↦ ξ t k) jm 0
      (fun j m t ↦ nrm t * 1 ^ m * (rowG c j * L ^ j)) := by
    intro k
    refine xiShear_timeRows_aux_time (xiShear_timeRows_aux_comp hab ξ hξs k 0 a ⟨le_rfl, hab.le⟩).1
      (fun j hj t ht ↦ ?_) (fun j m t ↦ by have := hnrm0 t; have := hrow j; positivity) 0
    rw [(xiShear_timeRows_aux_comp hab ξ hξs k j t ht).2.2.1]
    calc |iteratedDerivWithin j ξ (Icc a b) t k| ≤
          ‖iteratedDerivWithin j ξ (Icc a b) t‖ := abs_apply_le_norm _ _
      _ ≤ rowG c j * L ^ j * ‖ξ t‖ := hξ j hj t ht
      _ = nrm t * 1 ^ 0 * (rowG c j * L ^ j) := by rw [hnrm]; ring
  have hperpR : ∀ i : Fin 2, NodeTimeRows (Icc a b) (fun t _ ↦ perp (ξ t) i) jm 0
      (fun j m t ↦ nrm t * 1 ^ m * (rowG c j * L ^ j)) := by
    intro i
    refine xiShear_timeRows_aux_time
        (xiShear_timeRows_aux_comp hab ξ hξs i 0 a ⟨le_rfl, hab.le⟩).2.1
      (fun j hj t ht ↦ ?_) (fun j m t ↦ by have := hnrm0 t; have := hrow j; positivity) 0
    rw [(xiShear_timeRows_aux_comp hab ξ hξs i j t ht).2.2.2]
    calc |perp (iteratedDerivWithin j ξ (Icc a b) t) i| ≤
          ‖perp (iteratedDerivWithin j ξ (Icc a b) t)‖ :=
          abs_apply_le_norm _ _
      _ = ‖iteratedDerivWithin j ξ (Icc a b) t‖ := Tower.frame2D_facts_aux_norm_perp _
      _ ≤ rowG c j * L ^ j * ‖ξ t‖ := hξ j hj t ht
      _ = nrm t * 1 ^ 0 * (rowG c j * L ^ j) := by rw [hnrm]; ring
  have hsq : ∀ k : Fin 2, NodeTimeRows (Icc a b) (fun t _ ↦ ξ t k * ξ t k) jm 0
      (fun j m t ↦ 3 * c ^ 6 * (nrm t * nrm t) * (2 * 1) ^ m * (rowG c j * L ^ j)) := fun k ↦
    nodeRows_shp_mul hab hc hnrm0 hnrm0 zero_le_one le_rfl zero_le_one le_rfl hL le_rfl hL le_rfl
      (hcompR k) (hcompR k)
  have hDfun : (fun (t : ℝ) (_ : R2) ↦ ‖ξ t‖ ^ 2) = fun t _ ↦ ξ t 0 * ξ t 0 + ξ t 1 * ξ t 1 := by
    funext t x
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs]; ring
  have hD : NodeTimeRows (Icc a b) (fun (t : ℝ) (_ : R2) ↦ ‖ξ t‖ ^ 2) jm 0
      (fun j m t ↦ 6 * c ^ 6 * nrm t ^ 2 * 2 ^ m * (rowG c j * L ^ j)) := by
    rw [hDfun]
    refine nodeRows_mono (nodeRows_add hab (hsq 0) (hsq 1)) le_rfl le_rfl fun j _ m _ t _ ↦
        le_of_eq ?_
    ring
  have hsmD : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ‖ξ z.1‖ ^ 2) (Icc a b ×ˢ Metric.ball 0 1) :=
    (hξs.norm_sq ℝ).comp contDiffOn_fst fun z hz ↦ hz.1
  have hinv : NodeTimeRows (Icc a b) (fun (t : ℝ) (_ : R2) ↦ (‖ξ t‖ ^ 2)⁻¹) jm 0
      (fun j m t ↦ (nrm t ^ 2)⁻¹ * (36 * c ^ 12 * (6 * c ^ 6) * 4 ^ 0 * 2) ^ m *
        (rowG c j * (3 * c ^ 6 * (6 * c ^ 6) * L) ^ j)) := by
    have h6 : (1 : ℝ) ≤ 6 * c ^ 6 := by nlinarith [one_le_pow₀ (n := 6) hc1]
    refine nodeRows_inv_shp hab hc (by norm_num : (1 : ℝ) ≤ 2) hL h6 hD one_pos hsmD
      (fun t ht x _ ↦ pow_ne_zero _ (hnpos t ht).ne') (fun t ht ↦
        ⟨by rw [hnrm]; exact pow_pos (hnpos t ht) 2, ?_⟩)
      (fun t _ ↦ le_of_eq (by ring)) (fun t ↦ by
        have := hnrm0 t; positivity) (fun t ↦ by positivity)
    rw [hnrm, abs_of_nonneg (by positivity)]
  have hrate : 3 * c ^ 6 * (6 * c ^ 6) * L = 18 * c ^ 12 * L := by ring
  have hΛ : (2 : ℝ) * 1 ≤ 36 * c ^ 12 * (6 * c ^ 6) * 4 ^ 0 * 2 := by
    nlinarith [one_le_pow₀ (n := 12) hc1, one_le_pow₀ (n := 6) hc1]
  have h18 : (1 : ℝ) ≤ 3 * c ^ 6 * (6 * c ^ 6) := by nlinarith [one_le_pow₀ (n := 6) hc1]
  have hR1 : L ≤ 3 * c ^ 6 * (6 * c ^ 6) * L := le_mul_of_one_le_left hL h18
  have hENT : ∀ i k : Fin 2,
      NodeTimeRows (Icc a b) (fun t _ ↦ (‖ξ t‖ ^ 2)⁻¹ * (ξ t k * perp (ξ t) i)) jm 0
      (fun j m _ ↦ 9 * c ^ 12 * 1 ^ m * (rowG c j * (18 * c ^ 12 * L) ^ j)) := by
    intro i k
    have hprod : NodeTimeRows (Icc a b) (fun t _ ↦ ξ t k * perp (ξ t) i) jm 0
        (fun j m t ↦ 3 * c ^ 6 * (nrm t * nrm t) * (2 * 1) ^ m * (rowG c j * L ^ j)) :=
      nodeRows_shp_mul hab hc hnrm0 hnrm0 zero_le_one le_rfl zero_le_one le_rfl hL le_rfl hL le_rfl
        (hcompR k) (hperpR i)
    have h := nodeRows_shp_mul hab hc (af := fun t ↦ (nrm t ^ 2)⁻¹)
        (ag := fun t ↦ 3 * c ^ 6 * (nrm t * nrm t))
      (fun t ↦ by have := hnrm0 t; positivity) (fun t ↦ by have := hnrm0 t; positivity)
      (Λ := 36 * c ^ 12 * (6 * c ^ 6) * 4 ^ 0 * 2) (by positivity) le_rfl (by norm_num) hΛ
      (R := 3 * c ^ 6 * (6 * c ^ 6) * L) (by positivity) le_rfl hL hR1 hinv hprod
    refine nodeRows_mono h le_rfl le_rfl fun j _ m hm t ht ↦ le_of_eq ?_
    obtain rfl : m = 0 := Nat.le_zero.mp hm
    have hn : nrm t ≠ 0 := by rw [hnrm]; exact (hnpos t ht).ne'
    rw [hrate]; field_simp; ring
  have hent : ∀ i k : Fin 2,
      FunTimeRows (Icc a b) (fun t ↦ (‖ξ t‖ ^ 2)⁻¹ * (ξ t k * perp (ξ t) i)) jm
      (fun j ↦ 9 * c ^ 12 * (rowG c j * (18 * c ^ 12 * L) ^ j)) := by
    intro i k
    refine ⟨by simpa [iteratedPartialDeriv_word] using nodeRows_smooth hab (hENT i k) [],
        fun j hj t ht ↦ ?_⟩
    have h := (hENT i k).2 [] (by simp) j hj t ht
    rw [Real.norm_eq_abs]
    simpa [iteratedPartialDeriv_word] using h
  have hM : ∀ i k : Fin 2, FunTimeRows (Icc a b) (fun _ ↦
      (innerSL ℝ (e k : R2)).smulRight (e i : R2)) jm
      (fun j ↦ if j = 0 then 1 else 0) := by
    intro i k
    refine ⟨contDiffOn_const, fun j _ t _ ↦ ?_⟩
    rw [iteratedDerivWithin_const]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simpa using xiShear_timeRows_aux_unit i k
    · simp [hj0.ne']
  have hterm : ∀ i k : Fin 2, FunTimeRows (Icc a b)
      (fun t ↦ ((‖ξ t‖ ^ 2)⁻¹ * (ξ t k * perp (ξ t) i)) •
        (innerSL ℝ (e k : R2)).smulRight (e i : R2)) jm
      (fun j ↦ 9 * c ^ 12 * (rowG c j * (18 * c ^ 12 * L) ^ j)) := by
    intro i k
    have h := funTimeRows_bilinear hab
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (R2 →L[ℝ] R2) →L[ℝ] (R2 →L[ℝ] R2)) _ _ jm _ _
      (fun n ↦ by have := hrow n; positivity) (hent i k) (hM i k)
    simp only [ContinuousLinearMap.lsmul_apply] at h
    refine ⟨h.1, fun j hj t ht ↦ (h.2 j hj t ht).trans ?_⟩
    have hl : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (R2 →L[ℝ] R2) →L[ℝ] (R2 →L[ℝ] R2))‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_lsmul_le
    have hpos : 0 ≤ 9 * c ^ 12 * (rowG c j * (18 * c ^ 12 * L) ^ j) := by have := hrow j; positivity
    dsimp only
    rw [Finset.sum_range_succ, Finset.sum_eq_zero (s := Finset.range j)]
    · simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
          ↓reduceIte, mul_one, zero_add]
      exact mul_le_of_le_one_left hpos hl
    · intro i' hi
      have : j - i' ≠ 0 := Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi)
      simp [this]
  have h0 := (funTimeRows_add_smul hab _ _ jm _ _ (hterm 0 0) (hterm 0 1) 1).1
  have h1 := (funTimeRows_add_smul hab _ _ jm _ _ (hterm 1 0) (hterm 1 1) 1).1
  have hall := (funTimeRows_add_smul hab _ _ jm _ _ h0 h1 1).1
  have hfun : (fun t ↦ shearCLM (ξ t)) = fun t ↦
      ((((‖ξ t‖ ^ 2)⁻¹ * (ξ t 0 * perp (ξ t) 0)) • (innerSL ℝ (e 0 : R2)).smulRight (e 0 : R2) +
        ((‖ξ t‖ ^ 2)⁻¹ * (ξ t 1 * perp (ξ t) 0)) • (innerSL ℝ (e 1 : R2)).smulRight (e 0 : R2)) +
      (((‖ξ t‖ ^ 2)⁻¹ * (ξ t 0 * perp (ξ t) 1)) • (innerSL ℝ (e 0 : R2)).smulRight (e 1 : R2) +
        ((‖ξ t‖ ^ 2)⁻¹ * (ξ t 1 * perp (ξ t) 1)) • (innerSL ℝ (e 1 : R2)).smulRight
          (e 1 : R2))) := by
    funext t; rw [xiShear_timeRows_aux_entries]; simp only [Fin.sum_univ_two]
  refine ⟨⟨?_, fun j hj t ht ↦ ?_⟩, hENT, ?_⟩
  · simpa [iteratedPartialDeriv_word] using nodeRows_smooth hab hinv []
  · have h := hinv.2 [] (by simp) j hj t ht
    simp only [iteratedPartialDeriv_word, List.length_nil, pow_zero, mul_one, hrate] at h
    simpa [hnrm] using h
  · rw [hfun]
    exact ⟨hall.1, fun j hj t ht ↦ (hall.2 j hj t ht).trans (le_of_eq (by ring))⟩

/-- The shear matrix of `ξ` kills `ξ^⊥`: `shear(ξ) ξ^⊥ = 0`. -/
theorem site_cross_sharp_aux_shear (ξ : R2) : shearCLM ξ (perp ξ) = 0 := by
  have h : inner ℝ ξ (perp ξ) = 0 := by
    rw [BoussinesqBlowup.inner_coord, (Tower.frame2D_facts_aux_perp_coord ξ).1,
        (Tower.frame2D_facts_aux_perp_coord ξ).2]; ring
  simp only [shearCLM, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, h,
    zero_smul, smul_zero]

end Layer
end BoussinesqBlowup
