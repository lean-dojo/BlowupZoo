/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Analysis.DiffToolkit
import BoussinesqBlowup.Original.Basic
import BoussinesqBlowup.Original.Layer.Iteration.ExactEquation

public import BoussinesqBlowup.Original.Layer.TimeRates.NodesB.PieceRows
import BoussinesqBlowup.Original.Layer.Strain
import CAS.CEGA
import BoussinesqBlowup.Original.Lit.PotentialTheory

/-!
# Time rows of the wave vector shear and the sharp cross term

Writes the shear matrix of a moving wave vector in coordinates and bounds its time derivatives
(`xiShear_timeRows`). `shearDecomp_node_entries` expresses the node part of the shear of one packet
through the jets of its amplitude at the origin. Since `shear(ξ) ξ^⊥ = 0`, the cross term at the
site has an explicit polylogarithmic bound (`site_cross_sharp`), and above the threshold
`NthrCross` it is at most `N ^ (-(1 - 2β)) ν growth(t) θ_seed` (`nthrCross_spec`).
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

/-- The node part of the shear of one packet in terms of the jets of its amplitude at the origin.
For a phase with `PhaseHyp` and a smooth envelope supported in the ball of radius `ℓ'`, column `b`
of `∇uK(0) - g(0) cos ϑ shear(N ∇X(0))` is the rotation of
`∑_a Re(e^(iϑ) (∂_a ∂_b A_K + i (∂_a A_K η_b + η_a ∂_b A_K) - (A_K - a₀) η_a η_b))(0) e_a`, with
`A_K = parAK`, `a₀ = parA 0` and `η = l N ∇X(0)`. The term `a₀(0) η_a η_b` is the plane wave shear
that is subtracted. -/
theorem shearDecomp_node_entries (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseHyp X M γ CX ℓ')
    (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (hl : 1 ≤ l) (ϑ : ℝ) (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') (K : ℕ) (b : Fin 2) :
    fderiv ℝ (uK N (phiL l X) ϑ g K) 0 (e b) -
      ((g 0 * Real.cos ϑ) • shearCLM (N • gradV X 0)) (e b) =
      perp (∑ a : Fin 2, (Complex.exp (Complex.I * ϑ) *
        (pdC a (pdC b (parAK N (phiL l X) g K)) 0 +
          Complex.I * (pdC a (parAK N (phiL l X) g K) 0 *
            ((((l : ℕ) : ℝ) • (N • gradV X 0)) b : ℝ) +
            ((((l : ℕ) : ℝ) • (N • gradV X 0)) a : ℝ) * pdC b (parAK N (phiL l X) g K) 0) -
          (parAK N (phiL l X) g K 0 - parA N (phiL l X) g 0 0) *
            ((((l : ℕ) : ℝ) • (N • gradV X 0)) a : ℝ) *
              ((((l : ℕ) : ℝ) • (N • gradV X 0)) b : ℝ))).re • e a) := by
  have hXs : ContDiff ℝ ∞ X := contDiff_of_phaseHyp X M γ CX ℓ' h
  have hXd : Differentiable ℝ X := hXs.differentiable (by simp)
  have hN0 : 0 < N := by linarith
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hgradnorm : ‖gradV X 0‖ = gradSize X 0 := by
    unfold gradSize; rw [fderiv_eq_innerSL_gradV, innerSL_apply_norm]
  have hξlo : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖gradV X 0‖ := by rw [hgradnorm]; exact h.hx.grad_lower
  have hc0 : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hξne : gradV X 0 ≠ 0 := norm_pos_iff.1 (hc0.trans_le hξlo)
  have hNξne : N • gradV X 0 ≠ 0 := smul_ne_zero hN0.ne' hξne
  have hηsq : N ^ 2 * gradSq (phiL l X) 0 = ‖(((l : ℕ) : ℝ) • (N • gradV X 0))‖ ^ 2 := by
    have hpdφ : ∀ i, pd i (phiL l X) 0 = l * pd i X 0 := by
      intro i; unfold pd phiL; rw [fderiv_const_mul (hXd 0)]; rfl
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, smul_smul_gradV_apply,
        smul_smul_gradV_apply]
    unfold gradSq; rw [hpdφ, hpdφ]; ring
  have ha0 : parA N (phiL l X) g 0 0 =
      -((g 0 : ℂ) / ((‖(((l : ℕ) : ℝ) • (N • gradV X 0))‖ ^ 2 : ℝ) : ℂ)) := by
    change -((g 0 : ℂ) / ((N ^ 2 * gradSq (phiL l X) 0 : ℝ) : ℂ)) = _
    rw [hηsq]
  have hid : ∀ a : Fin 2,
      (Complex.exp (Complex.I * ϑ) * (pdC a (pdC b (parAK N (phiL l X) g K)) 0 +
        Complex.I * (pdC a (parAK N (phiL l X) g K) 0 *
          (((((l : ℕ) : ℝ) • (N • gradV X 0)) b : ℝ)) +
          (((((l : ℕ) : ℝ) • (N • gradV X 0)) a : ℝ)) * pdC b (parAK N (phiL l X) g K) 0) -
        ((parAK N (phiL l X) g K) 0 - parA N (phiL l X) g 0 0) *
          (((((l : ℕ) : ℝ) • (N • gradV X 0)) a : ℝ)) *
          (((((l : ℕ) : ℝ) • (N • gradV X 0)) b : ℝ)))).re =
      pd a (pd b (psiK N (phiL l X) ϑ g K)) 0 - g 0 * Real.cos ϑ * (((l : ℕ) : ℝ) • (N • gradV X 0))
        b / ‖(((l : ℕ) : ℝ) • (N • gradV X 0))‖ ^ 2 * (((l : ℕ) : ℝ) • (N • gradV X 0)) a := by
    intro a
    rw [pd_pd_psiK_zero X M γ CX ℓ' h N hN l hl ϑ g hg hsupp K a b, ha0]
    have hsplit : Complex.exp (Complex.I * ϑ) * (pdC a (pdC b (parAK N (phiL l X) g K)) 0 +
        Complex.I * (pdC a (parAK N (phiL l X) g K) 0 *
          (((((l : ℕ) : ℝ) • (N • gradV X 0)) b : ℝ)) +
          (((((l : ℕ) : ℝ) • (N • gradV X 0)) a : ℝ)) * pdC b (parAK N (phiL l X) g K) 0) -
        (parAK N (phiL l X) g K) 0 * (((((l : ℕ) : ℝ) • (N • gradV X 0)) a : ℝ)) *
          (((((l : ℕ) : ℝ) • (N • gradV X 0)) b : ℝ))) =
      Complex.exp (Complex.I * ϑ) * (pdC a (pdC b (parAK N (phiL l X) g K)) 0 +
        Complex.I * (pdC a (parAK N (phiL l X) g K) 0 *
          (((((l : ℕ) : ℝ) • (N • gradV X 0)) b : ℝ)) +
          (((((l : ℕ) : ℝ) • (N • gradV X 0)) a : ℝ)) * pdC b (parAK N (phiL l X) g K) 0) -
        ((parAK N (phiL l X) g K) 0 -
          -((g 0 : ℂ) / ((‖(((l : ℕ) : ℝ) • (N • gradV X 0))‖ ^ 2 : ℝ) : ℂ))) *
          (((((l : ℕ) : ℝ) • (N • gradV X 0)) a : ℝ)) *
          (((((l : ℕ) : ℝ) • (N • gradV X 0)) b : ℝ))) +
      Complex.exp (Complex.I * ϑ) *
        ((g 0 * (((l : ℕ) : ℝ) • (N • gradV X 0)) b / ‖(((l : ℕ) : ℝ) • (N • gradV X 0))‖ ^ 2 *
          (((l : ℕ) : ℝ) • (N • gradV X 0)) a : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsplit, Complex.add_re, re_exp_I_mul_ofReal]; ring
  have hsm : ((g 0 * Real.cos ϑ) • shearCLM (N • gradV X 0)) (e b) =
      (g 0 • (Real.cos ϑ • shearCLM (N • gradV X 0))) (e b) := by
    rw [smul_smul]
  rw [hsm, fderiv_uK_zero_apply X M γ CX ℓ' h N hN l hl ϑ g hg hsupp K b,
    smul_shearCLM_apply_e hNξne hl0.ne' (g 0) (Real.cos ϑ) b,
      perp_sub_smul_perp]
  simp only [hid]
  congr 1
  rw [Fin.sum_univ_two]
  ext j
  fin_cases j <;> simp [e]

/-- The shear matrix of `ξ` kills `ξ^⊥`: `shear(ξ) ξ^⊥ = 0`. -/
theorem site_cross_sharp_aux_shear (ξ : R2) : shearCLM ξ (perp ξ) = 0 := by
  have h : inner ℝ ξ (perp ξ) = 0 := by
    rw [BoussinesqBlowup.inner_coord, (Tower.frame2D_facts_aux_perp_coord ξ).1,
        (Tower.frame2D_facts_aux_perp_coord ξ).2]; ring
  simp only [shearCLM, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, h,
    zero_smul, smul_zero]

/-- The cross term of one packet. For a phase with `PhaseHyp` vanishing at the origin, `ξ = N ∇X(0)`
and an envelope with `EnvHyp` up to order 7, the Biot–Savart velocity of the packet satisfies
`|⟨ξ, ∇u(0) ξ^⊥⟩| ≤ C (γ + CX) ^ e G0 (λ² / (N l)² + 2 N l (λ / (N l))³) |ξ|²`. The plane wave part
drops out because `shear(ξ) ξ^⊥ = 0`. -/
private theorem site_cross_sharp_aux_packet : ∃ C : ℝ, 0 ≤ C ∧ ∃ e' : ℕ,
    ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseHyp X M γ CX ℓ' → X 0 = 0 →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : R2 → ℝ) (G0 lam : ℝ),
      EnvHyp g ℓ' G0 lam (N * l) 7 →
    ∀ (ϑ : ℝ),
      |inner ℝ (N • gradV X 0) ((fderiv ℝ (biotSavart (packet N l X ϑ g)) 0)
          (perp (N • gradV X 0)))| ≤
        C * (γ + CX) ^ e' * G0 * (lam ^ 2 / (N * l) ^ 2 + 2 * N * l * (lam / (N * l)) ^ 3) * ‖N •
          gradV X 0‖ ^ 2 := by
  have hP := Lit.potential_theory_R2
  obtain ⟨Cz, hCz, ez, hz⟩ := exists_cnormV_biotSavart_packet_sub_uK_le 7
  obtain ⟨Ca, hCa, ea, hak⟩ := exists_cnormOnC_parA_le 7
  refine ⟨4 * Cz + 24 * Ca, by positivity, ez + ea, ?_⟩
  intro X M γ CX ℓ' h _ N hN l hl g G0 lam hE ϑ
  have hγ := h.one_le_γ
  have hCX := h.CX_pos
  have hP1 : 1 ≤ γ + CX := by linarith
  have hG0 := hE.G0_nonneg
  have hlam1 := hE.one_le_lam
  have hℓ := h.ℓ'_pos
  have hNl : 0 < N * l := by positivity
  have hq1 : lam / (N * l) ≤ 1 := (div_le_one hNl).mpr hE.lam_le
  have hq0 : 0 ≤ lam / (N * l) := by positivity
  have hg := hE.smooth
  have hsupp := hE.supp
  have hXs : ContDiff ℝ ∞ X := contDiff_of_phaseHyp X M γ CX ℓ' h
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  set ξ : R2 := N • gradV X 0 with hξ
  have hsize := hz X M γ CX ℓ' h N hN l hl g G0 lam hE 1 2 ϑ (by norm_num)
  set bz : ℝ := Cz * (γ + CX) ^ ez * (G0 * (2 * N * l) ^ 1 * (lam / (N * l)) ^ (2 + 1)) with hbz
  have hbz0 : 0 ≤ bz := by positivity
  obtain ⟨hpk, hpkc⟩ := contDiff_packet hXs hg hsupp N l ϑ
  have hBd : Differentiable ℝ (biotSavart (packet N l X ϑ g)) :=
    (biotSavart_contDiff hP _ hpk hpkc).differentiable (by simp)
  have hΦs : ContDiff ℝ ∞ (fun x ↦ phaseΦ N l X ϑ x) := by
    unfold phaseΦ phiL; exact (contDiff_const.mul (contDiff_const.mul hXs)).add contDiff_const
  have hsinΦ : Differentiable ℝ (fun x ↦ Real.sin (phaseΦ N l X ϑ x)) :=
    (hΦs.differentiable (by simp)).sin
  have hcosΦ : Differentiable ℝ (fun x ↦ Real.cos (phaseΦ N l X ϑ x)) :=
    (hΦs.differentiable (by simp)).cos
  obtain ⟨hvS, hvC, -, -⟩ := contDiff_vS_vC X M γ CX ℓ' h N hN l hl g hg hsupp 2
  have hwSd : Differentiable ℝ (wS N l X g 2) := by
    have h1 : Differentiable ℝ (vS N l X g 2) := hvS.differentiable (by simp)
    set cc : ℝ := ‖((l : ℕ) : ℝ) • (N • gradV X 0)‖ ^ 2
    have h2a : Differentiable ℝ (fun x ↦ g x / cc) := by fun_prop
    exact h1.sub (h2a.smul_const _)
  have hvCd : Differentiable ℝ (vC N l X g 2) := hvC.differentiable (by simp)
  have hFrd : Differentiable ℝ (uFr (N • gradV X 0) l (phaseΦ N l X ϑ) g) := by
    unfold uFr
    have h1 : Differentiable ℝ (fun x ↦
        g x * Real.sin (phaseΦ N l X ϑ x) / ‖((l : ℕ) : ℝ) • (N • gradV X 0)‖ ^ 2) := by
      fun_prop
    exact h1.smul_const _
  have hfroz := uK_sub_uFr_eq X M γ CX ℓ' h N hN l hl g hg hsupp 2 ϑ
  have hU : (fun x ↦ uK N (phiL l X) ϑ g 2 x) =
      fun x ↦ uFr (N • gradV X 0) l (phaseΦ N l X ϑ) g x +
        (Real.sin (phaseΦ N l X ϑ x) • wS N l X g 2 x +
          Real.cos (phaseΦ N l X ϑ x) • vC N l X g 2 x) := by
    funext x; exact sub_eq_iff_eq_add'.mp (hfroz x)
  have hUd : Differentiable ℝ (fun x ↦ uK N (phiL l X) ϑ g 2 x) := by
    rw [hU]; exact hFrd.add ((hsinΦ.smul hwSd).add (hcosΦ.smul hvCd))
  set Df : R2 → R2 := fun x ↦ biotSavart (packet N l X ϑ g) x - uK N (phiL l X) ϑ g 2 x with hDf
  have hDd0 : DifferentiableAt ℝ Df 0 := (hBd 0).sub (hUd 0)
  have hD : ‖fderiv ℝ Df 0‖ ≤ 4 * bz :=
    norm_fderiv_le_four_mul hDd0 hbz0 (fun i k ↦ (abs_le_of_cnormV_le hbz0).2 hsize 0 i k)
  have hAs : ∀ k, ContDiff ℝ ∞ (parA N (phiL l X) g k) :=
    contDiff_parA X M γ CX ℓ' h N hN l hl g hg hsupp
  have hAd : ∀ k, Differentiable ℝ (parA N (phiL l X) g k) :=
    fun k ↦ (hAs k).differentiable (by simp)
  have hpdAd : ∀ k j, Differentiable ℝ (pdC j (parA N (phiL l X) g k)) := fun k j ↦
    (contDiff_pdC_tsupport_subset (hAs k) j).1.differentiable (by simp)
  have h0ball : (0 : R2) ∈ Metric.ball (0 : R2) (2 * ℓ') := Metric.mem_ball_self (by positivity)
  obtain ⟨U, hUdef⟩ : ∃ U : ℝ, U = Ca * (γ + CX) ^ ea * (G0 / (N * l) ^ 2) := ⟨_, rfl⟩
  have hjet2 : ∀ k ≤ 2, ∀ i j, ‖pdC i (pdC j (parA N (phiL l X) g k)) 0‖ ≤ 2 * U * lam ^ 2 := by
    intro k hk i j
    have hb := hak X M γ CX ℓ' h N hN l hl g G0 lam hE 2 k (by omega)
    have := (norm_jets_zero_le_of_cnormOnC_le (hAs k) h0ball (by positivity)).2.2 hb i j
    refine this.trans ?_
    rw [hUdef]
    have hp : (lam / (N * l)) ^ k ≤ 1 := pow_le_one₀ hq0 hq1
    calc 2 * (Ca * (γ + CX) ^ ea * (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ 2))
        = 2 * (Ca * (γ + CX) ^ ea * (G0 / (N * l) ^ 2)) * lam ^ 2 * (lam / (N * l)) ^ k := by ring
      _ ≤ 2 * (Ca * (γ + CX) ^ ea * (G0 / (N * l) ^ 2)) * lam ^ 2 * 1 := by gcongr
      _ = _ := by ring
  have hD1 : ∀ a, pdC a (parAK N (phiL l X) g 2) =
      fun x ↦ ∑ k ∈ Finset.range (2 + 1), pdC a (parA N (phiL l X) g k) x := fun a ↦
    pdC_finset_sum (fun k _ ↦ hAd k) a
  have hD2 : ∀ a b, pdC a (pdC b (parAK N (phiL l X) g 2)) 0 =
      ∑ k ∈ Finset.range (2 + 1), pdC a (pdC b (parA N (phiL l X) g k)) 0 := by
    intro a b; rw [hD1 b, pdC_finset_sum (fun k _ ↦ hpdAd k b) a]
  have hnD2 : ∀ a b, ‖pdC a (pdC b (parAK N (phiL l X) g 2)) 0‖ ≤ 3 * (2 * U * lam ^ 2) := by
    intro a b
    rw [hD2 a b]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range (2 + 1), ‖pdC a (pdC b (parA N (phiL l X) g k)) 0‖
        ≤ ∑ k ∈ Finset.range (2 + 1), 2 * U * lam ^ 2 :=
          Finset.sum_le_sum fun k hk ↦ hjet2 k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) a b
      _ = _ := by simp
  set η : R2 := ((l : ℕ) : ℝ) • (N • gradV X 0) with hη
  set AK := parAK N (phiL l X) g 2
  set Hs : Fin 2 → Fin 2 → ℂ := fun a b ↦ pdC a (pdC b AK) 0
  set S : Fin 2 → Fin 2 → ℂ := fun a b ↦
    Hs a b + Complex.I * (pdC a AK 0 * ((η b : ℝ) : ℂ) + ((η a : ℝ) : ℂ) * pdC b AK 0) -
      (AK 0 - parA N (phiL l X) g 0 0) * ((η a : ℝ) : ℂ) * ((η b : ℝ) : ℂ) with hS
  set E : ℂ := Complex.exp (Complex.I * ϑ)
  have hE1 : ‖E‖ = 1 := Complex.norm_exp_I_mul_ofReal ϑ
  set T : R2 →L[ℝ] R2 := fderiv ℝ (uK N (phiL l X) ϑ g 2) 0 - (g 0 * Real.cos ϑ) •
      shearCLM ξ with hT
  have hcol : ∀ b : Fin 2, T (e b) = perp (∑ a : Fin 2, (E * S a b).re • e a) := by
    intro b
    rw [hT, sub_apply]
    exact shearDecomp_node_entries X M γ CX ℓ' h N hN l hl ϑ g hg hsupp 2 b
  have hp := Tower.frame2D_facts_aux_perp_coord ξ
  have hηa : ∀ a, η a = (l : ℝ) * ξ a := fun a ↦ by simp [hη, hξ]
  have hpair : inner ℝ ξ (T (perp ξ)) = -∑ a : Fin 2, ∑ b : Fin 2,
      perp ξ a * perp ξ b * (E * S a b).re := by
    have hdec : T (perp ξ) = perp ξ 0 • T (e 0) + perp ξ 1 • T (e 1) := by
      conv_lhs => rw [eq_smul_e_add_smul_e (perp ξ)]
      rw [map_add, map_smul, map_smul]
    rw [hdec, inner_add_right, real_inner_smul_right, real_inner_smul_right, hcol 0, hcol 1,
      BoussinesqBlowup.inner_coord, BoussinesqBlowup.inner_coord ξ]
    simp only [(Tower.frame2D_facts_aux_perp_coord _).1, (Tower.frame2D_facts_aux_perp_coord _).2,
      Fin.sum_univ_two, (e_comb_apply _ _).1, (e_comb_apply _ _).2]
    ring
  have hkill : ∑ a : Fin 2, ∑ b : Fin 2, perp ξ a * perp ξ b * (E * S a b).re =
      (E * ∑ a : Fin 2, ∑ b : Fin 2, ((perp ξ a * perp ξ b : ℝ) : ℂ) * Hs a b).re := by
    simp only [Fin.sum_univ_two, hS, hp.1, hp.2, hηa]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
        Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re,
        Complex.neg_im,
      Complex.ofReal_mul, Complex.ofReal_neg]
    ring
  have hHsum : ‖∑ a : Fin 2, ∑ b : Fin 2, ((perp ξ a * perp ξ b : ℝ) : ℂ) * Hs a b‖ ≤
      4 * (‖ξ‖ ^ 2 * (3 * (2 * U * lam ^ 2))) := by
    have hpa : ∀ a, |perp ξ a| ≤ ‖ξ‖ := fun a ↦
      (abs_apply_le_norm _ a).trans (Tower.frame2D_facts_aux_norm_perp ξ).le
    have hterm : ∀ a b, ‖((perp ξ a * perp ξ b : ℝ) : ℂ) * Hs a b‖ ≤
        ‖ξ‖ ^ 2 * (3 * (2 * U * lam ^ 2)) := by
      intro a b
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have h1 : |perp ξ a| * |perp ξ b| ≤ ‖ξ‖ * ‖ξ‖ :=
        mul_le_mul (hpa a) (hpa b) (abs_nonneg _) (norm_nonneg _)
      rw [← sq] at h1
      exact mul_le_mul h1 (hnD2 a b) (norm_nonneg _) (by positivity)
    simp only [Fin.sum_univ_two]
    have := hterm 0 0; have := hterm 0 1; have := hterm 1 0; have := hterm 1 1
    calc _ ≤ ‖((perp ξ 0 * perp ξ 0 : ℝ) : ℂ) * Hs 0 0 + ((perp ξ 0 * perp ξ 1 : ℝ) : ℂ) * Hs 0 1‖ +
          ‖((perp ξ 1 * perp ξ 0 : ℝ) : ℂ) * Hs 1 0 + ((perp ξ 1 * perp ξ 1 : ℝ) : ℂ) * Hs 1 1‖ :=
            norm_add_le _ _
      _ ≤ _ := by
        linarith [norm_add_le (((perp ξ 0 * perp ξ 0 : ℝ) : ℂ) * Hs 0 0)
            (((perp ξ 0 * perp ξ 1 : ℝ) : ℂ) * Hs 0 1),
          norm_add_le (((perp ξ 1 * perp ξ 0 : ℝ) : ℂ) * Hs 1 0)
            (((perp ξ 1 * perp ξ 1 : ℝ) : ℂ) * Hs 1 1)]
  have hnode : |inner ℝ ξ (T (perp ξ))| ≤ 4 * (‖ξ‖ ^ 2 * (3 * (2 * U * lam ^ 2))) := by
    rw [hpair, hkill, abs_neg]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, hE1, one_mul]
    exact hHsum
  have htail : |inner ℝ ξ (fderiv ℝ Df 0 (perp ξ))| ≤ ‖ξ‖ ^ 2 * (4 * bz) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [sq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine ((fderiv ℝ Df 0).le_opNorm _).trans ?_
    rw [Tower.frame2D_facts_aux_norm_perp, mul_comm]
    exact mul_le_mul_of_nonneg_left hD (norm_nonneg _)
  have hsplit : fderiv ℝ (biotSavart (packet N l X ϑ g)) 0 = fderiv ℝ Df 0 + T +
      (g 0 * Real.cos ϑ) • shearCLM ξ := by
    have : fderiv ℝ Df 0 = fderiv ℝ (biotSavart (packet N l X ϑ g)) 0 -
        fderiv ℝ (uK N (phiL l X) ϑ g 2) 0 := by
      rw [hDf]; exact fderiv_sub (hBd 0) (hUd 0)
    rw [this, hT]; abel
  have hval : inner ℝ ξ ((fderiv ℝ (biotSavart (packet N l X ϑ g)) 0) (perp ξ)) =
      inner ℝ ξ (fderiv ℝ Df 0 (perp ξ)) + inner ℝ ξ (T (perp ξ)) := by
    rw [hsplit, add_apply, add_apply, smul_apply,
      site_cross_sharp_aux_shear, smul_zero, add_zero, inner_add_right]
  rw [hval]
  refine (abs_add_le _ _).trans ((add_le_add htail hnode).trans ?_)
  have hPz : (γ + CX) ^ ez ≤ (γ + CX) ^ (ez + ea) := pow_le_pow_right₀ hP1 (by omega)
  have hPa : (γ + CX) ^ ea ≤ (γ + CX) ^ (ez + ea) := pow_le_pow_right₀ hP1 (by omega)
  have hQ1 : 0 ≤ 2 * N * l * (lam / (N * l)) ^ 3 := by positivity
  have hQ2 : 0 ≤ lam ^ 2 / (N * l) ^ 2 := by positivity
  have h1 : ‖ξ‖ ^ 2 * (4 * bz) ≤ 4 * Cz * (γ + CX) ^ (ez + ea) * G0 *
      (lam ^ 2 / (N * l) ^ 2 + 2 * N * l * (lam / (N * l)) ^ 3) * ‖ξ‖ ^ 2 := by
    rw [hbz, pow_one]
    have :=
      mul_le_mul_of_nonneg_left hPz
          (by positivity : 0 ≤ 4 * Cz * G0 * (2 * N * l * (lam / (N * l)) ^ (2 + 1)) * ‖ξ‖ ^ 2)
    calc ‖ξ‖ ^ 2 * (4 * (Cz * (γ + CX) ^ ez * (G0 * (2 * N * ↑l) * (lam / (N * ↑l)) ^ (2 + 1))))
        = 4 * Cz * G0 * (2 * N * l * (lam / (N * l)) ^ (2 + 1)) * ‖ξ‖ ^ 2 * (γ + CX) ^ ez := by ring
      _ ≤ 4 * Cz * G0 * (2 * N * l * (lam / (N * l)) ^ (2 + 1)) * ‖ξ‖ ^ 2 * (γ + CX) ^
          (ez + ea) := this
      _ = 4 * Cz * (γ + CX) ^ (ez + ea) * G0 * (2 * N * l * (lam / (N * l)) ^ 3) *
          ‖ξ‖ ^ 2 := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hQ2
  have h2 : 4 * (‖ξ‖ ^ 2 * (3 * (2 * U * lam ^ 2))) ≤ 24 * Ca * (γ + CX) ^ (ez + ea) * G0 *
      (lam ^ 2 / (N * l) ^ 2 + 2 * N * l * (lam / (N * l)) ^ 3) * ‖ξ‖ ^ 2 := by
    rw [hUdef]
    have :=
      mul_le_mul_of_nonneg_left hPa
          (by positivity : 0 ≤ 24 * Ca * G0 * (lam ^ 2 / (N * l) ^ 2) * ‖ξ‖ ^ 2)
    calc 4 * (‖ξ‖ ^ 2 * (3 * (2 * (Ca * (γ + CX) ^ ea * (G0 / (N * ↑l) ^ 2)) * lam ^ 2)))
        = 24 * Ca * G0 * (lam ^ 2 / (N * l) ^ 2) * ‖ξ‖ ^ 2 * (γ + CX) ^ ea := by ring
      _ ≤ 24 * Ca * G0 * (lam ^ 2 / (N * l) ^ 2) * ‖ξ‖ ^ 2 * (γ + CX) ^ (ez + ea) := this
      _ = 24 * Ca * (γ + CX) ^ (ez + ea) * G0 * (lam ^ 2 / (N * l) ^ 2) * ‖ξ‖ ^ 2 := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right hQ1
  calc _ ≤ _ := add_le_add h1 h2
    _ = _ := by ring

/-- The cross term of the layer with an explicit polylogarithmic constant. Above a threshold, at
every time of the stage,
`|⟨ξ, ∇u_layer(0) ξ^⊥⟩| ≤ C (log N) ^ C N ^ (-(2 - 6β)) ν growth(t) θ_seed |ξ|²`. -/
private theorem site_cross_sharp_aux_explicit (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr C : ℝ, 0 ≤ C ∧ ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ,
        |inner ℝ (R.xi p.N t) ((fderiv ℝ (uLayer Pr p R Nprev t) 0) (perp (R.xi p.N t)))| ≤
          C * Real.log p.N ^ C * p.N ^ (-(2 - 6 * p.β)) *
            (B.nu κ p.N * (R.growth t * p.thetaSeed)) *
            ‖R.xi p.N t‖ ^ 2 := by
  have hP := Lit.potential_theory_R2
  classical
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · exact ⟨0, 0, le_rfl, fun p hpβ _ ↦ absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβ⟩
  obtain ⟨hβ0, hβ1⟩ := hβ
  obtain ⟨Nph, hphase⟩ := phaseHyp_of_gaugeHyp β Cg
  obtain ⟨Nenv, Cu, hCu0, henv⟩ := piece_om_envHyp Pr β Cg 7
  obtain ⟨N0, h0⟩ := piece_smooth Pr β Cg
  obtain ⟨Ns, hsmooth⟩ := uLayer_decay_smooth_aux Pr β Cg
  obtain ⟨N2, hcorr2⟩ := corrector_small Pr β Cg 2
  obtain ⟨Cn, hCn, en, hpkt⟩ := site_cross_sharp_aux_packet
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  set Kβ : ℝ := (Mβ + 1) * ((2 : ℝ) ^ Mβ + 1) * 2 * 2 with hKβ
  have hKβ0 : 0 ≤ Kβ := by positivity
  set Cχ1 : ℝ := ‖fderiv ℝ (biotSavart Pr.χc) 0‖ with hCχ1
  have hCχ10 : 0 ≤ Cχ1 := norm_nonneg _
  clear_value Kβ Cχ1
  set A2 : ℝ := Kβ / 2 * Cn * 2 ^ en * 2 ^ Mβ * Cu * 3 with hA2def
  set ex1 : ℝ := Cu + (en : ℝ) * |Cg| with he1def
  have hA20 : 0 ≤ A2 := by positivity
  have he10 : 0 ≤ ex1 := by positivity
  set C' : ℝ := A2 + Cχ1 + ex1 + 1 with hC'
  have hC'0 : 0 ≤ C' := by positivity
  clear_value A2 ex1
  refine ⟨max (max Nph Nenv) (max (max N0 Ns) N2), C', hC'0, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH hA t ht
  simp only [max_le_iff] at hpN
  obtain ⟨⟨hNph, hNenv⟩, ⟨hN0, hNs⟩, hN2⟩ := hpN
  have hNpos : 0 < p.N := Real.exp_pos _
  have hN1 : 1 ≤ p.N := (Real.one_lt_exp_iff.2 one_pos).le.trans hG.N_ge
  have hlog : 1 ≤ Real.log p.N := by
    have := Real.log_le_log (Real.exp_pos 1) hG.N_ge
    rwa [Real.log_exp] at this
  have hlog0 : 0 ≤ Real.log p.N := zero_le_one.trans hlog
  have hM : p.M = Mβ := by rw [hMβ, LayerParams.M, hpβ]
  have hph := hphase p hpβ hNph R K Nprev hG hH t ht
  have hodd : ∀ x, R.X t (-x) = -R.X t x := (hH.phaseHX t ht).odd
  have hX0 : R.X t 0 = 0 := by have h := hodd 0; rw [neg_zero] at h; linarith
  have hXs : ContDiff ℝ (⊤ : ℕ∞) (R.X t) := uLayer_decay_X_aux R t
  have hsm := h0 p hpβ hN0 R K Nprev hG hH
  obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hH t ht
  have hgauge : p.gauge Cg ≤ Real.log p.N ^ |Cg| := by
    unfold LayerParams.gauge; exact Real.rpow_le_rpow_of_exponent_le hlog (le_abs_self _)
  have hγ1 : 1 ≤ p.gammaStar := hph.one_le_γ
  have hγ : p.gammaStar ≤ Real.log p.N ^ |Cg| := hG.gammaStar.trans hgauge
  have hCX0 : 0 < K.CX := K.CX_pos
  have hCX : K.CX ≤ Real.log p.N ^ |Cg| := hG.CX.trans hgauge
  have hPC : p.gammaStar + K.CX ≤ 2 * Real.log p.N ^ |Cg| := by linarith only [hγ, hCX]
  have hPC1 : 1 ≤ p.gammaStar + K.CX := by linarith only [hγ1, hCX0]
  set GT : ℝ := R.growth t * p.thetaSeed with hGT
  have hGT0 : 0 ≤ GT := mul_nonneg (hA t ht).1 (Real.rpow_pos_of_pos hNpos _).le
  have hnu : 0 ≤ B.nu κ p.N := by
    unfold Background.nu; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  clear_value GT
  obtain ⟨hΩs, -, -⟩ := hsmooth p hpβ hNs R K Nprev hG hH t ht
  have I2 : ∀ y, omegaPieces Pr p R Nprev t y =
      ∑ j ∈ Finset.range p.M, Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 1)) t y := by
    intro y
    unfold omegaPieces
    rw [Finset.sum_range_succ']
    have hz : Pres2.realOm R.X p.N (piece Pr p R Nprev 0) t y = 0 := by
      simp [piece, pieceFam, Pres2.realOm, Pres2.zero, Analysis.Pres.zero]
    rw [hz, add_zero]
  have hgq : ∀ j, 1 ≤ j → ∀ (l : ℕ) (q : Fin 2),
      ContDiff ℝ (⊤ : ℕ∞) ((piece Pr p R Nprev j).om.g l q t) ∧
      tsupport ((piece Pr p R Nprev j).om.g l q t) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) :=
    fun j hj l q ↦ ⟨(hsm j hj t ht l q).2.1.1, ((hsp j hj l q).2.1).trans hball⟩
  have hpiece := fun j (hj : 1 ≤ j) ↦
    biotSavart_realOm_eq_sum R p.N (piece Pr p R Nprev j) t hXs (hgq j hj)
  have hpc : ∀ j ∈ Finset.range p.M,
      ContDiff ℝ (⊤ : ℕ∞) (Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 1)) t) ∧
      HasCompactSupport (Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 1)) t) :=
    fun j _ ↦ ⟨(hpiece (j + 1) (Nat.succ_pos j)).2.1, (hpiece (j + 1) (Nat.succ_pos j)).2.2.1⟩
  obtain ⟨-, hSc, hbs⟩ := biotSavart_finset_sum (Finset.range p.M)
    (fun j ↦ Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 1)) t) hpc
  have e2 : omegaPieces Pr p R Nprev t =
      fun y ↦ ∑ j ∈ Finset.range p.M, Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 1)) t y :=
        funext I2
  have hΩc : HasCompactSupport (omegaPieces Pr p R Nprev t) := by rw [e2]; exact hSc
  set BS : ℕ → ℕ × Fin 2 → R2 → R2 := fun j lq ↦
    biotSavart (packet p.N lq.1 (R.X t) (Analysis.slotPhase lq.2)
      ((piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 t)) with hBS
  set sj : ℕ → Finset (ℕ × Fin 2) := fun j ↦
    Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1) ×ˢ (Finset.univ : Finset (Fin 2)) with hsj
  have hUfun : uLayer Pr p R Nprev t = fun y ↦ (∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, BS j lq y) +
      corrCoeff Pr p R Nprev t • corrVel Pr y := by
    change biotSavart (fun y ↦
        omegaPieces Pr p R Nprev t y + corrCoeff Pr p R Nprev t * Pr.χc y) = _
    rw [biotSavart_add _ _ hΩs hΩc (contDiff_const.mul Pr.hχc.smooth)
        Pr.hχc.compact.mul_left, e2, hbs,
      biotSavart_const_mul Pr.hχc.smooth Pr.hχc.compact]
    funext y
    simp only [hBS, hsj]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(hpiece (j + 1) (Nat.succ_pos j)).2.2.2]
  have hBSd : ∀ j lq, Differentiable ℝ (BS j lq) := fun j lq ↦ by
    simp only [hBS]
    obtain ⟨hc, hs⟩ := (hpiece (j + 1) (Nat.succ_pos j)).1 lq.1 lq.2
    exact (biotSavart_contDiff hP _ hc hs).differentiable (by simp)
  have hCVd : Differentiable ℝ (corrVel Pr) :=
    (biotSavart_contDiff hP _ Pr.hχc.smooth Pr.hχc.compact).differentiable (by simp)
  have hderiv : fderiv ℝ (uLayer Pr p R Nprev t) 0 =
      (∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, fderiv ℝ (BS j lq) 0) +
        corrCoeff Pr p R Nprev t • fderiv ℝ (corrVel Pr) 0 := by
    rw [hUfun]
    have h1 : HasFDerivAt (fun y ↦ ∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, BS j lq y)
        (∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, fderiv ℝ (BS j lq) 0) 0 :=
      HasFDerivAt.fun_sum fun j _ ↦ HasFDerivAt.fun_sum fun lq _ ↦ (hBSd j lq 0).hasFDerivAt
    have h2 := (hCVd 0).hasFDerivAt.const_smul (corrCoeff Pr p R Nprev t)
    exact (h1.add h2).fderiv
  have hpdX0 : ∀ i : Fin 2, pd i (R.X t) 0 = R.xiN t i := by
    intro i
    have h := fderiv_poly_eval_zero_e (R.Xt t)
    fin_cases i
    · exact h.1
    · exact h.2
  have hgradV : gradV (R.X t) 0 = R.xiN t := by
    rw [eq_smul_e_add_smul_e (R.xiN t)]; unfold gradV; rw [hpdX0 0, hpdX0 1]
  have hxi : p.N • gradV (R.X t) 0 = R.xi p.N t := by rw [hgradV]; rfl
  set ξ : R2 := R.xi p.N t
  have hξ2 : 0 ≤ ‖ξ‖ ^ 2 := by positivity
  have hlam1 : 1 ≤ p.N ^ (2 * p.β) := Real.one_le_rpow hN1 (by linarith only [p.β_pos])
  have hlam3 : (p.N ^ (2 * p.β)) ^ 3 / p.N ^ 2 = p.N ^ (-(2 - 6 * p.β)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, ← Real.rpow_natCast p.N 2, div_eq_mul_inv,
      ← Real.rpow_neg hNpos.le, ← Real.rpow_add hNpos]
    push_cast; ring_nf
  have hgeom : ∀ l : ℕ, 1 ≤ l →
      (p.N ^ (2 * p.β)) ^ 2 / (p.N * l) ^ 2 + 2 * p.N * l * (p.N ^ (2 * p.β) / (p.N * l)) ^ 3 ≤
        3 * p.N ^ (-(2 - 6 * p.β)) := by
    intro l hl
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
    have hl0 : (0 : ℝ) < l := by linarith
    set lam := p.N ^ (2 * p.β)
    rw [← hlam3]
    have e1 : lam ^ 2 / (p.N * l) ^ 2 ≤ lam ^ 3 / p.N ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : lam ^ 2 * p.N ^ 2 * 1 ≤ lam ^ 2 * p.N ^ 2 * (lam * l ^ 2) :=
        mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hlam1 (one_le_pow₀ hl1))
          (by positivity)
      calc lam ^ 2 * p.N ^ 2 = lam ^ 2 * p.N ^ 2 * 1 := by ring
        _ ≤ lam ^ 2 * p.N ^ 2 * (lam * l ^ 2) := this
        _ = lam ^ 3 * (p.N * l) ^ 2 := by ring
    have e2 : 2 * p.N * l * (lam / (p.N * l)) ^ 3 ≤ 2 * (lam ^ 3 / p.N ^ 2) := by
      rw [div_pow, mul_pow]
      have : 2 * p.N * l * (lam ^ 3 / (p.N ^ 3 * l ^ 3)) =
          2 * (lam ^ 3 / p.N ^ 2) * (1 / l ^ 2) := by
        cas
      rw [this]
      have h1 : 1 / (l : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; exact one_le_pow₀ hl1
      calc 2 * (lam ^ 3 / p.N ^ 2) * (1 / l ^ 2) ≤ 2 * (lam ^ 3 / p.N ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
    linarith only [e1, e2]
  set Tn : ℝ := B.nu κ p.N * 2 ^ Mβ * (Cu * Real.log p.N ^ Cu * GT) with hTn
  have hTn0 : 0 ≤ Tn := by positivity
  set Tc : ℝ := Cn * (p.gammaStar + K.CX) ^ en * Tn * (3 * p.N ^ (-(2 - 6 * p.β))) *
      ‖ξ‖ ^ 2 with hTc
  have hTc0 : 0 ≤ Tc := by
    rw [hTc]
    exact mul_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg hCn (pow_nonneg (by linarith only [hPC1]) _)) hTn0)
      (by positivity)) hξ2
  clear_value Tc Tn
  have hterm : ∀ j ∈ Finset.range p.M, ∀ lq ∈ sj j,
      |inner ℝ ξ (fderiv ℝ (BS j lq) 0 (perp ξ))| ≤ Tc := by
    intro j hj lq hlq
    have hj1 : j + 1 ≤ p.M := by have := Finset.mem_range.1 hj; omega
    have hpos : 1 ≤ j + 1 := by omega
    obtain ⟨-, hLb, -, -, -, hz0, -⟩ := piece_bands Pr p R Nprev (j + 1) hpos
    have hl : lq.1 ≤ 2 ^ Mβ := by
      have h1 : lq.1 < (piece Pr p R Nprev (j + 1)).om.L + 1 := by
        have := (Finset.mem_product.1 (by simpa only [hsj] using hlq)).1
        exact Finset.mem_range.1 this
      have h2 : (piece Pr p R Nprev (j + 1)).om.L ≤ 2 ^ Mβ :=
        hLb.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      omega
    rcases Nat.eq_zero_or_pos lq.1 with hl0 | hlpos
    · have hzero : fderiv ℝ (BS j lq) 0 = 0 := by
        simp only [hBS]
        have hge : (piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 t = fun _ ↦ 0 := by cas
        rw [hge, biotSavart_packet_zero]
        exact fderiv_const_apply _
      rw [hzero, zero_apply, inner_zero_right, abs_zero]
      exact hTc0
    · have hE := henv p hpβ hNenv R K Nprev hG hH hA t ht (j + 1) hpos hj1 lq.1 hlpos lq.2
      have hes0 : 0 ≤ envScale p R (j + 1) t := by
        unfold envScale; rw [← hGT]; exact mul_nonneg hGT0 (Real.rpow_nonneg hNpos.le _)
      have hes : envScale p R (j + 1) t ≤ GT := by
        unfold envScale; rw [← hGT]
        have h1 : p.N ^ (-(2 * p.β * (((j + 1 : ℕ) : ℝ) - 1))) ≤ 1 := by
          refine Real.rpow_le_one_of_one_le_of_nonpos hN1 ?_
          have hj0 : (0 : ℝ) ≤ (((j + 1 : ℕ) : ℝ) - 1) := by norm_num
          nlinarith only [hj0, p.β_pos]
        have := mul_le_mul_of_nonneg_left h1 hGT0; rwa [mul_one] at this
      have hl' : (lq.1 : ℝ) ≤ 2 ^ Mβ := by exact_mod_cast hl
      have hCL0 : 0 ≤ Cu * Real.log p.N ^ Cu := mul_nonneg hCu0 (Real.rpow_nonneg hlog0 _)
      have hG0le : B.nu κ p.N * lq.1 * (Cu * Real.log p.N ^ Cu * envScale p R (j + 1) t) ≤ Tn := by
        rw [hTn]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hl' hnu) (mul_le_mul_of_nonneg_left hes hCL0)
          (mul_nonneg hCL0 hes0) (mul_nonneg hnu (by positivity))
      have hb := hpkt (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) hph hX0 p.N hN1
          lq.1 hlpos _ _ _ hE
        (Analysis.slotPhase lq.2)
      rw [hxi] at hb
      have hBSeq : BS j lq = biotSavart (packet p.N lq.1 (R.X t) (Analysis.slotPhase lq.2)
          ((piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 t)) := by simp only [hBS]
      rw [hBSeq]
      refine hb.trans ?_
      have hCP0 : 0 ≤ Cn * (p.gammaStar + K.CX) ^ en :=
        mul_nonneg hCn (pow_nonneg (by linarith only [hPC1]) _)
      rw [hTc]
      refine mul_le_mul_of_nonneg_right ?_ hξ2
      exact mul_le_mul (mul_le_mul_of_nonneg_left hG0le hCP0) (hgeom lq.1 hlpos) (by positivity)
          (mul_nonneg hCP0 hTn0)
  have hcard : ∀ j ∈ Finset.range p.M, ((sj j).card : ℝ) ≤ (2 ^ Mβ + 1) * 2 := by
    intro j hj
    have hj1 : j + 1 ≤ p.M := by have := Finset.mem_range.1 hj; omega
    obtain ⟨-, hLb, -⟩ := piece_bands Pr p R Nprev (j + 1) (by omega)
    simp only [hsj]
    rw [Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin]
    have : (piece Pr p R Nprev (j + 1)).om.L + 1 ≤ 2 ^ Mβ + 1 := by
      have := hLb.trans (Nat.pow_le_pow_right (by norm_num) (by omega : j + 1 ≤ Mβ)); omega
    exact_mod_cast Nat.mul_le_mul_right 2 this
  have hcount : ((Finset.range p.M).card : ℝ) ≤ Mβ + 1 := by cas
  have hsum2 : ∀ {f : ℕ → ℕ × Fin 2 → ℝ} {T : ℝ}, 0 ≤ T →
      (∀ j ∈ Finset.range p.M, ∀ lq ∈ sj j, f j lq ≤ T) →
      ∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, f j lq ≤ Kβ / 2 * T := by
    intro f T hT hf
    have hper : ∀ j ∈ Finset.range p.M, ∑ lq ∈ sj j, f j lq ≤ ((2 : ℝ) ^ Mβ + 1) * 2 * T := by
      intro j hj
      calc ∑ lq ∈ sj j, f j lq ≤ ∑ _ ∈ sj j, T := Finset.sum_le_sum (hf j hj)
        _ = (sj j).card * T := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 ^ Mβ + 1) * 2 * T := mul_le_mul_of_nonneg_right (hcard j hj) hT
    calc ∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, f j lq
        ≤ ∑ j ∈ Finset.range p.M, ((2 : ℝ) ^ Mβ + 1) * 2 * T := Finset.sum_le_sum hper
      _ = (Finset.range p.M).card * (((2 : ℝ) ^ Mβ + 1) * 2 * T) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Mβ + 1) * (((2 : ℝ) ^ Mβ + 1) * 2 * T) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = Kβ / 2 * T := by rw [hKβ]; ring
  have hpk : |inner ℝ ξ ((∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, fderiv ℝ (BS j lq) 0) (perp ξ))| ≤
      Kβ / 2 * Tc := by
    rw [sum_apply, inner_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ j ∈ Finset.range p.M, |inner ℝ ξ ((∑ lq ∈ sj j, fderiv ℝ (BS j lq) 0) (perp ξ))| ≤
        ∑ lq ∈ sj j, |inner ℝ ξ (fderiv ℝ (BS j lq) 0 (perp ξ))| := by
      intro j _
      rw [sum_apply, inner_sum]
      exact Finset.abs_sum_le_sum_abs _ _
    refine (Finset.sum_le_sum this).trans ?_
    exact hsum2 hTc0 fun j hj lq hlq ↦ hterm j hj lq hlq
  have hcχ : |inner ℝ ξ ((corrCoeff Pr p R Nprev t • fderiv ℝ (corrVel Pr) 0) (perp ξ))| ≤
      Cχ1 * (B.nu κ p.N * GT) * p.N ^ (-(2 - 6 * p.β)) * ‖ξ‖ ^ 2 := by
    have hc := (hcorr2 p hpβ hN2 R K Nprev hG hH hA t ht).1
    rw [← hGT] at hc
    have hCV : ‖fderiv ℝ (corrVel Pr) 0‖ = Cχ1 := by rw [hCχ1]; rfl
    have hN22 : p.N ^ (-((2 : ℕ) : ℝ)) ≤ p.N ^ (-(2 - 6 * p.β)) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith only [p.β_pos])
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [smul_apply, norm_smul, Real.norm_eq_abs]
    have h1 : ‖fderiv ℝ (corrVel Pr) 0 (perp ξ)‖ ≤ Cχ1 * ‖ξ‖ := by
      rw [← hCV, ← Tower.frame2D_facts_aux_norm_perp ξ]; exact (fderiv ℝ (corrVel Pr) 0).le_opNorm _
    calc ‖ξ‖ * (|corrCoeff Pr p R Nprev t| * ‖fderiv ℝ (corrVel Pr) 0 (perp ξ)‖)
        ≤ ‖ξ‖ * (B.nu κ p.N * GT * p.N ^ (-((2 : ℕ) : ℝ)) * (Cχ1 * ‖ξ‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hc h1 (norm_nonneg _) (by positivity))
            (norm_nonneg _)
      _ = Cχ1 * (B.nu κ p.N * GT) * p.N ^ (-((2 : ℕ) : ℝ)) * ‖ξ‖ ^ 2 := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN22 (by positivity)) hξ2
  have hPCpow : ∀ n : ℕ, (p.gammaStar + K.CX) ^ n ≤ 2 ^ n * Real.log p.N ^ ((n : ℝ) * |Cg|) :=
    fun n ↦ by
    calc (p.gammaStar + K.CX) ^ n ≤ (2 * Real.log p.N ^ |Cg|) ^ n :=
          pow_le_pow_left₀ (by linarith only [hPC1]) hPC n
      _ = 2 ^ n * Real.log p.N ^ ((n : ℝ) * |Cg|) := by rw [mul_pow, rpow_pow_eq_rpow_nat_mul hlog]
  have hLpow : ∀ a : ℝ, 0 ≤ Real.log p.N ^ a := fun a ↦ Real.rpow_nonneg hlog0 a
  have hpow1 : Real.log p.N ^ ((en : ℝ) * |Cg|) * Real.log p.N ^ Cu = Real.log p.N ^ ex1 := by
    rw [← Real.rpow_add (by linarith only [hlog]), he1def]; ring_nf
  have h1en : Cn * (p.gammaStar + K.CX) ^ en ≤ Cn * (2 ^ en * Real.log p.N ^ ((en : ℝ) * |Cg|)) :=
    mul_le_mul_of_nonneg_left (hPCpow en) hCn
  have hc : Kβ / 2 * Tc ≤ A2 * Real.log p.N ^ ex1 * (B.nu κ p.N * GT) * p.N ^
      (-(2 - 6 * p.β)) * ‖ξ‖ ^ 2 := by
    rw [hTc, hTn]
    have i2 : Cn * (p.gammaStar + K.CX) ^ en *
        (B.nu κ p.N * 2 ^ Mβ * (Cu * Real.log p.N ^ Cu * GT)) *
          (3 * p.N ^ (-(2 - 6 * p.β))) * ‖ξ‖ ^ 2 ≤
        Cn * (2 ^ en * Real.log p.N ^ ((en : ℝ) * |Cg|)) *
          (B.nu κ p.N * 2 ^ Mβ * (Cu * Real.log p.N ^ Cu * GT)) *
          (3 * p.N ^ (-(2 - 6 * p.β))) * ‖ξ‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hξ2
      exact mul_le_mul_of_nonneg_right h1en (by positivity)
    calc Kβ / 2 * (Cn * (p.gammaStar + K.CX) ^ en *
        (B.nu κ p.N * 2 ^ Mβ * (Cu * Real.log p.N ^ Cu * GT)) *
          (3 * p.N ^ (-(2 - 6 * p.β))) * ‖ξ‖ ^ 2)
        ≤ Kβ / 2 * (Cn * (2 ^ en * Real.log p.N ^ ((en : ℝ) * |Cg|)) *
          (B.nu κ p.N * 2 ^ Mβ * (Cu * Real.log p.N ^ Cu * GT)) *
            (3 * p.N ^ (-(2 - 6 * p.β))) * ‖ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left i2 (by positivity)
      _ = A2 * (Real.log p.N ^ ((en : ℝ) * |Cg|) * Real.log p.N ^ Cu) * (B.nu κ p.N * GT) *
          p.N ^ (-(2 - 6 * p.β)) * ‖ξ‖ ^ 2 := by rw [hA2def]; ring
      _ = _ := by rw [hpow1]
  have hL1e : Real.log p.N ^ ex1 ≤ Real.log p.N ^ C' :=
    Real.rpow_le_rpow_of_exponent_le hlog (by rw [hC']; linarith only [hA20, hCχ10])
  have hL0e : (1 : ℝ) ≤ Real.log p.N ^ C' := Real.one_le_rpow hlog hC'0
  have hsumC : A2 + Cχ1 ≤ C' := by rw [hC']; linarith only [he10]
  have hX6 : 0 ≤ B.nu κ p.N * GT * p.N ^ (-(2 - 6 * p.β)) * ‖ξ‖ ^ 2 := by positivity
  rw [hderiv, add_apply, inner_add_right]
  refine (abs_add_le _ _).trans ?_
  calc |inner ℝ ξ ((∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, fderiv ℝ (BS j lq) 0) (perp ξ))| +
        |inner ℝ ξ ((corrCoeff Pr p R Nprev t • fderiv ℝ (corrVel Pr) 0) (perp ξ))|
      ≤ A2 * Real.log p.N ^ ex1 * (B.nu κ p.N * GT) * p.N ^ (-(2 - 6 * p.β)) * ‖ξ‖ ^ 2 +
        Cχ1 * (B.nu κ p.N * GT) * p.N ^ (-(2 - 6 * p.β)) * ‖ξ‖ ^ 2 := add_le_add (hpk.trans hc) hcχ
    _ = (A2 * Real.log p.N ^ ex1 + Cχ1 * 1) *
        (B.nu κ p.N * GT * p.N ^ (-(2 - 6 * p.β)) * ‖ξ‖ ^ 2) := by ring
    _ ≤ (A2 * Real.log p.N ^ C' + Cχ1 * Real.log p.N ^ C') *
        (B.nu κ p.N * GT * p.N ^ (-(2 - 6 * p.β)) * ‖ξ‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hL1e hA20)
          (mul_le_mul_of_nonneg_left hL0e hCχ10)) hX6
    _ = (A2 + Cχ1) * Real.log p.N ^ C' *
        (B.nu κ p.N * GT * p.N ^ (-(2 - 6 * p.β)) * ‖ξ‖ ^ 2) := by ring
    _ ≤ C' * Real.log p.N ^ C' * (B.nu κ p.N * GT * p.N ^ (-(2 - 6 * p.β)) * ‖ξ‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsumC (hLpow _)) hX6
    _ = C' * Real.log p.N ^ C' * p.N ^ (-(2 - 6 * p.β)) * (B.nu κ p.N * GT) * ‖ξ‖ ^ 2 := by ring

/-- The sharp cross term at the site. Above a threshold, at every time of the stage, the velocity
gradient of the layer at the origin satisfies
`|⟨ξ̂, ∇u_layer(0) ξ̂^⊥⟩| ≤ N ^ (β/4) N ^ (-(2 - 6β)) ν growth(t) θ_seed` for the unit wave vector
`ξ̂ = ξ / |ξ|`. The power `N ^ (β/4)` has absorbed the constant of
`site_cross_sharp_aux_explicit`. -/
theorem site_cross_sharp (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ,
        |inner ℝ (‖R.xi p.N t‖⁻¹ • R.xi p.N t)
            ((fderiv ℝ (uLayer Pr p R Nprev t) 0) (perp (‖R.xi p.N t‖⁻¹ • R.xi p.N t)))| ≤
          p.N ^ (p.β / 4) * p.N ^ (-(2 - 6 * p.β)) * (B.nu κ p.N * (R.growth t * p.thetaSeed)) := by
  classical
  obtain ⟨N1, C, hC0, hmain⟩ := site_cross_sharp_aux_explicit Pr β Cg
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, fun p hpβ _ ↦ absurd (hpβ ▸ p.β_pos) hβ⟩
  obtain ⟨N2, hN2⟩ := polylog_absorb C C (β / 4) (by positivity)
  refine ⟨max N1 N2, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH hA t ht
  have hN1 : N1 ≤ p.N := (le_max_left _ _).trans hpN
  have hN2' : N2 ≤ p.N := (le_max_right _ _).trans hpN
  have hNpos : 0 < p.N := Real.exp_pos _
  have habs : C * Real.log p.N ^ C ≤ p.N ^ (p.β / 4) := by rw [hpβ]; exact hN2 p.N hN2'
  have hW := hmain p hpβ hN1 R K Nprev hG hH hA t ht
  have hX0 : 0 ≤ B.nu κ p.N * (R.growth t * p.thetaSeed) := by
    refine mul_nonneg ?_ (mul_nonneg (hA t ht).1 (Real.rpow_pos_of_pos hNpos _).le)
    unfold Background.nu; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  set ξ : R2 := R.xi p.N t
  set c : ℝ := ‖ξ‖⁻¹ with hc
  have hscal : inner ℝ (c • ξ) ((fderiv ℝ (uLayer Pr p R Nprev t) 0) (perp (c • ξ))) =
      c ^ 2 * inner ℝ ξ ((fderiv ℝ (uLayer Pr p R Nprev t) 0) (perp ξ)) := by
    rw [Tower.frame2D_facts_aux_perp_smul, map_smul, real_inner_smul_left,
        real_inner_smul_right]; ring
  have hc2 : c ^ 2 * ‖ξ‖ ^ 2 ≤ 1 := by
    rw [← mul_pow, hc]
    by_cases h0 : ‖ξ‖ = 0
    · rw [h0]; norm_num
    · rw [inv_mul_cancel₀ h0]; norm_num
  rw [hscal, abs_mul, abs_of_nonneg (sq_nonneg c)]
  have hR0 : 0 ≤ C * Real.log p.N ^ C * p.N ^ (-(2 - 6 * p.β)) *
      (B.nu κ p.N * (R.growth t * p.thetaSeed)) := by
    have hlog0 : 0 ≤ Real.log p.N :=
      Real.log_nonneg ((Real.one_lt_exp_iff.2 one_pos).le.trans hG.N_ge)
    exact mul_nonneg (mul_nonneg (mul_nonneg hC0 (Real.rpow_nonneg hlog0 _))
        (Real.rpow_nonneg hNpos.le _)) hX0
  calc c ^ 2 * |inner ℝ ξ ((fderiv ℝ (uLayer Pr p R Nprev t) 0) (perp ξ))|
      ≤ c ^ 2 * (C * Real.log p.N ^ C * p.N ^ (-(2 - 6 * p.β)) *
        (B.nu κ p.N * (R.growth t * p.thetaSeed)) *
          ‖ξ‖ ^ 2) := mul_le_mul_of_nonneg_left hW (sq_nonneg c)
    _ = (c ^ 2 * ‖ξ‖ ^ 2) *
          (C * Real.log p.N ^ C * p.N ^ (-(2 - 6 * p.β)) *
            (B.nu κ p.N * (R.growth t * p.thetaSeed))) := by ring
    _ ≤ 1 * (C * Real.log p.N ^ C * p.N ^ (-(2 - 6 * p.β)) *
        (B.nu κ p.N * (R.growth t * p.thetaSeed))) :=
        mul_le_mul_of_nonneg_right hc2 hR0
    _ = C * Real.log p.N ^ C *
        (p.N ^ (-(2 - 6 * p.β)) * (B.nu κ p.N * (R.growth t * p.thetaSeed))) := by ring
    _ ≤ p.N ^ (p.β / 4) * (p.N ^ (-(2 - 6 * p.β)) * (B.nu κ p.N * (R.growth t * p.thetaSeed))) :=
        mul_le_mul_of_nonneg_right habs (mul_nonneg (Real.rpow_nonneg hNpos.le _) hX0)
    _ = _ := by ring

/-- The frequency threshold of `site_cross_sharp`. -/
def NthrCross (Pr : Profiles) (β Cg : ℝ) : ℝ :=
  Classical.choose (site_cross_sharp Pr β Cg)

/-- Above the threshold `NthrCross`, the cross term at the site is at most
`N ^ (-(1 - 2β)) ν growth(t) θ_seed`, the bound that the cross shear row `Tower.CrossRow` of the
tower asks for. -/
theorem nthrCross_spec (Pr : Profiles) (β Cg : ℝ) :
    ∀ (p : LayerParams), p.β = β → NthrCross Pr β Cg ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ,
        |inner ℝ (‖R.xi p.N t‖⁻¹ • R.xi p.N t)
            ((fderiv ℝ (uLayer Pr p R Nprev t) 0) (perp (‖R.xi p.N t‖⁻¹ • R.xi p.N t)))| ≤
          p.N ^ (-(1 - 2 * p.β)) * (B.nu κ p.N * (R.growth t * p.thetaSeed)) := by
  intro p hpβ hpN κ B R K Nprev hG hH hA t ht
  have h := Classical.choose_spec (site_cross_sharp Pr β Cg) p hpβ hpN R K Nprev hG hH hA t ht
  refine h.trans ?_
  have hNpos : 0 < p.N := Real.exp_pos _
  have hN1 : 1 ≤ p.N := (Real.one_lt_exp_iff.2 one_pos).le.trans hG.N_ge
  have hX0 : 0 ≤ B.nu κ p.N * (R.growth t * p.thetaSeed) := by
    refine mul_nonneg ?_ (mul_nonneg (hA t ht).1 (Real.rpow_pos_of_pos hNpos _).le)
    unfold Background.nu; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  refine mul_le_mul_of_nonneg_right ?_ hX0
  rw [← Real.rpow_add hNpos]
  exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [p.β_le, p.β_pos])

end Layer
end BoussinesqBlowup
