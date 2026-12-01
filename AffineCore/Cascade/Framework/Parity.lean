/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

public import AffineCore.Cascade.Framework.Duhamel

/-!
# Parity in the phase and in the slow variable

The symmetries of the cascade: `sNegL` reverses the phase `s ↦ -s` and `aNegL` reflects the slow
variable `a ↦ -a`. `HasParity L ε φ` says `φ ∘ L = ε φ`. Parity passes to derivatives, with a sign
change for directions that `L` reverses (`HasParity.dd_reversed`), to products, sums and time
coefficients, to the phase mean and antiderivative (`sParity_sAnti` flips the phase parity), and to
Duhamel solutions (`duh_sParity`, `duh_aParity`). A phase-odd periodic function has zero mean.
`amp_unique` is uniqueness for the forced amplitude system.

These parities make each layer odd in `x`, as the base temperature is.
-/

public section

noncomputable section
open Real Set MeasureTheory intervalIntegral
open scoped ContDiff Topology NNReal
open BoussinesqBlowup (R2)

namespace AffineCore.Framework.Cascade

open AffineCore.CascadeClasses

/-- The phase reversal `(t, s, a) ↦ (t, -s, a)`. -/
@[expose] def sNegL : P3 →L[ℝ] P3 :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × R2)).prod
    ((-((ContinuousLinearMap.fst ℝ ℝ R2).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × R2)))).prod
      ((ContinuousLinearMap.snd ℝ ℝ R2).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × R2))))

/-- The slow reflection `(t, s, a) ↦ (t, s, -a)`. -/
@[expose] def aNegL : P3 →L[ℝ] P3 :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × R2)).prod
    (((ContinuousLinearMap.fst ℝ ℝ R2).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × R2))).prod
      (-((ContinuousLinearMap.snd ℝ ℝ R2).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × R2)))))

/-- `sNegL x = (t, -s, a)`. -/
@[simp] theorem sNegL_apply (x : P3) : sNegL x = (x.1, -x.2.1, x.2.2) := by rfl
/-- `aNegL x = (t, s, -a)`. -/
@[simp] theorem aNegL_apply (x : P3) : aNegL x = (x.1, x.2.1, -x.2.2) := by rfl

/-- The phase reversal is an involution. -/
theorem sNegL_sNegL (x : P3) : sNegL (sNegL x) = x := by simp
/-- The slow reflection is an involution. -/
theorem aNegL_aNegL (x : P3) : aNegL (aNegL x) = x := by simp

/-- The phase reversal fixes the time direction. -/
theorem sNegL_vec_t : sNegL Ltr.t.vec = Ltr.t.vec := by
  rw [sNegL_apply]; ext <;> simp [Ltr.vec]
/-- The phase reversal reverses the phase direction. -/
theorem sNegL_vec_s : sNegL Ltr.s.vec = -Ltr.s.vec := by
  rw [sNegL_apply]; ext <;> simp [Ltr.vec]
/-- The phase reversal fixes the slow directions. -/
theorem sNegL_vec_a (k : Fin 2) : sNegL (Ltr.a k).vec = (Ltr.a k).vec := by
  rw [sNegL_apply]; ext <;> simp [Ltr.vec]
/-- The slow reflection fixes the time direction. -/
theorem aNegL_vec_t : aNegL Ltr.t.vec = Ltr.t.vec := by
  rw [aNegL_apply]; ext <;> simp [Ltr.vec]
/-- The slow reflection fixes the phase direction. -/
theorem aNegL_vec_s : aNegL Ltr.s.vec = Ltr.s.vec := by
  rw [aNegL_apply]; ext <;> simp [Ltr.vec]
/-- The slow reflection reverses the slow directions. -/
theorem aNegL_vec_a (k : Fin 2) : aNegL (Ltr.a k).vec = -(Ltr.a k).vec := by
  rw [aNegL_apply]; ext i <;> simp [Ltr.vec]

section Parity

/-- `φ ∘ L = ε φ`. -/
@[expose] def HasParity {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : P3 →L[ℝ] P3) (ε : ℝ) (φ : P3 → E) : Prop := ∀ x, φ (L x) = ε • φ x

/-- For `ε ≠ 0`, a function with parity is differentiable at `y` when it is at `L y`. -/
private theorem HasParity.differentiableAt_of {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : P3 →L[ℝ] P3} {ε : ℝ} (hε : ε ≠ 0) {φ : P3 → E}
    (h : HasParity L ε φ) {y : P3} (hd : DifferentiableAt ℝ φ (L y)) : DifferentiableAt ℝ φ y := by
  have hfun : φ = fun z ↦ ε⁻¹ • φ (L z) := by
    funext z; rw [h z, smul_smul, inv_mul_cancel₀ hε, one_smul]
  have h1 : DifferentiableAt ℝ (φ ∘ L) y := hd.comp y L.differentiableAt
  rw [hfun]
  exact h1.const_smul ε⁻¹

/-- For an involution `L` and `ε ≠ 0`, `dd v φ (L x) = ε dd (L v) φ x`. -/
private theorem HasParity.dd_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : P3 →L[ℝ] P3} (hL : ∀ x, L (L x) = x) {ε : ℝ} (hε : ε ≠ 0)
    {φ : P3 → E} (h : HasParity L ε φ) (v : P3) (x : P3) :
    dd v φ (L x) = ε • dd (L v) φ x := by
  by_cases hd : DifferentiableAt ℝ φ x
  · have hdL : DifferentiableAt ℝ φ (L x) :=
      h.differentiableAt_of hε (by rw [hL]; exact hd)
    have h1 : HasFDerivAt (fun y ↦ φ (L y)) ((fderiv ℝ φ (L x)).comp L) x :=
      hdL.hasFDerivAt.comp x L.hasFDerivAt
    have h2 : HasFDerivAt (fun y ↦ φ (L y)) (ε • fderiv ℝ φ x) x :=
      (hd.hasFDerivAt.const_smul ε).congr_of_eventuallyEq
        (Filter.Eventually.of_forall (fun y ↦ h y))
    have heq := h1.unique h2
    have := congrArg (fun T : P3 →L[ℝ] E ↦ T (L v)) heq
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, hL] at this
    simp only [dd, this]
    rfl
  · have hdL : ¬ DifferentiableAt ℝ φ (L x) := fun h' ↦ hd (h.differentiableAt_of hε h')
    simp [dd, fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hdL]

/-- Derivatives in directions fixed by `L` keep the parity. -/
theorem HasParity.dd_fixed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : P3 →L[ℝ] P3} (hL : ∀ x, L (L x) = x) {ε : ℝ} (hε : ε ≠ 0)
    {φ : P3 → E} (h : HasParity L ε φ) {v : P3} (hv : L v = v) : HasParity L ε (dd v φ) := by
  intro x; rw [h.dd_apply hL hε v x, hv]

/-- Derivatives in directions reversed by `L` flip the parity. -/
theorem HasParity.dd_reversed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : P3 →L[ℝ] P3} (hL : ∀ x, L (L x) = x) {ε : ℝ} (hε : ε ≠ 0)
    {φ : P3 → E} (h : HasParity L ε φ) {v : P3} (hv : L v = -v) : HasParity L (-ε) (dd v φ) := by
  intro x
  rw [h.dd_apply hL hε v x, hv, show (-v : P3) = (-1 : ℝ) • v by simp, dd_dir_smul]
  simp

/-- Parities multiply under products. -/
theorem HasParity.mul {L : P3 →L[ℝ] P3} {ε ε' : ℝ} {φ ψ : P3 → ℝ} (h : HasParity L ε φ)
    (h' : HasParity L ε' ψ) : HasParity L (ε * ε') (fun x ↦ φ x * ψ x) := by
  intro x; simp only [h x, h' x, smul_eq_mul]; ring

/-- Parity is kept under sums. -/
theorem HasParity.add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : P3 →L[ℝ] P3} {ε : ℝ} {φ ψ : P3 → E} (h : HasParity L ε φ)
    (h' : HasParity L ε ψ) : HasParity L ε (fun x ↦ φ x + ψ x) := by
  intro x; simp [h x, h' x, smul_add]

/-- Finite sums of functions of one parity have that parity. -/
theorem HasParity.fsum {L : P3 →L[ℝ] P3} {ε : ℝ} {ι : Type*} (s : Finset ι) {f : ι → P3 → ℝ}
    (h : ∀ i ∈ s, HasParity L ε (f i)) : HasParity L ε (fun x ↦ ∑ i ∈ s, f i x) := fun x ↦ by
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl (fun i hi ↦ h i hi x)

/-- Parity is kept under constant multiples. -/
theorem HasParity.const_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : P3 →L[ℝ] P3} {ε : ℝ} {φ : P3 → E} (h : HasParity L ε φ) (c : ℝ) :
    HasParity L ε (fun x ↦ c • φ x) := by
  intro x; change c • φ (L x) = ε • (c • φ x); rw [h x, smul_comm]

/-- Functions of time alone are even for any `L` that keeps time. -/
theorem HasParity.of_t {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : P3 →L[ℝ] P3) (hL : ∀ x, (L x).1 = x.1) (c : ℝ → E) :
    HasParity L 1 (fun x ↦ c x.1) := by
  intro x; simp [hL x]

/-- The phase mean keeps the slow parity. -/
theorem aParity_smean {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ε : ℝ}
    {φ : P3 → E} (h : HasParity aNegL ε φ) : HasParity aNegL ε (smean φ) := by
  intro x
  simp only [smean]
  have hf : (fun σ ↦ φ (sAt (aNegL x) σ)) = fun σ ↦ ε • φ (sAt x σ) := by
    funext σ
    have h1 := h (sAt x σ)
    simp only [aNegL_apply, sAt] at h1 ⊢
    exact h1
  rw [hf, intervalIntegral.integral_smul, smul_comm]

/-- The phase mean is even in the phase. -/
theorem sParity_smean_even {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : P3 → E) (x : P3) : smean φ (sNegL x) = smean φ x := by
  rfl

/-- A phase-odd periodic function has zero phase mean. -/
theorem sOdd_smean_eq_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : P3 → E} (h : HasParity sNegL (-1) φ) (hper : SPeriodic φ) (x : P3) :
    smean φ x = 0 := by
  have hodd : ∀ σ : ℝ, φ (sAt x (-σ)) = -φ (sAt x σ) := fun σ ↦ by
    have := h (sAt x σ); simpa [sAt] using this
  have hI : ∫ σ in (0 : ℝ)..2 * π, φ (sAt x σ) = -∫ σ in (0 : ℝ)..2 * π, φ (sAt x σ) := by
    calc ∫ σ in (0 : ℝ)..2 * π, φ (sAt x σ) = ∫ σ in (-(2 * π))..0, φ (sAt x σ) := by
          have := (hper.slice x).intervalIntegral_add_eq (-(2 * π)) 0
          simp only [neg_add_cancel, zero_add] at this
          exact this.symm
      _ = ∫ σ in (0 : ℝ)..2 * π, φ (sAt x (-σ)) := by
          rw [intervalIntegral.integral_comp_neg (fun σ ↦ φ (sAt x σ))]; simp
      _ = -∫ σ in (0 : ℝ)..2 * π, φ (sAt x σ) := by cas
  have : ∫ σ in (0 : ℝ)..2 * π, φ (sAt x σ) = 0 := by
    have h2 := congrArg (fun z ↦ z + ∫ σ in (0 : ℝ)..2 * π, φ (sAt x σ)) hI
    simp only [neg_add_cancel] at h2
    have : (2 : ℝ) • ∫ σ in (0 : ℝ)..2 * π, φ (sAt x σ) = 0 := by rw [two_smul]; exact h2
    exact (smul_eq_zero.1 this).resolve_left (by norm_num)
  simp [smean, this]

/-- The phase antiderivative keeps the slow parity. -/
theorem aParity_sAnti {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ε : ℝ}
    {φ : P3 → E} (h : HasParity aNegL ε φ) : HasParity aNegL ε (sAnti φ) := by
  intro x
  simp only [sAnti]
  have hf : (fun u : ℝ ↦ (π - u) • φ (aNegL x - u • Ltr.s.vec))
      = fun u ↦ ε • ((π - u) • φ (x - u • Ltr.s.vec)) := by
    funext u
    have h1 := h (x - u • Ltr.s.vec)
    have hpt : aNegL (x - u • Ltr.s.vec) = aNegL x - u • Ltr.s.vec := by
      rw [map_sub, map_smul, aNegL_vec_s]
    rw [hpt] at h1
    rw [h1, smul_comm]
  rw [hf, intervalIntegral.integral_smul, smul_comm]

/-- The phase antiderivative flips the phase parity of a periodic function. -/
theorem sParity_sAnti {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ε : ℝ}
    {φ : P3 → E} (h : HasParity sNegL ε φ) (hper : SPeriodic φ) :
    HasParity sNegL (-ε) (sAnti φ) := by
  intro x
  simp only [sAnti]
  have e := intervalIntegral.integral_comp_sub_left
    (fun u ↦ (π - u) • φ (sNegL x - u • Ltr.s.vec)) (2 * π) (a := 0) (b := 2 * π)
  simp only [sub_self, sub_zero] at e
  have key : ∫ u in (0 : ℝ)..2 * π, (π - u) • φ (sNegL x - u • Ltr.s.vec)
      = (-ε) • ∫ u in (0 : ℝ)..2 * π, (π - u) • φ (x - u • Ltr.s.vec) := by
    rw [← e, ← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro u _
    have hpt : sNegL x - (2 * π - u) • Ltr.s.vec = sNegL (x - u • Ltr.s.vec) - sPer := by
      rw [map_sub, map_smul, sNegL_vec_s, sNegL_apply]
      ext <;> simp [sPer, Ltr.vec]; ring
    have hp := hper (sNegL (x - u • Ltr.s.vec) - sPer)
    rw [sub_add_cancel] at hp
    change (π - (2 * π - u)) • φ (sNegL x - (2 * π - u) • Ltr.s.vec) =
        (-ε) • ((π - u) • φ (x - u • Ltr.s.vec))
    rw [hpt, ← hp, h (x - u • Ltr.s.vec), smul_smul, smul_smul]
    congr 1
    ring
  rw [key, smul_comm]

end Parity

section DuhParity

/-- The Duhamel solution keeps any parity `L` that fixes time and commutes with the time slices. -/
private theorem duh_parity {D : Frame} {R : ℝ → ℝ → Mat2} {L : P3 →L[ℝ] P3}
    (hL1 : ∀ x : P3, (L x).1 = x.1)
    (hL2 : ∀ (τ : ℝ) (x : P3), ((τ, (L x).2) : P3) = L (τ, x.2)) {ε : ℝ} {F : P3 → R2}
    (h : HasParity L ε F) : HasParity L ε (duh D R F) := by
  intro x
  unfold duh
  rw [hL1, ← intervalIntegral.integral_smul]
  congr 1
  funext τ
  rw [hL2, h, map_smul]

/-- The Duhamel solution keeps the phase parity. -/
theorem duh_sParity {D : Frame} {R : ℝ → ℝ → Mat2} {ε : ℝ} {F : P3 → R2} (h : HasParity sNegL ε F) :
    HasParity sNegL ε (duh D R F) :=
  duh_parity (fun _x ↦ rfl) (fun _τ _x ↦ rfl) h

/-- The Duhamel solution keeps the slow parity. -/
theorem duh_aParity {D : Frame} {R : ℝ → ℝ → Mat2} {ε : ℝ} {F : P3 → R2} (h : HasParity aNegL ε F) :
    HasParity aNegL ε (duh D R F) :=
  duh_parity (fun _x ↦ rfl) (fun _τ _x ↦ rfl) h

end DuhParity

section Unique

/-- Uniqueness for the forced system `z' = A(t) z + g`: two solutions on `[t_in, b]` with the same
value at `t_in` agree. -/
theorem amp_unique {D : Frame} {Acoef : ℝ → Mat2} (hA : ContinuousOn Acoef D.cdom) {b : ℝ}
    (hb : b < D.Tstar) (g : ℝ → R2)
    {z w : ℝ → R2} (hz : ContinuousOn z (Icc D.tin b)) (hw : ContinuousOn w (Icc D.tin b))
    (hz' : ∀ t ∈ Ico D.tin b, HasDerivAt z (Acoef t (z t) + g t) t)
    (hw' : ∀ t ∈ Ico D.tin b, HasDerivAt w (Acoef t (w t) + g t) t)
    (h0 : z D.tin = w D.tin) : EqOn z w (Icc D.tin b) := by
  have hsub : Icc D.tin b ⊆ D.cdom := fun t ht ↦ ⟨D.t0_lt_tin.trans_le ht.1, ht.2.trans_lt hb⟩
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := D.tin) (b := b)).exists_bound_of_continuousOn (hA.mono hsub)
  set K : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩ with hK
  have hlip : ∀ t ∈ Ico D.tin b, LipschitzOnWith K (fun y : R2 ↦ Acoef t y + g t) univ := by
    intro t ht
    have h1 : LipschitzWith ‖Acoef t‖₊ (fun y : R2 ↦ Acoef t y) := (Acoef t).lipschitzWith
    have h2 : LipschitzWith K (fun y : R2 ↦ Acoef t y) := by
      refine h1.weaken ?_
      rw [← NNReal.coe_le_coe]
      simp only [coe_nnNorm, hK]
      exact (hC t ⟨ht.1, ht.2.le⟩).trans (le_max_left _ _)
    have h3 := LipschitzWith.add h2 (LipschitzWith.const (g t))
    rw [add_zero] at h3
    exact h3.lipschitzOnWith
  exact ODE_solution_unique_of_mem_Icc_right (v := fun t y ↦ Acoef t y + g t) (s := fun _ ↦ univ)
    hlip hz (fun t ht ↦ (hz' t ht).hasDerivWithinAt) (fun _ _ ↦ mem_univ _) hw
    (fun t ht ↦ (hw' t ht).hasDerivWithinAt) (fun _ _ ↦ mem_univ _) h0

end Unique

end AffineCore.Framework.Cascade
