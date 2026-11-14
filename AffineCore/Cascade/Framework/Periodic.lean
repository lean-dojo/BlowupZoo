/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

public import AffineCore.Cascade.Framework.Calculus
import AffineCore.Cascade.Framework.ParamIntegral

/-!
# Functions periodic in the phase

The phase operators of the cascade. A level function is `2π` periodic in the fast phase `s`
(`SPeriodic`). Its phase mean `smean φ` averages over the circle through `x`, its oscillating part
is `Pne φ = φ - smean φ`, and `sAnti φ` is the phase antiderivative given by the kernel
`(π - u) / 2π`. The main identities are that `smean` does not depend on the phase and commutes with
time and slow derivatives (`dd_smean`), that the mean of `∂_s φ` vanishes (`smean_dd_s`) with
integration by parts in the phase (`smean_dd_s_mul`), and that `∂_s (sAnti φ) = Pne φ` with
`sAnti φ` of zero mean (`dd_s_sAnti`, `smean_sAnti`). We also bound `|sAnti φ| ≤ π/2 · sup |φ|`
(`norm_sAnti_le`). The operators themselves are defined in
`AffineCore.Design.Statement.CascadeClasses`.

The levels of a layer are built with them in `AffineCore.Cascade.Framework.Levels`.
-/

public section

noncomputable section
open Real Set MeasureTheory intervalIntegral
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.CascadeClasses

open AffineCore.Framework.Cascade AffineCore.CascadeClasses

section SOperators

/-- Replacing the phase keeps the time. -/
@[simp] theorem sAt_fst (x : P3) (σ : ℝ) : (sAt x σ).1 = x.1 := by rfl
/-- Replacing the phase gives the new phase. -/
@[simp] theorem sAt_snd_fst (x : P3) (σ : ℝ) : (sAt x σ).2.1 = σ := by rfl
/-- Replacing the phase keeps the slow position. -/
@[simp] theorem sAt_snd_snd (x : P3) (σ : ℝ) : (sAt x σ).2.2 = x.2.2 := by rfl
/-- Replacing the phase twice keeps the last value. -/
@[simp] theorem sAt_sAt (x : P3) (σ σ' : ℝ) : sAt (sAt x σ) σ' = sAt x σ' := by rfl
/-- Replacing the phase by its own value does nothing. -/
@[simp] theorem sAt_self (x : P3) : sAt x x.2.1 = x := by rfl

/-- `sAt x σ = sAt x 0 + σ e_s`. -/
private theorem sAt_eq_add_smul (x : P3) (σ : ℝ) : sAt x σ = sAt x 0 + σ • Ltr.s.vec := by
  ext <;> simp [sAt, Ltr.vec]

/-- Moving back by `u` along the phase is replacing the phase by `s - u`. -/
theorem sub_smul_svec (x : P3) (u : ℝ) : x - u • Ltr.s.vec = sAt x (x.2.1 - u) := by
  ext <;> simp [sAt, Ltr.vec]

/-- Adding the period is replacing the phase by `s + 2π`. -/
private theorem add_sPer_eq (x : P3) : x + sPer = sAt x (x.2.1 + 2 * π) := by
  ext <;> simp [sAt, sPer]

/-- Adding the period to `sAt x σ` gives `sAt x (σ + 2π)`. -/
private theorem sAt_add_sPer (x : P3) (σ : ℝ) : sAt x σ + sPer = sAt x (σ + 2 * π) := by
  ext <;> simp [sAt, sPer]

/-- A set closed under changing the phase. -/
@[expose] def SCyl (U : Set P3) : Prop := ∀ x ∈ U, ∀ σ : ℝ, sAt x σ ∈ U

/-- Phase cylinders are closed under shifts along the phase. -/
private theorem SCyl.sub_smul {U : Set P3} (hUs : SCyl U) {x : P3} (hx : x ∈ U) (u : ℝ) :
    x - u • Ltr.s.vec ∈ U := by
  rw [sub_smul_svec]; exact hUs x hx _

/-- A phase-periodic function is `2π` periodic along every phase circle. -/
theorem SPeriodic.slice {E : Type}
    {φ : P3 → E} (h : SPeriodic φ) (x : P3) :
    Function.Periodic (fun σ ↦ φ (sAt x σ)) (2 * π) := by
  intro σ
  have := h (sAt x σ)
  rwa [sAt_add_sPer] at this

/-- Directional derivatives of phase-periodic functions are phase periodic. -/
theorem SPeriodic.dd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : P3 → E} (h : SPeriodic φ) (v : P3) : SPeriodic (dd v φ) :=
  dd_periodic h v

/-- Iterated derivatives of phase-periodic functions are phase periodic. -/
theorem SPeriodic.iter {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : P3 → E} (h : SPeriodic φ) (w : List Ltr) : SPeriodic (iter w φ) :=
  iter_periodic h w

/-- Sums of phase-periodic functions are phase periodic. -/
theorem SPeriodic.add {E : Type} [NormedAddCommGroup E]
    {φ ψ : P3 → E} (hφ : SPeriodic φ) (hψ : SPeriodic ψ) :
    SPeriodic (fun x ↦ φ x + ψ x) := fun x ↦ by simp [hφ x, hψ x]

/-- Finite sums of phase-periodic functions are phase periodic. -/
theorem SPeriodic.fsum {ι : Type*} (s : Finset ι) {f : ι → P3 → ℝ} (h : ∀ i ∈ s, SPeriodic (f i)) :
    SPeriodic (fun x ↦ ∑ i ∈ s, f i x) := fun x ↦
  Finset.sum_congr rfl (fun i hi ↦ h i hi x)

/-- Constants are phase periodic. -/
theorem SPeriodic.const {E : Type}
    (c : E) : SPeriodic (fun _ : P3 ↦ c) := fun _ ↦ rfl

/-- Phase-independent functions are phase periodic. -/
theorem SIndep.periodic {E : Type} [NormedAddCommGroup E]
    {φ : P3 → E} (h : SIndep φ) : SPeriodic φ := by
  intro x; rw [add_sPer_eq]; exact h x _

/-- The phase mean does not depend on the phase. -/
theorem smean_sIndep {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : P3 → E) : SIndep (smean φ) := by
  intro x σ; simp [smean]

/-- The phase mean is the same at every point of a phase circle. -/
private theorem smean_apply_sAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : P3 → E) (x : P3) (σ : ℝ) : smean φ (sAt x σ) = smean φ x :=
  smean_sIndep φ x σ

/-- The phase mean of a phase-independent function is the function. -/
private theorem smean_of_sIndep {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {φ : P3 → E} (h : SIndep φ) (x : P3) : smean φ x = φ x := by
  have : (fun σ ↦ φ (sAt x σ)) = fun _ ↦ φ x := funext (fun σ ↦ h x σ)
  simp only [smean, this, intervalIntegral.integral_const, sub_zero, smul_smul]
  rw [inv_mul_cancel₀ (by positivity), one_smul]

/-- Taking the phase mean twice is taking it once. -/
private theorem smean_smean {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (φ : P3 → E) (x : P3) : smean (smean φ) x = smean φ x :=
  smean_of_sIndep (smean_sIndep φ) x

/-- The phase mean of a constant is the constant. -/
private theorem smean_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (c : E) (x : P3) : smean (fun _ : P3 ↦ c) x = c :=
  smean_of_sIndep (fun _ _ ↦ rfl) x

/-- The phase mean of zero is zero. -/
theorem smean_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (x : P3) :
    smean (fun _ : P3 ↦ (0 : E)) x = 0 := smean_const 0 x

/-- `φ` is continuous along the phase circle through `x`. -/
@[expose] def SliceCont {E : Type} [NormedAddCommGroup E] (φ : P3 → E)
    (x : P3) : Prop := Continuous (fun σ ↦ φ (sAt x σ))

/-- A function smooth on a phase cylinder is continuous along every phase circle in it. -/
theorem sliceCont_of_contDiffOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set P3} (hUs : SCyl U) {φ : P3 → E}
    (hφ : ContDiffOn ℝ ∞ φ U) {x : P3} (hx : x ∈ U) : SliceCont φ x := by
  have hmap : Continuous (fun σ : ℝ ↦ sAt x σ) :=
    (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  exact hφ.continuousOn.comp_continuous hmap (fun σ ↦ hUs x hx σ)

/-- The phase mean is additive for functions continuous along the circle. -/
theorem smean_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ ψ : P3 → E} {x : P3} (hφ : SliceCont φ x) (hψ : SliceCont ψ x) :
    smean (fun y ↦ φ y + ψ y) x = smean φ x + smean ψ x := by
  simp only [smean]
  rw [intervalIntegral.integral_add (hφ.intervalIntegrable _ _)
      (hψ.intervalIntegrable _ _), smul_add]

/-- The phase mean commutes with differences for functions continuous along the circle. -/
theorem smean_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ ψ : P3 → E} {x : P3} (hφ : SliceCont φ x) (hψ : SliceCont ψ x) :
    smean (fun y ↦ φ y - ψ y) x = smean φ x - smean ψ x := by
  simp only [smean]
  rw [intervalIntegral.integral_sub (hφ.intervalIntegrable _ _)
      (hψ.intervalIntegrable _ _), smul_sub]

/-- The phase mean commutes with constant factors. -/
theorem smean_const_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (φ : P3 → E) (x : P3) :
    smean (fun y ↦ c • φ y) x = c • smean φ x := by
  simp only [smean]
  rw [intervalIntegral.integral_smul, smul_comm]

/-- The phase mean commutes with negation. -/
theorem smean_neg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : P3 → E)
    (x : P3) : smean (fun y ↦ -φ y) x = -smean φ x := by
  simp only [smean]
  rw [intervalIntegral.integral_neg, smul_neg]

/-- Phase-independent factors come out of the phase mean. -/
private theorem smean_sIndep_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : P3 → ℝ} (hc : SIndep c) (φ : P3 → E) (x : P3) :
    smean (fun y ↦ c y • φ y) x = c x • smean φ x := by
  have : (fun σ ↦ c (sAt x σ) • φ (sAt x σ)) = fun σ ↦ c x • φ (sAt x σ) :=
    funext (fun σ ↦ by rw [hc x σ])
  simp only [smean, this]
  rw [intervalIntegral.integral_smul, smul_comm]

/-- Phase-independent real factors come out of the phase mean. -/
theorem smean_sIndep_mul {c : P3 → ℝ} (hc : SIndep c) (φ : P3 → ℝ) (x : P3) :
    smean (fun y ↦ c y * φ y) x = c x * smean φ x :=
  smean_sIndep_smul hc φ x

/-- The oscillating part has zero phase mean. -/
theorem smean_Pne {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {φ : P3 → E}
    {x : P3} (hφ : SliceCont φ x) : smean (Pne φ) x = 0 := by
  have hψ : SliceCont (smean φ) x := by
    have : (fun σ ↦ smean φ (sAt x σ)) = fun _ ↦ smean φ x := funext (fun σ ↦ smean_apply_sAt φ x σ)
    change Continuous (fun σ ↦ smean φ (sAt x σ))
    rw [this]; exact continuous_const
  change smean (fun y ↦ φ y - smean φ y) x = 0
  rw [smean_sub hφ hψ, smean_smean, sub_self]

/-- The oscillating part of a phase-periodic function is phase periodic. -/
theorem Pne_periodic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : P3 → E} (h : SPeriodic φ) : SPeriodic (Pne φ) :=
  fun x ↦ by simp only [Pne, h x, (smean_sIndep φ).periodic x]

/-- The continuous linear map `(σ, x) ↦ sAt x σ`. -/
def sAtL : (ℝ × P3) →L[ℝ] P3 :=
  ((ContinuousLinearMap.fst ℝ ℝ (ℝ × R2)).comp (ContinuousLinearMap.snd ℝ ℝ P3)).prod
    ((ContinuousLinearMap.fst ℝ ℝ P3).prod
      (((ContinuousLinearMap.snd ℝ ℝ R2).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × R2))).comp
        (ContinuousLinearMap.snd ℝ ℝ P3)))

/-- `sAtL` evaluates to `sAt`. -/
@[simp] theorem sAtL_apply (p : ℝ × P3) : sAtL p = sAt p.2 p.1 := by rfl

/-- The phase mean of a function smooth on an open phase cylinder is smooth there. -/
theorem contDiffOn_smean {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : Set P3} (hU : IsOpen U) (hUs : SCyl U) {φ : P3 → E}
    (hφ : ContDiffOn ℝ ∞ φ U) : ContDiffOn ℝ ∞ (smean φ) U := by
  have hΦ : ContDiffOn ℝ ∞ (fun p : ℝ × P3 ↦ φ (sAt p.2 p.1)) ((univ : Set ℝ) ×ˢ U) := by
    have := hφ.comp (sAtL.contDiff.contDiffOn (s := (univ : Set ℝ) ×ˢ U))
      (fun p (hp : p ∈ (univ : Set ℝ) ×ˢ U) ↦ by simpa using hUs p.2 hp.2 p.1)
    exact this.congr (fun p _ ↦ by simp [Function.comp_apply])
  have := contDiffOn_integral_param (Z := P3) hU (subset_univ _) hΦ (α := 0) (β := 2 * π)
  exact contDiffOn_const.smul this

/-- Derivative of the phase mean: the mean of the derivative in the direction with its phase
component removed. -/
theorem dd_smean {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set P3}
    (hU : IsOpen U) (hUs : SCyl U) {φ : P3 → E}
    (hφ : ContDiffOn ℝ ∞ φ U) (v : P3) {x : P3} (hx : x ∈ U) :
    dd v (smean φ) x = smean (dd (v.1, (0 : ℝ), v.2.2) φ) x := by
  have hΦ : ContDiffOn ℝ 1 (fun p : ℝ × P3 ↦ φ (sAt p.2 p.1)) ((univ : Set ℝ) ×ˢ U) := by
    have := hφ.comp (sAtL.contDiff.contDiffOn (s := (univ : Set ℝ) ×ˢ U))
      (fun p (hp : p ∈ (univ : Set ℝ) ×ˢ U) ↦ by simpa using hUs p.2 hp.2 p.1)
    exact (this.congr (fun p _ ↦ by simp [Function.comp_apply])).of_le (by exact_mod_cast le_top)
  have hI : DifferentiableAt ℝ (fun y ↦ ∫ σ in (0 : ℝ)..2 * π, φ (sAt y σ)) x :=
    (hasFDerivAt_integral_param (Z := P3) isOpen_univ hU (subset_univ _) hΦ hx).differentiableAt
  have h1 := fderiv_integral_param_apply (Z := P3) isOpen_univ hU (subset_univ _) hΦ hx v
    (α := 0) (β := 2 * π)
  unfold smean
  rw [dd_const_smul hI, dd, h1]
  congr 1
  apply intervalIntegral.integral_congr
  intro σ _
  have hd : DifferentiableAt ℝ φ (sAt x σ) := differentiableAt_of_contDiffOn hU hφ (hUs x hx σ)
  have hc : HasFDerivAt (fun p : ℝ × P3 ↦ φ (sAt p.2 p.1))
      ((fderiv ℝ φ (sAt x σ)).comp sAtL) (σ, x) :=
    hd.hasFDerivAt.comp (σ, x) sAtL.hasFDerivAt
  simp only [hc.fderiv, ContinuousLinearMap.coe_comp, Function.comp_apply, sAtL_apply, dd]
  rfl

/-- The phase mean has zero phase derivative. -/
theorem dd_smean_s {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : Set P3} (hU : IsOpen U) (hUs : SCyl U) {φ : P3 → E}
    (hφ : ContDiffOn ℝ ∞ φ U) {x : P3} (hx : x ∈ U) : dd Ltr.s.vec (smean φ) x = 0 := by
  rw [dd_smean hU hUs hφ Ltr.s.vec hx]
  have : ((Ltr.s.vec).1, (0 : ℝ), (Ltr.s.vec).2.2) = (0 : P3) := by ext <;> simp [Ltr.vec]
  rw [this]
  have h0 : (dd (0 : P3) φ) = fun _ ↦ (0 : E) := funext (fun y ↦ dd_dir_zero φ y)
  rw [h0, smean_zero]

/-- The time derivative of the phase mean is the mean of the time derivative. -/
theorem dd_smean_t {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set P3} (hU : IsOpen U) (hUs : SCyl U) {φ : P3 → E}
    (hφ : ContDiffOn ℝ ∞ φ U) {x : P3} (hx : x ∈ U) :
    dd Ltr.t.vec (smean φ) x = smean (dd Ltr.t.vec φ) x := by
  rw [dd_smean hU hUs hφ Ltr.t.vec hx]
  have : ((Ltr.t.vec).1, (0 : ℝ), (Ltr.t.vec).2.2) = Ltr.t.vec := by ext <;> simp [Ltr.vec]
  rw [this]

/-- The slow derivatives of the phase mean are the means of the slow derivatives. -/
theorem dd_smean_a {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set P3} (hU : IsOpen U) (hUs : SCyl U) {φ : P3 → E}
    (hφ : ContDiffOn ℝ ∞ φ U) (k : Fin 2) {x : P3} (hx : x ∈ U) :
    dd (Ltr.a k).vec (smean φ) x = smean (dd (Ltr.a k).vec φ) x := by
  rw [dd_smean hU hUs hφ (Ltr.a k).vec hx]
  have : (((Ltr.a k).vec).1, (0 : ℝ), ((Ltr.a k).vec).2.2) = (Ltr.a k).vec := by
    ext <;> simp [Ltr.vec]
  rw [this]

/-- The phase mean of `∂_s φ` vanishes for phase-periodic `φ`. -/
theorem smean_dd_s {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : Set P3} (hU : IsOpen U) (hUs : SCyl U) {φ : P3 → E}
    (hφ : ContDiffOn ℝ ∞ φ U) (hper : SPeriodic φ) {x : P3} (hx : x ∈ U) :
    smean (dd Ltr.s.vec φ) x = 0 := by
  have hderiv : ∀ σ : ℝ, HasDerivAt (fun σ' ↦ φ (sAt x σ')) (dd Ltr.s.vec φ (sAt x σ)) σ := by
    intro σ
    have hd : DifferentiableAt ℝ φ (sAt x σ) := differentiableAt_of_contDiffOn hU hφ (hUs x hx σ)
    have hl : HasDerivAt (fun σ' : ℝ ↦ sAt x σ') Ltr.s.vec σ := by
      have : (fun σ' : ℝ ↦ sAt x σ') = fun σ' ↦ sAt x 0 + σ' • Ltr.s.vec :=
        funext (fun σ' ↦ sAt_eq_add_smul x σ')
      rw [this]
      exact ((hasDerivAt_id σ).smul_const Ltr.s.vec).const_add (sAt x 0) |>.congr_deriv (by simp)
    exact hd.hasFDerivAt.comp_hasDerivAt σ hl
  have hcont : Continuous (fun σ ↦ dd Ltr.s.vec φ (sAt x σ)) :=
    sliceCont_of_contDiffOn hUs (contDiffOn_dd hU hφ _) hx
  unfold smean
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ ↦ hderiv σ)
      (hcont.intervalIntegrable _ _)]
  have := hper.slice x 0
  simp only [zero_add] at this
  rw [this, sub_self, smul_zero]

/-- Integration by parts in the phase: `smean (∂_s φ · ψ) = -smean (φ · ∂_s ψ)` for periodic `φ` and
`ψ`. -/
theorem smean_dd_s_mul {U : Set P3} (hU : IsOpen U) (hUs : SCyl U) {φ ψ : P3 → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ U) (hψ : ContDiffOn ℝ ∞ ψ U) (hφp : SPeriodic φ) (hψp : SPeriodic ψ)
    {x : P3} (hx : x ∈ U) :
    smean (fun y ↦ dd Ltr.s.vec φ y * ψ y) x = - smean (fun y ↦ φ y * dd Ltr.s.vec ψ y) x := by
  have hprod : ContDiffOn ℝ ∞ (fun y ↦ φ y * ψ y) U := hφ.mul hψ
  have hper : SPeriodic (fun y ↦ φ y * ψ y) := fun y ↦ by simp [hφp y, hψp y]
  have h0 := smean_dd_s hU hUs hprod hper hx
  have heq : EqOn (dd Ltr.s.vec (fun y ↦ φ y * ψ y))
      (fun y ↦ dd Ltr.s.vec φ y * ψ y + φ y * dd Ltr.s.vec ψ y) U := by
    intro y hy
    have := dd_bilin (ContinuousLinearMap.mul ℝ ℝ) (differentiableAt_of_contDiffOn hU hφ hy)
      (differentiableAt_of_contDiffOn hU hψ hy) Ltr.s.vec
    simpa using this
  have h1 : smean (dd Ltr.s.vec (fun y ↦ φ y * ψ y)) x
      = smean (fun y ↦ dd Ltr.s.vec φ y * ψ y + φ y * dd Ltr.s.vec ψ y) x := by
    simp only [smean]
    congr 1
    apply intervalIntegral.integral_congr
    intro σ _
    exact heq (hUs x hx σ)
  have hc1 : SliceCont (fun y ↦ dd Ltr.s.vec φ y * ψ y) x :=
    sliceCont_of_contDiffOn hUs ((contDiffOn_dd hU hφ _).mul hψ) hx
  have hc2 : SliceCont (fun y ↦ φ y * dd Ltr.s.vec ψ y) x :=
    sliceCont_of_contDiffOn hUs (hφ.mul (contDiffOn_dd hU hψ _)) hx
  rw [h1, smean_add hc1 hc2] at h0
  linarith

/-- The continuous linear map `(u, x) ↦ x - u e_s`. -/
def shiftL : (ℝ × P3) →L[ℝ] P3 :=
  (ContinuousLinearMap.snd ℝ ℝ P3) - (ContinuousLinearMap.fst ℝ ℝ P3).smulRight Ltr.s.vec

/-- `shiftL` evaluates to the shift back along the phase. -/
@[simp] private theorem shiftL_apply (p : ℝ × P3) : shiftL p = p.2 - p.1 • Ltr.s.vec := by rfl

/-- The integrand of the phase antiderivative is smooth on `ℝ × U` for a phase cylinder `U`. -/
private theorem contDiffOn_sAnti_integrand {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set P3} (hUs : SCyl U) {φ : P3 → E}
    (hφ : ContDiffOn ℝ ∞ φ U) :
    ContDiffOn ℝ ∞ (fun p : ℝ × P3 ↦ (π - p.1) • φ (p.2 - p.1 • Ltr.s.vec))
      ((univ : Set ℝ) ×ˢ U) := by
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × P3 ↦ φ (p.2 - p.1 • Ltr.s.vec)) ((univ : Set ℝ) ×ˢ U) := by
    have := hφ.comp (shiftL.contDiff.contDiffOn (s := (univ : Set ℝ) ×ˢ U))
      (fun p (hp : p ∈ (univ : Set ℝ) ×ˢ U) ↦ by simpa using hUs.sub_smul hp.2 p.1)
    exact this.congr (fun p _ ↦ by simp [Function.comp_apply])
  have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × P3 ↦ π - p.1) ((univ : Set ℝ) ×ˢ U) :=
    (contDiff_const.sub contDiff_fst).contDiffOn
  exact h2.smul h1

/-- The phase antiderivative of a function smooth on an open phase cylinder is smooth there. -/
theorem contDiffOn_sAnti {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : Set P3} (hU : IsOpen U) (hUs : SCyl U) {φ : P3 → E}
    (hφ : ContDiffOn ℝ ∞ φ U) : ContDiffOn ℝ ∞ (sAnti φ) U := by
  have := contDiffOn_integral_param (Z := P3) hU (subset_univ _)
    (contDiffOn_sAnti_integrand hUs hφ) (α := 0) (β := 2 * π)
  exact contDiffOn_const.smul this

/-- Directional derivatives commute with the phase antiderivative. -/
theorem dd_sAnti {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set P3}
    (hU : IsOpen U) (hUs : SCyl U) {φ : P3 → E}
    (hφ : ContDiffOn ℝ ∞ φ U) (v : P3) {x : P3} (hx : x ∈ U) :
    dd v (sAnti φ) x = sAnti (dd v φ) x := by
  have hΦinf := contDiffOn_sAnti_integrand hUs hφ
  have hΦ : ContDiffOn ℝ 1 (fun p : ℝ × P3 ↦ (π - p.1) • φ (p.2 - p.1 • Ltr.s.vec))
      ((univ : Set ℝ) ×ˢ U) := hΦinf.of_le (by exact_mod_cast le_top)
  have hI : DifferentiableAt ℝ
      (fun y ↦ ∫ u in (0 : ℝ)..2 * π, (π - u) • φ (y - u • Ltr.s.vec)) x :=
    (hasFDerivAt_integral_param (Z := P3) isOpen_univ hU (subset_univ _) hΦ hx).differentiableAt
  have h1 := fderiv_integral_param_apply (Z := P3) isOpen_univ hU (subset_univ _) hΦ hx v
    (α := 0) (β := 2 * π)
  unfold sAnti
  rw [dd_const_smul hI, dd, h1]
  congr 1
  apply intervalIntegral.integral_congr
  intro u _
  have hxu : x - u • Ltr.s.vec ∈ U := hUs.sub_smul hx u
  have hd : DifferentiableAt ℝ φ (x - u • Ltr.s.vec) := differentiableAt_of_contDiffOn hU hφ hxu
  have hA : HasFDerivAt (fun p : ℝ × P3 ↦ φ (p.2 - p.1 • Ltr.s.vec))
      ((fderiv ℝ φ (x - u • Ltr.s.vec)).comp shiftL) (u, x) := by
    have h0 : HasFDerivAt (fun p : ℝ × P3 ↦ φ (shiftL p))
        ((fderiv ℝ φ (shiftL (u, x))).comp shiftL) (u, x) := by
      have hd' : DifferentiableAt ℝ φ (shiftL (u, x)) := by simpa using hd
      exact hd'.hasFDerivAt.comp (u, x) shiftL.hasFDerivAt
    simp only [shiftL_apply] at h0
    exact h0
  have hB : HasFDerivAt (fun p : ℝ × P3 ↦ π - p.1)
      ((0 : ℝ × P3 →L[ℝ] ℝ) - ContinuousLinearMap.fst ℝ ℝ P3) (u, x) :=
    (hasFDerivAt_const π (u, x)).sub (ContinuousLinearMap.fst ℝ ℝ P3).hasFDerivAt
  have hC : HasFDerivAt (fun p : ℝ × P3 ↦ (π - p.1) • φ (p.2 - p.1 • Ltr.s.vec))
      ((π - (u, x).1) • (fderiv ℝ φ (x - u • Ltr.s.vec)).comp shiftL +
        ((0 : ℝ × P3 →L[ℝ] ℝ) - ContinuousLinearMap.fst ℝ ℝ P3).smulRight
          (φ ((u, x).2 - (u, x).1 • Ltr.s.vec))) (u, x) := hB.smul hA
  simp only []
  rw [hC.fderiv]
  simp [dd]

/-- The phase antiderivative of a phase-periodic function is phase periodic. -/
theorem sAnti_periodic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : P3 → E} (h : SPeriodic φ) : SPeriodic (sAnti φ) := by
  intro x
  simp only [sAnti]
  congr 1
  apply intervalIntegral.integral_congr
  intro u _
  simp only
  rw [show x + sPer - u • Ltr.s.vec = (x - u • Ltr.s.vec) + sPer by abel, h]

/-- The phase antiderivative depends only on the values on a phase cylinder. -/
theorem sAnti_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set P3} (hUs : SCyl U) {φ ψ : P3 → E} (h : EqOn φ ψ U) {x : P3}
    (hx : x ∈ U) : sAnti φ x = sAnti ψ x := by
  simp only [sAnti]
  congr 1
  apply intervalIntegral.integral_congr
  intro u _
  simp only [h (hUs.sub_smul hx u)]

/-- The phase mean depends only on the values on a phase cylinder. -/
theorem smean_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set P3} (hUs : SCyl U) {φ ψ : P3 → E} (h : EqOn φ ψ U) {x : P3}
    (hx : x ∈ U) : smean φ x = smean ψ x := by
  simp only [smean]
  congr 1
  apply intervalIntegral.integral_congr
  intro u _
  simp only [h (hUs x hx u)]

/-- The phase antiderivative commutes with differences. -/
private theorem sAnti_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ ψ : P3 → E} {x : P3} (hφ : Continuous fun u : ℝ ↦ φ (x - u • Ltr.s.vec))
    (hψ : Continuous fun u : ℝ ↦ ψ (x - u • Ltr.s.vec)) :
    sAnti (fun y ↦ φ y - ψ y) x = sAnti φ x - sAnti ψ x := by
  simp only [sAnti, smul_sub]
  rw [intervalIntegral.integral_sub, smul_sub]
  · exact ((continuous_const.sub continuous_id).smul hφ).intervalIntegrable _ _
  · exact ((continuous_const.sub continuous_id).smul hψ).intervalIntegrable _ _

/-- A function smooth on a phase cylinder is continuous along shifts in the phase. -/
private theorem shiftCont_of_contDiffOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set P3} (hUs : SCyl U) {φ : P3 → E}
    (hφ : ContDiffOn ℝ ∞ φ U) {x : P3} (hx : x ∈ U) :
    Continuous fun u : ℝ ↦ φ (x - u • Ltr.s.vec) := by
  have hmap : Continuous (fun u : ℝ ↦ x - u • Ltr.s.vec) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  exact hφ.continuousOn.comp_continuous hmap (fun u ↦ hUs.sub_smul hx u)

/-- `∫_0^{2π} (π - u) du = 0`. -/
private theorem integral_pi_sub : ∫ u in (0 : ℝ)..2 * π, (π - u) = 0 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id]
  simp [intervalIntegral.integral_const, integral_id]
  ring

/-- The phase antiderivative of a phase-independent function vanishes. -/
private theorem sAnti_of_sIndep {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {φ : P3 → E} (h : SIndep φ) (x : P3) : sAnti φ x = 0 := by
  have : (fun u : ℝ ↦ (π - u) • φ (x - u • Ltr.s.vec)) = fun u ↦ (π - u) • φ x := by
    funext u; rw [sub_smul_svec, h x]
  simp only [sAnti, this, intervalIntegral.integral_smul_const, integral_pi_sub,
      zero_smul, smul_zero]

/-- The phase antiderivative inverts `∂_s` on the oscillating part: `∂_s (sAnti φ) = Pne φ` for
periodic smooth `φ`. -/
theorem dd_s_sAnti {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : Set P3} (hU : IsOpen U) (hUs : SCyl U) {φ : P3 → E}
    (hφ : ContDiffOn ℝ ∞ φ U) (hper : SPeriodic φ) {x : P3} (hx : x ∈ U) :
    dd Ltr.s.vec (sAnti φ) x = Pne φ x := by
  rw [dd_sAnti hU hUs hφ Ltr.s.vec hx]
  have hgd : ∀ u : ℝ, HasDerivAt (fun u' : ℝ ↦ φ (x - u' • Ltr.s.vec))
      (-(dd Ltr.s.vec φ (x - u • Ltr.s.vec))) u := by
    intro u
    have hd : DifferentiableAt ℝ φ (x - u • Ltr.s.vec) :=
      differentiableAt_of_contDiffOn hU hφ (hUs.sub_smul hx u)
    have hl : HasDerivAt (fun u' : ℝ ↦ x - u' • Ltr.s.vec) (-Ltr.s.vec) u := by
      simpa using ((hasDerivAt_id u).smul_const Ltr.s.vec).const_sub x
    have h2 := hd.hasFDerivAt.comp_hasDerivAt u hl
    refine h2.congr_deriv ?_
    simp [dd]
  have hg'c : Continuous (fun u ↦ dd Ltr.s.vec φ (x - u • Ltr.s.vec)) :=
    shiftCont_of_contDiffOn hUs (contDiffOn_dd hU hφ _) hx
  have hparts := intervalIntegral.integral_smul_deriv_eq_deriv_smul (a := 0) (b := 2 * π)
    (u := fun u ↦ π - u) (u' := fun _ ↦ (-1 : ℝ)) (v := fun u' : ℝ ↦ φ (x - u' • Ltr.s.vec))
    (v' := fun u ↦ -(dd Ltr.s.vec φ (x - u • Ltr.s.vec)))
    (fun u _ ↦ by simpa using (hasDerivAt_id u).const_sub π) (fun u _ ↦ hgd u)
    intervalIntegrable_const (hg'c.neg.intervalIntegrable _ _)
  have hg2 : φ (x - (2 * π) • Ltr.s.vec) = φ x := by
    rw [show x - (2 * π) • Ltr.s.vec = x - sPer by ext <;> simp [sPer, Ltr.vec]]
    have := hper (x - sPer)
    rw [sub_add_cancel] at this
    exact this.symm
  have e1 : ∫ u in (0 : ℝ)..2 * π, (π - u) • -(dd Ltr.s.vec φ (x - u • Ltr.s.vec))
      = -∫ u in (0 : ℝ)..2 * π, (π - u) • (dd Ltr.s.vec φ (x - u • Ltr.s.vec)) := by norm_num
  have e2 : ∫ u in (0 : ℝ)..2 * π, (fun _ ↦ (-1 : ℝ)) u • φ (x - u • Ltr.s.vec)
      = -∫ u in (0 : ℝ)..2 * π, φ (x - u • Ltr.s.vec) := by norm_num
  rw [e1, e2, hg2, zero_smul, sub_zero, sub_zero] at hparts
  have key : ∫ u in (0 : ℝ)..2 * π, (π - u) • (dd Ltr.s.vec φ (x - u • Ltr.s.vec))
      = (2 * π) • φ x - ∫ u in (0 : ℝ)..2 * π, φ (x - u • Ltr.s.vec) := by
    have : ∫ u in (0 : ℝ)..2 * π, (π - u) • (dd Ltr.s.vec φ (x - u • Ltr.s.vec))
        = -((π - 2 * π) • φ x - π • φ x - -∫ u in (0 : ℝ)..2 * π, φ (x - u • Ltr.s.vec)) := by grind
    rw [this, show π - 2 * π = -π by ring, neg_smul, mul_smul, two_smul]
    abel
  have hmean : ∫ u in (0 : ℝ)..2 * π, φ (x - u • Ltr.s.vec) = (2 * π) • smean φ x := by
    simp only [smean, smul_smul]
    rw [mul_inv_cancel₀ (by positivity), one_smul]
    have h1 : (fun u : ℝ ↦ φ (x - u • Ltr.s.vec)) = fun u ↦ (fun σ ↦ φ (sAt x σ)) (x.2.1 - u) := by
      funext u; rw [sub_smul_svec]
    rw [h1, intervalIntegral.integral_comp_sub_left (fun σ ↦ φ (sAt x σ)) x.2.1, sub_zero]
    have hp := (hper.slice x).intervalIntegral_add_eq (x.2.1 - 2 * π) 0
    simp only [sub_add_cancel, zero_add] at hp
    exact hp
  simp only [sAnti, Pne]
  rw [key, hmean, smul_sub, smul_smul, smul_smul,
      inv_mul_cancel₀ (by positivity), one_smul, one_smul]

/-- The phase antiderivative has zero phase mean. -/
theorem smean_sAnti {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : Set P3} (hU : IsOpen U) (hUs : SCyl U) {φ : P3 → E}
    (hφ : ContDiffOn ℝ ∞ φ U) (hper : SPeriodic φ) {x : P3} (hx : x ∈ U) :
    smean (sAnti φ) x = 0 := by
  set H := sAnti φ
  have hHs : ContDiffOn ℝ ∞ H U := contDiffOn_sAnti hU hUs hφ
  have hHp : SPeriodic H := sAnti_periodic hper
  have h1 : H x = sAnti (Pne φ) x := by
    change sAnti φ x = sAnti (fun y ↦ φ y - smean φ y) x
    rw [sAnti_sub (shiftCont_of_contDiffOn hUs hφ hx)
      (shiftCont_of_contDiffOn hUs (contDiffOn_smean hU hUs hφ) hx),
      sAnti_of_sIndep (smean_sIndep φ), sub_zero]
  have h2 : sAnti (Pne φ) x = sAnti (dd Ltr.s.vec H) x :=
    sAnti_congr hUs (fun y hy ↦ (dd_s_sAnti hU hUs hφ hper hy).symm) hx
  have h3 : sAnti (dd Ltr.s.vec H) x = dd Ltr.s.vec (sAnti H) x := (dd_sAnti hU hUs hHs _ hx).symm
  have h4 : dd Ltr.s.vec (sAnti H) x = H x - smean H x := dd_s_sAnti hU hUs hHs hHp hx
  have : H x = H x - smean H x := h1.trans (h2.trans (h3.trans h4))
  exact sub_eq_self.1 this.symm

/-- `|sAnti φ x| ≤ π/2 · M` when `|φ| ≤ M` along the shifts of `x`. -/
theorem norm_sAnti_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : P3 → E} {x : P3} {M : ℝ}
    (hM : ∀ u ∈ Icc (0 : ℝ) (2 * π), ‖φ (x - u • Ltr.s.vec)‖ ≤ M) :
    ‖sAnti φ x‖ ≤ π / 2 * M := by
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have hb : ‖∫ u in (0 : ℝ)..2 * π, (π - u) • φ (x - u • Ltr.s.vec)‖
      ≤ ∫ u in (0 : ℝ)..2 * π, |π - u| * M := by
    refine intervalIntegral.norm_integral_le_of_norm_le h2π ?_ ?_
    · refine Filter.Eventually.of_forall (fun u hu ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM u ⟨le_of_lt hu.1, hu.2⟩) (abs_nonneg _)
    · exact ((continuous_const.sub continuous_id).abs.mul continuous_const).intervalIntegrable _ _
  have hI : ∫ u in (0 : ℝ)..2 * π, |π - u| * M = π ^ 2 * M := by
    rw [intervalIntegral.integral_mul_const]
    congr 1
    have hsplit : ∫ u in (0 : ℝ)..2 * π, |π - u| = (∫ u in (0 : ℝ)..π, |π - u|) +
        ∫ u in π..2 * π, |π - u| :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((continuous_const.sub continuous_id).abs.intervalIntegrable _ _)
        ((continuous_const.sub continuous_id).abs.intervalIntegrable _ _)).symm
    have hA : ∫ u in (0 : ℝ)..π, |π - u| = ∫ u in (0 : ℝ)..π, (π - u) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (by positivity)] at hu
      change |π - u| = π - u
      exact abs_of_nonneg (by linarith [hu.2])
    have hB : ∫ u in π..2 * π, |π - u| = ∫ u in π..2 * π, (u - π) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at hu
      change |π - u| = u - π
      rw [abs_of_nonpos (by linarith [hu.1])]
      ring
    rw [hsplit, hA, hB, intervalIntegral.integral_sub intervalIntegrable_const
        intervalIntegral.intervalIntegrable_id,
      intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id intervalIntegrable_const]
    simp [intervalIntegral.integral_const, integral_id]
    ring
  calc ‖sAnti φ x‖ = |(2 * π)⁻¹| * ‖∫ u in (0 : ℝ)..2 * π, (π - u) • φ (x - u • Ltr.s.vec)‖ := by
        rw [sAnti, norm_smul, Real.norm_eq_abs]
    _ ≤ |(2 * π)⁻¹| * (π ^ 2 * M) := by
        rw [← hI]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    _ = π / 2 * M := by grind

/-- The phase mean vanishes where `φ` vanishes on the whole phase circle. -/
theorem smean_eq_zero_of {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : P3 → E} {x : P3} (h : ∀ σ : ℝ, φ (sAt x σ) = 0) : smean φ x = 0 := by
  simp [smean, h]

/-- The phase antiderivative vanishes where `φ` vanishes on the whole phase circle. -/
theorem sAnti_eq_zero_of {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : P3 → E} {x : P3} (h : ∀ σ : ℝ, φ (sAt x σ) = 0) : sAnti φ x = 0 := by
  have : ∀ u : ℝ, φ (x - u • Ltr.s.vec) = 0 := fun u ↦ by rw [sub_smul_svec]; exact h _
  simp [sAnti, this]

end SOperators

end AffineCore.CascadeClasses
