/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Framework.Classes
import Mathlib.Analysis.Calculus.ContDiff.Operations

public import AffineCore.Cascade.Framework.Operators
public import AffineCore.Cascade.Framework.Periodic

/-!
# `s` means of derivatives, for part C of Lemma 5.6

The `s` mean commutes with derivatives of smooth `s` periodic functions on an `s` invariant open set
(`lem_5_6_C_smean_dd`, `lem_5_6_C_smean_iter`), and the mean of an `s` derivative is zero. Hence the
means of `D1 cp φ` and, for `φ` of zero mean, of `DeltaM Cm φ` and of slow derivatives vanish. These
are the steps of part C of Lemma 5.6 that kill most source terms in the mean.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade.SourceMeans

open AffineCore.CascadeClasses

/-- On an open `s` invariant set, the `s` mean of a directional derivative of a smooth `s` periodic
function is the derivative of its mean. -/
private theorem lem_5_6_C_smean_dd {U : Set P3} (hU : IsOpen U) (hUs : SCyl U) {φ : P3 → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ U) (hp : SPeriodic φ) (v : P3) {x : P3} (hx : x ∈ U) :
    smean (dd v φ) x = dd v (smean φ) x := by
  have hsplit : ((v.1, (0 : ℝ), v.2.2) : P3) + v.2.1 • Ltr.s.vec = v := by
    ext <;> simp [Ltr.vec]
  have hfun : dd v φ = fun y ↦ dd (v.1, (0 : ℝ), v.2.2) φ y + v.2.1 • dd Ltr.s.vec φ y := by
    funext y
    rw [← dd_dir_smul, ← dd_dir_add, hsplit]
  have hc1 : SliceCont (dd (v.1, (0 : ℝ), v.2.2) φ) x :=
    sliceCont_of_contDiffOn hUs (contDiffOn_dd hU hφ _) hx
  have hc2 : SliceCont (fun y ↦ v.2.1 • dd Ltr.s.vec φ y) x :=
    sliceCont_of_contDiffOn hUs ((contDiffOn_dd hU hφ _).const_smul _) hx
  rw [hfun, smean_add hc1 hc2, smean_const_smul, smean_dd_s hU hUs hφ hp hx, smul_zero,
    add_zero, dd_smean hU hUs hφ v hx]

/-- The same for iterated derivatives along any word. -/
private theorem lem_5_6_C_smean_iter {U : Set P3} (hU : IsOpen U) (hUs : SCyl U) {φ : P3 → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ U) (hp : SPeriodic φ) (w : List Ltr) :
    EqOn (smean (iter w φ)) (iter w (smean φ)) U := by
  induction w with
  | nil => intro x _; rfl
  | cons l w ih =>
    intro x hx
    rw [iter_cons, iter_cons,
      lem_5_6_C_smean_dd hU hUs (contDiffOn_iter hU hφ w) (hp.iter w) l.vec hx]
    exact dd_congr hU ih l.vec hx

/-- If `φ` has zero `s` mean, every iterated derivative of `φ` has zero `s` mean. -/
private theorem lem_5_6_C_smean_iter_eq_zero {U : Set P3} (hU : IsOpen U) (hUs : SCyl U)
    {φ : P3 → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ U) (hp : SPeriodic φ) (h0 : ∀ x ∈ U, smean φ x = 0) (w : List Ltr)
    {x : P3} (hx : x ∈ U) : smean (iter w φ) x = 0 := by
  rw [lem_5_6_C_smean_iter hU hUs hφ hp w hx]
  exact iter_eq_zero_of_eqOn_open hU h0 w x hx

/-- If `φ` has zero `s` mean, every directional derivative of `φ` has zero `s` mean. -/
theorem lem_5_6_C_smean_dd_eq_zero {U : Set P3} (hU : IsOpen U) (hUs : SCyl U) {φ : P3 → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ U) (hp : SPeriodic φ) (h0 : ∀ x ∈ U, smean φ x = 0) (v : P3)
    {x : P3} (hx : x ∈ U) : smean (dd v φ) x = 0 := by
  rw [lem_5_6_C_smean_dd hU hUs hφ hp v hx, dd_congr hU (ψ := fun _ ↦ (0 : ℝ)) h0 v hx]
  exact dd_const 0 v x

/-- An iterated derivative that contains an `s` derivative has zero `s` mean. -/
private theorem lem_5_6_C_smean_iter_eq_zero_of_ns {U : Set P3} (hU : IsOpen U) (hUs : SCyl U)
    {φ : P3 → ℝ} (hφ : ContDiffOn ℝ ∞ φ U) (hp : SPeriodic φ) {w : List Ltr} (hw : ns w ≠ 0)
    {x : P3} (hx : x ∈ U) : smean (iter w φ) x = 0 := by
  induction w generalizing x with
  | nil => exact absurd ns_nil hw
  | cons l w ih =>
    have hsm : ContDiffOn ℝ ∞ (iter w φ) U := contDiffOn_iter hU hφ w
    rw [iter_cons]
    cases l with
    | s => exact smean_dd_s hU hUs hsm (hp.iter w) hx
    | t =>
      have hw' : ns w ≠ 0 := by simpa [ns_cons] using hw
      rw [lem_5_6_C_smean_dd hU hUs hsm (hp.iter w) _ hx,
        dd_congr hU (ψ := fun _ ↦ (0 : ℝ)) (fun y hy ↦ ih hw' hy) _ hx]
      exact dd_const 0 _ x
    | a k =>
      have hw' : ns w ≠ 0 := by simpa [ns_cons] using hw
      rw [lem_5_6_C_smean_dd hU hUs hsm (hp.iter w) _ hx,
        dd_congr hU (ψ := fun _ ↦ (0 : ℝ)) (fun y hy ↦ ih hw' hy) _ hx]
      exact dd_const 0 _ x

/-- A factor independent of `s` keeps a zero `s` mean. -/
theorem lem_5_6_C_smean_sIndep_mul_eq_zero {c φ : P3 → ℝ} (hc : SIndep c) {x : P3}
    (hφ : smean φ x = 0) : smean (fun y ↦ c y * φ y) x = 0 := by
  rw [smean_sIndep_mul hc φ x, hφ, mul_zero]

/-- A function of time alone is independent of `s`. -/
theorem lem_5_6_C_tcoeff_sIndep (c : ℝ → ℝ) : SIndep (fun y : P3 ↦ c y.1) :=
  tlift_sIndep c

/-- Continuity of the `s` slice survives multiplication by a factor independent of `s`. -/
theorem lem_5_6_C_sliceCont_sIndep_mul {c f : P3 → ℝ} (hc : SIndep c) {x : P3}
    (hf : SliceCont f x) : SliceCont (fun y ↦ c y * f y) x := by
  have : (fun σ ↦ c (sAt x σ) * f (sAt x σ)) = fun σ ↦ c x * f (sAt x σ) :=
    funext (fun σ ↦ by rw [hc x σ])
  change Continuous fun σ ↦ c (sAt x σ) * f (sAt x σ)
  rw [this]
  exact continuous_const.mul hf

/-- Continuity of the `s` slice is closed under finite sums. -/
private theorem lem_5_6_C_sliceCont_sum {ι : Type} (s : Finset ι) {f : ι → P3 → ℝ} {x : P3}
    (h : ∀ i ∈ s, SliceCont (f i) x) : SliceCont (fun y ↦ ∑ i ∈ s, f i y) x := by
  change Continuous fun σ ↦ ∑ i ∈ s, f i (sAt x σ)
  exact continuous_finsetSum s (fun i hi ↦ h i hi)

/-- The `s` mean of a finite sum with continuous slices is the sum of the means. -/
theorem lem_5_6_C_smean_sum {ι : Type} (s : Finset ι) {f : ι → P3 → ℝ} {x : P3}
    (h : ∀ i ∈ s, SliceCont (f i) x) :
    smean (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, smean (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [smean_zero]
  | insert a s ha ih =>
    have h' : ∀ i ∈ s, SliceCont (f i) x := fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [smean_add (h a (Finset.mem_insert_self a s)) (lem_5_6_C_sliceCont_sum s h'), ih h']

/-- A finite sum of functions with continuous slices and zero `s` mean has zero `s` mean. -/
private theorem lem_5_6_C_smean_sum_eq_zero {ι : Type} (s : Finset ι) {f : ι → P3 → ℝ} {x : P3}
    (h : ∀ i ∈ s, SliceCont (f i) x) (h0 : ∀ i ∈ s, smean (f i) x = 0) :
    smean (fun y ↦ ∑ i ∈ s, f i y) x = 0 := by
  rw [lem_5_6_C_smean_sum s h]
  exact Finset.sum_eq_zero h0

/-- A factor depending on time keeps `s` periodicity. -/
theorem lem_5_6_C_sPeriodic_tcoeff_mul (c : ℝ → ℝ) {φ : P3 → ℝ} (hp : SPeriodic φ) :
    SPeriodic (fun y ↦ c y.1 * φ y) := by
  intro y
  have h1 : (y + sPer).1 = y.1 := by simp [sPer]
  change c (y + sPer).1 * φ (y + sPer) = c y.1 * φ y
  rw [h1, hp y]

/-- `D1 cp φ` has zero `s` mean, since every term carries an `s` derivative. -/
theorem lem_5_6_C_smean_D1_eq_zero {U : Set P3} (hU : IsOpen U) (hUs : SCyl U)
    (cp : Fin 2 → ℝ → ℝ) {φ : P3 → ℝ} (hφ : ContDiffOn ℝ ∞ φ U) (hp : SPeriodic φ) {x : P3}
    (hx : x ∈ U) : smean (D1 cp φ) x = 0 := by
  have hk : ∀ k : Fin 2,
      smean (fun y ↦ cp k y.1 * dd (Ltr.a k).vec (dd Ltr.s.vec φ) y) x = 0 := by
    intro k
    apply lem_5_6_C_smean_sIndep_mul_eq_zero (lem_5_6_C_tcoeff_sIndep (cp k))
    have := lem_5_6_C_smean_iter_eq_zero_of_ns hU hUs hφ hp (w := [Ltr.a k, Ltr.s])
      (by simp [ns_cons]) hx
    simpa using this
  have hc : ∀ k : Fin 2,
      SliceCont (fun y ↦ cp k y.1 * dd (Ltr.a k).vec (dd Ltr.s.vec φ) y) x := fun k ↦
    lem_5_6_C_sliceCont_sIndep_mul (lem_5_6_C_tcoeff_sIndep (cp k))
      (sliceCont_of_contDiffOn hUs (contDiffOn_dd hU (contDiffOn_dd hU hφ _) _) hx)
  unfold D1
  refine lem_5_6_C_smean_sIndep_mul_eq_zero (fun _ _ ↦ rfl) ?_
  rw [smean_add (hc _) (hc _), hk, hk, add_zero]

/-- `DeltaM Cm φ` has zero `s` mean when `φ` does. -/
theorem lem_5_6_C_smean_DeltaM_eq_zero {U : Set P3} (hU : IsOpen U) (hUs : SCyl U)
    (Cm : Fin 2 → Fin 2 → ℝ → ℝ) {φ : P3 → ℝ} (hφ : ContDiffOn ℝ ∞ φ U) (hp : SPeriodic φ)
    (h0 : ∀ x ∈ U, smean φ x = 0) {x : P3} (hx : x ∈ U) : smean (DeltaM Cm φ) x = 0 := by
  have hkl : ∀ k l : Fin 2,
      smean (fun y ↦ Cm k l y.1 * dd (Ltr.a k).vec (dd (Ltr.a l).vec φ) y) x = 0 := by
    intro k l
    apply lem_5_6_C_smean_sIndep_mul_eq_zero (lem_5_6_C_tcoeff_sIndep (Cm k l))
    have := lem_5_6_C_smean_iter_eq_zero hU hUs hφ hp h0 [Ltr.a k, Ltr.a l] hx
    simpa using this
  have hc : ∀ k l : Fin 2,
      SliceCont (fun y ↦ Cm k l y.1 * dd (Ltr.a k).vec (dd (Ltr.a l).vec φ) y) x := fun k l ↦
    lem_5_6_C_sliceCont_sIndep_mul (lem_5_6_C_tcoeff_sIndep (Cm k l))
      (sliceCont_of_contDiffOn hUs (contDiffOn_dd hU (contDiffOn_dd hU hφ _) _) hx)
  unfold DeltaM
  exact lem_5_6_C_smean_sum_eq_zero Finset.univ
    (fun k _ ↦ lem_5_6_C_sliceCont_sum Finset.univ (fun l _ ↦ hc k l))
    (fun k _ ↦ lem_5_6_C_smean_sum_eq_zero Finset.univ (fun l _ ↦ hc k l) (fun l _ ↦ hkl k l))

/-- `c_0 ∂_(a_0) φ + c_1 ∂_(a_1) φ` has zero `s` mean when `φ` does. -/
theorem lem_5_6_C_smean_coeff_grad_eq_zero {U : Set P3} (hU : IsOpen U) (hUs : SCyl U)
    (c : Fin 2 → ℝ → ℝ) {φ : P3 → ℝ} (hφ : ContDiffOn ℝ ∞ φ U) (hp : SPeriodic φ)
    (h0 : ∀ x ∈ U, smean φ x = 0) {x : P3} (hx : x ∈ U) :
    smean (fun y ↦ c 0 y.1 * dd (Ltr.a 0).vec φ y + c 1 y.1 * dd (Ltr.a 1).vec φ y) x = 0 := by
  have hk : ∀ k : Fin 2, smean (fun y ↦ c k y.1 * dd (Ltr.a k).vec φ y) x = 0 := fun k ↦
    lem_5_6_C_smean_sIndep_mul_eq_zero (lem_5_6_C_tcoeff_sIndep (c k))
      (lem_5_6_C_smean_dd_eq_zero hU hUs hφ hp h0 _ hx)
  have hc : ∀ k : Fin 2, SliceCont (fun y ↦ c k y.1 * dd (Ltr.a k).vec φ y) x := fun k ↦
    lem_5_6_C_sliceCont_sIndep_mul (lem_5_6_C_tcoeff_sIndep (c k))
      (sliceCont_of_contDiffOn hUs (contDiffOn_dd hU hφ _) hx)
  rw [smean_add (hc _) (hc _), hk, hk, add_zero]

end AffineCore.Construction.Cascade.SourceMeans
