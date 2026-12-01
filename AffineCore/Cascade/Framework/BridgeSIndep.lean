/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Framework.Periodic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

public import AffineCore.Cascade.Framework.Bridge

/-!
# Exit operators on phase-independent functions

Functions that do not depend on the phase stay so under derivatives, time and coordinate factors,
sums and the exit operators (`op_sIndep`, `iterX_sIndep`). On them the phase terms of `X0` and `Xi`
drop out, so the operators equal those of `withN0`, the same data with frequency zero
(`op_eq_withN0`, `iterX_eq_withN0`). This removes the factor `N` from the bounds of the phase-mean
parts of a layer.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.CascadeClasses

open AffineCore.Framework.Cascade AffineCore.CascadeClasses

/-- A phase-independent function is unchanged by shifts along the phase. -/
private theorem SIndep.comp_add {Φ : P3 → ℝ} (h : SIndep Φ) (c : ℝ) :
    (fun y ↦ Φ (y + c • Ltr.s.vec)) = Φ := by
  funext y
  have : y + c • Ltr.s.vec = sAt y (y.2.1 + c) := by ext <;> simp [sAt, Ltr.vec]
  rw [this, h y]

/-- A phase-independent function has zero phase derivative. -/
private theorem SIndep.dd_s_eq_zero {Φ : P3 → ℝ} (h : SIndep Φ) (x : P3) :
    dd Ltr.s.vec Φ x = 0 := by
  unfold dd
  by_cases hd : DifferentiableAt ℝ Φ x
  · have hline : HasDerivAt (fun c : ℝ ↦ Φ (x + c • Ltr.s.vec)) (fderiv ℝ Φ x Ltr.s.vec) 0 := by
      have h1 : HasFDerivAt Φ (fderiv ℝ Φ x) (x + (0 : ℝ) • Ltr.s.vec) := by
        simpa using hd.hasFDerivAt
      have h2 : HasDerivAt (fun c : ℝ ↦ x + c • Ltr.s.vec) (Ltr.s.vec) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Ltr.s.vec).const_add x
      exact h1.comp_hasDerivAt 0 h2
    have hconst : (fun c : ℝ ↦ Φ (x + c • Ltr.s.vec)) = fun _ ↦ Φ x := by
      funext c; exact congrFun (h.comp_add c) x
    rw [hconst] at hline
    exact (hline.unique (hasDerivAt_const 0 (Φ x))).symm ▸ rfl
  · rw [fderiv_zero_of_not_differentiableAt hd]; rfl

/-- Directional derivatives of phase-independent functions are phase independent. -/
theorem SIndep.dd {Φ : P3 → ℝ} (h : SIndep Φ) (v : P3) : SIndep (CascadeClasses.dd v Φ) := by
  intro x σ
  change fderiv ℝ Φ (sAt x σ) v = fderiv ℝ Φ x v
  have : sAt x σ = x + (σ - x.2.1) • Ltr.s.vec := by ext <;> simp [sAt, Ltr.vec]
  rw [this, ← fderiv_comp_add_right, h.comp_add]

/-- A time coefficient times a phase-independent function is phase independent. -/
private theorem SIndep.tlift_mul {Φ : P3 → ℝ} (h : SIndep Φ) (c : ℝ → ℝ) :
    SIndep (fun x ↦ c x.1 * Φ x) :=
  fun x σ ↦ by simp [h x σ]

/-- A slow coordinate times a phase-independent function is phase independent. -/
private theorem SIndep.coord_mul {Φ : P3 → ℝ} (h : SIndep Φ) (l : Fin 2) :
    SIndep (fun x ↦ x.2.2 l * Φ x) :=
  fun x σ ↦ by simp [h x σ]

/-- Sums of phase-independent functions are phase independent. -/
theorem SIndep.add {Φ Ψ : P3 → ℝ} (hΦ : SIndep Φ) (hΨ : SIndep Ψ) : SIndep (fun x ↦ Φ x + Ψ x) :=
  fun x σ ↦ by simp [hΦ x σ, hΨ x σ]

/-- Differences of phase-independent functions are phase independent. -/
theorem SIndep.sub {Φ Ψ : P3 → ℝ} (hΦ : SIndep Φ) (hΨ : SIndep Ψ) : SIndep (fun x ↦ Φ x - Ψ x) :=
  fun x σ ↦ by simp [hΦ x σ, hΨ x σ]

/-- Constant multiples of phase-independent functions are phase independent. -/
theorem SIndep.const_mul {Φ : P3 → ℝ} (h : SIndep Φ) (c : ℝ) : SIndep (fun x ↦ c * Φ x) :=
  fun x σ ↦ by simp [h x σ]

/-- Finite sums of phase-independent functions are phase independent. -/
private theorem SIndep.fsum {ι : Type} (s : Finset ι) {f : ι → P3 → ℝ} (h : ∀ i ∈ s, SIndep (f i)) :
    SIndep (fun x ↦ ∑ i ∈ s, f i x) :=
  fun x σ ↦ Finset.sum_congr rfl (fun i hi ↦ h i hi x σ)

end AffineCore.CascadeClasses

namespace AffineCore.Framework.Cascade

open AffineCore.CascadeClasses

namespace XData

/-- The same layer data with frequency zero. -/
@[expose] def withN0 {D : Frame} {nmax : ℕ} (X : XData D nmax) : XData D nmax := { X with N := 0 }

/-- The exit operators keep phase independence. -/
private theorem op_sIndep {D : Frame} {nmax : ℕ} (X : XData D nmax) {Φ : P3 → ℝ} (h : SIndep Φ)
    (l : XLtr) :
    SIndep (X.op l Φ) := by
  cases l with
  | zero =>
    change SIndep (X0 X.N X.p X.Emat Φ)
    unfold X0
    exact (h.dd _).sub (SIndep.fsum _ (fun k _ ↦ SIndep.fsum _ (fun l _ ↦
      (((h.dd _).const_mul _).add (h.dd _)).coord_mul l |>.tlift_mul (X.Emat k l))))
  | sp i =>
    change SIndep (Xi X.N X.zeta X.Minv i Φ)
    unfold Xi
    have h1 : SIndep (fun x ↦ X.N * X.zeta i x.1 * CascadeClasses.dd Ltr.s.vec Φ x) := by
      have h' := ((h.dd Ltr.s.vec).tlift_mul (X.zeta i)).const_mul X.N
      intro x σ; have := h' x σ; simp only [sAt_fst] at this ⊢; simpa [mul_assoc] using this
    exact h1.add (SIndep.fsum _ (fun k _ ↦ (h.dd _).tlift_mul (X.Minv k i)))

/-- Iterated exit operators keep phase independence. -/
private theorem iterX_sIndep {D : Frame} {nmax : ℕ} (X : XData D nmax) {Φ : P3 → ℝ} (h : SIndep Φ) :
    ∀ γ : List XLtr, SIndep (X.iterX γ Φ)
  | [] => h
  | l :: γ => X.op_sIndep (iterX_sIndep X h γ) l

/-- On phase-independent functions each exit operator equals that of the frequency-zero data. -/
private theorem op_eq_withN0 {D : Frame} {nmax : ℕ} (X : XData D nmax) {Φ : P3 → ℝ}
    (h : SIndep Φ) (l : XLtr) :
    X.op l Φ = X.withN0.op l Φ := by
  cases l with
  | zero =>
    change X0 X.N X.p X.Emat Φ = X0 0 X.p X.Emat Φ
    funext x; simp [X0, h.dd_s_eq_zero x]
  | sp i =>
    change Xi X.N X.zeta X.Minv i Φ = Xi 0 X.zeta X.Minv i Φ
    funext x; simp [Xi, h.dd_s_eq_zero x]

/-- On phase-independent functions iterated exit operators equal those of the frequency-zero
data. -/
theorem iterX_eq_withN0 {D : Frame} {nmax : ℕ} (X : XData D nmax) {Φ : P3 → ℝ} (h : SIndep Φ) :
    ∀ γ : List XLtr, X.iterX γ Φ = X.withN0.iterX γ Φ
  | [] => rfl
  | l :: γ => by
    change X.op l (X.iterX γ Φ) = X.withN0.op l (X.withN0.iterX γ Φ)
    rw [X.op_eq_withN0 (X.iterX_sIndep h γ) l, iterX_eq_withN0 X h γ]

end XData

end AffineCore.Framework.Cascade
