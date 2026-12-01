/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.Stage1Angles
import AffineCore.Framework.ODE.Stage1Basics
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Sheaves.Init

/-!
# The flow map of the first layer is a rotation

A flow map that moves by `M' = u R M` while the angle moves by `psi' = u` is the rotation by the
change of angle applied to its initial value (`transport_of_hasDerivAt`). For the first layer, which
starts at the identity with zero angle, the flow map is `rot psi` along every solution of a stage
field (`M_eq_rot_psi_of_id`).
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1Rigidity

/-- The entries of `(c R) N` in terms of those of `N`. -/
private theorem entry_smul_rotGen_comp (c : ℝ) (N : Mat2) (k : Fin 2) :
    Mat2.entry ((c • Mat2.rotGen).comp N) 0 k = -(c * Mat2.entry N 1 k) ∧
      Mat2.entry ((c • Mat2.rotGen).comp N) 1 k = c * Mat2.entry N 0 k := by
  obtain ⟨p0, p1⟩ := Mat2.perp_coord (N (e k))
  have hs : ((c • Mat2.rotGen).comp N) (e k) = c • Mat2.perp (N (e k)) := by
    rw [ContinuousLinearMap.coe_comp, Function.comp_apply, ← Mat2.rotGen_apply]
    rfl
  constructor <;> simp only [Mat2.entry, hs, PiLp.smul_apply, smul_eq_mul, p0, p1, mul_neg]

/-- The entries of `rot θ`. -/
theorem entry_rot (θ : ℝ) :
    Mat2.entry (Mat2.rot θ) 0 0 = Real.cos θ ∧ Mat2.entry (Mat2.rot θ) 0 1 = -(Real.sin θ) ∧
      Mat2.entry (Mat2.rot θ) 1 0 = Real.sin θ ∧ Mat2.entry (Mat2.rot θ) 1 1 = Real.cos θ := by
  unfold Mat2.rot
  exact Mat2.entry_ofEntries (Real.cos θ) (-(Real.sin θ)) (Real.sin θ) (Real.cos θ)

/-- If `(m0, m1)' = u (-m1, m0)` and `psi' = u`, the vector `(m0, m1)` rotated back by `psi` is
constant. -/
private theorem rotated_back_const {m0 m1 ψ u : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hm0c : ContinuousOn m0 (Icc t₀ t₁)) (hm1c : ContinuousOn m1 (Icc t₀ t₁))
    (hψc : ContinuousOn ψ (Icc t₀ t₁))
    (hm0 : ∀ t ∈ Ioo t₀ t₁, HasDerivAt m0 (-(u t * m1 t)) t)
    (hm1 : ∀ t ∈ Ioo t₀ t₁, HasDerivAt m1 (u t * m0 t) t)
    (hψ : ∀ t ∈ Ioo t₀ t₁, HasDerivAt ψ (u t) t) :
    ∀ t ∈ Icc t₀ t₁,
      m0 t * Real.cos (ψ t) + m1 t * Real.sin (ψ t) =
          m0 t₀ * Real.cos (ψ t₀) + m1 t₀ * Real.sin (ψ t₀) ∧
        -(m0 t * Real.sin (ψ t)) + m1 t * Real.cos (ψ t) =
          -(m0 t₀ * Real.sin (ψ t₀)) + m1 t₀ * Real.cos (ψ t₀) := by
  have hcos : ContinuousOn (fun t ↦ Real.cos (ψ t)) (Icc t₀ t₁) :=
    Real.continuous_cos.comp_continuousOn hψc
  have hsin : ContinuousOn (fun t ↦ Real.sin (ψ t)) (Icc t₀ t₁) :=
    Real.continuous_sin.comp_continuousOn hψc
  intro t ht
  constructor
  · exact ODE.eq_of_hasDerivAt_zero (f := fun t ↦ m0 t * Real.cos (ψ t) + m1 t * Real.sin (ψ t))
      ((hm0c.mul hcos).add (hm1c.mul hsin))
      (fun s hs ↦ by
        have hd := ((hm0 s hs).mul (hψ s hs).cos).add ((hm1 s hs).mul (hψ s hs).sin)
        refine hd.congr_deriv ?_
        ring) t ht
  · exact ODE.eq_of_hasDerivAt_zero
      (f := fun t ↦ -(m0 t * Real.sin (ψ t)) + m1 t * Real.cos (ψ t))
      ((hm0c.mul hsin).neg.add (hm1c.mul hcos))
      (fun s hs ↦ by
        have hd := ((hm0 s hs).mul (hψ s hs).sin).neg.add ((hm1 s hs).mul (hψ s hs).cos)
        refine hd.congr_deriv ?_
        ring) t ht

/-- If `M' = u R M`, `psi' = u` and `M = rot psi` at the start, then `M = rot psi` throughout. -/
private theorem rot_of_hasDerivAt {ψ u : ℝ → ℝ} {M : ℝ → Mat2} {t₀ t₁ : ℝ}
    (hψc : ContinuousOn ψ (Icc t₀ t₁)) (hMc : ContinuousOn M (Icc t₀ t₁))
    (hψ : ∀ t ∈ Ioo t₀ t₁, HasDerivAt ψ (u t) t)
    (hM : ∀ t ∈ Ioo t₀ t₁, HasDerivAt M ((u t • Mat2.rotGen).comp (M t)) t)
    (h0 : M t₀ = Mat2.rot (ψ t₀)) : ∀ t ∈ Icc t₀ t₁, M t = Mat2.rot (ψ t) := by
  have hEc : ∀ i k, ContinuousOn (fun t ↦ Mat2.entry (M t) i k) (Icc t₀ t₁) := by
    intro i k
    have hcont : Continuous (fun N : Mat2 ↦ Mat2.entry N i k) := by
      unfold Mat2.entry
      fun_prop
    exact hcont.comp_continuousOn hMc
  have hE0 : ∀ k, ∀ t ∈ Ioo t₀ t₁,
      HasDerivAt (fun s ↦ Mat2.entry (M s) 0 k) (-(u t * Mat2.entry (M t) 1 k)) t := by
    intro k t ht
    have := Stage1Basics.hasDerivAt_entry (hM t ht) 0 k
    rwa [(entry_smul_rotGen_comp (u t) (M t) k).1] at this
  have hE1 : ∀ k, ∀ t ∈ Ioo t₀ t₁,
      HasDerivAt (fun s ↦ Mat2.entry (M s) 1 k) (u t * Mat2.entry (M t) 0 k) t := by
    intro k t ht
    have := Stage1Basics.hasDerivAt_entry (hM t ht) 1 k
    rwa [(entry_smul_rotGen_comp (u t) (M t) k).2] at this
  have hcol := fun k ↦ rotated_back_const (hEc 0 k) (hEc 1 k) hψc (hE0 k) (hE1 k) hψ
  obtain ⟨r00, r01, r10, r11⟩ := entry_rot (ψ t₀)
  rw [← h0] at r00 r01 r10 r11
  have hsc0 := Real.sin_sq_add_cos_sq (ψ t₀)
  intro t ht
  obtain ⟨p0, q0⟩ := hcol 0 t ht
  obtain ⟨p1, q1⟩ := hcol 1 t ht
  rw [r00, r10] at p0 q0
  rw [r01, r11] at p1 q1
  have hsc := Real.sin_sq_add_cos_sq (ψ t)
  obtain ⟨e00, e01, e10, e11⟩ := entry_rot (ψ t)
  have g00 : Mat2.entry (M t) 0 0 = Mat2.entry (Mat2.rot (ψ t)) 0 0 := by
    rw [e00]
    linear_combination (Real.cos (ψ t)) * p0 - (Real.sin (ψ t)) * q0 -
      (Mat2.entry (M t) 0 0) * hsc + (Real.cos (ψ t)) * hsc0
  have g10 : Mat2.entry (M t) 1 0 = Mat2.entry (Mat2.rot (ψ t)) 1 0 := by
    rw [e10]
    linear_combination (Real.sin (ψ t)) * p0 + (Real.cos (ψ t)) * q0 -
      (Mat2.entry (M t) 1 0) * hsc + (Real.sin (ψ t)) * hsc0
  have g01 : Mat2.entry (M t) 0 1 = Mat2.entry (Mat2.rot (ψ t)) 0 1 := by
    rw [e01]
    linear_combination (Real.cos (ψ t)) * p1 - (Real.sin (ψ t)) * q1 -
      (Mat2.entry (M t) 0 1) * hsc - (Real.sin (ψ t)) * hsc0
  have g11 : Mat2.entry (M t) 1 1 = Mat2.entry (Mat2.rot (ψ t)) 1 1 := by
    rw [e11]
    linear_combination (Real.sin (ψ t)) * p1 + (Real.cos (ψ t)) * q1 -
      (Mat2.entry (M t) 1 1) * hsc + (Real.cos (ψ t)) * hsc0
  apply Mat2.ext_entry
  intro i k
  fin_cases i <;> fin_cases k
  · exact g00
  · exact g01
  · exact g10
  · exact g11

/-- The entries of `rot δ ∘ N` in terms of those of `N`. -/
theorem entry_rot_comp (δ : ℝ) (N : Mat2) (k : Fin 2) :
    Mat2.entry ((Mat2.rot δ).comp N) 0 k = Real.cos δ * Mat2.entry N 0 k -
      Real.sin δ * Mat2.entry N 1 k ∧
      Mat2.entry ((Mat2.rot δ).comp N) 1 k =
        Real.sin δ * Mat2.entry N 0 k + Real.cos δ * Mat2.entry N 1 k := by
  obtain ⟨h0, h1⟩ := Mat2.ofEntries_apply (Real.cos δ) (-(Real.sin δ)) (Real.sin δ)
      (Real.cos δ) (N (e k))
  have hc : ((Mat2.rot δ).comp N) (e k) = Mat2.rot δ (N (e k)) := rfl
  simp only [Mat2.entry, hc]
  unfold Mat2.rot
  rw [h0, h1]
  constructor <;> ring

/-- If `M' = u R M` and `psi' = u`, then `M t = rot (psi t - psi t₀) ∘ M t₀`. -/
theorem transport_of_hasDerivAt {ψ u : ℝ → ℝ} {M : ℝ → Mat2} {t₀ t₁ : ℝ}
    (hψc : ContinuousOn ψ (Icc t₀ t₁)) (hMc : ContinuousOn M (Icc t₀ t₁))
    (hψ : ∀ t ∈ Ioo t₀ t₁, HasDerivAt ψ (u t) t)
    (hM : ∀ t ∈ Ioo t₀ t₁, HasDerivAt M ((u t • Mat2.rotGen).comp (M t)) t) :
    ∀ t ∈ Icc t₀ t₁, M t = (Mat2.rot (ψ t - ψ t₀)).comp (M t₀) := by
  have hEc : ∀ i k, ContinuousOn (fun t ↦ Mat2.entry (M t) i k) (Icc t₀ t₁) := by
    intro i k
    have hcont : Continuous (fun N : Mat2 ↦ Mat2.entry N i k) := by
      unfold Mat2.entry
      fun_prop
    exact hcont.comp_continuousOn hMc
  have hE0 : ∀ k, ∀ t ∈ Ioo t₀ t₁,
      HasDerivAt (fun s ↦ Mat2.entry (M s) 0 k) (-(u t * Mat2.entry (M t) 1 k)) t := by
    intro k t ht
    have := Stage1Basics.hasDerivAt_entry (hM t ht) 0 k
    rwa [(entry_smul_rotGen_comp (u t) (M t) k).1] at this
  have hE1 : ∀ k, ∀ t ∈ Ioo t₀ t₁,
      HasDerivAt (fun s ↦ Mat2.entry (M s) 1 k) (u t * Mat2.entry (M t) 0 k) t := by
    intro k t ht
    have := Stage1Basics.hasDerivAt_entry (hM t ht) 1 k
    rwa [(entry_smul_rotGen_comp (u t) (M t) k).2] at this
  have hcol := fun k ↦ rotated_back_const (hEc 0 k) (hEc 1 k) hψc (hE0 k) (hE1 k) hψ
  intro t ht
  have hsc := Real.sin_sq_add_cos_sq (ψ t)
  apply Mat2.ext_entry
  intro i k
  obtain ⟨p, q⟩ := hcol k t ht
  obtain ⟨r0, r1⟩ := entry_rot_comp (ψ t - ψ t₀) (M t₀) k
  fin_cases i
  · change Mat2.entry (M t) 0 k = Mat2.entry ((Mat2.rot (ψ t - ψ t₀)).comp (M t₀)) 0 k
    rw [r0, Real.cos_sub, Real.sin_sub]
    linear_combination (Real.cos (ψ t)) * p - (Real.sin (ψ t)) * q - (Mat2.entry (M t) 0 k) * hsc
  · change Mat2.entry (M t) 1 k = Mat2.entry ((Mat2.rot (ψ t - ψ t₀)).comp (M t₀)) 1 k
    rw [r1, Real.cos_sub, Real.sin_sub]
    linear_combination (Real.sin (ψ t)) * p + (Real.cos (ψ t)) * q - (Mat2.entry (M t) 1 k) * hsc

/-- Along a solution of a one-layer stage field, `M = rot psi` at the start gives it throughout. -/
private theorem M_eq_rot_psi (eta : ℝ → ℝ) (P : Planting 1) (u : ℝ → StageState 1 → ℝ)
    {U : Set (StageState 1)} {a c : ℝ} {x : ℝ → StageState 1}
    (hsol : ODE.SolvesOn (StageField.fieldWith eta P u) U a c x)
    (h0 : (x a).M 0 = Mat2.rot ((x a).psi)) : ∀ t ∈ Icc a c, (x t).M 0 = Mat2.rot ((x t).psi) := by
  refine rot_of_hasDerivAt (ψ := fun t ↦ (x t).psi) (u := fun t ↦ u t (x t))
      (M := fun t ↦ (x t).M 0)
    (StageState.continuous_psi.comp_continuousOn hsol.cont)
    ((StageState.continuous_M 0).comp_continuousOn hsol.cont) (fun t ht ↦ ?_) (fun t ht ↦ ?_) h0
  · have := StageState.hasDerivAt_psi (hsol.derivAt t ht)
    rwa [StageField.fieldWith_psi] at this
  · have := StageState.hasDerivAt_M (hsol.derivAt t ht) 0
    rwa [StageField.fieldWith_M, show ((0 : Fin 1) : ℕ) + 1 = 1 from rfl,
        Stage1Controls.Dbelow_one] at this

/-- The same along a solution of the full stage field. -/
theorem M_eq_rot_psi_field (pr : SteerProfiles) (P : Planting 1) (cl : StageClock) (F : StageFrozen)
    {U : Set (StageState 1)} {a c : ℝ} {x : ℝ → StageState 1}
    (hsol : ODE.SolvesOn (StageField.field pr P cl F) U a c x)
    (h0 : (x a).M 0 = Mat2.rot ((x a).psi)) : ∀ t ∈ Icc a c, (x t).M 0 = Mat2.rot ((x t).psi) :=
  M_eq_rot_psi pr.eta P (StageField.control pr P cl F) hsol h0

/-- Along a solution starting from zero angle and the identity flow map, `M = rot psi`
throughout. -/
theorem M_eq_rot_psi_of_id (eta : ℝ → ℝ) (P : Planting 1) (u : ℝ → StageState 1 → ℝ)
    {U : Set (StageState 1)} {a c : ℝ} {x : ℝ → StageState 1}
    (hsol : ODE.SolvesOn (StageField.fieldWith eta P u) U a c x)
    (hψ : (x a).psi = 0) (hM : (x a).M 0 = ContinuousLinearMap.id ℝ R2) :
    ∀ t ∈ Icc a c, (x t).M 0 = Mat2.rot ((x t).psi) :=
  M_eq_rot_psi eta P u hsol (by rw [hM, hψ, Stage1Basics.rot_zero])

end Stage1Rigidity
end StageAux
end Skeleton
end AffineCore
