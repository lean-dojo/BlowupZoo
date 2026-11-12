/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Linear
public import AffineCore.Skeleton.Framework.StageAux.Stage1Controls
import AffineCore.Framework.ODE.Stage1Basics
import CAS.CEGA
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
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# The explicit growth run of the first stage

During growth in the first stage the coefficients are constant, and a state on the eigenline
`Omega = u Theta` with `α u^2 = β` stays on it and grows like `e^{α u t}` (`eigenline_exp`). From
the planted state, with `u = N / sqrt A0`, the growth run is explicit (`growthRun_eq`): angle `0`,
identity flow map, `Theta = seed · e^{sqrt A0 sin s (t - a)}` and `Omega = (N / sqrt A0) Theta`.
-/

public section

noncomputable section

open Set Filter Topology
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1Explicit

/-- Along a growth solution of the first stage, the angle and the flow map stay constant. -/
private theorem psi_M_const (pr : SteerProfiles) (P : Planting 1) {U : Set (StageState 1)} {a c : ℝ}
    {x : ℝ → StageState 1} (hsol : ODE.SolvesOn (StageField.growthField pr P) U a c x) :
    ∀ t ∈ Icc a c, (x t).psi = (x a).psi ∧ (x t).M 0 = (x a).M 0 := by
  intro t ht
  refine ⟨?_, ?_⟩
  · refine ODE.eq_of_hasDerivAt_zero (f := fun s ↦ (x s).psi)
      (StageState.continuous_psi.comp_continuousOn hsol.cont) (fun s hs ↦ ?_) t ht
    have := StageState.hasDerivAt_psi (hsol.derivAt s hs)
    rwa [(Stage1Controls.growthField_psi_M pr P s (x s)).1] at this
  · refine Stage1Basics.mat_eq_of_hasDerivAt_zero (M := fun s ↦ (x s).M 0)
      ((StageState.continuous_M 0).comp_continuousOn hsol.cont) (fun s hs ↦ ?_) t ht
    have := StageState.hasDerivAt_M (hsol.derivAt s hs) 0
    rwa [(Stage1Controls.growthField_psi_M pr P s (x s)).2] at this

/-- For `Theta' = α Omega`, `Omega' = β Theta` with `α u^2 = β`, a solution starting on the line
`Omega = u Theta` stays on it and `Theta t = Theta a e^{α u (t - a)}`. -/
private theorem eigenline_exp {Θ Ω : ℝ → ℝ} {a c α β u γ : ℝ}
    (hΘc : ContinuousOn Θ (Icc a c)) (hΩc : ContinuousOn Ω (Icc a c))
    (hΘ : ∀ t ∈ Ioo a c, HasDerivAt Θ (α * Ω t) t) (hΩ : ∀ t ∈ Ioo a c, HasDerivAt Ω (β * Θ t) t)
    (hu : α * u ^ 2 = β) (hγ : γ = α * u) (h0 : Ω a = u * Θ a) :
    ∀ t ∈ Icc a c, Ω t = u * Θ t ∧ Θ t = Θ a * Real.exp (γ * (t - a)) := by
  have hE : ∀ t, HasDerivAt (fun s ↦ Real.exp (γ * (s - a))) (Real.exp (γ * (t - a)) * γ) t := by
    intro t
    have := ((hasDerivAt_id t).sub_const a).const_mul γ
    simpa using this.exp
  have hE' : ∀ t, HasDerivAt (fun s ↦ Real.exp (-(γ * (s - a))))
      (Real.exp (-(γ * (t - a))) * (-γ)) t := by
    intro t
    have := (((hasDerivAt_id t).sub_const a).const_mul γ).neg
    simpa using this.exp
  have hline : ∀ t ∈ Icc a c, Ω t = u * Θ t := by
    have key := ODE.eq_of_hasDerivAt_zero
      (f := fun s ↦ (Ω s - u * Θ s) * Real.exp (γ * (s - a))) (a := a) (b := c)
      ((hΩc.sub (continuousOn_const.mul hΘc)).mul
        ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn))
      (fun s hs ↦ by
        have hd := (((hΩ s hs).sub ((hΘ s hs).const_mul u)).mul (hE s))
        refine hd.congr_deriv ?_
        simp only [Pi.sub_apply]
        rw [hγ, ← hu]
        ring)
    intro t ht
    have := key t ht
    simp only [h0, sub_self, mul_zero, Real.exp_zero, mul_one] at this
    have hne : Real.exp (γ * (t - a)) ≠ 0 := Real.exp_ne_zero _
    have : Ω t - u * Θ t = 0 := by grind
    linarith
  intro t ht
  refine ⟨hline t ht, ?_⟩
  have key := ODE.eq_of_hasDerivAt_zero
    (f := fun s ↦ Θ s * Real.exp (-(γ * (s - a)))) (a := a) (b := c)
    (hΘc.mul ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const)).neg).continuousOn))
    (fun s hs ↦ by
      have hd := (hΘ s hs).mul (hE' s)
      refine hd.congr_deriv ?_
      rw [hline s (Ioo_subset_Icc_self hs), hγ]
      ring)
  have := key t ht
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one] at this
  have hmul : Real.exp (-(γ * (t - a))) * Real.exp (γ * (t - a)) = 1 := by cas
  calc Θ t = Θ t * Real.exp (-(γ * (t - a))) *
        Real.exp (γ * (t - a)) := by rw [mul_assoc, hmul, mul_one]
    _ = Θ a * Real.exp (γ * (t - a)) := by rw [this]

/-- `(A0 sin s / N)(N / sqrt A0)^2 = N sin s` and `sqrt A0 sin s = (A0 sin s / N)(N / sqrt A0)`. -/
theorem slope_identities {A0 N s : ℝ} (hA : 0 < A0) (hN : N ≠ 0) :
    A0 * Real.sin s / N * (N / Real.sqrt A0) ^ 2 = N * Real.sin s ∧
      Real.sqrt A0 * Real.sin s = A0 * Real.sin s / N * (N / Real.sqrt A0) := by grind

/-- The growth run of the first stage from the planted state is explicit: the angle is `0`, the flow
map is the identity, `Theta = seed e^{sqrt A0 sin s (t - a)}` and `Omega = (N / sqrt A0) Theta`. -/
theorem growthRun_eq (pr : SteerProfiles) (P : Planting 1) {s : ℝ} (hp : P.p 0 = Mat2.unitAt s)
    (hA : 0 < P.A0) (hN : P.Nlay 0 ≠ 0) {U : Set (StageState 1)} {a c : ℝ} {x : ℝ → StageState 1}
    (hsol : ODE.SolvesOn (StageField.growthField pr P) U a c x) (seed : ℝ)
    (h0 : x a = StageState.mk 0 (fun _ ↦ Layer.mk (ContinuousLinearMap.id ℝ R2) seed
      (P.Nlay 0 / Real.sqrt P.A0 * seed))) :
    ∀ t ∈ Icc a c, x t = StageState.mk 0 (fun _ ↦ Layer.mk (ContinuousLinearMap.id ℝ R2)
      (seed * Real.exp (Real.sqrt P.A0 * Real.sin s * (t - a)))
      (P.Nlay 0 / Real.sqrt P.A0 * (seed * Real.exp (Real.sqrt P.A0 * Real.sin s * (t - a))))) := by
  have hrig := psi_M_const pr P hsol
  have hψa : (x a).psi = 0 := by rw [h0]; rfl
  have hMa : (x a).M 0 = ContinuousLinearMap.id ℝ R2 := by rw [h0]; rfl
  have hΘa : (x a).Theta 0 = seed := by rw [h0]; rfl
  have hΩa : (x a).Omega 0 = P.Nlay 0 / Real.sqrt P.A0 * (x a).Theta 0 := by rw [hΘa, h0]; rfl
  have hψ : ∀ t ∈ Icc a c, (x t).psi = 0 := fun t ht ↦ (hrig t ht).1.trans hψa
  have hM : ∀ t ∈ Icc a c, (x t).M 0 = ContinuousLinearMap.id ℝ R2 :=
    fun t ht ↦ (hrig t ht).2.trans hMa
  have ha : ∀ t ∈ Icc a c, Readings.acoef pr.eta P t (x t) 0 = P.A0 * Real.sin s / P.Nlay 0 :=
    fun t ht ↦ Stage1Controls.acoef_eq t hp (hψ t ht) (hM t ht)
  have hb : ∀ t ∈ Icc a c, Readings.bcoef P (x t) 0 = P.Nlay 0 * Real.sin s :=
    fun t ht ↦ Stage1Controls.bcoef_eq hp (hM t ht)
  obtain ⟨hu, hγ⟩ := slope_identities (s := s) hA hN
  have hE := eigenline_exp (Θ := fun s ↦ (x s).Theta 0) (Ω := fun s ↦ (x s).Omega 0)
    ((StageState.continuous_Theta 0).comp_continuousOn hsol.cont)
    ((StageState.continuous_Omega 0).comp_continuousOn hsol.cont)
    (fun t ht ↦ by
      have := StageState.hasDerivAt_Theta (hsol.derivAt t ht) 0
      rwa [StageField.growthField, StageField.fieldWith_Theta,
          ha t (Ioo_subset_Icc_self ht)] at this)
    (fun t ht ↦ by
      have := StageState.hasDerivAt_Omega (hsol.derivAt t ht) 0
      rwa [StageField.growthField, StageField.fieldWith_Omega,
          hb t (Ioo_subset_Icc_self ht)] at this)
    hu hγ hΩa
  intro t ht
  obtain ⟨hΩt, hΘt⟩ := hE t ht
  rw [hΘa] at hΘt
  refine Prod.ext (hψ t ht) (funext fun i ↦ ?_)
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  refine Prod.ext (hM t ht) (Prod.ext ?_ ?_)
  · exact hΘt
  · change (x t).Omega 0 = _
    rw [hΩt, hΘt]
    rfl

end Stage1Explicit
end StageAux
end Skeleton
end AffineCore
