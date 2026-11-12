/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Framework.ODE.Along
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
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Monotonicity.Lemmas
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
import Mathlib.Topology.Sheaves.Presheaf
import PDE.Analysis.ODE.Flow.Estimates

/-!
# A Grönwall bound for the tilt during the blend

`abs_le_of_abs_deriv_le_affine` is a Grönwall inequality: a function vanishing at `a` whose rate is
at most `α |φ| + f₀` stays below `f₀ (t - a) e^{α (t - a)}`. `tilt_abs_le_of_solvesOn` applies it to
the tilt `arcsin (ehat i 0)` of a layer along a solution of a stage field, whose rate is minus the
control minus the strain sum.
-/

public section

noncomputable section

open Set Filter Topology

namespace AffineCore.Skeleton.StageAux.RecoverB

/-- If `φ (a) = 0` and `|φ'| ≤ α |φ| + f₀` on `(a, c)`, then `|φ t| ≤ f₀ (t - a) e^{α (t - a)}` on
`[a, c]`. -/
private theorem abs_le_of_abs_deriv_le_affine {φ φ' : ℝ → ℝ} {a c α f₀ : ℝ}
    (hφc : ContinuousOn φ (Icc a c)) (hφ : ∀ t ∈ Ioo a c, HasDerivAt φ (φ' t) t)
    (h0 : φ a = 0) (hα : 0 ≤ α) (hf₀ : 0 ≤ f₀)
    (hrate : ∀ t ∈ Ioo a c, |φ' t| ≤ α * |φ t| + f₀) :
    ∀ t ∈ Icc a c, |φ t| ≤ f₀ * (t - a) * Real.exp (α * (t - a)) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with hta | hta
  · subst hta; simp [h0]
  set E : ℝ := Real.exp (α * (t - a)) with hE
  have key : ∀ a' ∈ Ioo a t, |φ t| ≤ (|φ a'| + f₀ * (t - a)) * E := by
    intro a' ha'
    have hsub : Icc a' t ⊆ Icc a c := Icc_subset_Icc ha'.1.le ht.2
    have hder : ∀ x ∈ Ico a' t, HasDerivWithinAt φ (φ' x) (Ici x) x := fun x hx ↦
      (hφ x ⟨ha'.1.trans_le hx.1, hx.2.trans_le ht.2⟩).hasDerivWithinAt
    have hbd : ∀ x ∈ Ico a' t, ‖φ' x‖ ≤ α * ‖φ x‖ + f₀ := fun x hx ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact hrate x ⟨ha'.1.trans_le hx.1, hx.2.trans_le ht.2⟩
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (hφc.mono hsub) hder
      (le_refl ‖φ a'‖) hbd t ⟨ha'.2.le, le_rfl⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    have h2 := PDE.Analysis.ODE.gronwallBound_le_add_mul_exp (δ := |φ a'|) (K := α) (ε := f₀)
      (x := t - a') hα hf₀
    have h3 : (|φ a'| + f₀ * (t - a')) * Real.exp (α * (t - a')) ≤
        (|φ a'| + f₀ * (t - a)) * E := by
      apply mul_le_mul _ (Real.exp_le_exp.2 _) (Real.exp_pos _).le
      · have : 0 ≤ f₀ * (t - a) := mul_nonneg hf₀ (by linarith)
        linarith [abs_nonneg (φ a')]
      · have : f₀ * (t - a') ≤ f₀ * (t - a) :=
          mul_le_mul_of_nonneg_left (by linarith [ha'.1]) hf₀
        linarith
      · exact mul_le_mul_of_nonneg_left (by linarith [ha'.1]) hα
    exact h.trans (h2.trans h3)
  have : (𝓝[Ioo a t] a).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hta.ne]
    exact ⟨le_rfl, hta.le⟩
  have hsub : Ioo a t ⊆ Icc a c := fun s hs ↦ ⟨hs.1.le, hs.2.le.trans ht.2⟩
  have hcont : Tendsto φ (𝓝[Ioo a t] a) (𝓝 (φ a)) :=
    ((hφc a ⟨le_rfl, ht.1.trans ht.2⟩).mono hsub).tendsto
  have hlim : Tendsto (fun a' ↦ (|φ a'| + f₀ * (t - a)) * E) (𝓝[Ioo a t] a)
      (𝓝 ((|φ a| + f₀ * (t - a)) * E)) :=
    ((continuous_abs.tendsto _ |>.comp hcont).add tendsto_const_nhds).mul tendsto_const_nhds
  have := le_of_tendsto_of_tendsto tendsto_const_nhds hlim (eventually_nhdsWithin_of_forall key)
  rw [h0, abs_zero, zero_add] at this
  simpa [hE, mul_assoc] using this

/-- Along a solution of a stage field from a state where layer `i` is flat, if the rate
`-u - SigmaIdx` of its tilt is at most `α |tilt| + f₀`, the tilt stays below
`f₀ (t - a) e^{α (t - a)}`. -/
theorem tilt_abs_le_of_solvesOn {m : ℕ} {eta : ℝ → ℝ} {P : Planting m}
    {u : ℝ → StageState m → ℝ} {U : Set (StageState m)} {a c : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a c x) (i : Fin m) {α f₀ : ℝ}
    (hζ2 : ∀ s ∈ Icc a c, 0 < Readings.zeta P (x s) i 1)
    (h0 : Real.arcsin (Readings.ehat P (x a) i 0) = 0) (hα : 0 ≤ α) (hf₀ : 0 ≤ f₀)
    (hrate : ∀ t ∈ Ioo a c,
      |-(u t (x t)) - Readings.SigmaIdx eta P t (x t) i| ≤
        α * |Real.arcsin (Readings.ehat P (x t) i 0)| + f₀) :
    ∀ t ∈ Icc a c,
      |Real.arcsin (Readings.ehat P (x t) i 0)| ≤ f₀ * (t - a) * Real.exp (α * (t - a)) := by
  have hζ : ∀ s ∈ Icc a c, Readings.zeta P (x s) i ≠ 0 := fun s hs h ↦ by
    have := hζ2 s hs
    rw [h] at this
    exact lt_irrefl _ this
  exact abs_le_of_abs_deriv_le_affine (Along.continuousOn_tilt hx i hζ)
    (fun t ht ↦ Along.hasDerivAt_tilt hx ht i (hζ2 t (Ioo_subset_Icc_self ht))) h0 hα hf₀ hrate

end AffineCore.Skeleton.StageAux.RecoverB
