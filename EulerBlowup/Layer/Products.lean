/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import EulerBlowup.Layer.Velocity.Packet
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
# Lemma 4.5 for the ring

The product bound of a smooth envelope with an oscillating factor, for phases in the ring regime
`PhaseRegimeRing`: the `C^j` norm of `g sin Φ` and `g cos Φ` is at most a constant times
`(γ + CX) ^ e` times the sum of `‖g‖_{C^i} (N l) ^ (j - i)`
(`exists_cnorm_mul_sin_cos_phase_le_ring`). Each derivative that
falls on the phase costs a factor `N l`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

/-- The oscillating factors `sin Φ` and `cos Φ` of the packet phase are smooth, a step of
`exists_cnorm_mul_sin_cos_phase_le_ring`. -/
theorem contDiff_sin_cos_phase_ring (rg : RingGeom) (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ)
    (h : PhaseRegimeRing rg X M γ CX ℓ')
    (N : ℝ) (l : ℕ) (ϑ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ Real.sin (Layer.phaseΦ N l X ϑ y)) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ Real.cos (Layer.phaseΦ N l X ϑ y)) :=
  Layer.contDiff_sin_cos_phaseΦ (abs_iteratedPartialDeriv_phase_le_ring rg X M γ CX ℓ' h).1 N l ϑ

/-- Lemma 4.5 on the ring. For every order `j` there are `C ≥ 0` and an exponent `e` such that, for
phases in the ring regime, `N ≥ 1`, `l ≥ 1` and a smooth envelope `g` supported in the ball of
radius `ℓ'`, the `C^j` norms of `g sin Φ` and `g cos Φ` are at most
`C (γ + CX) ^ e ∑_{i ≤ j} ‖g‖_{C^i} (N l) ^ (j - i)`. -/
theorem exists_cnorm_mul_sin_cos_phase_le_ring : ∀ (rg : RingGeom) (j : ℕ), ∃ C : ℝ,
    0 ≤ C ∧ ∃ e : ℕ,
    ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseRegimeRing rg X M γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (ϑ : ℝ) (g : R2 → ℝ),
      ContDiff ℝ ∞ g → tsupport g ⊆ Metric.ball (0 : R2) ℓ' →
      Analysis.cnorm j (fun x ↦ g x * Real.sin (Layer.phaseΦ N l X ϑ x)) ≤
          ENNReal.ofReal (C * (γ + CX) ^ e *
            ∑ i ∈ Finset.range (j + 1), Analysis.cn i g * (N * l) ^ (j - i)) ∧
        Analysis.cnorm j (fun x ↦ g x * Real.cos (Layer.phaseΦ N l X ϑ x)) ≤
          ENNReal.ofReal (C * (γ + CX) ^ e *
            ∑ i ∈ Finset.range (j + 1), Analysis.cn i g * (N * l) ^ (j - i)) := by
  intro rg j
  obtain ⟨C, hC, e, h45⟩ := Layer.cnorm_mul_trig_phaseΦ_le j
  exact ⟨C, hC, e, fun X M γ CX ℓ' h ↦ h45 X γ CX ℓ' h.one_le_γ h.CX_pos
    (abs_iteratedPartialDeriv_phase_le_ring rg X M γ CX ℓ' h).1
      (abs_iteratedPartialDeriv_phase_le_ring rg X M γ CX ℓ' h).2⟩

end Layer
end Ring
end EulerBlowup
