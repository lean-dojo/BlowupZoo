/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.ReducedSystem.Dressed.Manoeuvre
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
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
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Real time and slow time for a dressed stage

Converts between the real time `t` of a stage and its slow time `s = ψ₀ σ (t - tIn)` (`timeOf`,
`slowOf`), and writes the dressed reduced system in real time. Along a run `z` of slow time,
`growthOf` is the growth factor `Θ(s) / Θ(0)` of the child's temperature amplitude, `whatOf` its
scaled vorticity `V(s) / (ψ₀ Θ(0))`, and `aOf`, `bOf` are the dressed feeding and torque
coefficients of the linear system these two satisfy.

`hab_h1_signs_time_aux` collects the order facts of the change of time, `hab_h1_signs_torque_aux`
factors the torque as `cos(ψ₀ p) (1 - overTilt)`, and `dressed_riccati` is the Riccati equation
`r' = (1 + ε₃) τ - r^2 (1 + ε₂) / (ψ₀^2 + C^2)` for the ratio `r = V / Θ` under a dressing. The ring
stages and the numerical pre-crossing windows use them.
-/

public section

noncomputable section
open Real Set MeasureTheory

namespace BoussinesqBlowup.ReducedSystem

/-- The real time `tIn + s / (ψ₀ σ)` at slow time `s` of a stage that starts at `tIn`. -/
@[expose] def timeOf (ψ₀ σ tIn s : ℝ) : ℝ := tIn + s / (ψ₀ * σ)

/-- The slow time `ψ₀ σ (t - tIn)` at real time `t` of a stage that starts at `tIn`. -/
@[expose] def slowOf (ψ₀ σ tIn t : ℝ) : ℝ := ψ₀ * σ * (t - tIn)

/-- The dressed feeding coefficient `(1 + ε₂) ψ₀^2 / (ψ₀^2 + C^2)` of a run `z` of slow time, read
at real time `t`. -/
@[expose] def aOf (ψ₀ σ tIn : ℝ) (d : Dressing) (z : ℝ → St) (t : ℝ) : ℝ :=
  (1 + d.ε₂ (slowOf ψ₀ σ tIn t)) * (ψ₀ ^ 2 / feedDen ψ₀ (z (slowOf ψ₀ σ tIn t)).C)

/-- The dressed torque coefficient `(1 + ε₃) τ(p, C)` of a run `z` under the control `pf`, read at
real time `t`. -/
@[expose] def bOf (ψ₀ σ tIn : ℝ) (d : Dressing) (pf : ℝ → ℝ) (z : ℝ → St) (t : ℝ) : ℝ :=
  (1 + d.ε₃ (slowOf ψ₀ σ tIn t)) * torque ψ₀ (pf (slowOf ψ₀ σ tIn t)) (z (slowOf ψ₀ σ tIn t)).C

/-- The growth factor `Θ / Θ(0)` of the child's temperature amplitude along a run `z`, read at real
time `t`. -/
@[expose]
def growthOf (ψ₀ σ tIn : ℝ) (z : ℝ → St) (t : ℝ) : ℝ := (z (slowOf ψ₀ σ tIn t)).Θ / (z 0).Θ

/-- The scaled vorticity `V / (ψ₀ Θ(0))` of the child along a run `z`, read at real time `t`. -/
@[expose]
def whatOf (ψ₀ σ tIn : ℝ) (z : ℝ → St) (t : ℝ) : ℝ := (z (slowOf ψ₀ σ tIn t)).V / (ψ₀ * (z 0).Θ)

/-- For `ψ₀ σ > 0`, `timeOf` and `slowOf` are inverse increasing maps: they invert each other,
preserve the strict and the weak order in both directions, and `t ≥ tIn` exactly when the slow time
of `t` is nonnegative. -/
theorem hab_h1_signs_time_aux (ψ₀ σ tIn : ℝ) (h : 0 < ψ₀ * σ) :
    (∀ s, slowOf ψ₀ σ tIn (timeOf ψ₀ σ tIn s) = s) ∧
      (∀ t s, t ≤ timeOf ψ₀ σ tIn s ↔ slowOf ψ₀ σ tIn t ≤ s) ∧
      (∀ t s, timeOf ψ₀ σ tIn s ≤ t ↔ s ≤ slowOf ψ₀ σ tIn t) ∧
      (∀ t s, t < timeOf ψ₀ σ tIn s ↔ slowOf ψ₀ σ tIn t < s) ∧
      (∀ t, tIn ≤ t ↔ 0 ≤ slowOf ψ₀ σ tIn t) ∧
      (∀ t, timeOf ψ₀ σ tIn (slowOf ψ₀ σ tIn t) = t) := by
  have hψ : ψ₀ ≠ 0 := fun h0 ↦ by simp [h0] at h
  have hσ : σ ≠ 0 := fun h0 ↦ by simp [h0] at h
  refine ⟨fun s ↦ ?_, fun t s ↦ ?_, fun t s ↦ ?_, fun t s ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · unfold slowOf timeOf; field_simp; ring
  · unfold slowOf timeOf
    rw [← sub_le_iff_le_add', le_div_iff₀ h]; constructor <;> intro h' <;> linarith
  · unfold slowOf timeOf
    rw [← le_sub_iff_add_le', div_le_iff₀ h]; constructor <;> intro h' <;> linarith
  · unfold slowOf timeOf
    rw [← sub_lt_iff_lt_add', lt_div_iff₀ h]; constructor <;> intro h' <;> linarith
  · unfold slowOf
    constructor
    · intro ht; exact mul_nonneg h.le (by linarith)
    · intro ht
      by_contra hlt
      rw [not_le] at hlt
      have : ψ₀ * σ * (t - tIn) < 0 := mul_neg_of_pos_of_neg h (by linarith)
      linarith
  · unfold slowOf timeOf; field_simp; ring

/-- Where `cos(ψ₀ p) ≠ 0` the torque factors as `cos(ψ₀ p) (1 - β)` with `β` the over-tilt, which
gives the sign of the torque coefficient `bOf` from the side of `β` relative to one. -/
theorem hab_h1_signs_torque_aux (ψ₀ p C : ℝ) (hψ₀ : ψ₀ ≠ 0) (hc : Real.cos (ψ₀ * p) ≠ 0) :
    torque ψ₀ p C = Real.cos (ψ₀ * p) * (1 - overTilt ψ₀ p C) := by
  unfold torque overTilt
  rw [Real.tan_eq_sin_div_cos]
  field_simp

/-- Riccati equation of a dressed run. If `z` solves the dressed reduced system on `[0, S]` with
`Θ > 0`, then on `(0, S)` the ratio `r = V / Θ` has derivative
`(1 + ε₃) τ - r^2 / ((ψ₀^2 + C^2) / (1 + ε₂))`. -/
theorem dressed_riccati (ψ₀ : ℝ) (d : Dressing) (pf : ℝ → ℝ) (z : ℝ → St) (S : ℝ)
    (hz : SolvesDressedRs ψ₀ d pf z 0 S) (hΘ : ∀ s ∈ Icc 0 S, 0 < (z s).Θ) :
    ∀ s ∈ Ioo 0 S, HasDerivAt (fun u ↦ (z u).V / (z u).Θ)
      ((1 + d.ε₃ s) * torque ψ₀ (pf s) (z s).C
        - ((z s).V / (z s).Θ) ^ 2 / (feedDen ψ₀ (z s).C / (1 + d.ε₂ s))) s := by
  intro s hs
  have hΘs := hΘ s (Ioo_subset_Icc_self hs)
  have hV : HasDerivAt (fun u ↦ z u 3) ((1 + d.ε₃ s) * (torque ψ₀ (pf s) (z s).C * (z s).Θ)) s := by
    have := hasDerivAt_pi.1 (hz.2 s hs) 3
    simpa [dressedRsField] using this
  have hT : HasDerivAt (fun u ↦ z u 2) ((1 + d.ε₂ s) * ((z s).V / feedDen ψ₀ (z s).C)) s := by
    have := hasDerivAt_pi.1 (hz.2 s hs) 2
    simpa [dressedRsField] using this
  have hq := hV.fun_div hT (show z s 2 ≠ 0 from hΘs.ne')
  change HasDerivAt (fun u ↦ z u 3 / z u 2) _ s
  refine hq.congr_deriv ?_
  have hΘ' : (z s) 2 ≠ 0 := hΘs.ne'
  rcases eq_or_ne (1 + d.ε₂ s) 0 with h2 | _
  · rw [h2]
    simp only [St.Θ, St.V] at *
    field_simp
  · simp only [St.Θ, St.V] at *
    field_simp

end BoussinesqBlowup.ReducedSystem
