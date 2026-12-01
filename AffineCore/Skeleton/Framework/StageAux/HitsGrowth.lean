/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Along

import AffineCore.Skeleton.Framework.StageAux.HitsSigns
import AffineCore.Framework.ODE.Comparison
public import AffineCore.Skeleton.Framework.StageAux.BoxesGrowth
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
# The hit of the target from a rate floor

`hits_of_rate_window`: if the logarithmic growth rate of the amplitude of the new layer stays at
least `lo` along the growth flow, the amplitude reaches the target by `tin + τ` once `lo τ` covers
the log gap, and it increases strictly. The amplitudes keep their signs along the growth
(`top_amplitudes_neg_along_growth`). `SlopeReadings` packages the coefficient and slope readings
that the slope comparisons use.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace HitsGrowth

/-- Along the growth flow with the rate of `log Pamp` at least `lo`, the growth amplitude reaches
the target by `tin + τ` and is strictly increasing on `[tin, thor]`. -/
theorem hits_of_rate_window (pr : SteerProfiles) (th : StageField.Thresholds) {m : ℕ}
    (S : Protocol.StageSetup m) (τ lo : ℝ)
    (hx : ODE.SolvesOn (StageField.growthField pr S.P) (S.U th) S.tin S.thor
      (S.virtualGrowth pr th))
    (hP : ∀ t ∈ Icc S.tin S.thor, 0 < S.growthAmp pr th t)
    (hwin : ∀ t ∈ Ioo S.tin S.thor,
      0 < Readings.acoef pr.eta S.P t (S.virtualGrowth pr th t) (Fin.last m) ∧
        0 < Readings.slope (S.virtualGrowth pr th t) (Fin.last m) ∧
        lo ≤ Readings.acoef pr.eta S.P t (S.virtualGrowth pr th t) (Fin.last m) *
          Readings.slope (S.virtualGrowth pr th t) (Fin.last m))
    (hstart : S.growthAmp pr th S.tin < S.inp.target)
    (hτ : 0 ≤ τ) (hfit : S.tin + τ ≤ S.thor)
    (htarget : S.inp.target ≤ S.growthAmp pr th S.tin * Real.exp (lo * τ)) :
    S.growthAmp pr th S.tin < S.inp.target ∧
      S.inp.target ≤ S.growthAmp pr th (S.tin + τ) ∧
      StrictMonoOn (S.growthAmp pr th) (Icc S.tin S.thor) :=
  ⟨hstart,
    target_le_growthAmp pr th S hx hP (fun t ht ↦ (hwin t ht).2.2) hτ hfit htarget,
    strictMonoOn_growthAmp_of_slope_pos pr th S hx (fun t ht ↦ hP t (Ioo_subset_Icc_self ht))
      (fun t ht ↦ (hwin t ht).1) (fun t ht ↦ (hwin t ht).2.1)⟩

/-- If `log (target / start) ≤ lo τ`, then `target ≤ start e^{lo τ}`. -/
theorem target_le_start_mul_exp {start target lo τ : ℝ} (hstart : 0 < start) (htarget : 0 < target)
    (hfit : Real.log (target / start) ≤ lo * τ) : target ≤ start * Real.exp (lo * τ) := by
  have h := Real.exp_le_exp.2 hfit
  rw [Real.exp_log (div_pos htarget hstart)] at h
  rwa [div_le_iff₀' hstart] at h

/-- Along the growth flow with the slope positive, the new layer has `Θ < 0`, `Ω < 0`, positive
amplitude and positive slope. -/
theorem top_amplitudes_neg_along_growth (pr : SteerProfiles) (th : StageField.Thresholds) {m : ℕ}
    (S : Protocol.StageSetup m) {c : ℝ}
    (hx : ODE.SolvesOn (StageField.growthField pr S.P) (S.U th) S.tin c (S.virtualGrowth pr th))
    (hac : ∀ t ∈ Ioo S.tin c, 0 <
      Readings.acoef pr.eta S.P t (S.virtualGrowth pr th t) (Fin.last m))
    (hbc : ∀ t ∈ Ioo S.tin c, 0 ≤ Readings.bcoef S.P (S.virtualGrowth pr th t) (Fin.last m))
    (hΘ0 : (S.virtualGrowth pr th S.tin).Theta (Fin.last m) < 0)
    (hΩ0 : (S.virtualGrowth pr th S.tin).Omega (Fin.last m) < 0) :
    ∀ t ∈ Icc S.tin c, (S.virtualGrowth pr th t).Theta (Fin.last m) < 0 ∧
      (S.virtualGrowth pr th t).Omega (Fin.last m) < 0 ∧
      0 < S.growthAmp pr th t ∧ 0 < Readings.slope (S.virtualGrowth pr th t) (Fin.last m) := by
  have h := ODE.quadrant_invariant_neg
    (Θ := fun t ↦ (S.virtualGrowth pr th t).Theta (Fin.last m))
    (Ω := fun t ↦ (S.virtualGrowth pr th t).Omega (Fin.last m))
    (ac := fun t ↦ Readings.acoef pr.eta S.P t (S.virtualGrowth pr th t) (Fin.last m))
    (bc := fun t ↦ Readings.bcoef S.P (S.virtualGrowth pr th t) (Fin.last m))
    ((StageState.continuous_Theta _).comp_continuousOn hx.cont)
    ((StageState.continuous_Omega _).comp_continuousOn hx.cont)
    (fun t ht ↦ Along.hasDerivAt_Theta hx ht (Fin.last m))
    (fun t ht ↦ Along.hasDerivAt_Omega hx ht (Fin.last m)) hac hbc hΘ0 hΩ0
  intro t ht
  obtain ⟨ hΘ, hΩ ⟩ := h t ht
  refine ⟨hΘ, hΩ, ?_, ?_⟩
  · change 0 < Readings.Pamp (S.virtualGrowth pr th t) (Fin.last m)
    unfold Readings.Pamp
    linarith
  · unfold Readings.slope
    exact div_pos_of_neg_of_neg hΩ hΘ

/-- Readings along a run `x` on `(a, b)`: `acoef` between `aLo` and `aHi`, `u*` continuous and
between `usLo` and `usHi`, with logarithmic derivative `ell` bounded by `μ a u*`. -/
structure SlopeReadings (eta : ℝ → ℝ) {n : ℕ} (P : Planting n) (x : ℝ → StageState n) (i : Fin n)
    (a b μ aLo aHi usLo usHi : ℝ) (ell : ℝ → ℝ) : Prop where
  /-- The growth coefficient stays above its lower edge on the open interval. -/
  acoef_lo : ∀ t ∈ Ioo a b, aLo ≤ Readings.acoef eta P t (x t) i
  /-- The growth coefficient stays below its upper edge on the open interval. -/
  acoef_hi : ∀ t ∈ Ioo a b, Readings.acoef eta P t (x t) i ≤ aHi
  /-- The growing-mode slope is continuous on the closed growth interval. -/
  ustar_cont : ContinuousOn (fun t ↦ Readings.ustar eta P t (x t) i) (Icc a b)
  /-- The growing-mode slope stays above its lower edge, including both endpoints. -/
  ustar_lo : ∀ t ∈ Icc a b, usLo ≤ Readings.ustar eta P t (x t) i
  /-- The growing-mode slope stays below its upper edge, including both endpoints. -/
  ustar_hi : ∀ t ∈ Icc a b, Readings.ustar eta P t (x t) i ≤ usHi
  /-- The growing-mode slope satisfies `u*′ = u* · ell` in the interior. -/
  ustar_deriv : ∀ t ∈ Ioo a b,
    HasDerivAt (fun s ↦ Readings.ustar eta P s (x s) i) (Readings.ustar eta P t (x t) i * ell t) t
  /-- The rate `ell` is bounded in absolute value by `μ` times coefficient times slope. -/
  ell_le : ∀ t ∈ Ioo a b, |ell t| ≤
    μ * (Readings.acoef eta P t (x t) i * Readings.ustar eta P t (x t) i)

/-- A nonnegative tilt gives `bcoef ≥ 0`. -/
theorem bcoef_nonneg_of_tiltChart_nonneg {m : ℕ} (P : Planting m) (x : StageState m) (i : Fin m)
    (hN : 0 ≤ P.Nlay i) (h : 0 ≤ BoxesGrowth.tiltChart P x i) : 0 ≤ Readings.bcoef P x i := by
  unfold BoxesGrowth.tiltChart at h
  have he : 0 ≤ (Readings.ehat P x i) 0 := Real.arcsin_nonneg.1 h
  unfold Readings.ehat Mat2.unitVec at he
  rw [PiLp.smul_apply, smul_eq_mul] at he
  unfold Readings.bcoef
  apply mul_nonneg hN
  rcases eq_or_lt_of_le (norm_nonneg (Readings.zeta P x i)) with h0 | hpos
  · have hz : Readings.zeta P x i = 0 := norm_eq_zero.1 h0.symm
    rw [hz]
    simp
  · have h1 : 0 < 1 / ‖Readings.zeta P x i‖ := by positivity
    exact (mul_nonneg_iff_of_pos_left h1).1 he

/-- The tilt of the new layer is nonnegative when its relative tilt is at least `vLo s` and the
previous tilt at least `-pA ϖ ≥ -vLo s`. -/
private theorem tiltChart_top_nonneg {n : ℕ} (P : Planting (n + 1)) (x : StageState (n + 1))
    (hn : 1 ≤ n) {vLo pA s varpi : ℝ} (hvth : vLo * s ≤ BoxesGrowth.relTilt P x (Fin.last n))
    (hprev : -(pA * varpi) ≤ BoxesGrowth.tiltChart P x (BoxesGrowth.prevIdx n))
    (hletters : pA * varpi ≤ vLo * s) : 0 ≤ BoxesGrowth.tiltChart P x (Fin.last n) := by
  unfold BoxesGrowth.relTilt at hvth
  rw [dite_eq_right (show ¬ (Fin.last n).val = 0 by simp; omega)] at hvth
  have hidx : (⟨(Fin.last n).val - 1, by simp⟩ : Fin (n + 1)) = BoxesGrowth.prevIdx n := by rfl
  rw [hidx] at hvth
  linarith

/-- In the recovered growth bands, `bcoef` of the new layer is nonnegative. -/
theorem bcoef_top_nonneg_of_inRecovered (c : BoxesGrowth.Consts) {n : ℕ} (P : Planting (n + 1))
    (F : BoxesGrowth.Frozen n) (x : StageState (n + 1)) (hn : 1 ≤ n) (hN : 0 ≤ P.Nlay (Fin.last n))
    (hletters : c.phiPrevR * F.varpi ≤ c.vthTopLoR * F.s (Fin.last n))
    (hx : (BoxesGrowth.growthBoxes c P F).InRecovered x) : 0 ≤ Readings.bcoef P x (Fin.last n) := by
  rw [BoxesGrowth.inRecovered_iff] at hx
  obtain ⟨ -, hprev, -, hvth, - ⟩ := hx
  exact bcoef_nonneg_of_tiltChart_nonneg P x (Fin.last n) hN
    (tiltChart_top_nonneg P x hn hvth.1 hprev.1 hletters)

end HitsGrowth
end StageAux
end Skeleton
end AffineCore
