/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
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
# The windows of Lemma S

We define the closed intervals `Window` with their membership tests, the integral `I0` that bounds
the growth of a stage from below, and `LemmaSWindows`, the twenty-two letters in which Lemma S says
where each stage lands: the windows `zetaLo` and `zetaHi` of the covector lengths, `Glo` and `Ghi`
of the growth of a stage, `vbar` of the kick strength, and constants for the vorticities, the
angles, the stage lengths and the integrals of the layer coefficients.

The derived constants `cSig` and `CSig` are the edges of the clock law
`c_Σ N_j ^ β ≤ σ_j² ≤ C_Σ N_j ^ β` of the gradient scales, and `CK` bounds the flow maps. The range
`LemmaSWindows.Valid` lists the twenty-two inequalities the proof asks of the letters.
-/

public section

noncomputable section
open Real Set MeasureTheory

namespace AffineCore

/-- The integral `I₀ = ∫₀¹ dτ / ((1 + τ²/2)² (1 + τ))`. From stage `2` on, Lemma S bounds the growth
`log (|Θ_m(t_b)| / |Θ_m(t_a)|)` of a stage below by `1 + I₀ - ε`. -/
@[expose] def I0 : ℝ := ∫ τ in (0 : ℝ)..1, ((1 + τ ^ 2 / 2) ^ 2)⁻¹ * (1 + τ)⁻¹

/-- A closed interval `[lo, hi]` of reals. -/
structure Window where

  /-- The lower edge. -/
  lo : ℝ

  /-- The upper edge. -/
  hi : ℝ

namespace Window

/-- `x` lies in the window. -/
@[expose] def Mem (w : Window) (x : ℝ) : Prop := w.lo ≤ x ∧ x ≤ w.hi

/-- `x` lies in the window scaled by `s`, that is `lo s ≤ x ≤ hi s`. -/
@[expose] def MemScaled (w : Window) (s x : ℝ) : Prop := w.lo * s ≤ x ∧ x ≤ w.hi * s

/-- The window `[1 - ε, 1 + ε]` of relative tolerance `ε`. -/
@[expose] def relTol (ε : ℝ) : Window := ⟨1 - ε, 1 + ε⟩

end Window

/-- The twenty-two window letters of Lemma S. Each bounds a quantity of a stage at its landing or
during one of its phases. None carries a value: the range `Valid` lists what the proof asks of
them. -/
structure LemmaSWindows where

  /-- The kick window `v̄`. From stage `2` on, the kick strength is at most `v̄ L_m sin s_m` and the
  growth of the stage at most `1 + v̄ + ε` in logarithm. -/
  vbar : ℝ

  /-- The steer constant `c_v`: from stage `2` on, `|Ω_m| ≤ (1 + ε) c_v N_m |Θ_m| / σ_{m-1}` during
  the steer phase. -/
  cv : ℝ

  /-- The lower vorticity window `c_W`: an old layer keeps `Ω_j ≥ c_W σ_j` once the next layer has
  landed. -/
  cW : ℝ

  /-- The upper vorticity window `C_W`: `Ω_j ≤ C_W σ_j` from the landing of layer `j` on. -/
  CW : ℝ

  /-- The bound `Ω_{m-1} ≤ C_{W,all} σ_{m-1}` on the previous layer during the steer phase of stage
  `m`. -/
  CWall : ℝ

  /-- The lower window `ζ_lo ≤ ‖ζ_j‖` on the covector length of every layer. -/
  zetaLo : ℝ

  /-- The upper window `‖ζ_j‖ ≤ ζ_hi` on the covector length of every layer. -/
  zetaHi : ℝ

  /-- A floor for the vertical component `ζ_j 1` of every covector and for the cosine of its
  angle. -/
  zeta2Lo : ℝ

  /-- The lower factor `c_ϑ` of the angle `ϑ_l` between layer `l` and layer `l - 1`: `ϑ_l ≥ c_ϑ s_l`
  from stage `2` on. -/
  cvth : ℝ

  /-- The upper factor `C_ϑ` of the same angle: `ϑ_l ≤ C_ϑ s_l`. -/
  Cvth : ℝ

  /-- The angle constant `C_φ`: `|φ_m| ≤ C_φ ϖ_m` during the steer phase of a stage `m ≥ 2`. -/
  Cphi : ℝ

  /-- The stage length constant `C_S`. A stage `m ≥ 2` lasts at most `C_S / σ_{m-2}`, and `C_S` sets
  the time horizon of each stage in `Protocol.scheduleOf`. -/
  CS : ℝ

  /-- The lower edge `G_lo ≤ log (|Θ_m(t_b)| / |Θ_m(t_a)|)` of the growth window of a stage. -/
  Glo : ℝ

  /-- The upper edge `G_hi` of the growth window of a stage. -/
  Ghi : ℝ

  /-- The lower edge of the growth window over the steer phase:
  `G_{all,lo} ≤ log (|Θ_m(t)| / |Θ_m(t_a)|)` for `t` in `[t_1, t_b]`. -/
  GallLo : ℝ

  /-- The upper edge `G_{all,hi}` of the growth window over the steer phase. -/
  GallHi : ℝ

  /-- The amplitude floor: `c_A N_j ^ β ≤ N_j ‖ζ_j‖ |Θ_j|` from the target time `t_a` of layer `j`
  on. -/
  cA : ℝ

  /-- The tail constant `C_tl`: the integral of the normalised coefficients `|â_m| + |b̂_m|` of
  layer `m` from `t_a` of stage `m + 1` to the blowup time is at most `C_tl`. -/
  Ctl : ℝ

  /-- The constant `C_st` that bounds the integral of `|â_m| + |b̂_m|` over `[t_a, t_b]` of stage
  `m`. -/
  Cst : ℝ

  /-- The hold constant `C_h` that bounds the integral of `|â_m|` from the landing of stage `m` to
  `t_a` of stage `m + 1`. -/
  Ch : ℝ

  /-- The constant `Ĉ_Ω` of the bound `|Ω_m| ≤ Ĉ_Ω N_m |Θ_m| / σ_{m-1}` over the whole stage `m`. -/
  COmHat : ℝ

  /-- The constant `C_Θ` of the amplitude cap `|Θ_j| ≤ C_Θ N_j ^ (-7/8)`. -/
  CTheta : ℝ

namespace LemmaSWindows

/-- The lower constant `c_Σ = e^{G_lo}` of the clock law `c_Σ N_j ^ β ≤ σ_j²`. -/
@[expose] def cSig (W : LemmaSWindows) : ℝ := Real.exp W.Glo

/-- The upper constant `C_Σ = ζ_hi e^{G_hi}` of the clock law `σ_j² ≤ C_Σ N_j ^ β`. -/
@[expose] def CSig (W : LemmaSWindows) : ℝ := W.zetaHi * Real.exp W.Ghi

/-- The remaining time constant `C_T = 2 C_S`: after stage `j` at most `C_T / σ_{j-1}` is left
before the blowup time. -/
@[expose] def CT (W : LemmaSWindows) : ℝ := 2 * W.CS

/-- The flow map constant `C_K = 2 ζ_hi / ζ_lo²`: from stage `2` on, `‖M_m‖` and `‖M_m⁻¹‖` are at
most `C_K / s_m`. -/
@[expose] def CK (W : LemmaSWindows) : ℝ := 2 * W.zetaHi / W.zetaLo ^ 2

/-- The bound `ρ₊ = log ζ_hi` on the log covector length `ρ = log ‖ζ‖`, so that `ρ ≤ ρ₊` whenever
`‖ζ‖ ≤ ζ_hi`. -/
@[expose] def rhoPlus (W : LemmaSWindows) : ℝ := Real.log W.zetaHi

/-- The bound `ρ₋ = -log ζ_lo`, so that `ρ ≥ -ρ₋` whenever `‖ζ‖ ≥ ζ_lo`. -/
@[expose] def rhoMinus (W : LemmaSWindows) : ℝ := -Real.log W.zetaLo

/-- The range of the window letters, twenty-two clauses. Each makes a window wide enough to hold
what Lemma S proves, for small `ε`. -/
structure Valid (W : LemmaSWindows) : Prop where

  /-- The upper kick coefficient is strictly greater than `3/2`. -/
  vbar_gt : 3 / 2 < W.vbar

  /-- The lower older-vorticity coefficient is positive. -/
  cW_pos : 0 < W.cW

  /-- `c_W < 1/3`, below the factor `1/3 - ε` of the lower bound on the old vorticities. -/
  cW_lt : W.cW < 1 / 3

  /-- `1 + v̄ < C_W`, above the factor `1 + v̄ + 2ε` of the upper bound on the old vorticities. -/
  CW_gt : 1 + W.vbar < W.CW

  /-- The covector-length floor is positive. -/
  zetaLo_pos : 0 < W.zetaLo

  /-- `ζ_lo < 1`, below the lower bound `1 - ε` on the covector lengths. -/
  zetaLo_lt_one : W.zetaLo < 1

  /-- `ζ_hi > 3/2`, above the upper bound `3/2 + ε` on the covector lengths. -/
  zetaHi_gt : 3 / 2 < W.zetaHi

  /-- The vertical-component floor is positive. -/
  zeta2Lo_pos : 0 < W.zeta2Lo

  /-- The vertical-component floor is strictly below the covector-length floor. -/
  zeta2Lo_lt_zetaLo : W.zeta2Lo < W.zetaLo

  /-- The vertical-component floor is strictly below `15/16`. -/
  zeta2Lo_lt : W.zeta2Lo < 15 / 16

  /-- The lower relative-tilt coefficient is positive. -/
  cvth_pos : 0 < W.cvth

  /-- `c_ϑ < 2/3`, below the factor `2/3 - ε` of the lower bound on the angles between layers. -/
  cvth_lt : W.cvth < 2 / 3

  /-- `C_ϑ > 1`, above the factor `1 + ε` of the upper bound on the angles between layers. -/
  Cvth_gt : 1 < W.Cvth

  /-- The stage-duration coefficient is strictly greater than one. -/
  CS_gt : 1 < W.CS

  /-- `G_lo < 1 + I₀`, below the lower bound `1 + I₀ - ε` on the growth of a stage after the
  first. -/
  Glo_lt : W.Glo < 1 + I0

  /-- `G_hi > 1 + v̄`, above the upper bound `1 + v̄ + ε` on the growth of a stage after the
  first. -/
  Ghi_gt : 1 + W.vbar < W.Ghi

  /-- The all-stage lower growth coefficient is strictly below one. -/
  GallLo_lt : W.GallLo < 1

  /-- The all-stage growth ceiling contains the later-stage ceiling `Ghi`. -/
  GallHi_ge : W.Ghi ≤ W.GallHi

  /-- The normalized gradient-amplitude floor is positive. -/
  cA_pos : 0 < W.cA

  /-- `c_A < 1`, below the factor `1 - ε` of the amplitude floor `(1 - ε) N_j ^ β`. -/
  cA_lt_one : W.cA < 1

  /-- The tail coefficient-integral allowance is positive. -/
  Ctl_pos : 0 < W.Ctl

  /-- `C_Θ > (1 + Ĉ_Ω) e^{G_hi}`. For `Ĉ_Ω ≥ 0` and small `ε` the amplitude cap
  `C_Θ N_j ^ (-7/8)` then lies above the bound `e^{G_hi + ε} N_j ^ (-7/8)` on `|Θ_j|`. -/
  CTheta_gt : (1 + W.COmHat) * Real.exp W.Ghi < W.CTheta

end LemmaSWindows

end AffineCore
