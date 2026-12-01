/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.OverTiltCert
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
# Derivatives and formulas for the control

The dressed W5 argument uses the smooth edges and their first two derivatives, the partial
derivatives of the hump and blend, and `otG1`, the derivative of the blend divided by the clock.
`control_eventuallyEq` identifies the manoeuvre control with its window formula near a point.
The formula definitions at the end are the shared pieces used by `W5RowP`.
-/

public section

noncomputable section
open Real Set Filter Topology

namespace BoussinesqBlowup.Num
open ReducedSystem

/-- The derivative of the left edge `otH1`. -/
@[expose] def otH1d (u : ℝ) : ℝ := deriv flatStep (u / u0) / u0
/-- The second derivative of the left edge `otH1`. -/
@[expose] def otH1dd (u : ℝ) : ℝ := iteratedDeriv 2 flatStep (u / u0) / u0 ^ 2
/-- The derivative of the right edge `otH2` in `u`. -/
@[expose] def otH2d (D u : ℝ) : ℝ := deriv flatStep ((u - D + u0) / u0) / u0
/-- The second derivative of the right edge `otH2` in `u`. -/
@[expose] def otH2dd (D u : ℝ) : ℝ := iteratedDeriv 2 flatStep ((u - D + u0) / u0) / u0 ^ 2

/-- The hump term `σ u (1 - u/D)² (1 - H2)`. -/
@[expose] def otHump (σv D u H2 : ℝ) : ℝ := σv * u * (1 - u / D) ^ 2 * (1 - H2)
/-- The derivative of the hump term in `u`. -/
@[expose] def otHumpU (σv D u H2 H2d : ℝ) : ℝ :=
  σv * ((1 - u / D) ^ 2 - 2 * (u / D) * (1 - u / D)) * (1 - H2) - σv * u * (1 - u / D) ^ 2 * H2d
/-- The second derivative of the hump term in `u`. -/
@[expose] def otHumpUU (σv D u H2 H2d H2dd : ℝ) : ℝ :=
  σv * ((6 * (u / D) - 4) / D) * (1 - H2) -
    2 * σv * ((1 - u / D) ^ 2 - 2 * (u / D) * (1 - u / D)) * H2d
    - σv * u * (1 - u / D) ^ 2 * H2dd

/-- The partial derivative of `β` in `u` at fixed `C`. -/
@[expose] def otBetaU (T σv D u C H1 H1d H2 H2d : ℝ) : ℝ :=
  -(C * T * H1d) + otHumpU σv D u H2 H2d * H1 + (1 + otHump σv D u H2) * H1d
/-- The second partial derivative of `β` in `u` at fixed `C`. -/
@[expose] def otBetaUU (T σv D u C H1 H1d H1dd H2 H2d H2dd : ℝ) : ℝ :=
  -(C * T * H1dd) + otHumpUU σv D u H2 H2d H2dd * H1 + 2 * otHumpU σv D u H2 H2d * H1d +
    (1 + otHump σv D u H2) * H1dd
/-- The partial derivative of `β` in `C`, `T (1 - H1)`. -/
@[expose] def otBetaC (T H1 : ℝ) : ℝ := T * (1 - H1)
/-- The mixed partial derivative of `β`, `-T H1'`. -/
@[expose] def otBetaUC (T H1d : ℝ) : ℝ := -(T * H1d)

/-- The time derivative of `β / C` along a trajectory with `C' = Φ`. -/
@[expose] def otG1 (T σv D u C Φ H1 H1d H2 H2d : ℝ) : ℝ :=
  (otBetaU T σv D u C H1 H1d H2 H2d + otBetaC T H1 * Φ) / C - otBeta T σv D u C H1 H2 * Φ / C ^ 2
/-- The edges and their first derivatives have derivatives `otH1d`, `otH2d`, `otH1dd`, `otH2dd`. -/
theorem otHd_hasDerivAt (D u : ℝ) :
    HasDerivAt otH1 (otH1d u) u ∧ HasDerivAt (otH2 D) (otH2d D u) u ∧
    HasDerivAt otH1d (otH1dd u) u ∧ HasDerivAt (otH2d D) (otH2dd D u) u := by
  have hH2 : ∀ x, HasDerivAt (deriv flatStep) (iteratedDeriv 2 flatStep x) x := by
    intro x
    have hd : Differentiable ℝ (iteratedDeriv 1 flatStep) :=
      flatStep_contDiff.differentiable_iteratedDeriv 1 (by exact_mod_cast ENat.natCast_lt_top 1)
    have h := (hd x).hasDerivAt
    rw [← iteratedDeriv_succ] at h
    rw [iteratedDeriv_one] at h
    exact h
  have hsh1 : HasDerivAt (fun v : ℝ ↦ v / u0) (1 / u0) u := (hasDerivAt_id u).div_const u0
  have hsh2 : HasDerivAt (fun v : ℝ ↦ (v - D + u0) / u0) (1 / u0) u :=
    (((hasDerivAt_id u).sub_const D).add_const u0).div_const u0
  refine ⟨(otH_hasDerivAt D u).1, (otH_hasDerivAt D u).2.1, ?_, ?_⟩
  · have h := ((hH2 (u / u0)).comp u hsh1).div_const u0
    have h' : HasDerivAt otH1d (iteratedDeriv 2 flatStep (u / u0) * (1 / u0) / u0) u := h
    refine h'.congr_deriv ?_
    unfold otH1dd
    ring
  · have h := ((hH2 ((u - D + u0) / u0)).comp u hsh2).div_const u0
    have h' : HasDerivAt (otH2d D)
        (iteratedDeriv 2 flatStep ((u - D + u0) / u0) * (1 / u0) / u0) u := h
    refine h'.congr_deriv ?_
    unfold otH2dd
    ring

/-- The time derivative of `β` along a trajectory with `C' = Φ`. -/
theorem otBeta_hasDerivAt_along (T σv D sv : ℝ) {C : ℝ → ℝ} {Φs s : ℝ} (hC : HasDerivAt C Φs s) :
    HasDerivAt (fun t ↦ otBeta T σv D (t - sv) (C t) (otH1 (t - sv)) (otH2 D (t - sv)))
      (otBetaU T σv D (s - sv) (C s) (otH1 (s - sv)) (otH1d (s - sv)) (otH2 D (s - sv))
        (otH2d D (s - sv))
        + otBetaC T (otH1 (s - sv)) * Φs) s := by
  have hsh : HasDerivAt (fun t : ℝ ↦ t - sv) 1 s := (hasDerivAt_id s).sub_const sv
  have hH1 := (otHd_hasDerivAt D (s - sv)).1.comp s hsh
  have hH2 := (otHd_hasDerivAt D (s - sv)).2.1.comp s hsh
  have h1 := (hC.mul_const T).mul (hH1.const_sub 1)
  have hq := (hsh.const_mul σv).mul (((hsh.div_const D).const_sub 1).pow 2)
  have hh := hq.mul (hH2.const_sub 1)
  have h2 := (hh.const_add 1).mul hH1
  have h := h1.add h2
  have h' : HasDerivAt (fun t ↦
      otBeta T σv D (t - sv) (C t) (otH1 (t - sv)) (otH2 D (t - sv))) _ s := h
  refine h'.congr_deriv ?_
  simp only [Function.comp_apply, Pi.pow_apply, Pi.mul_apply]
  unfold otBetaU otBetaC otHump otHumpU
  norm_num
  ring

/-- The time derivative of `β'` along a trajectory with `C' = Φ` and `Φ' = Φd`. -/
theorem otBetaDot_hasDerivAt_along (T σv D sv : ℝ) {C Φ : ℝ → ℝ} {Φd s : ℝ}
    (hC : HasDerivAt C (Φ s) s)
    (hΦ : HasDerivAt Φ Φd s) :
    HasDerivAt (fun t ↦ otBetaU T σv D (t - sv) (C t) (otH1 (t - sv)) (otH1d (t - sv))
      (otH2 D (t - sv)) (otH2d D (t - sv))
        + otBetaC T (otH1 (t - sv)) * Φ t)
      (otBetaUU T σv D (s - sv) (C s) (otH1 (s - sv)) (otH1d (s - sv)) (otH1dd (s - sv))
          (otH2 D (s - sv)) (otH2d D (s - sv)) (otH2dd D (s - sv))
        + 2 * otBetaUC T (otH1d (s - sv)) * Φ s + otBetaC T (otH1 (s - sv)) * Φd) s := by
  have hsh : HasDerivAt (fun t : ℝ ↦ t - sv) 1 s := (hasDerivAt_id s).sub_const sv
  obtain ⟨hd1, hd2, hdd1, hdd2⟩ := otHd_hasDerivAt D (s - sv)
  have hH1 := hd1.comp s hsh
  have hH2 := hd2.comp s hsh
  have hH1d := hdd1.comp s hsh
  have hH2d := hdd2.comp s hsh
  have hbr := (((hsh.div_const D).const_sub 1).pow 2).sub
      (((hsh.div_const D).const_mul 2).mul ((hsh.div_const D).const_sub 1))
  have hq := (hsh.const_mul σv).mul (((hsh.div_const D).const_sub 1).pow 2)
  have hhump := hq.mul (hH2.const_sub 1)
  have hhumpU := ((hbr.const_mul σv).mul (hH2.const_sub 1)).sub (hq.mul hH2d)
  have ha := ((hC.mul_const T).mul hH1d).neg
  have hb := hhumpU.mul hH1
  have hc := (hhump.const_add 1).mul hH1d
  have hβU := (ha.add hb).add hc
  have hβCΦ := (hH1.const_sub 1).const_mul T |>.mul hΦ
  have h := hβU.add hβCΦ
  have h' : HasDerivAt (fun t ↦
      otBetaU T σv D (t - sv) (C t) (otH1 (t - sv)) (otH1d (t - sv)) (otH2 D (t - sv))
      (otH2d D (t - sv)) + otBetaC T (otH1 (t - sv)) * Φ t) _ s := h
  refine h'.congr_deriv ?_
  simp only [Function.comp_apply, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
  unfold otBetaUU otBetaUC otBetaC otHump otHumpU otHumpUU
  norm_num
  ring

/-- The control of a manoeuvre, dressed or not, is locally the smooth step before the crossing and
locally the over-tilt control inside the window. -/
theorem control_eventuallyEq {ψ₀ c₀ Θ₀ w : ℝ} {d : Dressing} (M : FlatManoeuvre ψ₀ c₀ Θ₀ w d) :
    (∀ s, s < M.R.sv → M.control =ᶠ[𝓝 s] flatStep) ∧
    (∀ s ∈ Ioo M.R.sv (M.R.sv + M.D),
      M.control =ᶠ[𝓝 s] fun t ↦ flatOverTiltControl ψ₀ M.σv M.D (t - M.R.sv) (M.y t).C) := by
  constructor
  · intro s hs
    filter_upwards [Iio_mem_nhds hs] with t ht
    have ht' : t ≤ M.R.sv := (mem_Iio.mp ht).le
    simp only [FlatManoeuvre.control, flatRealizedControl, ite_eq_left ht', flatControl]
  · intro s hs
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    have h1 : ¬ t ≤ M.R.sv := not_le.mpr ht.1
    have h2 : t ≤ M.R.sv + M.D := ht.2.le
    simp only [FlatManoeuvre.control, flatRealizedControl, FlatManoeuvre.traj,
        ite_eq_right h1, ite_eq_left h2]

/-- The bracket `(1 - u/D)² - 2 (u/D)(1 - u/D)` as a formula. -/
@[expose] def w5BrE : Expr :=
  Expr.sub (Expr.sqr (Expr.sub (Expr.const 1) (Expr.div (Expr.var 7) (Expr.var 6))))
    (Expr.mul (Expr.mul (Expr.const 2) (Expr.div (Expr.var 7) (Expr.var 6)))
      (Expr.sub (Expr.const 1) (Expr.div (Expr.var 7) (Expr.var 6))))
/-- `otBetaC` as a formula. -/
@[expose] def w5BetaCE : Expr := Expr.mul (Expr.var 4) (Expr.sub (Expr.const 1) (Expr.var 8))
/-- `Φ' = β / √(C² + e β²)` as a formula. -/
@[expose] def w5PhiDotE : Expr := Expr.div otBetaE otDenE
/-- `g = β / C` as a formula. -/
@[expose] def w5GE : Expr := Expr.div otBetaE (Expr.var 0)
end BoussinesqBlowup.Num
