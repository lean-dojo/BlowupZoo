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
import Mathlib.Algebra.Order.Ring.Star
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
# The factored over-tilt field

The form of the window field that the OT3H and QH certificates check. Dividing numerator and
denominator by `C` gives `Φ' = G W` and `r' = -(β - 1) W - r² / (e + C²)` with
`G = T (1 - H1) + (1 + hump) H1 / C` and `W = 1 / √(1 + e G²)`, which interval arithmetic encloses
more tightly. `ot_factored_eq` proves the two forms equal for `C > 0`, and `overTilt_solves3F` says
that every undressed over-tilt trajectory solves `otField3F` while `Θ` stays positive.
-/

public section

noncomputable section
open Real Set

namespace BoussinesqBlowup.Num
open ReducedSystem

/-- The factored over-tilt `G = T (1 - H1) + (1 + hump) H1 / C` as a formula. -/
@[expose] def otGE : Expr :=
  Expr.add (Expr.mul (Expr.var 4) (Expr.sub (Expr.const 1) (Expr.var 8)))
    (Expr.mul (Expr.div (Expr.add (Expr.const 1) otBtE) (Expr.var 0)) (Expr.var 8))

/-- The factor `W = 1 / √(1 + e G²)` as a formula. -/
@[expose] def otWE : Expr :=
  Expr.div (Expr.const 1) (Expr.sqrt
    (Expr.add (Expr.const 1) (Expr.mul (Expr.var 3) (Expr.sqr otGE))))

/-- The factored window field: `C' = Φ`, `Φ' = G W` and `r' = -(β - 1) W - r² / (e + C²)`. -/
@[expose] def otRhs3F : Fin 3 → Expr := fun i ↦
  [Expr.var 1,
   Expr.mul otGE otWE,
   Expr.sub (Expr.neg (Expr.mul (Expr.add
        (Expr.mul (Expr.sub (Expr.mul (Expr.var 0) (Expr.var 4)) (Expr.const 1))
          (Expr.sub (Expr.const 1) (Expr.var 8)))
        (Expr.mul otBtE (Expr.var 8))) otWE))
     (Expr.div (Expr.sqr (Expr.var 2)) (Expr.add (Expr.var 3) (Expr.sqr (Expr.var 0))))].getD
       i.val (Expr.const 0)

/-- The factored window field as `FieldData`: three unknowns, four parameters, three auxiliaries. -/
abbrev otField3F (tab : List HCell) : FieldData := ⟨3, 4, 3, otRhs3F, otAux tab⟩

/-- The real meaning of `otField3F`, with parameter condition `0 < e ≤ 1/10000` and `D > 0`. -/
@[expose] def otSem3F (tab : List HCell) (hs : TableSound tab) : FieldSem (otField3F tab) where
  pOK p := 0 < p 0 ∧ p 0 ≤ 1 / 10000 ∧ 0 < p 3
  auxR u p k := otAuxR u (p 3) k.val
  auxR' u p k := otAuxR' u (p 3) k.val
  aux_hasDeriv p _ k u := otAuxR_hasDerivAt (p 3) k.val u
  aux_sound p P _ hP U arr harr u hu k :=
    otAux_sound tab hs (p 3) P (hP 3) U arr harr u hu k.val k.isLt

/-- For `C > 0` the window equations `otPhiDot` and `otRDot` equal their factored forms. -/
theorem ot_factored_eq (e T σv D u C r H1 H2 : ℝ) (hC : 0 < C) :
    otPhiDot e T σv D u C H1 H2 =
      (T * (1 - H1) + (1 + σv * u * (1 - u / D) ^ 2 * (1 - H2)) / C * H1) *
        (1 /
          Real.sqrt (1 + e * (T * (1 - H1) +
            (1 + σv * u * (1 - u / D) ^ 2 * (1 - H2)) / C * H1) ^ 2)) ∧
    otRDot e T σv D u C r H1 H2 =
      -(((C * T - 1) * (1 - H1) + σv * u * (1 - u / D) ^ 2 * (1 - H2) * H1) *
          (1 /
            Real.sqrt (1 + e * (T * (1 - H1) +
              (1 + σv * u * (1 - u / D) ^ 2 * (1 - H2)) / C * H1) ^ 2)))
        - r ^ 2 / (e + C ^ 2) := by
  set bt := σv * u * (1 - u / D) ^ 2 * (1 - H2) with hbt
  set G := T * (1 - H1) + (1 + bt) / C * H1 with hG
  have hC' : C ≠ 0 := hC.ne'
  have hβ : otBeta T σv D u C H1 H2 = C * G := by
    rw [hG]
    unfold otBeta
    rw [← hbt]
    field_simp
  have hden : otDenNF e C (otBeta T σv D u C H1 H2) = C * Real.sqrt (1 + e * G ^ 2) := by
    unfold otDenNF
    rw [hβ, show C ^ 2 + e * (C * G) ^ 2 = C ^ 2 * (1 + e * G ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC.le]
  have hE : 1 - C * G = -((C * T - 1) * (1 - H1) + bt * H1) := by
    rw [hG]
    field_simp
    ring
  constructor
  · unfold otPhiDot
    rw [hden, hβ, mul_div_mul_left _ _ hC', mul_one_div]
  · unfold otRDot
    rw [hden, hβ]
    congr 1
    rw [mul_div_mul_left _ _ hC', hE, mul_one_div, neg_div]

/-- An undressed over-tilt trajectory, started at the crossing with `C(s_v) T = 1`, solves
`otField3F` in local time on `(0, b - s_v)` with the run's parameters, as long as `Θ` stays
positive. -/
theorem overTilt_solves3F (tab : List HCell) (hs : TableSound tab) {ψ₀ σv D sv Cv b : ℝ}
    {xv : St} {y : ℝ → St}
    (hψ : 0 < ψ₀) (hψ' : ψ₀ ≤ 1 / 100) (hCv0 : 0 < Cv) (hτ : Cv * (tan ψ₀ / ψ₀) = 1) (hσ : 0 ≤ σv)
    (hxC : xv.C = Cv) (hxΦ : 0 ≤ xv.Φ)
    (hy : IsFlatOverTiltTrajectory ψ₀ σv D sv Dressing.trivial xv y)
    (hb : b ∈ Ioc sv (sv + D)) (hpos : ∀ s ∈ Icc sv b, 0 < (y s).Θ) :
    (∀ i, ContinuousOn (yB y sv i) (Icc 0 (b - sv))) ∧
    (∀ i, ∀ u ∈ Ioo 0 (b - sv),
      HasDerivAt (yB y sv i) ((otSem3F tab hs).rhsR i u (fun j ↦ yB y sv j u) (otParams ψ₀ σv D))
        u) := by
  obtain ⟨-, hCc, hΦc, hrc, hCd, hΦd, hrd, hmono, -⟩ :=
    overTilt_components hψ hψ' hCv0 hτ hσ hxC hxΦ hy hb hpos
  have hmap : MapsTo (fun u : ℝ ↦ sv + u) (Icc 0 (b - sv)) (Icc sv b) :=
    fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hmap' : ∀ u ∈ Ioo (0 : ℝ) (b - sv), sv + u ∈ Ioo sv b :=
    fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hcont : ContinuousOn (fun u : ℝ ↦ sv + u) (Icc 0 (b - sv)) :=
    (continuous_const.add continuous_id).continuousOn
  constructor
  · intro i
    fin_cases i
    · exact hCc.comp hcont hmap
    · exact hΦc.comp hcont hmap
    · exact hrc.comp hcont hmap
  · intro i u hu
    have hs := hmap' u hu
    have e0 : sv + u - sv = u := add_sub_cancel_left sv u
    have hCpos : 0 < (y (sv + u)).C := hCv0.trans_le (hmono _ (Ioo_subset_Icc_self hs)).1
    obtain ⟨f1, f2⟩ := ot_factored_eq (ψ₀ ^ 2) (tan ψ₀ / ψ₀) σv D u (y (sv + u)).C
      ((y (sv + u)).V / (y (sv + u)).Θ) (otH1 u) (otH2 D u) hCpos
    fin_cases i
    · refine ((hCd _ hs).comp_const_add sv u).congr_deriv ?_
      simp [FieldSem.rhsR, FieldSem.env, otRhs3F, evalR, yB]
    · refine ((hΦd _ hs).comp_const_add sv u).congr_deriv ?_
      rw [e0, f1]
      simp [FieldSem.rhsR, FieldSem.env, otRhs3F, otGE, otWE, otBtE, evalR, yB,
          otSem3F, otAuxR, otParams]
    · refine ((hrd _ hs).comp_const_add sv u).congr_deriv ?_
      rw [e0, f2]
      simp [FieldSem.rhsR, FieldSem.env, otRhs3F, otGE, otWE, otBtE, evalR, yB,
          otSem3F, otAuxR, otParams]

end BoussinesqBlowup.Num
