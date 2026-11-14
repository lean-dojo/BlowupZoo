/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Num.FlatStepLookup
public import BoussinesqBlowup.Original.Num.OverTilt
public import BoussinesqBlowup.Original.Num.PreCrossingCert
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
# The over-tilt field as formulas

The window field of the over-tilt certificates in the checker's language. The unknowns are `C`, `Φ`
and `r`, the parameters `e = ψ₀²`, `T = tan ψ₀ / ψ₀`, `σ` and the hump length `D`, and the
auxiliaries are the local time `u` and the two edges `otH1`, `otH2`, enclosed by `otAux` from the
smooth-step table (`otAux_sound`). `otRhs3` is the field in its direct form. The certificates use
the factored form `otRhs3F` of `BoussinesqBlowup.Num.OverTiltCertF`.
-/

public section

noncomputable section
open Real Set

namespace BoussinesqBlowup.Num
open ReducedSystem

/-- The target over-tilt `otBeta` as a formula in the window variables. -/
@[expose] def otBetaE : Expr :=
  Expr.add (Expr.mul (Expr.mul (Expr.var 0) (Expr.var 4)) (Expr.sub (Expr.const 1) (Expr.var 8)))
    (Expr.mul (Expr.add (Expr.const 1)
        (Expr.mul (Expr.mul (Expr.mul (Expr.var 5) (Expr.var 7))
            (Expr.sqr (Expr.sub (Expr.const 1) (Expr.div (Expr.var 7) (Expr.var 6)))))
          (Expr.sub (Expr.const 1) (Expr.var 9))))
      (Expr.var 8))

/-- The denominator `√(C² + e β²)` as a formula. -/
@[expose] def otDenE : Expr :=
  Expr.sqrt (Expr.add (Expr.sqr (Expr.var 0)) (Expr.mul (Expr.var 3) (Expr.sqr otBetaE)))

/-- The hump term `σ u (1 - u/D)² (1 - H2)` as a formula. -/
@[expose] def otBtE : Expr :=
  Expr.mul (Expr.mul (Expr.mul (Expr.var 5) (Expr.var 7))
      (Expr.sqr (Expr.sub (Expr.const 1) (Expr.div (Expr.var 7) (Expr.var 6)))))
    (Expr.sub (Expr.const 1) (Expr.var 9))

/-- The window field in `(C, Φ, r)` in direct form: `C' = Φ`, `Φ' = β / √(C² + e β²)` and
`r' = C (1 - β) / √(C² + e β²) - r² / (e + C²)`. -/
def otRhs3 : Fin 3 → Expr := fun i ↦
  [Expr.var 1,
   Expr.div otBetaE otDenE,
   Expr.sub (Expr.div (Expr.mul (Expr.var 0) (Expr.sub (Expr.const 1) otBetaE)) otDenE)
     (Expr.div (Expr.sqr (Expr.var 2)) (Expr.add (Expr.var 3) (Expr.sqr (Expr.var 0))))].getD
       i.val (Expr.const 0)

/-- Enclosures of the window auxiliaries over a time interval `U`: the local time `u` (derivative
`1`) and the two edges `flatStep (5u)` and `flatStep (5 (u - D) + 1)` with their derivatives, read
from the table. Requires a four-entry parameter box. -/
@[expose] def otAux (tab : List HCell) (U : FixedInterval) (P : Array FixedInterval) :
    Option (Array (FixedInterval × FixedInterval)) :=
  if P.size = 4 then
    let D := P.getD 3 ⟨0, 0⟩
    let five : FixedInterval := FixedInterval.const 5
    let Y1 := FixedInterval.mul five U
    let Y2 := FixedInterval.add (FixedInterval.mul five (FixedInterval.sub U D))
         (FixedInterval.const 1)
    some #[(U, FixedInterval.const 1),
           (tabH tab 0 Y1, FixedInterval.mul five (tabH tab 1 Y1)),
           (tabH tab 0 Y2, FixedInterval.mul five (tabH tab 1 Y2))]
  else none

/-- The real window auxiliaries: `u`, `otH1 u` and `otH2 D u`. -/
@[expose] def otAuxR (u D : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then u else if k = 1 then otH1 u else if k = 2 then otH2 D u else 0
/-- The time derivatives of the real window auxiliaries. -/
def otAuxR' (u D : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 else if k = 1 then 5 * deriv flatStep (5 * u)
  else if k = 2 then 5 * deriv flatStep (5 * (u - D) + 1) else 0

/-- `otAuxR'` is the time derivative of `otAuxR`. -/
theorem otAuxR_hasDerivAt (D : ℝ) (k : ℕ) (u : ℝ) :
    HasDerivAt (fun u ↦ otAuxR u D k) (otAuxR' u D k) u := by
  rcases Nat.lt_or_ge k 3 with hk | hk
  · interval_cases k
    · simp only [otAuxR, otAuxR']
      exact hasDerivAt_id' u
    · simp only [otAuxR, otAuxR']
      have h1 := (otH_hasDerivAt D u).1
      rw [(u0_div u D).1, (u0_div (deriv flatStep (5 * u)) D).1] at h1
      exact h1
    · simp only [otAuxR, otAuxR']
      have h2 := (otH_hasDerivAt D u).2.1
      rw [(u0_div u D).2, (u0_div (deriv flatStep (5 * (u - D) + 1)) D).1] at h2
      exact h2
  · have h0 : k ≠ 0 := by omega
    have h1 : k ≠ 1 := by omega
    have h2 : k ≠ 2 := by omega
    simp only [otAuxR, otAuxR', h0, h1, h2, ite_false]
    exact hasDerivAt_const u 0

/-- Soundness of `otAux` for a sound table and `D` in the box: the intervals contain the three
auxiliaries and their time derivatives at every time of `U`. -/
theorem otAux_sound (tab : List HCell) (hs : TableSound tab) (D : ℝ) (P : Array FixedInterval)
    (hP : FixedInterval.mem D (P.getD 3 ⟨0, 0⟩)) (U : FixedInterval)
    (arr : Array (FixedInterval × FixedInterval))
    (harr : otAux tab U P = some arr)
    (u : ℝ) (hu : FixedInterval.mem u U) (k : ℕ) (hk : k < 3) :
    FixedInterval.mem (otAuxR u D k) (arr.getD k (⟨0, 0⟩, ⟨0, 0⟩)).1 ∧
    FixedInterval.mem (otAuxR' u D k) (arr.getD k (⟨0, 0⟩, ⟨0, 0⟩)).2 := by
  have h5 : FixedInterval.mem (5 : ℝ) (FixedInterval.const 5) := by
    have h := FixedInterval.mem_const 5
    push_cast at h
    exact h
  have h1c : FixedInterval.mem (1 : ℝ) (FixedInterval.const 1) := by
    have h := FixedInterval.mem_const 1
    push_cast at h
    exact h
  have hY1 : FixedInterval.mem (5 * u) (FixedInterval.mul (FixedInterval.const 5) U) :=
    FixedInterval.mem_mul h5 hu
  have hY2 : FixedInterval.mem (5 * (u - D) + 1)
      (FixedInterval.add (FixedInterval.mul (FixedInterval.const 5)
        (FixedInterval.sub U (P.getD 3 ⟨0, 0⟩))) (FixedInterval.const 1)) :=
    FixedInterval.mem_add (FixedInterval.mem_mul h5 (FixedInterval.mem_sub hu hP)) h1c
  obtain ⟨a1, b1, -⟩ := tabH_sound' tab hs hY1
  obtain ⟨a2, b2, -⟩ := tabH_sound' tab hs hY2
  have e1 : otH1 u = flatStep (5 * u) := by unfold otH1; rw [(u0_div u D).1]
  have e2 : otH2 D u = flatStep (5 * (u - D) + 1) := by unfold otH2; rw [(u0_div u D).2]
  unfold otAux at harr
  split_ifs at harr with hsz
  dsimp only at harr
  obtain rfl := Option.some.inj harr
  rcases Nat.lt_or_ge k 1 with hk1 | hk1
  · obtain rfl : k = 0 := by omega
    simp only [otAuxR, otAuxR']
    exact ⟨hu, h1c⟩
  · rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · obtain rfl : k = 1 := by omega
      simp only [otAuxR, otAuxR']
      rw [e1]
      exact ⟨a1, FixedInterval.mem_mul h5 b1⟩
    · obtain rfl : k = 2 := by omega
      simp only [otAuxR, otAuxR']
      rw [e2]
      exact ⟨a2, FixedInterval.mem_mul h5 b2⟩

/-- The window parameters of a run: `ψ₀²`, `tan ψ₀ / ψ₀`, `σ` and `D`. -/
@[expose]
def otParams (ψ₀ σv D : ℝ) : Fin 4 → ℝ := fun j ↦ [ψ₀ ^ 2, tan ψ₀ / ψ₀, σv, D].getD j.val 0

/-- The window unknowns of a trajectory in local time: `C`, `Φ` and `r = V / Θ` at `s_v + u`. -/
@[expose] def yB (y : ℝ → St) (sv : ℝ) : Fin 3 → ℝ → ℝ :=
  fun i u ↦ [ (y (sv + u)).C, (y (sv + u)).Φ, (y (sv + u)).V / (y (sv + u)).Θ ].getD i.val 0

end BoussinesqBlowup.Num
