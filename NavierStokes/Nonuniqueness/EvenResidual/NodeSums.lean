/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Shapes
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.OperatorNodes
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.EnergyRows

/-!
# The `θ` rows of the weighted velocity table of an even field less a table

For an even field `B`, a profile `A` and a subtracted table `p` whose components are series in `θ`
at every `β` with rows `pr k β` on the window `2L` of the parities of the velocity tables
(`TableRows`), and with `B.scale ≠ 0`, the weighted velocity table less `p`,
`(fieldOperatorTrig A B k - p k).eval β θ`, is the series in `θ` of the row `evVelRow B A pr k β`:
the velocity row `evLaurentRow k β` (`eval_fieldOperatorTrig_eq`) less the widened row of `p`
(`eval_fieldOperatorTrig_sub_eq`). These rows have the shapes and parities of the velocity rows on
the window `2L + 2K + 1` (`evVelRow_shape`). The pressure gradient is not part of this table.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.EvenResidual

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank (DecayingCoefficients laurentGram LaurentShape
  sum_quarterSinWeight_mul_laurentEval)
open NavierStokes.Nonuniqueness.FiniteRank (tableField VelocityParity)
open NavierStokes.Nonuniqueness.FiniteRank.DecayingCoefficients (fieldOperatorTrig fieldCrossSubTrig
  eval_fieldCrossSubTrig integral_sq_fieldOperator_sub_eq_nodes)
open NavierStokes.Nonuniqueness.FiniteRank.OddCoefficients (laurentEval)
open NavierStokes.Nonuniqueness.Determinant (widenRow laurentCos_widenRow laurentSin_widenRow
  laurentCos_smul' laurentSin_smul' hasLaurentParity_widenRow)
open NavierStokes.SpectralProfile (CandidateCoefficients)

variable {M L N K : ℕ} (B : DecayingCoefficients M L) (A : CandidateCoefficients N K)

/-- The radial component is a cosine series, the others sine series. -/
def evIsCos (k : Fin 3) : Bool := (k : ℕ) == 0

/-- The parity of the indices of the velocity rows of component `k` on the window
`2L + 2K + 1`: odd (even frequencies) for the radial and polar rows, even for the azimuthal one. -/
def evParity (k : Fin 3) : ℕ := if (k : ℕ) = 2 then 0 else 1

/-- The parity of the indices of the rows of a table on the window `2L`. -/
def tabParity (k : Fin 3) : ℕ := if (k : ℕ) = 2 then 1 else 0

/-- The velocity row of component `k`. -/
def evLaurentRow (k : Fin 3) (β : ℝ) : ℕ → ℝ :=
  match k with
  | 0 => evResidualRow0 B A β
  | 1 => evResidualRow1 B A β
  | 2 => evResidualRow2 B A β

/-- At nonzero compactification scale, each even-field operator component is the appropriate cosine
or sine synthesis of its residual Laurent row on center `2*L+2*K+1`. -/
theorem eval_fieldOperatorTrig_eq (hs : B.scale ≠ 0) (k : Fin 3) (β θ : ℝ) :
    (fieldOperatorTrig A B k).eval β θ =
      laurentEval (evIsCos k) (2 * L + 2 * K + 1) (evLaurentRow B A k β) θ := by
  fin_cases k
  · exact eval_fieldOperatorTrig_zero_eq B A hs β θ
  · exact eval_fieldOperatorTrig_one_eq B A hs β θ
  · exact eval_fieldOperatorTrig_two_eq B A hs β θ

/-- The operator rows have the component symmetry and index parity required for their angular
synthesis: even frequencies radially and polarly, odd frequencies azimuthally. -/
theorem evLaurentRow_shape (k : Fin 3) (β : ℝ) :
    LaurentShape (evIsCos k) (2 * L + 2 * K + 1) (evLaurentRow B A k β) ∧
      HasLaurentParity (evParity k) (evLaurentRow B A k β) := by
  fin_cases k
  · exact evResidualRow0_shape B A β
  · exact evResidualRow1_shape B A β
  · exact evResidualRow2_shape B A β

/-- A subtracted table whose components are series in `θ` at every `β`, with rows `pr k β` on the
window `2L` of the shapes and parities of the velocity tables. -/
structure TableRows (p : Fin 3 → TrigPoly2 (2 * N + 2 * M + 6) (2 * K + 2 * L + 1) ℝ)
    (pr : Fin 3 → ℝ → ℕ → ℝ) : Prop where
  /-- At each `β`, the table evaluates to the Laurent row centered at `2*L`: cosine for component
  zero, sine for the other components. -/
  eval_eq : ∀ k β θ, (p k).eval β θ = laurentEval (evIsCos k) (2 * L) (pr k β) θ
  /-- On indices zero through `4*L`, component zero is reflection symmetric and the other
  components are antisymmetric about `2*L`. -/
  shape : ∀ k β, LaurentShape (evIsCos k) (2 * L) (pr k β)
  /-- At every `β`, the coefficient support has even indices for components zero and one and odd
  indices for component two. -/
  parity : ∀ k β, HasLaurentParity (tabParity k) (pr k β)

variable {p : Fin 3 → TrigPoly2 (2 * N + 2 * M + 6) (2 * K + 2 * L + 1) ℝ}
  {pr : Fin 3 → ℝ → ℕ → ℝ}

/-- The velocity row less the table, of component `k`. -/
def evVelRow (pr : Fin 3 → ℝ → ℕ → ℝ) (k : Fin 3) (β : ℝ) : ℕ → ℝ :=
  evLaurentRow B A k β + (-1 : ℝ) • widenRow L K (pr k β)

private theorem laurentEval_add_smul (isCos : Bool) (T : ℕ) (φ ψ : ℕ → ℝ) (c θ : ℝ) :
    laurentEval isCos T (φ + c • ψ) θ = laurentEval isCos T φ θ + c * laurentEval isCos T ψ θ := by
  cases isCos
  · simp only [laurentEval, Bool.cond_false, laurentSin_add, laurentSin_smul']
  · simp only [laurentEval, Bool.cond_true, laurentCos_add, laurentCos_smul']

private theorem laurentEval_widenRow (isCos : Bool) (f : ℕ → ℝ) (θ : ℝ) :
    laurentEval isCos (2 * L + 2 * K + 1) (widenRow L K f) θ = laurentEval isCos (2 * L) f θ := by
  cases isCos
  · exact laurentSin_widenRow f θ
  · exact laurentCos_widenRow f θ

/-- Subtracting a compatible table corresponds to subtracting its widened Laurent row from the
operator row; widening preserves the table synthesis. -/
theorem eval_fieldOperatorTrig_sub_eq (hs : B.scale ≠ 0) (hp : TableRows p pr) (k : Fin 3)
    (β θ : ℝ) :
    (fieldOperatorTrig A B k - p k).eval β θ =
      laurentEval (evIsCos k) (2 * L + 2 * K + 1) (evVelRow B A pr k β) θ := by
  rw [eval_sub, eval_fieldOperatorTrig_eq B A hs, hp.eval_eq, evVelRow, laurentEval_add_smul,
    laurentEval_widenRow]
  ring

private theorem widen_shape {isCos : Bool} {f : ℕ → ℝ} (h : LaurentShape isCos (2 * L) f) :
    LaurentShape isCos (2 * L + 2 * K + 1) (widenRow L K f) := by
  cases isCos
  · have := (show IsLaurentAnti (2 * L) f from h).shift (2 * K + 1)
    rw [← add_assoc] at this; exact this
  · have := (show IsLaurentSymm (2 * L) f from h).shift (2 * K + 1)
    rw [← add_assoc] at this; exact this

private theorem shape_add_smul {isCos : Bool} {T : ℕ} {φ ψ : ℕ → ℝ} (hφ : LaurentShape isCos T φ)
    (hψ : LaurentShape isCos T ψ) (c : ℝ) : LaurentShape isCos T (φ + c • ψ) := by
  cases isCos
  · exact (show IsLaurentAnti T φ from hφ).add ((show IsLaurentAnti T ψ from hψ).smul c)
  · exact (show IsLaurentSymm T φ from hφ).add ((show IsLaurentSymm T ψ from hψ).smul c)

/-- Subtracting a table with the prescribed symmetry and parity preserves the component shape and
frequency parity of the operator residual on the widened window. -/
theorem evVelRow_shape (hp : TableRows p pr) (k : Fin 3) (β : ℝ) :
    LaurentShape (evIsCos k) (2 * L + 2 * K + 1) (evVelRow B A pr k β) ∧
      HasLaurentParity (evParity k) (evVelRow B A pr k β) := by
  refine ⟨shape_add_smul (evLaurentRow_shape B A k β).1 (widen_shape (hp.shape k β)) _,
    (evLaurentRow_shape B A k β).2.add
      (HasLaurentParity.smul (hasLaurentParity_widenRow (hp.parity k β) ?_) _)⟩
  fin_cases k <;> simp [tabParity, evParity]; omega

end NavierStokes.Nonuniqueness.EvenResidual
