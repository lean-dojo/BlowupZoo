/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import EulerBlowup.Layer.Phase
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
# Envelope and source bounds of the ring iteration

The bookkeeping of the iteration lemma on the ring. `envScale` is the size
`growth θ_seed N ^ (-β (j - 1))` of the `j`-th piece, `EnvBoundAt` and `SrcBoundAt` say that the
envelopes of a piece and of its source obey the bounds of Lemma 4.7, and `RowGamma` and `RowOmega`
name the rows of the swirl and vorticity source tables.

`SourceTableGamma` and `SourceTableOmega` record the exponent of `N` that each row carries, and
`Exhaustive` says that the rows together with the forced part make up the whole residual.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

variable {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}

/-- Size of the `j`-th piece of a layer at time `t`: `growth t θ_seed N ^ (-β (j - 1))`. -/
@[expose] def envScale (p : Layer.LayerParams) (R : NodeRecipeKin κ M B) (j : ℕ) (t : ℝ) : ℝ :=
  R.growth t * p.thetaSeed * p.N ^ (-(p.β * ((j : ℝ) - 1)))

/-- Amplitude bound of a layer: on the stage the growth is nonnegative and
`growth θ_seed ≤ 32 θ_park`. -/
@[expose] def AmpBound (p : Layer.LayerParams) (R : NodeRecipeKin κ M B) : Prop :=
  ∀ t ∈ Icc B.tIn B.τ, 0 ≤ R.growth t ∧ R.growth t * p.thetaSeed ≤ 32 * p.thetaPark

/-- Envelope bound for the `i`-th piece at time `t` and order `m`: for every mode, the swirl
envelope has `C^m` norm at most `C (log N) ^ C envScale λ ^ m` and the vorticity envelope at most
`ν l` times that. -/
@[expose]
def EnvBoundAt (Z : ℕ → Layer.Pres2) (p : Layer.LayerParams) (κ : ℝ) (B : NodeBackground g)
    (R : NodeRecipeKin κ M B) (C : ℝ) (i m : ℕ) (t : ℝ) : Prop :=
  ∀ (l : ℕ) (q : Fin 2),
    Analysis.cnorm m ((Z i).th.g l q t) ≤
      ENNReal.ofReal (C * Real.log p.N ^ C * envScale p R i t * Layer.lamPow p m) ∧
    Analysis.cnorm m ((Z i).om.g l q t) ≤
      ENNReal.ofReal (B.nu κ p.N * l * (C * Real.log p.N ^ C * envScale p R i t * Layer.lamPow p m))

/-- Source bound for the `i`-th piece: the swirl and vorticity envelopes of its source have `C^m`
norms at most `C (log N) ^ C σ envScale λ ^ m N ^ (-3β/2)`, with the factor `ν l` for the vorticity.
-/
@[expose]
def SrcBoundAt (H : ℕ → Layer.Pres2) (p : Layer.LayerParams) (κ : ℝ) (B : NodeBackground g)
    (R : NodeRecipeKin κ M B) (C : ℝ) (i m : ℕ) (t : ℝ) : Prop :=
  ∀ (l : ℕ) (q : Fin 2),
    Analysis.cnorm m ((H i).th.g l q t) ≤
      ENNReal.ofReal (C * Real.log p.N ^ C * B.sigma κ * envScale p R i t * Layer.lamPow p m *
        p.N ^ (-(3 * p.β / 2))) ∧
    Analysis.cnorm m ((H i).om.g l q t) ≤
      ENNReal.ofReal (B.nu κ p.N * l *
        (C * Real.log p.N ^ C * B.sigma κ * envScale p R i t * Layer.lamPow p m *
          p.N ^ (-(3 * p.β / 2))))

/-- Envelope bounds for all pieces `1 ≤ i ≤ j`, all orders up to `mtop` and all times of the stage,
with one constant `C₀`. -/
@[expose]
def EnvBoundUpTo (Z : ℕ → Layer.Pres2) (p : Layer.LayerParams) (κ : ℝ) (B : NodeBackground g)
    (R : NodeRecipeKin κ M B) (C₀ : ℝ) (j mtop : ℕ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ j → ∀ m' ≤ mtop, ∀ s ∈ Icc B.tIn B.τ, EnvBoundAt Z p κ B R C₀ i m' s

/-- Labels of the seven rows of the swirl source table. -/
inductive RowGamma
  | G1 | G2 | G3 | G4 | G5 | G6 | G7
  deriving DecidableEq, Repr

/-- Decoding a constructor index recovers the original swirl row label. -/
add_decl_doc EulerBlowup.Ring.Layer.RowGamma.ofNat_ctorIdx

/-- The swirl rows form a finite type. -/
instance : Fintype RowGamma where
  elems := {.G1, .G2, .G3, .G4, .G5, .G6, .G7}
  complete x := by cases x <;> decide

/-- Labels of the sixteen rows of the vorticity source table. -/
inductive RowOmega
  | O1 | O2 | O3 | O4 | O5 | O6 | O7 | O8 | O9 | O10 | O11 | O12 | O13 | O14 | O15 | O16
  deriving DecidableEq, Repr

/-- Decoding a constructor index recovers the original vorticity row label. -/
add_decl_doc EulerBlowup.Ring.Layer.RowOmega.ofNat_ctorIdx

/-- The vorticity rows form a finite type. -/
instance : Fintype RowOmega where
  elems := {.O1, .O2, .O3, .O4, .O5, .O6, .O7, .O8, .O9, .O10, .O11, .O12, .O13, .O14, .O15, .O16}
  complete x := by cases x <;> decide

/-- The rows whose pieces the tower carries from one stage to the next: `O3`, `O10`, `O14`, `O13`,
`G5`, `O12`, `G4`, `O4` and `O9`. -/
def carriedRows : List (RowGamma ⊕ RowOmega) :=
  [.inr .O3, .inr .O10, .inr .O14, .inr .O13, .inl .G5, .inr .O12, .inl .G4, .inr .O4, .inr .O9]

/-- Right side of a swirl row: `C (log N) ^ C σ envScale λ ^ m N ^ a`. -/
@[expose] def rowRhsTh (p : Layer.LayerParams) (κ : ℝ) (B : NodeBackground g)
    (R : NodeRecipeKin κ M B) (C : ℝ)
    (j m : ℕ) (t a : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (C * Real.log p.N ^ C * B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N ^ a)

/-- Right side of a vorticity row: `ν l'` times the swirl right side. -/
@[expose] def rowRhsOm (p : Layer.LayerParams) (κ : ℝ) (B : NodeBackground g)
    (R : NodeRecipeKin κ M B) (C : ℝ)
    (j m : ℕ) (t : ℝ) (l' : ℕ) (a : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (B.nu κ p.N * l' *
    (C * Real.log p.N ^ C * B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N ^ a))

/-- Swirl row `r` holds with exponent `a`: every mode of its source has `C^m` norm at most
`rowRhsTh` with `N ^ a`. -/
@[expose] def RowHoldsGamma (srcΓ : RowGamma → Analysis.Pres) (p : Layer.LayerParams) (κ : ℝ)
    (B : NodeBackground g)
    (R : NodeRecipeKin κ M B) (C : ℝ) (j m : ℕ) (t : ℝ) (r : RowGamma) (a : ℝ) : Prop :=
  ∀ (l' : ℕ) (q : Fin 2), Analysis.cnorm m ((srcΓ r).g l' q t) ≤ rowRhsTh p κ B R C j m t a

/-- Vorticity row `r` holds with exponent `a`: every mode of its source has `C^m` norm at most
`rowRhsOm` with `N ^ a`. -/
@[expose] def RowHoldsOmega (srcΩ : RowOmega → Analysis.Pres) (p : Layer.LayerParams) (κ : ℝ)
    (B : NodeBackground g)
    (R : NodeRecipeKin κ M B) (C : ℝ) (j m : ℕ) (t : ℝ) (r : RowOmega) (a : ℝ) : Prop :=
  ∀ (l' : ℕ) (q : Fin 2), Analysis.cnorm m ((srcΩ r).g l' q t) ≤ rowRhsOm p κ B R C j m t l' a

/-- A presentation whose every envelope is zero. -/
@[expose] def PresVanishes (Q : Analysis.Pres) : Prop := ∀ l q t x, Q.g l q t x = 0

/-- The swirl source table: rows G1 to G4 carry `N ^ (-2β)`, row G5 carries `N ^ (-1 + 3β)`, and
rows G6 and G7 vanish on the ring. -/
structure SourceTableGamma (srcΓ : RowGamma → Analysis.Pres) (p : Layer.LayerParams) (κ : ℝ)
    (B : NodeBackground g) (R : NodeRecipeKin κ M B) (C : ℝ) (j m : ℕ) (t : ℝ) : Prop where
  /-- The swirl row G1 holds with exponent `-2β`. -/
  rowG1 : RowHoldsGamma srcΓ p κ B R C j m t .G1 (-(2 * p.β))
  /-- The swirl row G2 holds with exponent `-2β`. -/
  rowG2 : RowHoldsGamma srcΓ p κ B R C j m t .G2 (-(2 * p.β))
  /-- The swirl row G3 holds with exponent `-2β`. -/
  rowG3 : RowHoldsGamma srcΓ p κ B R C j m t .G3 (-(2 * p.β))
  /-- The swirl row G4 holds with exponent `-2β`. -/
  rowG4 : RowHoldsGamma srcΓ p κ B R C j m t .G4 (-(2 * p.β))
  /-- The swirl row G5 holds with exponent `-1 + 3β`. -/
  rowG5 : RowHoldsGamma srcΓ p κ B R C j m t .G5 (-1 + 3 * p.β)
  /-- The source of the swirl row G6 vanishes. -/
  rowG6 : PresVanishes (srcΓ .G6)
  /-- The source of the swirl row G7 vanishes. -/
  rowG7 : PresVanishes (srcΓ .G7)

/-- The vorticity source table: the rows O1 to O14 other than O6 hold with their exponents of `N`,
and the rows O6, O15 and O16 vanish on the ring. -/
structure SourceTableOmega (srcΩ : RowOmega → Analysis.Pres) (p : Layer.LayerParams) (κ : ℝ)
    (B : NodeBackground g) (R : NodeRecipeKin κ M B) (C : ℝ) (j m : ℕ) (t : ℝ) : Prop where
  /-- The vorticity row O1 holds with exponent `-2β`. -/
  rowO1 : RowHoldsOmega srcΩ p κ B R C j m t .O1 (-(2 * p.β))
  /-- The vorticity row O2 holds with exponent `-2β`. -/
  rowO2 : RowHoldsOmega srcΩ p κ B R C j m t .O2 (-(2 * p.β))
  /-- The vorticity row O3 holds with exponent `-1`. -/
  rowO3 : RowHoldsOmega srcΩ p κ B R C j m t .O3 (-1)
  /-- The vorticity row O4 holds with exponent `-1`. -/
  rowO4 : RowHoldsOmega srcΩ p κ B R C j m t .O4 (-1)
  /-- The vorticity row O5 holds with exponent `-2β`. -/
  rowO5 : RowHoldsOmega srcΩ p κ B R C j m t .O5 (-(2 * p.β))
  /-- The source of the vorticity row O6 vanishes. -/
  rowO6 : PresVanishes (srcΩ .O6)
  /-- The vorticity row O7 holds with exponent `-2β`. -/
  rowO7 : RowHoldsOmega srcΩ p κ B R C j m t .O7 (-(2 * p.β))
  /-- The vorticity row O8 holds with exponent `-2β`. -/
  rowO8 : RowHoldsOmega srcΩ p κ B R C j m t .O8 (-(2 * p.β))
  /-- The vorticity row O9 holds with exponent `-1 + 2β`. -/
  rowO9 : RowHoldsOmega srcΩ p κ B R C j m t .O9 (-1 + 2 * p.β)
  /-- The vorticity row O10 holds with exponent `-1`. -/
  rowO10 : RowHoldsOmega srcΩ p κ B R C j m t .O10 (-1)
  /-- The vorticity row O11 holds with exponent `-1 - 2β`. -/
  rowO11 : RowHoldsOmega srcΩ p κ B R C j m t .O11 (-1 - 2 * p.β)
  /-- The vorticity row O12 holds with exponent `-1 + 3β`. -/
  rowO12 : RowHoldsOmega srcΩ p κ B R C j m t .O12 (-1 + 3 * p.β)
  /-- The vorticity row O13 holds with exponent `-1 + β`. -/
  rowO13 : RowHoldsOmega srcΩ p κ B R C j m t .O13 (-1 + p.β)
  /-- The vorticity row O14 holds with exponent `-1 + β`. -/
  rowO14 : RowHoldsOmega srcΩ p κ B R C j m t .O14 (-1 + p.β)
  /-- The source of the vorticity row O15 vanishes. -/
  rowO15 : PresVanishes (srcΩ .O15)
  /-- The source of the vorticity row O16 vanishes. -/
  rowO16 : PresVanishes (srcΩ .O16)

/-- The source tables exhaust the residual: the swirl and vorticity residuals are the sums of their
rows plus the forced parts, and no row has a mode-zero part. -/
structure Exhaustive (resΓ resΩ : Analysis.Pres) (srcΓ : RowGamma → Analysis.Pres)
    (srcΩ : RowOmega → Analysis.Pres)
    (forcedΓ forcedΩ : Analysis.Pres) : Prop where
  /-- The swirl residual is the sum of the swirl rows plus the forced part. -/
  splitGamma : ∀ (l : ℕ) (q : Fin 2) (t : ℝ) (x : R2),
    resΓ.g l q t x = (∑ r : RowGamma, (srcΓ r).g l q t x) + forcedΓ.g l q t x
  /-- The vorticity residual is the sum of the vorticity rows plus the forced part. -/
  splitOmega : ∀ (l : ℕ) (q : Fin 2) (t : ℝ) (x : R2),
    resΩ.g l q t x = (∑ r : RowOmega, (srcΩ r).g l q t x) + forcedΩ.g l q t x
  /-- No swirl row has a mode-zero part. -/
  oscGamma : ∀ (r : RowGamma) (q : Fin 2) (t : ℝ) (x : R2), (srcΓ r).g 0 q t x = 0
  /-- No vorticity row has a mode-zero part. -/
  oscOmega : ∀ (r : RowOmega) (q : Fin 2) (t : ℝ) (x : R2), (srcΩ r).g 0 q t x = 0

end Layer
end Ring
end EulerBlowup
