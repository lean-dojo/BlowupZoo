/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Levels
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
# Parity and flatness of the levels, Lemma 5.6

`LevelParityStatement` is the parity part of Lemma 5.6. In a `LevelSetting` the levels and sources
of the truncated family have the parities of their level `n`: `V_n` and `W_n` change by `-(-1)^n`
under `s ↦ -s` and by `(-1)^n` under `a ↦ -a`, while `Ψ_n` and `Z_n` change by `(-1)^n` under both.
Read in space, the temperature sources are odd in `x` and the vorticity sources even, and the phase
mean of `Stheta n` vanishes for even `n`, that of `Somega n` for odd `n`.

`LevelFlatnessStatement` is the flatness part. From level one on, every level and source vanishes on
the flat core `|a| < ℓ/2`, and the levels, the sources and the ramp residuals vanish to infinite
order at the planting time. `fluxOmega1` and `fluxOmega2` are the two fluxes with which the
construction writes the phase mean of `Somega n` as a derivative,
`N ∂_{p⊥} fluxOmega1 + ∂_{a₀} fluxOmega2₀ + ∂_{a₁} fluxOmega2₁`.
-/

public section

noncomputable section
open Real Set MeasureTheory
open scoped ContDiff Topology

namespace AffineCore

open BoussinesqBlowup
open AffineCore.CascadeClasses

namespace Cascade

/-- The fast flux `∑_{i<n} smean (∂_s Ψ_i · Zflat_{n-1-i})` of the vorticity source of level `n`. -/
@[expose] def fluxOmega1 (L : LayerCoeffs) (Y : ℕ → LevelPair) (n : ℕ) : P3 → ℝ :=
  fun x ↦ ∑ i ∈ Finset.range n,
    smean (fun y ↦ dd Ltr.s.vec (PsiLv L Y i) y * Zflat L Y (n - 1 - i) y) x

/-- The slow flux `∑_{i<n-1} smean (Zflat_{n-2-i} · (∇_a^⊥ Ψ_i)_k)`, component `k`, of the vorticity
source of level `n`. -/
@[expose] def fluxOmega2 (L : LayerCoeffs) (Y : ℕ → LevelPair) (n : ℕ) (k : Fin 2) : P3 → ℝ :=
  fun x ↦ ∑ i ∈ Finset.range (n - 1), smean (fun y ↦ Zflat L Y (n - 2 - i) y *
    (if k = 0 then -(dd (Ltr.a 1).vec (PsiLv L Y i) y) else dd (Ltr.a 0).vec (PsiLv L Y i) y)) x

/-- Lemma 5.6, parity part. In a `LevelSetting`, for the family truncated after level `J`: `V_n`
and `W_n` have parities `(-(-1)^n, (-1)^n)` in `(s, a)`, `Ψ_n` and `Zq n` have `((-1)^n, (-1)^n)`,
`calZ q` has `((-1)^q, (-1)^q)` for `q ≥ 1`, the ramp residuals have `(-1, 1)` and `(1, 1)`, and for
`n ≥ 1` the sources `Stheta n`, `Somega n` and `Stomega n` have the parities of `V_n`, `Ψ_n` and
`Ψ_n`. Read in space, the temperature sources are odd in `x` and the vorticity sources even. On
the slab the phase mean of `Stheta n` vanishes for even `n ≥ 1` and that of `Somega n` for odd
`n`. -/
@[expose] def LevelParityStatement : Prop :=
  ∀ (D : Frame) (L : LayerCoeffs) (M Minv : ℝ → Mat2) (ζ : ℝ → R2) (G : ℝ → R2)
    (w Θ Ωh PΘ PΩ : ℝ → ℝ) (F : ℝ → ℝ) (f : R2 → ℝ) (ah bh : ℝ → ℝ) (J : ℕ) (Y : ℕ → LevelPair),
    LevelSetting D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh J Y →
      (∀ n : ℕ,
        BiParity (-epsSign n) (epsSign n) (lvV (truncLv Y (J + 1)) n) ∧
        BiParity (-epsSign n) (epsSign n) (lvW (truncLv Y (J + 1)) n) ∧
        BiParity (epsSign n) (epsSign n) (PsiLv L (truncLv Y (J + 1)) n) ∧
        BiParity (epsSign n) (epsSign n) (Zq L (truncLv Y (J + 1)) n)) ∧
      (∀ q : ℕ, 1 ≤ q → BiParity (epsSign q) (epsSign q) (calZ L (truncLv Y (J + 1)) q)) ∧
      (BiParity (-1) 1 (SthetaRamp L Y) ∧ BiParity 1 1 (SomegaRamp L Y)) ∧
      (∀ n : ℕ, 1 ≤ n →
        BiParity (-epsSign n) (epsSign n) (Stheta L (truncLv Y (J + 1)) n) ∧
        BiParity (epsSign n) (epsSign n) (Somega L (truncLv Y (J + 1)) n) ∧
        BiParity (epsSign n) (epsSign n) (Stomega L (truncLv Y (J + 1)) n)) ∧
      (∀ (t : ℝ) (x : R2),
        natural L.N ζ Minv (SthetaRamp L Y) (t, -x) = -natural L.N ζ Minv (SthetaRamp L Y) (t, x) ∧
        natural L.N ζ Minv (SomegaRamp L Y) (t, -x) = natural L.N ζ Minv (SomegaRamp L Y) (t, x) ∧
        ∀ n : ℕ, 1 ≤ n →
          natural L.N ζ Minv (Stheta L (truncLv Y (J + 1)) n) (t, -x)
            = -natural L.N ζ Minv (Stheta L (truncLv Y (J + 1)) n) (t, x) ∧
          natural L.N ζ Minv (Somega L (truncLv Y (J + 1)) n) (t, -x)
            = natural L.N ζ Minv (Somega L (truncLv Y (J + 1)) n) (t, x)) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ z ∈ D.slab,
        (Even n → smean (Stheta L (truncLv Y (J + 1)) n) z = 0) ∧
        (Odd n → smean (Somega L (truncLv Y (J + 1)) n) z = 0))

/-- Lemma 5.6, flatness part. In a `LevelSetting`, for the family truncated after level `J` and
every `n ≥ 1`, the levels, the stream level, `calZ` and the three sources of level `n` vanish on
the flat core `|a| < ℓ/2`. Every level, stream level and vorticity `Zq`, the sources, `calZ` and
both ramp residuals vanish to infinite order at the planting time. -/
@[expose] def LevelFlatnessStatement : Prop :=
  ∀ (D : Frame) (L : LayerCoeffs) (M Minv : ℝ → Mat2) (ζ : ℝ → R2) (G : ℝ → R2)
    (w Θ Ωh PΘ PΩ : ℝ → ℝ) (F : ℝ → ℝ) (f : R2 → ℝ) (ah bh : ℝ → ℝ) (J : ℕ) (Y : ℕ → LevelPair),
    LevelSetting D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh J Y →
      (∀ n : ℕ, 1 ≤ n →
        FlatCore D (lvV (truncLv Y (J + 1)) n) ∧ FlatCore D (lvW (truncLv Y (J + 1)) n) ∧
        FlatCore D (PsiLv L (truncLv Y (J + 1)) n) ∧ FlatCore D (calZ L (truncLv Y (J + 1)) n) ∧
        FlatCore D (Stheta L (truncLv Y (J + 1)) n) ∧ FlatCore D (Somega L (truncLv Y (J + 1)) n) ∧
        FlatCore D (Stomega L (truncLv Y (J + 1)) n) ∧
        FlatAtTin D (Stheta L (truncLv Y (J + 1)) n) ∧
        FlatAtTin D (Somega L (truncLv Y (J + 1)) n) ∧
        FlatAtTin D (Stomega L (truncLv Y (J + 1)) n) ∧
        FlatAtTin D (calZ L (truncLv Y (J + 1)) n)) ∧
      (∀ n : ℕ,
        FlatAtTin D (lvV (truncLv Y (J + 1)) n) ∧ FlatAtTin D (lvW (truncLv Y (J + 1)) n) ∧
        FlatAtTin D (PsiLv L (truncLv Y (J + 1)) n) ∧ FlatAtTin D (Zq L (truncLv Y (J + 1)) n)) ∧
      FlatAtTin D (SthetaRamp L Y) ∧ FlatAtTin D (SomegaRamp L Y)

end Cascade

end AffineCore
