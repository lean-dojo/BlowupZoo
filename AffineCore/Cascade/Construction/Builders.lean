/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Framework.LeafU3
public import AffineCore.Cascade.Construction.LeafU1Aux
public import AffineCore.Cascade.Construction.LeafU4Aux
public import AffineCore.Cascade.Construction.LeafU2Aux
public import AffineCore.Cascade.Construction.LeafU5Aux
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
# The source terms of the level recursion

Writes the sources of the level recursion of the cascade over the
scales `Sc` and a family of level pairs `F : ℕ → Pair` (temperature, vorticity). The temperature
source is `Stheta = T1 + T2 + T3`, the vorticity source is `Stomega = U1 + U2 + U3 + U4 + U5`, and
`calZ = Z1 + Z2` is the correction that the vorticity sources carry. The time coefficients of a
layer are bundled in `LayerCoeffFns`.

`U1_eq` to `U5_eq` identify the vorticity terms with the terms of the `Leaf` modules, where each
gets its class bound and its parity.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade

open AffineCore.Framework.Cascade AffineCore.CascadeClasses

/-- The time coefficients of a layer that enter its source terms, as functions of `t`. -/
structure LayerCoeffFns where

  /-- The inverse of the coefficient `kap` of `N² ∂_s²` in the Laplacian in natural coordinates. -/
  kinv : ℝ → ℝ

  /-- The mixed coefficients, which pair `∂_s` with the two slow derivatives `∂_a`. -/
  cp : Fin 2 → ℝ → ℝ

  /-- The metric coefficients of the slow second derivatives, used by `DeltaM`. -/
  Cm : Fin 2 → Fin 2 → ℝ → ℝ

  /-- The temperature gradient of the background below the layer, in slow coordinates. -/
  Gt : Fin 2 → ℝ → ℝ

  /-- The direction, in slow coordinates, along which the buoyancy term `U3` differentiates the
  temperature. -/
  e1t : Fin 2 → ℝ → ℝ

/-- The stream function of a vorticity `Wt`: `(N σ)⁻¹ kinv(t)` times the `s` antiderivative
`sAnti Wt`. -/
@[expose] def PsiS (Sc : Scales) (kinv : ℝ → ℝ) (Wt : P3 → ℝ) : P3 → ℝ :=
  fun x ↦ (Sc.N * Sc.sigma)⁻¹ * (kinv x.1 * sAnti Wt x)

/-- The mixed part of the correction at level `q`: `2 / N` times `kinv` times the derivative of the
vorticity of level `q - 1` along the mixed coefficients `cp`. -/
@[expose] def Z1 (Sc : Scales) (L : LayerCoeffFns) (F : ℕ → Pair) (q : ℕ) : P3 → ℝ :=
  fun x ↦ (2 / Sc.N) * (L.kinv x.1 * (L.cp 0 x.1 * dd (Ltr.a 0).vec (F (q - 1)).2 x
    + L.cp 1 x.1 * dd (Ltr.a 1).vec (F (q - 1)).2 x))

/-- The metric part of the correction: zero at levels 0 and 1, and at level `m + 2` the factor
`σ / N` times `DeltaM Cm` of the stream function of level `m`. -/
@[expose] def Z2 (Sc : Scales) (L : LayerCoeffFns) (F : ℕ → Pair) : ℕ → P3 → ℝ
  | 0 => fun _ ↦ 0
  | 1 => fun _ ↦ 0
  | m + 2 => fun x ↦ Sc.sigma / Sc.N * DeltaM L.Cm (PsiS Sc L.kinv (F m).2) x

/-- The correction of level `q`, `Z1 + Z2`. -/
@[expose] def calZ (Sc : Scales) (L : LayerCoeffFns) (F : ℕ → Pair) (q : ℕ) : P3 → ℝ :=
  fun x ↦ Z1 Sc L F q x + Z2 Sc L F q x

/-- The background term of the temperature source at level `n`: the background gradient `Gt` against
the stream function of the slow derivatives of the vorticity of level `n - 1`. -/
@[expose] def T1 (Sc : Scales) (L : LayerCoeffFns) (F : ℕ → Pair) (n : ℕ) : P3 → ℝ :=
  fun x ↦ -(L.Gt 0 x.1 * PsiS Sc L.kinv (dd (Ltr.a 1).vec (F (n - 1)).2) x)
    + L.Gt 1 x.1 * PsiS Sc L.kinv (dd (Ltr.a 0).vec (F (n - 1)).2) x

/-- The fast transport term of the temperature source: `N` times the sum over `i < n` of the
Jacobian `Js p` of the stream function of level `i` and the temperature of level `n - 1 - i`. -/
@[expose] def T2 (Sc : Scales) (L : LayerCoeffFns) (F : ℕ → Pair) (n : ℕ) : P3 → ℝ :=
  fun x ↦ Sc.N * ∑ i ∈ Finset.range n,
    Js Sc.p (fun y ↦ (Sc.N * Sc.sigma)⁻¹ * (L.kinv y.1 * sAnti (F i).2 y)) (F (n - 1 - i)).1 x

/-- The slow transport term of the temperature source: the sum over `i < n - 1` of the slow bracket
`brA` of the stream function of level `i` and the temperature of level `n - 2 - i`. -/
@[expose] def T3 (Sc : Scales) (L : LayerCoeffFns) (F : ℕ → Pair) (n : ℕ) : P3 → ℝ :=
  fun x ↦ ∑ i ∈ Finset.range (n - 1), brA (PsiS Sc L.kinv (F i).2) (F (n - 2 - i)).1 x

/-- The temperature source of level `n`, `T1 + T2 + T3`. -/
@[expose] def Stheta (Sc : Scales) (L : LayerCoeffFns) (F : ℕ → Pair) (n : ℕ) : P3 → ℝ :=
  fun x ↦ T1 Sc L F n x + T2 Sc L F n x + T3 Sc L F n x

/-- The first vorticity source term: the time derivative of the mixed correction `Z1` built from the
vorticity of level `n - 1`. -/
@[expose] def U1 (Sc : Scales) (L : LayerCoeffFns) (F : ℕ → Pair) (n : ℕ) : P3 → ℝ :=
  dd Ltr.t.vec (fun x ↦ (2 / Sc.N) * (L.kinv x.1 * (L.cp 0 x.1 * dd (Ltr.a 0).vec (F (n - 1)).2 x
    + L.cp 1 x.1 * dd (Ltr.a 1).vec (F (n - 1)).2 x)))

/-- The metric vorticity term: zero at levels 0 and 1, and at level `m + 2` the factor `σ / N` times
the time derivative of `DeltaM Cm` of the stream function of level `m`. -/
@[expose] def U2 (Sc : Scales) (L : LayerCoeffFns) (F : ℕ → Pair) : ℕ → P3 → ℝ
  | 0 => fun _ ↦ 0
  | 1 => fun _ ↦ 0
  | m + 2 => fun x ↦ Sc.sigma / Sc.N * dd Ltr.t.vec (DeltaM L.Cm (PsiS Sc L.kinv (F m).2)) x

/-- The buoyancy term of the vorticity source: `-σ / N` times the derivative of the temperature of
level `n - 1` along the coefficients `e1t`. -/
@[expose] def U3 (Sc : Scales) (L : LayerCoeffFns) (F : ℕ → Pair) (n : ℕ) : P3 → ℝ :=
  fun x ↦ -(Sc.sigma / Sc.N) * (L.e1t 0 x.1 * dd (Ltr.a 0).vec (F (n - 1)).1 x
    + L.e1t 1 x.1 * dd (Ltr.a 1).vec (F (n - 1)).1 x)

/-- The fast transport part of `U4` on vorticities: `N` times a sum over `i < n` of products of `s`
derivatives of the stream function of level `i` and of the vorticity of level `n - 1 - i`, each
product carrying one derivative along `p⊥`. -/
@[expose] def U4W (Sc : Scales) (L : LayerCoeffFns) (F : ℕ → Pair) (n : ℕ) : P3 → ℝ :=
  fun x ↦ ∑ i ∈ Finset.range n, Sc.N *
    (dd Ltr.s.vec (PsiS Sc L.kinv (F i).2) x * dd Ltr.s.vec (dperp Sc.p (F (n - 1 - i)).2) x
      - dd Ltr.s.vec (dd Ltr.s.vec (F (n - 1 - i)).2) x * PsiS Sc L.kinv (dperp Sc.p (F i).2) x)

/-- The fast transport part of `U4` on corrections: the same sum as in `U4W`, over `i < n - 1`, with
the correction `calZ` of level `n - 1 - i` in place of the vorticity. -/
@[expose] def U4Z (Sc : Scales) (L : LayerCoeffFns) (F : ℕ → Pair) (n : ℕ) : P3 → ℝ :=
  fun x ↦ ∑ i ∈ Finset.range (n - 1), Sc.N *
    (dd Ltr.s.vec (PsiS Sc L.kinv (F i).2) x * dperp Sc.p (calZ Sc L F (n - 1 - i)) x
      - dd Ltr.s.vec (calZ Sc L F (n - 1 - i)) x * PsiS Sc L.kinv (dperp Sc.p (F i).2) x)

/-- The fast transport term of the vorticity source, `U4W + U4Z`. -/
@[expose] def U4 (Sc : Scales) (L : LayerCoeffFns) (F : ℕ → Pair) (n : ℕ) : P3 → ℝ :=
  fun x ↦ U4W Sc L F n x + U4Z Sc L F n x

/-- The slow transport term of the vorticity source: the slow brackets `brA` of the stream functions
of the earlier levels with the `s` derivatives of the vorticities and with the corrections `calZ`.
-/
@[expose] def U5 (Sc : Scales) (L : LayerCoeffFns) (F : ℕ → Pair) (n : ℕ) : P3 → ℝ :=
  fun x ↦ (∑ i ∈ Finset.range (n - 1),
      brA (PsiS Sc L.kinv (F i).2) (dd Ltr.s.vec (F (n - 1 - 1 - i)).2) x)
    + ∑ i ∈ Finset.range (n - 1 - 1), brA (PsiS Sc L.kinv (F i).2) (calZ Sc L F (n - 1 - 1 - i)) x

/-- The vorticity source of level `n`, `U1 + U2 + U3 + U4 + U5`. -/
@[expose] def Stomega (Sc : Scales) (L : LayerCoeffFns) (F : ℕ → Pair) (n : ℕ) : P3 → ℝ :=
  fun x ↦ U1 Sc L F n x + U2 Sc L F n x + U3 Sc L F n x + U4 Sc L F n x + U5 Sc L F n x

/-- `U3` agrees by definition with the framework term `LevelData.U3` for the coefficients `e1t`. -/
theorem U3_eq (C : LevelData) (L : LayerCoeffFns) (F : ℕ → Pair) (n : ℕ) :
    U3 C.S L F n = C.U3 L.e1t F n := by rfl

/-- `U1` agrees by definition with `LeafU1Aux.termU1`, whose leaf bound is proved there. -/
theorem U1_eq (C : LevelData) (L : LayerCoeffFns) (F : ℕ → Pair) (n : ℕ) :
    U1 C.S L F n = LeafU1Aux.termU1 C L.kinv L.cp F n := by rfl

/-- `U4` agrees with `LeafU4Aux.termU4` once the correction `C.calZ` of the level data is the `calZ`
of these coefficients. -/
theorem U4_eq (C : LevelData) (L : LayerCoeffFns) (F : ℕ → Pair) (n : ℕ)
    (h : C.calZ = calZ C.S L) : U4 C.S L F n = LeafU4Aux.termU4 C L.kinv F n := by
  funext x
  simp only [U4, U4W, U4Z, LeafU4Aux.termU4, LeafU4Aux.termU4W, LeafU4Aux.termU4Z, h]
  rfl

/-- `U2` agrees by definition with `LeafU2Aux.termU2`, whose leaf bound is proved there. -/
theorem U2_eq (C : LevelData) (L : LayerCoeffFns) (F : ℕ → Pair) (n : ℕ) :
    U2 C.S L F n = LeafU2Aux.termU2 C L.Cm L.kinv F n := by rfl

/-- `U5` agrees with `LeafU5Aux.termU5` once the correction `C.calZ` of the level data is the `calZ`
of these coefficients. -/
theorem U5_eq (C : LevelData) (L : LayerCoeffFns) (F : ℕ → Pair) (n : ℕ)
    (h : C.calZ = calZ C.S L) : U5 C.S L F n = LeafU5Aux.termU5 C L.kinv F n := by
  funext x
  simp only [U5, LeafU5Aux.termU5, LeafU5Aux.termU5W, LeafU5Aux.termU5Z, h]
  rfl

end AffineCore.Construction.Cascade
