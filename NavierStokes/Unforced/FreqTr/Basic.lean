/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Base.Realization
public import PDE.Analysis.Complex.Definitions

/-!
# The space of divergence-free symbols and its operators on the Fourier side

A velocity field `f` on `ℝ³` is represented by its symbol `g(ξ) = 2π|ξ| f̂(ξ)`, so that the `L²`
norm of `g` is `‖∇f‖_{L²}`. The symbols form the space `Breakdown.Freq.X`, which is
`Breakdown.Freq.Sig`: the closed real subspace of `L²(ℝ³; ℂ³)` with `g(-ξ) = conj g(ξ)` (the field
is real) and no component along `ξ` (the field is divergence free). On it we define the heat flow,
the dilation, the rotations, the embedding `Breakdown.Freq.embedX`, the velocity in `L⁶` and the
bilinear term `Breakdown.Freq.bilinX`. `NavierStokes.Unforced.FreqTr.Statements` states their
properties as propositions.

## Motivation

On which Hilbert space, and with which operators, are the Navier–Stokes equations written as an
abstract mild problem? This module fixes the concrete model on the Fourier side. It serves the
realization of the equations (step 1 of the chain, from a profile to an orbit;
question `unforced`). Every headline chain reaches the module.

## The idea

A velocity field `f` on `ℝ³` is represented by the symbol `g(ξ) = 2π|ξ| f̂(ξ)`, so that the `L²`
norm of `g` is `‖∇f‖_{L²}`. The space `X` is the closed real subspace `Sig` of `L²(ℝ³; ℂ³)` of
symbols with `g(-ξ) = conj g(ξ)` (the field is real) and with no component along `ξ` (the field
is divergence free). Operators on symbols are written with `fieldOp A F`, which sends `g` to
`ξ ↦ F ξ (g (A ξ))`. With it the module defines the heat flow (multiplication by
`exp(-4π² t |ξ|²)`), the dilation, the action of a linear isometry, the embedding of a field,
its derivatives, its velocity in `L⁶`, and the bilinear term. The bilinear term is defined by
duality: `⟨bilinX τ u v, ψ⟩ = -½ (T(u, v, Φ) + T(v, u, Φ))`, where `T(u, v, w) = ∫ (u·∇)v · w`
and `Φ = phiX τ ψ` is the field with Fourier transform `2π|ξ| exp(-4π² τ |ξ|²) ψ(ξ)`. Formally
it stands for `-½ e^{τΔ} P ((u·∇)v + (v·∇)u)`, with `P` the projection on divergence-free
fields. Several objects (`fieldOp`, `velocity`, `bilinX`, `rotX`) are picked by choice when an
object with the required property exists, and have a default value otherwise (zero, or the
identity for `rotX`). The other modules of the folder prove that they exist.

## Main results

Apart from one lemma and the basic lemmas of its last section, the module has definitions only.

* **definition** `Breakdown.Freq.Sig`, `Breakdown.Freq.X`: the closed real subspace of
  `L²(ℝ³; ℂ³)` of symbols `g` with `g(-ξ) = conj g(ξ)` and with zero component along `ξ`; `X`
  is a second name for it.
* **definition** `Breakdown.Freq.fieldOp`: the operator `g ↦ (ξ ↦ F ξ (g (A ξ)))` on `L²`, if a
  bounded operator with this formula exists (`Breakdown.Freq.IsRealizedBy`), and zero otherwise.
* **definition** `Breakdown.Freq.heatX`, `Breakdown.Freq.dilX`, `Breakdown.Freq.rotX`: on `X`,
  the heat flow, the dilation `g ↦ (√μ)⁻¹ g(ξ/√μ)` and the action of a linear isometry of `ℝ³`.
* **definition** `Breakdown.Freq.embedX`: the symbol `∑ₖ (-i ξₖ/|ξ|) F(∂ₖf)(ξ)` of a field `f`,
  which is `2π|ξ| f̂(ξ)` when `f` has a Fourier transform; zero if this symbol is not in `Sig`.
* **definition** `Breakdown.Freq.velocity`, `Breakdown.Freq.partialX`: the velocity in `L⁶` and
  the partial derivatives in `L²` of the field of a symbol. The velocity is a continuous linear
  map that sends the symbol of each test field to that field (`Breakdown.Freq.VelocitySpec`),
  if such a map exists.
* **definition** `Breakdown.Freq.trilinear`, `Breakdown.Freq.bilinForm`, `Breakdown.Freq.bilinX`:
  the form `T(u, v, w) = ∫ (u·∇)v · w`, the form `-½ (T(u, v, Φ) + T(v, u, Φ))`, and the bounded
  bilinear map that represents it for `τ > 0` (`Breakdown.Freq.BilinSpec`), if one exists.
* **definition** `Breakdown.Freq.IsSspOf`, `Breakdown.Freq.IsHalfSspOf`: `ψ = 4π²|ξ|² χ`, and
  `h = 2π|ξ| g`, almost everywhere; in physical space `ψ = -Δχ` and `h = (-Δ)^{1/2} g`.
* **definition** `Breakdown.Freq.testSpan`: the span in `X` of the symbols of test fields
  (smooth, compactly supported, divergence free).
* **general lemma** `Breakdown.Freq.isClosed_sig`: `Sig` is closed in `L²`.

There are 34 further definitions and instances: the spaces `L2C`, `L2R`, `L6R`, the multipliers,
the maps between real and complex fields, and `negSsp φ = -Δφ`. The library writes `Ssp` for
the sum of the second partial derivatives (the Laplacian) and `freqTr` for the Fourier
transform.

* **definition** `Breakdown.Freq.Internal.scaleOp`; **general lemma**
  `Breakdown.Freq.toLpOrZero_coe`, `Breakdown.Freq.norm_freqVec`,
  `Breakdown.Freq.negSsp_isTestField`, `Breakdown.Freq.inner_freqVec`,
  `Breakdown.Freq.conjVec_conjVec` and 70 more, in the last section of the file: definitions and
  basic facts that several modules use. Each has its own docstring.


## Relations

The module imports `NavierStokes.Unforced.Base.Realization`, which defines the test fields
`Breakdown.IsTestField` and the fields with decay `Breakdown.IsDecayField`.
`NavierStokes.Unforced.FreqTr.Statements` states the properties of these objects as propositions,
the other modules of the folder prove them, and `NavierStokes.Unforced.FreqTr.Realization` builds
`Breakdown.Freq.realization` from them. The definitions are used in many folders of the
library (`Breakdown.Freq.X` in 352 other modules).

## What stays open

Apart from the basic lemmas of the last section, nothing is claimed here: the rest only defines. A
definition by choice has content only once the matching existence statement is proved, which
`NavierStokes.Unforced.FreqTr.Realization` does for each of them. -/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Freq

open scoped Classical

abbrev L2C := Lp (α := Space) Coef 2

abbrev L2R := Lp (α := Space) Space 2

instance factOneLeSix : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩

abbrev L6R := Lp (α := Space) Space 6

def toLpOrZero {F : Type*} [NormedAddCommGroup F] (p : ℝ≥0∞) (f : Space → F) :
    Lp (α := Space) F p :=
  if h : MemLp f p volume then h.toLp f else 0

def complexifyVec : Space →L[ℝ] Coef :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 (fun i => ((z i : ℝ) : ℂ))
      map_add' := fun a b => by ext i; simp
      map_smul' := fun c a => by ext i; simp }

def realVec : Coef →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 (fun i => (z i).re)
      map_add' := fun a b => by ext i; simp
      map_smul' := fun c a => by ext i; simp }

def conjVec : Coef →L[ℝ] Coef :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 (fun i => star (z i))
      map_add' := fun a b => by ext i; simp
      map_smul' := fun c a => by ext i; simp }

def cmul (c : ℂ) : Coef →L[ℝ] Coef :=
  (c • ContinuousLinearMap.id ℂ Coef).restrictScalars ℝ

def complexify : L2R →L[ℝ] L2C := ContinuousLinearMap.compLpL 2 volume complexifyVec

def realPart : L2C →L[ℝ] L2R := ContinuousLinearMap.compLpL 2 volume realVec

def freqTrL2 : L2C ≃ₗᵢ[ℂ] L2C := Lp.fourierTransformₗᵢ Space Coef

def freqTrR : L2C →L[ℝ] L2C :=
  (freqTrL2.toContinuousLinearEquiv : L2C →L[ℂ] L2C).restrictScalars ℝ

def freqTrInvR : L2C →L[ℝ] L2C :=
  (freqTrL2.symm.toContinuousLinearEquiv : L2C →L[ℂ] L2C).restrictScalars ℝ

def toPhys : L2C →L[ℝ] L2R := realPart ∘L freqTrInvR

def IsRealizedBy (T : L2C →L[ℝ] L2C) (A : Space → Space) (F : Space → Coef →L[ℝ] Coef) :
    Prop :=
  ∀ f : L2C, (T f : Space → Coef) =ᵐ[volume] fun ξ => F ξ (f (A ξ))

/-- The operator `g ↦ (ξ ↦ F ξ (g (A ξ)))` on `L²`, if a bounded operator with this formula exists
(`Breakdown.Freq.IsRealizedBy`), and zero otherwise. -/
def fieldOp (A : Space → Space) (F : Space → Coef →L[ℝ] Coef) : L2C →L[ℝ] L2C :=
  if h : ∃ T, IsRealizedBy T A F then h.choose else 0

def freqVec (ξ : Space) : Coef := complexifyVec ξ

def longitudinal (ξ : Space) : Coef →L[ℝ] Coef :=
  ((‖ξ‖ ^ 2)⁻¹ : ℝ) •
    ((ContinuousLinearMap.smulRight (innerSL ℂ (freqVec ξ)) (freqVec ξ)).restrictScalars ℝ)

def reflConj : L2C →L[ℝ] L2C := fieldOp (fun ξ => -ξ) (fun _ => conjVec)

/-- The space of symbols: the `g` in `L²(ℝ³; ℂ³)` with `g(-ξ) = conj g(ξ)` and no component along
`ξ`. It is defined as the set of `g` in `L2C` with `reflConj g = g` and
`fieldOp id longitudinal g = 0`, a real subspace that is closed by `isClosed_sig`. The first
condition says that the field of the symbol is real and the second that it is divergence free, and
`X` is a second name for this space. -/
def Sig : Submodule ℝ L2C :=
  LinearMap.ker ((reflConj - ContinuousLinearMap.id ℝ L2C : L2C →L[ℝ] L2C) : L2C →ₗ[ℝ] L2C) ⊓
    LinearMap.ker ((fieldOp id longitudinal : L2C →L[ℝ] L2C) : L2C →ₗ[ℝ] L2C)

/-- `Sig` is closed in `L²`. -/
theorem isClosed_sig : IsClosed (Sig : Set L2C) :=
  (ContinuousLinearMap.isClosed_ker _).inter (ContinuousLinearMap.isClosed_ker _)

instance : CompleteSpace Sig := isClosed_sig.completeSpace_coe

abbrev X := Sig

def restrictX (T : L2C →L[ℝ] L2C) : X →L[ℝ] X :=
  if h : ∀ x ∈ Sig, T x ∈ Sig then (T ∘L Sig.subtypeL).codRestrict Sig (fun x => h x x.2) else 0

def heatFactor (t : ℝ) (ξ : Space) : ℝ := Real.exp (-(4 * π ^ 2 * max t 0 * ‖ξ‖ ^ 2))

def heatL2 (t : ℝ) : L2C →L[ℝ] L2C :=
  fieldOp id (fun ξ => heatFactor t ξ • ContinuousLinearMap.id ℝ Coef)

def heatX (t : ℝ) : X →L[ℝ] X := restrictX (heatL2 t)

def dilL2 (μ : ℝ) : L2C →L[ℝ] L2C :=
  fieldOp (fun ξ => (Real.sqrt μ)⁻¹ • ξ) (fun _ => (Real.sqrt μ)⁻¹ • ContinuousLinearMap.id ℝ Coef)

def dilX (μ : ℝ) : X →L[ℝ] X := if 0 < μ then restrictX (dilL2 μ) else 0

def rotC (R : Space ≃ₗᵢ[ℝ] Space) : Coef →L[ℝ] Coef :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 (fun i => ∑ j : Fin 3, ((R (unitVector j) i : ℝ) : ℂ) * z j)
      map_add' := fun a b => by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c a => by ext i; simp [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring) }

def rotL2 (R : Space ≃ₗᵢ[ℝ] Space) : L2C →L[ℝ] L2C := fieldOp (fun ξ => R.symm ξ) (fun _ => rotC R)

def rotX (R : Space ≃ₗᵢ[ℝ] Space) : X ≃ₗᵢ[ℝ] X :=
  if h : ∃ E : X ≃ₗᵢ[ℝ] X, ∀ x, (E x : L2C) = rotL2 R x then h.choose else LinearIsometryEquiv.refl ℝ X

def gradSymbol (k : Fin 3) (ξ : Space) : ℂ := -(Complex.I * ((ξ k : ℝ) : ℂ) / ((‖ξ‖ : ℝ) : ℂ))

def derivSymbol (j : Fin 3) (ξ : Space) : ℂ := Complex.I * ((ξ j : ℝ) : ℂ) / ((‖ξ‖ : ℝ) : ℂ)

def partialField (f : Space → Space) (k : Fin 3) : Space → Space := fun x => fderiv ℝ f x (unitVector k)

def ofGrad (f : Space → Space) : L2C :=
  ∑ k : Fin 3, fieldOp id (fun ξ => cmul (gradSymbol k ξ)) (freqTrR (complexify (toLpOrZero 2 (partialField f k))))

/-- The embedding of a field `f` into `X`: its symbol `ofGrad f`, or zero when the symbol is not in
`Sig`. The symbol is `∑ₖ (-i ξₖ/|ξ|) F(∂ₖf)(ξ)`, with `F` the Fourier transform on `L²`, and it
equals `2π|ξ| f̂(ξ)` for a smooth divergence-free `f` with `f` and its first derivatives in `L²`.
The statements `EmbedMem` and `EmbedNorm` say that for a smooth divergence-free field with decay the
symbol is in `Sig` and has norm `‖∇f‖_{L²}`. -/
def embedX (f : Space → Space) : X := if h : ofGrad f ∈ Sig then ⟨ofGrad f, h⟩ else 0

def partialX (j : Fin 3) : X →L[ℝ] L2R :=
  toPhys ∘L fieldOp id (fun ξ => cmul (derivSymbol j ξ)) ∘L Sig.subtypeL

def VelocitySpec (V : X →L[ℝ] L6R) : Prop :=
  ∀ φ, IsTestField φ → V (embedX φ) = toLpOrZero 6 φ

/-- The field of an element of `X`, as a continuous linear map from `X` to `L⁶(ℝ³; ℝ³)`. It is
picked by choice among the maps `V` with `VelocitySpec V`, that is `V (embedX φ) = toLpOrZero 6 φ`
for every test field `φ`, and it is zero if no such map exists. The trilinear form `trilinear` is
written with it, and `velocity_spec` shows that it satisfies `VelocitySpec` once `VelocityExists`
holds. -/
def velocity : X →L[ℝ] L6R := if h : ∃ V, VelocitySpec V then h.choose else 0

def phiFactor (τ : ℝ) (ξ : Space) : ℝ := 2 * π * ‖ξ‖ * Real.exp (-(4 * π ^ 2 * τ * ‖ξ‖ ^ 2))

def phiX (τ : ℝ) : X →L[ℝ] L2R :=
  toPhys ∘L fieldOp id (fun ξ => phiFactor τ ξ • ContinuousLinearMap.id ℝ Coef) ∘L Sig.subtypeL

def trilinear (u v : X) (w : Space → Space) : ℝ :=
  ∫ x, ∑ j : Fin 3, (velocity u : Space → Space) x j * inner ℝ ((partialX j v : Space → Space) x) (w x)

def bilinForm (τ : ℝ) (u v ψ : X) : ℝ :=
  -(1 / 2 : ℝ) * (trilinear u v (phiX τ ψ) + trilinear v u (phiX τ ψ))

def BilinSpec (τ : ℝ) (B : X →L[ℝ] X →L[ℝ] X) : Prop :=
  ∀ u v ψ, inner ℝ (B u v) ψ = bilinForm τ u v ψ

/-- The bilinear term of the equations on `X`, defined by duality for `τ > 0`. It is picked by
choice among the bounded bilinear maps `B` with `BilinSpec τ B`, that is
`⟨B u v, ψ⟩ = -½ (T(u, v, Φ) + T(v, u, Φ))` with `T = trilinear` and `Φ = phiX τ ψ`, and it is zero
if `τ ≤ 0` or no such map exists. Formally it stands for `-½ e^{τΔ} P ((u·∇)v + (v·∇)u)`, with `P`
the projection on divergence-free fields, and `Breakdown.Freq.frameOf` takes it as the field `K` of
the framework. -/
def bilinX (τ : ℝ) : X →L[ℝ] X →L[ℝ] X := if h : 0 < τ ∧ ∃ B, BilinSpec τ B then h.2.choose else 0

def negSsp (φ : Space → Space) : Space → Space := fun x => -sumSecondPartialsAt φ x

def sspFactor (ξ : Space) : ℝ := 4 * π ^ 2 * ‖ξ‖ ^ 2

def IsSspOf (χ ψ : X) : Prop := ∀ᵐ ξ ∂volume, (ψ : L2C) ξ = sspFactor ξ • (χ : L2C) ξ

def IsHalfSspOf (g h : X) : Prop := ∀ᵐ ξ ∂volume, (h : L2C) ξ = (2 * π * ‖ξ‖) • (g : L2C) ξ

/-- The span in `X` of the symbols of test fields (smooth, compactly supported, divergence free). -/
def testSpan : Submodule ℝ X := Submodule.span ℝ {x | ∃ φ, IsTestField φ ∧ embedX φ = x}

end Breakdown.Freq

/-! ### Lemmas shared by several modules -/

namespace Breakdown.FarField.Internal

open MeasureTheory Set Real Filter in
open scoped ENNReal Nat in
/-- Coordinatewise conjugation on `ℂ³` is conjugate linear: for `c` in `ℂ` and `z` in `ℂ³`,
`conjVec (c • z) = starRingEnd ℂ c • conjVec z`, where `starRingEnd ℂ c` is the conjugate of
`c`. -/
theorem conjVec_smul (c : ℂ) (z : Coef) : Freq.conjVec (c • z) = (starRingEnd ℂ c) • Freq.conjVec z := by
  ext i
  simp [Freq.conjVec]

end Breakdown.FarField.Internal

namespace Breakdown.Freq

open MeasureTheory Filter in
open scoped ContDiff ENNReal Topology in
/-- For `f` in `L²(ℝ³; ℝ³)` and `G : ℝ³ → ℝ³` in `L²`, the integral of `inner ℝ (f z) (G z)` over
`ℝ³` equals the `L²` inner product of `f` with `toLpOrZero 2 G`. That class agrees with `G`
almost everywhere. -/
theorem integral_inner_eq (f : L2R) {G : Breakdown.Space → Breakdown.Space} (hG : MemLp G 2 volume) :
    ∫ z, inner ℝ ((f : Breakdown.Space → Breakdown.Space) z) (G z) = inner ℝ f (Freq.toLpOrZero 2 G) := by
  rw [L2.inner_def]
  have h : (Freq.toLpOrZero 2 G : Breakdown.Space → Breakdown.Space) =ᵐ[volume] G := by
    unfold Freq.toLpOrZero
    rw [dite_eq_left hG]
    exact hG.coeFn_toLp
  refine integral_congr_ae ?_
  filter_upwards [h] with z hz
  rw [hz]

open MeasureTheory Filter Set in
open scoped ENNReal Topology Real in
/-- The factor `phiFactor t` is even in `ξ`: `phiFactor t (-ξ) = phiFactor t ξ` for every real `t`
and every `ξ` in `ℝ³`. -/
theorem phiFactor_neg (t : ℝ) (ξ : Space) : phiFactor t (-ξ) = phiFactor t ξ := by
  simp only [phiFactor, norm_neg]

open MeasureTheory Filter Topology in
/-- For `x`, `k`, `k'` in `X`, if `IsHalfSspOf x k` and `IsHalfSspOf x k'`, that is, `k` and `k'`
are both almost everywhere `ξ ↦ (2 * π * ‖ξ‖) • x ξ`, then `k = k'`. Two elements of `L²` that
agree almost everywhere are equal. -/
theorem halfSsp_unique (x k k' : X) (h : IsHalfSspOf x k)
    (h' : IsHalfSspOf x k') : k = k' := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [h, h'] with ξ h1 h2
  rw [h1, h2]

open MeasureTheory Real Filter in
open scoped ContDiff ENNReal Topology in
/-- For every `F` in `L²(ℝ³; ℂ³)`, `‖F‖ ^ 2 = ∫ ξ, ‖F ξ‖ ^ 2`. The square of the norm is the real
inner product of `F` with itself, which is the integral of the pointwise inner products. -/
theorem l2_norm_sq (F : L2C) : ‖F‖ ^ 2 = ∫ ξ, ‖(F : Space → Coef) ξ‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

open MeasureTheory Set Real in
open scoped ENNReal in
/-- For every `f` in `L²(ℝ³; ℝ³)`, `‖f‖ ^ 2 = ∫ ξ, ‖f ξ‖ ^ 2`. The square of the norm is the inner
product of `f` with itself, which is the integral of the pointwise inner products. -/
theorem l2R_norm_sq (f : L2R) : ‖f‖ ^ 2 = ∫ ξ, ‖f ξ‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1
  ext ξ
  exact real_inner_self_eq_norm_sq _

section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

/-- For a smooth vector field `φ` on `ℝ³`, `negSsp φ`, which is minus the sum over `j` of the second
derivative of `φ` taken twice along `unitVector j`, is minus the sum of the iterated partial
derivatives: `negSsp φ x = -∑ j, partialField (partialField φ j) j x`. For a smooth field the
second derivative along two vectors is an iterated directional derivative. -/
theorem negSsp_eq {φ : Space → Space} (hφ : ContDiff ℝ ∞ φ) :
    negSsp φ = fun x => -∑ j : Fin 3, partialField (partialField φ j) j x := by
  funext x
  simp only [negSsp, sumSecondPartialsAt, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← fderiv_dir_eq hφ]
  rfl

/-- For a smooth vector field `g` on `ℝ³` and indices `j`, `k`, partial derivatives commute:
`partialField (partialField g j) k = partialField (partialField g k) j`. By the symmetry of the
second derivative. -/
theorem partial_comm {g : Space → Space} (hg : ContDiff ℝ ∞ g) (j k : Fin 3) :
    partialField (partialField g j) k = partialField (partialField g k) j := by
  funext x
  show fderiv ℝ (fun y => fderiv ℝ g y (unitVector j)) x (unitVector k) =
    fderiv ℝ (fun y => fderiv ℝ g y (unitVector k)) x (unitVector j)
  rw [fderiv_dir_eq hg, fderiv_dir_eq hg]
  exact (hg.contDiffAt.isSymmSndFDerivAt
    (by simp only [minSmoothness_of_isRCLikeNormedField]; norm_cast)).eq _ _

/-- For a smooth vector field `g` on `ℝ³` and each index `k`, the partial derivative
`partialField g k`, which is `x ↦ fderiv ℝ g x (unitVector k)`, is smooth. -/
theorem smooth_partial {g : Space → Space} (hg : ContDiff ℝ ∞ g) (k : Fin 3) :
    ContDiff ℝ ∞ (partialField g k) :=
  (contDiff_infty_iff_fderiv.1 hg).2.clm_apply contDiff_const

/-- For `τ > 0` and every `ξ` in `ℝ³`, the operator
`phiFactor τ ξ • ContinuousLinearMap.id ℝ Coef` on `ℂ³` has norm at most `1 + 1 / τ`. With
`s = 2 * π * ‖ξ‖`, it suffices that `s ≤ (1 + 1 / τ) * exp (τ * s ^ 2)`, which follows from
`x + 1 ≤ exp x` and `s ≤ s ^ 2 + 1`. -/
theorem norm_phiFactor_smul_le {τ : ℝ} (hτ : 0 < τ) (ξ : Space) :
    ‖Freq.phiFactor τ ξ • ContinuousLinearMap.id ℝ Coef‖ ≤ 1 + 1 / τ := by
  refine (norm_smul_le _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)).trans ?_
  have hp : 0 ≤ Freq.phiFactor τ ξ := by unfold Freq.phiFactor; positivity
  rw [mul_one, Real.norm_eq_abs, abs_of_nonneg hp]
  unfold Freq.phiFactor
  have he := Real.add_one_le_exp (4 * π ^ 2 * τ * ‖ξ‖ ^ 2)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have h1 : (1 + 1 / τ) * (4 * π ^ 2 * τ * ‖ξ‖ ^ 2 + 1) =
      4 * π ^ 2 * τ * ‖ξ‖ ^ 2 + 1 + (2 * π * ‖ξ‖) ^ 2 + 1 / τ := by
    field_simp
    ring
  have h2 : 2 * π * ‖ξ‖ ≤ (1 + 1 / τ) * (4 * π ^ 2 * τ * ‖ξ‖ ^ 2 + 1) := by
    rw [h1]
    have : 0 ≤ 1 / τ := by positivity
    nlinarith [sq_nonneg (2 * π * ‖ξ‖ - 1)]
  calc 2 * π * ‖ξ‖ ≤ (1 + 1 / τ) * (4 * π ^ 2 * τ * ‖ξ‖ ^ 2 + 1) := h2
    _ ≤ (1 + 1 / τ) * Real.exp (4 * π ^ 2 * τ * ‖ξ‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left he; positivity

/-- The complexification of a vector `z` of `ℝ³` has the same norm: `‖complexifyVec z‖ = ‖z‖`. -/
theorem norm_complexifyVec_eq (z : Space) : ‖complexifyVec z‖ = ‖z‖ := by
  simp [EuclideanSpace.norm_eq, complexifyVec]

/-- For every `F : MildFramework X` and every `μ > 0`, the dilation `F.D μ` has operator norm at
most `μ ^ (1 / 4)`. The structure requires `‖F.D μ u‖ = μ ^ (1 / 4) * ‖u‖` for every `u`. -/
theorem norm_dil_le (F : MildFramework X) {μ : ℝ} (hμ : 0 < μ) : ‖F.D μ‖ ≤ μ ^ (1 / 4 : ℝ) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg hμ.le _) fun u => (F.D_norm μ hμ u).le

/-- The map `longitudinal ξ` on `ℂ³` commutes with multiplication by a complex number: for `ξ` in
`ℝ³`, `c` in `ℂ` and `w` in `ℂ³`, `longitudinal ξ (c • w) = c • longitudinal ξ w`. -/
theorem longitudinal_smul_comm (ξ : Space) (c : ℂ) (w : Coef) :
    longitudinal ξ (c • w) = c • longitudinal ξ w := by
  show ((‖ξ‖ ^ 2)⁻¹ : ℝ) • (inner ℂ (freqVec ξ) (c • w) • freqVec ξ) =
    c • (((‖ξ‖ ^ 2)⁻¹ : ℝ) • (inner ℂ (freqVec ξ) w • freqVec ξ))
  rw [inner_smul_right, mul_smul, smul_comm ((‖ξ‖ ^ 2)⁻¹ : ℝ) c]

/-- For every real `τ` and every `ξ` in `ℝ³`, the heat factor
`heatFactor τ ξ = exp (-(4 * π ^ 2 * max τ 0 * ‖ξ‖ ^ 2))` is at most one, because the exponent
is nonpositive. -/
theorem heatFactor_le_one (τ : ℝ) (ξ : Space) : heatFactor τ ξ ≤ 1 := by
  unfold heatFactor
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by have := le_max_right τ 0; positivity))

/-- For every real `t` and every `ξ` in `ℝ³`, the heat factor
`heatFactor t ξ = exp (-(4 * π ^ 2 * max t 0 * ‖ξ‖ ^ 2))` is positive. -/
theorem heatFactor_pos (t : ℝ) (ξ : Space) : 0 < heatFactor t ξ := Real.exp_pos _

/-- For every real `t`, the heat factor `ξ ↦ heatFactor t ξ` is continuous on `ℝ³`. -/
theorem continuous_heatFactor (t : ℝ) : Continuous (heatFactor t) := by
  unfold heatFactor; fun_prop

/-- For every real `t` and every `ξ` in `ℝ³`, `|heatFactor t ξ| ≤ 1`. The heat factor is the
exponential of a nonpositive number. -/
theorem heatFactor_le (t : ℝ) (ξ : Space) : |heatFactor t ξ| ≤ 1 := by
  unfold heatFactor
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
  positivity

/-- For every `A : ℝ³ → ℝ³` and every family `F` of real-linear maps of `ℂ³` indexed by `ℝ³`, either
`fieldOp A F = 0` or `IsRealizedBy (fieldOp A F) A F`: for every `f` in `L²(ℝ³; ℂ³)`,
`fieldOp A F f` equals `ξ ↦ F ξ (f (A ξ))` almost everywhere. These are the two cases of the
definition of `fieldOp`. -/
theorem fieldOp_cases (A : Space → Space) (F : Space → Coef →L[ℝ] Coef) :
    fieldOp A F = 0 ∨ IsRealizedBy (fieldOp A F) A F := by
  unfold fieldOp
  split_ifs with h
  · exact Or.inr h.choose_spec
  · exact Or.inl rfl

/-- For a decay field `f` (`IsDecayField f`) and each index `k`, the partial derivative
`partialField f k`, which is `x ↦ fderiv ℝ f x (unitVector k)`, is in `L²` on `ℝ³`. It is
continuous and bounded by `C / (1 + ‖x‖) ^ 2`, whose square is integrable on `ℝ³`. -/
theorem memLp_partialField {f : Space → Space} (hf : IsDecayField f) (k : Fin 3) :
    MemLp (Freq.partialField f k) 2 volume := by
  obtain ⟨hcd, -, C, hC⟩ := hf
  have hcont : Continuous (Freq.partialField f k) :=
    (hcd.continuous_fderiv (by simp)).clm_apply continuous_const
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  have hint := (integrable_one_add_norm (μ := (volume : Measure Space)) (r := 4)
    (by rw [finrank_euclideanSpace_fin]; norm_num)).const_mul (C ^ 2)
  refine hint.mono' (hcont.norm.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  have hpos : 0 < 1 + ‖x‖ := by positivity
  have hb : ‖Freq.partialField f k x‖ ≤ C / (1 + ‖x‖) ^ 2 := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [show ‖unitVector k‖ = 1 by simp [unitVector], mul_one]
    exact (hC x).2
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg hpos.le,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc ‖Freq.partialField f k x‖ ^ 2 ≤ (C / (1 + ‖x‖) ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = C ^ 2 * ((1 + ‖x‖) ^ 4)⁻¹ := by field_simp

/-- For each index `k` and every `ξ` in `ℝ³`, `‖gradSymbol k ξ‖ ≤ 1`. The norm is `|ξ k| / ‖ξ‖`,
and `|ξ k| ≤ ‖ξ‖`. -/
theorem gradSymbol_norm_le (k : Fin 3) (ξ : Space) : ‖gradSymbol k ξ‖ ≤ 1 := by
  simp only [gradSymbol, norm_neg, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_norm]
  exact div_le_one_of_le₀ (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ k) (norm_nonneg _)

/-- For each index `k`, the symbol `gradSymbol k`, which is `ξ ↦ -(I * ξ k / ‖ξ‖)`, is a measurable
function from `ℝ³` to `ℂ`. -/
theorem measurable_gradSymbol (k : Fin 3) : Measurable (gradSymbol k) := by
  unfold gradSymbol; fun_prop

/-- If `f : ℝ³ → F`, with values in a normed group `F`, is in `Lᵖ`, then `toLpOrZero p f` is the
class of `f` in `Lᵖ`: `toLpOrZero p f = h.toLp f`. -/
theorem toLpOrZero_eq {F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞} {f : Space → F}
    (h : MemLp f p volume) : toLpOrZero p f = h.toLp f := by
  unfold toLpOrZero; rw [dite_eq_left h]

/-- The form `trilinear u v w` is homogeneous in `w`: for `u`, `v` in `X`, a real `c` and a field
`w` on `ℝ³`, `trilinear u v (c • w) = c * trilinear u v w`. The constant comes out of the
inner product, of the sum over the three indices and of the integral. -/
theorem tri_smul (u v : X) (c : ℝ) (w : Space → Space) :
    trilinear u v (c • w) = c * trilinear u v w := by
  unfold trilinear
  rw [← integral_const_mul]
  congr 1
  funext x
  simp only [Pi.smul_apply, inner_smul_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- The family `cmul` is `fun c => c • (ContinuousLinearMap.id ℂ Coef).restrictScalars ℝ`:
multiplication by the complex number `c` commutes with restriction of scalars to `ℝ`. -/
theorem cmul_eq : cmul = fun c : ℂ => c • ((ContinuousLinearMap.id ℂ Coef).restrictScalars ℝ) := by
  funext c; ext z; simp [cmul]

end

section

open MeasureTheory Set Real
open scoped ENNReal ContDiff FourierTransform

/-- For `a` in `ℝ³` and `b` in `ℂ³`, the real inner product of `complexifyVec a` with `b` equals
the inner product of `a` with `realVec b`, the coordinatewise real part of `b`. -/
theorem inner_complexifyVec (a : Space) (b : Coef) :
    inner ℝ (complexifyVec a) b = inner ℝ a (realVec b) := by
  simp [complexifyVec, realVec, PiLp.inner_apply, Complex.inner]

/-- For every `ξ` in `ℝ³`, the complexified vector `freqVec ξ` in `ℂ³` has the same norm:
`‖freqVec ξ‖ = ‖ξ‖`. -/
theorem norm_freqVec (ξ : Space) : ‖freqVec ξ‖ = ‖ξ‖ := by
  simp [EuclideanSpace.norm_eq, freqVec, complexifyVec]

/-- The family `ξ ↦ longitudinal ξ` of real-linear maps of `ℂ³`, where `longitudinal ξ` sends `z` to
`(‖ξ‖ ^ 2)⁻¹ • (inner ℂ (freqVec ξ) z • freqVec ξ)`, is almost everywhere strongly measurable on
`ℝ³`. It is a measurable scalar function times a continuous family of linear maps. -/
theorem aesm_longitudinal : AEStronglyMeasurable longitudinal volume := by
  have hL : Continuous fun ξ : Breakdown.Space =>
      ((ContinuousLinearMap.smulRight (innerSL ℂ (Freq.freqVec ξ)) (Freq.freqVec ξ)).restrictScalars ℝ :
        Coef →L[ℝ] Coef) :=
    continuous_clm_apply.2 fun z => by
      show Continuous fun ξ : Breakdown.Space => inner ℂ (Freq.freqVec ξ) z • Freq.freqVec ξ
      have hv : Continuous Freq.freqVec := complexifyVec.continuous
      fun_prop
  have hm : Measurable fun ξ : Breakdown.Space => ((‖ξ‖ ^ 2)⁻¹ : ℝ) := by fun_prop
  exact hm.aestronglyMeasurable.smul hL.aestronglyMeasurable

/-- For every `ξ` in `ℝ³` and every `w` in `ℂ³`, the complex inner product of `freqVec ξ` with `w`
is `inner ℂ (freqVec ξ) w = ∑ i, (ξ i : ℂ) * w i`. -/
theorem inner_freqVec (ξ : Space) (w : Coef) :
    inner ℂ (freqVec ξ) w = ∑ i : Fin 3, ((ξ i : ℝ) : ℂ) * w i := by
  simp [PiLp.inner_apply, freqVec, complexifyVec, mul_comm]

/-- The map `c ↦ cmul c`, which sends a complex number `c` to the multiplication by `c` on `ℂ³` as
a continuous real-linear map, is continuous. -/
theorem continuous_cmul : Continuous cmul := by unfold cmul; fun_prop

/-- For `ξ` in `ℝ³` and `A` in `ℂ³`, the sum `∑ i, ξ i * A i` equals the complex inner product
`inner ℂ (freqVec ξ) A`, where `freqVec ξ` is `ξ` seen in `ℂ³`. -/
theorem sum_eq_inner (ξ : Space) (A : Coef) :
    ∑ i, ((ξ i : ℝ) : ℂ) * A i = inner ℂ (freqVec ξ) A := by
  simp [PiLp.inner_apply, freqVec, complexifyVec, mul_comm]

/-- For every index `j`, the symbol `derivSymbol j`, `ξ ↦ I * ξ j / ‖ξ‖`, is a measurable function
from `ℝ³` to `ℂ`. -/
theorem measurable_derivSymbol (j : Fin 3) : Measurable (derivSymbol j) := by
  unfold derivSymbol
  fun_prop

/-- For every `g` in `L²(ℝ³; ℂ³)`, `toPhys g` is almost everywhere
`x ↦ realVec (freqTrL2.symm g x)`, the coordinatewise real part of the inverse Fourier
transform of `g`. -/
theorem toPhys_ae (g : L2C) :
    (toPhys g : Space → Space) =ᵐ[volume] fun x => realVec ((freqTrL2.symm g : Space → Coef) x) :=
  ContinuousLinearMap.coeFn_compLpL realVec _

/-- For every real `τ` and every `ξ` in `ℝ³`, `0 ≤ phiFactor τ ξ`, where
`phiFactor τ ξ = 2 * π * ‖ξ‖ * exp (-(4 * π ^ 2 * τ * ‖ξ‖ ^ 2))`. -/
theorem phiFactor_nonneg (τ : ℝ) (ξ : Space) : 0 ≤ phiFactor τ ξ := by
  unfold phiFactor; positivity

/-- For every real `τ`, the function `phiFactor τ`,
`ξ ↦ 2 * π * ‖ξ‖ * exp (-(4 * π ^ 2 * τ * ‖ξ‖ ^ 2))`, is continuous on `ℝ³`. -/
theorem continuous_phiFactor (τ : ℝ) : Continuous (phiFactor τ) := by
  unfold phiFactor; fun_prop

/-- For every real `τ`, the map `ξ ↦ phiFactor τ ξ • ContinuousLinearMap.id ℝ Coef` from `ℝ³` to
the continuous real-linear maps of `ℂ³` is almost everywhere strongly measurable for the
Lebesgue measure. The map is continuous. -/
theorem phi_meas (τ : ℝ) :
    AEStronglyMeasurable (fun ξ => phiFactor τ ξ • ContinuousLinearMap.id ℝ Coef) volume := by
  have : Continuous (fun ξ => phiFactor τ ξ • ContinuousLinearMap.id ℝ Coef) := by
    unfold phiFactor; fun_prop
  exact this.aestronglyMeasurable

end

section

open MeasureTheory Set Real
open scoped ENNReal ContDiff FourierTransform SchwartzMap

/-- For every index `j` and every `ξ` in `ℝ³`, the symbol `derivSymbol j ξ = I * ξ j / ‖ξ‖` has
modulus at most one, because `|ξ j| ≤ ‖ξ‖`. -/
theorem norm_derivSymbol_le (j : Fin 3) (ξ : Space) : ‖derivSymbol j ξ‖ ≤ 1 := by
  rw [derivSymbol, norm_div, norm_mul]
  simp only [Complex.norm_I, one_mul, Complex.norm_real, norm_norm]
  exact div_le_one_of_le₀ (PiLp.norm_apply_le ξ j) (norm_nonneg _)

/-- Coordinatewise conjugation on `ℂ³` is an involution: `conjVec (conjVec z) = z` for every `z`. -/
theorem conjVec_conjVec (z : Coef) : conjVec (conjVec z) = z := by
  ext i
  simp [conjVec]

/-- If `f : ℝ³ → ℂ³` is integrable, then for every `w` in `ℝ³` and index `i`, the coordinate `i` of
the inverse Fourier transform `𝓕⁻ f w` is the inverse Fourier transform of `ξ ↦ f ξ i` at `w`.
The coordinate projection is continuous and linear, so it commutes with the integral. -/
theorem freqTrInv_coord {f : Breakdown.Space → Coef} (hf : Integrable f) (w : Breakdown.Space) (i : Fin 3) :
    (𝓕⁻ f w) i = 𝓕⁻ (fun ξ => f ξ i) w := by
  have hi : Integrable (fun v : Breakdown.Space => Complex.exp (↑(2 * π * inner ℝ v w) * Complex.I) • f v) :=
    hf.bdd_smul 1 ((by fun_prop : Continuous fun v : Breakdown.Space =>
      Complex.exp (↑(2 * π * inner ℝ v w) * Complex.I)).aestronglyMeasurable)
      (ae_of_all _ fun v => by rw [Complex.norm_exp_ofReal_mul_I])
  rw [Real.fourierInv_eq', Real.fourierInv_eq']
  have h := (EuclideanSpace.proj i : Coef →L[ℂ] ℂ).integral_comp_comm hi
  calc (∫ v, Complex.exp (↑(2 * π * inner ℝ v w) * Complex.I) • f v) i
      = (EuclideanSpace.proj i : Coef →L[ℂ] ℂ)
          (∫ v, Complex.exp (↑(2 * π * inner ℝ v w) * Complex.I) • f v) := rfl
    _ = ∫ v, (EuclideanSpace.proj i : Coef →L[ℂ] ℂ)
          (Complex.exp (↑(2 * π * inner ℝ v w) * Complex.I) • f v) := h.symm
    _ = ∫ v, Complex.exp (↑(2 * π * inner ℝ v w) * Complex.I) • f v i := by simp

/-- For every `z` in `ℂ³`, the coordinatewise real part satisfies `‖realVec z‖ ≤ ‖z‖`. Each
coordinate satisfies `|(z i).re| ≤ ‖z i‖`. -/
theorem norm_realVec_le (z : Coef) : ‖Freq.realVec z‖ ≤ ‖z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  have e : (Freq.realVec z) i = (z i).re := rfl
  rw [e, Real.norm_eq_abs, sq_abs]
  have h := Complex.abs_re_le_norm (z i)
  nlinarith [abs_nonneg (z i).re, sq_abs (z i).re]

/-- For `u`, `v` in the symbol space `X`, if two fields `w`, `w'` on `ℝ³` agree almost everywhere,
then `trilinear u v w = trilinear u v w'`. The two integrands agree almost everywhere. -/
theorem trilinear_congr (u v : X) {w w' : Space → Space} (h : w =ᵐ[volume] w') :
    trilinear u v w = trilinear u v w' := by
  unfold trilinear
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hy]

end

open MeasureTheory Set Real in
open scoped ENNReal ContDiff SchwartzMap FourierTransform in
/-- For every `v` in `ℝ³`, the coordinatewise real part of its complexification is `v`:
`realVec (complexifyVec v) = v`. -/
theorem realVec_complexifyVec (v : Space) : realVec (complexifyVec v) = v := by
  ext i
  simp [realVec, complexifyVec]

open MeasureTheory Set Real Filter in
/-- The map `cmul c` is the multiplication by the complex number `c` on `ℂ³`: `cmul c z = c • z`. -/
theorem cmul_apply (c : ℂ) (z : Coef) : cmul c z = c • z := rfl

section

open MeasureTheory Set Real Filter
open scoped ContDiff ENNReal FourierTransform Topology

/-- If `z` in `ℂ³` is fixed by coordinatewise conjugation, `conjVec z = z`, then
`complexifyVec (realVec z) = z`. Each coordinate of `z` equals its conjugate, hence is real. -/
theorem complexifyVec_realVec {z : Coef} (h : conjVec z = z) : complexifyVec (realVec z) = z := by
  ext i
  have := congrArg (fun w : Coef => w i) h
  simp only [conjVec, realVec, complexifyVec, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk] at this ⊢
  exact Complex.conj_eq_iff_re.1 this

/-- If `f : ℝ³ → ℂ³` is almost everywhere strongly measurable for the Lebesgue measure, then so is
each coordinate function `η ↦ f η i`. -/
theorem aesm_comp {f : Space → Coef} (hf : AEStronglyMeasurable f volume)
    (i : Fin 3) : AEStronglyMeasurable (fun η => f η i) volume :=
  (PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable hf

/-- For `a`, `b` in `ℂ³`, `x` in `ℝ³` and indices `i`, `j`,
`‖a j * (2 * π * I * x j * b i)‖ ≤ 2 * π * (‖a‖ * (‖x‖ * ‖b‖))`. Each coordinate is bounded by
the norm of its vector. -/
theorem norm_advTerm_le (a b : Coef) (x : Space) (i j : Fin 3) :
    ‖a j * (2 * (π : ℂ) * Complex.I * ((x j : ℝ) : ℂ) * b i)‖ ≤ 2 * π * (‖a‖ * (‖x‖ * ‖b‖)) := by
  have h1 : ‖a j‖ ≤ ‖a‖ := PiLp.norm_apply_le _ _
  have h2 : ‖b i‖ ≤ ‖b‖ := PiLp.norm_apply_le _ _
  have h3 : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
  simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pi_pos,
    Complex.norm_ofNat, mul_one]
  calc ‖a j‖ * (2 * π * |x j| * ‖b i‖) = 2 * π * (‖a j‖ * (|x j| * ‖b i‖)) := by ring
    _ ≤ _ := by gcongr

/-- Let `a ≤ b` and `G : ℝ → ℝ³ → ℂ³`, with `t ↦ G t ξ` continuous on `Icc a b` for every `ξ` and
`G t` almost everywhere strongly measurable for every `t` in `Icc a b`. Then `(t, ξ) ↦ G t ξ`
is almost everywhere strongly measurable for the product of the Lebesgue measures on `Icc a b`
and `ℝ³`. The rational times give one null set of `ξ` off which `G` is jointly measurable. -/
theorem power_aesm_uncurry_of_continuousOn {a b : ℝ} (hab : a ≤ b)
    {G : ℝ → Breakdown.Space → Coef} (hc : ∀ ξ, ContinuousOn (fun t => G t ξ) (Icc a b))
    (hm : ∀ t ∈ Icc a b, AEStronglyMeasurable (G t) volume) :
    AEStronglyMeasurable (Function.uncurry G) ((volume.restrict (Icc a b)).prod volume) := by
  classical
  set H : ℝ → Breakdown.Space → Coef := fun t ξ => G (projIcc a b hab t) ξ with hH
  have hHc : ∀ ξ, Continuous fun t => H t ξ := fun ξ =>
    (hc ξ).comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun t => (projIcc a b hab t).2)
  have hHm : ∀ t, AEStronglyMeasurable (H t) volume := fun t => hm _ (projIcc a b hab t).2
  set E : Set Breakdown.Space := toMeasurable volume (⋃ q : ℚ, {ξ | H q ξ ≠ (hHm q).mk (H q) ξ}) with hEdef
  have hE0 : volume E = 0 := by
    rw [hEdef, measure_toMeasurable]
    exact measure_iUnion_null fun q => ae_iff.1 (hHm q).ae_eq_mk
  have hEm : MeasurableSet E := measurableSet_toMeasurable _ _
  have hsub : ∀ q : ℚ, ∀ ξ ∉ E, H q ξ = (hHm q).mk (H q) ξ := fun q ξ hξ => by
    by_contra h
    exact hξ (subset_toMeasurable _ _ (mem_iUnion.2 ⟨q, h⟩))
  set H' : ℝ → Breakdown.Space → Coef := fun t ξ => if ξ ∈ E then 0 else H t ξ with hH'
  have hH'c : ∀ ξ, Continuous fun t => H' t ξ := fun ξ => by
    by_cases h : ξ ∈ E
    · simp only [H', h, ite_true]; exact continuous_const
    · simp only [H', h, ite_false]; exact hHc ξ
  have hH'q : ∀ q : ℚ, StronglyMeasurable (H' q) := fun q => by
    have e : H' q = fun ξ => if ξ ∈ E then 0 else (hHm q).mk (H q) ξ := by
      funext ξ
      by_cases h : ξ ∈ E
      · simp [H', h]
      · simp [H', h, hsub q ξ h]
    rw [e]
    exact StronglyMeasurable.ite hEm stronglyMeasurable_const (hHm q).stronglyMeasurable_mk
  have hH'm : ∀ t, StronglyMeasurable (H' t) := fun t => by
    obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.1 (Rat.denseRange_cast t)
    choose q hq using hx
    have hx' : x = fun n => ((q n : ℚ) : ℝ) := funext fun n => (hq n).symm
    refine stronglyMeasurable_of_tendsto atTop (fun n => hH'q (q n)) ?_
    rw [tendsto_pi_nhds]
    intro ξ
    have := ((hH'c ξ).tendsto t).comp hlim
    rw [hx'] at this
    exact this
  have hU : StronglyMeasurable (Function.uncurry H') :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hH'c hH'm
  refine ⟨Function.uncurry H', hU, ?_⟩
  have hs : MeasurableSet {p : ℝ × Breakdown.Space | p.1 ∈ Icc a b ∧ p.2 ∉ E} :=
    (measurableSet_Icc.preimage measurable_fst).inter (hEm.compl.preimage measurable_snd)
  have hae : ∀ᵐ p ∂((volume.restrict (Icc a b)).prod volume),
      p ∈ {p : ℝ × Breakdown.Space | p.1 ∈ Icc a b ∧ p.2 ∉ E} := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem hs]
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    filter_upwards [compl_mem_ae_iff.2 hE0] with ξ hξ
    exact ⟨ht, hξ⟩
  filter_upwards [hae] with p hp
  obtain ⟨ht, hξ⟩ := hp
  simp only [Function.uncurry, H', hξ, ite_false, H, projIcc_of_mem hab ht]

/-- If `A : ℝ³ → ℂ³` is in `L²`, then the `L²` class `toLpOrZero 2 A` agrees with `A` almost
everywhere. -/
theorem toLpOrZero_ae_eq {A : Space → Coef} (h : MemLp A 2 volume) :
    (toLpOrZero 2 A : Space → Coef) =ᵐ[volume] A := by
  rw [toLpOrZero, dite_eq_left h]
  exact h.coeFn_toLp

end

open MeasureTheory Set Real Filter in
open scoped ContDiff ENNReal Topology FourierTransform in
/-- If `f : ℝ³ → ℂ³` is integrable, then for every `y` in `ℝ³` the function
`v ↦ 𝐞 (inner ℝ v y) • f v` is integrable, where `𝐞 t = exp (2 * π * I * t)` is the character
of the Fourier transform. -/
theorem integrable_char_smul {f : Space → Coef} (hf : Integrable f volume) (y : Space) :
    Integrable (fun v : Space => 𝐞 (inner ℝ v y) • f v) volume := by
  have h := (Real.fourierIntegral_convergent_iff (μ := volume) (-y)).2 hf
  simpa [inner_neg_right] using h

open MeasureTheory Set Real Filter in
open scoped ContDiff FourierTransform in
/-- If `ψ` is a test field (smooth, compactly supported, divergence free), then for every index
`k` the partial derivative `partialField ψ k`, `x ↦ fderiv ℝ ψ x (unitVector k)`, is
continuous. -/
theorem continuous_partialField {ψ : Space → Space} (hψ : IsTestField ψ) (k : Fin 3) :
    Continuous (partialField ψ k) :=
  (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const

open MeasureTheory Set Real Filter in
open scoped ENNReal in
/-- For every `f` in `L²(ℝ³; ℂ³)`, `∫⁻ ξ, ‖f ξ‖ₑ ^ 2 = ENNReal.ofReal (‖f‖ ^ 2)`. The norm of `f`
is the square root of this integral, which is finite. -/
theorem lintegral_enorm_sq (f : L2C) :
    ∫⁻ ξ, ‖(f : Space → Coef) ξ‖ₑ ^ 2 = ENNReal.ofReal (‖f‖ ^ 2) := by
  rw [Lp.norm_def, ← ENNReal.toReal_pow, ENNReal.ofReal_toReal (ENNReal.pow_ne_top (Lp.eLpNorm_ne_top f)),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable f),
    ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

open MeasureTheory Set Real FourierTransform in
open scoped ENNReal ContDiff in
/-- If the vector field `g` on `ℝ³` is in `L²`, then `toLpOrZero 2 g` is the class of `g` in `L²`:
`toLpOrZero 2 g = hg.toLp g`. -/
theorem toLpOrZero_of {g : Space → Space} (hg : MemLp g 2 volume) : toLpOrZero 2 g = hg.toLp g := by
  unfold toLpOrZero
  rw [dite_eq_left hg]

section

open MeasureTheory Set Real LineDeriv FourierTransform SchwartzMap
open scoped ENNReal ContDiff

/-- For a Schwartz function `S : ℝ³ → ℂ³`, the Fourier transform `freqTrR` on `L²` sends the class
of `S` to the class of its Fourier transform: `freqTrR (S.toLp 2) = (𝓕 S).toLp 2`. -/
theorem freqTrR_toLp (S : 𝓢(Space, Coef)) : freqTrR (S.toLp 2) = (𝓕 S).toLp 2 :=
  SchwartzMap.toLp_fourier_eq S

/-- For every complex number `c`, the operator norm of `cmul c`, the multiplication by `c` on `ℂ³`,
is at most `‖c‖`. -/
theorem norm_cmul_le (c : ℂ) : ‖cmul c‖ ≤ ‖c‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => by simp [cmul, norm_smul]

/-- For `A 0`, `A 1`, `A 2` in `L²(ℝ³; ℂ³)`, the sum in `L²` agrees almost everywhere with the
pointwise sum: `(∑ k, A k) ξ = ∑ k, A k ξ` for almost every `ξ`. The same fact for a sum of two
elements is used twice. -/
theorem coeFn_sum3 (A : Fin 3 → L2C) :
    ((∑ k, A k : L2C) : Space → Coef) =ᵐ[volume] fun ξ => ∑ k, (A k : Space → Coef) ξ := by
  rw [Fin.sum_univ_three]
  filter_upwards [Lp.coeFn_add (A 0 + A 1) (A 2), Lp.coeFn_add (A 0) (A 1)] with ξ h h'
  rw [h, Pi.add_apply, h', Pi.add_apply, Fin.sum_univ_three]

end

section

open MeasureTheory Set Real SchwartzMap LineDeriv
open scoped ENNReal ContDiff FourierTransform

/-- For `ξ` in `ℝ³` and `z` in `ℂ³`,
`longitudinal ξ z = (‖ξ‖ ^ 2)⁻¹ • (inner ℂ (freqVec ξ) z • freqVec ξ)`, where `freqVec ξ` is
`ξ` seen in `ℂ³`. This holds by definition. -/
theorem longitudinal_eq (ξ : Space) (z : Coef) :
    longitudinal ξ z = ((‖ξ‖ ^ 2)⁻¹ : ℝ) • (inner ℂ (freqVec ξ) z • freqVec ξ) := rfl

/-- For every `g` in `L²(ℝ³; ℝ³)`, the class `complexify g` is almost everywhere the pointwise
complexification `x ↦ complexifyVec (g x)`. -/
theorem coe_complexify (g : L2R) :
    (complexify g : Space → Coef) =ᵐ[volume] fun x => complexifyVec (g x) :=
  ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume) complexifyVec g

/-- For every `g` in `L²(ℝ³; ℝ³)`, `toPhys (freqTrR (complexify g))` agrees with `g` almost
everywhere. The inverse Fourier transform in `toPhys` cancels the transform `freqTrR`, and the
real part of a complexified vector is the vector. -/
theorem toPhys_freqTr_complexify (g : L2R) :
    (Freq.toPhys (Freq.freqTrR (Freq.complexify g)) : Space → Space) =ᵐ[volume] g := by
  have e : Freq.toPhys (Freq.freqTrR (Freq.complexify g)) = Freq.realPart (Freq.complexify g) := by
    show Freq.realPart (freqTrL2.symm (freqTrL2 (Freq.complexify g))) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
  rw [e]
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume) realVec (Freq.complexify g),
    ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume) complexifyVec g] with x e1 e2
  rw [Freq.realPart, e1, Freq.complexify, e2]
  ext i
  simp [realVec, complexifyVec]

/-- If `f : ℝ³ → ℝ³` is in `L²`, then the `L²` class `toLpOrZero 2 f` agrees with `f` almost
everywhere. -/
theorem toLpOrZero_coe {f : Space → Space} (hf : MemLp f 2 volume) :
    (toLpOrZero 2 f : Space → Space) =ᵐ[volume] f := by
  rw [toLpOrZero, dite_eq_left hf]
  exact hf.coeFn_toLp

end

section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

/-- For `g` in `L²(ℝ³; ℝ³)` and `z` in `L²(ℝ³; ℂ³)`, the real inner product of `complexify g` with
`z` equals the inner product of `g` with `realPart z`. Both sides are integrals of pointwise
inner products, and these agree almost everywhere. -/
theorem inner_complexify (g : L2R) (z : L2C) :
    inner ℝ (Freq.complexify g) z = inner ℝ g (Freq.realPart z) := by
  have hx : (Freq.complexify g : Breakdown.Space → Coef) =ᵐ[volume] fun a => complexifyVec (g a) :=
    ContinuousLinearMap.coeFn_compLpL _ _
  have hy : (Freq.realPart z : Breakdown.Space → Breakdown.Space) =ᵐ[volume] fun a => realVec (z a) :=
    ContinuousLinearMap.coeFn_compLpL _ _
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx, hy] with x hx hy
  rw [hx, hy, inner_complexifyVec]

/-- If `φ` is a smooth vector field on `ℝ³` with `divergenceAt φ y = 0` at every `y`, then
`divergenceAt (negSsp φ) y = 0` at every `y`. Partial derivatives commute, so the divergence of
`negSsp φ` is minus the sum of the second partial derivatives of the divergence of `φ`. -/
theorem divergence_negSsp {φ : Space → Space} (hs : ContDiff ℝ ∞ φ)
    (hd : ∀ y, divergenceAt φ y = 0) (y : Space) : divergenceAt (negSsp φ) y = 0 := by
  have hP : ∀ i, ContDiff ℝ ∞ (Freq.partialField φ i) := smooth_partial hs
  have hPP : ∀ i j, ContDiff ℝ ∞ (Freq.partialField (Freq.partialField φ i) j) :=
    fun i j => smooth_partial (hP i) j
  have comm : ∀ i j, fderiv ℝ (Freq.partialField (Freq.partialField φ j) j) y (Breakdown.unitVector i) =
      Freq.partialField (Freq.partialField (Freq.partialField φ i) j) j y := by
    intro i j
    change Freq.partialField (Freq.partialField (Freq.partialField φ j) j) i y = _
    rw [partial_comm (hP j) j i, partial_comm hs j i]
  have key : ∀ j, ∑ i : Fin 3, Freq.partialField (Freq.partialField (Freq.partialField φ i) j) j y i = 0 := by
    intro j
    have h0 : (fun w => ∑ i : Fin 3, Freq.partialField φ i w i) = fun _ => 0 := by
      funext w; exact hd w
    have h1 : (fun z => ∑ i : Fin 3, Freq.partialField (Freq.partialField φ i) j z i) =
        fun z => fderiv ℝ (fun w => ∑ i : Fin 3, Freq.partialField φ i w i) z (Breakdown.unitVector j) := by
      funext z
      rw [fderiv_sum_comp _ (fun i => (hP i).differentiable (by simp))]
      rfl
    calc ∑ i : Fin 3, Freq.partialField (Freq.partialField (Freq.partialField φ i) j) j y i
        = fderiv ℝ (fun z => ∑ i : Fin 3, Freq.partialField (Freq.partialField φ i) j z i) y (Breakdown.unitVector j) :=
          (fderiv_sum_comp (fun i => Freq.partialField (Freq.partialField φ i) j)
            (fun i => (hPP i j).differentiable (by simp)) y (Breakdown.unitVector j)).symm
      _ = 0 := by rw [h1, h0]; simp
  have hder : HasFDerivAt (fun x => -∑ j : Fin 3, Freq.partialField (Freq.partialField φ j) j x)
      (-∑ j : Fin 3, fderiv ℝ (Freq.partialField (Freq.partialField φ j) j) y) y :=
    (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      ((hPP j j).differentiable (by simp) y).hasFDerivAt).neg
  unfold divergenceAt
  rw [negSsp_eq hs, hder.fderiv]
  have hi : ∀ i, ((-∑ j : Fin 3, fderiv ℝ (Freq.partialField (Freq.partialField φ j) j) y) (Breakdown.unitVector i)) i =
      -∑ j : Fin 3, Freq.partialField (Freq.partialField (Freq.partialField φ i) j) j y i := by
    intro i
    simp [comm]
  rw [Finset.sum_congr rfl (fun i _ => hi i), Finset.sum_neg_distrib, Finset.sum_comm]
  simp [key]

end

section

open MeasureTheory Set Real
open scoped ENNReal ContDiff FourierTransform

/-- For every index `j`, the map `ξ ↦ cmul (derivSymbol j ξ)` from `ℝ³` to the continuous
real-linear maps of `ℂ³` is almost everywhere strongly measurable for the Lebesgue measure.
The map `cmul` is continuous and `derivSymbol j` is measurable. -/
theorem deriv_meas (j : Fin 3) :
    AEStronglyMeasurable (fun ξ => cmul (derivSymbol j ξ)) volume :=
  (continuous_cmul.measurable.comp (measurable_derivSymbol j)).aestronglyMeasurable

/-- For every `ξ` in `ℝ³`, the operator norm of `longitudinal ξ` is at most one. By the
Cauchy-Schwarz inequality, `‖inner ℂ (freqVec ξ) z • freqVec ξ‖ ≤ ‖ξ‖ ^ 2 * ‖z‖`, and
`(‖ξ‖ ^ 2)⁻¹ * ‖ξ‖ ^ 2 ≤ 1`. -/
theorem norm_longitudinal_le (ξ : Space) : ‖longitudinal ξ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    show ‖((‖ξ‖ ^ 2)⁻¹ : ℝ) • (inner ℂ (freqVec ξ) z • freqVec ξ)‖ ≤ 1 * ‖z‖
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc (‖ξ‖ ^ 2)⁻¹ * (‖inner ℂ (freqVec ξ) z‖ * ‖freqVec ξ‖)
        ≤ (‖ξ‖ ^ 2)⁻¹ * (‖freqVec ξ‖ * ‖z‖ * ‖freqVec ξ‖) := by
          gcongr
          exact norm_inner_le_norm _ _
      _ = ((‖ξ‖ ^ 2)⁻¹ * ‖ξ‖ ^ 2) * ‖z‖ := by rw [norm_freqVec]; ring
      _ ≤ 1 * ‖z‖ := by
          gcongr
          rcases eq_or_ne ‖ξ‖ 0 with h | h
          · simp [h]
          · rw [inv_mul_cancel₀ (pow_ne_zero _ h)]

/-- For every index `j` and every `ξ` in `ℝ³`, the map `cmul (derivSymbol j ξ)`, multiplication by
`I * ξ j / ‖ξ‖` on `ℂ³`, has operator norm at most one. The norm of `cmul c` is at most `‖c‖`,
and the symbol has modulus at most one. -/
theorem deriv_bound (j : Fin 3) (ξ : Space) : ‖cmul (derivSymbol j ξ)‖ ≤ 1 :=
  (norm_cmul_le _).trans (norm_derivSymbol_le j ξ)

end

open MeasureTheory Set Real FourierTransform in
open scoped ENNReal ContDiff in
/-- For a vector field `g` on `ℝ³` in `L²`, the complexification of its class in `L²` agrees almost
everywhere with the pointwise complexification:
`complexify (toLpOrZero 2 g) y = complexifyVec (g y)` for almost every `y`. The class of `g`
agrees with `g` almost everywhere. -/
theorem ae_complexify (g : Breakdown.Space → Breakdown.Space) (hg : MemLp g 2 volume) :
    (Freq.complexify (toLpOrZero 2 g) : Breakdown.Space → Coef) =ᵐ[volume] fun y => complexifyVec (g y) := by
  rw [toLpOrZero_of hg]
  have h1 : (Freq.complexify (hg.toLp g) : Breakdown.Space → Coef) =ᵐ[volume]
      fun y => complexifyVec ((hg.toLp g : Breakdown.Space → Breakdown.Space) y) := by
    exact complexifyVec.coeFn_compLp' _
  filter_upwards [h1, hg.coeFn_toLp] with y h2 h3
  rw [h2, h3]

section

open MeasureTheory Set Real SchwartzMap FourierTransform
open scoped ENNReal ContDiff

/-- For every index `k` and every `ξ` in `ℝ³`, the map `cmul (gradSymbol k ξ)`, multiplication by
`-(I * ξ k / ‖ξ‖)` on `ℂ³`, has operator norm at most one. The symbol has modulus
`|ξ k| / ‖ξ‖`, which is at most one. -/
theorem ofgrad_symbol_bound (k : Fin 3) (ξ : Space) : ‖cmul (gradSymbol k ξ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => ?_)
  rw [cmul_apply, norm_smul, one_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  unfold gradSymbol
  rw [norm_neg, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg ξ)]
  rcases eq_or_ne ‖ξ‖ 0 with h0 | h0
  · simp [h0]
  · rw [div_le_one (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))]
    exact PiLp.norm_apply_le ξ k

/-- For every index `k`, the map `ξ ↦ cmul (gradSymbol k ξ)` from `ℝ³` to the continuous
real-linear maps of `ℂ³` is almost everywhere strongly measurable for the Lebesgue measure.
The map `cmul` is continuous and `gradSymbol k` is measurable. -/
theorem ofgrad_symbol_meas (k : Fin 3) :
    AEStronglyMeasurable (fun ξ : Space => Freq.cmul (Freq.gradSymbol k ξ)) volume := by
  have hc : Continuous Freq.cmul := by
    rw [cmul_eq]
    exact continuous_id.smul continuous_const
  have hg : Measurable (Freq.gradSymbol k) := by
    unfold Freq.gradSymbol
    fun_prop
  exact hc.comp_aestronglyMeasurable hg.aestronglyMeasurable

end

open MeasureTheory Set Real in
open scoped ENNReal ContDiff in
/-- If `φ` is a test field on `ℝ³` (smooth, with compact support and divergence zero), then so is
`negSsp φ`, which is minus the Laplacian of `φ`. It is smooth as a sum of iterated partial
derivatives, it vanishes outside the closed support of `φ`, and its divergence is zero. -/
theorem negSsp_isTestField {φ : Space → Space} (h : IsTestField φ) : IsTestField (negSsp φ) := by
  obtain ⟨hs, hc, hd⟩ := h
  refine ⟨?_, ?_, divergence_negSsp hs hd⟩
  · rw [negSsp_eq hs]
    exact (ContDiff.sum fun j _ =>
      smooth_partial (smooth_partial hs j) j).neg
  · refine hc.mono' fun x hx => ?_
    by_contra hn
    apply hx
    have h0 : iteratedFDeriv ℝ 2 φ x = 0 := by
      by_contra h0
      exact hn (support_iteratedFDeriv_subset 2 (Function.mem_support.2 h0))
    simp [negSsp, sumSecondPartialsAt, h0]

end Breakdown.Freq

namespace Breakdown.Freq

open MeasureTheory Set Real in
open scoped ENNReal ContDiff in
/-- If `f : ℝ³ → F` is in `L^p` (`MemLp f p volume`), the element `toLpOrZero p f` of `L^p` is
almost everywhere equal to `f`. -/
theorem toLpOrZero_ae {F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞} {f : Space → F}
    (hf : MemLp f p volume) : (toLpOrZero p f : Space → F) =ᵐ[volume] f := by
  unfold toLpOrZero
  rw [dite_eq_left hf]
  exact hf.coeFn_toLp

end Breakdown.Freq

namespace Breakdown.Freq

section

open MeasureTheory Filter
open scoped ContDiff ENNReal Topology

/-- For `A`, `B : ℝ³ → ℝ³` in `L²`, `toLpOrZero 2 (A + B) = toLpOrZero 2 A + toLpOrZero 2 B`. -/
theorem toLpOrZero_two_add {A B : Space → Space} (hA : MemLp A 2 volume) (hB : MemLp B 2 volume) :
    toLpOrZero 2 (A + B) = toLpOrZero 2 A + toLpOrZero 2 B := by
  unfold toLpOrZero
  rw [dite_eq_left (hA.add hB), dite_eq_left hA, dite_eq_left hB]
  exact MemLp.toLp_add hA hB

/-- For a real `c` and `A : ℝ³ → ℝ³` in `L²`, `toLpOrZero 2 (c • A) = c • toLpOrZero 2 A`. -/
theorem toLpOrZero_two_smul (c : ℝ) {A : Space → Space} (hA : MemLp A 2 volume) :
    toLpOrZero 2 (c • A) = c • toLpOrZero 2 A := by
  unfold toLpOrZero
  rw [dite_eq_left (hA.const_smul c), dite_eq_left hA]
  exact MemLp.toLp_const_smul c hA

end

open MeasureTheory Real in
open scoped ContDiff ENNReal in
/-- The coordinate `i` of the complexification of `z` in `ℝ³` is the real number `z i` as a complex
number, by definition. -/
theorem cvec_apply (z : Space) (i : Fin 3) : (complexifyVec z) i = ((z i : ℝ) : ℂ) := rfl

open MeasureTheory Set Real Filter Topology in
open scoped ENNReal in
/-- The coordinate `i` of `conjVec z` is the complex conjugate of `z i`, by definition. -/
theorem conjVec_apply (z : Coef) (i : Fin 3) : (conjVec z) i = star (z i) := rfl

open MeasureTheory Set Real LineDeriv FourierTransform SchwartzMap in
open scoped ContDiff ENNReal SchwartzMap FourierTransform in
/-- For a Schwartz function `S : ℝ³ → ℂ³`, the function `x ↦ ‖S x‖ ^ 2` is integrable. -/
theorem schwartz_integrable_norm_sq (S : 𝓢(Space, Coef)) : Integrable (fun x => ‖S x‖ ^ 2) := by
  have h : MemLp S ((2 : ℕ) : ENNReal) volume := by simpa using S.memLp 2
  exact h.integrable_norm_pow two_ne_zero

end Breakdown.Freq

/-! ### Lemmas shared by several modules -/

namespace Breakdown.Freq.Internal

open MeasureTheory Set Real in
open scoped ENNReal ContDiff FourierTransform in
/-- The operator `fieldOp (fun ξ => a • ξ) (fun _ => id)` on `L2C`: when an operator realizes it,
it sends `f` to `ξ ↦ f (a • ξ)` almost everywhere. -/
def scaleOp (a : ℝ) : L2C →L[ℝ] L2C :=
  fieldOp (fun ξ => a • ξ) (fun _ => ContinuousLinearMap.id ℝ Coef)

end Breakdown.Freq.Internal

/-! ### Lemmas shared by several modules -/

namespace Breakdown.Freq

open MeasureTheory Set Real in
open scoped ENNReal ContDiff in
/-- The coordinate `j` of the longitudinal part of `z` at the frequency `ξ`:
`(longitudinal ξ z) j = ‖ξ‖⁻² * (∑ i, ξ i * z i) * ξ j`. -/
theorem longitudinal_coord (ξ : Space) (z : Coef) (j : Fin 3) :
    (longitudinal ξ z) j =
      (((‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) * (∑ i, ((ξ i : ℝ) : ℂ) * z i) * ((ξ j : ℝ) : ℂ) := by
  rw [longitudinal_eq]
  simp [PiLp.inner_apply, freqVec, complexifyVec, Complex.real_smul, mul_comm, mul_assoc]

open MeasureTheory Set Real in
open scoped ENNReal ContDiff in
/-- Conjugation takes the longitudinal projection at `-ξ` to the one at `ξ`:
`conjVec (longitudinal (-ξ) z) = longitudinal ξ (conjVec z)`. -/
theorem conjVec_longitudinal_neg (ξ : Space) (z : Coef) :
    Freq.conjVec (Freq.longitudinal (-ξ) z) = Freq.longitudinal ξ (Freq.conjVec z) := by
  ext j
  have e1 : (Freq.conjVec (Freq.longitudinal (-ξ) z)) j = star ((Freq.longitudinal (-ξ) z) j) := rfl
  have e2 : ∀ i, (Freq.conjVec z) i = star (z i) := fun i => rfl
  rw [e1, longitudinal_coord, longitudinal_coord]
  simp only [e2, norm_neg, star_mul', PiLp.neg_apply, Complex.star_def, Complex.conj_ofReal,
    map_neg, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib]
  simp only [map_sum, map_mul, Complex.conj_ofReal]
  ring

end Breakdown.Freq
