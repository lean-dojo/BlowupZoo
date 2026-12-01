/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Transfer.StatementsDefs

/-!
# The abstract framework with a dilation exponent `κ`

## Motivation

The transfer theorem of the library is stated for `MildFramework`, in which the dilation has
the fixed exponent `1/4`: `‖D μ u‖ = μ^{1/4} ‖u‖`. For the fractional equations the natural
dilation of `Freq.X` has the exponent `1 - 3/(4α)`. This module copies the framework with an
exponent `κ` as a parameter, with the notions derived from it. It is the setting of the
transfer theorem in the analogue with fractional dissipation (question `unforced`). The cell
layer of the unforced equations also reaches it.

## The idea

`ScaledMildFramework X κ` is a real Hilbert space `X` with three families of operators. `G t`
is a semigroup of contractions, strongly continuous on `t ≥ 0`. `K τ` is a symmetric bounded
bilinear map with `‖K τ‖ ≤ CK τ^{-3/4}` for `0 < τ ≤ 1`, continuous in `τ > 0`, with
`G s (K τ u v) = K (s + τ) u v`. `D μ` is a multiplicative family with `‖D μ u‖ = μ^κ ‖u‖`,
`D μ ∘ G (μ t) = G t ∘ D μ` and `μ • D μ (K (μ τ) u v) = K τ (D μ u) (D μ v)`. For `f` in a
dense set, `K τ f` is a compact operator. Forgetting the dilation gives a `HeatBilinear`, the
structure for which the folder `Transfer` proves its local statements; this is how those
statements are reused. A mild solution satisfies
`u t = G (t - a) (u a) + ∫ₐᵗ K (t - s) (u s) (u s) ds`. In self-similar time the flow is
`S τ = D (e^{-τ}) ∘ G (1 - e^{-τ})`, and an orbit is a continuous curve `w`, not identically
zero, with `w (s + P) = ρ (w s)` for a linear isometry `ρ` and the Duhamel identity for `S`.

## Main results

The module has definitions and three lemmas that hold by unfolding.

* **definition** `Breakdown.ScaledMildFramework`: the structure above, with 19 fields.
* **definition** `Breakdown.ScaledMildFramework.toHeatBilinear`: the framework without its
  dilation.
* **definition** `Breakdown.ScaledMildFramework.IsMildOn`,
  `Breakdown.ScaledMildFramework.IsMildOnIcc`: mild solutions on `[a, b)` and on `[a, b]`.
* **definition** `Breakdown.ScaledMildFramework.S`, `Breakdown.ScaledMildFramework.Ks`: the
  flow and the bilinear term in self-similar time,
  `Ks τ u v = D (e^{-τ}) (K (1 - e^{-τ}) u v)`.
* **definition** `Breakdown.ScaledMildFramework.Commutes`: an isometry `ρ` commutes with `G`,
  `K` and `D`.
* **definition** `Breakdown.ScaledMildFramework.IsOrbit`: the orbit described above.
* **definition** `Breakdown.ScaledMildFramework.selfSimilar`:
  `selfSimilar w s₀ t = D (1 - t)⁻¹ (w (s₀ - log (1 - t)))`, the orbit in the time `t`.
* **definition** `Breakdown.ScaledMildFramework.profilePiece`,
  `Breakdown.ScaledMildFramework.stepOp`, `Breakdown.ScaledMildFramework.gluePieces`: the
  piece of the orbit on one step, the step operator `2 pieceBil (profilePiece)` of the
  linearization, and the curve glued from a sequence of pieces.

The other 5 public declarations are `stepFree`, `stepEnd`, the two lemmas that identify mild
solutions with those of `toHeatBilinear`, and `hasCompactKernel`.

## Relations

The module imports `NavierStokes.Unforced.Transfer.StatementsDefs` for
`Breakdown.HeatBilinear` and the pieces. It is imported by
`NavierStokes.Unforced.Frac.ScaledStatements`, `NavierStokes.Unforced.Frac.StRealize` and
`NavierStokes.Unforced.Frac.StTorusInverse`; the structure is used in 45 other modules. The
instance for the fractional equations is `Breakdown.Freq.fracFrameOf`.

## What stays open

The module only defines. Like `Breakdown.MildFramework`, the structure fixes the exponent
`-3/4` in the bound of `K`; only the exponent of the dilation is a parameter.
-/

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown

structure ScaledMildFramework (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (κ : ℝ) where
  G : ℝ → X →L[ℝ] X
  G_zero : G 0 = ContinuousLinearMap.id ℝ X
  G_add : ∀ s t, 0 ≤ s → 0 ≤ t → G (s + t) = (G s).comp (G t)
  G_norm : ∀ t, 0 ≤ t → ‖G t‖ ≤ 1
  G_cont : ∀ x, ContinuousOn (fun t => G t x) (Ici 0)
  K : ℝ → X →L[ℝ] X →L[ℝ] X
  K_symm : ∀ τ u v, K τ u v = K τ v u
  CK : ℝ
  K_bound : ∀ τ, 0 < τ → τ ≤ 1 → ‖K τ‖ ≤ CK * τ ^ (-(3 / 4 : ℝ))
  K_cont : ∀ u v, ContinuousOn (fun τ => K τ u v) (Ioi 0)
  K_shift : ∀ s τ, 0 ≤ s → 0 < τ → ∀ u v, G s (K τ u v) = K (s + τ) u v
  D : ℝ → X →L[ℝ] X
  D_norm : ∀ μ, 0 < μ → ∀ u, ‖D μ u‖ = μ ^ κ * ‖u‖
  D_one : D 1 = ContinuousLinearMap.id ℝ X
  D_mul : ∀ μ ν, 0 < μ → 0 < ν → D (μ * ν) = (D μ).comp (D ν)
  D_cont : ∀ u, ContinuousOn (fun μ => D μ u) (Ioi 0)
  D_G : ∀ μ t, 0 < μ → 0 ≤ t → (D μ).comp (G (μ * t)) = (G t).comp (D μ)
  D_K : ∀ μ τ, 0 < μ → 0 < τ → ∀ u v, μ • D μ (K (μ * τ) u v) = K τ (D μ u) (D μ v)
  compact : ∃ S : Set X, Dense S ∧ ∀ f ∈ S, ∀ τ, 0 < τ → IsCompactOperator (K τ f)

namespace ScaledMildFramework

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] {κ : ℝ}
variable (F : ScaledMildFramework X κ)

def toHeatBilinear : HeatBilinear X where
  G := F.G
  G_zero := F.G_zero
  G_add := F.G_add
  G_norm := F.G_norm
  G_cont := F.G_cont
  K := F.K
  K_symm := F.K_symm
  CK := F.CK
  K_bound := F.K_bound
  K_cont := F.K_cont
  K_shift := F.K_shift

def IsMildOn (u : ℝ → X) (a b : ℝ) : Prop :=
  ContinuousOn u (Ico a b) ∧
    ∀ t ∈ Ico a b, IntervalIntegrable (fun s => F.K (t - s) (u s) (u s)) volume a t ∧
      u t = F.G (t - a) (u a) + ∫ s in a..t, F.K (t - s) (u s) (u s)

def IsMildOnIcc (u : ℝ → X) (a b : ℝ) : Prop :=
  ContinuousOn u (Icc a b) ∧
    ∀ t ∈ Icc a b, IntervalIntegrable (fun s => F.K (t - s) (u s) (u s)) volume a t ∧
      u t = F.G (t - a) (u a) + ∫ s in a..t, F.K (t - s) (u s) (u s)

def S (τ : ℝ) : X →L[ℝ] X := (F.D (exp (-τ))).comp (F.G (1 - exp (-τ)))

def Ks (τ : ℝ) (u v : X) : X := F.D (exp (-τ)) (F.K (1 - exp (-τ)) u v)

structure Commutes (ρ : X ≃ₗᵢ[ℝ] X) : Prop where
  comm_G : ∀ t x, ρ (F.G t x) = F.G t (ρ x)
  comm_K : ∀ τ u v, ρ (F.K τ u v) = F.K τ (ρ u) (ρ v)
  comm_D : ∀ μ x, ρ (F.D μ x) = F.D μ (ρ x)

structure IsOrbit (ρ : X ≃ₗᵢ[ℝ] X) (w : ℝ → X) (P : ℝ) : Prop where
  cont : Continuous w
  nonzero : ∃ s, w s ≠ 0
  pos : 0 < P
  periodic : ∀ s, w (s + P) = ρ (w s)
  flow : ∀ s' s, s' ≤ s →
    IntervalIntegrable (fun σ => F.Ks (s - σ) (w σ) (w σ)) volume s' s ∧
      w s = F.S (s - s') (w s') + ∫ σ in s'..s, F.Ks (s - σ) (w σ) (w σ)

def selfSimilar (w : ℝ → X) (s₀ t : ℝ) : X := F.D (1 - t)⁻¹ (w (s₀ - Real.log (1 - t)))

def profilePiece (w : ℝ → X) (P : ℝ) (k n : ℕ) : Piece X (MildFramework.stepLength P k) :=
  toPiece (MildFramework.stepLength P k) (F.selfSimilar w (n * (P / k)))

def stepOp (w : ℝ → X) (P : ℝ) (k n : ℕ) :
    Piece X (MildFramework.stepLength P k) →L[ℝ] Piece X (MildFramework.stepLength P k) :=
  (2 : ℝ) • F.toHeatBilinear.pieceBil (MildFramework.stepLength P k) (F.profilePiece w P k n)

def stepFree (P : ℝ) (k : ℕ) : X →L[ℝ] Piece X (MildFramework.stepLength P k) :=
  F.toHeatBilinear.pieceFree (MildFramework.stepLength P k)

def stepEnd (P : ℝ) (k : ℕ) : Piece X (MildFramework.stepLength P k) →L[ℝ] X :=
  (F.D (Real.exp (-(P / k)))).comp (pieceEnd (MildFramework.stepLength P k))

theorem isMildOn_iff (u : ℝ → X) (a b : ℝ) :
    F.IsMildOn u a b ↔ F.toHeatBilinear.IsMildOn u a b := Iff.rfl

theorem isMildOnIcc_iff (u : ℝ → X) (a b : ℝ) :
    F.IsMildOnIcc u a b ↔ F.toHeatBilinear.IsMildOnIcc u a b := Iff.rfl

theorem hasCompactKernel : F.toHeatBilinear.HasCompactKernel := F.compact

def gluePieces (μ : ℝ) (u : ℕ → Piece X (1 - μ)) (t : ℝ) : X :=
  F.D (μ ^ MildFramework.stepIndex μ t)⁻¹
    (extendPiece (u (MildFramework.stepIndex μ t))
      ((t - (1 - μ ^ MildFramework.stepIndex μ t)) / μ ^ MildFramework.stepIndex μ t))

end ScaledMildFramework

end Breakdown
