/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Framework.Operators

/-!
# The exit operators

To bound a layer in physical variables, its derivatives in `(t, x)` are written through the cascade
variables. `XData` collects the frequency `N`, the direction `p`, the covector `ζ`, the inverse flow
map `M⁻¹` and the strain matrix `E` of a layer with their coefficient classes, and `XData.op` maps a
letter `XLtr` to the operator it gives on cascade functions: the material derivative `X0` for `zero`
and the spatial derivative `Xi` for `sp i`. `iterX` iterates them along a word, and `KXi` is the
amplitude factor of one spatial derivative.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.Framework.Cascade

open AffineCore.CascadeClasses

/-- Letters of a physical derivative: the material time derivative or a spatial direction. -/
inductive XLtr where
  /-- The material time derivative. -/
  | zero : XLtr
  /-- The spatial derivative in direction `i`. -/
  | sp : Fin 2 → XLtr
deriving DecidableEq

/-- The coefficients of a layer that enter its physical derivatives, with their classes up to order
`nmax`. -/
structure XData (D : Frame) (nmax : ℕ) where
  /-- The frequency `N`. -/
  N : ℝ
  /-- The planting direction `p`. -/
  p : R2
  /-- The covector components `ζ_i(t)`. -/
  zeta : Fin 2 → ℝ → ℝ
  /-- The entries of the inverse flow map. -/
  Minv : Fin 2 → Fin 2 → ℝ → ℝ
  /-- The entries of the strain matrix `E`. -/
  Emat : Fin 2 → Fin 2 → ℝ → ℝ
  /-- Amplitude of the covector coefficients. -/
  Az : ℝ
  /-- Amplitude of the inverse flow map coefficients. -/
  Am : ℝ
  /-- Amplitude of the strain coefficients. -/
  Ae : ℝ
  /-- `A_z ≥ 0`. -/
  Az_nonneg : 0 ≤ Az
  /-- `A_m ≥ 0`. -/
  Am_nonneg : 0 ≤ Am
  /-- `A_e ≥ 0`. -/
  Ae_nonneg : 0 ≤ Ae
  /-- The covector components are time coefficients of amplitude `A_z`. -/
  zeta_mem : ∀ i, TMem D (fun _ ↦ 1) Az nmax (zeta i)
  /-- The inverse flow map entries are time coefficients of amplitude `A_m`. -/
  Minv_mem : ∀ k i, TMem D (fun _ ↦ 1) Am nmax (Minv k i)
  /-- The strain entries are time coefficients of amplitude `A_e`. -/
  Emat_mem : ∀ k l, TMem D (fun _ ↦ 1) Ae nmax (Emat k l)

namespace XData

/-- The operator of a letter: `X0` for the material derivative, `Xi i` for a spatial direction. -/
@[expose] def op {D : Frame} {nmax : ℕ} (X : XData D nmax) : XLtr → (P3 → ℝ) → (P3 → ℝ)
  | .zero => X0 X.N X.p X.Emat
  | .sp i => Xi X.N X.zeta X.Minv i

/-- The operators of a word applied in turn, the first letter last. -/
@[expose] def iterX {D : Frame} {nmax : ℕ} (X : XData D nmax) : List XLtr → (P3 → ℝ) → (P3 → ℝ)
  | [], Φ => Φ
  | l :: γ, Φ => X.op l (iterX X γ Φ)

/-- The amplitude factor of one spatial derivative: `|N| 2^nmax A_z + 2 · 2^nmax A_m ℓ⁻¹`. -/
@[expose] def KXi {D : Frame} {nmax : ℕ} (X : XData D nmax) :
    ℝ := |X.N| * (2 ^ nmax * X.Az) + (2 ^ nmax * X.Am * D.ell⁻¹ + 2 ^ nmax * X.Am * D.ell⁻¹)

/-- `KXi ≥ 0`. -/
theorem KXi_nonneg {D : Frame} {nmax : ℕ} (X : XData D nmax) : 0 ≤ X.KXi := by
  unfold KXi
  have := X.Az_nonneg; have := X.Am_nonneg; have := D.ell_pos
  positivity

end XData

end AffineCore.Framework.Cascade
