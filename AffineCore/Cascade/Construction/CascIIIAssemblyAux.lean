/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Framework.CascadeExponents

/-!
# The arithmetic of part (iii)

Each force of a layer is bounded by three rows: the ramp row, of size `Kk N^(-29/5)` for the
temperature and `Kk N^(-24/5)` for the vorticity, the mean row, of size `Kk N^(-31/20)`, and the
high level row, of size `N^(-53/10)`. With `‖Rc E‖ ≤ CRc ‖E‖` and the master bound
`3 (1 + CRc) Kk ≤ N^(7/10)` of `H0p`, the temperature force plus the velocity force is at most
`N^(-1/2)` (`casc_iii_assembly`).
-/

public section

noncomputable section
open Real Set

namespace AffineCore.Construction.Cascade.CascIIIAssemblyAux

open AffineCore.CascadeClasses

/-- Three rows of sizes `Kk N^e` with `e = -29/5` or `-24/5`, `Kk N^(-31/20)` and `N^(-53/10)` add
up to at most `3 Kk N^(-31/20)`. -/
private theorem casc_iii_row_le (S : Scales) {Kk x y z e : ℝ} (hK : 1 ≤ Kk)
    (he : e = -(29 : ℝ) / 5 ∨ e = -(24 : ℝ) / 5) (hx : x ≤ Kk * S.N ^ e)
    (hy : y ≤ Kk * S.N ^ (-(31 : ℝ) / 20)) (hz : z ≤ S.N ^ (-(53 : ℝ) / 10)) :
    x + y + z ≤ 3 * (Kk * S.N ^ (-(31 : ℝ) / 20)) := by
  obtain ⟨h1, h2, h3⟩ := S.pieces_le
  have hN := S.N_pos
  have hK0 : 0 ≤ Kk := zero_le_one.trans hK
  have hrow : 0 ≤ S.N ^ (-(31 : ℝ) / 20) := (Real.rpow_pos_of_pos hN _).le
  have hxe : S.N ^ e ≤ S.N ^ (-(31 : ℝ) / 20) := by grind
  have hx' : x ≤ Kk * S.N ^ (-(31 : ℝ) / 20) := hx.trans (mul_le_mul_of_nonneg_left hxe hK0)
  have hz' : z ≤ Kk * S.N ^ (-(31 : ℝ) / 20) :=
    hz.trans (h3.trans (le_mul_of_one_le_left hrow hK))
  linarith

/-- If the temperature force and the vorticity residual are bounded by their three rows, the
velocity force by `CRc` times the vorticity residual, and `3 (1 + CRc) Kk ≤ N^(7/10)`, then the
temperature force plus the velocity force is at most `N^(-1/2)`. -/
private theorem casc_iii_assembly (S : Scales) {Kk CRc fθ fu E xθ yθ zθ xω yω zω : ℝ} (hK : 1 ≤ Kk)
    (hC : 0 ≤ CRc) (hθ : fθ ≤ xθ + yθ + zθ) (hE : E ≤ xω + yω + zω)
    (hxθ : xθ ≤ Kk * S.N ^ (-(29 : ℝ) / 5)) (hyθ : yθ ≤ Kk * S.N ^ (-(31 : ℝ) / 20))
    (hzθ : zθ ≤ S.N ^ (-(53 : ℝ) / 10)) (hxω : xω ≤ Kk * S.N ^ (-(24 : ℝ) / 5))
    (hyω : yω ≤ Kk * S.N ^ (-(31 : ℝ) / 20)) (hzω : zω ≤ S.N ^ (-(53 : ℝ) / 10))
    (hRc : fu ≤ CRc * E) (hH0 : 3 * (1 + CRc) * Kk ≤ S.N ^ ((7 : ℝ) / 10)) :
    fθ + fu ≤ S.N ^ (-(1 : ℝ) / 2) := by
  have hN := S.N_pos
  have hrow : 0 ≤ S.N ^ (-(31 : ℝ) / 20) := (Real.rpow_pos_of_pos hN _).le
  have h1 := casc_iii_row_le S hK (Or.inl rfl) hxθ hyθ hzθ
  have h2 := casc_iii_row_le S hK (Or.inr rfl) hxω hyω hzω
  have hθ' : fθ ≤ 3 * (Kk * S.N ^ (-(31 : ℝ) / 20)) := hθ.trans h1
  have hE' : E ≤ 3 * (Kk * S.N ^ (-(31 : ℝ) / 20)) := hE.trans h2
  have hfu : fu ≤ CRc * (3 * (Kk * S.N ^ (-(31 : ℝ) / 20))) :=
    hRc.trans (mul_le_mul_of_nonneg_left hE' hC)
  calc fθ + fu ≤ 3 * (Kk * S.N ^ (-(31 : ℝ) / 20)) + CRc * (3 * (Kk * S.N ^ (-(31 : ℝ) / 20))) :=
        add_le_add hθ' hfu
    _ = (3 * (1 + CRc) * Kk) * S.N ^ (-(31 : ℝ) / 20) := by ring
    _ ≤ S.N ^ ((7 : ℝ) / 10) * S.N ^ (-(31 : ℝ) / 20) := mul_le_mul_of_nonneg_right hH0 hrow
    _ ≤ S.N ^ (-(1 : ℝ) / 2) := S.assembly_le

/-- `casc_iii_assembly` with the exponent written `-(1/2)`. -/
theorem casc_iii_assembly' (S : Scales) {Kk CRc fθ fu E xθ yθ zθ xω yω zω : ℝ} (hK : 1 ≤ Kk)
    (hC : 0 ≤ CRc) (hθ : fθ ≤ xθ + yθ + zθ) (hE : E ≤ xω + yω + zω)
    (hxθ : xθ ≤ Kk * S.N ^ (-(29 : ℝ) / 5)) (hyθ : yθ ≤ Kk * S.N ^ (-(31 : ℝ) / 20))
    (hzθ : zθ ≤ S.N ^ (-(53 : ℝ) / 10)) (hxω : xω ≤ Kk * S.N ^ (-(24 : ℝ) / 5))
    (hyω : yω ≤ Kk * S.N ^ (-(31 : ℝ) / 20)) (hzω : zω ≤ S.N ^ (-(53 : ℝ) / 10))
    (hRc : fu ≤ CRc * E) (hH0 : 3 * (1 + CRc) * Kk ≤ S.N ^ ((7 : ℝ) / 10)) :
    fθ + fu ≤ S.N ^ (-(1 / 2 : ℝ)) := by
  have h := casc_iii_assembly S hK hC hθ hE hxθ hyθ hzθ hxω hyω hzω hRc hH0
  rwa [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by norm_num] at h

end AffineCore.Construction.Cascade.CascIIIAssemblyAux
