/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Framework.Classes

public import AffineCore.Cascade.Framework.BridgeSharp
public import AffineCore.Cascade.Framework.BridgeSIndep

/-!
# Exit bounds without the frequency

For phase-independent level functions the bound of `natural_iterX_bound_sharp` holds with the
amplitude factor of the frequency-zero data (`natural_iterX_bound_sIndep_sharp`), so it does not
grow with `N`.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.Framework.Cascade

open AffineCore.CascadeClasses

namespace XData

/-- The frequency-zero data have `N = 0`. -/
theorem withN0_N {D : Frame} {nmax : ℕ} (X : XData D nmax) : X.withN0.N = 0 := by rfl
/-- The frequency-zero data keep `A_m`. -/
theorem withN0_Am {D : Frame} {nmax : ℕ} (X : XData D nmax) : X.withN0.Am = X.Am := by rfl
/-- The frequency-zero data keep `A_e`. -/
theorem withN0_Ae {D : Frame} {nmax : ℕ} (X : XData D nmax) : X.withN0.Ae = X.Ae := by rfl
/-- The frequency-zero data keep `p`. -/
theorem withN0_p {D : Frame} {nmax : ℕ} (X : XData D nmax) : X.withN0.p = X.p := by rfl

/-- For a phase-independent level function, the iterated exit derivative in physical variables along
a word of length `m` is at most `withN0.KXsh^m A`. -/
theorem natural_iterX_bound_sIndep_sharp {D : Frame} {nmax : ℕ} (X : XData D nmax) {A : ℝ}
    {Φ : P3 → ℝ} (hs : SIndep Φ) {m k : ℕ} (hmk : k + m ≤ nmax)
    (h : YMem D (fun _ ↦ 1) A (k + m) Φ) (γ : List XLtr) (hγ : γ.length = m) (zeta' : ℝ → R2)
    (Minv' : ℝ → (R2 →L[ℝ] R2)) :
    ∀ t ∈ D.I, ∀ x : R2, |natural X.N zeta' Minv' (X.iterX γ Φ) (t, x)| ≤
      X.withN0.KXsh ^ m * A := by
  intro t ht x
  subst hγ
  rw [X.iterX_eq_withN0 hs γ]
  have hmem := X.withN0.iterX_mem_sharp γ k hmk h
  have := hmem.bound_all D.weight_one [] (Nat.zero_le _)
    ((t, X.N * inner ℝ (zeta' t) x, Minv' t x) : P3) ht
  simpa [natural, Frame.wcost] using this

end XData

end AffineCore.Framework.Cascade
