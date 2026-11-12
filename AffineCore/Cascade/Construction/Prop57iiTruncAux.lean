/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Framework.LevelsParity

/-!
# Flat core and planting time for the truncated cascade

For the truncation at `M` of the framework cascade, the level invariants hold at every level, and
the corrections and the two sources of every level `≥ 1` within the order `rstar` vanish on the flat
core and have all iterated derivatives zero up to the planting time. These are the source parts of
Proposition 5.7 (ii).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade
namespace LevelStructureFacts

open AffineCore.Framework.Cascade AffineCore.CascadeClasses

/-- The truncated cascade satisfies the level invariants `Inv` and `InvZ` at every level. -/
theorem inv_invZ_trunc (C : LevelData) (hZ : C.LeafZ) (hθ : C.LeafTheta)
    (hω : C.LeafOmega) (F : ℕ → Pair) (hF : C.IsCascade F) (M n : ℕ) :
    C.Inv (trunc F M) n ∧ C.InvZ (trunc F M) n :=
  ⟨C.inv_trunc (C.inv_all hZ hθ hω hF) M n,
    C.invZ_of_inv hZ (C.inv_trunc (C.inv_all hZ hθ hω hF) M n)⟩

/-- The correction of level `q ≥ 1` of the truncated cascade vanishes on the flat core when
`2q ≤ rstar`. -/
theorem flatCore_calZ_trunc (C : LevelData) (hZ : C.LeafZ) (hθ : C.LeafTheta)
    (hω : C.LeafOmega) (F : ℕ → Pair) (hF : C.IsCascade F) (M q : ℕ) (hq : 1 ≤ q)
    (hq' : 2 * q ≤ C.rstar) : FlatCore C.D (C.calZ (trunc F M) q) :=
  ((inv_invZ_trunc C hZ hθ hω F hF M (q + 1)).2 q hq (Nat.lt_succ_self q)).2 hq'

/-- The temperature source of level `g ≥ 1` of the truncated cascade vanishes on the flat core when
`2g + 1 ≤ rstar`. -/
theorem flatCore_Stheta_trunc (C : LevelData) (hZ : C.LeafZ) (hθ : C.LeafTheta)
    (hω : C.LeafOmega) (F : ℕ → Pair) (hF : C.IsCascade F) (M g : ℕ) (hg : 1 ≤ g)
    (hg' : 2 * g + 1 ≤ C.rstar) : FlatCore C.D (C.Stheta (trunc F M) g) :=
  (hθ (trunc F M) g hg (inv_invZ_trunc C hZ hθ hω F hF M g).1
    (inv_invZ_trunc C hZ hθ hω F hF M g).2).2 hg'

/-- The vorticity source of level `g ≥ 1` of the truncated cascade vanishes on the flat core when
`2g + 1 ≤ rstar`. -/
theorem flatCore_Stomega_trunc (C : LevelData) (hZ : C.LeafZ) (hθ : C.LeafTheta)
    (hω : C.LeafOmega) (F : ℕ → Pair) (hF : C.IsCascade F) (M g : ℕ) (hg : 1 ≤ g)
    (hg' : 2 * g + 1 ≤ C.rstar) : FlatCore C.D (C.Stomega (trunc F M) g) :=
  (hω (trunc F M) g hg (inv_invZ_trunc C hZ hθ hω F hF M g).1
    (inv_invZ_trunc C hZ hθ hω F hF M g).2).2 hg'

/-- All iterated derivatives of the correction of level `q ≥ 1` vanish up to the planting time. -/
theorem iter_calZ_trunc_eq_zero_of_le_tin (C : LevelData) (hZ : C.LeafZ) (hθ : C.LeafTheta)
    (hω : C.LeafOmega) (F : ℕ → Pair) (hF : C.IsCascade F) (M q : ℕ) (hq : 1 ≤ q)
    (hq' : 2 * q ≤ C.rstar) (w : List Ltr) (x : P3) (hx : x.1 ≤ C.D.tin) :
    iter w (C.calZ (trunc F M) q) x = 0 :=
  (((inv_invZ_trunc C hZ hθ hω F hF M (q + 1)).2 q hq (Nat.lt_succ_self q)).1 0
    (by omega)).iter_eq_zero_of_early w x hx

/-- All iterated derivatives of the temperature source of level `g ≥ 1` vanish up to the planting
time. -/
theorem iter_Stheta_trunc_eq_zero_of_le_tin (C : LevelData) (hZ : C.LeafZ) (hθ : C.LeafTheta)
    (hω : C.LeafOmega) (F : ℕ → Pair) (hF : C.IsCascade F) (M g : ℕ) (hg : 1 ≤ g)
    (hg' : 2 * g + 1 ≤ C.rstar) (w : List Ltr) (x : P3) (hx : x.1 ≤ C.D.tin) :
    iter w (C.Stheta (trunc F M) g) x = 0 :=
  ((hθ (trunc F M) g hg (inv_invZ_trunc C hZ hθ hω F hF M g).1
    (inv_invZ_trunc C hZ hθ hω F hF M g).2).1 0 (by omega)).iter_eq_zero_of_early w x hx

/-- All iterated derivatives of the vorticity source of level `g ≥ 1` vanish up to the planting
time. -/
theorem iter_Stomega_trunc_eq_zero_of_le_tin (C : LevelData) (hZ : C.LeafZ) (hθ : C.LeafTheta)
    (hω : C.LeafOmega) (F : ℕ → Pair) (hF : C.IsCascade F) (M g : ℕ) (hg : 1 ≤ g)
    (hg' : 2 * g + 1 ≤ C.rstar) (w : List Ltr) (x : P3) (hx : x.1 ≤ C.D.tin) :
    iter w (C.Stomega (trunc F M) g) x = 0 :=
  ((hω (trunc F M) g hg (inv_invZ_trunc C hZ hθ hω F hF M g).1
    (inv_invZ_trunc C hZ hθ hω F hF M g).2).1 0 (by omega)).iter_eq_zero_of_early w x hx

end LevelStructureFacts
end AffineCore.Construction.Cascade
