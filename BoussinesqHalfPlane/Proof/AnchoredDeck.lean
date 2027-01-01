/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.Stages

/-!
# Decks with a projection to the physical plane

The mixed endpoint problem cuts off fields in the physical variable, so a label must determine a
point of the plane. `Deck.Anchored` adds to a deck of the whole-plane library a projection `D.π` of
the labels to the plane which inverts the physical translations and vanishes on the periods. The
projection extends to a deck with one more angle and to a deck with other time intervals.
-/

namespace BoussinesqWholePlane.Fiber.Phase
noncomputable section
open Scales
variable {m : Horizon ℕ}

/-- A deck is anchored if every label space `P i` carries a projection `π i` to the physical plane
which is a left inverse of the translations `ι i`, vanishes on the periods `Γ i` and has norm at
most one (`CompactRepair.Anchor`). A cutoff in the physical variable is then a function of the
label. -/
class Deck.Anchored (D : Deck m) where
  /-- The projection of the labels to the physical plane. -/
  proj : ∀ i, Hom (D.P i) Plane
  /-- The projection is an anchor for the translations and the periods. -/
  isAnchor : ∀ i, CompactRepair.Anchor (D.ι i) (D.Γ i) (proj i)

namespace Deck
variable (D : Deck m) [D.Anchored]

/-- The projection of the labels of an anchored deck to the physical plane. -/
abbrev π (i : ℕ) : Hom (D.P i) Plane := Anchored.proj i

/-- The projection of an anchored deck is an anchor. -/
lemma anchor (i : ℕ) : CompactRepair.Anchor (D.ι i) (D.Γ i) (D.π i) := Anchored.isAnchor i

/-- If the deck `D` is anchored, so is the deck `D.push φ` with one more angle, for every sequence
`φ` of covectors. The projection at the index `i` is `(p, z) ↦ D.π i p`: it forgets the new angle
and applies the projection of `D` (`CompactRepair.liftAnchor`). -/
instance (φ : ℕ → Hom Plane ℝ) : (D.push φ).Anchored where
  proj i := CompactRepair.liftAnchor (D.π i)
  isAnchor i := ⟨(D.anchor i).right,fun _ e => (D.anchor i).zero _ e.1,
    (CompactRepair.Anchor.more (D.anchor i) 0 1).norm⟩

/-- If the deck `D` is anchored, so is the deck `D.through U ht`, which differs from `D` only in its
time intervals `[0, U i]`. The projections are those of `D`, since the label spaces, the
translations and the periods are unchanged. -/
instance (U : ℕ → ℝ) (ht : ∀ i, 0 < U i) : (D.through U ht).Anchored where
  proj := D.π
  isAnchor := D.anchor

end Deck
end
end BoussinesqWholePlane.Fiber.Phase
