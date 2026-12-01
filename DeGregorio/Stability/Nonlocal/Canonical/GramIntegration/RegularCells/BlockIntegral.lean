/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.Replay
public import CAS.Continuum.Interval.Rational.FiniteSum
public import CAS.CEGA
public meta import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.Replay
public meta import CAS.Continuum.Interval.Rational.FiniteSum

/-!
# Compact integral sums for a block of signed Gram cells

Every density endpoint is a multiple of `2⁻²⁰`. Multiplying by the panel width
`1/800` gives the common integral denominator `838860800`. A block certificate
compares the exact sum with its two proposed integer endpoints.
-/

@[expose] public section

open CAS.Continuum RationalInterval

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

/-- Add the signed integral ranges of a consecutive block of equal-width panels. -/
def blockIntegral (n : ℕ) (rows : Array (Array ℤ))
    (j k : Fin 3 × Bool) : RationalInterval :=
  sum Finset.univ fun i : Fin n ↦
    (storedDensity (rows[i.val]?.getD #[]) j k).scaleNonneg (1 / 800) (by cega)

/-- Decode one entry of a block's compact integral matrix. -/
def blockIntegralBox (data : Array (ℤ × ℤ)) (j k : Fin 3 × Bool) : RationalInterval :=
  let index := 6 * (2 * j.1.val + j.2.toNat) + 2 * k.1.val + k.2.toNat
  let ends := data[index]?.getD (0, 0)
  let a : ℚ := ends.1 / 838860800
  let b : ℚ := ends.2 / 838860800
  ⟨⟨min a b, max a b⟩, min_le_max⟩

/-- Replay checks the endpoints of all thirty-six block sums. -/
def BlockIntegralCheck (n : ℕ) (rows : Array (Array ℤ)) (data : Array (ℤ × ℤ)) : Prop :=
  ∀ j k : Fin 3 × Bool,
    ((blockIntegral n rows j k).lo, (blockIntegral n rows j k).hi) =
      ((blockIntegralBox data j k).lo, (blockIntegralBox data j k).hi)

instance (n : ℕ) (rows : Array (Array ℤ)) (data : Array (ℤ × ℤ)) :
    Decidable (BlockIntegralCheck n rows data) := by
  unfold BlockIntegralCheck
  infer_instance

/-- A checked endpoint comparison identifies the full rational interval. -/
theorem BlockIntegralCheck.eq {n : ℕ} {rows : Array (Array ℤ)} {data : Array (ℤ × ℤ)}
    (h : BlockIntegralCheck n rows data) (j k : Fin 3 × Bool) :
    blockIntegral n rows j k = blockIntegralBox data j k :=
  RationalInterval.ext (congrArg Prod.fst (h j k)) (congrArg Prod.snd (h j k))

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells
