/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.GramIntegration

/-!
# Compact rational bounds for the canonical refined Gram entries

The recorded cell sum is rounded outward to a millionth. Each finite row check
compares the complete signed cell sum, including the proved endpoint errors,
with these compact intervals. No floating-point computation enters the proof.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open CAS.Continuum RationalInterval Profiles.NonlinearWeightBounds

/-- Millionth-grid endpoints for the six by six signed Gram matrix. -/
def gramMomentEndpoints : Array (Array (ℤ × ℤ)) := #[
  #[(1085786, 1189779),
    (-13444, -7987),
    (-1071266, -961063),
    (-317849, -286705),
    (3142410, 3459068),
    (94266, 104992)],
  #[(-13444, -7987),
    (5348, 5865),
    (-89673, -81828),
    (-23935, -21865),
    (-72072, -52702),
    (-3564, -3071)],
  #[(-1071266, -961063),
    (-89673, -81828),
    (2503353, 2681308),
    (700163, 761191),
    (-2398705, -2092813),
    (-54284, -46773)],
  #[(-317849, -286705),
    (-23935, -21865),
    (700163, 761191),
    (228967, 253508),
    (-729059, -657344),
    (-1, 1)],
  #[(3142410, 3459068),
    (-72072, -52702),
    (-2398705, -2092813),
    (-729059, -657344),
    (10002208, 12028462),
    (264489, 295869)],
  #[(94266, 104992),
    (-3564, -3071),
    (-54284, -46773),
    (-1, 1),
    (264489, 295869),
    (17219, 19599)]
 ]

/-- A compact signed interval for one canonical Gram entry. -/
def gramMomentRange (i j : Fin 3 × Bool) : RationalInterval :=
  let index (k : Fin 3 × Bool) := 2 * k.1.val + if k.2 then 1 else 0
  let row := gramMomentEndpoints[index i]?.getD #[]
  let pair := row[index j]?.getD (0, 0)
  (const (1 / 1000000)).mul (integerHull pair.1 pair.2)

/-- A row check compares exact integral-enclosure endpoints with the compact data. -/
def GramMomentRowCheck (i : Fin 3 × Bool) : Prop :=
  ∀ j, (gramMomentRange i j).lo ≤ (gramGlobalIntegralRange i j).lo ∧
    (gramGlobalIntegralRange i j).hi ≤ (gramMomentRange i j).hi

instance (i : Fin 3 × Bool) : Decidable (GramMomentRowCheck i) := by
  unfold GramMomentRowCheck
  infer_instance

/-- Exact finite endpoint comparisons transfer the full integral enclosure. -/
theorem gramMomentRange_mem_of_row {i j : Fin 3 × Bool} (h : GramMomentRowCheck i)
    {x : ℝ} (hx : (gramGlobalIntegralRange i j).MemReal x) :
    (gramMomentRange i j).MemReal x := by
  constructor
  · exact le_trans (by exact_mod_cast (h j).1) hx.1
  · exact le_trans hx.2 (by exact_mod_cast (h j).2)

end DeGregorio.Stability.Refined.Canonical
