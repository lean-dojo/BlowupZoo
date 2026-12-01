/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Continuum.Interval.Rational.Basic
public import Mathlib.Data.Matrix.Basic
public import CAS.CEGA
public meta import CAS.Continuum.Interval.Rational.Basic
public meta import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Compact bounds for the regular Gram integral

The endpoints `regularIntegralUnits` are proposed sums of the outward dyadic
cell ranges. The denominator is `800 · 2²⁰`: each cell has width `1/800`, and
its density range has denominator `2²⁰`. The paired order is
`(g₀, g₁, g_c, g₂, g_L, g₃)`.

Their ordering (`regularIntegralUnits_le`) makes each `regularIntegralBox` a
rational interval. `RegularCells.Integral` proves that these boxes are the sums
of the checked cells (`integralBox_eq_regularIntegralBox`).
-/

@[expose] public section

open CAS.Continuum

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration

/-- The 36 proposed integer bounds, indexed by consecutive paired moments. -/
def regularIntegralUnitTable : Matrix (Fin 6) (Fin 6) (ℤ × ℤ) :=
  ![![(15662657170, 16022713985), (857972968, 881024751), (-6294778156, -6143334217),
      (744555748, 763809469), (-11001451974, -10593459553), (-216487227, -208917888)],
    ![(857972968, 881024751), (50818760, 52326206), (-284229725, -275516795),
      (47571829, 48913948), (-440164371, -417671436), (-8277197, -7878832)],
    ![(-6294778156, -6143334217), (-284229725, -275516795), (3617940361, 3724316335),
      (-190790599, -184986130), (8156544772, 8766109480), (142917794, 149632023)],
    ![(744555748, 763809469), (47571829, 48913948), (-190790599, -184986130),
      (47481993, 48740479), (-233329540, -222579544), (-3847956, -3606425)],
    ![(-11001451974, -10593459553), (-440164371, -417671436), (8156544772, 8766109480),
      (-233329540, -222579544), (32781943850, 43433204510), (360809235, 425934114)],
    ![(-216487227, -208917888), (-8277197, -7878832), (142917794, 149632023),
      (-3847956, -3606425), (360809235, 425934114), (6363345, 6881151)]]

/-- Integer endpoints in the paper's paired order, before division by the common denominator. -/
def regularIntegralUnits (i j : Fin 3 × Bool) : ℤ × ℤ :=
  regularIntegralUnitTable
    ⟨2 * i.1.val + if i.2 then 1 else 0, by have := i.1.isLt; split <;> omega⟩
    ⟨2 * j.1.val + if j.2 then 1 else 0, by have := j.1.isLt; split <;> omega⟩

/-- The lower endpoint does not exceed the upper endpoint in any of the 36 entries. -/
theorem regularIntegralUnits_le :
    ∀ i j, (regularIntegralUnits i j).1 ≤ (regularIntegralUnits i j).2 := by
  cega [fast]

/-- A compact proposed enclosure of the regular integral over `[1/50,7999/800]`. -/
def regularIntegralBox (i j : Fin 3 × Bool) : RationalInterval :=
  ⟨⟨(regularIntegralUnits i j).1 / (838860800 : ℚ),
    (regularIntegralUnits i j).2 / (838860800 : ℚ)⟩,
    div_le_div_of_nonneg_right
      (by exact_mod_cast regularIntegralUnits_le i j) (by decide)⟩

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration
