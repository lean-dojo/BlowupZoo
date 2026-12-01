/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.PublishedCompensationData
public import CAS.Numerics.BinaryGridEvaluation
public import CAS.Numerics.PackedSlots
import CAS.Numerics.BinaryGridShards

-- Runtime producers for the generated cega [fast] check in the native profile.
meta import FloatLib.Numerics.Enclosure.Interval.BinaryGrid -- shake: keep
meta import NavierStokes.Nonuniqueness.Profile.PublishedCompensationData -- shake: keep

/-!
# Exact integer-grid coefficient shard: A23Block3

Source rows 90 through 119 of the A23 coefficient table, as 4500 exact integer
numerators on the common 128-bit grid read from `Data/Compensation/Grid/A23_3.json`.
A `cega [fast]` replay checks every numerator against its decoded binary64 source coefficient.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

binary_grid_shard publishedCompensationGridNumeratorA23Block3
  (leaf := gridLeafA23Block3) (row := gridRowA23Block3)
  (source := publishedCompensationCoefficient 4) (offset := 90)
  (check := publishedCompensation_grid_coefficient_A23Block3)
  (include_str "../Data/Compensation/Grid/A23_3.json")

end NavierStokes.SpectralProfile
