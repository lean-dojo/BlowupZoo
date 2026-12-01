/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualPLists
public import CAS.Numerics.PackedLinearAlgebra
public import CAS.Numerics.PackedListComb

/-!
# The rows of the subtracted table `P`

Every row of the three components of `P` has entries at most `2 ^ 44` in absolute value, and the
stored sums of the lists are their sums. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Every stored row of component `0` of the subtracted table `P` (source `4`) satisfies the
`3750`-slot signed guard with parameter `45` (bound `2^44`) in `128`-bit slots. -/
theorem resData4_guard : resData4.all (signedGuardCheck 128 45 3750) = true := by
  decide +kernel

/-- The stored sum of component `0` of the subtracted table `P` equals the packed row sum of
`resData4`. -/
theorem resDataSum4_check : resDataSum4 = listRowSum resData4 := by
  decide +kernel

/-- Every stored row of component `1` of the subtracted table `P` (source `5`) satisfies the
`3750`-slot signed guard with parameter `45` (bound `2^44`) in `128`-bit slots. -/
theorem resData5_guard : resData5.all (signedGuardCheck 128 45 3750) = true := by
  decide +kernel

/-- The stored sum of component `1` of the subtracted table `P` equals the packed row sum of
`resData5`. -/
theorem resDataSum5_check : resDataSum5 = listRowSum resData5 := by
  decide +kernel

/-- Every stored row of component `2` of the subtracted table `P` (source `6`) satisfies the
`3750`-slot signed guard with parameter `45` (bound `2^44`) in `128`-bit slots. -/
theorem resData6_guard : resData6.all (signedGuardCheck 128 45 3750) = true := by
  decide +kernel

/-- The stored sum of component `2` of the subtracted table `P` equals the packed row sum of
`resData6`. -/
theorem resDataSum6_check : resDataSum6 = listRowSum resData6 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
