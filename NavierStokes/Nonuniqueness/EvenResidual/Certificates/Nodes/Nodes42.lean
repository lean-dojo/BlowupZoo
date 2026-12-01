/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Instance
public import CAS.Numerics.NatLiteral
public import NavierStokes.Nonuniqueness.Precomputed

-- Compiled producers for precomputed% verify/write; read mode checks the source term.
meta import NavierStokes.Nonuniqueness.Precomputed -- shake: keep
meta import NavierStokes.Nonuniqueness.EvenResidual.Instance -- shake: keep

/-!
# The even residual pairings at the nodes 1050 to 1074

For every node `j` of this range, `evNode j` stores the packed pairings of the 19 stored even
fields, each with itself, and the squared norms of their rounded rows at `β = jπ/3612` (computed
beforehand by the compiled code of `evNodePack` and read from its data file by `precomputed%`), and
the kernel checks `evNodeCheck` with it: the bounds of the node constants, the guards of the
scalars, of the series and of the rounded residual rows, and the packed values equal to the stored
value. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The packed values at the node `1050`. -/
def evNode1050 : ℕ := precomputed% 2280 0x1b6ca3b6b6cc9ea9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1050)
    (fun v ↦ evenKernel.profStage1 v 1050) 1050)

/-- At `β = 1050π/3612`, the stored values `evNode1050` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1050_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1050)
      (fun v ↦ evenKernel.profStage1 v 1050) 1050 evNode1050 = true := by
  decide +kernel

/-- The packed values at the node `1051`. -/
def evNode1051 : ℕ := precomputed% 2280 0x512386a2523f1b15
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1051)
    (fun v ↦ evenKernel.profStage1 v 1051) 1051)

/-- At `β = 1051π/3612`, the stored values `evNode1051` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1051_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1051)
      (fun v ↦ evenKernel.profStage1 v 1051) 1051 evNode1051 = true := by
  decide +kernel

/-- The packed values at the node `1052`. -/
def evNode1052 : ℕ := precomputed% 2280 0xad7789a06d1e6763
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1052)
    (fun v ↦ evenKernel.profStage1 v 1052) 1052)

/-- At `β = 1052π/3612`, the stored values `evNode1052` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1052_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1052)
      (fun v ↦ evenKernel.profStage1 v 1052) 1052 evNode1052 = true := by
  decide +kernel

/-- The packed values at the node `1053`. -/
def evNode1053 : ℕ := precomputed% 2280 0x6fc7bc59eb7056bd
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1053)
    (fun v ↦ evenKernel.profStage1 v 1053) 1053)

/-- At `β = 1053π/3612`, the stored values `evNode1053` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1053_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1053)
      (fun v ↦ evenKernel.profStage1 v 1053) 1053 evNode1053 = true := by
  decide +kernel

/-- The packed values at the node `1054`. -/
def evNode1054 : ℕ := precomputed% 2280 0x2aeae7031d72ce26
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1054)
    (fun v ↦ evenKernel.profStage1 v 1054) 1054)

/-- At `β = 1054π/3612`, the stored values `evNode1054` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1054_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1054)
      (fun v ↦ evenKernel.profStage1 v 1054) 1054 evNode1054 = true := by
  decide +kernel

/-- The packed values at the node `1055`. -/
def evNode1055 : ℕ := precomputed% 2280 0xfddd9f9074fbf985
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1055)
    (fun v ↦ evenKernel.profStage1 v 1055) 1055)

/-- At `β = 1055π/3612`, the stored values `evNode1055` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1055_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1055)
      (fun v ↦ evenKernel.profStage1 v 1055) 1055 evNode1055 = true := by
  decide +kernel

/-- The packed values at the node `1056`. -/
def evNode1056 : ℕ := precomputed% 2280 0x0b6a3a1f8855bb0d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1056)
    (fun v ↦ evenKernel.profStage1 v 1056) 1056)

/-- At `β = 1056π/3612`, the stored values `evNode1056` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1056_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1056)
      (fun v ↦ evenKernel.profStage1 v 1056) 1056 evNode1056 = true := by
  decide +kernel

/-- The packed values at the node `1057`. -/
def evNode1057 : ℕ := precomputed% 2280 0x9bbf9506e116ee81
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1057)
    (fun v ↦ evenKernel.profStage1 v 1057) 1057)

/-- At `β = 1057π/3612`, the stored values `evNode1057` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1057_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1057)
      (fun v ↦ evenKernel.profStage1 v 1057) 1057 evNode1057 = true := by
  decide +kernel

/-- The packed values at the node `1058`. -/
def evNode1058 : ℕ := precomputed% 2280 0xaf93042f88e366a2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1058)
    (fun v ↦ evenKernel.profStage1 v 1058) 1058)

/-- At `β = 1058π/3612`, the stored values `evNode1058` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1058_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1058)
      (fun v ↦ evenKernel.profStage1 v 1058) 1058 evNode1058 = true := by
  decide +kernel

/-- The packed values at the node `1059`. -/
def evNode1059 : ℕ := precomputed% 2280 0x5680acd6093abb62
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1059)
    (fun v ↦ evenKernel.profStage1 v 1059) 1059)

/-- At `β = 1059π/3612`, the stored values `evNode1059` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1059_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1059)
      (fun v ↦ evenKernel.profStage1 v 1059) 1059 evNode1059 = true := by
  decide +kernel

/-- The packed values at the node `1060`. -/
def evNode1060 : ℕ := precomputed% 2280 0x33f76e4b801068cb
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1060)
    (fun v ↦ evenKernel.profStage1 v 1060) 1060)

/-- At `β = 1060π/3612`, the stored values `evNode1060` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1060_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1060)
      (fun v ↦ evenKernel.profStage1 v 1060) 1060 evNode1060 = true := by
  decide +kernel

/-- The packed values at the node `1061`. -/
def evNode1061 : ℕ := precomputed% 2280 0x77d4df67be15e7bb
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1061)
    (fun v ↦ evenKernel.profStage1 v 1061) 1061)

/-- At `β = 1061π/3612`, the stored values `evNode1061` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1061_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1061)
      (fun v ↦ evenKernel.profStage1 v 1061) 1061 evNode1061 = true := by
  decide +kernel

/-- The packed values at the node `1062`. -/
def evNode1062 : ℕ := precomputed% 2280 0x98a7ebb16d918ea7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1062)
    (fun v ↦ evenKernel.profStage1 v 1062) 1062)

/-- At `β = 1062π/3612`, the stored values `evNode1062` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1062_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1062)
      (fun v ↦ evenKernel.profStage1 v 1062) 1062 evNode1062 = true := by
  decide +kernel

/-- The packed values at the node `1063`. -/
def evNode1063 : ℕ := precomputed% 2280 0xb57199be65d88f5f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1063)
    (fun v ↦ evenKernel.profStage1 v 1063) 1063)

/-- At `β = 1063π/3612`, the stored values `evNode1063` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1063_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1063)
      (fun v ↦ evenKernel.profStage1 v 1063) 1063 evNode1063 = true := by
  decide +kernel

/-- The packed values at the node `1064`. -/
def evNode1064 : ℕ := precomputed% 2280 0x871394731e6031dc
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1064)
    (fun v ↦ evenKernel.profStage1 v 1064) 1064)

/-- At `β = 1064π/3612`, the stored values `evNode1064` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1064_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1064)
      (fun v ↦ evenKernel.profStage1 v 1064) 1064 evNode1064 = true := by
  decide +kernel

/-- The packed values at the node `1065`. -/
def evNode1065 : ℕ := precomputed% 2280 0xe8d12a83f073ed86
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1065)
    (fun v ↦ evenKernel.profStage1 v 1065) 1065)

/-- At `β = 1065π/3612`, the stored values `evNode1065` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1065_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1065)
      (fun v ↦ evenKernel.profStage1 v 1065) 1065 evNode1065 = true := by
  decide +kernel

/-- The packed values at the node `1066`. -/
def evNode1066 : ℕ := precomputed% 2280 0x0fcc22a3fd029776
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1066)
    (fun v ↦ evenKernel.profStage1 v 1066) 1066)

/-- At `β = 1066π/3612`, the stored values `evNode1066` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1066_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1066)
      (fun v ↦ evenKernel.profStage1 v 1066) 1066 evNode1066 = true := by
  decide +kernel

/-- The packed values at the node `1067`. -/
def evNode1067 : ℕ := precomputed% 2280 0xe214dfac8c0bca0e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1067)
    (fun v ↦ evenKernel.profStage1 v 1067) 1067)

/-- At `β = 1067π/3612`, the stored values `evNode1067` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1067_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1067)
      (fun v ↦ evenKernel.profStage1 v 1067) 1067 evNode1067 = true := by
  decide +kernel

/-- The packed values at the node `1068`. -/
def evNode1068 : ℕ := precomputed% 2280 0x0e54dea691a7580e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1068)
    (fun v ↦ evenKernel.profStage1 v 1068) 1068)

/-- At `β = 1068π/3612`, the stored values `evNode1068` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1068_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1068)
      (fun v ↦ evenKernel.profStage1 v 1068) 1068 evNode1068 = true := by
  decide +kernel

/-- The packed values at the node `1069`. -/
def evNode1069 : ℕ := precomputed% 2280 0x49e0e0316462bd41
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1069)
    (fun v ↦ evenKernel.profStage1 v 1069) 1069)

/-- At `β = 1069π/3612`, the stored values `evNode1069` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1069_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1069)
      (fun v ↦ evenKernel.profStage1 v 1069) 1069 evNode1069 = true := by
  decide +kernel

/-- The packed values at the node `1070`. -/
def evNode1070 : ℕ := precomputed% 2280 0x99520125a328a64d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1070)
    (fun v ↦ evenKernel.profStage1 v 1070) 1070)

/-- At `β = 1070π/3612`, the stored values `evNode1070` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1070_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1070)
      (fun v ↦ evenKernel.profStage1 v 1070) 1070 evNode1070 = true := by
  decide +kernel

/-- The packed values at the node `1071`. -/
def evNode1071 : ℕ := precomputed% 2280 0x0c3084d114a6232c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1071)
    (fun v ↦ evenKernel.profStage1 v 1071) 1071)

/-- At `β = 1071π/3612`, the stored values `evNode1071` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1071_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1071)
      (fun v ↦ evenKernel.profStage1 v 1071) 1071 evNode1071 = true := by
  decide +kernel

/-- The packed values at the node `1072`. -/
def evNode1072 : ℕ := precomputed% 2280 0x93c4840234d88fe6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1072)
    (fun v ↦ evenKernel.profStage1 v 1072) 1072)

/-- At `β = 1072π/3612`, the stored values `evNode1072` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1072_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1072)
      (fun v ↦ evenKernel.profStage1 v 1072) 1072 evNode1072 = true := by
  decide +kernel

/-- The packed values at the node `1073`. -/
def evNode1073 : ℕ := precomputed% 2280 0x8ab667769c943d7f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1073)
    (fun v ↦ evenKernel.profStage1 v 1073) 1073)

/-- At `β = 1073π/3612`, the stored values `evNode1073` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1073_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1073)
      (fun v ↦ evenKernel.profStage1 v 1073) 1073 evNode1073 = true := by
  decide +kernel

/-- The packed values at the node `1074`. -/
def evNode1074 : ℕ := precomputed% 2280 0x69cb60984969a882
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1074)
    (fun v ↦ evenKernel.profStage1 v 1074) 1074)

/-- At `β = 1074π/3612`, the stored values `evNode1074` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1074_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1074)
      (fun v ↦ evenKernel.profStage1 v 1074) 1074 evNode1074 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
