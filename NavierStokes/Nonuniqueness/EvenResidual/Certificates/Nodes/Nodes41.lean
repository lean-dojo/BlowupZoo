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
# The even residual pairings at the nodes 1025 to 1049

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

/-- The packed values at the node `1025`. -/
def evNode1025 : ℕ := precomputed% 2280 0x26f8382b969b02cc
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1025)
    (fun v ↦ evenKernel.profStage1 v 1025) 1025)

/-- At `β = 1025π/3612`, the stored values `evNode1025` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1025_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1025)
      (fun v ↦ evenKernel.profStage1 v 1025) 1025 evNode1025 = true := by
  decide +kernel

/-- The packed values at the node `1026`. -/
def evNode1026 : ℕ := precomputed% 2280 0x44828f12ae415203
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1026)
    (fun v ↦ evenKernel.profStage1 v 1026) 1026)

/-- At `β = 1026π/3612`, the stored values `evNode1026` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1026_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1026)
      (fun v ↦ evenKernel.profStage1 v 1026) 1026 evNode1026 = true := by
  decide +kernel

/-- The packed values at the node `1027`. -/
def evNode1027 : ℕ := precomputed% 2280 0x4a27e1fe84210f5f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1027)
    (fun v ↦ evenKernel.profStage1 v 1027) 1027)

/-- At `β = 1027π/3612`, the stored values `evNode1027` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1027_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1027)
      (fun v ↦ evenKernel.profStage1 v 1027) 1027 evNode1027 = true := by
  decide +kernel

/-- The packed values at the node `1028`. -/
def evNode1028 : ℕ := precomputed% 2280 0xc28880f712e57996
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1028)
    (fun v ↦ evenKernel.profStage1 v 1028) 1028)

/-- At `β = 1028π/3612`, the stored values `evNode1028` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1028_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1028)
      (fun v ↦ evenKernel.profStage1 v 1028) 1028 evNode1028 = true := by
  decide +kernel

/-- The packed values at the node `1029`. -/
def evNode1029 : ℕ := precomputed% 2280 0xf4c4c6b5bf61ed5d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1029)
    (fun v ↦ evenKernel.profStage1 v 1029) 1029)

/-- At `β = 1029π/3612`, the stored values `evNode1029` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1029_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1029)
      (fun v ↦ evenKernel.profStage1 v 1029) 1029 evNode1029 = true := by
  decide +kernel

/-- The packed values at the node `1030`. -/
def evNode1030 : ℕ := precomputed% 2280 0xf6a15f9919d20213
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1030)
    (fun v ↦ evenKernel.profStage1 v 1030) 1030)

/-- At `β = 1030π/3612`, the stored values `evNode1030` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1030_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1030)
      (fun v ↦ evenKernel.profStage1 v 1030) 1030 evNode1030 = true := by
  decide +kernel

/-- The packed values at the node `1031`. -/
def evNode1031 : ℕ := precomputed% 2280 0x647d1f6443e9510e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1031)
    (fun v ↦ evenKernel.profStage1 v 1031) 1031)

/-- At `β = 1031π/3612`, the stored values `evNode1031` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1031_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1031)
      (fun v ↦ evenKernel.profStage1 v 1031) 1031 evNode1031 = true := by
  decide +kernel

/-- The packed values at the node `1032`. -/
def evNode1032 : ℕ := precomputed% 2280 0x04a483aeb1a50134
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1032)
    (fun v ↦ evenKernel.profStage1 v 1032) 1032)

/-- At `β = 1032π/3612`, the stored values `evNode1032` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1032_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1032)
      (fun v ↦ evenKernel.profStage1 v 1032) 1032 evNode1032 = true := by
  decide +kernel

/-- The packed values at the node `1033`. -/
def evNode1033 : ℕ := precomputed% 2280 0x815a1d10aec19785
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1033)
    (fun v ↦ evenKernel.profStage1 v 1033) 1033)

/-- At `β = 1033π/3612`, the stored values `evNode1033` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1033_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1033)
      (fun v ↦ evenKernel.profStage1 v 1033) 1033 evNode1033 = true := by
  decide +kernel

/-- The packed values at the node `1034`. -/
def evNode1034 : ℕ := precomputed% 2280 0xfa8fa505aeeb7e40
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1034)
    (fun v ↦ evenKernel.profStage1 v 1034) 1034)

/-- At `β = 1034π/3612`, the stored values `evNode1034` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1034_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1034)
      (fun v ↦ evenKernel.profStage1 v 1034) 1034 evNode1034 = true := by
  decide +kernel

/-- The packed values at the node `1035`. -/
def evNode1035 : ℕ := precomputed% 2280 0x3f92778fda6a1882
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1035)
    (fun v ↦ evenKernel.profStage1 v 1035) 1035)

/-- At `β = 1035π/3612`, the stored values `evNode1035` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1035_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1035)
      (fun v ↦ evenKernel.profStage1 v 1035) 1035 evNode1035 = true := by
  decide +kernel

/-- The packed values at the node `1036`. -/
def evNode1036 : ℕ := precomputed% 2280 0x4a7e6cacfc2d898a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1036)
    (fun v ↦ evenKernel.profStage1 v 1036) 1036)

/-- At `β = 1036π/3612`, the stored values `evNode1036` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1036_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1036)
      (fun v ↦ evenKernel.profStage1 v 1036) 1036 evNode1036 = true := by
  decide +kernel

/-- The packed values at the node `1037`. -/
def evNode1037 : ℕ := precomputed% 2280 0x6cbfcd3203cb57f0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1037)
    (fun v ↦ evenKernel.profStage1 v 1037) 1037)

/-- At `β = 1037π/3612`, the stored values `evNode1037` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1037_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1037)
      (fun v ↦ evenKernel.profStage1 v 1037) 1037 evNode1037 = true := by
  decide +kernel

/-- The packed values at the node `1038`. -/
def evNode1038 : ℕ := precomputed% 2280 0x4ce8a7da1ecca816
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1038)
    (fun v ↦ evenKernel.profStage1 v 1038) 1038)

/-- At `β = 1038π/3612`, the stored values `evNode1038` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1038_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1038)
      (fun v ↦ evenKernel.profStage1 v 1038) 1038 evNode1038 = true := by
  decide +kernel

/-- The packed values at the node `1039`. -/
def evNode1039 : ℕ := precomputed% 2280 0xbab252be1fac3f1c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1039)
    (fun v ↦ evenKernel.profStage1 v 1039) 1039)

/-- At `β = 1039π/3612`, the stored values `evNode1039` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1039_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1039)
      (fun v ↦ evenKernel.profStage1 v 1039) 1039 evNode1039 = true := by
  decide +kernel

/-- The packed values at the node `1040`. -/
def evNode1040 : ℕ := precomputed% 2280 0x5d48d208975246d3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1040)
    (fun v ↦ evenKernel.profStage1 v 1040) 1040)

/-- At `β = 1040π/3612`, the stored values `evNode1040` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1040_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1040)
      (fun v ↦ evenKernel.profStage1 v 1040) 1040 evNode1040 = true := by
  decide +kernel

/-- The packed values at the node `1041`. -/
def evNode1041 : ℕ := precomputed% 2280 0x148285055cc32299
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1041)
    (fun v ↦ evenKernel.profStage1 v 1041) 1041)

/-- At `β = 1041π/3612`, the stored values `evNode1041` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1041_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1041)
      (fun v ↦ evenKernel.profStage1 v 1041) 1041 evNode1041 = true := by
  decide +kernel

/-- The packed values at the node `1042`. -/
def evNode1042 : ℕ := precomputed% 2280 0x39a987bf59679fe3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1042)
    (fun v ↦ evenKernel.profStage1 v 1042) 1042)

/-- At `β = 1042π/3612`, the stored values `evNode1042` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1042_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1042)
      (fun v ↦ evenKernel.profStage1 v 1042) 1042 evNode1042 = true := by
  decide +kernel

/-- The packed values at the node `1043`. -/
def evNode1043 : ℕ := precomputed% 2280 0x1f489bd09dfc4a2b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1043)
    (fun v ↦ evenKernel.profStage1 v 1043) 1043)

/-- At `β = 1043π/3612`, the stored values `evNode1043` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1043_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1043)
      (fun v ↦ evenKernel.profStage1 v 1043) 1043 evNode1043 = true := by
  decide +kernel

/-- The packed values at the node `1044`. -/
def evNode1044 : ℕ := precomputed% 2280 0x9fdab0f79f35daa7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1044)
    (fun v ↦ evenKernel.profStage1 v 1044) 1044)

/-- At `β = 1044π/3612`, the stored values `evNode1044` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1044_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1044)
      (fun v ↦ evenKernel.profStage1 v 1044) 1044 evNode1044 = true := by
  decide +kernel

/-- The packed values at the node `1045`. -/
def evNode1045 : ℕ := precomputed% 2280 0x6119f28386a822a9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1045)
    (fun v ↦ evenKernel.profStage1 v 1045) 1045)

/-- At `β = 1045π/3612`, the stored values `evNode1045` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1045_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1045)
      (fun v ↦ evenKernel.profStage1 v 1045) 1045 evNode1045 = true := by
  decide +kernel

/-- The packed values at the node `1046`. -/
def evNode1046 : ℕ := precomputed% 2280 0xa2907d6b08f87fef
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1046)
    (fun v ↦ evenKernel.profStage1 v 1046) 1046)

/-- At `β = 1046π/3612`, the stored values `evNode1046` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1046_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1046)
      (fun v ↦ evenKernel.profStage1 v 1046) 1046 evNode1046 = true := by
  decide +kernel

/-- The packed values at the node `1047`. -/
def evNode1047 : ℕ := precomputed% 2280 0xad320778c65dbba2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1047)
    (fun v ↦ evenKernel.profStage1 v 1047) 1047)

/-- At `β = 1047π/3612`, the stored values `evNode1047` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1047_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1047)
      (fun v ↦ evenKernel.profStage1 v 1047) 1047 evNode1047 = true := by
  decide +kernel

/-- The packed values at the node `1048`. -/
def evNode1048 : ℕ := precomputed% 2280 0x99c3dc8145f46eb0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1048)
    (fun v ↦ evenKernel.profStage1 v 1048) 1048)

/-- At `β = 1048π/3612`, the stored values `evNode1048` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1048_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1048)
      (fun v ↦ evenKernel.profStage1 v 1048) 1048 evNode1048 = true := by
  decide +kernel

/-- The packed values at the node `1049`. -/
def evNode1049 : ℕ := precomputed% 2280 0x14c6a0d9548b5c72
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1049)
    (fun v ↦ evenKernel.profStage1 v 1049) 1049)

/-- At `β = 1049π/3612`, the stored values `evNode1049` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1049_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1049)
      (fun v ↦ evenKernel.profStage1 v 1049) 1049 evNode1049 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
