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
# The even residual pairings at the nodes 975 to 999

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

/-- The packed values at the node `975`. -/
def evNode975 : ℕ := precomputed% 2280 0x19f8a8b1989d1ea7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 975)
    (fun v ↦ evenKernel.profStage1 v 975) 975)

/-- At `β = 975π/3612`, the stored values `evNode975` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode975_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 975)
      (fun v ↦ evenKernel.profStage1 v 975) 975 evNode975 = true := by
  decide +kernel

/-- The packed values at the node `976`. -/
def evNode976 : ℕ := precomputed% 2280 0xda049fef751d2435
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 976)
    (fun v ↦ evenKernel.profStage1 v 976) 976)

/-- At `β = 976π/3612`, the stored values `evNode976` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode976_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 976)
      (fun v ↦ evenKernel.profStage1 v 976) 976 evNode976 = true := by
  decide +kernel

/-- The packed values at the node `977`. -/
def evNode977 : ℕ := precomputed% 2280 0x19d20cb30151a2dc
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 977)
    (fun v ↦ evenKernel.profStage1 v 977) 977)

/-- At `β = 977π/3612`, the stored values `evNode977` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode977_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 977)
      (fun v ↦ evenKernel.profStage1 v 977) 977 evNode977 = true := by
  decide +kernel

/-- The packed values at the node `978`. -/
def evNode978 : ℕ := precomputed% 2280 0x15517edf5f8957d0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 978)
    (fun v ↦ evenKernel.profStage1 v 978) 978)

/-- At `β = 978π/3612`, the stored values `evNode978` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode978_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 978)
      (fun v ↦ evenKernel.profStage1 v 978) 978 evNode978 = true := by
  decide +kernel

/-- The packed values at the node `979`. -/
def evNode979 : ℕ := precomputed% 2280 0x77deee21c759927a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 979)
    (fun v ↦ evenKernel.profStage1 v 979) 979)

/-- At `β = 979π/3612`, the stored values `evNode979` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode979_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 979)
      (fun v ↦ evenKernel.profStage1 v 979) 979 evNode979 = true := by
  decide +kernel

/-- The packed values at the node `980`. -/
def evNode980 : ℕ := precomputed% 2280 0xea8046bb9e125a82
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 980)
    (fun v ↦ evenKernel.profStage1 v 980) 980)

/-- At `β = 980π/3612`, the stored values `evNode980` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode980_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 980)
      (fun v ↦ evenKernel.profStage1 v 980) 980 evNode980 = true := by
  decide +kernel

/-- The packed values at the node `981`. -/
def evNode981 : ℕ := precomputed% 2280 0xb1b013580c6bfc50
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 981)
    (fun v ↦ evenKernel.profStage1 v 981) 981)

/-- At `β = 981π/3612`, the stored values `evNode981` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode981_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 981)
      (fun v ↦ evenKernel.profStage1 v 981) 981 evNode981 = true := by
  decide +kernel

/-- The packed values at the node `982`. -/
def evNode982 : ℕ := precomputed% 2280 0xcb0e5c679b141ceb
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 982)
    (fun v ↦ evenKernel.profStage1 v 982) 982)

/-- At `β = 982π/3612`, the stored values `evNode982` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode982_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 982)
      (fun v ↦ evenKernel.profStage1 v 982) 982 evNode982 = true := by
  decide +kernel

/-- The packed values at the node `983`. -/
def evNode983 : ℕ := precomputed% 2280 0x94e3d92e57d3357c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 983)
    (fun v ↦ evenKernel.profStage1 v 983) 983)

/-- At `β = 983π/3612`, the stored values `evNode983` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode983_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 983)
      (fun v ↦ evenKernel.profStage1 v 983) 983 evNode983 = true := by
  decide +kernel

/-- The packed values at the node `984`. -/
def evNode984 : ℕ := precomputed% 2280 0x62cefea636291471
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 984)
    (fun v ↦ evenKernel.profStage1 v 984) 984)

/-- At `β = 984π/3612`, the stored values `evNode984` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode984_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 984)
      (fun v ↦ evenKernel.profStage1 v 984) 984 evNode984 = true := by
  decide +kernel

/-- The packed values at the node `985`. -/
def evNode985 : ℕ := precomputed% 2280 0xe7499d539d31c416
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 985)
    (fun v ↦ evenKernel.profStage1 v 985) 985)

/-- At `β = 985π/3612`, the stored values `evNode985` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode985_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 985)
      (fun v ↦ evenKernel.profStage1 v 985) 985 evNode985 = true := by
  decide +kernel

/-- The packed values at the node `986`. -/
def evNode986 : ℕ := precomputed% 2280 0x9edc5f8b1bdb5497
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 986)
    (fun v ↦ evenKernel.profStage1 v 986) 986)

/-- At `β = 986π/3612`, the stored values `evNode986` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode986_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 986)
      (fun v ↦ evenKernel.profStage1 v 986) 986 evNode986 = true := by
  decide +kernel

/-- The packed values at the node `987`. -/
def evNode987 : ℕ := precomputed% 2280 0xbdec76209bf43e2b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 987)
    (fun v ↦ evenKernel.profStage1 v 987) 987)

/-- At `β = 987π/3612`, the stored values `evNode987` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode987_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 987)
      (fun v ↦ evenKernel.profStage1 v 987) 987 evNode987 = true := by
  decide +kernel

/-- The packed values at the node `988`. -/
def evNode988 : ℕ := precomputed% 2280 0xdf04960c9d20b439
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 988)
    (fun v ↦ evenKernel.profStage1 v 988) 988)

/-- At `β = 988π/3612`, the stored values `evNode988` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode988_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 988)
      (fun v ↦ evenKernel.profStage1 v 988) 988 evNode988 = true := by
  decide +kernel

/-- The packed values at the node `989`. -/
def evNode989 : ℕ := precomputed% 2280 0xad26f8e7f749f065
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 989)
    (fun v ↦ evenKernel.profStage1 v 989) 989)

/-- At `β = 989π/3612`, the stored values `evNode989` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode989_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 989)
      (fun v ↦ evenKernel.profStage1 v 989) 989 evNode989 = true := by
  decide +kernel

/-- The packed values at the node `990`. -/
def evNode990 : ℕ := precomputed% 2280 0xcec11fb80ae4ba8b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 990)
    (fun v ↦ evenKernel.profStage1 v 990) 990)

/-- At `β = 990π/3612`, the stored values `evNode990` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode990_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 990)
      (fun v ↦ evenKernel.profStage1 v 990) 990 evNode990 = true := by
  decide +kernel

/-- The packed values at the node `991`. -/
def evNode991 : ℕ := precomputed% 2280 0x0549bd17acc9a001
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 991)
    (fun v ↦ evenKernel.profStage1 v 991) 991)

/-- At `β = 991π/3612`, the stored values `evNode991` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode991_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 991)
      (fun v ↦ evenKernel.profStage1 v 991) 991 evNode991 = true := by
  decide +kernel

/-- The packed values at the node `992`. -/
def evNode992 : ℕ := precomputed% 2280 0x8942e09c7f6ba35c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 992)
    (fun v ↦ evenKernel.profStage1 v 992) 992)

/-- At `β = 992π/3612`, the stored values `evNode992` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode992_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 992)
      (fun v ↦ evenKernel.profStage1 v 992) 992 evNode992 = true := by
  decide +kernel

/-- The packed values at the node `993`. -/
def evNode993 : ℕ := precomputed% 2280 0xe922a5b4eadd7f5d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 993)
    (fun v ↦ evenKernel.profStage1 v 993) 993)

/-- At `β = 993π/3612`, the stored values `evNode993` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode993_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 993)
      (fun v ↦ evenKernel.profStage1 v 993) 993 evNode993 = true := by
  decide +kernel

/-- The packed values at the node `994`. -/
def evNode994 : ℕ := precomputed% 2280 0x768a7665da07be24
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 994)
    (fun v ↦ evenKernel.profStage1 v 994) 994)

/-- At `β = 994π/3612`, the stored values `evNode994` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode994_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 994)
      (fun v ↦ evenKernel.profStage1 v 994) 994 evNode994 = true := by
  decide +kernel

/-- The packed values at the node `995`. -/
def evNode995 : ℕ := precomputed% 2280 0x89d715c971af33ae
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 995)
    (fun v ↦ evenKernel.profStage1 v 995) 995)

/-- At `β = 995π/3612`, the stored values `evNode995` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode995_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 995)
      (fun v ↦ evenKernel.profStage1 v 995) 995 evNode995 = true := by
  decide +kernel

/-- The packed values at the node `996`. -/
def evNode996 : ℕ := precomputed% 2280 0x7c642afb2d296e0c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 996)
    (fun v ↦ evenKernel.profStage1 v 996) 996)

/-- At `β = 996π/3612`, the stored values `evNode996` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode996_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 996)
      (fun v ↦ evenKernel.profStage1 v 996) 996 evNode996 = true := by
  decide +kernel

/-- The packed values at the node `997`. -/
def evNode997 : ℕ := precomputed% 2280 0xd7023a870de1dc10
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 997)
    (fun v ↦ evenKernel.profStage1 v 997) 997)

/-- At `β = 997π/3612`, the stored values `evNode997` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode997_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 997)
      (fun v ↦ evenKernel.profStage1 v 997) 997 evNode997 = true := by
  decide +kernel

/-- The packed values at the node `998`. -/
def evNode998 : ℕ := precomputed% 2280 0x69550f97498103c0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 998)
    (fun v ↦ evenKernel.profStage1 v 998) 998)

/-- At `β = 998π/3612`, the stored values `evNode998` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode998_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 998)
      (fun v ↦ evenKernel.profStage1 v 998) 998 evNode998 = true := by
  decide +kernel

/-- The packed values at the node `999`. -/
def evNode999 : ℕ := precomputed% 2280 0x6e5dbf09422bf9a8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 999)
    (fun v ↦ evenKernel.profStage1 v 999) 999)

/-- At `β = 999π/3612`, the stored values `evNode999` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode999_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 999)
      (fun v ↦ evenKernel.profStage1 v 999) 999 evNode999 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
