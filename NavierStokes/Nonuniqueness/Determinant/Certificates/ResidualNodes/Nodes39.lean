/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualInstance
public import CAS.Numerics.NatLiteral
public import NavierStokes.Nonuniqueness.Precomputed

-- Compiled producers for precomputed% verify/write; read mode checks the source term.
meta import NavierStokes.Nonuniqueness.Precomputed -- shake: keep
meta import NavierStokes.Nonuniqueness.Determinant.ResidualInstance -- shake: keep

/-!
# The residual pairings at the nodes 975 to 999

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `975`. -/
def resNode975 : ℕ := precomputed% 26775 0x952fd5a48651dc2b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 975)
    (fun v ↦ residualKernel.profStage1 v 975) 975)

/-- At `β = 975π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode975`. -/
theorem resNode975_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 975)
      (fun v ↦ residualKernel.profStage1 v 975) 975 resNode975 = true := by
  decide +kernel

/-- The packed pairings at the node `976`. -/
def resNode976 : ℕ := precomputed% 26775 0xa75cd2e73480f661
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 976)
    (fun v ↦ residualKernel.profStage1 v 976) 976)

/-- At `β = 976π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode976`. -/
theorem resNode976_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 976)
      (fun v ↦ residualKernel.profStage1 v 976) 976 resNode976 = true := by
  decide +kernel

/-- The packed pairings at the node `977`. -/
def resNode977 : ℕ := precomputed% 26775 0x6451d55e276e75a3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 977)
    (fun v ↦ residualKernel.profStage1 v 977) 977)

/-- At `β = 977π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode977`. -/
theorem resNode977_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 977)
      (fun v ↦ residualKernel.profStage1 v 977) 977 resNode977 = true := by
  decide +kernel

/-- The packed pairings at the node `978`. -/
def resNode978 : ℕ := precomputed% 26775 0x19adc96040c34f4c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 978)
    (fun v ↦ residualKernel.profStage1 v 978) 978)

/-- At `β = 978π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode978`. -/
theorem resNode978_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 978)
      (fun v ↦ residualKernel.profStage1 v 978) 978 resNode978 = true := by
  decide +kernel

/-- The packed pairings at the node `979`. -/
def resNode979 : ℕ := precomputed% 26775 0x0e657390b99a5540
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 979)
    (fun v ↦ residualKernel.profStage1 v 979) 979)

/-- At `β = 979π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode979`. -/
theorem resNode979_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 979)
      (fun v ↦ residualKernel.profStage1 v 979) 979 resNode979 = true := by
  decide +kernel

/-- The packed pairings at the node `980`. -/
def resNode980 : ℕ := precomputed% 26775 0x3be5320b1e19416f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 980)
    (fun v ↦ residualKernel.profStage1 v 980) 980)

/-- At `β = 980π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode980`. -/
theorem resNode980_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 980)
      (fun v ↦ residualKernel.profStage1 v 980) 980 resNode980 = true := by
  decide +kernel

/-- The packed pairings at the node `981`. -/
def resNode981 : ℕ := precomputed% 26775 0xe9909b8b151cd5d2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 981)
    (fun v ↦ residualKernel.profStage1 v 981) 981)

/-- At `β = 981π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode981`. -/
theorem resNode981_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 981)
      (fun v ↦ residualKernel.profStage1 v 981) 981 resNode981 = true := by
  decide +kernel

/-- The packed pairings at the node `982`. -/
def resNode982 : ℕ := precomputed% 26775 0x629e1dd4762201e5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 982)
    (fun v ↦ residualKernel.profStage1 v 982) 982)

/-- At `β = 982π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode982`. -/
theorem resNode982_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 982)
      (fun v ↦ residualKernel.profStage1 v 982) 982 resNode982 = true := by
  decide +kernel

/-- The packed pairings at the node `983`. -/
def resNode983 : ℕ := precomputed% 26775 0xe1a0082f5061f767
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 983)
    (fun v ↦ residualKernel.profStage1 v 983) 983)

/-- At `β = 983π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode983`. -/
theorem resNode983_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 983)
      (fun v ↦ residualKernel.profStage1 v 983) 983 resNode983 = true := by
  decide +kernel

/-- The packed pairings at the node `984`. -/
def resNode984 : ℕ := precomputed% 26775 0x3ffe9ce048ef280c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 984)
    (fun v ↦ residualKernel.profStage1 v 984) 984)

/-- At `β = 984π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode984`. -/
theorem resNode984_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 984)
      (fun v ↦ residualKernel.profStage1 v 984) 984 resNode984 = true := by
  decide +kernel

/-- The packed pairings at the node `985`. -/
def resNode985 : ℕ := precomputed% 26775 0x47a5217bee1ff3b4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 985)
    (fun v ↦ residualKernel.profStage1 v 985) 985)

/-- At `β = 985π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode985`. -/
theorem resNode985_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 985)
      (fun v ↦ residualKernel.profStage1 v 985) 985 resNode985 = true := by
  decide +kernel

/-- The packed pairings at the node `986`. -/
def resNode986 : ℕ := precomputed% 26775 0xd867d10b8357a5da
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 986)
    (fun v ↦ residualKernel.profStage1 v 986) 986)

/-- At `β = 986π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode986`. -/
theorem resNode986_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 986)
      (fun v ↦ residualKernel.profStage1 v 986) 986 resNode986 = true := by
  decide +kernel

/-- The packed pairings at the node `987`. -/
def resNode987 : ℕ := precomputed% 26775 0x05db7fa4e5ea1c67
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 987)
    (fun v ↦ residualKernel.profStage1 v 987) 987)

/-- At `β = 987π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode987`. -/
theorem resNode987_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 987)
      (fun v ↦ residualKernel.profStage1 v 987) 987 resNode987 = true := by
  decide +kernel

/-- The packed pairings at the node `988`. -/
def resNode988 : ℕ := precomputed% 26775 0x223de88269bbe852
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 988)
    (fun v ↦ residualKernel.profStage1 v 988) 988)

/-- At `β = 988π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode988`. -/
theorem resNode988_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 988)
      (fun v ↦ residualKernel.profStage1 v 988) 988 resNode988 = true := by
  decide +kernel

/-- The packed pairings at the node `989`. -/
def resNode989 : ℕ := precomputed% 26775 0xe4b0e46d77b0890b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 989)
    (fun v ↦ residualKernel.profStage1 v 989) 989)

/-- At `β = 989π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode989`. -/
theorem resNode989_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 989)
      (fun v ↦ residualKernel.profStage1 v 989) 989 resNode989 = true := by
  decide +kernel

/-- The packed pairings at the node `990`. -/
def resNode990 : ℕ := precomputed% 26775 0xa94341c786f428c0
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 990)
    (fun v ↦ residualKernel.profStage1 v 990) 990)

/-- At `β = 990π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode990`. -/
theorem resNode990_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 990)
      (fun v ↦ residualKernel.profStage1 v 990) 990 resNode990 = true := by
  decide +kernel

/-- The packed pairings at the node `991`. -/
def resNode991 : ℕ := precomputed% 26775 0xfeeeac9485145b1a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 991)
    (fun v ↦ residualKernel.profStage1 v 991) 991)

/-- At `β = 991π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode991`. -/
theorem resNode991_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 991)
      (fun v ↦ residualKernel.profStage1 v 991) 991 resNode991 = true := by
  decide +kernel

/-- The packed pairings at the node `992`. -/
def resNode992 : ℕ := precomputed% 26775 0xc24ea44117037feb
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 992)
    (fun v ↦ residualKernel.profStage1 v 992) 992)

/-- At `β = 992π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode992`. -/
theorem resNode992_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 992)
      (fun v ↦ residualKernel.profStage1 v 992) 992 resNode992 = true := by
  decide +kernel

/-- The packed pairings at the node `993`. -/
def resNode993 : ℕ := precomputed% 26775 0x011fbaa0d3f93979
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 993)
    (fun v ↦ residualKernel.profStage1 v 993) 993)

/-- At `β = 993π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode993`. -/
theorem resNode993_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 993)
      (fun v ↦ residualKernel.profStage1 v 993) 993 resNode993 = true := by
  decide +kernel

/-- The packed pairings at the node `994`. -/
def resNode994 : ℕ := precomputed% 26775 0x24948195932074d6
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 994)
    (fun v ↦ residualKernel.profStage1 v 994) 994)

/-- At `β = 994π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode994`. -/
theorem resNode994_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 994)
      (fun v ↦ residualKernel.profStage1 v 994) 994 resNode994 = true := by
  decide +kernel

/-- The packed pairings at the node `995`. -/
def resNode995 : ℕ := precomputed% 26775 0xef83d480e8195c98
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 995)
    (fun v ↦ residualKernel.profStage1 v 995) 995)

/-- At `β = 995π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode995`. -/
theorem resNode995_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 995)
      (fun v ↦ residualKernel.profStage1 v 995) 995 resNode995 = true := by
  decide +kernel

/-- The packed pairings at the node `996`. -/
def resNode996 : ℕ := precomputed% 26775 0x4497c77e4607bc92
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 996)
    (fun v ↦ residualKernel.profStage1 v 996) 996)

/-- At `β = 996π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode996`. -/
theorem resNode996_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 996)
      (fun v ↦ residualKernel.profStage1 v 996) 996 resNode996 = true := by
  decide +kernel

/-- The packed pairings at the node `997`. -/
def resNode997 : ℕ := precomputed% 26775 0xa54ee0a54b1e06cb
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 997)
    (fun v ↦ residualKernel.profStage1 v 997) 997)

/-- At `β = 997π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode997`. -/
theorem resNode997_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 997)
      (fun v ↦ residualKernel.profStage1 v 997) 997 resNode997 = true := by
  decide +kernel

/-- The packed pairings at the node `998`. -/
def resNode998 : ℕ := precomputed% 26775 0xdcf8ba2dbc0ff123
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 998)
    (fun v ↦ residualKernel.profStage1 v 998) 998)

/-- At `β = 998π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode998`. -/
theorem resNode998_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 998)
      (fun v ↦ residualKernel.profStage1 v 998) 998 resNode998 = true := by
  decide +kernel

/-- The packed pairings at the node `999`. -/
def resNode999 : ℕ := precomputed% 26775 0x4ff7906e15048ec2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 999)
    (fun v ↦ residualKernel.profStage1 v 999) 999)

/-- At `β = 999π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode999`. -/
theorem resNode999_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 999)
      (fun v ↦ residualKernel.profStage1 v 999) 999 resNode999 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
