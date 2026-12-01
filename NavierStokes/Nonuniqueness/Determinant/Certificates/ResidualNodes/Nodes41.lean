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
# The residual pairings at the nodes 1025 to 1049

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `1025`. -/
def resNode1025 : ℕ := precomputed% 26775 0x1407e9b9b5bb466d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1025)
    (fun v ↦ residualKernel.profStage1 v 1025) 1025)

/-- At `β = 1025π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1025`. -/
theorem resNode1025_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1025)
      (fun v ↦ residualKernel.profStage1 v 1025) 1025 resNode1025 = true := by
  decide +kernel

/-- The packed pairings at the node `1026`. -/
def resNode1026 : ℕ := precomputed% 26775 0xb976844b3d14c7dd
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1026)
    (fun v ↦ residualKernel.profStage1 v 1026) 1026)

/-- At `β = 1026π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1026`. -/
theorem resNode1026_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1026)
      (fun v ↦ residualKernel.profStage1 v 1026) 1026 resNode1026 = true := by
  decide +kernel

/-- The packed pairings at the node `1027`. -/
def resNode1027 : ℕ := precomputed% 26775 0xcfad5b5e68be225e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1027)
    (fun v ↦ residualKernel.profStage1 v 1027) 1027)

/-- At `β = 1027π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1027`. -/
theorem resNode1027_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1027)
      (fun v ↦ residualKernel.profStage1 v 1027) 1027 resNode1027 = true := by
  decide +kernel

/-- The packed pairings at the node `1028`. -/
def resNode1028 : ℕ := precomputed% 26775 0xdf9a91e8166400b3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1028)
    (fun v ↦ residualKernel.profStage1 v 1028) 1028)

/-- At `β = 1028π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1028`. -/
theorem resNode1028_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1028)
      (fun v ↦ residualKernel.profStage1 v 1028) 1028 resNode1028 = true := by
  decide +kernel

/-- The packed pairings at the node `1029`. -/
def resNode1029 : ℕ := precomputed% 26775 0xa97dc485944958ea
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1029)
    (fun v ↦ residualKernel.profStage1 v 1029) 1029)

/-- At `β = 1029π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1029`. -/
theorem resNode1029_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1029)
      (fun v ↦ residualKernel.profStage1 v 1029) 1029 resNode1029 = true := by
  decide +kernel

/-- The packed pairings at the node `1030`. -/
def resNode1030 : ℕ := precomputed% 26775 0x9c1c71d63cd92615
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1030)
    (fun v ↦ residualKernel.profStage1 v 1030) 1030)

/-- At `β = 1030π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1030`. -/
theorem resNode1030_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1030)
      (fun v ↦ residualKernel.profStage1 v 1030) 1030 resNode1030 = true := by
  decide +kernel

/-- The packed pairings at the node `1031`. -/
def resNode1031 : ℕ := precomputed% 26775 0xc96c41cbba87e70d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1031)
    (fun v ↦ residualKernel.profStage1 v 1031) 1031)

/-- At `β = 1031π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1031`. -/
theorem resNode1031_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1031)
      (fun v ↦ residualKernel.profStage1 v 1031) 1031 resNode1031 = true := by
  decide +kernel

/-- The packed pairings at the node `1032`. -/
def resNode1032 : ℕ := precomputed% 26775 0x393c1403c36d28fe
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1032)
    (fun v ↦ residualKernel.profStage1 v 1032) 1032)

/-- At `β = 1032π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1032`. -/
theorem resNode1032_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1032)
      (fun v ↦ residualKernel.profStage1 v 1032) 1032 resNode1032 = true := by
  decide +kernel

/-- The packed pairings at the node `1033`. -/
def resNode1033 : ℕ := precomputed% 26775 0x779afe67553e772a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1033)
    (fun v ↦ residualKernel.profStage1 v 1033) 1033)

/-- At `β = 1033π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1033`. -/
theorem resNode1033_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1033)
      (fun v ↦ residualKernel.profStage1 v 1033) 1033 resNode1033 = true := by
  decide +kernel

/-- The packed pairings at the node `1034`. -/
def resNode1034 : ℕ := precomputed% 26775 0x0eb8af2848727f76
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1034)
    (fun v ↦ residualKernel.profStage1 v 1034) 1034)

/-- At `β = 1034π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1034`. -/
theorem resNode1034_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1034)
      (fun v ↦ residualKernel.profStage1 v 1034) 1034 resNode1034 = true := by
  decide +kernel

/-- The packed pairings at the node `1035`. -/
def resNode1035 : ℕ := precomputed% 26775 0xe73470c139079155
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1035)
    (fun v ↦ residualKernel.profStage1 v 1035) 1035)

/-- At `β = 1035π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1035`. -/
theorem resNode1035_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1035)
      (fun v ↦ residualKernel.profStage1 v 1035) 1035 resNode1035 = true := by
  decide +kernel

/-- The packed pairings at the node `1036`. -/
def resNode1036 : ℕ := precomputed% 26775 0xd51255f697636996
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1036)
    (fun v ↦ residualKernel.profStage1 v 1036) 1036)

/-- At `β = 1036π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1036`. -/
theorem resNode1036_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1036)
      (fun v ↦ residualKernel.profStage1 v 1036) 1036 resNode1036 = true := by
  decide +kernel

/-- The packed pairings at the node `1037`. -/
def resNode1037 : ℕ := precomputed% 26775 0xead07f224728d857
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1037)
    (fun v ↦ residualKernel.profStage1 v 1037) 1037)

/-- At `β = 1037π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1037`. -/
theorem resNode1037_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1037)
      (fun v ↦ residualKernel.profStage1 v 1037) 1037 resNode1037 = true := by
  decide +kernel

/-- The packed pairings at the node `1038`. -/
def resNode1038 : ℕ := precomputed% 26775 0x52650ecbd4e72702
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1038)
    (fun v ↦ residualKernel.profStage1 v 1038) 1038)

/-- At `β = 1038π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1038`. -/
theorem resNode1038_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1038)
      (fun v ↦ residualKernel.profStage1 v 1038) 1038 resNode1038 = true := by
  decide +kernel

/-- The packed pairings at the node `1039`. -/
def resNode1039 : ℕ := precomputed% 26775 0xed1e7dadb0687b55
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1039)
    (fun v ↦ residualKernel.profStage1 v 1039) 1039)

/-- At `β = 1039π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1039`. -/
theorem resNode1039_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1039)
      (fun v ↦ residualKernel.profStage1 v 1039) 1039 resNode1039 = true := by
  decide +kernel

/-- The packed pairings at the node `1040`. -/
def resNode1040 : ℕ := precomputed% 26775 0x1aad96ed9b7911ab
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1040)
    (fun v ↦ residualKernel.profStage1 v 1040) 1040)

/-- At `β = 1040π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1040`. -/
theorem resNode1040_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1040)
      (fun v ↦ residualKernel.profStage1 v 1040) 1040 resNode1040 = true := by
  decide +kernel

/-- The packed pairings at the node `1041`. -/
def resNode1041 : ℕ := precomputed% 26775 0x990ab4c5dca5d84a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1041)
    (fun v ↦ residualKernel.profStage1 v 1041) 1041)

/-- At `β = 1041π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1041`. -/
theorem resNode1041_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1041)
      (fun v ↦ residualKernel.profStage1 v 1041) 1041 resNode1041 = true := by
  decide +kernel

/-- The packed pairings at the node `1042`. -/
def resNode1042 : ℕ := precomputed% 26775 0x003cee8ce8bf379c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1042)
    (fun v ↦ residualKernel.profStage1 v 1042) 1042)

/-- At `β = 1042π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1042`. -/
theorem resNode1042_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1042)
      (fun v ↦ residualKernel.profStage1 v 1042) 1042 resNode1042 = true := by
  decide +kernel

/-- The packed pairings at the node `1043`. -/
def resNode1043 : ℕ := precomputed% 26775 0x3d9e0e82c7220c2c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1043)
    (fun v ↦ residualKernel.profStage1 v 1043) 1043)

/-- At `β = 1043π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1043`. -/
theorem resNode1043_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1043)
      (fun v ↦ residualKernel.profStage1 v 1043) 1043 resNode1043 = true := by
  decide +kernel

/-- The packed pairings at the node `1044`. -/
def resNode1044 : ℕ := precomputed% 26775 0x5f67b29ad4f8fb11
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1044)
    (fun v ↦ residualKernel.profStage1 v 1044) 1044)

/-- At `β = 1044π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1044`. -/
theorem resNode1044_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1044)
      (fun v ↦ residualKernel.profStage1 v 1044) 1044 resNode1044 = true := by
  decide +kernel

/-- The packed pairings at the node `1045`. -/
def resNode1045 : ℕ := precomputed% 26775 0x11c75388ba2691c5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1045)
    (fun v ↦ residualKernel.profStage1 v 1045) 1045)

/-- At `β = 1045π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1045`. -/
theorem resNode1045_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1045)
      (fun v ↦ residualKernel.profStage1 v 1045) 1045 resNode1045 = true := by
  decide +kernel

/-- The packed pairings at the node `1046`. -/
def resNode1046 : ℕ := precomputed% 26775 0x9d27e2dd4fcb5eee
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1046)
    (fun v ↦ residualKernel.profStage1 v 1046) 1046)

/-- At `β = 1046π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1046`. -/
theorem resNode1046_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1046)
      (fun v ↦ residualKernel.profStage1 v 1046) 1046 resNode1046 = true := by
  decide +kernel

/-- The packed pairings at the node `1047`. -/
def resNode1047 : ℕ := precomputed% 26775 0x1b9a337a5bb2bafc
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1047)
    (fun v ↦ residualKernel.profStage1 v 1047) 1047)

/-- At `β = 1047π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1047`. -/
theorem resNode1047_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1047)
      (fun v ↦ residualKernel.profStage1 v 1047) 1047 resNode1047 = true := by
  decide +kernel

/-- The packed pairings at the node `1048`. -/
def resNode1048 : ℕ := precomputed% 26775 0xf0293045f6e64265
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1048)
    (fun v ↦ residualKernel.profStage1 v 1048) 1048)

/-- At `β = 1048π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1048`. -/
theorem resNode1048_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1048)
      (fun v ↦ residualKernel.profStage1 v 1048) 1048 resNode1048 = true := by
  decide +kernel

/-- The packed pairings at the node `1049`. -/
def resNode1049 : ℕ := precomputed% 26775 0x101e1a8ebb80a02d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1049)
    (fun v ↦ residualKernel.profStage1 v 1049) 1049)

/-- At `β = 1049π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1049`. -/
theorem resNode1049_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1049)
      (fun v ↦ residualKernel.profStage1 v 1049) 1049 resNode1049 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
