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
# The residual pairings at the nodes 150 to 174

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `150`. -/
def resNode150 : ℕ := precomputed% 26775 0x38ecfa511d52ded5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 150)
    (fun v ↦ residualKernel.profStage1 v 150) 150)

/-- At `β = 150π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode150`. -/
theorem resNode150_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 150)
      (fun v ↦ residualKernel.profStage1 v 150) 150 resNode150 = true := by
  decide +kernel

/-- The packed pairings at the node `151`. -/
def resNode151 : ℕ := precomputed% 26775 0x9fdd4a1b62d5419c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 151)
    (fun v ↦ residualKernel.profStage1 v 151) 151)

/-- At `β = 151π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode151`. -/
theorem resNode151_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 151)
      (fun v ↦ residualKernel.profStage1 v 151) 151 resNode151 = true := by
  decide +kernel

/-- The packed pairings at the node `152`. -/
def resNode152 : ℕ := precomputed% 26775 0x86fc26548f41ff8b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 152)
    (fun v ↦ residualKernel.profStage1 v 152) 152)

/-- At `β = 152π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode152`. -/
theorem resNode152_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 152)
      (fun v ↦ residualKernel.profStage1 v 152) 152 resNode152 = true := by
  decide +kernel

/-- The packed pairings at the node `153`. -/
def resNode153 : ℕ := precomputed% 26775 0xb8d06eec06addcdb
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 153)
    (fun v ↦ residualKernel.profStage1 v 153) 153)

/-- At `β = 153π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode153`. -/
theorem resNode153_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 153)
      (fun v ↦ residualKernel.profStage1 v 153) 153 resNode153 = true := by
  decide +kernel

/-- The packed pairings at the node `154`. -/
def resNode154 : ℕ := precomputed% 26775 0xc6cb03037f99ec69
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 154)
    (fun v ↦ residualKernel.profStage1 v 154) 154)

/-- At `β = 154π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode154`. -/
theorem resNode154_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 154)
      (fun v ↦ residualKernel.profStage1 v 154) 154 resNode154 = true := by
  decide +kernel

/-- The packed pairings at the node `155`. -/
def resNode155 : ℕ := precomputed% 26775 0x7b5a959809e29a2d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 155)
    (fun v ↦ residualKernel.profStage1 v 155) 155)

/-- At `β = 155π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode155`. -/
theorem resNode155_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 155)
      (fun v ↦ residualKernel.profStage1 v 155) 155 resNode155 = true := by
  decide +kernel

/-- The packed pairings at the node `156`. -/
def resNode156 : ℕ := precomputed% 26775 0x2b4455eab13753dc
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 156)
    (fun v ↦ residualKernel.profStage1 v 156) 156)

/-- At `β = 156π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode156`. -/
theorem resNode156_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 156)
      (fun v ↦ residualKernel.profStage1 v 156) 156 resNode156 = true := by
  decide +kernel

/-- The packed pairings at the node `157`. -/
def resNode157 : ℕ := precomputed% 26775 0xd1a67986d6c4e471
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 157)
    (fun v ↦ residualKernel.profStage1 v 157) 157)

/-- At `β = 157π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode157`. -/
theorem resNode157_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 157)
      (fun v ↦ residualKernel.profStage1 v 157) 157 resNode157 = true := by
  decide +kernel

/-- The packed pairings at the node `158`. -/
def resNode158 : ℕ := precomputed% 26775 0xa17a970fea711d9f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 158)
    (fun v ↦ residualKernel.profStage1 v 158) 158)

/-- At `β = 158π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode158`. -/
theorem resNode158_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 158)
      (fun v ↦ residualKernel.profStage1 v 158) 158 resNode158 = true := by
  decide +kernel

/-- The packed pairings at the node `159`. -/
def resNode159 : ℕ := precomputed% 26775 0x235e6a1a878b4d8e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 159)
    (fun v ↦ residualKernel.profStage1 v 159) 159)

/-- At `β = 159π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode159`. -/
theorem resNode159_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 159)
      (fun v ↦ residualKernel.profStage1 v 159) 159 resNode159 = true := by
  decide +kernel

/-- The packed pairings at the node `160`. -/
def resNode160 : ℕ := precomputed% 26775 0xd120c8beb4b32af3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 160)
    (fun v ↦ residualKernel.profStage1 v 160) 160)

/-- At `β = 160π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode160`. -/
theorem resNode160_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 160)
      (fun v ↦ residualKernel.profStage1 v 160) 160 resNode160 = true := by
  decide +kernel

/-- The packed pairings at the node `161`. -/
def resNode161 : ℕ := precomputed% 26775 0x9fa0d725a847c5d7
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 161)
    (fun v ↦ residualKernel.profStage1 v 161) 161)

/-- At `β = 161π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode161`. -/
theorem resNode161_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 161)
      (fun v ↦ residualKernel.profStage1 v 161) 161 resNode161 = true := by
  decide +kernel

/-- The packed pairings at the node `162`. -/
def resNode162 : ℕ := precomputed% 26775 0x4eecc541061cfab8
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 162)
    (fun v ↦ residualKernel.profStage1 v 162) 162)

/-- At `β = 162π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode162`. -/
theorem resNode162_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 162)
      (fun v ↦ residualKernel.profStage1 v 162) 162 resNode162 = true := by
  decide +kernel

/-- The packed pairings at the node `163`. -/
def resNode163 : ℕ := precomputed% 26775 0x7a34210d6ec43d8d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 163)
    (fun v ↦ residualKernel.profStage1 v 163) 163)

/-- At `β = 163π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode163`. -/
theorem resNode163_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 163)
      (fun v ↦ residualKernel.profStage1 v 163) 163 resNode163 = true := by
  decide +kernel

/-- The packed pairings at the node `164`. -/
def resNode164 : ℕ := precomputed% 26775 0xc814908d86492490
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 164)
    (fun v ↦ residualKernel.profStage1 v 164) 164)

/-- At `β = 164π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode164`. -/
theorem resNode164_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 164)
      (fun v ↦ residualKernel.profStage1 v 164) 164 resNode164 = true := by
  decide +kernel

/-- The packed pairings at the node `165`. -/
def resNode165 : ℕ := precomputed% 26775 0x6e77ea1e09efbd99
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 165)
    (fun v ↦ residualKernel.profStage1 v 165) 165)

/-- At `β = 165π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode165`. -/
theorem resNode165_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 165)
      (fun v ↦ residualKernel.profStage1 v 165) 165 resNode165 = true := by
  decide +kernel

/-- The packed pairings at the node `166`. -/
def resNode166 : ℕ := precomputed% 26775 0xe1a4b1df25d1f51a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 166)
    (fun v ↦ residualKernel.profStage1 v 166) 166)

/-- At `β = 166π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode166`. -/
theorem resNode166_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 166)
      (fun v ↦ residualKernel.profStage1 v 166) 166 resNode166 = true := by
  decide +kernel

/-- The packed pairings at the node `167`. -/
def resNode167 : ℕ := precomputed% 26775 0xc5f302efb94b449f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 167)
    (fun v ↦ residualKernel.profStage1 v 167) 167)

/-- At `β = 167π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode167`. -/
theorem resNode167_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 167)
      (fun v ↦ residualKernel.profStage1 v 167) 167 resNode167 = true := by
  decide +kernel

/-- The packed pairings at the node `168`. -/
def resNode168 : ℕ := precomputed% 26775 0xa6d70382e7a486b8
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 168)
    (fun v ↦ residualKernel.profStage1 v 168) 168)

/-- At `β = 168π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode168`. -/
theorem resNode168_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 168)
      (fun v ↦ residualKernel.profStage1 v 168) 168 resNode168 = true := by
  decide +kernel

/-- The packed pairings at the node `169`. -/
def resNode169 : ℕ := precomputed% 26775 0x9f713d29e4c043ee
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 169)
    (fun v ↦ residualKernel.profStage1 v 169) 169)

/-- At `β = 169π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode169`. -/
theorem resNode169_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 169)
      (fun v ↦ residualKernel.profStage1 v 169) 169 resNode169 = true := by
  decide +kernel

/-- The packed pairings at the node `170`. -/
def resNode170 : ℕ := precomputed% 26775 0x96663146f1703a85
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 170)
    (fun v ↦ residualKernel.profStage1 v 170) 170)

/-- At `β = 170π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode170`. -/
theorem resNode170_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 170)
      (fun v ↦ residualKernel.profStage1 v 170) 170 resNode170 = true := by
  decide +kernel

/-- The packed pairings at the node `171`. -/
def resNode171 : ℕ := precomputed% 26775 0xef15d3896b25713e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 171)
    (fun v ↦ residualKernel.profStage1 v 171) 171)

/-- At `β = 171π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode171`. -/
theorem resNode171_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 171)
      (fun v ↦ residualKernel.profStage1 v 171) 171 resNode171 = true := by
  decide +kernel

/-- The packed pairings at the node `172`. -/
def resNode172 : ℕ := precomputed% 26775 0x75d903eb574d4a9c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 172)
    (fun v ↦ residualKernel.profStage1 v 172) 172)

/-- At `β = 172π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode172`. -/
theorem resNode172_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 172)
      (fun v ↦ residualKernel.profStage1 v 172) 172 resNode172 = true := by
  decide +kernel

/-- The packed pairings at the node `173`. -/
def resNode173 : ℕ := precomputed% 26775 0x402d753f7a68f7c0
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 173)
    (fun v ↦ residualKernel.profStage1 v 173) 173)

/-- At `β = 173π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode173`. -/
theorem resNode173_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 173)
      (fun v ↦ residualKernel.profStage1 v 173) 173 resNode173 = true := by
  decide +kernel

/-- The packed pairings at the node `174`. -/
def resNode174 : ℕ := precomputed% 26775 0xe90e545047a5ce1d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 174)
    (fun v ↦ residualKernel.profStage1 v 174) 174)

/-- At `β = 174π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode174`. -/
theorem resNode174_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 174)
      (fun v ↦ residualKernel.profStage1 v 174) 174 resNode174 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
