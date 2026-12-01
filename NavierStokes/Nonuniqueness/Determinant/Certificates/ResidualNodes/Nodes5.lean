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
# The residual pairings at the nodes 125 to 149

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `125`. -/
def resNode125 : ℕ := precomputed% 26775 0x5542cd6f032f1db2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 125)
    (fun v ↦ residualKernel.profStage1 v 125) 125)

/-- At `β = 125π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode125`. -/
theorem resNode125_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 125)
      (fun v ↦ residualKernel.profStage1 v 125) 125 resNode125 = true := by
  decide +kernel

/-- The packed pairings at the node `126`. -/
def resNode126 : ℕ := precomputed% 26775 0x5e01616e24b85ee0
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 126)
    (fun v ↦ residualKernel.profStage1 v 126) 126)

/-- At `β = 126π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode126`. -/
theorem resNode126_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 126)
      (fun v ↦ residualKernel.profStage1 v 126) 126 resNode126 = true := by
  decide +kernel

/-- The packed pairings at the node `127`. -/
def resNode127 : ℕ := precomputed% 26775 0x33c01d9d5599c701
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 127)
    (fun v ↦ residualKernel.profStage1 v 127) 127)

/-- At `β = 127π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode127`. -/
theorem resNode127_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 127)
      (fun v ↦ residualKernel.profStage1 v 127) 127 resNode127 = true := by
  decide +kernel

/-- The packed pairings at the node `128`. -/
def resNode128 : ℕ := precomputed% 26775 0xb136906c8a8d552b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 128)
    (fun v ↦ residualKernel.profStage1 v 128) 128)

/-- At `β = 128π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode128`. -/
theorem resNode128_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 128)
      (fun v ↦ residualKernel.profStage1 v 128) 128 resNode128 = true := by
  decide +kernel

/-- The packed pairings at the node `129`. -/
def resNode129 : ℕ := precomputed% 26775 0x9793acd292c29ffb
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 129)
    (fun v ↦ residualKernel.profStage1 v 129) 129)

/-- At `β = 129π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode129`. -/
theorem resNode129_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 129)
      (fun v ↦ residualKernel.profStage1 v 129) 129 resNode129 = true := by
  decide +kernel

/-- The packed pairings at the node `130`. -/
def resNode130 : ℕ := precomputed% 26775 0x28ce7a77224e5ad6
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 130)
    (fun v ↦ residualKernel.profStage1 v 130) 130)

/-- At `β = 130π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode130`. -/
theorem resNode130_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 130)
      (fun v ↦ residualKernel.profStage1 v 130) 130 resNode130 = true := by
  decide +kernel

/-- The packed pairings at the node `131`. -/
def resNode131 : ℕ := precomputed% 26775 0x07f2bffd7c219751
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 131)
    (fun v ↦ residualKernel.profStage1 v 131) 131)

/-- At `β = 131π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode131`. -/
theorem resNode131_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 131)
      (fun v ↦ residualKernel.profStage1 v 131) 131 resNode131 = true := by
  decide +kernel

/-- The packed pairings at the node `132`. -/
def resNode132 : ℕ := precomputed% 26775 0xf15c872b34b3315d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 132)
    (fun v ↦ residualKernel.profStage1 v 132) 132)

/-- At `β = 132π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode132`. -/
theorem resNode132_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 132)
      (fun v ↦ residualKernel.profStage1 v 132) 132 resNode132 = true := by
  decide +kernel

/-- The packed pairings at the node `133`. -/
def resNode133 : ℕ := precomputed% 26775 0xa42eaff418e27213
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 133)
    (fun v ↦ residualKernel.profStage1 v 133) 133)

/-- At `β = 133π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode133`. -/
theorem resNode133_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 133)
      (fun v ↦ residualKernel.profStage1 v 133) 133 resNode133 = true := by
  decide +kernel

/-- The packed pairings at the node `134`. -/
def resNode134 : ℕ := precomputed% 26775 0x60c3537914d336f1
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 134)
    (fun v ↦ residualKernel.profStage1 v 134) 134)

/-- At `β = 134π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode134`. -/
theorem resNode134_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 134)
      (fun v ↦ residualKernel.profStage1 v 134) 134 resNode134 = true := by
  decide +kernel

/-- The packed pairings at the node `135`. -/
def resNode135 : ℕ := precomputed% 26775 0xd05c0dfafb226010
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 135)
    (fun v ↦ residualKernel.profStage1 v 135) 135)

/-- At `β = 135π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode135`. -/
theorem resNode135_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 135)
      (fun v ↦ residualKernel.profStage1 v 135) 135 resNode135 = true := by
  decide +kernel

/-- The packed pairings at the node `136`. -/
def resNode136 : ℕ := precomputed% 26775 0xa697e46cd12eb1dc
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 136)
    (fun v ↦ residualKernel.profStage1 v 136) 136)

/-- At `β = 136π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode136`. -/
theorem resNode136_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 136)
      (fun v ↦ residualKernel.profStage1 v 136) 136 resNode136 = true := by
  decide +kernel

/-- The packed pairings at the node `137`. -/
def resNode137 : ℕ := precomputed% 26775 0x9c949eb6b1a00a17
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 137)
    (fun v ↦ residualKernel.profStage1 v 137) 137)

/-- At `β = 137π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode137`. -/
theorem resNode137_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 137)
      (fun v ↦ residualKernel.profStage1 v 137) 137 resNode137 = true := by
  decide +kernel

/-- The packed pairings at the node `138`. -/
def resNode138 : ℕ := precomputed% 26775 0x0c7fce33c496211e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 138)
    (fun v ↦ residualKernel.profStage1 v 138) 138)

/-- At `β = 138π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode138`. -/
theorem resNode138_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 138)
      (fun v ↦ residualKernel.profStage1 v 138) 138 resNode138 = true := by
  decide +kernel

/-- The packed pairings at the node `139`. -/
def resNode139 : ℕ := precomputed% 26775 0x1a870bcaa5f7f0bf
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 139)
    (fun v ↦ residualKernel.profStage1 v 139) 139)

/-- At `β = 139π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode139`. -/
theorem resNode139_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 139)
      (fun v ↦ residualKernel.profStage1 v 139) 139 resNode139 = true := by
  decide +kernel

/-- The packed pairings at the node `140`. -/
def resNode140 : ℕ := precomputed% 26775 0x982fb00d0c0eaf89
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 140)
    (fun v ↦ residualKernel.profStage1 v 140) 140)

/-- At `β = 140π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode140`. -/
theorem resNode140_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 140)
      (fun v ↦ residualKernel.profStage1 v 140) 140 resNode140 = true := by
  decide +kernel

/-- The packed pairings at the node `141`. -/
def resNode141 : ℕ := precomputed% 26775 0x1958a317de9309bd
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 141)
    (fun v ↦ residualKernel.profStage1 v 141) 141)

/-- At `β = 141π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode141`. -/
theorem resNode141_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 141)
      (fun v ↦ residualKernel.profStage1 v 141) 141 resNode141 = true := by
  decide +kernel

/-- The packed pairings at the node `142`. -/
def resNode142 : ℕ := precomputed% 26775 0x256b63937cb9c079
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 142)
    (fun v ↦ residualKernel.profStage1 v 142) 142)

/-- At `β = 142π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode142`. -/
theorem resNode142_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 142)
      (fun v ↦ residualKernel.profStage1 v 142) 142 resNode142 = true := by
  decide +kernel

/-- The packed pairings at the node `143`. -/
def resNode143 : ℕ := precomputed% 26775 0x85a3e7bfb1f4cd2e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 143)
    (fun v ↦ residualKernel.profStage1 v 143) 143)

/-- At `β = 143π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode143`. -/
theorem resNode143_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 143)
      (fun v ↦ residualKernel.profStage1 v 143) 143 resNode143 = true := by
  decide +kernel

/-- The packed pairings at the node `144`. -/
def resNode144 : ℕ := precomputed% 26775 0xdcb67cd5bb181c34
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 144)
    (fun v ↦ residualKernel.profStage1 v 144) 144)

/-- At `β = 144π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode144`. -/
theorem resNode144_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 144)
      (fun v ↦ residualKernel.profStage1 v 144) 144 resNode144 = true := by
  decide +kernel

/-- The packed pairings at the node `145`. -/
def resNode145 : ℕ := precomputed% 26775 0x7d667a226f18a534
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 145)
    (fun v ↦ residualKernel.profStage1 v 145) 145)

/-- At `β = 145π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode145`. -/
theorem resNode145_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 145)
      (fun v ↦ residualKernel.profStage1 v 145) 145 resNode145 = true := by
  decide +kernel

/-- The packed pairings at the node `146`. -/
def resNode146 : ℕ := precomputed% 26775 0xdb49b7af0c617fff
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 146)
    (fun v ↦ residualKernel.profStage1 v 146) 146)

/-- At `β = 146π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode146`. -/
theorem resNode146_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 146)
      (fun v ↦ residualKernel.profStage1 v 146) 146 resNode146 = true := by
  decide +kernel

/-- The packed pairings at the node `147`. -/
def resNode147 : ℕ := precomputed% 26775 0x196efefcaf61d3e4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 147)
    (fun v ↦ residualKernel.profStage1 v 147) 147)

/-- At `β = 147π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode147`. -/
theorem resNode147_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 147)
      (fun v ↦ residualKernel.profStage1 v 147) 147 resNode147 = true := by
  decide +kernel

/-- The packed pairings at the node `148`. -/
def resNode148 : ℕ := precomputed% 26775 0x08927ee411e8664e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 148)
    (fun v ↦ residualKernel.profStage1 v 148) 148)

/-- At `β = 148π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode148`. -/
theorem resNode148_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 148)
      (fun v ↦ residualKernel.profStage1 v 148) 148 resNode148 = true := by
  decide +kernel

/-- The packed pairings at the node `149`. -/
def resNode149 : ℕ := precomputed% 26775 0xeaf738af2cb64d9d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 149)
    (fun v ↦ residualKernel.profStage1 v 149) 149)

/-- At `β = 149π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode149`. -/
theorem resNode149_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 149)
      (fun v ↦ residualKernel.profStage1 v 149) 149 resNode149 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
