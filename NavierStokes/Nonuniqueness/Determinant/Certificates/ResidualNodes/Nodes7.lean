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
# The residual pairings at the nodes 175 to 199

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `175`. -/
def resNode175 : ℕ := precomputed% 26775 0xd5fa841b8d48e8b1
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 175)
    (fun v ↦ residualKernel.profStage1 v 175) 175)

/-- At `β = 175π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode175`. -/
theorem resNode175_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 175)
      (fun v ↦ residualKernel.profStage1 v 175) 175 resNode175 = true := by
  decide +kernel

/-- The packed pairings at the node `176`. -/
def resNode176 : ℕ := precomputed% 26775 0x2a579d883d873e82
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 176)
    (fun v ↦ residualKernel.profStage1 v 176) 176)

/-- At `β = 176π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode176`. -/
theorem resNode176_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 176)
      (fun v ↦ residualKernel.profStage1 v 176) 176 resNode176 = true := by
  decide +kernel

/-- The packed pairings at the node `177`. -/
def resNode177 : ℕ := precomputed% 26775 0xedd5c6fe4c3ad72e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 177)
    (fun v ↦ residualKernel.profStage1 v 177) 177)

/-- At `β = 177π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode177`. -/
theorem resNode177_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 177)
      (fun v ↦ residualKernel.profStage1 v 177) 177 resNode177 = true := by
  decide +kernel

/-- The packed pairings at the node `178`. -/
def resNode178 : ℕ := precomputed% 26775 0xc3c0cac7e1d1d141
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 178)
    (fun v ↦ residualKernel.profStage1 v 178) 178)

/-- At `β = 178π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode178`. -/
theorem resNode178_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 178)
      (fun v ↦ residualKernel.profStage1 v 178) 178 resNode178 = true := by
  decide +kernel

/-- The packed pairings at the node `179`. -/
def resNode179 : ℕ := precomputed% 26775 0xab47735a9964fb93
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 179)
    (fun v ↦ residualKernel.profStage1 v 179) 179)

/-- At `β = 179π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode179`. -/
theorem resNode179_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 179)
      (fun v ↦ residualKernel.profStage1 v 179) 179 resNode179 = true := by
  decide +kernel

/-- The packed pairings at the node `180`. -/
def resNode180 : ℕ := precomputed% 26775 0x9bdc5a77d85996ad
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 180)
    (fun v ↦ residualKernel.profStage1 v 180) 180)

/-- At `β = 180π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode180`. -/
theorem resNode180_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 180)
      (fun v ↦ residualKernel.profStage1 v 180) 180 resNode180 = true := by
  decide +kernel

/-- The packed pairings at the node `181`. -/
def resNode181 : ℕ := precomputed% 26775 0x13d40da68004d1fc
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 181)
    (fun v ↦ residualKernel.profStage1 v 181) 181)

/-- At `β = 181π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode181`. -/
theorem resNode181_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 181)
      (fun v ↦ residualKernel.profStage1 v 181) 181 resNode181 = true := by
  decide +kernel

/-- The packed pairings at the node `182`. -/
def resNode182 : ℕ := precomputed% 26775 0x62d0635a049d7233
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 182)
    (fun v ↦ residualKernel.profStage1 v 182) 182)

/-- At `β = 182π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode182`. -/
theorem resNode182_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 182)
      (fun v ↦ residualKernel.profStage1 v 182) 182 resNode182 = true := by
  decide +kernel

/-- The packed pairings at the node `183`. -/
def resNode183 : ℕ := precomputed% 26775 0xc50317ae5b18ad9b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 183)
    (fun v ↦ residualKernel.profStage1 v 183) 183)

/-- At `β = 183π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode183`. -/
theorem resNode183_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 183)
      (fun v ↦ residualKernel.profStage1 v 183) 183 resNode183 = true := by
  decide +kernel

/-- The packed pairings at the node `184`. -/
def resNode184 : ℕ := precomputed% 26775 0x8ffb2f6f3dab2eb1
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 184)
    (fun v ↦ residualKernel.profStage1 v 184) 184)

/-- At `β = 184π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode184`. -/
theorem resNode184_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 184)
      (fun v ↦ residualKernel.profStage1 v 184) 184 resNode184 = true := by
  decide +kernel

/-- The packed pairings at the node `185`. -/
def resNode185 : ℕ := precomputed% 26775 0xf1d38103cd55f8cd
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 185)
    (fun v ↦ residualKernel.profStage1 v 185) 185)

/-- At `β = 185π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode185`. -/
theorem resNode185_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 185)
      (fun v ↦ residualKernel.profStage1 v 185) 185 resNode185 = true := by
  decide +kernel

/-- The packed pairings at the node `186`. -/
def resNode186 : ℕ := precomputed% 26775 0xf714e5d1fedd2324
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 186)
    (fun v ↦ residualKernel.profStage1 v 186) 186)

/-- At `β = 186π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode186`. -/
theorem resNode186_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 186)
      (fun v ↦ residualKernel.profStage1 v 186) 186 resNode186 = true := by
  decide +kernel

/-- The packed pairings at the node `187`. -/
def resNode187 : ℕ := precomputed% 26775 0x5dd44668faf1e4c0
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 187)
    (fun v ↦ residualKernel.profStage1 v 187) 187)

/-- At `β = 187π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode187`. -/
theorem resNode187_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 187)
      (fun v ↦ residualKernel.profStage1 v 187) 187 resNode187 = true := by
  decide +kernel

/-- The packed pairings at the node `188`. -/
def resNode188 : ℕ := precomputed% 26775 0x5c4a1818a5f0e73a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 188)
    (fun v ↦ residualKernel.profStage1 v 188) 188)

/-- At `β = 188π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode188`. -/
theorem resNode188_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 188)
      (fun v ↦ residualKernel.profStage1 v 188) 188 resNode188 = true := by
  decide +kernel

/-- The packed pairings at the node `189`. -/
def resNode189 : ℕ := precomputed% 26775 0xc0e01d04880cc7fc
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 189)
    (fun v ↦ residualKernel.profStage1 v 189) 189)

/-- At `β = 189π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode189`. -/
theorem resNode189_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 189)
      (fun v ↦ residualKernel.profStage1 v 189) 189 resNode189 = true := by
  decide +kernel

/-- The packed pairings at the node `190`. -/
def resNode190 : ℕ := precomputed% 26775 0xefcd6a41327d9488
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 190)
    (fun v ↦ residualKernel.profStage1 v 190) 190)

/-- At `β = 190π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode190`. -/
theorem resNode190_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 190)
      (fun v ↦ residualKernel.profStage1 v 190) 190 resNode190 = true := by
  decide +kernel

/-- The packed pairings at the node `191`. -/
def resNode191 : ℕ := precomputed% 26775 0x045d74d6fc7f5de3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 191)
    (fun v ↦ residualKernel.profStage1 v 191) 191)

/-- At `β = 191π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode191`. -/
theorem resNode191_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 191)
      (fun v ↦ residualKernel.profStage1 v 191) 191 resNode191 = true := by
  decide +kernel

/-- The packed pairings at the node `192`. -/
def resNode192 : ℕ := precomputed% 26775 0x9d8fb715af454dd2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 192)
    (fun v ↦ residualKernel.profStage1 v 192) 192)

/-- At `β = 192π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode192`. -/
theorem resNode192_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 192)
      (fun v ↦ residualKernel.profStage1 v 192) 192 resNode192 = true := by
  decide +kernel

/-- The packed pairings at the node `193`. -/
def resNode193 : ℕ := precomputed% 26775 0x03af34832fd0716e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 193)
    (fun v ↦ residualKernel.profStage1 v 193) 193)

/-- At `β = 193π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode193`. -/
theorem resNode193_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 193)
      (fun v ↦ residualKernel.profStage1 v 193) 193 resNode193 = true := by
  decide +kernel

/-- The packed pairings at the node `194`. -/
def resNode194 : ℕ := precomputed% 26775 0x3f2c97a3b12cac53
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 194)
    (fun v ↦ residualKernel.profStage1 v 194) 194)

/-- At `β = 194π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode194`. -/
theorem resNode194_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 194)
      (fun v ↦ residualKernel.profStage1 v 194) 194 resNode194 = true := by
  decide +kernel

/-- The packed pairings at the node `195`. -/
def resNode195 : ℕ := precomputed% 26775 0x3ee2ed8134748270
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 195)
    (fun v ↦ residualKernel.profStage1 v 195) 195)

/-- At `β = 195π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode195`. -/
theorem resNode195_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 195)
      (fun v ↦ residualKernel.profStage1 v 195) 195 resNode195 = true := by
  decide +kernel

/-- The packed pairings at the node `196`. -/
def resNode196 : ℕ := precomputed% 26775 0x20c8be0bd8794e5a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 196)
    (fun v ↦ residualKernel.profStage1 v 196) 196)

/-- At `β = 196π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode196`. -/
theorem resNode196_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 196)
      (fun v ↦ residualKernel.profStage1 v 196) 196 resNode196 = true := by
  decide +kernel

/-- The packed pairings at the node `197`. -/
def resNode197 : ℕ := precomputed% 26775 0x4711def6950a509d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 197)
    (fun v ↦ residualKernel.profStage1 v 197) 197)

/-- At `β = 197π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode197`. -/
theorem resNode197_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 197)
      (fun v ↦ residualKernel.profStage1 v 197) 197 resNode197 = true := by
  decide +kernel

/-- The packed pairings at the node `198`. -/
def resNode198 : ℕ := precomputed% 26775 0xb523982114a78b6d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 198)
    (fun v ↦ residualKernel.profStage1 v 198) 198)

/-- At `β = 198π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode198`. -/
theorem resNode198_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 198)
      (fun v ↦ residualKernel.profStage1 v 198) 198 resNode198 = true := by
  decide +kernel

/-- The packed pairings at the node `199`. -/
def resNode199 : ℕ := precomputed% 26775 0xd677caf5e384102e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 199)
    (fun v ↦ residualKernel.profStage1 v 199) 199)

/-- At `β = 199π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode199`. -/
theorem resNode199_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 199)
      (fun v ↦ residualKernel.profStage1 v 199) 199 resNode199 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
