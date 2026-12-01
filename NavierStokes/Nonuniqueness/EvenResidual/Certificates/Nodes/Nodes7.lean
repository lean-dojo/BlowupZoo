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
# The even residual pairings at the nodes 175 to 199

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

/-- The packed values at the node `175`. -/
def evNode175 : ℕ := precomputed% 2280 0x8c8a734f62c74bcf
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 175)
    (fun v ↦ evenKernel.profStage1 v 175) 175)

/-- At `β = 175π/3612`, the stored values `evNode175` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode175_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 175)
      (fun v ↦ evenKernel.profStage1 v 175) 175 evNode175 = true := by
  decide +kernel

/-- The packed values at the node `176`. -/
def evNode176 : ℕ := precomputed% 2280 0x8bde5b74ca6d6e00
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 176)
    (fun v ↦ evenKernel.profStage1 v 176) 176)

/-- At `β = 176π/3612`, the stored values `evNode176` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode176_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 176)
      (fun v ↦ evenKernel.profStage1 v 176) 176 evNode176 = true := by
  decide +kernel

/-- The packed values at the node `177`. -/
def evNode177 : ℕ := precomputed% 2280 0x587dd736cf69954c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 177)
    (fun v ↦ evenKernel.profStage1 v 177) 177)

/-- At `β = 177π/3612`, the stored values `evNode177` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode177_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 177)
      (fun v ↦ evenKernel.profStage1 v 177) 177 evNode177 = true := by
  decide +kernel

/-- The packed values at the node `178`. -/
def evNode178 : ℕ := precomputed% 2280 0xf404ee19dfe56125
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 178)
    (fun v ↦ evenKernel.profStage1 v 178) 178)

/-- At `β = 178π/3612`, the stored values `evNode178` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode178_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 178)
      (fun v ↦ evenKernel.profStage1 v 178) 178 evNode178 = true := by
  decide +kernel

/-- The packed values at the node `179`. -/
def evNode179 : ℕ := precomputed% 2280 0xd0599882485ceec4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 179)
    (fun v ↦ evenKernel.profStage1 v 179) 179)

/-- At `β = 179π/3612`, the stored values `evNode179` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode179_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 179)
      (fun v ↦ evenKernel.profStage1 v 179) 179 evNode179 = true := by
  decide +kernel

/-- The packed values at the node `180`. -/
def evNode180 : ℕ := precomputed% 2280 0xb8a551b0d7e7503c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 180)
    (fun v ↦ evenKernel.profStage1 v 180) 180)

/-- At `β = 180π/3612`, the stored values `evNode180` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode180_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 180)
      (fun v ↦ evenKernel.profStage1 v 180) 180 evNode180 = true := by
  decide +kernel

/-- The packed values at the node `181`. -/
def evNode181 : ℕ := precomputed% 2280 0x293c80524013f71f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 181)
    (fun v ↦ evenKernel.profStage1 v 181) 181)

/-- At `β = 181π/3612`, the stored values `evNode181` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode181_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 181)
      (fun v ↦ evenKernel.profStage1 v 181) 181 evNode181 = true := by
  decide +kernel

/-- The packed values at the node `182`. -/
def evNode182 : ℕ := precomputed% 2280 0xfcb1205ed2d43d61
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 182)
    (fun v ↦ evenKernel.profStage1 v 182) 182)

/-- At `β = 182π/3612`, the stored values `evNode182` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode182_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 182)
      (fun v ↦ evenKernel.profStage1 v 182) 182 evNode182 = true := by
  decide +kernel

/-- The packed values at the node `183`. -/
def evNode183 : ℕ := precomputed% 2280 0x1c5c43a25c1ffda3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 183)
    (fun v ↦ evenKernel.profStage1 v 183) 183)

/-- At `β = 183π/3612`, the stored values `evNode183` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode183_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 183)
      (fun v ↦ evenKernel.profStage1 v 183) 183 evNode183 = true := by
  decide +kernel

/-- The packed values at the node `184`. -/
def evNode184 : ℕ := precomputed% 2280 0x0ed46f98e709341c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 184)
    (fun v ↦ evenKernel.profStage1 v 184) 184)

/-- At `β = 184π/3612`, the stored values `evNode184` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode184_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 184)
      (fun v ↦ evenKernel.profStage1 v 184) 184 evNode184 = true := by
  decide +kernel

/-- The packed values at the node `185`. -/
def evNode185 : ℕ := precomputed% 2280 0xc0045db8f6879ee2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 185)
    (fun v ↦ evenKernel.profStage1 v 185) 185)

/-- At `β = 185π/3612`, the stored values `evNode185` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode185_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 185)
      (fun v ↦ evenKernel.profStage1 v 185) 185 evNode185 = true := by
  decide +kernel

/-- The packed values at the node `186`. -/
def evNode186 : ℕ := precomputed% 2280 0xd587a0d7af539cfa
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 186)
    (fun v ↦ evenKernel.profStage1 v 186) 186)

/-- At `β = 186π/3612`, the stored values `evNode186` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode186_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 186)
      (fun v ↦ evenKernel.profStage1 v 186) 186 evNode186 = true := by
  decide +kernel

/-- The packed values at the node `187`. -/
def evNode187 : ℕ := precomputed% 2280 0xc0b78a9d5f5360c6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 187)
    (fun v ↦ evenKernel.profStage1 v 187) 187)

/-- At `β = 187π/3612`, the stored values `evNode187` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode187_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 187)
      (fun v ↦ evenKernel.profStage1 v 187) 187 evNode187 = true := by
  decide +kernel

/-- The packed values at the node `188`. -/
def evNode188 : ℕ := precomputed% 2280 0xe34840ae908bf396
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 188)
    (fun v ↦ evenKernel.profStage1 v 188) 188)

/-- At `β = 188π/3612`, the stored values `evNode188` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode188_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 188)
      (fun v ↦ evenKernel.profStage1 v 188) 188 evNode188 = true := by
  decide +kernel

/-- The packed values at the node `189`. -/
def evNode189 : ℕ := precomputed% 2280 0x5f9fdb940a2d8b36
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 189)
    (fun v ↦ evenKernel.profStage1 v 189) 189)

/-- At `β = 189π/3612`, the stored values `evNode189` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode189_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 189)
      (fun v ↦ evenKernel.profStage1 v 189) 189 evNode189 = true := by
  decide +kernel

/-- The packed values at the node `190`. -/
def evNode190 : ℕ := precomputed% 2280 0x949bf680726d4898
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 190)
    (fun v ↦ evenKernel.profStage1 v 190) 190)

/-- At `β = 190π/3612`, the stored values `evNode190` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode190_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 190)
      (fun v ↦ evenKernel.profStage1 v 190) 190 evNode190 = true := by
  decide +kernel

/-- The packed values at the node `191`. -/
def evNode191 : ℕ := precomputed% 2280 0xda49d0ef082a2b31
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 191)
    (fun v ↦ evenKernel.profStage1 v 191) 191)

/-- At `β = 191π/3612`, the stored values `evNode191` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode191_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 191)
      (fun v ↦ evenKernel.profStage1 v 191) 191 evNode191 = true := by
  decide +kernel

/-- The packed values at the node `192`. -/
def evNode192 : ℕ := precomputed% 2280 0xb60b9c59ccf8f479
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 192)
    (fun v ↦ evenKernel.profStage1 v 192) 192)

/-- At `β = 192π/3612`, the stored values `evNode192` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode192_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 192)
      (fun v ↦ evenKernel.profStage1 v 192) 192 evNode192 = true := by
  decide +kernel

/-- The packed values at the node `193`. -/
def evNode193 : ℕ := precomputed% 2280 0xc5be118338da91bb
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 193)
    (fun v ↦ evenKernel.profStage1 v 193) 193)

/-- At `β = 193π/3612`, the stored values `evNode193` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode193_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 193)
      (fun v ↦ evenKernel.profStage1 v 193) 193 evNode193 = true := by
  decide +kernel

/-- The packed values at the node `194`. -/
def evNode194 : ℕ := precomputed% 2280 0x4243a4c027691609
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 194)
    (fun v ↦ evenKernel.profStage1 v 194) 194)

/-- At `β = 194π/3612`, the stored values `evNode194` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode194_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 194)
      (fun v ↦ evenKernel.profStage1 v 194) 194 evNode194 = true := by
  decide +kernel

/-- The packed values at the node `195`. -/
def evNode195 : ℕ := precomputed% 2280 0xa61468c9f5024b8c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 195)
    (fun v ↦ evenKernel.profStage1 v 195) 195)

/-- At `β = 195π/3612`, the stored values `evNode195` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode195_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 195)
      (fun v ↦ evenKernel.profStage1 v 195) 195 evNode195 = true := by
  decide +kernel

/-- The packed values at the node `196`. -/
def evNode196 : ℕ := precomputed% 2280 0x41bb24cf0d7eebec
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 196)
    (fun v ↦ evenKernel.profStage1 v 196) 196)

/-- At `β = 196π/3612`, the stored values `evNode196` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode196_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 196)
      (fun v ↦ evenKernel.profStage1 v 196) 196 evNode196 = true := by
  decide +kernel

/-- The packed values at the node `197`. -/
def evNode197 : ℕ := precomputed% 2280 0xf6e5a77a795c22d0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 197)
    (fun v ↦ evenKernel.profStage1 v 197) 197)

/-- At `β = 197π/3612`, the stored values `evNode197` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode197_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 197)
      (fun v ↦ evenKernel.profStage1 v 197) 197 evNode197 = true := by
  decide +kernel

/-- The packed values at the node `198`. -/
def evNode198 : ℕ := precomputed% 2280 0x7b76a7c56b754a57
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 198)
    (fun v ↦ evenKernel.profStage1 v 198) 198)

/-- At `β = 198π/3612`, the stored values `evNode198` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode198_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 198)
      (fun v ↦ evenKernel.profStage1 v 198) 198 evNode198 = true := by
  decide +kernel

/-- The packed values at the node `199`. -/
def evNode199 : ℕ := precomputed% 2280 0x52ca307c398eb141
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 199)
    (fun v ↦ evenKernel.profStage1 v 199) 199)

/-- At `β = 199π/3612`, the stored values `evNode199` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode199_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 199)
      (fun v ↦ evenKernel.profStage1 v 199) 199 evNode199 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
