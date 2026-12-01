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
# The even residual pairings at the nodes 150 to 174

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

/-- The packed values at the node `150`. -/
def evNode150 : ℕ := precomputed% 2280 0x33eb12a64d2162a2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 150)
    (fun v ↦ evenKernel.profStage1 v 150) 150)

/-- At `β = 150π/3612`, the stored values `evNode150` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode150_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 150)
      (fun v ↦ evenKernel.profStage1 v 150) 150 evNode150 = true := by
  decide +kernel

/-- The packed values at the node `151`. -/
def evNode151 : ℕ := precomputed% 2280 0xb9a7b152cd5c5c63
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 151)
    (fun v ↦ evenKernel.profStage1 v 151) 151)

/-- At `β = 151π/3612`, the stored values `evNode151` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode151_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 151)
      (fun v ↦ evenKernel.profStage1 v 151) 151 evNode151 = true := by
  decide +kernel

/-- The packed values at the node `152`. -/
def evNode152 : ℕ := precomputed% 2280 0xb790494d33ce1102
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 152)
    (fun v ↦ evenKernel.profStage1 v 152) 152)

/-- At `β = 152π/3612`, the stored values `evNode152` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode152_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 152)
      (fun v ↦ evenKernel.profStage1 v 152) 152 evNode152 = true := by
  decide +kernel

/-- The packed values at the node `153`. -/
def evNode153 : ℕ := precomputed% 2280 0x979dfa44ab49ebb1
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 153)
    (fun v ↦ evenKernel.profStage1 v 153) 153)

/-- At `β = 153π/3612`, the stored values `evNode153` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode153_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 153)
      (fun v ↦ evenKernel.profStage1 v 153) 153 evNode153 = true := by
  decide +kernel

/-- The packed values at the node `154`. -/
def evNode154 : ℕ := precomputed% 2280 0xd6d9a9e97868c5fb
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 154)
    (fun v ↦ evenKernel.profStage1 v 154) 154)

/-- At `β = 154π/3612`, the stored values `evNode154` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode154_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 154)
      (fun v ↦ evenKernel.profStage1 v 154) 154 evNode154 = true := by
  decide +kernel

/-- The packed values at the node `155`. -/
def evNode155 : ℕ := precomputed% 2280 0x09955f5eb7186ce3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 155)
    (fun v ↦ evenKernel.profStage1 v 155) 155)

/-- At `β = 155π/3612`, the stored values `evNode155` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode155_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 155)
      (fun v ↦ evenKernel.profStage1 v 155) 155 evNode155 = true := by
  decide +kernel

/-- The packed values at the node `156`. -/
def evNode156 : ℕ := precomputed% 2280 0x8185fac5c403104b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 156)
    (fun v ↦ evenKernel.profStage1 v 156) 156)

/-- At `β = 156π/3612`, the stored values `evNode156` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode156_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 156)
      (fun v ↦ evenKernel.profStage1 v 156) 156 evNode156 = true := by
  decide +kernel

/-- The packed values at the node `157`. -/
def evNode157 : ℕ := precomputed% 2280 0x7eb8b420a810da95
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 157)
    (fun v ↦ evenKernel.profStage1 v 157) 157)

/-- At `β = 157π/3612`, the stored values `evNode157` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode157_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 157)
      (fun v ↦ evenKernel.profStage1 v 157) 157 evNode157 = true := by
  decide +kernel

/-- The packed values at the node `158`. -/
def evNode158 : ℕ := precomputed% 2280 0xfd36d9d6766bcfa7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 158)
    (fun v ↦ evenKernel.profStage1 v 158) 158)

/-- At `β = 158π/3612`, the stored values `evNode158` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode158_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 158)
      (fun v ↦ evenKernel.profStage1 v 158) 158 evNode158 = true := by
  decide +kernel

/-- The packed values at the node `159`. -/
def evNode159 : ℕ := precomputed% 2280 0x269bdee8e426ba72
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 159)
    (fun v ↦ evenKernel.profStage1 v 159) 159)

/-- At `β = 159π/3612`, the stored values `evNode159` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode159_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 159)
      (fun v ↦ evenKernel.profStage1 v 159) 159 evNode159 = true := by
  decide +kernel

/-- The packed values at the node `160`. -/
def evNode160 : ℕ := precomputed% 2280 0xfc06fed3c0935915
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 160)
    (fun v ↦ evenKernel.profStage1 v 160) 160)

/-- At `β = 160π/3612`, the stored values `evNode160` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode160_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 160)
      (fun v ↦ evenKernel.profStage1 v 160) 160 evNode160 = true := by
  decide +kernel

/-- The packed values at the node `161`. -/
def evNode161 : ℕ := precomputed% 2280 0xeb888ffa6d1c5d9d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 161)
    (fun v ↦ evenKernel.profStage1 v 161) 161)

/-- At `β = 161π/3612`, the stored values `evNode161` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode161_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 161)
      (fun v ↦ evenKernel.profStage1 v 161) 161 evNode161 = true := by
  decide +kernel

/-- The packed values at the node `162`. -/
def evNode162 : ℕ := precomputed% 2280 0xf68b0263c34c0405
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 162)
    (fun v ↦ evenKernel.profStage1 v 162) 162)

/-- At `β = 162π/3612`, the stored values `evNode162` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode162_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 162)
      (fun v ↦ evenKernel.profStage1 v 162) 162 evNode162 = true := by
  decide +kernel

/-- The packed values at the node `163`. -/
def evNode163 : ℕ := precomputed% 2280 0x64ab8ef1767a2c61
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 163)
    (fun v ↦ evenKernel.profStage1 v 163) 163)

/-- At `β = 163π/3612`, the stored values `evNode163` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode163_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 163)
      (fun v ↦ evenKernel.profStage1 v 163) 163 evNode163 = true := by
  decide +kernel

/-- The packed values at the node `164`. -/
def evNode164 : ℕ := precomputed% 2280 0xb02b4fdcc3cde29b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 164)
    (fun v ↦ evenKernel.profStage1 v 164) 164)

/-- At `β = 164π/3612`, the stored values `evNode164` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode164_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 164)
      (fun v ↦ evenKernel.profStage1 v 164) 164 evNode164 = true := by
  decide +kernel

/-- The packed values at the node `165`. -/
def evNode165 : ℕ := precomputed% 2280 0xefe50be14c59f42d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 165)
    (fun v ↦ evenKernel.profStage1 v 165) 165)

/-- At `β = 165π/3612`, the stored values `evNode165` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode165_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 165)
      (fun v ↦ evenKernel.profStage1 v 165) 165 evNode165 = true := by
  decide +kernel

/-- The packed values at the node `166`. -/
def evNode166 : ℕ := precomputed% 2280 0x4e579b9641a601cb
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 166)
    (fun v ↦ evenKernel.profStage1 v 166) 166)

/-- At `β = 166π/3612`, the stored values `evNode166` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode166_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 166)
      (fun v ↦ evenKernel.profStage1 v 166) 166 evNode166 = true := by
  decide +kernel

/-- The packed values at the node `167`. -/
def evNode167 : ℕ := precomputed% 2280 0x01e602de794ae973
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 167)
    (fun v ↦ evenKernel.profStage1 v 167) 167)

/-- At `β = 167π/3612`, the stored values `evNode167` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode167_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 167)
      (fun v ↦ evenKernel.profStage1 v 167) 167 evNode167 = true := by
  decide +kernel

/-- The packed values at the node `168`. -/
def evNode168 : ℕ := precomputed% 2280 0x5224a9f80c5ac07d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 168)
    (fun v ↦ evenKernel.profStage1 v 168) 168)

/-- At `β = 168π/3612`, the stored values `evNode168` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode168_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 168)
      (fun v ↦ evenKernel.profStage1 v 168) 168 evNode168 = true := by
  decide +kernel

/-- The packed values at the node `169`. -/
def evNode169 : ℕ := precomputed% 2280 0xf6ce49b2a94c6df4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 169)
    (fun v ↦ evenKernel.profStage1 v 169) 169)

/-- At `β = 169π/3612`, the stored values `evNode169` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode169_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 169)
      (fun v ↦ evenKernel.profStage1 v 169) 169 evNode169 = true := by
  decide +kernel

/-- The packed values at the node `170`. -/
def evNode170 : ℕ := precomputed% 2280 0x1e73a9b41cab5a5b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 170)
    (fun v ↦ evenKernel.profStage1 v 170) 170)

/-- At `β = 170π/3612`, the stored values `evNode170` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode170_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 170)
      (fun v ↦ evenKernel.profStage1 v 170) 170 evNode170 = true := by
  decide +kernel

/-- The packed values at the node `171`. -/
def evNode171 : ℕ := precomputed% 2280 0xce7a1af4b557fdd8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 171)
    (fun v ↦ evenKernel.profStage1 v 171) 171)

/-- At `β = 171π/3612`, the stored values `evNode171` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode171_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 171)
      (fun v ↦ evenKernel.profStage1 v 171) 171 evNode171 = true := by
  decide +kernel

/-- The packed values at the node `172`. -/
def evNode172 : ℕ := precomputed% 2280 0x5be5b9771e35d2a3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 172)
    (fun v ↦ evenKernel.profStage1 v 172) 172)

/-- At `β = 172π/3612`, the stored values `evNode172` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode172_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 172)
      (fun v ↦ evenKernel.profStage1 v 172) 172 evNode172 = true := by
  decide +kernel

/-- The packed values at the node `173`. -/
def evNode173 : ℕ := precomputed% 2280 0xb591a3dc7e412aa2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 173)
    (fun v ↦ evenKernel.profStage1 v 173) 173)

/-- At `β = 173π/3612`, the stored values `evNode173` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode173_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 173)
      (fun v ↦ evenKernel.profStage1 v 173) 173 evNode173 = true := by
  decide +kernel

/-- The packed values at the node `174`. -/
def evNode174 : ℕ := precomputed% 2280 0x4ca7d7fc1aac2c2b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 174)
    (fun v ↦ evenKernel.profStage1 v 174) 174)

/-- At `β = 174π/3612`, the stored values `evNode174` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode174_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 174)
      (fun v ↦ evenKernel.profStage1 v 174) 174 evNode174 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
