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
# The even residual pairings at the nodes 100 to 124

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

/-- The packed values at the node `100`. -/
def evNode100 : ℕ := precomputed% 2280 0xda79c431e2b1b37b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 100)
    (fun v ↦ evenKernel.profStage1 v 100) 100)

/-- At `β = 100π/3612`, the stored values `evNode100` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode100_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 100)
      (fun v ↦ evenKernel.profStage1 v 100) 100 evNode100 = true := by
  decide +kernel

/-- The packed values at the node `101`. -/
def evNode101 : ℕ := precomputed% 2280 0x5dffb2dc4c0bc3ff
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 101)
    (fun v ↦ evenKernel.profStage1 v 101) 101)

/-- At `β = 101π/3612`, the stored values `evNode101` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode101_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 101)
      (fun v ↦ evenKernel.profStage1 v 101) 101 evNode101 = true := by
  decide +kernel

/-- The packed values at the node `102`. -/
def evNode102 : ℕ := precomputed% 2280 0x17103769f326c43e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 102)
    (fun v ↦ evenKernel.profStage1 v 102) 102)

/-- At `β = 102π/3612`, the stored values `evNode102` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode102_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 102)
      (fun v ↦ evenKernel.profStage1 v 102) 102 evNode102 = true := by
  decide +kernel

/-- The packed values at the node `103`. -/
def evNode103 : ℕ := precomputed% 2280 0xe9e43c6fefa156d4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 103)
    (fun v ↦ evenKernel.profStage1 v 103) 103)

/-- At `β = 103π/3612`, the stored values `evNode103` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode103_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 103)
      (fun v ↦ evenKernel.profStage1 v 103) 103 evNode103 = true := by
  decide +kernel

/-- The packed values at the node `104`. -/
def evNode104 : ℕ := precomputed% 2280 0xfb148ef6db26d708
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 104)
    (fun v ↦ evenKernel.profStage1 v 104) 104)

/-- At `β = 104π/3612`, the stored values `evNode104` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode104_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 104)
      (fun v ↦ evenKernel.profStage1 v 104) 104 evNode104 = true := by
  decide +kernel

/-- The packed values at the node `105`. -/
def evNode105 : ℕ := precomputed% 2280 0x3cfbdf8fa8433090
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 105)
    (fun v ↦ evenKernel.profStage1 v 105) 105)

/-- At `β = 105π/3612`, the stored values `evNode105` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode105_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 105)
      (fun v ↦ evenKernel.profStage1 v 105) 105 evNode105 = true := by
  decide +kernel

/-- The packed values at the node `106`. -/
def evNode106 : ℕ := precomputed% 2280 0x1b2ab57f0eeb4736
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 106)
    (fun v ↦ evenKernel.profStage1 v 106) 106)

/-- At `β = 106π/3612`, the stored values `evNode106` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode106_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 106)
      (fun v ↦ evenKernel.profStage1 v 106) 106 evNode106 = true := by
  decide +kernel

/-- The packed values at the node `107`. -/
def evNode107 : ℕ := precomputed% 2280 0xef41849d14833a86
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 107)
    (fun v ↦ evenKernel.profStage1 v 107) 107)

/-- At `β = 107π/3612`, the stored values `evNode107` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode107_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 107)
      (fun v ↦ evenKernel.profStage1 v 107) 107 evNode107 = true := by
  decide +kernel

/-- The packed values at the node `108`. -/
def evNode108 : ℕ := precomputed% 2280 0xbc2b75f6904e556c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 108)
    (fun v ↦ evenKernel.profStage1 v 108) 108)

/-- At `β = 108π/3612`, the stored values `evNode108` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode108_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 108)
      (fun v ↦ evenKernel.profStage1 v 108) 108 evNode108 = true := by
  decide +kernel

/-- The packed values at the node `109`. -/
def evNode109 : ℕ := precomputed% 2280 0xf0dc9c434ed9f33c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 109)
    (fun v ↦ evenKernel.profStage1 v 109) 109)

/-- At `β = 109π/3612`, the stored values `evNode109` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode109_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 109)
      (fun v ↦ evenKernel.profStage1 v 109) 109 evNode109 = true := by
  decide +kernel

/-- The packed values at the node `110`. -/
def evNode110 : ℕ := precomputed% 2280 0x8d9bd3d0d01a55f2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 110)
    (fun v ↦ evenKernel.profStage1 v 110) 110)

/-- At `β = 110π/3612`, the stored values `evNode110` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode110_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 110)
      (fun v ↦ evenKernel.profStage1 v 110) 110 evNode110 = true := by
  decide +kernel

/-- The packed values at the node `111`. -/
def evNode111 : ℕ := precomputed% 2280 0x2db4c753ec240b1a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 111)
    (fun v ↦ evenKernel.profStage1 v 111) 111)

/-- At `β = 111π/3612`, the stored values `evNode111` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode111_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 111)
      (fun v ↦ evenKernel.profStage1 v 111) 111 evNode111 = true := by
  decide +kernel

/-- The packed values at the node `112`. -/
def evNode112 : ℕ := precomputed% 2280 0x5a4b6331803187b5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 112)
    (fun v ↦ evenKernel.profStage1 v 112) 112)

/-- At `β = 112π/3612`, the stored values `evNode112` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode112_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 112)
      (fun v ↦ evenKernel.profStage1 v 112) 112 evNode112 = true := by
  decide +kernel

/-- The packed values at the node `113`. -/
def evNode113 : ℕ := precomputed% 2280 0x64eb520cee081ad4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 113)
    (fun v ↦ evenKernel.profStage1 v 113) 113)

/-- At `β = 113π/3612`, the stored values `evNode113` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode113_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 113)
      (fun v ↦ evenKernel.profStage1 v 113) 113 evNode113 = true := by
  decide +kernel

/-- The packed values at the node `114`. -/
def evNode114 : ℕ := precomputed% 2280 0x830ad792c00b1e7c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 114)
    (fun v ↦ evenKernel.profStage1 v 114) 114)

/-- At `β = 114π/3612`, the stored values `evNode114` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode114_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 114)
      (fun v ↦ evenKernel.profStage1 v 114) 114 evNode114 = true := by
  decide +kernel

/-- The packed values at the node `115`. -/
def evNode115 : ℕ := precomputed% 2280 0x272f5dea51e8ceb0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 115)
    (fun v ↦ evenKernel.profStage1 v 115) 115)

/-- At `β = 115π/3612`, the stored values `evNode115` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode115_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 115)
      (fun v ↦ evenKernel.profStage1 v 115) 115 evNode115 = true := by
  decide +kernel

/-- The packed values at the node `116`. -/
def evNode116 : ℕ := precomputed% 2280 0x6cafcb448150eee4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 116)
    (fun v ↦ evenKernel.profStage1 v 116) 116)

/-- At `β = 116π/3612`, the stored values `evNode116` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode116_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 116)
      (fun v ↦ evenKernel.profStage1 v 116) 116 evNode116 = true := by
  decide +kernel

/-- The packed values at the node `117`. -/
def evNode117 : ℕ := precomputed% 2280 0x5489dc1af79fcc31
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 117)
    (fun v ↦ evenKernel.profStage1 v 117) 117)

/-- At `β = 117π/3612`, the stored values `evNode117` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode117_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 117)
      (fun v ↦ evenKernel.profStage1 v 117) 117 evNode117 = true := by
  decide +kernel

/-- The packed values at the node `118`. -/
def evNode118 : ℕ := precomputed% 2280 0x1c086ed2db7e985a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 118)
    (fun v ↦ evenKernel.profStage1 v 118) 118)

/-- At `β = 118π/3612`, the stored values `evNode118` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode118_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 118)
      (fun v ↦ evenKernel.profStage1 v 118) 118 evNode118 = true := by
  decide +kernel

/-- The packed values at the node `119`. -/
def evNode119 : ℕ := precomputed% 2280 0xf7c2362160d4afc6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 119)
    (fun v ↦ evenKernel.profStage1 v 119) 119)

/-- At `β = 119π/3612`, the stored values `evNode119` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode119_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 119)
      (fun v ↦ evenKernel.profStage1 v 119) 119 evNode119 = true := by
  decide +kernel

/-- The packed values at the node `120`. -/
def evNode120 : ℕ := precomputed% 2280 0x315a7c7f5ee9803e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 120)
    (fun v ↦ evenKernel.profStage1 v 120) 120)

/-- At `β = 120π/3612`, the stored values `evNode120` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode120_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 120)
      (fun v ↦ evenKernel.profStage1 v 120) 120 evNode120 = true := by
  decide +kernel

/-- The packed values at the node `121`. -/
def evNode121 : ℕ := precomputed% 2280 0x64682dc8dc4f652c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 121)
    (fun v ↦ evenKernel.profStage1 v 121) 121)

/-- At `β = 121π/3612`, the stored values `evNode121` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode121_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 121)
      (fun v ↦ evenKernel.profStage1 v 121) 121 evNode121 = true := by
  decide +kernel

/-- The packed values at the node `122`. -/
def evNode122 : ℕ := precomputed% 2280 0xdbfb1196ab07e43e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 122)
    (fun v ↦ evenKernel.profStage1 v 122) 122)

/-- At `β = 122π/3612`, the stored values `evNode122` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode122_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 122)
      (fun v ↦ evenKernel.profStage1 v 122) 122 evNode122 = true := by
  decide +kernel

/-- The packed values at the node `123`. -/
def evNode123 : ℕ := precomputed% 2280 0xf77545848b0f3e17
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 123)
    (fun v ↦ evenKernel.profStage1 v 123) 123)

/-- At `β = 123π/3612`, the stored values `evNode123` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode123_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 123)
      (fun v ↦ evenKernel.profStage1 v 123) 123 evNode123 = true := by
  decide +kernel

/-- The packed values at the node `124`. -/
def evNode124 : ℕ := precomputed% 2280 0x2e504bae8e7acd22
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 124)
    (fun v ↦ evenKernel.profStage1 v 124) 124)

/-- At `β = 124π/3612`, the stored values `evNode124` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode124_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 124)
      (fun v ↦ evenKernel.profStage1 v 124) 124 evNode124 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
