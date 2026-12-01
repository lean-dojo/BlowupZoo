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
# The even residual pairings at the nodes 900 to 924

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

/-- The packed values at the node `900`. -/
def evNode900 : ℕ := precomputed% 2280 0xcbba7abb5df26313
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 900)
    (fun v ↦ evenKernel.profStage1 v 900) 900)

/-- At `β = 900π/3612`, the stored values `evNode900` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode900_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 900)
      (fun v ↦ evenKernel.profStage1 v 900) 900 evNode900 = true := by
  decide +kernel

/-- The packed values at the node `901`. -/
def evNode901 : ℕ := precomputed% 2280 0x7f381778c816ebeb
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 901)
    (fun v ↦ evenKernel.profStage1 v 901) 901)

/-- At `β = 901π/3612`, the stored values `evNode901` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode901_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 901)
      (fun v ↦ evenKernel.profStage1 v 901) 901 evNode901 = true := by
  decide +kernel

/-- The packed values at the node `902`. -/
def evNode902 : ℕ := precomputed% 2280 0x7ea0e22bfc852e7c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 902)
    (fun v ↦ evenKernel.profStage1 v 902) 902)

/-- At `β = 902π/3612`, the stored values `evNode902` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode902_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 902)
      (fun v ↦ evenKernel.profStage1 v 902) 902 evNode902 = true := by
  decide +kernel

/-- The packed values at the node `903`. -/
def evNode903 : ℕ := precomputed% 2280 0x4ae2735948e46b31
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 903)
    (fun v ↦ evenKernel.profStage1 v 903) 903)

/-- At `β = 903π/3612`, the stored values `evNode903` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode903_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 903)
      (fun v ↦ evenKernel.profStage1 v 903) 903 evNode903 = true := by
  decide +kernel

/-- The packed values at the node `904`. -/
def evNode904 : ℕ := precomputed% 2280 0xeab92db7a5a30046
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 904)
    (fun v ↦ evenKernel.profStage1 v 904) 904)

/-- At `β = 904π/3612`, the stored values `evNode904` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode904_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 904)
      (fun v ↦ evenKernel.profStage1 v 904) 904 evNode904 = true := by
  decide +kernel

/-- The packed values at the node `905`. -/
def evNode905 : ℕ := precomputed% 2280 0xc5132b1b6a50b3fa
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 905)
    (fun v ↦ evenKernel.profStage1 v 905) 905)

/-- At `β = 905π/3612`, the stored values `evNode905` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode905_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 905)
      (fun v ↦ evenKernel.profStage1 v 905) 905 evNode905 = true := by
  decide +kernel

/-- The packed values at the node `906`. -/
def evNode906 : ℕ := precomputed% 2280 0xf329b6d84640880d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 906)
    (fun v ↦ evenKernel.profStage1 v 906) 906)

/-- At `β = 906π/3612`, the stored values `evNode906` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode906_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 906)
      (fun v ↦ evenKernel.profStage1 v 906) 906 evNode906 = true := by
  decide +kernel

/-- The packed values at the node `907`. -/
def evNode907 : ℕ := precomputed% 2280 0xa94380f335c04455
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 907)
    (fun v ↦ evenKernel.profStage1 v 907) 907)

/-- At `β = 907π/3612`, the stored values `evNode907` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode907_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 907)
      (fun v ↦ evenKernel.profStage1 v 907) 907 evNode907 = true := by
  decide +kernel

/-- The packed values at the node `908`. -/
def evNode908 : ℕ := precomputed% 2280 0x418586ae825241e9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 908)
    (fun v ↦ evenKernel.profStage1 v 908) 908)

/-- At `β = 908π/3612`, the stored values `evNode908` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode908_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 908)
      (fun v ↦ evenKernel.profStage1 v 908) 908 evNode908 = true := by
  decide +kernel

/-- The packed values at the node `909`. -/
def evNode909 : ℕ := precomputed% 2280 0xe1a01978e0ea3a82
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 909)
    (fun v ↦ evenKernel.profStage1 v 909) 909)

/-- At `β = 909π/3612`, the stored values `evNode909` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode909_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 909)
      (fun v ↦ evenKernel.profStage1 v 909) 909 evNode909 = true := by
  decide +kernel

/-- The packed values at the node `910`. -/
def evNode910 : ℕ := precomputed% 2280 0x33c6fe0d32ea4d01
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 910)
    (fun v ↦ evenKernel.profStage1 v 910) 910)

/-- At `β = 910π/3612`, the stored values `evNode910` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode910_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 910)
      (fun v ↦ evenKernel.profStage1 v 910) 910 evNode910 = true := by
  decide +kernel

/-- The packed values at the node `911`. -/
def evNode911 : ℕ := precomputed% 2280 0x0e9b605608cfde54
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 911)
    (fun v ↦ evenKernel.profStage1 v 911) 911)

/-- At `β = 911π/3612`, the stored values `evNode911` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode911_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 911)
      (fun v ↦ evenKernel.profStage1 v 911) 911 evNode911 = true := by
  decide +kernel

/-- The packed values at the node `912`. -/
def evNode912 : ℕ := precomputed% 2280 0x9094f3b90d49f159
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 912)
    (fun v ↦ evenKernel.profStage1 v 912) 912)

/-- At `β = 912π/3612`, the stored values `evNode912` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode912_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 912)
      (fun v ↦ evenKernel.profStage1 v 912) 912 evNode912 = true := by
  decide +kernel

/-- The packed values at the node `913`. -/
def evNode913 : ℕ := precomputed% 2280 0x0699202b8036b134
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 913)
    (fun v ↦ evenKernel.profStage1 v 913) 913)

/-- At `β = 913π/3612`, the stored values `evNode913` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode913_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 913)
      (fun v ↦ evenKernel.profStage1 v 913) 913 evNode913 = true := by
  decide +kernel

/-- The packed values at the node `914`. -/
def evNode914 : ℕ := precomputed% 2280 0x06d20c381a828218
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 914)
    (fun v ↦ evenKernel.profStage1 v 914) 914)

/-- At `β = 914π/3612`, the stored values `evNode914` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode914_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 914)
      (fun v ↦ evenKernel.profStage1 v 914) 914 evNode914 = true := by
  decide +kernel

/-- The packed values at the node `915`. -/
def evNode915 : ℕ := precomputed% 2280 0xa3c94f993bd3e962
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 915)
    (fun v ↦ evenKernel.profStage1 v 915) 915)

/-- At `β = 915π/3612`, the stored values `evNode915` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode915_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 915)
      (fun v ↦ evenKernel.profStage1 v 915) 915 evNode915 = true := by
  decide +kernel

/-- The packed values at the node `916`. -/
def evNode916 : ℕ := precomputed% 2280 0xa5880f5dcf494042
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 916)
    (fun v ↦ evenKernel.profStage1 v 916) 916)

/-- At `β = 916π/3612`, the stored values `evNode916` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode916_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 916)
      (fun v ↦ evenKernel.profStage1 v 916) 916 evNode916 = true := by
  decide +kernel

/-- The packed values at the node `917`. -/
def evNode917 : ℕ := precomputed% 2280 0x0b0ba76cfb75d1b1
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 917)
    (fun v ↦ evenKernel.profStage1 v 917) 917)

/-- At `β = 917π/3612`, the stored values `evNode917` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode917_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 917)
      (fun v ↦ evenKernel.profStage1 v 917) 917 evNode917 = true := by
  decide +kernel

/-- The packed values at the node `918`. -/
def evNode918 : ℕ := precomputed% 2280 0xe95e8004340ad3dd
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 918)
    (fun v ↦ evenKernel.profStage1 v 918) 918)

/-- At `β = 918π/3612`, the stored values `evNode918` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode918_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 918)
      (fun v ↦ evenKernel.profStage1 v 918) 918 evNode918 = true := by
  decide +kernel

/-- The packed values at the node `919`. -/
def evNode919 : ℕ := precomputed% 2280 0x4a96d32b4530112d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 919)
    (fun v ↦ evenKernel.profStage1 v 919) 919)

/-- At `β = 919π/3612`, the stored values `evNode919` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode919_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 919)
      (fun v ↦ evenKernel.profStage1 v 919) 919 evNode919 = true := by
  decide +kernel

/-- The packed values at the node `920`. -/
def evNode920 : ℕ := precomputed% 2280 0xba50c52db7356863
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 920)
    (fun v ↦ evenKernel.profStage1 v 920) 920)

/-- At `β = 920π/3612`, the stored values `evNode920` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode920_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 920)
      (fun v ↦ evenKernel.profStage1 v 920) 920 evNode920 = true := by
  decide +kernel

/-- The packed values at the node `921`. -/
def evNode921 : ℕ := precomputed% 2280 0x04bd306268819294
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 921)
    (fun v ↦ evenKernel.profStage1 v 921) 921)

/-- At `β = 921π/3612`, the stored values `evNode921` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode921_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 921)
      (fun v ↦ evenKernel.profStage1 v 921) 921 evNode921 = true := by
  decide +kernel

/-- The packed values at the node `922`. -/
def evNode922 : ℕ := precomputed% 2280 0xb1ca466f8b1e8630
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 922)
    (fun v ↦ evenKernel.profStage1 v 922) 922)

/-- At `β = 922π/3612`, the stored values `evNode922` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode922_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 922)
      (fun v ↦ evenKernel.profStage1 v 922) 922 evNode922 = true := by
  decide +kernel

/-- The packed values at the node `923`. -/
def evNode923 : ℕ := precomputed% 2280 0x9ddca833875509b6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 923)
    (fun v ↦ evenKernel.profStage1 v 923) 923)

/-- At `β = 923π/3612`, the stored values `evNode923` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode923_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 923)
      (fun v ↦ evenKernel.profStage1 v 923) 923 evNode923 = true := by
  decide +kernel

/-- The packed values at the node `924`. -/
def evNode924 : ℕ := precomputed% 2280 0xcdac1dc142a3face
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 924)
    (fun v ↦ evenKernel.profStage1 v 924) 924)

/-- At `β = 924π/3612`, the stored values `evNode924` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode924_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 924)
      (fun v ↦ evenKernel.profStage1 v 924) 924 evNode924 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
