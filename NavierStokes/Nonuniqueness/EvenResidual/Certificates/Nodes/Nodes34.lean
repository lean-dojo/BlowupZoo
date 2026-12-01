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
# The even residual pairings at the nodes 850 to 874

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

/-- The packed values at the node `850`. -/
def evNode850 : ℕ := precomputed% 2280 0x713f9a9559471c05
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 850)
    (fun v ↦ evenKernel.profStage1 v 850) 850)

/-- At `β = 850π/3612`, the stored values `evNode850` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode850_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 850)
      (fun v ↦ evenKernel.profStage1 v 850) 850 evNode850 = true := by
  decide +kernel

/-- The packed values at the node `851`. -/
def evNode851 : ℕ := precomputed% 2280 0x6ca56d483e9e208a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 851)
    (fun v ↦ evenKernel.profStage1 v 851) 851)

/-- At `β = 851π/3612`, the stored values `evNode851` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode851_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 851)
      (fun v ↦ evenKernel.profStage1 v 851) 851 evNode851 = true := by
  decide +kernel

/-- The packed values at the node `852`. -/
def evNode852 : ℕ := precomputed% 2280 0x2a3882aa507bd7b8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 852)
    (fun v ↦ evenKernel.profStage1 v 852) 852)

/-- At `β = 852π/3612`, the stored values `evNode852` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode852_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 852)
      (fun v ↦ evenKernel.profStage1 v 852) 852 evNode852 = true := by
  decide +kernel

/-- The packed values at the node `853`. -/
def evNode853 : ℕ := precomputed% 2280 0x8c98321cca89c000
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 853)
    (fun v ↦ evenKernel.profStage1 v 853) 853)

/-- At `β = 853π/3612`, the stored values `evNode853` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode853_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 853)
      (fun v ↦ evenKernel.profStage1 v 853) 853 evNode853 = true := by
  decide +kernel

/-- The packed values at the node `854`. -/
def evNode854 : ℕ := precomputed% 2280 0x0f7d7585935a9f74
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 854)
    (fun v ↦ evenKernel.profStage1 v 854) 854)

/-- At `β = 854π/3612`, the stored values `evNode854` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode854_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 854)
      (fun v ↦ evenKernel.profStage1 v 854) 854 evNode854 = true := by
  decide +kernel

/-- The packed values at the node `855`. -/
def evNode855 : ℕ := precomputed% 2280 0x4ecfed5cd16a140f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 855)
    (fun v ↦ evenKernel.profStage1 v 855) 855)

/-- At `β = 855π/3612`, the stored values `evNode855` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode855_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 855)
      (fun v ↦ evenKernel.profStage1 v 855) 855 evNode855 = true := by
  decide +kernel

/-- The packed values at the node `856`. -/
def evNode856 : ℕ := precomputed% 2280 0xdcd0f035662e45bc
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 856)
    (fun v ↦ evenKernel.profStage1 v 856) 856)

/-- At `β = 856π/3612`, the stored values `evNode856` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode856_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 856)
      (fun v ↦ evenKernel.profStage1 v 856) 856 evNode856 = true := by
  decide +kernel

/-- The packed values at the node `857`. -/
def evNode857 : ℕ := precomputed% 2280 0x693d56cdf3de0d1f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 857)
    (fun v ↦ evenKernel.profStage1 v 857) 857)

/-- At `β = 857π/3612`, the stored values `evNode857` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode857_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 857)
      (fun v ↦ evenKernel.profStage1 v 857) 857 evNode857 = true := by
  decide +kernel

/-- The packed values at the node `858`. -/
def evNode858 : ℕ := precomputed% 2280 0x6a970e510eeb8424
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 858)
    (fun v ↦ evenKernel.profStage1 v 858) 858)

/-- At `β = 858π/3612`, the stored values `evNode858` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode858_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 858)
      (fun v ↦ evenKernel.profStage1 v 858) 858 evNode858 = true := by
  decide +kernel

/-- The packed values at the node `859`. -/
def evNode859 : ℕ := precomputed% 2280 0xd75ae191400733ec
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 859)
    (fun v ↦ evenKernel.profStage1 v 859) 859)

/-- At `β = 859π/3612`, the stored values `evNode859` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode859_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 859)
      (fun v ↦ evenKernel.profStage1 v 859) 859 evNode859 = true := by
  decide +kernel

/-- The packed values at the node `860`. -/
def evNode860 : ℕ := precomputed% 2280 0xa0680fdf514e2a52
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 860)
    (fun v ↦ evenKernel.profStage1 v 860) 860)

/-- At `β = 860π/3612`, the stored values `evNode860` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode860_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 860)
      (fun v ↦ evenKernel.profStage1 v 860) 860 evNode860 = true := by
  decide +kernel

/-- The packed values at the node `861`. -/
def evNode861 : ℕ := precomputed% 2280 0x9855ddb1e3fd2755
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 861)
    (fun v ↦ evenKernel.profStage1 v 861) 861)

/-- At `β = 861π/3612`, the stored values `evNode861` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode861_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 861)
      (fun v ↦ evenKernel.profStage1 v 861) 861 evNode861 = true := by
  decide +kernel

/-- The packed values at the node `862`. -/
def evNode862 : ℕ := precomputed% 2280 0xdcaa6310356ce056
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 862)
    (fun v ↦ evenKernel.profStage1 v 862) 862)

/-- At `β = 862π/3612`, the stored values `evNode862` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode862_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 862)
      (fun v ↦ evenKernel.profStage1 v 862) 862 evNode862 = true := by
  decide +kernel

/-- The packed values at the node `863`. -/
def evNode863 : ℕ := precomputed% 2280 0xa3f30bfde100ba4d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 863)
    (fun v ↦ evenKernel.profStage1 v 863) 863)

/-- At `β = 863π/3612`, the stored values `evNode863` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode863_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 863)
      (fun v ↦ evenKernel.profStage1 v 863) 863 evNode863 = true := by
  decide +kernel

/-- The packed values at the node `864`. -/
def evNode864 : ℕ := precomputed% 2280 0x7d1bc784599d1760
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 864)
    (fun v ↦ evenKernel.profStage1 v 864) 864)

/-- At `β = 864π/3612`, the stored values `evNode864` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode864_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 864)
      (fun v ↦ evenKernel.profStage1 v 864) 864 evNode864 = true := by
  decide +kernel

/-- The packed values at the node `865`. -/
def evNode865 : ℕ := precomputed% 2280 0xcc98d8bcc3ece3a9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 865)
    (fun v ↦ evenKernel.profStage1 v 865) 865)

/-- At `β = 865π/3612`, the stored values `evNode865` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode865_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 865)
      (fun v ↦ evenKernel.profStage1 v 865) 865 evNode865 = true := by
  decide +kernel

/-- The packed values at the node `866`. -/
def evNode866 : ℕ := precomputed% 2280 0xa1f899469ff3fc89
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 866)
    (fun v ↦ evenKernel.profStage1 v 866) 866)

/-- At `β = 866π/3612`, the stored values `evNode866` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode866_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 866)
      (fun v ↦ evenKernel.profStage1 v 866) 866 evNode866 = true := by
  decide +kernel

/-- The packed values at the node `867`. -/
def evNode867 : ℕ := precomputed% 2280 0x7b2f192cb9c50fe3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 867)
    (fun v ↦ evenKernel.profStage1 v 867) 867)

/-- At `β = 867π/3612`, the stored values `evNode867` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode867_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 867)
      (fun v ↦ evenKernel.profStage1 v 867) 867 evNode867 = true := by
  decide +kernel

/-- The packed values at the node `868`. -/
def evNode868 : ℕ := precomputed% 2280 0x2f3bf5b5553a124c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 868)
    (fun v ↦ evenKernel.profStage1 v 868) 868)

/-- At `β = 868π/3612`, the stored values `evNode868` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode868_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 868)
      (fun v ↦ evenKernel.profStage1 v 868) 868 evNode868 = true := by
  decide +kernel

/-- The packed values at the node `869`. -/
def evNode869 : ℕ := precomputed% 2280 0x045e5e07fa9992cd
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 869)
    (fun v ↦ evenKernel.profStage1 v 869) 869)

/-- At `β = 869π/3612`, the stored values `evNode869` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode869_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 869)
      (fun v ↦ evenKernel.profStage1 v 869) 869 evNode869 = true := by
  decide +kernel

/-- The packed values at the node `870`. -/
def evNode870 : ℕ := precomputed% 2280 0xf4bead5a07c77cf5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 870)
    (fun v ↦ evenKernel.profStage1 v 870) 870)

/-- At `β = 870π/3612`, the stored values `evNode870` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode870_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 870)
      (fun v ↦ evenKernel.profStage1 v 870) 870 evNode870 = true := by
  decide +kernel

/-- The packed values at the node `871`. -/
def evNode871 : ℕ := precomputed% 2280 0xc635cd1cf78fa864
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 871)
    (fun v ↦ evenKernel.profStage1 v 871) 871)

/-- At `β = 871π/3612`, the stored values `evNode871` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode871_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 871)
      (fun v ↦ evenKernel.profStage1 v 871) 871 evNode871 = true := by
  decide +kernel

/-- The packed values at the node `872`. -/
def evNode872 : ℕ := precomputed% 2280 0x4c0be2dc831ba48d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 872)
    (fun v ↦ evenKernel.profStage1 v 872) 872)

/-- At `β = 872π/3612`, the stored values `evNode872` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode872_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 872)
      (fun v ↦ evenKernel.profStage1 v 872) 872 evNode872 = true := by
  decide +kernel

/-- The packed values at the node `873`. -/
def evNode873 : ℕ := precomputed% 2280 0x43a0d751a3968bf0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 873)
    (fun v ↦ evenKernel.profStage1 v 873) 873)

/-- At `β = 873π/3612`, the stored values `evNode873` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode873_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 873)
      (fun v ↦ evenKernel.profStage1 v 873) 873 evNode873 = true := by
  decide +kernel

/-- The packed values at the node `874`. -/
def evNode874 : ℕ := precomputed% 2280 0xeac42bc3d7eccd7c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 874)
    (fun v ↦ evenKernel.profStage1 v 874) 874)

/-- At `β = 874π/3612`, the stored values `evNode874` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode874_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 874)
      (fun v ↦ evenKernel.profStage1 v 874) 874 evNode874 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
