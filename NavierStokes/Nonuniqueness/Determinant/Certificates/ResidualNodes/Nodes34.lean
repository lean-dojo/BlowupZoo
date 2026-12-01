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
# The residual pairings at the nodes 850 to 874

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `850`. -/
def resNode850 : ℕ := precomputed% 26775 0x72b02a8fa319941b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 850)
    (fun v ↦ residualKernel.profStage1 v 850) 850)

/-- At `β = 850π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode850`. -/
theorem resNode850_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 850)
      (fun v ↦ residualKernel.profStage1 v 850) 850 resNode850 = true := by
  decide +kernel

/-- The packed pairings at the node `851`. -/
def resNode851 : ℕ := precomputed% 26775 0xe5c2e36ebd727cae
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 851)
    (fun v ↦ residualKernel.profStage1 v 851) 851)

/-- At `β = 851π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode851`. -/
theorem resNode851_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 851)
      (fun v ↦ residualKernel.profStage1 v 851) 851 resNode851 = true := by
  decide +kernel

/-- The packed pairings at the node `852`. -/
def resNode852 : ℕ := precomputed% 26775 0xa2e4bd451533395f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 852)
    (fun v ↦ residualKernel.profStage1 v 852) 852)

/-- At `β = 852π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode852`. -/
theorem resNode852_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 852)
      (fun v ↦ residualKernel.profStage1 v 852) 852 resNode852 = true := by
  decide +kernel

/-- The packed pairings at the node `853`. -/
def resNode853 : ℕ := precomputed% 26775 0x9ec5b05fdfdf612a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 853)
    (fun v ↦ residualKernel.profStage1 v 853) 853)

/-- At `β = 853π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode853`. -/
theorem resNode853_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 853)
      (fun v ↦ residualKernel.profStage1 v 853) 853 resNode853 = true := by
  decide +kernel

/-- The packed pairings at the node `854`. -/
def resNode854 : ℕ := precomputed% 26775 0x86e4b4b18d11f452
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 854)
    (fun v ↦ residualKernel.profStage1 v 854) 854)

/-- At `β = 854π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode854`. -/
theorem resNode854_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 854)
      (fun v ↦ residualKernel.profStage1 v 854) 854 resNode854 = true := by
  decide +kernel

/-- The packed pairings at the node `855`. -/
def resNode855 : ℕ := precomputed% 26775 0x28a900a6802af458
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 855)
    (fun v ↦ residualKernel.profStage1 v 855) 855)

/-- At `β = 855π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode855`. -/
theorem resNode855_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 855)
      (fun v ↦ residualKernel.profStage1 v 855) 855 resNode855 = true := by
  decide +kernel

/-- The packed pairings at the node `856`. -/
def resNode856 : ℕ := precomputed% 26775 0xd06f3f0211ecd15c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 856)
    (fun v ↦ residualKernel.profStage1 v 856) 856)

/-- At `β = 856π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode856`. -/
theorem resNode856_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 856)
      (fun v ↦ residualKernel.profStage1 v 856) 856 resNode856 = true := by
  decide +kernel

/-- The packed pairings at the node `857`. -/
def resNode857 : ℕ := precomputed% 26775 0xdef01cb4a3d2c331
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 857)
    (fun v ↦ residualKernel.profStage1 v 857) 857)

/-- At `β = 857π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode857`. -/
theorem resNode857_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 857)
      (fun v ↦ residualKernel.profStage1 v 857) 857 resNode857 = true := by
  decide +kernel

/-- The packed pairings at the node `858`. -/
def resNode858 : ℕ := precomputed% 26775 0x219a26da6c21b536
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 858)
    (fun v ↦ residualKernel.profStage1 v 858) 858)

/-- At `β = 858π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode858`. -/
theorem resNode858_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 858)
      (fun v ↦ residualKernel.profStage1 v 858) 858 resNode858 = true := by
  decide +kernel

/-- The packed pairings at the node `859`. -/
def resNode859 : ℕ := precomputed% 26775 0xff0e5148c4509ab4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 859)
    (fun v ↦ residualKernel.profStage1 v 859) 859)

/-- At `β = 859π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode859`. -/
theorem resNode859_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 859)
      (fun v ↦ residualKernel.profStage1 v 859) 859 resNode859 = true := by
  decide +kernel

/-- The packed pairings at the node `860`. -/
def resNode860 : ℕ := precomputed% 26775 0x9fb438278c7d0a18
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 860)
    (fun v ↦ residualKernel.profStage1 v 860) 860)

/-- At `β = 860π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode860`. -/
theorem resNode860_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 860)
      (fun v ↦ residualKernel.profStage1 v 860) 860 resNode860 = true := by
  decide +kernel

/-- The packed pairings at the node `861`. -/
def resNode861 : ℕ := precomputed% 26775 0xc2461c43769b037b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 861)
    (fun v ↦ residualKernel.profStage1 v 861) 861)

/-- At `β = 861π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode861`. -/
theorem resNode861_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 861)
      (fun v ↦ residualKernel.profStage1 v 861) 861 resNode861 = true := by
  decide +kernel

/-- The packed pairings at the node `862`. -/
def resNode862 : ℕ := precomputed% 26775 0xa7b52090e6537fea
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 862)
    (fun v ↦ residualKernel.profStage1 v 862) 862)

/-- At `β = 862π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode862`. -/
theorem resNode862_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 862)
      (fun v ↦ residualKernel.profStage1 v 862) 862 resNode862 = true := by
  decide +kernel

/-- The packed pairings at the node `863`. -/
def resNode863 : ℕ := precomputed% 26775 0xde156635c4b6d297
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 863)
    (fun v ↦ residualKernel.profStage1 v 863) 863)

/-- At `β = 863π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode863`. -/
theorem resNode863_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 863)
      (fun v ↦ residualKernel.profStage1 v 863) 863 resNode863 = true := by
  decide +kernel

/-- The packed pairings at the node `864`. -/
def resNode864 : ℕ := precomputed% 26775 0x4b2ef5535fe2076d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 864)
    (fun v ↦ residualKernel.profStage1 v 864) 864)

/-- At `β = 864π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode864`. -/
theorem resNode864_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 864)
      (fun v ↦ residualKernel.profStage1 v 864) 864 resNode864 = true := by
  decide +kernel

/-- The packed pairings at the node `865`. -/
def resNode865 : ℕ := precomputed% 26775 0x2b949829d0cbb1c6
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 865)
    (fun v ↦ residualKernel.profStage1 v 865) 865)

/-- At `β = 865π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode865`. -/
theorem resNode865_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 865)
      (fun v ↦ residualKernel.profStage1 v 865) 865 resNode865 = true := by
  decide +kernel

/-- The packed pairings at the node `866`. -/
def resNode866 : ℕ := precomputed% 26775 0x6abc65ec0fc457d2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 866)
    (fun v ↦ residualKernel.profStage1 v 866) 866)

/-- At `β = 866π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode866`. -/
theorem resNode866_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 866)
      (fun v ↦ residualKernel.profStage1 v 866) 866 resNode866 = true := by
  decide +kernel

/-- The packed pairings at the node `867`. -/
def resNode867 : ℕ := precomputed% 26775 0xf8cc2e38974e3bd3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 867)
    (fun v ↦ residualKernel.profStage1 v 867) 867)

/-- At `β = 867π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode867`. -/
theorem resNode867_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 867)
      (fun v ↦ residualKernel.profStage1 v 867) 867 resNode867 = true := by
  decide +kernel

/-- The packed pairings at the node `868`. -/
def resNode868 : ℕ := precomputed% 26775 0x636df215ad82df47
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 868)
    (fun v ↦ residualKernel.profStage1 v 868) 868)

/-- At `β = 868π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode868`. -/
theorem resNode868_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 868)
      (fun v ↦ residualKernel.profStage1 v 868) 868 resNode868 = true := by
  decide +kernel

/-- The packed pairings at the node `869`. -/
def resNode869 : ℕ := precomputed% 26775 0xa1af3621d1a398fd
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 869)
    (fun v ↦ residualKernel.profStage1 v 869) 869)

/-- At `β = 869π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode869`. -/
theorem resNode869_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 869)
      (fun v ↦ residualKernel.profStage1 v 869) 869 resNode869 = true := by
  decide +kernel

/-- The packed pairings at the node `870`. -/
def resNode870 : ℕ := precomputed% 26775 0xd88c9768e55c9381
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 870)
    (fun v ↦ residualKernel.profStage1 v 870) 870)

/-- At `β = 870π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode870`. -/
theorem resNode870_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 870)
      (fun v ↦ residualKernel.profStage1 v 870) 870 resNode870 = true := by
  decide +kernel

/-- The packed pairings at the node `871`. -/
def resNode871 : ℕ := precomputed% 26775 0x964ce5b6e2f934e7
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 871)
    (fun v ↦ residualKernel.profStage1 v 871) 871)

/-- At `β = 871π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode871`. -/
theorem resNode871_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 871)
      (fun v ↦ residualKernel.profStage1 v 871) 871 resNode871 = true := by
  decide +kernel

/-- The packed pairings at the node `872`. -/
def resNode872 : ℕ := precomputed% 26775 0x2b1f995945db8226
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 872)
    (fun v ↦ residualKernel.profStage1 v 872) 872)

/-- At `β = 872π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode872`. -/
theorem resNode872_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 872)
      (fun v ↦ residualKernel.profStage1 v 872) 872 resNode872 = true := by
  decide +kernel

/-- The packed pairings at the node `873`. -/
def resNode873 : ℕ := precomputed% 26775 0xad98e48e9f8935a0
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 873)
    (fun v ↦ residualKernel.profStage1 v 873) 873)

/-- At `β = 873π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode873`. -/
theorem resNode873_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 873)
      (fun v ↦ residualKernel.profStage1 v 873) 873 resNode873 = true := by
  decide +kernel

/-- The packed pairings at the node `874`. -/
def resNode874 : ℕ := precomputed% 26775 0x73591e7852fa3093
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 874)
    (fun v ↦ residualKernel.profStage1 v 874) 874)

/-- At `β = 874π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode874`. -/
theorem resNode874_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 874)
      (fun v ↦ residualKernel.profStage1 v 874) 874 resNode874 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
