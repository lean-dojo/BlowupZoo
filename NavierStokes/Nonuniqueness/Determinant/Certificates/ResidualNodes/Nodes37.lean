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
# The residual pairings at the nodes 925 to 949

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `925`. -/
def resNode925 : ℕ := precomputed% 26775 0x8aa08efefa8b12dc
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 925)
    (fun v ↦ residualKernel.profStage1 v 925) 925)

/-- At `β = 925π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode925`. -/
theorem resNode925_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 925)
      (fun v ↦ residualKernel.profStage1 v 925) 925 resNode925 = true := by
  decide +kernel

/-- The packed pairings at the node `926`. -/
def resNode926 : ℕ := precomputed% 26775 0x6145521dc9f54299
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 926)
    (fun v ↦ residualKernel.profStage1 v 926) 926)

/-- At `β = 926π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode926`. -/
theorem resNode926_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 926)
      (fun v ↦ residualKernel.profStage1 v 926) 926 resNode926 = true := by
  decide +kernel

/-- The packed pairings at the node `927`. -/
def resNode927 : ℕ := precomputed% 26775 0xad569ee92b4101f9
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 927)
    (fun v ↦ residualKernel.profStage1 v 927) 927)

/-- At `β = 927π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode927`. -/
theorem resNode927_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 927)
      (fun v ↦ residualKernel.profStage1 v 927) 927 resNode927 = true := by
  decide +kernel

/-- The packed pairings at the node `928`. -/
def resNode928 : ℕ := precomputed% 26775 0xaa542b23ac007b13
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 928)
    (fun v ↦ residualKernel.profStage1 v 928) 928)

/-- At `β = 928π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode928`. -/
theorem resNode928_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 928)
      (fun v ↦ residualKernel.profStage1 v 928) 928 resNode928 = true := by
  decide +kernel

/-- The packed pairings at the node `929`. -/
def resNode929 : ℕ := precomputed% 26775 0x7a745a21e8534a4d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 929)
    (fun v ↦ residualKernel.profStage1 v 929) 929)

/-- At `β = 929π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode929`. -/
theorem resNode929_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 929)
      (fun v ↦ residualKernel.profStage1 v 929) 929 resNode929 = true := by
  decide +kernel

/-- The packed pairings at the node `930`. -/
def resNode930 : ℕ := precomputed% 26775 0x55b2c6beb727c094
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 930)
    (fun v ↦ residualKernel.profStage1 v 930) 930)

/-- At `β = 930π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode930`. -/
theorem resNode930_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 930)
      (fun v ↦ residualKernel.profStage1 v 930) 930 resNode930 = true := by
  decide +kernel

/-- The packed pairings at the node `931`. -/
def resNode931 : ℕ := precomputed% 26775 0x8d4fe7eeea5f1678
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 931)
    (fun v ↦ residualKernel.profStage1 v 931) 931)

/-- At `β = 931π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode931`. -/
theorem resNode931_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 931)
      (fun v ↦ residualKernel.profStage1 v 931) 931 resNode931 = true := by
  decide +kernel

/-- The packed pairings at the node `932`. -/
def resNode932 : ℕ := precomputed% 26775 0xc7a85fc2816ca447
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 932)
    (fun v ↦ residualKernel.profStage1 v 932) 932)

/-- At `β = 932π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode932`. -/
theorem resNode932_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 932)
      (fun v ↦ residualKernel.profStage1 v 932) 932 resNode932 = true := by
  decide +kernel

/-- The packed pairings at the node `933`. -/
def resNode933 : ℕ := precomputed% 26775 0xee38b8f2ebb27d1a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 933)
    (fun v ↦ residualKernel.profStage1 v 933) 933)

/-- At `β = 933π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode933`. -/
theorem resNode933_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 933)
      (fun v ↦ residualKernel.profStage1 v 933) 933 resNode933 = true := by
  decide +kernel

/-- The packed pairings at the node `934`. -/
def resNode934 : ℕ := precomputed% 26775 0x26772a4a66a740aa
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 934)
    (fun v ↦ residualKernel.profStage1 v 934) 934)

/-- At `β = 934π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode934`. -/
theorem resNode934_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 934)
      (fun v ↦ residualKernel.profStage1 v 934) 934 resNode934 = true := by
  decide +kernel

/-- The packed pairings at the node `935`. -/
def resNode935 : ℕ := precomputed% 26775 0x9a3383e857cf812f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 935)
    (fun v ↦ residualKernel.profStage1 v 935) 935)

/-- At `β = 935π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode935`. -/
theorem resNode935_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 935)
      (fun v ↦ residualKernel.profStage1 v 935) 935 resNode935 = true := by
  decide +kernel

/-- The packed pairings at the node `936`. -/
def resNode936 : ℕ := precomputed% 26775 0x55b9503050997d3f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 936)
    (fun v ↦ residualKernel.profStage1 v 936) 936)

/-- At `β = 936π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode936`. -/
theorem resNode936_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 936)
      (fun v ↦ residualKernel.profStage1 v 936) 936 resNode936 = true := by
  decide +kernel

/-- The packed pairings at the node `937`. -/
def resNode937 : ℕ := precomputed% 26775 0xdd52bdf44629a5dc
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 937)
    (fun v ↦ residualKernel.profStage1 v 937) 937)

/-- At `β = 937π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode937`. -/
theorem resNode937_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 937)
      (fun v ↦ residualKernel.profStage1 v 937) 937 resNode937 = true := by
  decide +kernel

/-- The packed pairings at the node `938`. -/
def resNode938 : ℕ := precomputed% 26775 0x9d493afc2b2d3197
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 938)
    (fun v ↦ residualKernel.profStage1 v 938) 938)

/-- At `β = 938π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode938`. -/
theorem resNode938_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 938)
      (fun v ↦ residualKernel.profStage1 v 938) 938 resNode938 = true := by
  decide +kernel

/-- The packed pairings at the node `939`. -/
def resNode939 : ℕ := precomputed% 26775 0xfcbac4445e5b7145
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 939)
    (fun v ↦ residualKernel.profStage1 v 939) 939)

/-- At `β = 939π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode939`. -/
theorem resNode939_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 939)
      (fun v ↦ residualKernel.profStage1 v 939) 939 resNode939 = true := by
  decide +kernel

/-- The packed pairings at the node `940`. -/
def resNode940 : ℕ := precomputed% 26775 0x00e7b4ec2b150baa
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 940)
    (fun v ↦ residualKernel.profStage1 v 940) 940)

/-- At `β = 940π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode940`. -/
theorem resNode940_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 940)
      (fun v ↦ residualKernel.profStage1 v 940) 940 resNode940 = true := by
  decide +kernel

/-- The packed pairings at the node `941`. -/
def resNode941 : ℕ := precomputed% 26775 0x1367937924f0c05b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 941)
    (fun v ↦ residualKernel.profStage1 v 941) 941)

/-- At `β = 941π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode941`. -/
theorem resNode941_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 941)
      (fun v ↦ residualKernel.profStage1 v 941) 941 resNode941 = true := by
  decide +kernel

/-- The packed pairings at the node `942`. -/
def resNode942 : ℕ := precomputed% 26775 0xd14b5124059808f5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 942)
    (fun v ↦ residualKernel.profStage1 v 942) 942)

/-- At `β = 942π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode942`. -/
theorem resNode942_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 942)
      (fun v ↦ residualKernel.profStage1 v 942) 942 resNode942 = true := by
  decide +kernel

/-- The packed pairings at the node `943`. -/
def resNode943 : ℕ := precomputed% 26775 0xf4e74d37165a7160
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 943)
    (fun v ↦ residualKernel.profStage1 v 943) 943)

/-- At `β = 943π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode943`. -/
theorem resNode943_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 943)
      (fun v ↦ residualKernel.profStage1 v 943) 943 resNode943 = true := by
  decide +kernel

/-- The packed pairings at the node `944`. -/
def resNode944 : ℕ := precomputed% 26775 0xe4fdc555b6a395b1
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 944)
    (fun v ↦ residualKernel.profStage1 v 944) 944)

/-- At `β = 944π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode944`. -/
theorem resNode944_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 944)
      (fun v ↦ residualKernel.profStage1 v 944) 944 resNode944 = true := by
  decide +kernel

/-- The packed pairings at the node `945`. -/
def resNode945 : ℕ := precomputed% 26775 0xb9ab9c1045dcfa0f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 945)
    (fun v ↦ residualKernel.profStage1 v 945) 945)

/-- At `β = 945π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode945`. -/
theorem resNode945_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 945)
      (fun v ↦ residualKernel.profStage1 v 945) 945 resNode945 = true := by
  decide +kernel

/-- The packed pairings at the node `946`. -/
def resNode946 : ℕ := precomputed% 26775 0x9a113df391daa98b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 946)
    (fun v ↦ residualKernel.profStage1 v 946) 946)

/-- At `β = 946π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode946`. -/
theorem resNode946_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 946)
      (fun v ↦ residualKernel.profStage1 v 946) 946 resNode946 = true := by
  decide +kernel

/-- The packed pairings at the node `947`. -/
def resNode947 : ℕ := precomputed% 26775 0x85e333c6b8e26280
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 947)
    (fun v ↦ residualKernel.profStage1 v 947) 947)

/-- At `β = 947π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode947`. -/
theorem resNode947_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 947)
      (fun v ↦ residualKernel.profStage1 v 947) 947 resNode947 = true := by
  decide +kernel

/-- The packed pairings at the node `948`. -/
def resNode948 : ℕ := precomputed% 26775 0x0a308565642c3dec
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 948)
    (fun v ↦ residualKernel.profStage1 v 948) 948)

/-- At `β = 948π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode948`. -/
theorem resNode948_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 948)
      (fun v ↦ residualKernel.profStage1 v 948) 948 resNode948 = true := by
  decide +kernel

/-- The packed pairings at the node `949`. -/
def resNode949 : ℕ := precomputed% 26775 0x9a66ead7f4e215cb
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 949)
    (fun v ↦ residualKernel.profStage1 v 949) 949)

/-- At `β = 949π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode949`. -/
theorem resNode949_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 949)
      (fun v ↦ residualKernel.profStage1 v 949) 949 resNode949 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
