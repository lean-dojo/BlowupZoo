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
# The even residual pairings at the nodes 925 to 949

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

/-- The packed values at the node `925`. -/
def evNode925 : ℕ := precomputed% 2280 0x8652275e969dd026
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 925)
    (fun v ↦ evenKernel.profStage1 v 925) 925)

/-- At `β = 925π/3612`, the stored values `evNode925` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode925_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 925)
      (fun v ↦ evenKernel.profStage1 v 925) 925 evNode925 = true := by
  decide +kernel

/-- The packed values at the node `926`. -/
def evNode926 : ℕ := precomputed% 2280 0xc78564eee06ca67e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 926)
    (fun v ↦ evenKernel.profStage1 v 926) 926)

/-- At `β = 926π/3612`, the stored values `evNode926` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode926_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 926)
      (fun v ↦ evenKernel.profStage1 v 926) 926 evNode926 = true := by
  decide +kernel

/-- The packed values at the node `927`. -/
def evNode927 : ℕ := precomputed% 2280 0x63dac7557a83a24b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 927)
    (fun v ↦ evenKernel.profStage1 v 927) 927)

/-- At `β = 927π/3612`, the stored values `evNode927` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode927_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 927)
      (fun v ↦ evenKernel.profStage1 v 927) 927 evNode927 = true := by
  decide +kernel

/-- The packed values at the node `928`. -/
def evNode928 : ℕ := precomputed% 2280 0x36ed9607cc847354
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 928)
    (fun v ↦ evenKernel.profStage1 v 928) 928)

/-- At `β = 928π/3612`, the stored values `evNode928` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode928_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 928)
      (fun v ↦ evenKernel.profStage1 v 928) 928 evNode928 = true := by
  decide +kernel

/-- The packed values at the node `929`. -/
def evNode929 : ℕ := precomputed% 2280 0x53c45c107ad730df
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 929)
    (fun v ↦ evenKernel.profStage1 v 929) 929)

/-- At `β = 929π/3612`, the stored values `evNode929` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode929_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 929)
      (fun v ↦ evenKernel.profStage1 v 929) 929 evNode929 = true := by
  decide +kernel

/-- The packed values at the node `930`. -/
def evNode930 : ℕ := precomputed% 2280 0xc16a5d30e3263f0f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 930)
    (fun v ↦ evenKernel.profStage1 v 930) 930)

/-- At `β = 930π/3612`, the stored values `evNode930` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode930_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 930)
      (fun v ↦ evenKernel.profStage1 v 930) 930 evNode930 = true := by
  decide +kernel

/-- The packed values at the node `931`. -/
def evNode931 : ℕ := precomputed% 2280 0x753446e6f2d5b0cf
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 931)
    (fun v ↦ evenKernel.profStage1 v 931) 931)

/-- At `β = 931π/3612`, the stored values `evNode931` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode931_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 931)
      (fun v ↦ evenKernel.profStage1 v 931) 931 evNode931 = true := by
  decide +kernel

/-- The packed values at the node `932`. -/
def evNode932 : ℕ := precomputed% 2280 0xe491375f68b27209
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 932)
    (fun v ↦ evenKernel.profStage1 v 932) 932)

/-- At `β = 932π/3612`, the stored values `evNode932` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode932_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 932)
      (fun v ↦ evenKernel.profStage1 v 932) 932 evNode932 = true := by
  decide +kernel

/-- The packed values at the node `933`. -/
def evNode933 : ℕ := precomputed% 2280 0xa96cc63eed657e27
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 933)
    (fun v ↦ evenKernel.profStage1 v 933) 933)

/-- At `β = 933π/3612`, the stored values `evNode933` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode933_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 933)
      (fun v ↦ evenKernel.profStage1 v 933) 933 evNode933 = true := by
  decide +kernel

/-- The packed values at the node `934`. -/
def evNode934 : ℕ := precomputed% 2280 0xc43780825e9635d6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 934)
    (fun v ↦ evenKernel.profStage1 v 934) 934)

/-- At `β = 934π/3612`, the stored values `evNode934` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode934_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 934)
      (fun v ↦ evenKernel.profStage1 v 934) 934 evNode934 = true := by
  decide +kernel

/-- The packed values at the node `935`. -/
def evNode935 : ℕ := precomputed% 2280 0x0188fef3657ffc1f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 935)
    (fun v ↦ evenKernel.profStage1 v 935) 935)

/-- At `β = 935π/3612`, the stored values `evNode935` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode935_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 935)
      (fun v ↦ evenKernel.profStage1 v 935) 935 evNode935 = true := by
  decide +kernel

/-- The packed values at the node `936`. -/
def evNode936 : ℕ := precomputed% 2280 0xb9c1ef6c4506e732
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 936)
    (fun v ↦ evenKernel.profStage1 v 936) 936)

/-- At `β = 936π/3612`, the stored values `evNode936` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode936_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 936)
      (fun v ↦ evenKernel.profStage1 v 936) 936 evNode936 = true := by
  decide +kernel

/-- The packed values at the node `937`. -/
def evNode937 : ℕ := precomputed% 2280 0x94787743185563df
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 937)
    (fun v ↦ evenKernel.profStage1 v 937) 937)

/-- At `β = 937π/3612`, the stored values `evNode937` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode937_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 937)
      (fun v ↦ evenKernel.profStage1 v 937) 937 evNode937 = true := by
  decide +kernel

/-- The packed values at the node `938`. -/
def evNode938 : ℕ := precomputed% 2280 0xc4aaa0f4969d2a88
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 938)
    (fun v ↦ evenKernel.profStage1 v 938) 938)

/-- At `β = 938π/3612`, the stored values `evNode938` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode938_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 938)
      (fun v ↦ evenKernel.profStage1 v 938) 938 evNode938 = true := by
  decide +kernel

/-- The packed values at the node `939`. -/
def evNode939 : ℕ := precomputed% 2280 0xbe299b5b248397c2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 939)
    (fun v ↦ evenKernel.profStage1 v 939) 939)

/-- At `β = 939π/3612`, the stored values `evNode939` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode939_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 939)
      (fun v ↦ evenKernel.profStage1 v 939) 939 evNode939 = true := by
  decide +kernel

/-- The packed values at the node `940`. -/
def evNode940 : ℕ := precomputed% 2280 0xd33c313e9364c10f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 940)
    (fun v ↦ evenKernel.profStage1 v 940) 940)

/-- At `β = 940π/3612`, the stored values `evNode940` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode940_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 940)
      (fun v ↦ evenKernel.profStage1 v 940) 940 evNode940 = true := by
  decide +kernel

/-- The packed values at the node `941`. -/
def evNode941 : ℕ := precomputed% 2280 0xe3d01bb058d8b779
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 941)
    (fun v ↦ evenKernel.profStage1 v 941) 941)

/-- At `β = 941π/3612`, the stored values `evNode941` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode941_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 941)
      (fun v ↦ evenKernel.profStage1 v 941) 941 evNode941 = true := by
  decide +kernel

/-- The packed values at the node `942`. -/
def evNode942 : ℕ := precomputed% 2280 0x4ef08b848d63166d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 942)
    (fun v ↦ evenKernel.profStage1 v 942) 942)

/-- At `β = 942π/3612`, the stored values `evNode942` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode942_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 942)
      (fun v ↦ evenKernel.profStage1 v 942) 942 evNode942 = true := by
  decide +kernel

/-- The packed values at the node `943`. -/
def evNode943 : ℕ := precomputed% 2280 0x7a2d42dfc955e241
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 943)
    (fun v ↦ evenKernel.profStage1 v 943) 943)

/-- At `β = 943π/3612`, the stored values `evNode943` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode943_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 943)
      (fun v ↦ evenKernel.profStage1 v 943) 943 evNode943 = true := by
  decide +kernel

/-- The packed values at the node `944`. -/
def evNode944 : ℕ := precomputed% 2280 0xc5039adc4e2fd1f7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 944)
    (fun v ↦ evenKernel.profStage1 v 944) 944)

/-- At `β = 944π/3612`, the stored values `evNode944` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode944_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 944)
      (fun v ↦ evenKernel.profStage1 v 944) 944 evNode944 = true := by
  decide +kernel

/-- The packed values at the node `945`. -/
def evNode945 : ℕ := precomputed% 2280 0x8e4a06e4192fc371
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 945)
    (fun v ↦ evenKernel.profStage1 v 945) 945)

/-- At `β = 945π/3612`, the stored values `evNode945` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode945_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 945)
      (fun v ↦ evenKernel.profStage1 v 945) 945 evNode945 = true := by
  decide +kernel

/-- The packed values at the node `946`. -/
def evNode946 : ℕ := precomputed% 2280 0x592ea97799698e39
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 946)
    (fun v ↦ evenKernel.profStage1 v 946) 946)

/-- At `β = 946π/3612`, the stored values `evNode946` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode946_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 946)
      (fun v ↦ evenKernel.profStage1 v 946) 946 evNode946 = true := by
  decide +kernel

/-- The packed values at the node `947`. -/
def evNode947 : ℕ := precomputed% 2280 0x2c65a8f20987273b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 947)
    (fun v ↦ evenKernel.profStage1 v 947) 947)

/-- At `β = 947π/3612`, the stored values `evNode947` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode947_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 947)
      (fun v ↦ evenKernel.profStage1 v 947) 947 evNode947 = true := by
  decide +kernel

/-- The packed values at the node `948`. -/
def evNode948 : ℕ := precomputed% 2280 0xe1965c31fc61a38f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 948)
    (fun v ↦ evenKernel.profStage1 v 948) 948)

/-- At `β = 948π/3612`, the stored values `evNode948` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode948_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 948)
      (fun v ↦ evenKernel.profStage1 v 948) 948 evNode948 = true := by
  decide +kernel

/-- The packed values at the node `949`. -/
def evNode949 : ℕ := precomputed% 2280 0xb69e92b4781809b9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 949)
    (fun v ↦ evenKernel.profStage1 v 949) 949)

/-- At `β = 949π/3612`, the stored values `evNode949` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode949_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 949)
      (fun v ↦ evenKernel.profStage1 v 949) 949 evNode949 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
