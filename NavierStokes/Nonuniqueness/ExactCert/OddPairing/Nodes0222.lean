/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0210
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1776` to `1783` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1776` to `1783`
add?

## The idea

For each of these nodes the kernel computes the rows of the 25 residual tables and of the
weighted velocity of the eigenfunction from the stored coefficients, and tests the stored
value of the node: the form `⟨V, V⟩`, and for every field the forms `⟨R_j, V⟩` and
`⟨T_j, T_j⟩`, each against a stored number with a tolerance, with the caps of the rows. The
stored numbers are floating point values written here as literals; they prove nothing. A
node is two declarations, because the kernel keeps every value that it computes until the
end of a declaration. Each is closed by `cega`, which in the default build has the kernel
evaluate the test.

## Main results

All for one example, the November data.

* `node1776` to `node1783`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1776_first`, `_second` to `node1783_first`, `_second`: the two tests of a
  node.

## Relations

`firstCheck` and `fieldsCheck` are those of `NodeCheck.lean`. The import of an earlier module of
nodes orders the build only: nothing of that module is used here.

## What stays open

That a passed test encloses the integrals in `θ` at the node is not proved in this module.
Written by `Computation/Exact/generate-odd-pairing.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.OddPairing

open CAS.Numerics

/-- The stored value of the node `1776`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1776 : ℕ :=
  consChunk 288 0x80000000000000000048b357800000000000000001de7ab07ffffffffffffffffe568b1b <|
  consChunk 288 0x8000000000000000003c41ef7fffffffffffffffffa9b6617fffffffffffffffff854a4c <|
  consChunk 288 0x7fffffffffffffffffe11fcf800000000000000000232e197fffffffffffffffffd19a52 <|
  consChunk 288 0x8000000000000000000f3ce17ffffffffffffffffff2220c8000000000000000001ec311 <|
  consChunk 288 0x7ffffffffffffffffff5224a7ffffffffffffffffff012db8000000000000000000d6ea5 <|
  consChunk 288 0x7fffffffffffffffffff731a8000000000000000000f4d1180000000000000000002988d <|
  consChunk 288 0x7ffffffffffffffffffb4fe58000000000000000000757077ffffffffffffffffff639f0 <|
  consChunk 288 0x7ffffffffffffffffff8ce177ffffffffffffffffffb4d007ffffffffffffffffff67db7 <|
  consChunk 288 0x80000000000000006bdd109a800000000000000060988d9e80000000000000000001aec0 <|
  consChunk 288 0x8000000000000000403f0b6980000000000000004d99149c8000000000000000643fde61 <|
  consChunk 288 0x80000000000000000521bb8e80000000000000002a47a0cb8000000000000000374fdd72 <|
  consChunk 288 0x8000000000000000113a7da780000000000000001ad099368000000000000000233e5201 <|
  consChunk 288 0x8000000000000000002b9e2b80000000000000000c664cfb8000000000000000069ce887 <|
  consChunk 288 0x8000000000000000033d719a80000000000000000190ae14800000000000000009240334 <|
  consChunk 288 0x8000000000000000045df1cd80000000000000000039b4f5800000000000000004baa441 <|
  consChunk 288 0x80000000000000000141136e800000000000000001b4c8408000000000000000013038e1 <|
  consChunk 288 0x800000000000000000336239800000000000000000d18a15800000000000000000a9555b <|
  0x8000000000000208f24a483e8000000000000023736f8cdd80000000000000019d4f0a39

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1776` pass. -/
theorem node1776_first : firstCheck 1776 node1776 = true := by
  cega

/-- The fields `13` to `24` of the node `1776` pass. -/
theorem node1776_second : fieldsCheck 13 12 1776 node1776 = true := by
  cega

/-- The stored value of the node `1777`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1777 : ℕ :=
  consChunk 288 0x8000000000000000004c0ab1800000000000000001d71d827ffffffffffffffffe5cd250 <|
  consChunk 288 0x8000000000000000003ed6057fffffffffffffffffa797d17fffffffffffffffff83cf26 <|
  consChunk 288 0x7fffffffffffffffffde77cd800000000000000000238c607fffffffffffffffffcf1fdd <|
  consChunk 288 0x8000000000000000001064337ffffffffffffffffff0051b800000000000000000210356 <|
  consChunk 288 0x7ffffffffffffffffff39ccc7ffffffffffffffffff0942f8000000000000000000f325f <|
  consChunk 288 0x7ffffffffffffffffffe18788000000000000000000fe2df80000000000000000001b1a5 <|
  consChunk 288 0x7ffffffffffffffffffc2bbf8000000000000000000862947ffffffffffffffffff68dc8 <|
  consChunk 288 0x7ffffffffffffffffff8ad367ffffffffffffffffffc2a657ffffffffffffffffff6136d <|
  consChunk 288 0x800000000000000029033d2f8000000000000000247c936780000000000000000001091d <|
  consChunk 288 0x80000000000000001a5a908580000000000000001ecd94c4800000000000000026c25e47 <|
  consChunk 288 0x800000000000000002295e908000000000000000127cce378000000000000000173ee06d <|
  consChunk 288 0x800000000000000007cda3dd80000000000000000bd2346180000000000000000f1c0020 <|
  consChunk 288 0x8000000000000000000a0ad2800000000000000005a9714a800000000000000002f841ba <|
  consChunk 288 0x80000000000000000151ccf9800000000000000000c7f3768000000000000000042270ef <|
  consChunk 288 0x800000000000000001fffece8000000000000000000c53e88000000000000000023afcb4 <|
  consChunk 288 0x800000000000000000a5b3fe800000000000000000a46eac80000000000000000099a85b <|
  consChunk 288 0x80000000000000000032049f800000000000000000680ffb80000000000000000034cabb <|
  0x80000000000001dec7906f6f80000000000000230127d71080000000000000019cfc7a76

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1777` pass. -/
theorem node1777_first : firstCheck 1777 node1777 = true := by
  cega

/-- The fields `13` to `24` of the node `1777` pass. -/
theorem node1777_second : fieldsCheck 13 12 1777 node1777 = true := by
  cega

/-- The stored value of the node `1778`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1778 : ℕ :=
  consChunk 288 0x80000000000000000051e75a800000000000000001d2937c7ffffffffffffffffe607c71 <|
  consChunk 288 0x80000000000000000043699f7fffffffffffffffffa3597e7fffffffffffffffff800480 <|
  consChunk 288 0x7fffffffffffffffffda2947800000000000000000248e047fffffffffffffffffcae0b6 <|
  consChunk 288 0x8000000000000000001248097fffffffffffffffffecbc8780000000000000000024b9aa <|
  consChunk 288 0x7ffffffffffffffffff13c687ffffffffffffffffff11cd380000000000000000011f740 <|
  consChunk 288 0x7ffffffffffffffffffc198480000000000000000010f235800000000000000000006805 <|
  consChunk 288 0x7ffffffffffffffffffd5e6d8000000000000000000a04267ffffffffffffffffff6e81d <|
  consChunk 288 0x7ffffffffffffffffff864957ffffffffffffffffffd5f547ffffffffffffffffff5571b <|
  consChunk 288 0x800000000000000007671acd8000000000000000074568f8800000000000000000001b49 <|
  consChunk 288 0x8000000000000000054b3acf800000000000000005ae74d680000000000000000710a89a <|
  consChunk 288 0x80000000000000000059b858800000000000000004465ee3800000000000000004ba0dab <|
  consChunk 288 0x800000000000000001a8c19d8000000000000000023bda5680000000000000000291a859 <|
  consChunk 288 0x8000000000000000000252528000000000000000012f9f6c8000000000000000008c9f70 <|
  consChunk 288 0x800000000000000000405cef80000000000000000023d737800000000000000000dc6f1b <|
  consChunk 288 0x8000000000000000007787f680000000000000000002c7558000000000000000006b6ddc <|
  consChunk 288 0x80000000000000000025a9618000000000000000001e356a8000000000000000001ae833 <|
  consChunk 288 0x80000000000000000030aef680000000000000000010cd348000000000000000000bdbe7 <|
  0x80000000000001e382868a188000000000000022a896233980000000000000019b834ef6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1778` pass. -/
theorem node1778_first : firstCheck 1778 node1778 = true := by
  cega

/-- The fields `13` to `24` of the node `1778` pass. -/
theorem node1778_second : fieldsCheck 13 12 1778 node1778 = true := by
  cega

/-- The stored value of the node `1779`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1779 : ℕ :=
  consChunk 288 0x8000000000000000005871f0800000000000000001cefb537ffffffffffffffffe634bcc <|
  consChunk 288 0x8000000000000000004887aa7fffffffffffffffff9e85737fffffffffffffffff7b92f2 <|
  consChunk 288 0x7fffffffffffffffffd56aea80000000000000000025be047fffffffffffffffffc627aa <|
  consChunk 288 0x800000000000000000145d897fffffffffffffffffe9257180000000000000000028d3f2 <|
  consChunk 288 0x7fffffffffffffffffeea2817ffffffffffffffffff1a594800000000000000000150006 <|
  consChunk 288 0x7ffffffffffffffffff9f04c80000000000000000012227c7fffffffffffffffffff05ba <|
  consChunk 288 0x7ffffffffffffffffffea69e8000000000000000000bcd3d7ffffffffffffffffff742fa <|
  consChunk 288 0x7ffffffffffffffffff810d07ffffffffffffffffffeaa107ffffffffffffffffff48488 <|
  consChunk 288 0x8000000000000000231c31718000000000000000216090967fffffffffffffffffff1b13 <|
  consChunk 288 0x800000000000000012bf1ee68000000000000000173eddd880000000000000001fa87cb9 <|
  consChunk 288 0x8000000000000000013330f880000000000000000ba146c780000000000000000f4e644c <|
  consChunk 288 0x800000000000000003f555f0800000000000000006134cf980000000000000000811954e <|
  consChunk 288 0x8000000000000000001ad8e1800000000000000002bae4a78000000000000000015fe8cd <|
  consChunk 288 0x800000000000000000ee28b28000000000000000002d14c0800000000000000002118b38 <|
  consChunk 288 0x8000000000000000010f5f1a80000000000000000025043a800000000000000000cf6a52 <|
  consChunk 288 0x8000000000000000002c563b8000000000000000009250468000000000000000001d6e8d <|
  consChunk 288 0x8000000000000000002f6117800000000000000000141d6a80000000000000000051181d <|
  0x80000000000001e52c57321f80000000000000224588784280000000000000019a8dacd6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1779` pass. -/
theorem node1779_first : firstCheck 1779 node1779 = true := by
  cega

/-- The fields `13` to `24` of the node `1779` pass. -/
theorem node1779_second : fieldsCheck 13 12 1779 node1779 = true := by
  cega

/-- The stored value of the node `1780`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1780 : ℕ :=
  consChunk 288 0x8000000000000000005dbd10800000000000000001ca5ca17ffffffffffffffffe67176c <|
  consChunk 288 0x8000000000000000004ca9927fffffffffffffffff9ab8417fffffffffffffffff783741 <|
  consChunk 288 0x7fffffffffffffffffd181d680000000000000000026a1ca7fffffffffffffffffc24f1d <|
  consChunk 288 0x8000000000000000001613827fffffffffffffffffe6274d8000000000000000002c3327 <|
  consChunk 288 0x7fffffffffffffffffec78097ffffffffffffffffff226e680000000000000000017867b <|
  consChunk 288 0x7ffffffffffffffffff81c918000000000000000001316fe7ffffffffffffffffffdd82a <|
  consChunk 288 0x7fffffffffffffffffffc0088000000000000000000d4a227ffffffffffffffffff79824 <|
  consChunk 288 0x7ffffffffffffffffff7cfe57fffffffffffffffffffc5d77ffffffffffffffffff3da4f <|
  consChunk 288 0x800000000000000065aabce680000000000000005da16d957ffffffffffffffffffe40cf <|
  consChunk 288 0x800000000000000037e94b848000000000000000454db36880000000000000005c9f707e <|
  consChunk 288 0x800000000000000004047993800000000000000022b9714480000000000000002e83db4d <|
  consChunk 288 0x80000000000000000ce2ceba800000000000000014475e5380000000000000001b2b0c57 <|
  consChunk 288 0x8000000000000000003f84ea80000000000000000913bfd5800000000000000004c9bd01 <|
  consChunk 288 0x800000000000000002cf3bd1800000000000000000dd0080800000000000000006cd7e03 <|
  consChunk 288 0x8000000000000000035068428000000000000000005704298000000000000000031892f7 <|
  consChunk 288 0x800000000000000000b58d29800000000000000001a29bcf8000000000000000009fbcf5 <|
  consChunk 288 0x8000000000000000002e1adc8000000000000000006f785d800000000000000000cc550d <|
  0x80000000000001ea96420ec48000000000000021d22c184880000000000000019a65c0b7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1780` pass. -/
theorem node1780_first : firstCheck 1780 node1780 = true := by
  cega

/-- The fields `13` to `24` of the node `1780` pass. -/
theorem node1780_second : fieldsCheck 13 12 1780 node1780 = true := by
  cega

/-- The stored value of the node `1781`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1781 : ℕ :=
  consChunk 288 0x800000000000000000603096800000000000000001c3154a7ffffffffffffffffe6d64e8 <|
  consChunk 288 0x8000000000000000004e8c247fffffffffffffffff99474c7fffffffffffffffff7761b1 <|
  consChunk 288 0x7fffffffffffffffffcf7af180000000000000000026d3cd7fffffffffffffffffc075bb <|
  consChunk 288 0x80000000000000000016f1f77fffffffffffffffffe481938000000000000000002de9bc <|
  consChunk 288 0x7fffffffffffffffffeb48c67ffffffffffffffffff29a8c80000000000000000018e691 <|
  consChunk 288 0x7ffffffffffffffffff708028000000000000000001383047ffffffffffffffffffd1f3d <|
  consChunk 288 0x8000000000000000000072418000000000000000000e1b107ffffffffffffffffff7e279 <|
  consChunk 288 0x7ffffffffffffffffff7baab8000000000000000000079d27ffffffffffffffffff38c41 <|
  consChunk 288 0x8000000000000000987851cb80000000000000008a9b77147ffffffffffffffffffdbb15 <|
  consChunk 288 0x80000000000000005655512e80000000000000006a13a62c80000000000000008bf2e5d0 <|
  consChunk 288 0x8000000000000000067c14ea800000000000000036a8c9c8800000000000000048c7c63a <|
  consChunk 288 0x8000000000000000152084d180000000000000002130cbba80000000000000002c2ce4f8 <|
  consChunk 288 0x8000000000000000005241bf80000000000000000f067b7e800000000000000007fcd454 <|
  consChunk 288 0x800000000000000004591df2800000000000000001a2d83680000000000000000b2efd54 <|
  consChunk 288 0x8000000000000000056255ae8000000000000000006fc89b80000000000000000566652c <|
  consChunk 288 0x80000000000000000150bc278000000000000000026fbe4b8000000000000000013680a9 <|
  consChunk 288 0x8000000000000000002cdc1f800000000000000000d780c780000000000000000118b28f <|
  0x80000000000002037e00c4a980000000000000214e61468e80000000000000019b151a1e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1781` pass. -/
theorem node1781_first : firstCheck 1781 node1781 = true := by
  cega

/-- The fields `13` to `24` of the node `1781` pass. -/
theorem node1781_second : fieldsCheck 13 12 1781 node1781 = true := by
  cega

/-- The stored value of the node `1782`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1782 : ℕ :=
  consChunk 288 0x8000000000000000005edf85800000000000000001b8314f7ffffffffffffffffe7716a0 <|
  consChunk 288 0x8000000000000000004d739d7fffffffffffffffff9af8f77fffffffffffffffff79e888 <|
  consChunk 288 0x7fffffffffffffffffcff24c8000000000000000002618f17fffffffffffffffffc1421d <|
  consChunk 288 0x80000000000000000016b3637fffffffffffffffffe4a36c8000000000000000002d6da3 <|
  consChunk 288 0x7fffffffffffffffffeb65e57ffffffffffffffffff2fce880000000000000000018c0f0 <|
  consChunk 288 0x7ffffffffffffffffff6eff6800000000000000000133a047ffffffffffffffffffcffec <|
  consChunk 288 0x800000000000000000009ca18000000000000000000e085e7ffffffffffffffffff81f05 <|
  consChunk 288 0x7ffffffffffffffffff7df9980000000000000000000a5107ffffffffffffffffff3b87e <|
  consChunk 288 0x800000000000000091b4ac008000000000000000834b9b127ffffffffffffffffffda4f3 <|
  consChunk 288 0x800000000000000054f60ad080000000000000006749a48d800000000000000086ae1880 <|
  consChunk 288 0x800000000000000006915b5a80000000000000003703836780000000000000004877fe9a <|
  consChunk 288 0x800000000000000015e3722b8000000000000000222af5dd80000000000000002d1280e7 <|
  consChunk 288 0x80000000000000000043b54780000000000000000fabb67d80000000000000000855daef <|
  consChunk 288 0x800000000000000004477146800000000000000001db375780000000000000000b998da4 <|
  consChunk 288 0x800000000000000005905e728000000000000000005b05df800000000000000005d240f4 <|
  consChunk 288 0x8000000000000000017dbec980000000000000000250e64b800000000000000001652c7b <|
  consChunk 288 0x8000000000000000002ba4bd800000000000000000f64156800000000000000000f77a8c <|
  0x800000000000021931941e818000000000000020be52dee980000000000000019c72550a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1782` pass. -/
theorem node1782_first : firstCheck 1782 node1782 = true := by
  cega

/-- The fields `13` to `24` of the node `1782` pass. -/
theorem node1782_second : fieldsCheck 13 12 1782 node1782 = true := by
  cega

/-- The stored value of the node `1783`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1783 : ℕ :=
  consChunk 288 0x80000000000000000059b69c800000000000000001a99a8a7ffffffffffffffffe843f75 <|
  consChunk 288 0x8000000000000000004950887fffffffffffffffff9fdda97fffffffffffffffff7fddfb <|
  consChunk 288 0x7fffffffffffffffffd2f475800000000000000000246c237fffffffffffffffffc4c20e <|
  consChunk 288 0x8000000000000000001552617fffffffffffffffffe695d68000000000000000002ab36d <|
  consChunk 288 0x7fffffffffffffffffecd6017ffffffffffffffffff34db8800000000000000000170db0 <|
  consChunk 288 0x7ffffffffffffffffff7d95d80000000000000000012385b7ffffffffffffffffffd7cfa <|
  consChunk 288 0x800000000000000000003cad8000000000000000000d0d737ffffffffffffffffff84d95 <|
  consChunk 288 0x7ffffffffffffffffff83fef8000000000000000000044ff7ffffffffffffffffff46186 <|
  consChunk 288 0x800000000000000056cc38ea80000000000000004d9560aa7ffffffffffffffffffe009a <|
  consChunk 288 0x800000000000000034cb6d5280000000000000003f1c798880000000000000005102ff5a <|
  consChunk 288 0x80000000000000000431dbda80000000000000002362014e80000000000000002db85726 <|
  consChunk 288 0x80000000000000000e809eb08000000000000000165b251e80000000000000001d1363c5 <|
  consChunk 288 0x8000000000000000001fda0580000000000000000a73fdec800000000000000005888d14 <|
  consChunk 288 0x800000000000000002a74c948000000000000000015706bc800000000000000007b01462 <|
  consChunk 288 0x800000000000000003b1822d80000000000000000029cb538000000000000000040107c3 <|
  consChunk 288 0x80000000000000000116b08e8000000000000000015edba080000000000000000104d960 <|
  consChunk 288 0x8000000000000000002a7493800000000000000000b22cb680000000000000000083b47f <|
  0x80000000000001f728ffa32680000000000000202df541ee80000000000000019dedfcda

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1783` pass. -/
theorem node1783_first : firstCheck 1783 node1783 = true := by
  cega

/-- The fields `13` to `24` of the node `1783` pass. -/
theorem node1783_second : fieldsCheck 13 12 1783 node1783 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
