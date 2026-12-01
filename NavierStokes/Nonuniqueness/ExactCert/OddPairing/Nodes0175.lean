/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0163
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1400` to `1407` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1400` to `1407`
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

* `node1400` to `node1407`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1400_first`, `_second` to `node1407_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1400`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1400 : ℕ :=
  consChunk 288 0x80000000000000012edaa3698000000000000006867635827ffffffffffffffa3039eef7 <|
  consChunk 288 0x8000000000000000f6a25f127ffffffffffffffeaef5853c7ffffffffffffffe2f0c7ed9 <|
  consChunk 288 0x7fffffffffffffff71afc27d80000000000000008575faee7fffffffffffffff3e816c86 <|
  consChunk 288 0x800000000000000043d7d4777fffffffffffffffb7ed53ce80000000000000008831b9a0 <|
  consChunk 288 0x7fffffffffffffffc8c787f27fffffffffffffffcb0ca8a280000000000000004309f615 <|
  consChunk 288 0x7fffffffffffffffefc330da80000000000000003e2849cc8000000000000000000648c1 <|
  consChunk 288 0x7ffffffffffffffff7ebb286800000000000000025180f3a7fffffffffffffffdfb74ea0 <|
  consChunk 288 0x7fffffffffffffffe45874f67ffffffffffffffff77602d97fffffffffffffffd893e8b4 <|
  consChunk 288 0x80000000000000008f4b891a8000000000000000839ea8527fffffffffffffffff11d7a0 <|
  consChunk 288 0x80000000000000004c759ba88000000000000000601c7b5c800000000000000081a60dbd <|
  consChunk 288 0x800000000000000005813a8580000000000000002e4a497280000000000000003efd7697 <|
  consChunk 288 0x800000000000000010db669080000000000000001ad4e4c5800000000000000024991844 <|
  consChunk 288 0x800000000000000000618c4680000000000000000bca78cf80000000000000000644b191 <|
  consChunk 288 0x800000000000000003dbc7e88000000000000000010927a3800000000000000008e5eb7f <|
  consChunk 288 0x80000000000000000451a1fb800000000000000000857e2d800000000000000003ec38c4 <|
  consChunk 288 0x800000000000000000d6ce388000000000000000024ff0f4800000000000000000bd3836 <|
  consChunk 288 0x8000000000000000acf721ec800000000000000000879e4a8000000000000000012aab5a <|
  0x800000000000011c6a0a361680000000000003f6e7bccfa68000000000000001a78675ba

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1400` pass. -/
theorem node1400_first : firstCheck 1400 node1400 = true := by
  cega

/-- The fields `13` to `24` of the node `1400` pass. -/
theorem node1400_second : fieldsCheck 13 12 1400 node1400 = true := by
  cega

/-- The stored value of the node `1401`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1401 : ℕ :=
  consChunk 288 0x800000000000000129be161280000000000000066cfd351f7ffffffffffffffa46ee90b7 <|
  consChunk 288 0x8000000000000000f27c46c87ffffffffffffffeb47af17a7ffffffffffffffe3683b097 <|
  consChunk 288 0x7fffffffffffffff7433e08a80000000000000008352d7787fffffffffffffff41cf546d <|
  consChunk 288 0x800000000000000042a84d057fffffffffffffffb9489bf6800000000000000085d0a159 <|
  consChunk 288 0x7fffffffffffffffc9cefca87fffffffffffffffcbd3e343800000000000000041cc31da <|
  consChunk 288 0x7ffffffffffffffff0291e2980000000000000003d1e60198000000000000000001e3368 <|
  consChunk 288 0x7ffffffffffffffff7f5392f8000000000000000246656297fffffffffffffffe0303823 <|
  consChunk 288 0x7fffffffffffffffe4cb31007ffffffffffffffff7810c887fffffffffffffffd93de1dd <|
  consChunk 288 0x80000000000000009a4be16f80000000000000008b7471107fffffffffffffffff272253 <|
  consChunk 288 0x800000000000000059247fdb80000000000000006ccec70c80000000000000008e44e82c <|
  consChunk 288 0x800000000000000006eede38800000000000000039749d7d80000000000000004bde529e <|
  consChunk 288 0x800000000000000016ce124980000000000000002398bab580000000000000002f36ea73 <|
  consChunk 288 0x8000000000000000004ad0b880000000000000001047cea2800000000000000008aa7d8b <|
  consChunk 288 0x8000000000000000047f1994800000000000000001e995e680000000000000000c1448d1 <|
  consChunk 288 0x800000000000000005cb3e018000000000000000006454c980000000000000000606d06b <|
  consChunk 288 0x80000000000000000189a5be800000000000000002752861800000000000000001701e31 <|
  consChunk 288 0x8000000000000000aa648951800000000000000001004b3c800000000000000001096edc <|
  0x8000000000000143eb1f903780000000000003ef30fb22ff8000000000000001a78bfbbf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1401` pass. -/
theorem node1401_first : firstCheck 1401 node1401 = true := by
  cega

/-- The fields `13` to `24` of the node `1401` pass. -/
theorem node1401_second : fieldsCheck 13 12 1401 node1401 = true := by
  cega

/-- The stored value of the node `1402`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1402 : ℕ :=
  consChunk 288 0x8000000000000001251d36c580000000000000065450a3787ffffffffffffffa5ce81123 <|
  consChunk 288 0x8000000000000000eeb892a87ffffffffffffffeb993fc197ffffffffffffffe3d807c0d <|
  consChunk 288 0x7fffffffffffffff7669799780000000000000008151c5dd7fffffffffffffff44c75c21 <|
  consChunk 288 0x8000000000000000419c08ad7fffffffffffffffba6d845f800000000000000083b5408f <|
  consChunk 288 0x7fffffffffffffffcaaeaaca7fffffffffffffffcc99da0f800000000000000040bd0b4d <|
  consChunk 288 0x7ffffffffffffffff07276ee80000000000000003c2c101780000000000000000025429e <|
  consChunk 288 0x7ffffffffffffffff80d2f89800000000000000023cfb9ff7fffffffffffffffe0a8ce8d <|
  consChunk 288 0x7fffffffffffffffe53611307ffffffffffffffff79a8cfd7fffffffffffffffd9d80bec <|
  consChunk 288 0x8000000000000000780b300780000000000000006a9538817fffffffffffffffff3013d1 <|
  consChunk 288 0x80000000000000004b69d3f5800000000000000059451b12800000000000000070f34efb <|
  consChunk 288 0x8000000000000000063ec7d9800000000000000033aab1b88000000000000000422b222a <|
  consChunk 288 0x800000000000000015db068a80000000000000002180cb4d80000000000000002b5fa4c8 <|
  consChunk 288 0x80000000000000000020898780000000000000000fd33ac380000000000000000864d458 <|
  consChunk 288 0x800000000000000003cbbe4e8000000000000000022c215f80000000000000000b995816 <|
  consChunk 288 0x8000000000000000058ad04e800000000000000000290bae8000000000000000063f463b <|
  consChunk 288 0x800000000000000001c1d077800000000000000001e24055800000000000000001ab54f0 <|
  consChunk 288 0x8000000000000000a7dbee12800000000000000001254b848000000000000000009f4380 <|
  0x800000000000015323b623f880000000000003e788aa434f8000000000000001a79220f9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1402` pass. -/
theorem node1402_first : firstCheck 1402 node1402 = true := by
  cega

/-- The fields `13` to `24` of the node `1402` pass. -/
theorem node1402_second : fieldsCheck 13 12 1402 node1402 = true := by
  cega

/-- The stored value of the node `1403`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1403 : ℕ :=
  consChunk 288 0x800000000000000120ffe7c080000000000000063c77c9737ffffffffffffffa722022a7 <|
  consChunk 288 0x8000000000000000eb5d81567ffffffffffffffebe3a19047ffffffffffffffe43fbbc33 <|
  consChunk 288 0x7fffffffffffffff784b6b8780000000000000007f74c11b7fffffffffffffff4763ef33 <|
  consChunk 288 0x800000000000000040b53d987fffffffffffffffbb585e1d800000000000000081e43dd3 <|
  consChunk 288 0x7fffffffffffffffcb63ddea7fffffffffffffffcd5eb07f80000000000000003fdfbfba <|
  consChunk 288 0x7ffffffffffffffff09d2fb580000000000000003b52d36a8000000000000000001a4dff <|
  consChunk 288 0x7ffffffffffffffff8349e30800000000000000023561f027fffffffffffffffe1212ab1 <|
  consChunk 288 0x7fffffffffffffffe59890c97ffffffffffffffff7c398c37fffffffffffffffda616297 <|
  consChunk 288 0x800000000000000044b7d0d180000000000000003c099ebe7fffffffffffffffff2bc7b3 <|
  consChunk 288 0x80000000000000002eaa61df8000000000000000359eda61800000000000000041d5f9a7 <|
  consChunk 288 0x800000000000000004016fc3800000000000000021cdf6d5800000000000000029f84fb1 <|
  consChunk 288 0x80000000000000000ed575fd80000000000000001651b80480000000000000001c428d88 <|
  consChunk 288 0x800000000000000000052ca380000000000000000ad4a4a4800000000000000005afcf32 <|
  consChunk 288 0x8000000000000000025630af8000000000000000019ace97800000000000000007dfea25 <|
  consChunk 288 0x800000000000000003c8d5dc8000000000000000000411ad80000000000000000469ae82 <|
  consChunk 288 0x8000000000000000015206278000000000000000011017ac8000000000000000013ea7bb <|
  consChunk 288 0x8000000000000000a55d2710800000000000000000d87188800000000000000000436ef4 <|
  0x8000000000000126e0c9759280000000000003e009a179838000000000000001a78d61c6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1403` pass. -/
theorem node1403_first : firstCheck 1403 node1403 = true := by
  cega

/-- The fields `13` to `24` of the node `1403` pass. -/
theorem node1403_second : fieldsCheck 13 12 1403 node1403 = true := by
  cega

/-- The stored value of the node `1404`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1404 : ℕ :=
  consChunk 288 0x80000000000000011d5542bf80000000000000062560a30e7ffffffffffffffa86a80b66 <|
  consChunk 288 0x8000000000000000e85dad787ffffffffffffffec27b7df17ffffffffffffffe4a04a5e7 <|
  consChunk 288 0x7fffffffffffffff79e4f44480000000000000007db798ab7fffffffffffffff49b0e9cf <|
  consChunk 288 0x80000000000000003feed93c7fffffffffffffffbc112bfd80000000000000008053ce8a <|
  consChunk 288 0x7fffffffffffffffcbf468667fffffffffffffffce22219680000000000000003f2d9126 <|
  consChunk 288 0x7ffffffffffffffff0adad0280000000000000003a8f7877800000000000000000001449 <|
  consChunk 288 0x7ffffffffffffffff8691a4a800000000000000022f594e47fffffffffffffffe1990c50 <|
  consChunk 288 0x7fffffffffffffffe5f3a4f47ffffffffffffffff7f9cb207fffffffffffffffdadc0adb <|
  consChunk 288 0x80000000000000002aaf50148000000000000000263b54f47fffffffffffffffff1c3528 <|
  consChunk 288 0x80000000000000001abfb15080000000000000001f56d3a6800000000000000027d6a468 <|
  consChunk 288 0x8000000000000000020ea274800000000000000012c328fc8000000000000000175def08 <|
  consChunk 288 0x80000000000000000796256880000000000000000b52c6c880000000000000000e5c7326 <|
  consChunk 288 0x8000000000000000000eff4a800000000000000005748956800000000000000002ca2514 <|
  consChunk 288 0x80000000000000000153d2ad800000000000000000ae2753800000000000000004017451 <|
  consChunk 288 0x800000000000000001fd00878000000000000000001399298000000000000000020c117c <|
  consChunk 288 0x8000000000000000009793ac800000000000000000ac2abd800000000000000000841dec <|
  consChunk 288 0x8000000000000000a2e80be580000000000000000059388580000000000000000041cbe0 <|
  0x800000000000012d0a1b052380000000000003d8a701691b8000000000000001a782f842

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1404` pass. -/
theorem node1404_first : firstCheck 1404 node1404 = true := by
  cega

/-- The fields `13` to `24` of the node `1404` pass. -/
theorem node1404_second : fieldsCheck 13 12 1404 node1404 = true := by
  cega

/-- The stored value of the node `1405`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1405 : ℕ :=
  consChunk 288 0x800000000000000119f783ed80000000000000060ee3c4fb7ffffffffffffffa9aa4e559 <|
  consChunk 288 0x8000000000000000e59b28577ffffffffffffffec677db6e7ffffffffffffffe4fbd4afd <|
  consChunk 288 0x7fffffffffffffff7b4f13ff80000000000000007c10e64d7fffffffffffffff4bc8d7c2 <|
  consChunk 288 0x80000000000000003f3dadee7fffffffffffffffbca9c3a180000000000000007eedfe3a <|
  consChunk 288 0x7fffffffffffffffcc6d476f7fffffffffffffffcee392d380000000000000003e975978 <|
  consChunk 288 0x7ffffffffffffffff0adbb8e800000000000000039dadfa67fffffffffffffffffdc966f <|
  consChunk 288 0x7ffffffffffffffff8a55748800000000000000022a5425f7fffffffffffffffe20feacf <|
  consChunk 288 0x7fffffffffffffffe649843f7ffffffffffffffff837d6997fffffffffffffffdb4cd3a6 <|
  consChunk 288 0x80000000000000003fb4af6580000000000000003b6ba3e27fffffffffffffffff05b8a0 <|
  consChunk 288 0x80000000000000002058a7e680000000000000002908bd42800000000000000038ada49f <|
  consChunk 288 0x80000000000000000201ec498000000000000000132b92e6800000000000000019ed374c <|
  consChunk 288 0x8000000000000000062949cc800000000000000009a9a7d680000000000000000d3238da <|
  consChunk 288 0x80000000000000000035ec578000000000000000042e32498000000000000000021bc19b <|
  consChunk 288 0x8000000000000000019c7f5280000000000000000029bdf880000000000000000337e8af <|
  consChunk 288 0x800000000000000001a83b2e8000000000000000004af30e8000000000000000011cc316 <|
  consChunk 288 0x8000000000000000002d36808000000000000000010a228d80000000000000000015ad1d <|
  consChunk 288 0x8000000000000000a07c74dd800000000000000000106bd28000000000000000009c9803 <|
  0x8000000000000130f3c5567680000000000003d14c1ba8868000000000000001a77ba9ac

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1405` pass. -/
theorem node1405_first : firstCheck 1405 node1405 = true := by
  cega

/-- The fields `13` to `24` of the node `1405` pass. -/
theorem node1405_second : fieldsCheck 13 12 1405 node1405 = true := by
  cega

/-- The stored value of the node `1406`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1406 : ℕ :=
  consChunk 288 0x800000000000000116b4698b8000000000000005f8ccd62f7ffffffffffffffaae47a193 <|
  consChunk 288 0x8000000000000000e2ee1c997ffffffffffffffeca595a357ffffffffffffffe55531592 <|
  consChunk 288 0x7fffffffffffffff7caaff6680000000000000007a7420dd7fffffffffffffff4dcf1087 <|
  consChunk 288 0x80000000000000003e92ee267fffffffffffffffbd39d5b680000000000000007d958ee9 <|
  consChunk 288 0x7fffffffffffffffccdfbf5b7fffffffffffffffcfa2395980000000000000003e08e933 <|
  consChunk 288 0x7ffffffffffffffff0aa60f38000000000000000392b8f807fffffffffffffffffb7c0af <|
  consChunk 288 0x7ffffffffffffffff8e255f3800000000000000022595d457fffffffffffffffe285154f <|
  consChunk 288 0x7fffffffffffffffe69d29677ffffffffffffffff876b45d7fffffffffffffffdbba24e2 <|
  consChunk 288 0x800000000000000072f2f17180000000000000006a9a59e47ffffffffffffffffeee1aa6 <|
  consChunk 288 0x80000000000000003b2e375b80000000000000004b10fc74800000000000000066ee7ad3 <|
  consChunk 288 0x800000000000000003e7b843800000000000000022f26ae080000000000000002fd27cc2 <|
  consChunk 288 0x80000000000000000bd01091800000000000000012ce4003800000000000000019d1e32e <|
  consChunk 288 0x8000000000000000005a265b8000000000000000081c8b6380000000000000000439ceff <|
  consChunk 288 0x800000000000000002f830238000000000000000007b20ed80000000000000000633c884 <|
  consChunk 288 0x80000000000000000316899a8000000000000000007cf3218000000000000000026447ee <|
  consChunk 288 0x8000000000000000006b8a8b800000000000000001dea45d8000000000000000004e7c9e <|
  consChunk 288 0x80000000000000009e1a3afd80000000000000000039eeea8000000000000000010a5f73 <|
  0x8000000000000132167cfd9d80000000000003c9f1658f708000000000000001a77ac28f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1406` pass. -/
theorem node1406_first : firstCheck 1406 node1406 = true := by
  cega

/-- The fields `13` to `24` of the node `1406` pass. -/
theorem node1406_second : fieldsCheck 13 12 1406 node1406 = true := by
  cega

/-- The stored value of the node `1407`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1407 : ℕ :=
  consChunk 288 0x800000000000000113582a4f8000000000000005e2e5b9437ffffffffffffffac1c29692 <|
  consChunk 288 0x8000000000000000e02d7e427ffffffffffffffece4b6d017ffffffffffffffe5af4e906 <|
  consChunk 288 0x7fffffffffffffff7e1adee9800000000000000078d455a67fffffffffffffff4fe800c1 <|
  consChunk 288 0x80000000000000003ddf67d37fffffffffffffffbdd9bfd580000000000000007c2c5c12 <|
  consChunk 288 0x7fffffffffffffffcd5d95237fffffffffffffffd05d48ec80000000000000003d6d7169 <|
  consChunk 288 0x7ffffffffffffffff0b1019f80000000000000003877c5787fffffffffffffffff99ae15 <|
  consChunk 288 0x7ffffffffffffffff918ed6580000000000000002205be8a7fffffffffffffffe2f7daf7 <|
  consChunk 288 0x7fffffffffffffffe6f1ad507ffffffffffffffff8af2efc7fffffffffffffffdc2a99c3 <|
  consChunk 288 0x80000000000000009a9d5b7780000000000000008d4d2de97ffffffffffffffffedb4b52 <|
  consChunk 288 0x800000000000000055687132800000000000000069b02f7280000000000000008ce01921 <|
  consChunk 288 0x80000000000000000631e68c800000000000000035492d918000000000000000473c42b1 <|
  consChunk 288 0x800000000000000013f23aea80000000000000001f4cc253800000000000000029ea74a9 <|
  consChunk 288 0x8000000000000000005e239f80000000000000000e0d3c928000000000000000076a34e8 <|
  consChunk 288 0x8000000000000000044b92b08000000000000000015fb40c80000000000000000a87c585 <|
  consChunk 288 0x8000000000000000051eb4f880000000000000000080d679800000000000000004d77ecd <|
  consChunk 288 0x8000000000000000011fffb28000000000000000027c6045800000000000000000fff48b <|
  consChunk 288 0x80000000000000009bc137ff800000000000000000b38b0680000000000000000131cc9c <|
  0x8000000000000130c85598c380000000000003c295c36ccf8000000000000001a780d4d1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1407` pass. -/
theorem node1407_first : firstCheck 1407 node1407 = true := by
  cega

/-- The fields `13` to `24` of the node `1407` pass. -/
theorem node1407_second : fieldsCheck 13 12 1407 node1407 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
