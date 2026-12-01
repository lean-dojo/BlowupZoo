/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0056
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `544` to `551` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `544` to `551`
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

* `node0544` to `node0551`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0544_first`, `_second` to `node0551_first`, `_second`: the two tests of a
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

/-- The stored value of the node `544`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0544 : ℕ :=
  consChunk 288 0x80000000000000d49384fd648000000000000015b0380b198000000000000147606665d8 <|
  consChunk 288 0x7ffffffffffffff0ca11afdf8000000000000079a62611067ffffffffffffffe69ee998a <|
  consChunk 288 0x7fffffffffffffe9b6d6c394800000000000002362f4400f7fffffffffffff9c743bb6ed <|
  consChunk 288 0x800000000000001658819dc1800000000000002400b82c677fffffffffffffb915e33d82 <|
  consChunk 288 0x7fffffffffffffd2149c6127800000000000000acdea0ca38000000000000031fec87851 <|
  consChunk 288 0x80000000000000226951b3a37ffffffffffffff5981aacec800000000000000f74d75fff <|
  consChunk 288 0x80000000000000033c9dcea97fffffffffffffd5e26a85b3800000000000000e08be140f <|
  consChunk 288 0x7fffffffffffffdecc6773388000000000000013edfc60057fffffffffffffe244c192ea <|
  consChunk 288 0x8000000000060a3ca2e8cdb180000000042d36c11c0a49ec7ffffffffffffff2535db5dc <|
  consChunk 288 0x800000000093e882996b74d8800000000006681e4226eecd80000000017175c8809762e1 <|
  consChunk 288 0x80000000000aab0b2b438bd48000000000540c3263498221800000000007fc2f39cfa6ef <|
  consChunk 288 0x80000000000d706232e9da8c800000000033f0b9b4ff0188800000000006d72641c3b67c <|
  consChunk 288 0x800000000006553aef56301880000000001753128ae9fcde8000000000089832fff36ddd <|
  consChunk 288 0x8000000000050d5393ea164980000000000f7fa03b8152f78000000000118e6ae5628c01 <|
  consChunk 288 0x8000000000110130b7a7bf7780000000000355b481dd7a268000000000103b3da4e9ba3d <|
  consChunk 288 0x8000000000078bd1944d0db18000000000092f8fa5480ece80000000000a19c6b3799584 <|
  consChunk 288 0x800000000000000382cc79598000000000062ca8ceaa111880000000000e4b2a2470b8ec <|
  0x80000000000114295bd222bf8000000000008ebb75582ede8000000000000000184e196d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `544` pass. -/
theorem node0544_first : firstCheck 544 node0544 = true := by
  cega

/-- The fields `13` to `24` of the node `544` pass. -/
theorem node0544_second : fieldsCheck 13 12 544 node0544 = true := by
  cega

/-- The stored value of the node `545`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0545 : ℕ :=
  consChunk 288 0x80000000000000d6c5b69d8380000000000000175288dc49800000000000014a50e9dd8b <|
  consChunk 288 0x7ffffffffffffff2803eda2b800000000000007af41df32d7ffffffffffffffff549aa84 <|
  consChunk 288 0x7fffffffffffffeb652c4cfb80000000000000238f6fd0e87fffffffffffff9aececd026 <|
  consChunk 288 0x8000000000000017ddbe215f8000000000000022ca1d08f97fffffffffffffb7c9fd5233 <|
  consChunk 288 0x7fffffffffffffd2e93e18b6800000000000000ac579f232800000000000003331a14169 <|
  consChunk 288 0x800000000000002398553a4b7ffffffffffffff44bcce04680000000000000108ad24e99 <|
  consChunk 288 0x800000000000000436fe76657fffffffffffffd6bdae1560800000000000000e2a2ecfc5 <|
  consChunk 288 0x7fffffffffffffdfa355f69f80000000000000147c1835397fffffffffffffe0841731ef <|
  consChunk 288 0x800000000005d6417bad724080000000042c2385ef522d2e7ffffffffffffff318d00825 <|
  consChunk 288 0x800000000094186cef9fe33e800000000006b134ab99164c8000000001712bc2dc377dc8 <|
  consChunk 288 0x80000000000a8a94b94dba85800000000054bca59b750e0180000000000770e39dd2faa0 <|
  consChunk 288 0x80000000000c740be8f9eca5800000000034a1f2981771cc8000000000064a57398d0166 <|
  consChunk 288 0x8000000000063e6203701d93800000000017e04a2223b44080000000000924afde86cfba <|
  consChunk 288 0x80000000000532799e9deb0280000000000feb580ef665fe8000000000107f9590fb1f68 <|
  consChunk 288 0x80000000000ff4e3bcf99ff0800000000003611781b64a5b800000000010cf3f0a04c1a0 <|
  consChunk 288 0x800000000007b7cdb096f540800000000009e342bfabe74280000000000a3116d3f56a8c <|
  consChunk 288 0x8000000000000003938f5139800000000006133960c23da680000000000d73085257d6ee <|
  0x800000000001144292dff0098000000000008ec883efb9948000000000000000188fb82d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `545` pass. -/
theorem node0545_first : firstCheck 545 node0545 = true := by
  cega

/-- The fields `13` to `24` of the node `545` pass. -/
theorem node0545_second : fieldsCheck 13 12 545 node0545 = true := by
  cega

/-- The stored value of the node `546`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0546 : ℕ :=
  consChunk 288 0x80000000000000d8fb584b578000000000000018feed2963800000000000014d438248a4 <|
  consChunk 288 0x7ffffffffffffff4425e8a72800000000000007c3da9ca588000000000000001871defdd <|
  consChunk 288 0x7fffffffffffffed1ea2a73f8000000000000023b8a141c07fffffffffffff996889c573 <|
  consChunk 288 0x8000000000000019682b0009800000000000002185147cc27fffffffffffffb686d12762 <|
  consChunk 288 0x7fffffffffffffd3cd8d0b70800000000000000abb0f611580000000000000345bd71e6e <|
  consChunk 288 0x8000000000000024be192c507ffffffffffffff2fe6d7e4f8000000000000011a68988f8 <|
  consChunk 288 0x800000000000000535f56bdc7fffffffffffffd7ae40e831800000000000000e4b76c3a8 <|
  consChunk 288 0x7fffffffffffffe08d55e4208000000000000014fe585c077fffffffffffffdec6b876d9 <|
  consChunk 288 0x800000000005a771acc78c4c80000000042b0a61dda855be7ffffffffffffff3eb1ced7c <|
  consChunk 288 0x80000000009439ed4105214480000000000705babee8e42d800000000170dbb7eecdfc3b <|
  consChunk 288 0x80000000000a68b05eb6555380000000005560477a8fcbfc800000000006f3980e8a5d8e <|
  consChunk 288 0x80000000000b7f62b711a37c800000000035438f2688e638800000000005cdee82008b2d <|
  consChunk 288 0x8000000000062757d47dfbd3800000000018636a726b9c66800000000009b70dd5a8ef97 <|
  consChunk 288 0x8000000000055d23d686d6d98000000000105a362a60e53480000000000f7272bd398e98 <|
  consChunk 288 0x80000000000ee707e000b13e8000000000036cb1cdc7ac2c8000000000115c256be6e582 <|
  consChunk 288 0x800000000007df9cca2ff4c580000000000a99dcc62656b180000000000a4a768c5fb079 <|
  consChunk 288 0x8000000000000003a4a3520e800000000005fbe1a95d4e0880000000000c9a507e10e21f <|
  0x800000000001145b23e9f9a78000000000008ed4cdf871a3800000000000000018d20683

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `546` pass. -/
theorem node0546_first : firstCheck 546 node0546 = true := by
  cega

/-- The fields `13` to `24` of the node `546` pass. -/
theorem node0546_second : fieldsCheck 13 12 546 node0546 = true := by
  cega

/-- The stored value of the node `547`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0547 : ℕ :=
  consChunk 288 0x80000000000000db33d8ddc7800000000000001ab4ef9a4b800000000000015038b8da14 <|
  consChunk 288 0x7ffffffffffffff610173505800000000000007d830b082280000000000000031fef0614 <|
  consChunk 288 0x7fffffffffffffeee3783fd48000000000000023de5470837fffffffffffff97e7a7d7e3 <|
  consChunk 288 0x800000000000001af7668a06800000000000002031d9f4f07fffffffffffffb54c8bc005 <|
  consChunk 288 0x7fffffffffffffd4c1acb414800000000000000aaea5c86180000000000000357cb58630 <|
  consChunk 288 0x8000000000000025da0629ff7ffffffffffffff1b04f6bc58000000000000012c7d18f03 <|
  consChunk 288 0x80000000000000063906c55b7fffffffffffffd8b40d0327800000000000000e6c9ac2db <|
  consChunk 288 0x7fffffffffffffe18a5ab6938000000000000015741bc7587fffffffffffffdd0d90f129 <|
  consChunk 288 0x8000000000057dd7be2d094c800000000429e97cfd3940bd7ffffffffffffff4ca03dba1 <|
  consChunk 288 0x8000000000944c5a7685685a80000000000765838cf009b580000000017086e8bb0dc344 <|
  consChunk 288 0x80000000000a457a298cadb4800000000055f7438aefbdb28000000000068462e8d24b93 <|
  consChunk 288 0x80000000000a92fe53d4ec12800000000035d4e4f56f68bd8000000000056231a3868c66 <|
  consChunk 288 0x80000000000610213c9082a0800000000018dc12acf0000c80000000000a4f03d7ec8f2d <|
  consChunk 288 0x8000000000058ce786552c1e800000000010cc1587750ce580000000000e680c4fa90a51 <|
  consChunk 288 0x80000000000dd909d49f8ca3800000000003787ff27d719d800000000011e12a42f7907e <|
  consChunk 288 0x800000000008031440a3c5a480000000000b5222e661eaa780000000000a65bf54b1f001 <|
  consChunk 288 0x8000000000000003b60a18a0800000000005e70ec3e8165d80000000000bc25163ce9d62 <|
  0x8000000000011472f6398fee8000000000008ee0389612fb800000000000000019150b33

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `547` pass. -/
theorem node0547_first : firstCheck 547 node0547 = true := by
  cega

/-- The fields `13` to `24` of the node `547` pass. -/
theorem node0547_second : fieldsCheck 13 12 547 node0547 = true := by
  cega

/-- The stored value of the node `548`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0548 : ℕ :=
  consChunk 288 0x80000000000000dd6e705504800000000000001c73e3a3178000000000000153314ca08f <|
  consChunk 288 0x7ffffffffffffff7e8e49e0e800000000000007ec4af57d88000000000000004c070f6bb <|
  consChunk 288 0x7ffffffffffffff0b40b6fde80000000000000240048493c7fffffffffffff966b018f01 <|
  consChunk 288 0x800000000000001c8afd9d39800000000000001ed0c41c2c7fffffffffffffb41b3c86b9 <|
  consChunk 288 0x7fffffffffffffd5c5cc6696800000000000000aa03901f7800000000000003693739369 <|
  consChunk 288 0x8000000000000026eb91b9727ffffffffffffff061bdcdb38000000000000013ee833f2a <|
  consChunk 288 0x80000000000000073fab7e127fffffffffffffd9cee72521800000000000000e8d9fd1a7 <|
  consChunk 288 0x7fffffffffffffe29a50dcca8000000000000015dcbee8e97fffffffffffffdb599508f6 <|
  consChunk 288 0x8000000000055987bcff8ecc800000000428c090ff5feb397ffffffffffffff5b54001d5 <|
  consChunk 288 0x8000000000944f8f4e33b7d2800000000007d069ae813ae08000000001702d9ed93bdce2 <|
  consChunk 288 0x80000000000a21045a637c0a800000000056817a07bca001800000000006236b200a5082 <|
  consChunk 288 0x800000000009af84e5ac688a800000000036558718c9ff06800000000005074c4d0b466d <|
  consChunk 288 0x800000000005f8c2e56272aa80000000001949d62b51b68180000000000aec3daa7506d7 <|
  consChunk 288 0x800000000005c156d0b025f080000000001140ce0dc2032180000000000d615679717070 <|
  consChunk 288 0x80000000000ccc613b0afe3a800000000003847e51a11ae18000000000125d9e3590dc3d <|
  consChunk 288 0x800000000008221225c919c480000000000c0ad4ccc6771e80000000000a82c42b48babc <|
  consChunk 288 0x8000000000000003c7c54af5800000000005d523cfe8330f80000000000aec5439a61f9e <|
  0x800000000001148a1005627b8000000000008eeaca4e361380000000000000001958c752

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `548` pass. -/
theorem node0548_first : firstCheck 548 node0548 = true := by
  cega

/-- The fields `13` to `24` of the node `548` pass. -/
theorem node0548_second : fieldsCheck 13 12 548 node0548 = true := by
  cega

/-- The stored value of the node `549`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0549 : ℕ :=
  consChunk 288 0x80000000000000dfaa49574f800000000000001e3b112cfb80000000000001562e09e307 <|
  consChunk 288 0x7ffffffffffffff9cc35f4ab8000000000000080030ff88280000000000000066963b4f3 <|
  consChunk 288 0x7ffffffffffffff290c2ebff80000000000000241e37d3197fffffffffffff94f35ccb6a <|
  consChunk 288 0x800000000000001e227594d4800000000000001d6234ef407fffffffffffffb2f2e9a14d <|
  consChunk 288 0x7fffffffffffffd6da1b8bb9800000000000000a8fc453d580000000000000379f41c687 <|
  consChunk 288 0x8000000000000027f2368ddc7fffffffffffffef13033da980000000000000151a77d64c <|
  consChunk 288 0x80000000000000084954de1d7fffffffffffffdafe96b877800000000000000eae89d0c3 <|
  consChunk 288 0x7fffffffffffffe3bd1a15958000000000000016379f9b487fffffffffffffd9abbc331f <|
  consChunk 288 0x8000000000053a976f9cb99280000000042790f82c3c62f67ffffffffffffff6ac856946 <|
  consChunk 288 0x80000000009443f1c6e8380a8000000000084658b420d5de80000000016fcf206ab3f446 <|
  consChunk 288 0x800000000009fb56fbd9ecba800000000056fe7b0fe0821f800000000005d0e17258fbc1 <|
  consChunk 288 0x800000000008d5a743648bb8800000000036c54a1c58b5eb800000000004bd5666ea2112 <|
  consChunk 288 0x800000000005e14171b9f317800000000019ac3a74cf1ca680000000000b8e5a5f519d6d <|
  consChunk 288 0x800000000005fa023a1051e4800000000011b834f14cda1380000000000c5f3151e554da <|
  consChunk 288 0x80000000000bc28c9b73c39d80000000000390a91d376445800000000012d0ebec7a5e49 <|
  consChunk 288 0x8000000000083c7d27a1a6e580000000000cc2ada02eba3f80000000000aa151943de131 <|
  consChunk 288 0x8000000000000003d9d6988d800000000005c67934dc7a3880000000000a199aecd01d7e <|
  0x80000000000114a09687406d8000000000008ef4ab2e133e8000000000000000199d35e7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `549` pass. -/
theorem node0549_first : firstCheck 549 node0549 = true := by
  cega

/-- The fields `13` to `24` of the node `549` pass. -/
theorem node0549_second : fieldsCheck 13 12 549 node0549 = true := by
  cega

/-- The stored value of the node `550`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0550 : ℕ :=
  consChunk 288 0x80000000000000e1e6adadb3800000000000002009e2fc1680000000000001592f9e81ca <|
  consChunk 288 0x7ffffffffffffffbb98e9b8f80000000000000813e8e5cfe80000000000000081b6bdc03 <|
  consChunk 288 0x7ffffffffffffff479f3cd2f800000000000002437e4279e7fffffffffffff93816e63c5 <|
  consChunk 288 0x800000000000001fbd576989800000000000001be6880aff7fffffffffffffb1d3a67482 <|
  consChunk 288 0x7fffffffffffffd7febc938c800000000000000a7d41ab7780000000000000389f5959a7 <|
  consChunk 288 0x8000000000000028ed6bb6227fffffffffffffedc47199b180000000000000164b842684 <|
  consChunk 288 0x800000000000000955709ed57fffffffffffffdc42dea8c2800000000000000ecf5a6192 <|
  consChunk 288 0x7fffffffffffffe4f289bd3e80000000000000168421b9007fffffffffffffd804facbfc <|
  consChunk 288 0x80000000000521169ec547f68000000004265d60d83ba41d7ffffffffffffff7af7d8ddd <|
  consChunk 288 0x8000000000942a5c4e54b5f5800000000008c7527753bde880000000016f69dd9aedfe74 <|
  consChunk 288 0x800000000009d471e2cd92e48000000000576d94eb86baa78000000000058cf6edaa5f4d <|
  consChunk 288 0x80000000000806193c6f52c8800000000037243b8bc6f63f800000000004845c8596ccb9 <|
  consChunk 288 0x800000000005c9a1aee86b7480000000001a02bb48a9fc9480000000000c34ecae5de052 <|
  consChunk 288 0x800000000006367990107105800000000012321c9abc774180000000000b626dca026fd0 <|
  consChunk 288 0x80000000000abd0b2b3200778000000000039cfc5db9835c8000000000133a97ac14fd75 <|
  consChunk 288 0x800000000008524562f5be2080000000000d78663bd4047380000000000ac12db30eab4e <|
  consChunk 288 0x8000000000000003ec3fbaa8800000000005bb5c6b1cb3998000000000094b5ed18c8846 <|
  0x80000000000114b6c44ae4cc8000000000008efe1a5db262800000000000000019e24d8b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `550` pass. -/
theorem node0550_first : firstCheck 550 node0550 = true := by
  cega

/-- The fields `13` to `24` of the node `550` pass. -/
theorem node0550_second : fieldsCheck 13 12 550 node0550 = true := by
  cega

/-- The stored value of the node `551`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0551 : ℕ :=
  consChunk 288 0x80000000000000e4232c2a9e8000000000000021e00dd1a6800000000000015c3674bfa1 <|
  consChunk 288 0x7ffffffffffffffdb0a28e3480000000000000827755b1658000000000000009d6f1263b <|
  consChunk 288 0x7ffffffffffffff66fcac94f80000000000000244d1d2f877fffffffffffff9215c168f6 <|
  consChunk 288 0x80000000000000215b399e8e800000000000001a5e03059e7fffffffffffffb0bda779cd <|
  consChunk 288 0x7fffffffffffffd933b969f0800000000000000a68a93ebc80000000000000399309e1d8 <|
  consChunk 288 0x8000000000000029dc9ca8517fffffffffffffec7668ba8b800000000000001781740d89 <|
  consChunk 288 0x800000000000000a636cefd97fffffffffffffdd9b852c78800000000000000ef010401a <|
  consChunk 288 0x7fffffffffffffe63a61d38d8000000000000016c1b379d17fffffffffffffd6663cd4b6 <|
  consChunk 288 0x8000000000050d0951a1393080000000042529366b168f5d7ffffffffffffff8bdc42d0c <|
  consChunk 288 0x80000000009403edbc542648800000000009536e34f8633f80000000016efbccef93c81d <|
  consChunk 288 0x800000000009ac5093bfaaa3800000000057cdf21d70310180000000000557d3710184eb <|
  consChunk 288 0x8000000000074187e28118f5800000000037728edee933f08000000000045c6816431582 <|
  consChunk 288 0x800000000005b1e8c21dc86980000000001a4cd3df4173c680000000000cdf7d4fe165fc <|
  consChunk 288 0x800000000006764c0051fbb7800000000012ae540f43015580000000000a6bd45ac51477 <|
  consChunk 288 0x800000000009bd5573d1d076800000000003a974020f9f4f8000000000139a3bee03bf60 <|
  consChunk 288 0x8000000000086365f9b91a5280000000000e2ab8ab3f124180000000000ae2189caded13 <|
  consChunk 288 0x8000000000000003ff02747e800000000005b41010ff156480000000000882cf83611b68 <|
  0x80000000000114ccdc882bca8000000000008f07607b7eac80000000000000001a2802a2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `551` pass. -/
theorem node0551_first : firstCheck 551 node0551 = true := by
  cega

/-- The fields `13` to `24` of the node `551` pass. -/
theorem node0551_second : fieldsCheck 13 12 551 node0551 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
