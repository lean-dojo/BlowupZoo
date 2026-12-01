/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0004
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `128` to `135` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `128` to `135`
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

* `node0128` to `node0135`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0128_first`, `_second` to `node0135_first`, `_second`: the two tests of a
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

/-- The stored value of the node `128`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0128 : ℕ :=
  consChunk 288 0x800000000000002428bef207800000000000002a595a6cdd7fffffffffffffd6cfbb73af <|
  consChunk 288 0x800000000000000e152fc88b7fffffffffffffeb6916edd57fffffffffffffe42523929f <|
  consChunk 288 0x7ffffffffffffffe05fae51980000000000000017912f3907ffffffffffffff8473a8821 <|
  consChunk 288 0x7ffffffffffffffd2d06ced280000000000000056b654bbd7ffffffffffffffd9a2ddd8b <|
  consChunk 288 0x80000000000000077df1e0b480000000000000074789eca07ffffffffffffff7b9c36589 <|
  consChunk 288 0x800000000000000642619fdd7ffffffffffffffa3e24a36b800000000000000474a7637a <|
  consChunk 288 0x7ffffffffffffffb592ca7eb7ffffffffffffff8be3506457ffffffffffffffc6c969858 <|
  consChunk 288 0x7fffffffffffffff4607a0bc7ffffffffffffff9c901ff14800000000000000224d14df7 <|
  consChunk 288 0x8000000001cd5fc8edb2cf688000000001b5d2abd69013f78000000000000004ccf4c2aa <|
  consChunk 288 0x80000000006f29e4f802cc618000000000c96d9bb42f30d2800000000156a74c63a9157d <|
  consChunk 288 0x80000000000255cd05a44ed98000000000181655ab6f05358000000000380ef98939f4b5 <|
  consChunk 288 0x80000000001988fb67951bca80000000001466266d8994958000000000105693e13641e8 <|
  consChunk 288 0x80000000001a2bc12f96c62e800000000024ebc18a118a61800000000007da238f428daf <|
  consChunk 288 0x80000000001675cf8fdc4d08800000000005933ad84cb2be80000000001e7a4779aaa543 <|
  consChunk 288 0x80000000001759ea1bd0007780000000000541d6026143d980000000000e0713c68c1baa <|
  consChunk 288 0x80000000000a5f627bb0a6b78000000000095b32d70cf4bb800000000005c195f7ae1cbb <|
  consChunk 288 0x80000000000000000fec37e480000000000610c38e1632e2800000000007ed75db85605c <|
  0x8000000000003261a8fc22b38000000000003300b5f86773800000000000000001297d67

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `128` pass. -/
theorem node0128_first : firstCheck 128 node0128 = true := by
  cega

/-- The fields `13` to `24` of the node `128` pass. -/
theorem node0128_second : fieldsCheck 13 12 128 node0128 = true := by
  cega

/-- The stored value of the node `129`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0129 : ℕ :=
  consChunk 288 0x80000000000000246ad41e8f800000000000002ac01ee0de7fffffffffffffd660a91496 <|
  consChunk 288 0x800000000000000debd69d187fffffffffffffeb737806b97fffffffffffffe40bb058b1 <|
  consChunk 288 0x7ffffffffffffffe5591136b80000000000000015eda7d5f7ffffffffffffff8859ba064 <|
  consChunk 288 0x7ffffffffffffffd039a80d18000000000000005af7a6fdf7ffffffffffffffd4859fea4 <|
  consChunk 288 0x80000000000000079816e06980000000000000072e5661d47ffffffffffffff7851d3f8c <|
  consChunk 288 0x80000000000000065241ae4a7ffffffffffffffa4c34192080000000000000049a4b6454 <|
  consChunk 288 0x7ffffffffffffffb55fd81fd7ffffffffffffff8d33d3e0f7ffffffffffffffc4a226722 <|
  consChunk 288 0x7fffffffffffffff0fb4f6ed7ffffffffffffff9dc6549af8000000000000001f3d7be0a <|
  consChunk 288 0x8000000001d18179c710b5a58000000001bab11b0eb893338000000000000004ab06e5e0 <|
  consChunk 288 0x80000000006dafa1edeaadc88000000000c8d1e0598f65f880000000015817d01f5d4ef6 <|
  consChunk 288 0x800000000002519251bd99188000000000174cff4f6643c0800000000036949acb3a8c7c <|
  consChunk 288 0x80000000001a7409c40c7eb5800000000015346ec83b3b8f8000000000107c8015723f83 <|
  consChunk 288 0x800000000019fc9ad1007ae9800000000025aa339d312eb0800000000008176c755ad762 <|
  consChunk 288 0x8000000000161c7c51bffd21800000000005d7d99b535a1e80000000001e930391785f92 <|
  consChunk 288 0x8000000000168f05979c8ccc800000000005898fc148856e80000000000ded1c6e92f3bc <|
  consChunk 288 0x800000000009f7b444601923800000000009158542f363d3800000000005bcd5f8403423 <|
  consChunk 288 0x8000000000000000101a4a6f800000000005abdbcd5c04ad80000000000839d4b8a63069 <|
  0x80000000000032af445ecfda800000000000334f25706c788000000000000000012bafd3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `129` pass. -/
theorem node0129_first : firstCheck 129 node0129 = true := by
  cega

/-- The fields `13` to `24` of the node `129` pass. -/
theorem node0129_second : fieldsCheck 13 12 129 node0129 = true := by
  cega

/-- The stored value of the node `130`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0130 : ℕ :=
  consChunk 288 0x8000000000000024ac751932800000000000002b26f1a6737fffffffffffffd5f13b397f <|
  consChunk 288 0x800000000000000dc13cafb07fffffffffffffeb7f0614a87fffffffffffffe3f322b6df <|
  consChunk 288 0x7ffffffffffffffea5b236e6800000000000000144534bd87ffffffffffffff8c504187a <|
  consChunk 288 0x7ffffffffffffffcdaf743a38000000000000005f2b05a9b7ffffffffffffffcf6af6496 <|
  consChunk 288 0x8000000000000007afea28038000000000000007148f7c237ffffffffffffff752443ce6 <|
  consChunk 288 0x80000000000000065f9421c17ffffffffffffffa5c28333e8000000000000004bed597a0 <|
  consChunk 288 0x7ffffffffffffffb54e2a1ae7ffffffffffffff8eb52adb67ffffffffffffffc27f52100 <|
  consChunk 288 0x7ffffffffffffffed882568d7ffffffffffffff9f24c74448000000000000001c1028404 <|
  consChunk 288 0x8000000001d5a3ac9224ff288000000001bf96de6cf5ecb4800000000000000486f4f4cb <|
  consChunk 288 0x80000000006c2ea508b414728000000000c82afd8f6496648000000001597f0b71f7ef08 <|
  consChunk 288 0x8000000000024eb3d5c5e6df8000000000168b7403906df28000000000351b5a90b9d6d5 <|
  consChunk 288 0x80000000001b5d1ac0a10cc9800000000016093e2d5db2ef800000000010ad59a0414184 <|
  consChunk 288 0x800000000019d066fa6bea998000000000265c4731ebe85c80000000000853719a3a5170 <|
  consChunk 288 0x800000000015bc26fb5af1298000000000061b24922d9d6180000000001e9d4023d22fea <|
  consChunk 288 0x800000000015bcfa6ff24bc8800000000005d29acaef5e0c80000000000dcab6160e9761 <|
  consChunk 288 0x8000000000098d109374e59e800000000008d87d4800c65b800000000005b4e8b992883f <|
  consChunk 288 0x80000000000000001048502c80000000000548d09b0277988000000000089136a16019ae <|
  0x80000000000032fefa18c60c800000000000339facbab41e8000000000000000012de13d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `130` pass. -/
theorem node0130_first : firstCheck 130 node0130 = true := by
  cega

/-- The fields `13` to `24` of the node `130` pass. -/
theorem node0130_second : fieldsCheck 13 12 130 node0130 = true := by
  cega

/-- The stored value of the node `131`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0131 : ℕ :=
  consChunk 288 0x8000000000000024ed9a0ecb800000000000002b8dcb1f527fffffffffffffd581789747 <|
  consChunk 288 0x800000000000000d9560f07d7fffffffffffffeb8bc590817fffffffffffffe3db814d63 <|
  consChunk 288 0x7ffffffffffffffef6557cc28000000000000001297f4c357ffffffffffffff9057099df <|
  consChunk 288 0x7ffffffffffffffcb326ef0e800000000000000634f90c8a7ffffffffffffffca53b1a22 <|
  consChunk 288 0x8000000000000007c561b1898000000000000006fa3917577ffffffffffffff721464d0b <|
  consChunk 288 0x80000000000000066a5418657ffffffffffffffa6e012ca38000000000000004e23df779 <|
  consChunk 288 0x7ffffffffffffffb55d9cd4b7ffffffffffffff9066ef5df7ffffffffffffffc06150c20 <|
  consChunk 288 0x7ffffffffffffffea089e4b97ffffffffffffffa0aaaead580000000000000018c63b1ff <|
  consChunk 288 0x8000000001d9c4ac40a218be8000000001c48273abd83576800000000000000460d382a4 <|
  consChunk 288 0x80000000006aa68e615f63828000000000c778149d50094680000000015adb889a8ac75a <|
  consChunk 288 0x8000000000024d3164a8d514800000000015d1bfb7321018800000000033a32fb14ddc6b <|
  consChunk 288 0x80000000001c439a3d281750800000000016e414533ddf92800000000010e8f3628b7b82 <|
  consChunk 288 0x800000000019a73067becd9d8000000000270185101b920b8000000000088df6612720aa <|
  consChunk 288 0x80000000001555424729096a8000000000065ce8a956e27980000000001e9908807262b7 <|
  consChunk 288 0x800000000014e507c1111b928000000000061cdccdcae65e80000000000da03456de0790 <|
  consChunk 288 0x800000000009203544158105800000000008a4d7b8ce755a800000000005aa0d34138f93 <|
  consChunk 288 0x8000000000000000107647b6800000000004e84c8a9a8c98800000000008f389110076c0 <|
  0x800000000000335073fedce080000000000033f1f5a23d708000000000000000013011a0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `131` pass. -/
theorem node0131_first : firstCheck 131 node0131 = true := by
  cega

/-- The fields `13` to `24` of the node `131` pass. -/
theorem node0131_second : fieldsCheck 13 12 131 node0131 = true := by
  cega

/-- The stored value of the node `132`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0132 : ℕ :=
  consChunk 288 0x80000000000000252e143385800000000000002bf47a936d7fffffffffffffd5118f9712 <|
  consChunk 288 0x800000000000000d6828210a7fffffffffffffeb99d8314c7fffffffffffffe3c4f3f1ee <|
  consChunk 288 0x7fffffffffffffff4785a80080000000000000010e58c6647ffffffffffffff946f3c6eb <|
  consChunk 288 0x7ffffffffffffffc8c2b418a800000000000000676539d707ffffffffffffffc53f98ee9 <|
  consChunk 288 0x8000000000000007d87d9d178000000000000006df58fb847ffffffffffffff6f2262a7c <|
  consChunk 288 0x800000000000000672838e6d7ffffffffffffffa81b7f9758000000000000005047f4146 <|
  consChunk 288 0x7ffffffffffffffb58de2ad47ffffffffffffff92483c97a7ffffffffffffffbe48a9ebc <|
  consChunk 288 0x7ffffffffffffffe67ea56537ffffffffffffffa2570dce080000000000000015613ae6c <|
  consChunk 288 0x8000000001dde13f3900a2258000000001c970e09ed13871800000000000000438b9ea09 <|
  consChunk 288 0x80000000006916fd166c63628000000000c6b7ce9b87e1d480000000015c2abd77ad85d8 <|
  consChunk 288 0x8000000000024d243e6efca98000000000152080f7a1f4878000000000322c70d7abcf8e <|
  consChunk 288 0x80000000001d2791509793a6800000000017c536334bc6c08000000000112fe573ddba2e <|
  consChunk 288 0x80000000001980fdfbefab808000000000279a04f8d29c98800000000008c6f5166db2f9 <|
  consChunk 288 0x800000000014e8714a1f35318000000000069cff374d60ba80000000001e86d3622a8502 <|
  consChunk 288 0x8000000000140892e9036558800000000006683acf51b0e380000000000d6e145f20a8f4 <|
  consChunk 288 0x800000000008b1e56f48d8188000000000087b434a0b4a6c8000000000059c890652ef36 <|
  consChunk 288 0x800000000000000010a42fa78000000000048af28559b657800000000009609ce7671137 <|
  0x80000000000033a2e7c76362800000000000344533caa1d08000000000000000013240f7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `132` pass. -/
theorem node0132_first : firstCheck 132 node0132 = true := by
  cega

/-- The fields `13` to `24` of the node `132` pass. -/
theorem node0132_second : fieldsCheck 13 12 132 node0132 = true := by
  cega

/-- The stored value of the node `133`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0133 : ℕ :=
  consChunk 288 0x80000000000000256d96b1a6800000000000002c5aaf65477fffffffffffffd4a1cd8a3e <|
  consChunk 288 0x800000000000000d39636f997fffffffffffffeba975c9547fffffffffffffe3afbbd741 <|
  consChunk 288 0x7fffffffffffffff995bcd1e8000000000000000f2d4625e7ffffffffffffff989b07f39 <|
  consChunk 288 0x7ffffffffffffffc6600231a8000000000000006b6c89e437ffffffffffffffc02db28d2 <|
  consChunk 288 0x8000000000000007e9458edb8000000000000006c3f6bea47ffffffffffffff6c4de6af4 <|
  consChunk 288 0x800000000000000678297fc17ffffffffffffffa973fe00080000000000000052595f339 <|
  consChunk 288 0x7ffffffffffffffb5de91d1b7ffffffffffffff9457cc3727ffffffffffffffbc3605241 <|
  consChunk 288 0x7ffffffffffffffe2ec630c67ffffffffffffffa428c297a80000000000000011e3003d3 <|
  consChunk 288 0x8000000001e1f548ee94585f8000000001ce5e492ccbd4f980000000000000040ec1860d <|
  consChunk 288 0x8000000000677fb9d20c43668000000000c5e8ad3419fd3e80000000015d698ebf559544 <|
  consChunk 288 0x8000000000024ebaf55338b480000000001478d9f8e6740a800000000030b7deabcddfd2 <|
  consChunk 288 0x80000000001e097b943375a2800000000018ad7eb23164cb8000000000118367499826f1 <|
  consChunk 288 0x8000000000195dd337f55b7e8000000000282642eaca4937800000000008fe8f1b1aa573 <|
  consChunk 288 0x80000000001476775d6c44b3800000000006db48c484013f80000000001e6760b3d4f2fc <|
  consChunk 288 0x8000000000132912b31873bf800000000006b4991b227c5680000000000d34eb32a49e8a <|
  consChunk 288 0x80000000000842e1c21909a88000000000085c5aeaad227e8000000000058ca363a216a3 <|
  consChunk 288 0x800000000000000010d2069a8000000000043158fede5ed9800000000009d826a5b56030 <|
  0x80000000000033f530c7496c800000000000349846816eb0800000000000000001346f3c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `133` pass. -/
theorem node0133_first : firstCheck 133 node0133 = true := by
  cega

/-- The fields `13` to `24` of the node `133` pass. -/
theorem node0133_second : fieldsCheck 13 12 133 node0133 = true := by
  cega

/-- The stored value of the node `134`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0134 : ℕ :=
  consChunk 288 0x8000000000000025abc65240800000000000002cc009673c7fffffffffffffd4328ef773 <|
  consChunk 288 0x800000000000000d08db80597fffffffffffffebbae027be7fffffffffffffe39c260293 <|
  consChunk 288 0x7fffffffffffffffebf6cee18000000000000000d6e4745c7ffffffffffffff9cdd07498 <|
  consChunk 288 0x7ffffffffffffffc409f2bc78000000000000006f66465137ffffffffffffffbb1cb89ee <|
  consChunk 288 0x8000000000000007f7c489168000000000000006a81b40e47ffffffffffffff6996646a4 <|
  consChunk 288 0x80000000000000067b4f26ce7ffffffffffffffaae8931218000000000000005457efe27 <|
  consChunk 288 0x7ffffffffffffffb64f34e657ffffffffffffff969424b1d7ffffffffffffffba2a1fe4d <|
  consChunk 288 0x7ffffffffffffffdf542594e7ffffffffffffffa61e989028000000000000000e4d946b8 <|
  consChunk 288 0x8000000001e5fc9bcb93d0e78000000001d346b5e618da9d8000000000000003e304b87c <|
  consChunk 288 0x800000000065e0d4d0663a688000000000c50961531dcd4680000000015e94f0c49e2468 <|
  consChunk 288 0x800000000002522ffb703a69800000000013dc401f341a1080000000002f46926aaf0c2a <|
  consChunk 288 0x80000000001eea02250cc2358000000000199e0ab370ecbb800000000011e501e89a551a <|
  consChunk 288 0x8000000000193db11153c937800000000028a6e03e5fb33780000000000934f483385961 <|
  consChunk 288 0x8000000000140022c5f8308780000000000717a6ff2bd73e80000000001e3b8ad67edaff <|
  consChunk 288 0x80000000001247f97741d2db80000000000701db5108527180000000000cf5522bc187f1 <|
  consChunk 288 0x800000000007d3e1f54919a080000000000848a272589ba18000000000057aa1178ad70a <|
  consChunk 288 0x800000000000000010ffcb29800000000003dc06b7f5d80580000000000a59c115fedc78 <|
  0x80000000000034462781133080000000000034ea045408b9800000000000000001369c6b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `134` pass. -/
theorem node0134_first : firstCheck 134 node0134 = true := by
  cega

/-- The fields `13` to `24` of the node `134` pass. -/
theorem node0134_second : fieldsCheck 13 12 134 node0134 = true := by
  cega

/-- The stored value of the node `135`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0135 : ℕ :=
  consChunk 288 0x8000000000000025e84c826d800000000000002d242ccfc87fffffffffffffd3c42c5fec <|
  consChunk 288 0x800000000000000cd65d84207fffffffffffffebce549a077fffffffffffffe38a7af82d <|
  consChunk 288 0x80000000000000003f7172958000000000000000ba7cd9c27ffffffffffffffa13791827 <|
  consChunk 288 0x7ffffffffffffffc1c03aa10800000000000000735307f0a7ffffffffffffffb60b9f848 <|
  consChunk 288 0x80000000000000080404286b80000000000000068bcfdede7ffffffffffffff66fb70d0d <|
  consChunk 288 0x80000000000000067bfcf1d07ffffffffffffffac7848a2380000000000000056436751e <|
  consChunk 288 0x7ffffffffffffffb6df5aea77ffffffffffffff98fbce82a7ffffffffffffffb825bddd0 <|
  consChunk 288 0x7ffffffffffffffdbb843e697ffffffffffffffa8375b52e8000000000000000aa30833e <|
  consChunk 288 0x8000000001e9f3d775cfd2d88000000001d826e8fa3a503a8000000000000003b59df0e4 <|
  consChunk 288 0x8000000000643ab5e1c2b43c8000000000c4191b45d1de8480000000015faa8b82ec4f06 <|
  consChunk 288 0x80000000000257bd511f52ad8000000000134c37d96ecc5e80000000002dd9d8ed949fe7 <|
  consChunk 288 0x80000000001fc9ad755fd1f080000000001a97d59939e616800000000012562e21e804dd <|
  consChunk 288 0x8000000000192097038d81e58000000000291c6029c38c348000000000096a495fc99d4a <|
  consChunk 288 0x80000000001386374fd9ee9d80000000000751f778bd791380000000001e0417203160dd <|
  consChunk 288 0x80000000001166a38fa722578000000000074fe499a19de680000000000cafd6cfae2ec9 <|
  consChunk 288 0x8000000000076590d113e1ec80000000000840868e4d66e580000000000566c29b23cc86 <|
  consChunk 288 0x8000000000000000112d7bf08000000000038b71b2519fd080000000000ae4f1f3b98c15 <|
  0x8000000000003494df8b0ab3800000000000353980d2e0a380000000000000000138c87d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `135` pass. -/
theorem node0135_first : firstCheck 135 node0135 = true := by
  cega

/-- The fields `13` to `24` of the node `135` pass. -/
theorem node0135_second : fieldsCheck 13 12 135 node0135 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
