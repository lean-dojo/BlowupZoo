/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0666
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5424` to `5431` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5424` to `5431`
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

* `node5424` to `node5431`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5424_first`, `_second` to `node5431_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5424`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5424 : ℕ :=
  consChunk 288 0x8000000000000001498aca6d8000000000000004b5c2e4497ffffffffffffff39debf90a <|
  consChunk 288 0x8000000000000000cca031cb7ffffffffffffffebee62cd97ffffffffffffffe8ae23e00 <|
  consChunk 288 0x7fffffffffffffff8c63f0948000000000000000987e66ff7fffffffffffffff561dbd2d <|
  consChunk 288 0x80000000000000003e2042c57fffffffffffffffc4a5ff5580000000000000007f12aa5b <|
  consChunk 288 0x7fffffffffffffffd01c733b7fffffffffffffffd1eb61f880000000000000003d887faa <|
  consChunk 288 0x7ffffffffffffffff0b876b6800000000000000037eb042980000000000000000056412e <|
  consChunk 288 0x7ffffffffffffffff77fb02380000000000000002140fb187fffffffffffffffe5932069 <|
  consChunk 288 0x7fffffffffffffffe8a67e8e7ffffffffffffffff9ccf4257fffffffffffffffdc877a94 <|
  consChunk 288 0x80000000000392d2ee6c1db08000000000981a5422b56ac77ffffffffffffffffe14c524 <|
  consChunk 288 0x800000000000042b9731a35980000000000015ef6ae79a5e8000000000002508af8c6d7a <|
  consChunk 288 0x8000000000000c8075a4f50e800000000000004b50fb5f10800000000000039f5bd44bd2 <|
  consChunk 288 0x8000000000000079d1c7a19a800000000000003935d6b1d9800000000000020805a81aad <|
  consChunk 288 0x800000000000000432c44bb2800000000000000383ca400e80000000000000034f179c34 <|
  consChunk 288 0x8000000000000001635d44388000000000000001cf57d61c80000000000000127ebdce2e <|
  consChunk 288 0x800000000000000188e4ac17800000000000000fe7ec70e0800000000000000040e49c8b <|
  consChunk 288 0x8000000000000002c6b1babb8000000000000000b948ca498000000000000008cf29d1b2 <|
  consChunk 288 0x80000000000000009971464e8000000000000001a33a10df80000000000000069da8eacb <|
  0x8000000000009270c03ebe5f8000000000002d302fc77b3880000000000000002321415d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5424` pass. -/
theorem node5424_first : firstCheck 5424 node5424 = true := by
  cega

/-- The fields `13` to `24` of the node `5424` pass. -/
theorem node5424_second : fieldsCheck 13 12 5424 node5424 = true := by
  cega

/-- The stored value of the node `5425`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5425 : ℕ :=
  consChunk 288 0x800000000000000144e81e488000000000000004a36c7dad7ffffffffffffff3c8d87173 <|
  consChunk 288 0x8000000000000000c9a2fa9c7ffffffffffffffec3886d687ffffffffffffffe90671260 <|
  consChunk 288 0x7fffffffffffffff8e12eb0d800000000000000096548a5c7fffffffffffffff58945901 <|
  consChunk 288 0x80000000000000003d3a386b7fffffffffffffffc580521780000000000000007d3f5950 <|
  consChunk 288 0x7fffffffffffffffd0cc094b7fffffffffffffffd299a03180000000000000003ca7cf1b <|
  consChunk 288 0x7ffffffffffffffff0edcd8c8000000000000000371b31d680000000000000000053a8ea <|
  consChunk 288 0x7ffffffffffffffff7a08918800000000000000020c7949d7fffffffffffffffe5f7b731 <|
  consChunk 288 0x7fffffffffffffffe8fddc737ffffffffffffffff9e6f49a7fffffffffffffffdd0afdc6 <|
  consChunk 288 0x8000000000038c5c32daf93a8000000000972af539288f817ffffffffffffffffe19fd11 <|
  consChunk 288 0x80000000000004288676bdb180000000000015bb2c1cdd1980000000000024e397f41ebe <|
  consChunk 288 0x8000000000000c6effd62a8d8000000000000049b1869a3e80000000000003947bc8d39a <|
  consChunk 288 0x800000000000007851cc2c88800000000000003913d4da3380000000000002026f1b96a2 <|
  consChunk 288 0x80000000000000041dccf94e800000000000000375f5ea7b80000000000000034af25e37 <|
  consChunk 288 0x8000000000000001585da33a8000000000000001cd0585a8800000000000001228eeff90 <|
  consChunk 288 0x80000000000000017ad3d941800000000000000fbc5d54b480000000000000003dc2598a <|
  consChunk 288 0x8000000000000002c2cb4bad8000000000000000b32e8fc78000000000000008c29c2561 <|
  consChunk 288 0x8000000000000000972a41038000000000000001a138fc4f8000000000000006875fb94d <|
  0x800000000000922d92d043a08000000000002d036581f278800000000000000023002776

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5425` pass. -/
theorem node5425_first : firstCheck 5425 node5425 = true := by
  cega

/-- The fields `13` to `24` of the node `5425` pass. -/
theorem node5425_second : fieldsCheck 13 12 5425 node5425 = true := by
  cega

/-- The stored value of the node `5426`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5426 : ℕ :=
  consChunk 288 0x80000000000000013febc6da800000000000000490f2309e7ffffffffffffff3f3989c06 <|
  consChunk 288 0x8000000000000000c65cc5c27ffffffffffffffec87283187ffffffffffffffe9636ac5c <|
  consChunk 288 0x7fffffffffffffff9001d50a8000000000000000941817357fffffffffffffff5b4c9334 <|
  consChunk 288 0x80000000000000003c38506b7fffffffffffffffc689b05e80000000000000007b34d409 <|
  consChunk 288 0x7fffffffffffffffd19db0d47fffffffffffffffd343841380000000000000003b9f832c <|
  consChunk 288 0x7ffffffffffffffff13e08c18000000000000000363a61e480000000000000000061da48 <|
  consChunk 288 0x7ffffffffffffffff7b2161280000000000000002036e6e27fffffffffffffffe6594c04 <|
  consChunk 288 0x7fffffffffffffffe95a43e37ffffffffffffffff9f1a29e7fffffffffffffffdd9a2796 <|
  consChunk 288 0x80000000000385fecea401808000000000963cd1efad89657ffffffffffffffffe2b6f47 <|
  consChunk 288 0x8000000000000424fb6a87d0800000000000158946442f0f80000000000024bcb0273f7f <|
  consChunk 288 0x8000000000000c5d558d31e28000000000000048452ee425800000000000038a66ab5d32 <|
  consChunk 288 0x8000000000000076f8b174488000000000000038de7f3f0580000000000001fd4b81ae77 <|
  consChunk 288 0x80000000000000040915da5e8000000000000003669ee87280000000000000034443091c <|
  consChunk 288 0x80000000000000014eac2c4c8000000000000001cad5282f8000000000000011de14fcdd <|
  consChunk 288 0x80000000000000016e904f23800000000000000f91312714800000000000000039cbdebf <|
  consChunk 288 0x8000000000000002bcfa5bd88000000000000000adf5daa78000000000000008b7845415 <|
  consChunk 288 0x800000000000000094ec03e080000000000000019df5f92a800000000000000672af6daa <|
  0x80000000000091eaca3263008000000000002cd6f3402a80800000000000000022df115e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5426` pass. -/
theorem node5426_first : firstCheck 5426 node5426 = true := by
  cega

/-- The fields `13` to `24` of the node `5426` pass. -/
theorem node5426_second : fieldsCheck 13 12 5426 node5426 = true := by
  cega

/-- The stored value of the node `5427`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5427 : ℕ :=
  consChunk 288 0x80000000000000013aabfe6e80000000000000047e695b587ffffffffffffff41e192179 <|
  consChunk 288 0x8000000000000000c2df36b37ffffffffffffffecd91e1b47ffffffffffffffe9c3d49fb <|
  consChunk 288 0x7fffffffffffffff9221ce5c800000000000000091ce75257fffffffffffffff5e36c056 <|
  consChunk 288 0x80000000000000003b2134b27fffffffffffffffc7b771c98000000000000000790014b0 <|
  consChunk 288 0x7fffffffffffffffd289ab147fffffffffffffffd3e980dc80000000000000003a7899c8 <|
  consChunk 288 0x7ffffffffffffffff1a346898000000000000000354cc6258000000000000000007d2d7d <|
  consChunk 288 0x7ffffffffffffffff7b7942080000000000000001f9433287fffffffffffffffe6b840b2 <|
  consChunk 288 0x7fffffffffffffffe9ba71a77ffffffffffffffff9f036487fffffffffffffffde322383 <|
  consChunk 288 0x8000000000037fb9b2aa47228000000000954fe9854b4f1f7ffffffffffffffffe467892 <|
  consChunk 288 0x80000000000004211ced4e868000000000001559b9a8edac800000000000249450fc0e0a <|
  consChunk 288 0x8000000000000c4b7c31e72880000000000000471af44b8a800000000000038129b31395 <|
  consChunk 288 0x8000000000000075cb59c10a8000000000000038a22e8e5780000000000001f8a379ec4a <|
  consChunk 288 0x8000000000000003f4a2770780000000000000035ae501e280000000000000033dd86149 <|
  consChunk 288 0x8000000000000001479d6ca48000000000000001c953860b8000000000000011a15b524a <|
  consChunk 288 0x800000000000000165c6dbf3800000000000000f666015ba800000000000000036de921e <|
  consChunk 288 0x8000000000000002b5bc2e878000000000000000aa4ceec68000000000000008ae3d9996 <|
  consChunk 288 0x800000000000000092b66b46800000000000000199ce827b80000000000000065fc46864 <|
  0x80000000000091a82f29e0c18000000000002caab9700769800000000000000022be1718

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5427` pass. -/
theorem node5427_first : firstCheck 5427 node5427 = true := by
  cega

/-- The fields `13` to `24` of the node `5427` pass. -/
theorem node5427_second : fieldsCheck 13 12 5427 node5427 = true := by
  cega

/-- The stored value of the node `5428`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5428 : ℕ :=
  consChunk 288 0x80000000000000013550e91780000000000000046bf9d0d37ffffffffffffff448358cec <|
  consChunk 288 0x8000000000000000bf4a24c87ffffffffffffffed2c4f9e47ffffffffffffffea256f008 <|
  consChunk 288 0x7fffffffffffffff9458285980000000000000008f8185b27fffffffffffffff61369853 <|
  consChunk 288 0x80000000000000003a00c9b97fffffffffffffffc8f67fa6800000000000000076b886be <|
  consChunk 288 0x7fffffffffffffffd38212707fffffffffffffffd48c51fa80000000000000003943488e <|
  consChunk 288 0x7ffffffffffffffff213025f80000000000000003459f0188000000000000000009f31c4 <|
  consChunk 288 0x7ffffffffffffffff7b6b70080000000000000001ee8f2047fffffffffffffffe7153417 <|
  consChunk 288 0x7fffffffffffffffea1c0da77ffffffffffffffff9e8650d7fffffffffffffffdecdd32a <|
  consChunk 288 0x80000000000379895940fe6a800000000094644a61051c687ffffffffffffffffe6667d8 <|
  consChunk 288 0x800000000000041d1a1fd096800000000000152c184ccba7800000000000246b128ff093 <|
  consChunk 288 0x8000000000000c39877949b5800000000000004630cbf7258000000000000378a49eec6e <|
  consChunk 288 0x8000000000000074c54620da80000000000000386acd2a6080000000000001f465aa4bfe <|
  consChunk 288 0x8000000000000003e0680d328000000000000003568fcdd580000000000000033a1b6821 <|
  consChunk 288 0x8000000000000001438c0c608000000000000001c8fd97a1800000000000001172a35e36 <|
  consChunk 288 0x8000000000000001612e38af800000000000000f3bcec06a80000000000000003698bd80 <|
  consChunk 288 0x8000000000000002adf1a0a28000000000000000a83a845b8000000000000008a6d6ab53 <|
  consChunk 288 0x80000000000000009089542f8000000000000001955ea40a80000000000000064e3f1bba <|
  0x8000000000009165a6a883c58000000000002c7ea8d54abb8000000000000000229d43fe

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5428` pass. -/
theorem node5428_first : firstCheck 5428 node5428 = true := by
  cega

/-- The fields `13` to `24` of the node `5428` pass. -/
theorem node5428_second : fieldsCheck 13 12 5428 node5428 = true := by
  cega

/-- The stored value of the node `5429`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5429 : ℕ :=
  consChunk 288 0x8000000000000001300b9d59800000000000000459d4bcf57ffffffffffffff471c0d326 <|
  consChunk 288 0x8000000000000000bbc47f747ffffffffffffffed7e2bb9e7ffffffffffffffea8577aad <|
  consChunk 288 0x7fffffffffffffff968457b580000000000000008d3d6bd97fffffffffffffff6429860e <|
  consChunk 288 0x800000000000000038e588017fffffffffffffffca2f94758000000000000000747acdf2 <|
  consChunk 288 0x7fffffffffffffffd475f26d7fffffffffffffffd52cd3d28000000000000000381360b4 <|
  consChunk 288 0x7ffffffffffffffff2806b3e8000000000000000336b2010800000000000000000c01b06 <|
  consChunk 288 0x7ffffffffffffffff7b665c280000000000000001e40b7807fffffffffffffffe770e045 <|
  consChunk 288 0x7fffffffffffffffea7c316e7ffffffffffffffff9e11ddf7fffffffffffffffdf66f2f0 <|
  consChunk 288 0x800000000003736884d74dae8000000000937a0e259e41a07ffffffffffffffffe8588b1 <|
  consChunk 288 0x80000000000004191979d13880000000000014ff98159a0e8000000000002441a3c38ccf <|
  consChunk 288 0x8000000000000c279432836380000000000000456e941b9e80000000000003708a983644 <|
  consChunk 288 0x8000000000000073d6af59c080000000000000383cd954eb80000000000001f0656c0518 <|
  consChunk 288 0x8000000000000003cc59314b80000000000000035901dc3b80000000000000033957b9b2 <|
  consChunk 288 0x8000000000000001417201798000000000000001c9b6cb1180000000000000114cfc467f <|
  consChunk 288 0x80000000000000015fa4e1df800000000000000f11623351800000000000000038f5020d <|
  consChunk 288 0x8000000000000002a654f3138000000000000000a70769438000000000000008a0b73d23 <|
  consChunk 288 0x80000000000000008e649c2880000000000000019122899880000000000000063d57f112 <|
  0x80000000000091232acc24428000000000002c52bdbe8d498000000000000000227c9a74

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5429` pass. -/
theorem node5429_first : firstCheck 5429 node5429 = true := by
  cega

/-- The fields `13` to `24` of the node `5429` pass. -/
theorem node5429_second : fieldsCheck 13 12 5429 node5429 = true := by
  cega

/-- The stored value of the node `5430`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5430 : ℕ :=
  consChunk 288 0x80000000000000012b0b5cb480000000000000044829a3e57ffffffffffffff49a8f9617 <|
  consChunk 288 0x8000000000000000b873c2797ffffffffffffffedcc39dbd7ffffffffffffffeae145597 <|
  consChunk 288 0x7fffffffffffffff9887163080000000000000008b0dde8a7fffffffffffffff66ee3ddd <|
  consChunk 288 0x800000000000000037dd500a7fffffffffffffffcb4c5431800000000000000072627e6d <|
  consChunk 288 0x7fffffffffffffffd554fe2d7fffffffffffffffd5cbd5eb800000000000000036fbf79f <|
  consChunk 288 0x7ffffffffffffffff2df3115800000000000000032893d1f800000000000000000d875ab <|
  consChunk 288 0x7ffffffffffffffff7bd395680000000000000001da6a9e97fffffffffffffffe7cbf344 <|
  consChunk 288 0x7fffffffffffffffead80b9d7ffffffffffffffff9e105d97fffffffffffffffdff77a11 <|
  consChunk 288 0x8000000000036d516fe4ec498000000000929153826312387ffffffffffffffffe9e6270 <|
  consChunk 288 0x800000000000041536b9c09280000000000014d347fda49c8000000000002418b1d03005 <|
  consChunk 288 0x8000000000000c15c2355f198000000000000044adf41f498000000000000368776eb3d1 <|
  consChunk 288 0x8000000000000072e852347b800000000000003815396c6480000000000001ec662c614a <|
  consChunk 288 0x8000000000000003b87c563980000000000000035d7bb2e1800000000000000339bf079a <|
  consChunk 288 0x80000000000000013f744b068000000000000001caa9f1d4800000000000001127e30eed <|
  consChunk 288 0x80000000000000015e8863fe800000000000000ee721982480000000000000003c2441dd <|
  consChunk 288 0x80000000000000029f3198ed8000000000000000a5aba3d480000000000000089aa0bef2 <|
  consChunk 288 0x80000000000000008c48214d80000000000000018d463c0c80000000000000062c3e37ba <|
  0x80000000000090e0b8b055008000000000002c26f67a9e808000000000000000225c1b4c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5430` pass. -/
theorem node5430_first : firstCheck 5430 node5430 = true := by
  cega

/-- The fields `13` to `24` of the node `5430` pass. -/
theorem node5430_second : fieldsCheck 13 12 5430 node5430 = true := by
  cega

/-- The stored value of the node `5431`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5431 : ℕ :=
  consChunk 288 0x80000000000000012673567f8000000000000004371be39f7ffffffffffffff4c281e711 <|
  consChunk 288 0x8000000000000000b573d7c37ffffffffffffffee14a32107ffffffffffffffeb36dbc4c <|
  consChunk 288 0x7fffffffffffffff9a492598800000000000000088fb9bb57fffffffffffffff696bf2ca <|
  consChunk 288 0x800000000000000036f269ff7fffffffffffffffcc3c20a98000000000000000708424fb <|
  consChunk 288 0x7fffffffffffffffd61316007fffffffffffffffd669f0758000000000000000360b46f7 <|
  consChunk 288 0x7ffffffffffffffff3262cc1800000000000000031bae73d800000000000000000e2c183 <|
  consChunk 288 0x7ffffffffffffffff7d0111880000000000000001d2319047fffffffffffffffe826eaf0 <|
  consChunk 288 0x7fffffffffffffffeb2d7cb67ffffffffffffffff9ed0a137fffffffffffffffe07ae940 <|
  consChunk 288 0x800000000003673f1e61b650800000000091aa3710196fd17ffffffffffffffffeace603 <|
  consChunk 288 0x80000000000004118b0e1d8d80000000000014a6554f1a1c80000000000023f0da3dca37 <|
  consChunk 288 0x8000000000000c042e8c9e278000000000000043cb61cb95800000000000036011013067 <|
  consChunk 288 0x8000000000000071e3d920958000000000000037ef4a7d7b80000000000001e82fc22d2d <|
  consChunk 288 0x8000000000000003a4f7bbf580000000000000035e89387a8000000000000003391850c0 <|
  consChunk 288 0x80000000000000013c00860d8000000000000001caba29878000000000000010fae4f64b <|
  consChunk 288 0x80000000000000015b20eb68800000000000000ebd46e63880000000000000003dcf6c03 <|
  consChunk 288 0x8000000000000002988751708000000000000000a36f594080000000000000089324f079 <|
  consChunk 288 0x80000000000000008a33c247800000000000000189bf461e80000000000000061a738d2e <|
  0x800000000000909e5d5993e58000000000002bfb5a0fc5688000000000000000223bc096

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5431` pass. -/
theorem node5431_first : firstCheck 5431 node5431 = true := by
  cega

/-- The fields `13` to `24` of the node `5431` pass. -/
theorem node5431_second : fieldsCheck 13 12 5431 node5431 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
