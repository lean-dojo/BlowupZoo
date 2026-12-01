/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0659
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5368` to `5375` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5368` to `5375`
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

* `node5368` to `node5375`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5368_first`, `_second` to `node5375_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5368`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5368 : ℕ :=
  consChunk 288 0x8000000000000002e07206a5800000000000000b45afafd27fffffffffffffe57b7c3f0a <|
  consChunk 288 0x8000000000000001daaa89cc7ffffffffffffffd21c7e1bd7ffffffffffffffc96c847b6 <|
  consChunk 288 0x7ffffffffffffffef3cdbf1e8000000000000001567f8cec7ffffffffffffffe7860c7d9 <|
  consChunk 288 0x80000000000000008ebaa4dd7fffffffffffffff775cec66800000000000000122b138b7 <|
  consChunk 288 0x7fffffffffffffff923728567fffffffffffffff94f1724b80000000000000008c813ff7 <|
  consChunk 288 0x7fffffffffffffffddd5f37d800000000000000080c8139c80000000000000000107a2c9 <|
  consChunk 288 0x7fffffffffffffffec50213a80000000000000004c0427927fffffffffffffffc230125b <|
  consChunk 288 0x7fffffffffffffffc9d4caf17ffffffffffffffff0b20fd97fffffffffffffffae695fef <|
  consChunk 288 0x80000000000560ab94ea4d908000000000d781a28215c1d87ffffffffffffffffc3a31f8 <|
  consChunk 288 0x80000000000004cdc7b2951f80000000000025b3f2cd9eef8000000000002d4901e3ce13 <|
  consChunk 288 0x80000000000010f526c08ed780000000000000d59cf43856800000000000070a7952f332 <|
  consChunk 288 0x80000000000000ee4625ac568000000000000041090387b180000000000003b600d56223 <|
  consChunk 288 0x800000000000000ceed6a9338000000000000007d5ce9e8480000000000000045a3c3db8 <|
  consChunk 288 0x80000000000000057891bc7980000000000000022a574a42800000000000002d78fdc852 <|
  consChunk 288 0x8000000000000005f9433638800000000000001e9b3ff6158000000000000000f1d855d2 <|
  consChunk 288 0x800000000000000445f6846b8000000000000002f1e1dacc800000000000000b6dcd62ac <|
  consChunk 288 0x800000000000000165fecd5b80000000000000025de3b4d5800000000000000de6cd75c1 <|
  0x800000000000a1f40640bc76800000000000384fa1dc0dec80000000000000002b615320

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5368` pass. -/
theorem node5368_first : firstCheck 5368 node5368 = true := by
  cega

/-- The fields `13` to `24` of the node `5368` pass. -/
theorem node5368_second : fieldsCheck 13 12 5368 node5368 = true := by
  cega

/-- The stored value of the node `5369`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5369 : ℕ :=
  consChunk 288 0x8000000000000002d704a46d800000000000000b1978478a7fffffffffffffe5d62bbd2c <|
  consChunk 288 0x8000000000000001d46a4d6d7ffffffffffffffd2bb3b0657ffffffffffffffca316a97a <|
  consChunk 288 0x7ffffffffffffffef715629e800000000000000151d32ca27ffffffffffffffe7d6da162 <|
  consChunk 288 0x80000000000000008cf0f2107fffffffffffffff78da508580000000000000011f0f0b4d <|
  consChunk 288 0x7fffffffffffffff9371f3197fffffffffffffff9696638480000000000000008ae5a3bf <|
  consChunk 288 0x7fffffffffffffffde056cad80000000000000007f1291f2800000000000000000d2d0df <|
  consChunk 288 0x7fffffffffffffffecc664a680000000000000004b2a57cc7fffffffffffffffc326a4b4 <|
  consChunk 288 0x7fffffffffffffffca94e2f27ffffffffffffffff11c5f187fffffffffffffffaf7b7482 <|
  consChunk 288 0x8000000000055621ad1497188000000000d628ef1b3a91157ffffffffffffffffc226d07 <|
  consChunk 288 0x80000000000004cbd70ec427800000000000254a386aa5e28000000000002d289c9dfe8f <|
  consChunk 288 0x80000000000010dee610142180000000000000d0ae5f822780000000000006f105b9a251 <|
  consChunk 288 0x80000000000000eaa61c92188000000000000040d8b99a8e80000000000003a98c75b8c6 <|
  consChunk 288 0x800000000000000cae1e4b3e80000000000000079b179caf80000000000000044d6dedb2 <|
  consChunk 288 0x80000000000000054b2f5fd8800000000000000227702d6d800000000000002c8341cd7f <|
  consChunk 288 0x8000000000000005c8590bd7800000000000001e3b8fc9858000000000000000e73552d8 <|
  consChunk 288 0x8000000000000004428914478000000000000002d9aed8c3800000000000000b5ba761f5 <|
  consChunk 288 0x80000000000000016088b6ca80000000000000025d1038f5800000000000000db058f5ef <|
  0x800000000000a1a910e38c7480000000000038161a61849580000000000000002b366d48

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5369` pass. -/
theorem node5369_first : firstCheck 5369 node5369 = true := by
  cega

/-- The fields `13` to `24` of the node `5369` pass. -/
theorem node5369_second : fieldsCheck 13 12 5369 node5369 = true := by
  cega

/-- The stored value of the node `5370`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5370 : ℕ :=
  consChunk 288 0x8000000000000002cd6b9147800000000000000aedac9c4c7fffffffffffffe62fe84ea4 <|
  consChunk 288 0x8000000000000001ce0472707ffffffffffffffd35bab1137ffffffffffffffcaf796413 <|
  consChunk 288 0x7ffffffffffffffefa84bb7e80000000000000014d254a777ffffffffffffffe829e1536 <|
  consChunk 288 0x80000000000000008b16a3df7fffffffffffffff7a77b45280000000000000011b4d14f1 <|
  consChunk 288 0x7fffffffffffffff94c36f9b7fffffffffffffff98332ca58000000000000000893073f3 <|
  consChunk 288 0x7fffffffffffffffde4913ca80000000000000007d54e874800000000000000000abcc04 <|
  consChunk 288 0x7fffffffffffffffed2f58fe80000000000000004a4137887fffffffffffffffc417f881 <|
  consChunk 288 0x7fffffffffffffffcb566e7e7ffffffffffffffff1798d357fffffffffffffffb0936478 <|
  consChunk 288 0x8000000000054bb67246f9e38000000000d4d26e9c2c14c47ffffffffffffffffc147090 <|
  consChunk 288 0x80000000000004c999ec13be80000000000024e298947dc98000000000002d0707afb393 <|
  consChunk 288 0x80000000000010c89fcd15bc80000000000000cbe5ecd57d80000000000006d834a33acd <|
  consChunk 288 0x80000000000000e723db597d8000000000000040a0ff8423800000000000039d6e5cab0a <|
  consChunk 288 0x800000000000000c6e9bc1d3800000000000000761b2ec0f8000000000000004402b10b5 <|
  consChunk 288 0x80000000000000051e9cfa2580000000000000022537d0f8800000000000002b9656906a <|
  consChunk 288 0x80000000000000059925538c800000000000001ddd5158038000000000000000dd6c1ab9 <|
  consChunk 288 0x80000000000000043efed9ab8000000000000002c1c861cd800000000000000b4aa90c50 <|
  consChunk 288 0x80000000000000015b28fbf980000000000000025c11d016800000000000000d7ae2ced1 <|
  0x800000000000a15e26097de180000000000037dcc53a248b80000000000000002b0bce8a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5370` pass. -/
theorem node5370_first : firstCheck 5370 node5370 = true := by
  cega

/-- The fields `13` to `24` of the node `5370` pass. -/
theorem node5370_second : fieldsCheck 13 12 5370 node5370 = true := by
  cega

/-- The stored value of the node `5371`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5371 : ℕ :=
  consChunk 288 0x8000000000000002c373c861800000000000000ac2152cdc7fffffffffffffe688e6be21 <|
  consChunk 288 0x8000000000000001c750895e7ffffffffffffffd4007db247ffffffffffffffcbc1f205a <|
  consChunk 288 0x7ffffffffffffffefe3d3a0480000000000000014868f6937ffffffffffffffe881606e9 <|
  consChunk 288 0x8000000000000000891cf45f7fffffffffffffff7c4cee9f8000000000000001174dab4b <|
  consChunk 288 0x7fffffffffffffff963d055e7fffffffffffffff99c7209c8000000000000000874d3dd0 <|
  consChunk 288 0x7fffffffffffffffdeadf35b80000000000000007b85774a8000000000000000009a5b15 <|
  consChunk 288 0x7fffffffffffffffed84207b8000000000000000493cd63d7fffffffffffffffc50372a6 <|
  consChunk 288 0x7fffffffffffffffcc1c87737ffffffffffffffff1c2a5fe7fffffffffffffffb1b7b924 <|
  consChunk 288 0x8000000000054171356ee95b8000000000d37def7bd2b5737ffffffffffffffffc160160 <|
  consChunk 288 0x80000000000004c6e69136c0800000000000247e52afa1ad8000000000002ce37494b937 <|
  consChunk 288 0x80000000000010b22727ee4880000000000000c76b66c78c80000000000006c0856a3d21 <|
  consChunk 288 0x80000000000000e3d8bd6f0c80000000000000405b98a9868000000000000391ede72920 <|
  consChunk 288 0x800000000000000c30056f7e80000000000000072a6170d280000000000000043183825c <|
  consChunk 288 0x8000000000000004f47e897180000000000000022342ec1f800000000000002aba4c7e5e <|
  consChunk 288 0x80000000000000056d60d2cf800000000000001d803310518000000000000000d3e8ac59 <|
  consChunk 288 0x800000000000000439bb36f78000000000000002ab2577e5800000000000000b3b4f1f22 <|
  consChunk 288 0x800000000000000155df3a17800000000000000259ea9c64800000000000000d476f4f8b <|
  0x800000000000a11359df9f6780000000000037a3aee13a5080000000000000002ae16c75

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5371` pass. -/
theorem node5371_first : firstCheck 5371 node5371 = true := by
  cega

/-- The fields `13` to `24` of the node `5371` pass. -/
theorem node5371_second : fieldsCheck 13 12 5371 node5371 = true := by
  cega

/-- The stored value of the node `5372`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5372 : ℕ :=
  consChunk 288 0x8000000000000002b9082756800000000000000a9698dfe27fffffffffffffe6e13f544d <|
  consChunk 288 0x8000000000000001c03dd1ce7ffffffffffffffd4aad1cfe7ffffffffffffffcc91ba715 <|
  consChunk 288 0x7fffffffffffffff024c7dad80000000000000014398a6dd7ffffffffffffffe8de453ab <|
  consChunk 288 0x800000000000000086fdeeee7fffffffffffffff7e63a96d8000000000000001130485f0 <|
  consChunk 288 0x7fffffffffffffff97e5caed7fffffffffffffff9b52158e8000000000000000853391c5 <|
  consChunk 288 0x7fffffffffffffffdf394f51800000000000000079a041ec800000000000000000a18395 <|
  consChunk 288 0x7fffffffffffffffedc211e38000000000000000481849707fffffffffffffffc5e8ea51 <|
  consChunk 288 0x7fffffffffffffffcce88a7d7ffffffffffffffff1f4eb397fffffffffffffffb2eb2a21 <|
  consChunk 288 0x800000000005375628c7d9ee8000000000d22b5104374b567ffffffffffffffffc296b6d <|
  consChunk 288 0x80000000000004c3ba421787800000000000241e3c28a9f88000000000002cbd9733c65c <|
  consChunk 288 0x800000000000109b61a4d08a80000000000000c3616e4b8c80000000000006aa542a687c <|
  consChunk 288 0x80000000000000e0d77337b780000000000000400a98b88980000000000003873e438117 <|
  consChunk 288 0x800000000000000bf23747cb8000000000000006f7e900868000000000000004221fb822 <|
  consChunk 288 0x8000000000000004cec56a7b8000000000000002215c0ea08000000000000029f5d66762 <|
  consChunk 288 0x800000000000000546f4dab4800000000000001d24087b2c8000000000000000cae4cfe3 <|
  consChunk 288 0x800000000000000431be53a0800000000000000296efdc9e800000000000000b2ded7be2 <|
  consChunk 288 0x800000000000000150ab103c80000000000000025604d8d6800000000000000d16e7d64d <|
  0x800000000000a0c8d7f07edf800000000000376af29e409280000000000000002ab732cf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5372` pass. -/
theorem node5372_first : firstCheck 5372 node5372 = true := by
  cega

/-- The fields `13` to `24` of the node `5372` pass. -/
theorem node5372_second : fieldsCheck 13 12 5372 node5372 = true := by
  cega

/-- The stored value of the node `5373`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5373 : ℕ :=
  consChunk 288 0x8000000000000002ae357535800000000000000a6b414e947fffffffffffffe738e9fc3d <|
  consChunk 288 0x8000000000000001b8d66cf17ffffffffffffffd559ff96f7ffffffffffffffcd6642a20 <|
  consChunk 288 0x7fffffffffffffff06a9b6cb80000000000000013eb73f2e7ffffffffffffffe93fff9b8 <|
  consChunk 288 0x800000000000000084bd93c27fffffffffffffff80b5839e80000000000000010e791afa <|
  consChunk 288 0x7fffffffffffffff99b9271c7fffffffffffffff9cd47249800000000000000082e8a5b5 <|
  consChunk 288 0x7fffffffffffffffdfe79de9800000000000000077a7b131800000000000000000bef2a5 <|
  consChunk 288 0x7fffffffffffffffedeb3e7a800000000000000046d6a0937fffffffffffffffc6c8b3de <|
  consChunk 288 0x7fffffffffffffffcdb9d4a77ffffffffffffffff2125f1a7fffffffffffffffb42c18ae <|
  consChunk 288 0x8000000000052d656d340bc48000000000d0da89137c7b907ffffffffffffffffc4d0ebe <|
  consChunk 288 0x80000000000004c036665f8080000000000023c28e7e2e518000000000002c95abe1097f <|
  consChunk 288 0x80000000000010844c83cd5f80000000000000bfdde332588000000000000695c5095a56 <|
  consChunk 288 0x80000000000000de28d3fb4b800000000000003fb8a0c869800000000000037d743a2a36 <|
  consChunk 288 0x800000000000000bb5233fd48000000000000006cf190ba980000000000000041469cefb <|
  consChunk 288 0x8000000000000004af1c585680000000000000021fcf88fb80000000000000294d4612fa <|
  consChunk 288 0x800000000000000527bd59e0800000000000001cc8b41e298000000000000000c3d04ccd <|
  consChunk 288 0x8000000000000004270f194e80000000000000028610a336800000000000000b22d4646a <|
  consChunk 288 0x80000000000000014b8c1f5780000000000000025075d825800000000000000ce9b8a515 <|
  0x800000000000a07ea8f1f4be800000000000373295c8010680000000000000002a8d1d9e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5373` pass. -/
theorem node5373_first : firstCheck 5373 node5373 = true := by
  cega

/-- The fields `13` to `24` of the node `5373` pass. -/
theorem node5373_second : fieldsCheck 13 12 5373 node5373 = true := by
  cega

/-- The stored value of the node `5374`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5374 : ℕ :=
  consChunk 288 0x8000000000000002a3270bda800000000000000a403787d97fffffffffffffe78fc16bfe <|
  consChunk 288 0x8000000000000001b13cb9457ffffffffffffffd60bc51537ffffffffffffffce3d232a8 <|
  consChunk 288 0x7fffffffffffffff0b37e790800000000000000139cf44ad7ffffffffffffffe9a4a6f62 <|
  consChunk 288 0x80000000000000008268d20a7fffffffffffffff832daec8800000000000000109c4b165 <|
  consChunk 288 0x7fffffffffffffff9ba7fc2c7fffffffffffffff9e4f1c2b8000000000000000807e0014 <|
  consChunk 288 0x7fffffffffffffffe0ad6a23800000000000000075a3f1b0800000000000000000eb8f22 <|
  consChunk 288 0x7fffffffffffffffee05f117800000000000000045821d397fffffffffffffffc7a39079 <|
  consChunk 288 0x7fffffffffffffffce8df0207ffffffffffffffff22146847fffffffffffffffb574fc42 <|
  consChunk 288 0x800000000005239af88410e78000000000cf8ba4eb226f207ffffffffffffffffc7bc668 <|
  consChunk 288 0x80000000000004bc8d672d86800000000000236ace1eea8f8000000000002c6c5550e017 <|
  consChunk 288 0x800000000000106cfc271bbe80000000000000bcde7c2aff8000000000000682b3b7f498 <|
  consChunk 288 0x80000000000000dbc7961525800000000000003f726636b380000000000003747c87f79c <|
  consChunk 288 0x800000000000000b78c2c7198000000000000006b3f6040480000000000000040b0c0b9b <|
  consChunk 288 0x800000000000000495f594a480000000000000021f2e49f48000000000000028c0528b1b <|
  consChunk 288 0x8000000000000005107feb26800000000000001c6e17049c8000000000000000c0636674 <|
  consChunk 288 0x80000000000000041a95aa3a800000000000000278a366f1800000000000000b1a207f09 <|
  consChunk 288 0x800000000000000146820a23800000000000000249e0db0b800000000000000cbf8d41b0 <|
  0x800000000000a0349cd31af080000000000036fa7a185c0280000000000000002a63407a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5374` pass. -/
theorem node5374_first : firstCheck 5374 node5374 = true := by
  cega

/-- The fields `13` to `24` of the node `5374` pass. -/
theorem node5374_second : fieldsCheck 13 12 5374 node5374 = true := by
  cega

/-- The stored value of the node `5375`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5375 : ℕ :=
  consChunk 288 0x8000000000000002981cf43b800000000000000a15ba17a67fffffffffffffe7e58c8ba0 <|
  consChunk 288 0x8000000000000001a9a37ca47ffffffffffffffd6bccab1a7ffffffffffffffcf12c7cab <|
  consChunk 288 0x7fffffffffffffff0fcc77e3800000000000000134f06ea97ffffffffffffffea096973e <|
  consChunk 288 0x8000000000000000801298267fffffffffffffff85ada4488000000000000001050ca1ed <|
  consChunk 288 0x7fffffffffffffff9d9c13e07fffffffffffffff9fc349f080000000000000007e0d7f4b <|
  consChunk 288 0x7fffffffffffffffe179e8ba800000000000000073a115f18000000000000000011d1181 <|
  consChunk 288 0x7fffffffffffffffee1b458f80000000000000004429e0757fffffffffffffffc87a867d <|
  consChunk 288 0x7fffffffffffffffcf6125317ffffffffffffffff22ac18b7fffffffffffffffb6bda5bb <|
  consChunk 288 0x80000000000519ef68fc3caa8000000000ce3ec503b3b2867ffffffffffffffffcae1093 <|
  consChunk 288 0x80000000000004b8ed54e3a88000000000002315db5902a28000000000002c426ae3dc49 <|
  consChunk 288 0x80000000000010559662fd1180000000000000ba41d9daea8000000000000670b29d1862 <|
  consChunk 288 0x80000000000000d99dfcefcd800000000000003f3e6d6d51800000000000036c198ee405 <|
  consChunk 288 0x800000000000000b3d18ec8e8000000000000006a62e4d08800000000000000406ebf278 <|
  consChunk 288 0x800000000000000481ef3cdb80000000000000021fb99b0a800000000000002848467d88 <|
  consChunk 288 0x8000000000000004ffdcb3af800000000000001c141a8c5c8000000000000000c1144c21 <|
  consChunk 288 0x80000000000000040d8ab58f80000000000000026dbb21c4800000000000000b135a29fb <|
  consChunk 288 0x8000000000000001418c7516800000000000000243138b0a800000000000000c975f5b1b <|
  0x8000000000009feaa735e7c280000000000036c297cd421a80000000000000002a39a088

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5375` pass. -/
theorem node5375_first : firstCheck 5375 node5375 = true := by
  cega

/-- The fields `13` to `24` of the node `5375` pass. -/
theorem node5375_second : fieldsCheck 13 12 5375 node5375 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
