/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0658
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5360` to `5367` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5360` to `5367`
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

* `node5360` to `node5367`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5360_first`, `_second` to `node5367_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5360`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5360 : ℕ :=
  consChunk 288 0x80000000000000033d830dcd800000000000000cd02060287fffffffffffffe26b2c3085 <|
  consChunk 288 0x80000000000000021a3aa2fb7ffffffffffffffcc237f2a47ffffffffffffffc219c744f <|
  consChunk 288 0x7ffffffffffffffecf74630d800000000000000181a38bb47ffffffffffffffe4445e3af <|
  consChunk 288 0x8000000000000000a1af583f7fffffffffffffff64bf720780000000000000014915c61d <|
  consChunk 288 0x7fffffffffffffff836a69207fffffffffffffff86fcb16380000000000000009f464cbd <|
  consChunk 288 0x7fffffffffffffffd9122984800000000000000091cc707c800000000000000000e50458 <|
  consChunk 288 0x7fffffffffffffffea0847b3800000000000000056392edb7fffffffffffffffba0f7be1 <|
  consChunk 288 0x7fffffffffffffffc2a2a2c37fffffffffffffffeed224607fffffffffffffffa3a12638 <|
  consChunk 288 0x800000000005b6cba53ccc9f8000000000e2a66ffaf0fbe27ffffffffffffffffb9ef07d <|
  consChunk 288 0x80000000000004e4812d43b180000000000028e85292570d8000000000002e755492f4ad <|
  consChunk 288 0x80000000000011b471612c3480000000000000f5701ce55b80000000000007c4db1f8547 <|
  consChunk 288 0x800000000000010670b4d4228000000000000042a49dd79e800000000000040ded6cfb06 <|
  consChunk 288 0x800000000000000f39f95a6a8000000000000008ec8c4a1080000000000000049b4ccc78 <|
  consChunk 288 0x80000000000000068f9d12a4800000000000000233b330fb80000000000000335e04e4c9 <|
  consChunk 288 0x8000000000000006feffba4c8000000000000021e3ed536080000000000000011230b85f <|
  consChunk 288 0x80000000000000049f21ff2d800000000000000389ea175f800000000000000bc7be7f2d <|
  consChunk 288 0x800000000000000195054fc9800000000000000287f8e1e5800000000000000f8590b1b8 <|
  0x800000000000a4508b9be9838000000000003a25492a742d80000000000000002cc11ff7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5360` pass. -/
theorem node5360_first : firstCheck 5360 node5360 = true := by
  cega

/-- The fields `13` to `24` of the node `5360` pass. -/
theorem node5360_second : fieldsCheck 13 12 5360 node5360 = true := by
  cega

/-- The stored value of the node `5361`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5361 : ℕ :=
  consChunk 288 0x80000000000000033015ed68800000000000000c9ab266e17fffffffffffffe2d32a28b2 <|
  consChunk 288 0x800000000000000210e7f2537ffffffffffffffccfcefaa87ffffffffffffffc3226bc36 <|
  consChunk 288 0x7ffffffffffffffed50832ef80000000000000017baa70707ffffffffffffffe4bf97189 <|
  consChunk 288 0x80000000000000009ed634107fffffffffffffff67c294088000000000000001435723ca <|
  consChunk 288 0x7fffffffffffffff85c5b3eb7fffffffffffffff88cfb74380000000000000009c546dfa <|
  consChunk 288 0x7fffffffffffffffda00942f80000000000000008f54cbcf800000000000000001194c1c <|
  consChunk 288 0x7fffffffffffffffea2b2f388000000000000000549a43417fffffffffffffffbb1e1288 <|
  consChunk 288 0x7fffffffffffffffc3a73f807fffffffffffffffeee7b7617fffffffffffffffa533c234 <|
  consChunk 288 0x800000000005abcc451ec68b8000000000e138c46beee2697ffffffffffffffffbd5f6f9 <|
  consChunk 288 0x80000000000004e0d007eb1680000000000028817c29af5a8000000000002e4c328ead5c <|
  consChunk 288 0x800000000000119b8e96a92480000000000000f1b3ff926380000000000007adf8345f87 <|
  consChunk 288 0x80000000000001039ded11f4800000000000004258874f4c80000000000004035e07f1cb <|
  consChunk 288 0x800000000000000eeb0203058000000000000008cc075c128000000000000004913d2e48 <|
  consChunk 288 0x80000000000000066e46568a8000000000000002338302a48000000000000032b2c7c029 <|
  consChunk 288 0x8000000000000006e26c1ba88000000000000021757bc78580000000000000010f8159f3 <|
  consChunk 288 0x80000000000000049081718180000000000000037801c1bf800000000000000bbfe4c1c2 <|
  consChunk 288 0x80000000000000018ecd8443800000000000000280735eb5800000000000000f51eb2696 <|
  0x800000000000a40477c6fbb180000000000039e99d91c9d480000000000000002c9450b5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5361` pass. -/
theorem node5361_first : firstCheck 5361 node5361 = true := by
  cega

/-- The fields `13` to `24` of the node `5361` pass. -/
theorem node5361_second : fieldsCheck 13 12 5361 node5361 = true := by
  cega

/-- The stored value of the node `5362`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5362 : ℕ :=
  consChunk 288 0x800000000000000322cf5749800000000000000c6618c3187fffffffffffffe339c3dac8 <|
  consChunk 288 0x800000000000000207b08d377ffffffffffffffcdd3af8e57ffffffffffffffc4279a86a <|
  consChunk 288 0x7ffffffffffffffeda8dbe85800000000000000175c4ef9a7ffffffffffffffe53977888 <|
  consChunk 288 0x80000000000000009c050b427fffffffffffffff6abf961280000000000000013da77274 <|
  consChunk 288 0x7fffffffffffffff881c05457fffffffffffffff8a9b26b380000000000000009968b791 <|
  consChunk 288 0x7fffffffffffffffdaeeb1f780000000000000008ce498d48000000000000000014e740a <|
  consChunk 288 0x7fffffffffffffffea4c0541800000000000000052fe92fa7fffffffffffffffbc2839ce <|
  consChunk 288 0x7fffffffffffffffc4a8b9817fffffffffffffffeefb2ba27fffffffffffffffa6c1c982 <|
  consChunk 288 0x800000000005a0eca753979f8000000000dfcd68f6f180d37ffffffffffffffffc0d9aa7 <|
  consChunk 288 0x80000000000004dd42d497cf800000000000281d4fa807468000000000002e22dfa6c2bb <|
  consChunk 288 0x8000000000001182a6c3fe6280000000000000ee54f110b0800000000000079814577186 <|
  consChunk 288 0x8000000000000100fdb32a288000000000000042229a965c80000000000003f955c52946 <|
  consChunk 288 0x800000000000000e9d12ee9c8000000000000008b932ba2e80000000000000048cd67d90 <|
  consChunk 288 0x800000000000000651f52e7280000000000000023461ac9080000000000000321b031b0c <|
  consChunk 288 0x8000000000000006cc3349fa800000000000002107e61f27800000000000000110f6bded <|
  consChunk 288 0x800000000000000481a33ef380000000000000036877832d800000000000000bb99dd8ff <|
  consChunk 288 0x800000000000000188af7416800000000000000278eebdd3800000000000000f20188030 <|
  0x800000000000a3b87ac8799280000000000039ae303bafa780000000000000002c67c6b5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5362` pass. -/
theorem node5362_first : firstCheck 5362 node5362 = true := by
  cega

/-- The fields `13` to `24` of the node `5362` pass. -/
theorem node5362_second : fieldsCheck 13 12 5362 node5362 = true := by
  cega

/-- The stored value of the node `5363`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5363 : ℕ :=
  consChunk 288 0x800000000000000315fa7955800000000000000c329d39ff7fffffffffffffe39eb65448 <|
  consChunk 288 0x8000000000000001fed011047ffffffffffffffcea3d1fd57ffffffffffffffc5251c3c3 <|
  consChunk 288 0x7ffffffffffffffedfd328348000000000000001700593f77ffffffffffffffe5aeaf8e3 <|
  consChunk 288 0x80000000000000009951f0b27fffffffffffffff6d92bab480000000000000013832965a <|
  consChunk 288 0x7fffffffffffffff8a5355497fffffffffffffff8c606357800000000000000096a192a6 <|
  consChunk 288 0x7fffffffffffffffdbc8d9e880000000000000008a8a02eb800000000000000001788f3c <|
  consChunk 288 0x7fffffffffffffffea755cae80000000000000005177e6577fffffffffffffffbd2f1bbc <|
  consChunk 288 0x7fffffffffffffffc5a2a3a27fffffffffffffffef17253a7fffffffffffffffa8419c47 <|
  consChunk 288 0x800000000005962263da56458000000000de648f13abad4a7ffffffffffffffffc3d1714 <|
  consChunk 288 0x80000000000004d9ee8d5ce180000000000027ba0363e6698000000000002dfa3c9037eb <|
  consChunk 288 0x8000000000001169edbf619680000000000000eb07e7f42680000000000007826d002aed <|
  consChunk 288 0x80000000000000fe647fc7918000000000000041f9f1777380000000000003ef63c92fc4 <|
  consChunk 288 0x800000000000000e5065768e8000000000000008ab0e6a6180000000000000048afbe930 <|
  consChunk 288 0x800000000000000636d668b480000000000000023595ea2c80000000000000318690b298 <|
  consChunk 288 0x8000000000000006b76b65ac80000000000000209b5de361800000000000000113e3de88 <|
  consChunk 288 0x8000000000000004737b07dc80000000000000035941024c800000000000000bb35b5507 <|
  consChunk 288 0x800000000000000182aaabf1800000000000000271f6b219800000000000000eee966a0c <|
  0x800000000000a36c91db59908000000000003972fec8654580000000000000002c3b82d4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5363` pass. -/
theorem node5363_first : firstCheck 5363 node5363 = true := by
  cega

/-- The fields `13` to `24` of the node `5363` pass. -/
theorem node5363_second : fieldsCheck 13 12 5363 node5363 = true := by
  cega

/-- The stored value of the node `5364`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5364 : ℕ :=
  consChunk 288 0x800000000000000309d30a7f800000000000000c007a373d7fffffffffffffe401cd3ed3 <|
  consChunk 288 0x8000000000000001f675dc297ffffffffffffffcf6a3901a7ffffffffffffffc61795b46 <|
  consChunk 288 0x7ffffffffffffffee4b0e76680000000000000016a7b22c77ffffffffffffffe61c9cf05 <|
  consChunk 288 0x800000000000000096ce55277fffffffffffffff701fab348000000000000001331b7c6c <|
  consChunk 288 0x7fffffffffffffff8c56fb0d7fffffffffffffff8e2085c8800000000000000094173662 <|
  consChunk 288 0x7fffffffffffffffdc7f7117800000000000000088504a168000000000000000018e3a0f <|
  consChunk 288 0x7fffffffffffffffeaaf8ac68000000000000000501464fa7fffffffffffffffbe33a019 <|
  consChunk 288 0x7fffffffffffffffc6916dac7fffffffffffffffef440ffc7fffffffffffffffa9ab9370 <|
  consChunk 288 0x8000000000058b64406a490e8000000000dcfe6444fb2c537ffffffffffffffffc5d7afb <|
  consChunk 288 0x80000000000004d6dfc4b02e8000000000002755f740c06e8000000000002dd3099635b3 <|
  consChunk 288 0x8000000000001151929a084e80000000000000e783f036f6800000000000076c4c319999 <|
  consChunk 288 0x80000000000000fba7c5c2558000000000000041d2233f1f80000000000003e51c955eac <|
  consChunk 288 0x800000000000000e055746598000000000000008971f4340800000000000000487aaa194 <|
  consChunk 288 0x80000000000000061946653d800000000000000235fbbc018000000000000030e51f18c6 <|
  consChunk 288 0x80000000000000069edff65780000000000000203052a02c800000000000000114bba551 <|
  consChunk 288 0x8000000000000004668e59e48000000000000003489f6fb7800000000000000bab498a3d <|
  consChunk 288 0x80000000000000017cbebaae80000000000000026bc7a032800000000000000ebc3f1421 <|
  0x800000000000a320ca5bf79280000000000039381171368680000000000000002c0f7dcf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5364` pass. -/
theorem node5364_first : firstCheck 5364 node5364 = true := by
  cega

/-- The fields `13` to `24` of the node `5364` pass. -/
theorem node5364_second : fieldsCheck 13 12 5364 node5364 = true := by
  cega

/-- The stored value of the node `5365`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5365 : ℕ :=
  consChunk 288 0x8000000000000002fe78720e800000000000000bcfcd8a5d7fffffffffffffe462ef20ef <|
  consChunk 288 0x8000000000000001eebade4c7ffffffffffffffd02541eaa7ffffffffffffffc6fd423d6 <|
  consChunk 288 0x7ffffffffffffffee9123fc68000000000000001652d64737ffffffffffffffe681dc0fb <|
  consChunk 288 0x800000000000000094834a397fffffffffffffff7257850380000000000000012e749c1c <|
  consChunk 288 0x7fffffffffffffff8e1c16ec7fffffffffffffff8fdc2745800000000000000091d679be <|
  consChunk 288 0x7fffffffffffffffdd0a3d328000000000000000863d56e88000000000000000018a9817 <|
  consChunk 288 0x7fffffffffffffffeafee3b180000000000000004edb8f1e7fffffffffffffffbf363fa5 <|
  consChunk 288 0x7fffffffffffffffc7732a167fffffffffffffffef8656f47fffffffffffffffaafba611 <|
  consChunk 288 0x80000000000580ac2443839b8000000000db9b07666a0ed87ffffffffffffffffc6b21b5 <|
  consChunk 288 0x80000000000004d42239782180000000000026f01799dd278000000000002dadcb1ea0e3 <|
  consChunk 288 0x8000000000001139b68acdd280000000000000e399682e6480000000000007553877188a <|
  consChunk 288 0x80000000000000f8aaaf0fdb8000000000000041a37e913880000000000003da37d8593c <|
  consChunk 288 0x800000000000000dbc502b6a80000000000000087666e1288000000000000004804b61f8 <|
  consChunk 288 0x8000000000000005f71bf7ce800000000000000234b99f5180000000000000302ba30afd <|
  consChunk 288 0x80000000000000067f194313800000000000001fc7513eea800000000000000111048f84 <|
  consChunk 288 0x80000000000000045b35e1cb800000000000000335b2dbe7800000000000000ba01124b2 <|
  consChunk 288 0x800000000000000176eb314780000000000000026681ef67800000000000000e88893e9c <|
  0x800000000000a2d53e041ad880000000000038fd7800484f80000000000000002be3aa8d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5365` pass. -/
theorem node5365_first : firstCheck 5365 node5365 = true := by
  cega

/-- The fields `13` to `24` of the node `5365` pass. -/
theorem node5365_second : fieldsCheck 13 12 5365 node5365 = true := by
  cega

/-- The stored value of the node `5366`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5366 : ℕ :=
  consChunk 288 0x8000000000000002f3e73578800000000000000ba09180997fffffffffffffe4c223a610 <|
  consChunk 288 0x8000000000000001e79c617b7ffffffffffffffd0d51d9737ffffffffffffffc7d653d1d <|
  consChunk 288 0x7ffffffffffffffeecf98e328000000000000001601b7a377ffffffffffffffe6de921c5 <|
  consChunk 288 0x8000000000000000926f9fe67fffffffffffffff743bec0080000000000000012a3c1f46 <|
  consChunk 288 0x7fffffffffffffff8fa3d19e7fffffffffffffff9193497080000000000000008fde2aea <|
  consChunk 288 0x7fffffffffffffffdd6a14b4800000000000000084507d978000000000000000016e517f <|
  consChunk 288 0x7fffffffffffffffeb62d9ec80000000000000004dccb0767fffffffffffffffc036efc8 <|
  consChunk 288 0x7fffffffffffffffc847f6dd7fffffffffffffffefdd7ecf7fffffffffffffffac324171 <|
  consChunk 288 0x80000000000575f843ad12128000000000da3a8133d271ba7ffffffffffffffffc667198 <|
  consChunk 288 0x80000000000004d1be1fdb8c8000000000002688132e55408000000000002d8aa908623f <|
  consChunk 288 0x8000000000001122663c78c880000000000000df3d926492800000000000073d0ed01f75 <|
  consChunk 288 0x80000000000000f565ac433280000000000000416ece7ba880000000000003cea18ba422 <|
  consChunk 288 0x800000000000000d75972a7b800000000000000848252a04800000000000000474ecad31 <|
  consChunk 288 0x8000000000000005d0178a16800000000000000231cc4436800000000000002f577f803a <|
  consChunk 288 0x80000000000000065779cacb800000000000001f60c8a1968000000000000001089cef57 <|
  consChunk 288 0x800000000000000451d68ed1800000000000000320875e69800000000000000b916c13ca <|
  consChunk 288 0x8000000000000001712fa2d180000000000000026256c2ce800000000000000e5378a01b <|
  0x800000000000a28a0dbbff3080000000000038c3468fd56280000000000000002bb7f8a8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5366` pass. -/
theorem node5366_first : firstCheck 5366 node5366 = true := by
  cega

/-- The fields `13` to `24` of the node `5366` pass. -/
theorem node5366_second : fieldsCheck 13 12 5366 node5366 = true := by
  cega

/-- The stored value of the node `5367`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5367 : ℕ :=
  consChunk 288 0x8000000000000002e9fa030a800000000000000b729dc3147fffffffffffffe51f92a6da <|
  consChunk 288 0x8000000000000001e0fcdc077ffffffffffffffd17bc2afc7ffffffffffffffc8a4e5838 <|
  consChunk 288 0x7ffffffffffffffef07f8b9380000000000000015b3c17927ffffffffffffffe734618e9 <|
  consChunk 288 0x800000000000000090883ee87fffffffffffffff75de81ec8000000000000001265c787e <|
  consChunk 288 0x7fffffffffffffff90fafb527fffffffffffffff93455ede80000000000000008e1f76c1 <|
  consChunk 288 0x7fffffffffffffffdda894c980000000000000008282b0aa8000000000000000013f5c86 <|
  consChunk 288 0x7fffffffffffffffebd62e0e80000000000000004cdf1d6b7fffffffffffffffc1352aca <|
  consChunk 288 0x7fffffffffffffffc911f3f97ffffffffffffffff04451bc7fffffffffffffffad5427bf <|
  consChunk 288 0x8000000000056b4b4ae685eb8000000000d8dcc19eb286427ffffffffffffffffc53b8a2 <|
  consChunk 288 0x80000000000004cfab9e9266800000000000261e5a3b42c68000000000002d695367165b <|
  consChunk 288 0x800000000000110b96ac285d80000000000000da86810e2b8000000000000724001324c9 <|
  consChunk 288 0x80000000000000f1e5e376c980000000000000413a0651f280000000000003c278dc3d0a <|
  consChunk 288 0x800000000000000d312fdff6800000000000000810b714c38000000000000004679058db <|
  consChunk 288 0x8000000000000005a55edfc680000000000000022dfe968f800000000000002e6dfdca5c <|
  consChunk 288 0x800000000000000629e0557b800000000000001efcd6fd5a8000000000000000fd6cc3e9 <|
  consChunk 288 0x80000000000000044ac8b229800000000000000309b2b0f1800000000000000b802fb04c <|
  consChunk 288 0x80000000000000016b8ba47180000000000000025f7a9388800000000000000e1d64ada9 <|
  0x800000000000a23f03a5de5580000000000038895a19b0d580000000000000002b8c822c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5367` pass. -/
theorem node5367_first : firstCheck 5367 node5367 = true := by
  cega

/-- The fields `13` to `24` of the node `5367` pass. -/
theorem node5367_second : fieldsCheck 13 12 5367 node5367 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
