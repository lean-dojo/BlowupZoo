/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0980
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7936` to `7943` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7936` to `7943`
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

* `node7936` to `node7943`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7936_first`, `_second` to `node7943_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7936`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7936 : ℕ :=
  consChunk 288 0x7fffffffffffffc82d20c9877fffffffffffffc8cb494f5780000000000000348c77235b <|
  consChunk 288 0x7fffffffffffffd6b18246ea800000000000002d529c398f8000000000000031b17a3594 <|
  consChunk 288 0x800000000000001dd1533ece7ffffffffffffff3b77f5a1a800000000000002256dabf1a <|
  consChunk 288 0x7ffffffffffffff6d1a4d05f8000000000000011e6204baf7fffffffffffffe825c57d5c <|
  consChunk 288 0x800000000000000b67950677800000000000000a8b0ef3017ffffffffffffff1df903b3b <|
  consChunk 288 0x80000000000000045de9a0587ffffffffffffff5cadda5048000000000000000886221c2 <|
  consChunk 288 0x800000000000000070c1e4877ffffffffffffff886d767b68000000000000003afa11d5d <|
  consChunk 288 0x80000000000000042a5f97067ffffffffffffffe47e1e413800000000000000641c6d32b <|
  consChunk 288 0x800000002be4d8e5ed222aa78000000028613ef0d97e26d080000000000000020e62490e <|
  consChunk 288 0x8000000017bb0bfd2ca7f476800000001e047564932409638000000028581461a370df6d <|
  consChunk 288 0x8000000001aad1cbbb33ad7f800000000da26d959bc6bc2d80000000134fe814fff8f9e3 <|
  consChunk 288 0x800000000471e9acfe08aafe80000000077c24eff8167048800000000aba7b65e8b90b1a <|
  consChunk 288 0x80000000004df3cefddcce038000000002f853029921cd2a800000000196255eb2ddb607 <|
  consChunk 288 0x800000000104eb36de17bc2b800000000037ef43fffdde528000000002211fa29a1652bc <|
  consChunk 288 0x8000000000ebf957d844a0338000000000258b55f9b9c4058000000000ceb1f5e3c64b2f <|
  consChunk 288 0x800000000022b2704376a0d6800000000084756190a5334080000000001fec4e544d4899 <|
  consChunk 288 0x80000000000000000a31d0fe800000000015703528612483800000000040c77e330b3bfb <|
  0x8000000000018fa2ccff97ae800000000001377791f8169d800000000000000000f670c0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7936` pass. -/
theorem node7936_first : firstCheck 7936 node7936 = true := by
  cega

/-- The fields `13` to `24` of the node `7936` pass. -/
theorem node7936_second : fieldsCheck 13 12 7936 node7936 = true := by
  cega

/-- The stored value of the node `7937`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7937 : ℕ :=
  consChunk 288 0x7fffffffffffffc9bcfd39637fffffffffffffca5abc415e80000000000000331150c39a <|
  consChunk 288 0x7fffffffffffffd7c54163ef800000000000002c19855181800000000000003051c812db <|
  consChunk 288 0x800000000000001d1ca8b10a7ffffffffffffff4036f049280000000000000217a9c20f5 <|
  consChunk 288 0x7ffffffffffffff7047f02ab80000000000000118655b92a7fffffffffffffe8ae420877 <|
  consChunk 288 0x800000000000000b3266506a800000000000000a71f8abdc7ffffffffffffff2252a78a2 <|
  consChunk 288 0x8000000000000004411436c67ffffffffffffff5f02b12c980000000000000007b3a9450 <|
  consChunk 288 0x800000000000000079b3397c7ffffffffffffff8aabb46638000000000000003a6c78687 <|
  consChunk 288 0x8000000000000004102982f17ffffffffffffffe571af595800000000000000623b69331 <|
  consChunk 288 0x800000002a003bcb59e66d1a8000000026a2a635e7a041ab8000000000000001ff324ab0 <|
  consChunk 288 0x8000000016bc7366a3260721800000001cbe07e8ecefbcb680000000269d4bbc8f29183d <|
  consChunk 288 0x800000000199e3520624d1e2800000000d15e26547a3d29a80000000128464f27055238f <|
  consChunk 288 0x8000000004490c4f65706554800000000734116c055f1b27800000000a4f45f797fe92cc <|
  consChunk 288 0x80000000004c6fd21869575c8000000002df242386bc9600800000000187de0700e20d0b <|
  consChunk 288 0x8000000000fd47a1c0f7a6028000000000368692499a98178000000002102db42c475ff1 <|
  consChunk 288 0x8000000000e69755de938c4480000000002421591b1e79478000000000c9973fd08a6394 <|
  consChunk 288 0x800000000022d4d747cc9ecd8000000000811faa894e85f780000000001fca26464bf8f5 <|
  consChunk 288 0x80000000000000000a055d48800000000015bde90670ee6080000000003f222c83c3e4aa <|
  0x8000000000018abe5c6f32fa8000000000012fe145910fb6800000000000000000f3b5d3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7937` pass. -/
theorem node7937_first : firstCheck 7937 node7937 = true := by
  cega

/-- The fields `13` to `24` of the node `7937` pass. -/
theorem node7937_second : fieldsCheck 13 12 7937 node7937 = true := by
  cega

/-- The stored value of the node `7938`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7938 : ℕ :=
  consChunk 288 0x7fffffffffffffcb49abc8017fffffffffffffcbe6c63b22800000000000003199812e43 <|
  consChunk 288 0x7fffffffffffffd8d85c7baa800000000000002ae1f686f4800000000000002ef475132c <|
  consChunk 288 0x800000000000001c66ff463b7ffffffffffffff44f93cb6f80000000000000209e24295d <|
  consChunk 288 0x7ffffffffffffff7385c7eb380000000000000112504ebe07fffffffffffffe9383625ee <|
  consChunk 288 0x800000000000000afbd1bd07800000000000000a588eb94d7ffffffffffffff26c5af236 <|
  consChunk 288 0x8000000000000004233a13927ffffffffffffff61650149080000000000000006d747b46 <|
  consChunk 288 0x80000000000000008352a58e7ffffffffffffff8cf92c14080000000000000039e2affd7 <|
  consChunk 288 0x8000000000000003f5f735967ffffffffffffffe673112a78000000000000006055a2693 <|
  consChunk 288 0x800000002828d97164fbcba18000000024f0557c4a34075d8000000000000001ef201e76 <|
  consChunk 288 0x8000000015c437140259c3e6800000001b801b8ea97742018000000024ee6376ca57840e <|
  consChunk 288 0x8000000001894ef992c996a6800000000c8c67312b3ba8668000000011bdae2191c8c8a9 <|
  consChunk 288 0x800000000420b32679f5cb8f8000000006ed2a09e9eed2628000000009e622aabe5a1284 <|
  consChunk 288 0x80000000004af434f383a9478000000002c61de64760d4a1800000000179bc5188666752 <|
  consChunk 288 0x8000000000f5abb2829a589680000000003516e7e9c919498000000001ff4469cb064f3d <|
  consChunk 288 0x8000000000e1191a7be7ad0c800000000022c331c33e633d8000000000c462e4cc2e97de <|
  consChunk 288 0x800000000022e6860c9af3e380000000007dc85ae9a84aa280000000001f9c0831ff0c7c <|
  consChunk 288 0x800000000000000009d910fa80000000001600dbfe2f844a80000000003d7fe34f7a6f20 <|
  0x80000000000185d674e2f727800000000001285da41e5557800000000000000000f0fb45

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7938` pass. -/
theorem node7938_first : firstCheck 7938 node7938 = true := by
  cega

/-- The fields `13` to `24` of the node `7938` pass. -/
theorem node7938_second : fieldsCheck 13 12 7938 node7938 = true := by
  cega

/-- The stored value of the node `7939`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7939 : ℕ :=
  consChunk 288 0x7fffffffffffffccd33f3fad7fffffffffffffcd6f7f64d9800000000000003024eefba6 <|
  consChunk 288 0x7fffffffffffffd9ead2ed888000000000000029abeb703f800000000000002d9976561c <|
  consChunk 288 0x800000000000001bb05ba63e7ffffffffffffff49bebecf4800000000000001fc1767add <|
  consChunk 288 0x7ffffffffffffff76d3df77d8000000000000010c22ec11d7fffffffffffffe9c39e7062 <|
  consChunk 288 0x800000000000000ac3d18242800000000000000a3ecf85b37ffffffffffffff2b52413c4 <|
  consChunk 288 0x80000000000000040455e4767ffffffffffffff63d540bfe80000000000000005f10017e <|
  consChunk 288 0x80000000000000008da10b007ffffffffffffff8f566ac7b800000000000000395c63105 <|
  consChunk 288 0x8000000000000003dbc30c557ffffffffffffffe78257b718000000000000005e6a86b61 <|
  consChunk 288 0x80000000265ed751a756914780000000234a6df956522d728000000000000001de2bbd64 <|
  consChunk 288 0x8000000014d2734a5266d515800000001a4aceb5a2c79b2a80000000234b7fc4428fcc31 <|
  consChunk 288 0x80000000017917f9bbe8160e800000000c06144b25ccd7d98000000010fbdf92cb1c718e <|
  consChunk 288 0x8000000003f8ec8f8fe0395b8000000006a7834b6870ebac80000000097f29678a340e6c <|
  consChunk 288 0x8000000000498110f65eb5428000000002ad4bc5b7afd16e80000000016bc604e12aeca5 <|
  consChunk 288 0x8000000000ee1ac297f55cf8800000000033a19b2ba2bb388000000001ee6c7e9ece0021 <|
  consChunk 288 0x8000000000db825b30f4e0ec80000000002170fcc554b3d68000000000bf190b4eb74661 <|
  consChunk 288 0x800000000022e7966686030580000000007a70bcd46e501380000000001f6268f8c09241 <|
  consChunk 288 0x800000000000000009acedbd80000000001638aedd78b82d80000000003be0ef512445be <|
  0x80000000000180eb2aef8a1080000000000120ecff8ea4d4800000000000000000ee411a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7939` pass. -/
theorem node7939_first : firstCheck 7939 node7939 = true := by
  cega

/-- The fields `13` to `24` of the node `7939` pass. -/
theorem node7939_second : fieldsCheck 13 12 7939 node7939 = true := by
  cega

/-- The stored value of the node `7940`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7940 : ℕ :=
  consChunk 288 0x7fffffffffffffce59cd1bcb7fffffffffffffcef502e88e800000000000002eb37dbbb3 <|
  consChunk 288 0x7fffffffffffffdafca515698000000000000028775e21a6800000000000002c40bef02b <|
  consChunk 288 0x800000000000001af8c293b27ffffffffffffff4e875bdbf800000000000001ee4964bf4 <|
  consChunk 288 0x7ffffffffffffff7a323802080000000000000105dd4dae27fffffffffffffea5076f670 <|
  consChunk 288 0x800000000000000a8a60c7df800000000000000a24b8fe9e7ffffffffffffff2ff8747d4 <|
  consChunk 288 0x8000000000000003e4637c497ffffffffffffff6653e107a8000000000000000500e3a8a <|
  consChunk 288 0x8000000000000000989e3cbe7ffffffffffffff91c3f034f80000000000000038d9315fe <|
  consChunk 288 0x8000000000000003c1871e727ffffffffffffffe89f858b48000000000000005c7984fef <|
  consChunk 288 0x8000000024a26290a6dc9b5e8000000021b1183e4a3edd168000000000000001cc561931 <|
  consChunk 288 0x8000000013e7476244f0ac8180000000191e43fe9271cc6d8000000021b4cb3b886b8fbb <|
  consChunk 288 0x80000000016941c2e6adc085800000000b8303c32d10dfa080000000103f179f4a978959 <|
  consChunk 288 0x8000000003d1c7e2eba488ce800000000663330065374dc280000000091a73a2e87d102a <|
  consChunk 288 0x8000000000481689f9218251800000000294ba26db36101a80000000015e014bdaee9170 <|
  consChunk 288 0x8000000000e698a5d5dfb6d4800000000032281bb0721a728000000001ddaf86017fd82c <|
  consChunk 288 0x8000000000d5d774a126f8218000000000202aea014dde288000000000b9be54f085d0c7 <|
  consChunk 288 0x800000000022d85ce98df2bf8000000000771a79b380119d80000000001f1de695896270 <|
  consChunk 288 0x80000000000000000980f53f800000000016652ee04fa7b380000000003a45cecd159f96 <|
  0x8000000000017bfc90638c39800000000001198fa440b8fe800000000000000000eb8757

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7940` pass. -/
theorem node7940_first : firstCheck 7940 node7940 = true := by
  cega

/-- The fields `13` to `24` of the node `7940` pass. -/
theorem node7940_second : fieldsCheck 13 12 7940 node7940 = true := by
  cega

/-- The stored value of the node `7941`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7941 : ℕ :=
  consChunk 288 0x7fffffffffffffcfdd5ed8407fffffffffffffd0775f85c7800000000000002d451cd4d4 <|
  consChunk 288 0x7fffffffffffffdc0dca37f28000000000000027445258c2800000000000002aea4c8374 <|
  consChunk 288 0x800000000000001a40408c227ffffffffffffff5352cb08b800000000000001e078eeb5c <|
  consChunk 288 0x7ffffffffffffff7da0972d7800000000000000ff7feaaa47fffffffffffffeadeb4c4aa <|
  consChunk 288 0x800000000000000a4f7f5592800000000000000a0a49383a7ffffffffffffff34b80c329 <|
  consChunk 288 0x8000000000000003c3622b137ffffffffffffff68e1267ed800000000000000040722381 <|
  consChunk 288 0x8000000000000000a4483efd7ffffffffffffff9442055e48000000000000003858bc4f4 <|
  consChunk 288 0x8000000000000003a73ea3917ffffffffffffffe9ca7dec08000000000000005a822cf26 <|
  consChunk 288 0x8000000022f39e4b04c3542f80000000202473ad753d1bd48000000000000001b9a1d137 <|
  consChunk 288 0x800000001302cd3a2037da268000000017fa9735a492141880000000202a675398b208ee <|
  consChunk 288 0x800000000159cf5d69bb1aff800000000b034c51abb6dcfd800000000f87700d6e160ad5 <|
  consChunk 288 0x8000000003ab535f2559a2268000000006204d0dfe6e642c8000000008b8181ca950d6ce <|
  consChunk 288 0x800000000046b4b9a3f9b42180000000027c74cbbc7f187c80000000015073eabf5cbebb <|
  consChunk 288 0x8000000000df290d121a8cd9800000000030abd2abae912a8000000001cd16b337b6d4ce <|
  consChunk 288 0x8000000000d01ccfba1d325680000000001ef11fdc61e5e38000000000b4575cd06997c7 <|
  consChunk 288 0x800000000022b953e1ff66f3800000000073c73c3b7f66ab80000000001ecf340be5fd3e <|
  consChunk 288 0x80000000000000000955292d800000000016864b6f3f34e3800000000038af00db493253 <|
  0x800000000001770ab1b418038000000000011245d57efdda800000000000000000e8ce02

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7941` pass. -/
theorem node7941_first : firstCheck 7941 node7941 = true := by
  cega

/-- The fields `13` to `24` of the node `7941` pass. -/
theorem node7941_second : fieldsCheck 13 12 7941 node7941 = true := by
  cega

/-- The stored value of the node `7942`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7942 : ℕ :=
  consChunk 288 0x7fffffffffffffd15de6559c7fffffffffffffd1f68b55d3800000000000002bd9d357fe <|
  consChunk 288 0x7fffffffffffffdd1e28af2e800000000000002612de372680000000000000299631262b <|
  consChunk 288 0x800000000000001986ef9fe77ffffffffffffff582070cfc800000000000001d2a7a522c <|
  consChunk 288 0x7ffffffffffffff811e61ac5800000000000000f90bd43687fffffffffffffeb6e40fa4a <|
  consChunk 288 0x800000000000000a13345d078000000000000009ef7f01e57ffffffffffffff3990458bd <|
  consChunk 288 0x8000000000000003a156774d7ffffffffffffff6b7d08c5480000000000000003041503f <|
  consChunk 288 0x8000000000000000b09acd0a7ffffffffffffff96d09d48180000000000000037dab20af <|
  consChunk 288 0x80000000000000038ce71b1e7ffffffffffffffeb02fb9648000000000000005884485d7 <|
  consChunk 288 0x8000000021529428240befc5800000001ea488086d0c78708000000000000001a613abea <|
  consChunk 288 0x80000000122511d46fe37a118000000016dfd3ba7dba1f50800000001eac5ee9540afee8 <|
  consChunk 288 0x80000000014ac2de3fd8bfbf800000000a86fcf5499b86fc800000000ed4f80d1d06df10 <|
  consChunk 288 0x8000000003859a4f526734468000000005dee09b77395f84800000000858272e0b890b7b <|
  consChunk 288 0x8000000000455b9d6b68315b800000000264856985af5f418000000001432289dffb2714 <|
  consChunk 288 0x8000000000d7cef2bc1bdfdd80000000002f2e04cb7ecb828000000001bca9b7b3469cf8 <|
  consChunk 288 0x8000000000ca5648e250ec7480000000001dc3a1c91078b48000000000aee839be3806be <|
  consChunk 288 0x8000000000228b01aa6cfda780000000007078551d039b6480000000001e77030ba188e4 <|
  consChunk 288 0x800000000000000009298b358000000000169c074e07044a8000000000371cd64a2576ab <|
  0x800000000001721598bc25dd8000000000010b0fd1fabbf0800000000000000000e6151f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7942` pass. -/
theorem node7942_first : firstCheck 7942 node7942 = true := by
  cega

/-- The fields `13` to `24` of the node `7942` pass. -/
theorem node7942_second : fieldsCheck 13 12 7942 node7942 = true := by
  cega

/-- The stored value of the node `7943`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7943 : ℕ :=
  consChunk 288 0x7fffffffffffffd2db37cc6a7fffffffffffffd3725d5d48800000000000002a71c64375 <|
  consChunk 288 0x7fffffffffffffde2d9203918000000000000024e32eaed680000000000000284498799b <|
  consChunk 288 0x8000000000000018ccfa41947ffffffffffffff5cef4d289800000000000001c4d845c20 <|
  consChunk 288 0x7ffffffffffffff84aa8a05a800000000000000f282d21e87fffffffffffffebfef67609 <|
  consChunk 288 0x8000000000000009d58fc7a08000000000000009d45a4c1c7ffffffffffffff3e7fc03a3 <|
  consChunk 288 0x80000000000000037e4adabd7ffffffffffffff6e27229f080000000000000001f84203e <|
  consChunk 288 0x8000000000000000bd8f3dba7ffffffffffffff996f461f2800000000000000375ed5122 <|
  consChunk 288 0x80000000000000037280f6727ffffffffffffffec488df69800000000000000567fe8b90 <|
  consChunk 288 0x800000001fbf2a80c151c922800000001d313c3049c41783800000000000000191b2bbc5 <|
  consChunk 288 0x80000000114e10b6d2cacba88000000015cdee72c1d61df5800000001d3a9daf6ec9babb <|
  consChunk 288 0x80000000013c1d0f44167380800000000a0e1a3390104407800000000e27b074817bc750 <|
  consChunk 288 0x800000000360a3d21b46cd4480000000059ef6402152d0c88000000007faa872d7c0f154 <|
  consChunk 288 0x8000000000440b0b08a1194480000000024cf2b05c8949b7800000000136103ca9d26cfa <|
  consChunk 288 0x8000000000d08c319891a88380000000002dafbc712fe1ce8000000001ac6df70e33ac45 <|
  consChunk 288 0x8000000000c486bb1a6ca8a780000000001ca23f58f77a6c8000000000a97420018eeb21 <|
  consChunk 288 0x8000000000224de0786ee7b980000000006d2e769d7fe9ca80000000001e15f073d7fb63 <|
  consChunk 288 0x800000000000000008fe1d03800000000016a668f79dfa768000000000358f4e94e89439 <|
  0x8000000000016d1d3c08912e80000000000103edbc38a7a2800000000000000000e35cb3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7943` pass. -/
theorem node7943_first : firstCheck 7943 node7943 = true := by
  cega

/-- The fields `13` to `24` of the node `7943` pass. -/
theorem node7943_second : fieldsCheck 13 12 7943 node7943 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
