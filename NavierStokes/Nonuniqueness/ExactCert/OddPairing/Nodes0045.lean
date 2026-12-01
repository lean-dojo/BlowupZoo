/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0033
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `360` to `367` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `360` to `367`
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

* `node0360` to `node0367`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0360_first`, `_second` to `node0367_first`, `_second`: the two tests of a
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

/-- The stored value of the node `360`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0360 : ℕ :=
  consChunk 288 0x8000000000000001a30d7cad800000000000000957f072517ffffffffffffff31171047a <|
  consChunk 288 0x7ffffffffffffffe421226c78000000000000002b13b2a258000000000000001c0fcb8ff <|
  consChunk 288 0x7ffffffffffffffeab0ac13480000000000000006c9be65c80000000000000002d3f982a <|
  consChunk 288 0x80000000000000000a80f2e97ffffffffffffffed380145d8000000000000001b0604f29 <|
  consChunk 288 0x8000000000000001983d3bf380000000000000019fcc15228000000000000000237d7f23 <|
  consChunk 288 0x8000000000000000fa75f0907ffffffffffffffe93c631487ffffffffffffffe94f90da9 <|
  consChunk 288 0x7ffffffffffffffe24d090db80000000000000000a6dacba7fffffffffffffff286a1f2f <|
  consChunk 288 0x7fffffffffffffff0d240c347fffffffffffffff70fff2b57ffffffffffffffe0f2d856c <|
  consChunk 288 0x80000000017a6c1bf8296f9e800000000464b3ffa37e16ba7fffffffffffffff597e71ca <|
  consChunk 288 0x80000000006874e5528c31968000000000c2a2ec0b327d5f80000000001f33605c3514ab <|
  consChunk 288 0x800000000007bada28e4367b800000000040693da8aa13838000000000067b6b07458144 <|
  consChunk 288 0x8000000000151c32bd8bd39c8000000000052729c1887bb180000000003cbe36bbb48403 <|
  consChunk 288 0x80000000001218243f24a7c5800000000023af81eee7d34280000000000ddbf20f47412e <|
  consChunk 288 0x800000000004180b09823ba580000000000b2d800b8844bd800000000006bb1df17b9409 <|
  consChunk 288 0x800000000010e2563e8db1b480000000000ce9be96d921b080000000000fd2dff38a1239 <|
  consChunk 288 0x800000000002b8d6e90bc70e80000000000aa54ddbbcdc84800000000015b9a7df5b63fc <|
  consChunk 288 0x80000000000000002ebce90e800000000009941db631a27d8000000000022a368c2c8f31 <|
  0x80000000000075a346237b4e800000000000754873a749d9800000000000000003251797

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `360` pass. -/
theorem node0360_first : firstCheck 360 node0360 = true := by
  cega

/-- The fields `13` to `24` of the node `360` pass. -/
theorem node0360_second : fieldsCheck 13 12 360 node0360 = true := by
  cega

/-- The stored value of the node `361`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0361 : ℕ :=
  consChunk 288 0x8000000000000001b47ee36a8000000000000008c9d978d67ffffffffffffff400446def <|
  consChunk 288 0x7ffffffffffffffe4b0a903880000000000000026a175f99800000000000000168fbc4e1 <|
  consChunk 288 0x7ffffffffffffffed4e5b02e80000000000000005dacebae800000000000000052fb69d4 <|
  consChunk 288 0x80000000000000001ff105b77ffffffffffffffebfd35a4b8000000000000001a9266e45 <|
  consChunk 288 0x80000000000000018d964b6b8000000000000001b5c2935f80000000000000003dd300ac <|
  consChunk 288 0x8000000000000001100e78fa7ffffffffffffffe9fb6fbb17ffffffffffffffe9b77cf51 <|
  consChunk 288 0x7ffffffffffffffe175dc2117ffffffffffffffffa7f2cce7fffffffffffffff0f9dd56e <|
  consChunk 288 0x7fffffffffffffff1843a91a7fffffffffffffff7b1db8907ffffffffffffffe1b95a13d <|
  consChunk 288 0x800000000177464eba98edb18000000004659130524f55937fffffffffffffff41cbebb9 <|
  consChunk 288 0x80000000006687a1b60250928000000000c3e64df6d66e1d8000000000206b2c8d00f1a9 <|
  consChunk 288 0x800000000007d0b818f6fac8800000000041cf1cec0f84ae800000000006a2cd00a1dab8 <|
  consChunk 288 0x8000000000161c22e1544202800000000004ce35e1bed39d80000000003b888d2e06cd77 <|
  consChunk 288 0x800000000011f3ff2fc61790800000000023168ba20f452380000000000e26a1e6e2b4c4 <|
  consChunk 288 0x800000000004047951f9732d80000000000acf9f550102948000000000065f9541ccfe68 <|
  consChunk 288 0x800000000011155b96324b4380000000000cf584a17a89f6800000000010d3fa769f7cbe <|
  consChunk 288 0x800000000002977acd716bc180000000000a5fe6f8267c6480000000001513fc172d928f <|
  consChunk 288 0x80000000000000002f1fd2a080000000000a37ab1708652980000000000215132a746e1f <|
  0x80000000000075de521b3517800000000000757fd9513484800000000000000003266f91

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `361` pass. -/
theorem node0361_first : firstCheck 361 node0361 = true := by
  cega

/-- The fields `13` to `24` of the node `361` pass. -/
theorem node0361_second : fieldsCheck 13 12 361 node0361 = true := by
  cega

/-- The stored value of the node `362`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0362 : ℕ :=
  consChunk 288 0x8000000000000001c7a61d4d80000000000000083b21b7917ffffffffffffff4f1eca011 <|
  consChunk 288 0x7ffffffffffffffe51594145800000000000000223f4bdda80000000000000010fdc7a65 <|
  consChunk 288 0x7ffffffffffffffefeac148680000000000000004e311d8e80000000000000007acfe41c <|
  consChunk 288 0x80000000000000003603b07d7ffffffffffffffeaaaec71d8000000000000001a3bd16fd <|
  consChunk 288 0x80000000000000018471d3268000000000000001cb77a37f800000000000000057c203f3 <|
  consChunk 288 0x8000000000000001275ace4e7ffffffffffffffeaab129057ffffffffffffffea3728a1c <|
  consChunk 288 0x7ffffffffffffffe0af6ee0e7fffffffffffffffe9efd0287ffffffffffffffef70becf7 <|
  consChunk 288 0x7fffffffffffffff222fb32c7fffffffffffffff86fbf0e97ffffffffffffffe27915c9a <|
  consChunk 288 0x8000000001741a45ddd830c38000000004665fa7e23756cd7fffffffffffffff28f5c0db <|
  consChunk 288 0x80000000006499c9d0acddc38000000000c5250e0704330d800000000021afdc61ead603 <|
  consChunk 288 0x800000000007e4c3882f80478000000000432bd5bc558650800000000006d8d13f17f073 <|
  consChunk 288 0x8000000000171cfe4fe756aa80000000000485ba1200ad6c80000000003a46f52608e6d6 <|
  consChunk 288 0x800000000011cf94517c014780000000002271fec96f166f80000000000e6cdc1448cd8c <|
  consChunk 288 0x800000000003f40d490e04a080000000000a79288cce1ea98000000000060c1a5bda15ef <|
  consChunk 288 0x8000000000113af4746b87b480000000000d010d48d85ce2800000000011d5f754eb328b <|
  consChunk 288 0x80000000000282e69f34bab380000000000a1904d8945eb380000000001469ad347bd7c8 <|
  consChunk 288 0x80000000000000002f854fed80000000000adca72675a55180000000000207fe1423b538 <|
  0x80000000000076185f47c50580000000000075b637e2d0f680000000000000000327bd61

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `362` pass. -/
theorem node0362_first : firstCheck 362 node0362 = true := by
  cega

/-- The fields `13` to `24` of the node `362` pass. -/
theorem node0362_second : fieldsCheck 13 12 362 node0362 = true := by
  cega

/-- The stored value of the node `363`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0363 : ℕ :=
  consChunk 288 0x8000000000000001dc1edf458000000000000007ab5e77f57ffffffffffffff5e6d5ed4b <|
  consChunk 288 0x7ffffffffffffffe54ade5fa8000000000000001df3072148000000000000000b5fe7777 <|
  consChunk 288 0x7fffffffffffffff287f690680000000000000003e1873c88000000000000000a4f199a0 <|
  consChunk 288 0x80000000000000004c96dd617ffffffffffffffe943e17568000000000000001a0029939 <|
  consChunk 288 0x80000000000000017cfb7bb18000000000000001e0ece23d800000000000000071147554 <|
  consChunk 288 0x8000000000000001405fb1a17ffffffffffffffeb4a132017ffffffffffffffeacf428b1 <|
  consChunk 288 0x7ffffffffffffffdffaa92487fffffffffffffffd8ca352b7ffffffffffffffedebfccfe <|
  consChunk 288 0x7fffffffffffffff2af17b677fffffffffffffff949cc5897ffffffffffffffe33198f72 <|
  consChunk 288 0x800000000170e8d653ee5319800000000467207a391abd147fffffffffffffff0f0e728d <|
  consChunk 288 0x800000000062ab61f1d1eb218000000000c65eb448d3eca780000000002301675efef4f7 <|
  consChunk 288 0x800000000007f6f9e02da1958000000000447f031d3b54d78000000000071d4c5e7302da <|
  consChunk 288 0x8000000000181e00321fbf9d8000000000044e0540df63b9800000000038fa402199128c <|
  consChunk 288 0x800000000011aae9ace4e1b1800000000021c253df0409ba80000000000eae5883efe315 <|
  consChunk 288 0x800000000003e6adaf3d6a2080000000000a2a2f1f4f4945800000000005c133f26b99be <|
  consChunk 288 0x80000000001152f6db3e6cb080000000000d0c4f0f162b83800000000012d7bf3115fc30 <|
  consChunk 288 0x8000000000027b5591f4945f800000000009d14e51d9850a800000000013bb7c554d2dfa <|
  consChunk 288 0x80000000000000002fed6fb980000000000b8214b586031d80000000000202c5e228c255 <|
  0x80000000000076518fb4e75e80000000000075ebb15d500a8000000000000000032900ea

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `363` pass. -/
theorem node0363_first : firstCheck 363 node0363 = true := by
  cega

/-- The fields `13` to `24` of the node `363` pass. -/
theorem node0363_second : fieldsCheck 13 12 363 node0363 = true := by
  cega

/-- The stored value of the node `364`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0364 : ℕ :=
  consChunk 288 0x8000000000000001f1bffd8c80000000000000071a638b3f7ffffffffffffff6df30c260 <|
  consChunk 288 0x7ffffffffffffffe54e07b9e80000000000000019bfb21ed80000000000000005b8eede2 <|
  consChunk 288 0x7fffffffffffffff526310ec80000000000000002d5ec3c28000000000000000d172fcc7 <|
  consChunk 288 0x80000000000000006393f7447ffffffffffffffe7c9a37c480000000000000019dedf004 <|
  consChunk 288 0x8000000000000001774ff6bc8000000000000001f62117bb800000000000000089a45784 <|
  consChunk 288 0x80000000000000015b17cf247ffffffffffffffebd7e67917ffffffffffffffeb8037a22 <|
  consChunk 288 0x7ffffffffffffffdf5894edd7fffffffffffffffc723a0f47ffffffffffffffec6c15f79 <|
  consChunk 288 0x7fffffffffffffff328e27a97fffffffffffffffa403fd4b7ffffffffffffffe3e1fd2d8 <|
  consChunk 288 0x80000000016db402521b51e6800000000467d6e9b99514c07ffffffffffffffef4278c93 <|
  consChunk 288 0x800000000060bbd0de6816448000000000c791b4d16ca8578000000000245f2219d93abf <|
  consChunk 288 0x8000000000080767a09caa87800000000045c8cbb5cfc1168000000000077034b600a7e3 <|
  consChunk 288 0x8000000000191e2e1ce0e8e7800000000004275d66627c9e800000000037a3adfa6af30b <|
  consChunk 288 0x8000000000118604f8b6c59980000000002107d8a58aaf9480000000000eeabedde0bd01 <|
  consChunk 288 0x800000000003dc4244ea1677800000000009e2b7273a72a28000000000057f5c2f2f3a86 <|
  consChunk 288 0x8000000000115d652254de8280000000000d1740c81b12a0800000000013d8505515592d <|
  consChunk 288 0x80000000000280ee768796fe800000000009896e2e493c438000000000130a392a9fdac8 <|
  consChunk 288 0x80000000000000003058410e80000000000c26ed0db75951800000000002052a4b46e60d <|
  0x800000000000768a26c9476a8000000000007620891cd4228000000000000000032a3a0f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `364` pass. -/
theorem node0364_first : firstCheck 364 node0364 = true := by
  cega

/-- The fields `13` to `24` of the node `364` pass. -/
theorem node0364_second : fieldsCheck 13 12 364 node0364 = true := by
  cega

/-- The stored value of the node `365`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0365 : ℕ :=
  consChunk 288 0x800000000000000208a5cc608000000000000006884e3aa17ffffffffffffff7dae72b9a <|
  consChunk 288 0x7ffffffffffffffe51f8684780000000000000015a510dc18000000000000000007fbd00 <|
  consChunk 288 0x7fffffffffffffff7c37072a80000000000000001c0dd26d8000000000000001003e6700 <|
  consChunk 288 0x80000000000000007af2125b7ffffffffffffffe63c5c3ab80000000000000019d933e2d <|
  consChunk 288 0x8000000000000001737a683e80000000000000020b0fbb558000000000000000a15eb7b1 <|
  consChunk 288 0x800000000000000177722a4d7ffffffffffffffec54cba7f7ffffffffffffffec4a28668 <|
  consChunk 288 0x7ffffffffffffffdeca64f9f7fffffffffffffffb51db1387ffffffffffffffeaf147af7 <|
  consChunk 288 0x7fffffffffffffff3905b79b7fffffffffffffffb5377c5c7ffffffffffffffe488d319c <|
  consChunk 288 0x80000000016a7e899619486680000000046887af9b25e0397ffffffffffffffed8512df1 <|
  consChunk 288 0x80000000005eca19ddc0594d8000000000c8bbbfe8500311800000000025c7dbbe763d93 <|
  consChunk 288 0x8000000000081623cd6210f480000000004709be9a801fac800000000007d1a57b3a39ff <|
  consChunk 288 0x80000000001a1c63c8740bfa80000000000411f47e9e9e5d80000000003644c5d55826ff <|
  consChunk 288 0x80000000001160ebcde7d7f180000000002042c254a0f4e080000000000f21ad9019e70f <|
  consChunk 288 0x800000000003d4b487a2deb4800000000009a2b8cd40da4c80000000000547070b35c2b6 <|
  consChunk 288 0x8000000000115a6745d3260d80000000000d21d99b455844800000000014d6bb9e17d540 <|
  consChunk 288 0x80000000000293c15c8d7516800000000009420f4a5b8a3680000000001256bc45fbc4fb <|
  consChunk 288 0x800000000000000030c5d33e80000000000cca22c6dcd9408000000000020edc6373362d <|
  0x80000000000076c27f3a2964800000000000765519cc17f48000000000000000032b68b1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `365` pass. -/
theorem node0365_first : firstCheck 365 node0365 = true := by
  cega

/-- The fields `13` to `24` of the node `365` pass. -/
theorem node0365_second : fieldsCheck 13 12 365 node0365 = true := by
  cega

/-- The stored value of the node `366`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0366 : ℕ :=
  consChunk 288 0x8000000000000002212d76798000000000000005f580543a7ffffffffffffff8d9a193da <|
  consChunk 288 0x7ffffffffffffffe4c2963ed800000000000000119fd88b57fffffffffffffffa48b673d <|
  consChunk 288 0x7fffffffffffffffa5ba2bff80000000000000000a3c6c9b80000000000000013118af14 <|
  consChunk 288 0x800000000000000092b50ab87ffffffffffffffe49ae7f2f80000000000000019f21e00b <|
  consChunk 288 0x800000000000000171756fc280000000000000021fb1351c8000000000000000b8427f65 <|
  consChunk 288 0x80000000000000019552c6647ffffffffffffffecc1bf51c7ffffffffffffffed2cec550 <|
  consChunk 288 0x7ffffffffffffffde51717c17fffffffffffffffa2e588997ffffffffffffffe97b92f3c <|
  consChunk 288 0x7fffffffffffffff3e537ee07fffffffffffffffc83f07bb7ffffffffffffffe5242dd5a <|
  consChunk 288 0x8000000001674b504808ddea80000000046937f1235d1fae7ffffffffffffffebb9a2bc6 <|
  consChunk 288 0x80000000005cd52a83ab87858000000000c9da3cdccf88838000000000273a198e3f1a1e <|
  consChunk 288 0x80000000000823491e565a73800000000048429876731b7280000000000841d62cbad9cc <|
  consChunk 288 0x80000000001b176901c14c2c8000000000040de14843dea1800000000034df2115e4affd <|
  consChunk 288 0x8000000000113ba3e8fa293580000000001f7346fd3cdb8680000000000f52c4181f08dd <|
  consChunk 288 0x800000000003cfeeda07cd988000000000096a24702d969a80000000000518a6fd68fee7 <|
  consChunk 288 0x8000000000114a40a35ec72480000000000d2c10fccd2849800000000015d21c7e6f5ab0 <|
  consChunk 288 0x800000000002b3c63f5450bb800000000008fbd854bccb75800000000011a1e03851586d <|
  consChunk 288 0x8000000000000000313635e280000000000d6aa60e494a7e8000000000021f7f70a51184 <|
  0x80000000000076fb0061632f8000000000007689caba61a18000000000000000032c8cb5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `366` pass. -/
theorem node0366_first : firstCheck 366 node0366 = true := by
  cega

/-- The fields `13` to `24` of the node `366` pass. -/
theorem node0366_second : fieldsCheck 13 12 366 node0366 = true := by
  cega

/-- The stored value of the node `367`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0367 : ℕ :=
  consChunk 288 0x80000000000000023be2401b8000000000000005628c5b6a7ffffffffffffff9dad9c13a <|
  consChunk 288 0x7ffffffffffffffe43c6d5528000000000000000daa90fca7fffffffffffffff47451296 <|
  consChunk 288 0x7fffffffffffffffce93b9dc7ffffffffffffffff80ab4c4800000000000000163abc76f <|
  consChunk 288 0x8000000000000000aae9c7087ffffffffffffffe2e3381448000000000000001a2dc7596 <|
  consChunk 288 0x8000000000000001712f9a31800000000000000233fbced28000000000000000ce5b630e <|
  consChunk 288 0x8000000000000001b4956abb7ffffffffffffffed20490197ffffffffffffffee2822ce7 <|
  consChunk 288 0x7ffffffffffffffddef2b7047fffffffffffffff90b09c977ffffffffffffffe80ace3a5 <|
  consChunk 288 0x7fffffffffffffff426ffab87fffffffffffffffdd23556a7ffffffffffffffe5b1cc616 <|
  consChunk 288 0x8000000001641cbf27e719be800000000469ec1d2c42bd377ffffffffffffffe9e10c69a <|
  consChunk 288 0x80000000005adc2adc3001bc8000000000caead4b1ff8d64800000000028b4641ddc8052 <|
  consChunk 288 0x8000000000082eee8228c6dd80000000004973fe6cf9c9e0800000000008c10807c5da25 <|
  consChunk 288 0x80000000001c0e0d429492208000000000041b1dff0462d28000000000337434be942b23 <|
  consChunk 288 0x8000000000111633697fbcfe80000000001e99b82e72022d80000000000f7dae4c2652ee <|
  consChunk 288 0x800000000003cdda4d48e5ad80000000000938e69affc85d800000000004f4ae99c5b90e <|
  consChunk 288 0x8000000000112d449b03977a80000000000d35dea01624f4800000000016c98e28cab0a7 <|
  consChunk 288 0x800000000002e0dd146fa55d800000000008b767ff3680e8800000000010ec7aeb8d5595 <|
  consChunk 288 0x800000000000000031a978da80000000000e0769cd47a8af80000000000236aa613fbff2 <|
  0x8000000000007733fff9bf6380000000000076bef197deba8000000000000000032da5fb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `367` pass. -/
theorem node0367_first : firstCheck 367 node0367 = true := by
  cega

/-- The fields `13` to `24` of the node `367` pass. -/
theorem node0367_second : fieldsCheck 13 12 367 node0367 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
