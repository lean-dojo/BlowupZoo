/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0547
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4472` to `4479` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4472` to `4479`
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

* `node4472` to `node4479`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4472_first`, `_second` to `node4479_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4472`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4472 : ℕ :=
  consChunk 288 0x80000000000002f4cc31c665800000000000041ce559a3a37ffffffffffffb31eefb7948 <|
  consChunk 288 0x800000000000019060dedd4b7ffffffffffffe30385a15217ffffffffffffde0c5563b0e <|
  consChunk 288 0x7fffffffffffff35d9ebff2b800000000000005bdb4150bf7ffffffffffffee5e830e9b4 <|
  consChunk 288 0x80000000000000499e1fa00d7fffffffffffff7865c6d726800000000000009bb6452cbe <|
  consChunk 288 0x7fffffffffffffaa955fc5127fffffffffffffbf52e3a5c88000000000000070260df35a <|
  consChunk 288 0x7fffffffffffffef7583d58c80000000000000480b32138d800000000000000a667b0232 <|
  consChunk 288 0x7ffffffffffffff442dd6b25800000000000002b607f248c7fffffffffffffc6e7c1847b <|
  consChunk 288 0x7fffffffffffffd5bcabea3580000000000000054948c3e37fffffffffffffc8d5850235 <|
  consChunk 288 0x800000044e934a2167e104ab80000005317555c26d049de57ffffffffffffffac541e5a3 <|
  consChunk 288 0x80000000abf84189130b3ff5800000013908c1b8b9f66edb800000028f0ad5a20eecfa31 <|
  consChunk 288 0x8000000007ead9a2cabc2ac880000000466593ca13e10e3c800000007169df78f7f48e17 <|
  consChunk 288 0x800000000dae1a90c286cb61800000001b3adb1bb1396e508000000030fef193cbc1e513 <|
  consChunk 288 0x8000000004f0185cd2e5a07f8000000007e6ce3d357e9ba58000000003b49a890081298c <|
  consChunk 288 0x8000000004b870889cee654580000000002e535334be12dc8000000006805e2806ab3338 <|
  consChunk 288 0x80000000027316a7f015a585800000000206c41ff55b62d480000000013fc05d3ed24d81 <|
  consChunk 288 0x8000000000427bce4e7147cc8000000003139c1e6ea2a8428000000000509a77b64c306e <|
  consChunk 288 0x8000000000000000b3bf8eb9800000000019113ddfbdef2280000000018586b104a818d7 <|
  0x80000000000a363e5eb2801380000000000a35d96c54776d80000000000000000559cdef

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4472` pass. -/
theorem node4472_first : firstCheck 4472 node4472 = true := by
  cega

/-- The fields `13` to `24` of the node `4472` pass. -/
theorem node4472_second : fieldsCheck 13 12 4472 node4472 = true := by
  cega

/-- The stored value of the node `4473`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4473 : ℕ :=
  consChunk 288 0x80000000000002e895858b5a800000000000040f9ff2192e7ffffffffffffb3d74827311 <|
  consChunk 288 0x800000000000018be6cf83177ffffffffffffe359c4a9d447ffffffffffffde9092f9ed8 <|
  consChunk 288 0x7fffffffffffff3978f06c08800000000000005a659758357ffffffffffffeea29f23343 <|
  consChunk 288 0x8000000000000048f2487f897fffffffffffff7989e9ee70800000000000009994acff93 <|
  consChunk 288 0x7fffffffffffffac326694a97fffffffffffffc059c23fa6800000000000006ee523ec78 <|
  consChunk 288 0x7ffffffffffffff0358f3a638000000000000046e3f9d59d800000000000000a98c75074 <|
  consChunk 288 0x7ffffffffffffff4dbcb5bd7800000000000002af3e35b3a7fffffffffffffc77ac35b1e <|
  consChunk 288 0x7fffffffffffffd658c28d808000000000000005c4e9c2fe7fffffffffffffc95b63390e <|
  consChunk 288 0x800000044936e604ac9a358c800000052bab9c41bff7a7e37ffffffffffffffada3ec41d <|
  consChunk 288 0x80000000ab226f3b6f4954f1800000013790b5da9cdb05fe800000028bcb4f0fcc06aa5c <|
  consChunk 288 0x8000000007e20cfb3507b2ec80000000461ca889520044f78000000070e45fcbb105f249 <|
  consChunk 288 0x800000000d9a5f59acab0286800000001b13c84548e4cc128000000030c7458e8c08a99c <|
  consChunk 288 0x8000000004e94437d913374c8000000007ddd4979c2166548000000003afcb3c5d184c56 <|
  consChunk 288 0x8000000004b4370d245b542380000000002e4b6c7cba46c380000000067a6b8457f50240 <|
  consChunk 288 0x80000000026f25fe8ff6078e800000000205b87bfef34b1f80000000013ed897d73f13e4 <|
  consChunk 288 0x800000000042775654f354cc80000000030f689700b330ed8000000000512c1b7243af52 <|
  consChunk 288 0x8000000000000000b6f8c5918000000000185e6d2030400c800000000181efb6e431241a <|
  0x80000000000a37c27e980f3a80000000000a37556792ce91800000000000000005690dca

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4473` pass. -/
theorem node4473_first : firstCheck 4473 node4473 = true := by
  cega

/-- The fields `13` to `24` of the node `4473` pass. -/
theorem node4473_second : fieldsCheck 13 12 4473 node4473 = true := by
  cega

/-- The stored value of the node `4474`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4474 : ℕ :=
  consChunk 288 0x80000000000002dc2b7e0061800000000000040211809b837ffffffffffffb4947c1935c <|
  consChunk 288 0x80000000000001875665d8247ffffffffffffe3b1458820a7ffffffffffffdf1690e35a6 <|
  consChunk 288 0x7fffffffffffff3d23f069398000000000000058e978e1817ffffffffffffeee801448f2 <|
  consChunk 288 0x800000000000004841fe35ff7fffffffffffff7ab371aee680000000000000976e978738 <|
  consChunk 288 0x7fffffffffffffadd7893c4c7fffffffffffffc164306f95800000000000006d9a3a85a8 <|
  consChunk 288 0x7ffffffffffffff0f44bc4028000000000000045b9f3e957800000000000000acc7e3607 <|
  consChunk 288 0x7ffffffffffffff5786896d0800000000000002a89664f757fffffffffffffc811d12a6a <|
  consChunk 288 0x7fffffffffffffd6fa39424a80000000000000063e621e6a7fffffffffffffc9e529a558 <|
  consChunk 288 0x8000000443df53e99dde9cc38000000525e152bf019d7a377ffffffffffffffaf4af2ec2 <|
  consChunk 288 0x80000000aa4e73ee83a0d8ca80000001361ce59eef1fae2480000002889343e5e8f5345b <|
  consChunk 288 0x8000000007d951118a1dc8008000000045d45fb0e6a32d6280000000705fcb98521ef7ac <|
  consChunk 288 0x800000000d86d40567d9293a800000001aecfc2bd2d4370580000000308ff8ccdfb3c9ce <|
  consChunk 288 0x8000000004e2806898c09f198000000007d4eb6275fd71818000000003ab0871729fd458 <|
  consChunk 288 0x8000000004b00a42ffb9041b80000000002e45bfc83e16a88000000006749b047832292b <|
  consChunk 288 0x80000000026b303b353d8f83800000000204b08df576d36f80000000013de328b214abc6 <|
  consChunk 288 0x80000000004269cc1265e63c80000000030b38514ec6d530800000000051c1291ded89b5 <|
  consChunk 288 0x8000000000000000ba42317d800000000017aac895df848980000000017e64076b174813 <|
  0x80000000000a392b67cbe59780000000000a38b610d2f6458000000000000000057869b1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4474` pass. -/
theorem node4474_first : firstCheck 4474 node4474 = true := by
  cega

/-- The fields `13` to `24` of the node `4474` pass. -/
theorem node4474_second : fieldsCheck 13 12 4474 node4474 = true := by
  cega

/-- The stored value of the node `4475`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4475 : ℕ :=
  consChunk 288 0x80000000000002cf8eb611c180000000000003f43a667f207ffffffffffffb55688ae75e <|
  consChunk 288 0x8000000000000182afd475317ffffffffffffe40a027b8b27ffffffffffffdf9e45fbd16 <|
  consChunk 288 0x7fffffffffffff40da8ac20380000000000000576701db737ffffffffffffef2ea571a74 <|
  consChunk 288 0x80000000000000478d3b85d87fffffffffffff7be25864d9800000000000009544461127 <|
  consChunk 288 0x7fffffffffffffaf849778ac7fffffffffffffc272236da0800000000000006c455130a9 <|
  consChunk 288 0x7ffffffffffffff1b1793af980000000000000448d51b43e800000000000000b01860750 <|
  consChunk 288 0x7ffffffffffffff6189a3646800000000000002a21178fda7fffffffffffffc8acede0a4 <|
  consChunk 288 0x7fffffffffffffd7a10ce7488000000000000006b57ad6bf7fffffffffffffca72f7f6ea <|
  consChunk 288 0x800000043e8d1d71032c66a6800000052016ffc95c87e4f07ffffffffffffffb149b0898 <|
  consChunk 288 0x80000000a97c6a0a9d1f3a228000000134ad7ca07612a48480000002856311e358c4a194 <|
  consChunk 288 0x8000000007d0a81ad84c04cb80000000458ccbe835d645f9800000006fdc39e569fecac7 <|
  consChunk 288 0x800000000d737c3643feb864800000001ac67f81ef6f2b6b800000003059196558356561 <|
  consChunk 288 0x8000000004dbccfeac5b85458000000007cc15e384294d678000000003a653473900d541 <|
  consChunk 288 0x8000000004abeaa494e7da5d80000000002e42337cce163880000000066eef372a08b46c <|
  consChunk 288 0x8000000002673769d0744910800000000203ac58c660b98880000000013ce08509dc78be <|
  consChunk 288 0x80000000004252819473cc258000000003070bfc53955d5a800000000052594d61ee7dfe <|
  consChunk 288 0x8000000000000000bd9c1cd9800000000016f6db907378bf80000000017ae468b101753a <|
  0x80000000000a3a791c46fb1880000000000a39fb69c5542780000000000000000587e1d3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4475` pass. -/
theorem node4475_first : firstCheck 4475 node4475 = true := by
  cega

/-- The fields `13` to `24` of the node `4475` pass. -/
theorem node4475_second : fieldsCheck 13 12 4475 node4475 = true := by
  cega

/-- The stored value of the node `4476`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4476 : ℕ :=
  consChunk 288 0x80000000000002c2bfe122fe80000000000003e61b2030a27ffffffffffffb61d696b949 <|
  consChunk 288 0x800000000000017df35a5ae97ffffffffffffe463f4d7c057ffffffffffffe027a7ee8d4 <|
  consChunk 288 0x7fffffffffffff449c566c088000000000000055de51a03d7ffffffffffffef768705582 <|
  consChunk 288 0x8000000000000046d3fce5977fffffffffffff7d1695d092800000000000009315fe48b4 <|
  consChunk 288 0x7fffffffffffffb1395c92a37fffffffffffffc3838d8b80800000000000006ae66b0fd1 <|
  consChunk 288 0x7ffffffffffffff26cd7ae3f80000000000000435e483fc1800000000000000b37c5d777 <|
  consChunk 288 0x7ffffffffffffff6bc41abdc8000000000000029bb05f3f17fffffffffffffc94c18d55c <|
  consChunk 288 0x7fffffffffffffd84d34bf23800000000000000729fbb17e7fffffffffffffcb04eb721b <|
  consChunk 288 0x800000043940dc1f0846895e800000051a4d375ddcd62c7f7ffffffffffffffb3a08864a <|
  consChunk 288 0x80000000a8ac721d6812c24c800000013342b01c5948989e80000002823b25784d64e7f0 <|
  consChunk 288 0x8000000007c814a0ecfffcbe80000000454602a8870edd8d800000006f59c5e3e36361e8 <|
  consChunk 288 0x800000000d605c2bd1a4cdf7800000001aa05c4903f42817800000003022b79c5afe77b9 <|
  consChunk 288 0x8000000004d52a1cbce4e17a8000000007c357cc9d17a0fe8000000003a1ad1564dc33b8 <|
  consChunk 288 0x8000000004a7d8eecf47be4180000000002e40ac8f309c1a8000000006696b008cede77e <|
  consChunk 288 0x8000000002633dc19e8d939e800000000202abed7abfdbd280000000013bd14cb376fb1d <|
  consChunk 288 0x80000000004230ca43101bcb800000000302e45f7dd46b0f800000000052f427f142f66f <|
  consChunk 288 0x8000000000000000c106d35180000000001643355fd19ac580000000017771ba728e615a <|
  0x80000000000a3bab737cbb0580000000000a3b2549927f1a80000000000000000597765f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4476` pass. -/
theorem node4476_first : firstCheck 4476 node4476 = true := by
  cega

/-- The fields `13` to `24` of the node `4476` pass. -/
theorem node4476_second : fieldsCheck 13 12 4476 node4476 = true := by
  cega

/-- The stored value of the node `4477`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4477 : ℕ :=
  consChunk 288 0x80000000000002b5bfb5097c80000000000003d7b42da5f57ffffffffffffb6e9199da1f <|
  consChunk 288 0x800000000000017921346a927ffffffffffffe4bf1609ebf7ffffffffffffe0b2ac62133 <|
  consChunk 288 0x7fffffffffffff4868ed372a80000000000000544f86ca3e7ffffffffffffefbfa177c79 <|
  consChunk 288 0x8000000000000046163c6ca67fffffffffffff7e502600288000000000000090e4014f18 <|
  consChunk 288 0x7fffffffffffffb2f5a45b0c7fffffffffffffc4985f800780000000000000697d896109 <|
  consChunk 288 0x7ffffffffffffff3262a723b80000000000000422d0c7fcf800000000000000b6f267334 <|
  consChunk 288 0x7ffffffffffffff7633c37c48000000000000029573c18167fffffffffffffc9ef4f4e77 <|
  consChunk 288 0x7fffffffffffffd8fea49ccd80000000000000079baa91087fffffffffffffcb9b21d3c6 <|
  consChunk 288 0x8000000433fb1e76373c4b8d8000000514848042e63dd6627ffffffffffffffb64fcc4f3 <|
  consChunk 288 0x80000000a7deab8174d672698000000131dcb32f447eca16800000027f1be543a5c1ea57 <|
  consChunk 288 0x8000000007bf99038e6543a9800000004500181edad77004800000006ed88968d75c91d6 <|
  consChunk 288 0x800000000d4d77b4bbb94324800000001a7a9bb6890582f6800000002fece2844adf2298 <|
  consChunk 288 0x8000000004ce97f402207ba38000000007bab498a3f46b1d80000000039d171cb547fc12 <|
  consChunk 288 0x8000000004a3d5d84ab9a70f80000000002e410bfa399a51800000000664110ae24a753f <|
  consChunk 288 0x80000000025f455eb271079c800000000201af664409031880000000013ab60fb5934d5b <|
  consChunk 288 0x800000000042040b6d783ed78000000002fec22eaeaf266e8000000000539158d0981e39 <|
  consChunk 288 0x8000000000000000c482a1ec800000000015906e38f2829b8000000001740ce4c2559539 <|
  0x80000000000a3cc24f66902b80000000000a3c3391e9ac8c800000000000000005a72781

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4477` pass. -/
theorem node4477_first : firstCheck 4477 node4477 = true := by
  cega

/-- The fields `13` to `24` of the node `4477` pass. -/
theorem node4477_second : fieldsCheck 13 12 4477 node4477 = true := by
  cega

/-- The stored value of the node `4478`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4478 : ℕ :=
  consChunk 288 0x80000000000002a88ed4674e80000000000003c905faf88e7ffffffffffffb7b995bdcd1 <|
  consChunk 288 0x8000000000000174398fbf577ffffffffffffe51b60921e57ffffffffffffe13f4a1b50e <|
  consChunk 288 0x7fffffffffffff4c3ff573e68000000000000052babb64237fffffffffffff009f110b6d <|
  consChunk 288 0x800000000000004553ee58937fffffffffffff7f8f0f4453800000000000008eae83d78b <|
  consChunk 288 0x7fffffffffffffb4b93f7f677fffffffffffffc5b08a0c8d80000000000000680aa6b64a <|
  consChunk 288 0x7ffffffffffffff3dd3a723f8000000000000040f9cfc317800000000000000ba792c7e5 <|
  consChunk 288 0x7ffffffffffffff80d62f2c38000000000000028f5bd49de7fffffffffffffca968e67e8 <|
  consChunk 288 0x7fffffffffffffd9b54f3cdd80000000000000080a4b54bf7fffffffffffffcc35bc3089 <|
  consChunk 288 0x800000042ebc4fae4b9bec11800000050ebd3c7b9ba9bd2f7ffffffffffffffb957bf410 <|
  consChunk 288 0x80000000a7132d60e92ce8ba80000001307baba836a6855d800000027c059efdbd4f339a <|
  consChunk 288 0x8000000007b7370390d58ded8000000044bb1b5c4dcc2320800000006e5897c2793974e2 <|
  consChunk 288 0x800000000d3ad13dd0f66fe5800000001a55444caa077f41800000002fb7a4e69231b2d9 <|
  consChunk 288 0x8000000004c816bc7b08f3c78000000007b22ef7b1dbc041800000000398923e95890edf <|
  consChunk 288 0x80000000049fe1c9f4a5704380000000002e432c443461bc80000000065ee340e153c5ba <|
  consChunk 288 0x80000000025b50030267a46a800000000200b6df9ebb817c8000000001398f1a3934c6d4 <|
  consChunk 288 0x800000000041cbca9f5748828000000002faa5e24bcba7c3800000000054308c64311daa <|
  consChunk 288 0x8000000000000000c80fd708800000000014df2a79b1a6d6800000000170b6c6c47aed23 <|
  0x80000000000a3dbd9c61e5ea80000000000a3d262edc272f800000000000000005b6f56b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4478` pass. -/
theorem node4478_first : firstCheck 4478 node4478 = true := by
  cega

/-- The fields `13` to `24` of the node `4478` pass. -/
theorem node4478_second : fieldsCheck 13 12 4478 node4478 = true := by
  cega

/-- The stored value of the node `4479`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4479 : ℕ :=
  consChunk 288 0x800000000000029b2dbe2f4580000000000003ba10ce549c7ffffffffffffb88edc85929 <|
  consChunk 288 0x800000000000016f3c7fefa77ffffffffffffe578d0b9b927ffffffffffffe1cd79d78ef <|
  consChunk 288 0x7fffffffffffff5021286c75800000000000005120024cfe7fffffffffffff05573631df <|
  consChunk 288 0x80000000000000448cfef33f7fffffffffffff80d365eb32800000000000008c75a90750 <|
  consChunk 288 0x7fffffffffffffb68406406c7fffffffffffffc6cbffa0bd80000000000000668db40fad <|
  consChunk 288 0x7ffffffffffffff491d75440800000000000003fc4bd1401800000000000000be0f79fb4 <|
  consChunk 288 0x7ffffffffffffff8ba8b6cfc80000000000000289683921e7fffffffffffffcb41d4f384 <|
  consChunk 288 0x7fffffffffffffda712843ae800000000000000875a051817fffffffffffffccd4e1274b <|
  consChunk 288 0x800000042984a747e44b2bd08000000508f799ed8bca05367ffffffffffffffbcb890462 <|
  consChunk 288 0x80000000a64a019549d5cd67800000012f1fa9d9939db1ae8000000278f879ef0b2ab7a1 <|
  consChunk 288 0x8000000007aeef7119517e7d80000000447713a86cf7bf3d800000006dd9fa0669992ecf <|
  consChunk 288 0x800000000d286931d777249b800000001a30588ed8941075800000002f8303207e01d935 <|
  consChunk 288 0x8000000004c1a6ab96855d2d8000000007a9c86a28e97a698000000003941ecb87e24e19 <|
  consChunk 288 0x80000000049bfca8c29a738580000000002e46dfc635d8c9800000000659e26e8a2e60f5 <|
  consChunk 288 0x8000000002575eec4f65b35c8000000001ffc27109590c958000000001385c524ca51100 <|
  consChunk 288 0x80000000004187b6bab7b85a8000000002f68f9c2608bd12800000000054d1838887e7be <|
  consChunk 288 0x8000000000000000cbaec264800000000014301b6a4b14fc80000000016d7028f1fedb7b <|
  0x80000000000a3e9d5a79428f80000000000a3dfd202954b7800000000000000005c6e04c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4479` pass. -/
theorem node4479_first : firstCheck 4479 node4479 = true := by
  cega

/-- The fields `13` to `24` of the node `4479` pass. -/
theorem node4479_second : fieldsCheck 13 12 4479 node4479 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
