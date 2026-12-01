/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0558
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4560` to `4567` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4560` to `4567`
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

* `node4560` to `node4567`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4560_first`, `_second` to `node4567_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4560`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4560 : ℕ :=
  consChunk 288 0x7ffffffffffffcbf2730694e7ffffffffffffbe6cee9175c800000000000037415f9b4e3 <|
  consChunk 288 0x7ffffffffffffee8452092ea80000000000000d839cd7d1c800000000000018d6157405f <|
  consChunk 288 0x80000000000000aa3b0562457fffffffffffffa557df6627800000000000012823340dbe <|
  consChunk 288 0x7fffffffffffffbf19488e558000000000000052e321b6b07fffffffffffffb9bbd2700b <|
  consChunk 288 0x800000000000004b1366c86a800000000000004000fd64c57fffffffffffff8b9bcf6a36 <|
  consChunk 288 0x7ffffffffffffffdec9f0b227fffffffffffffe9df392570800000000000000a7c03914c <|
  consChunk 288 0x8000000000000017409b80557fffffffffffffe3253b2b0b800000000000003333a88aa3 <|
  consChunk 288 0x800000000000000faa43986b7fffffffffffffef56f4fbb98000000000000049ac5d6cdb <|
  consChunk 288 0x80000002f93e3b542aabdc0c8000000362af26dac334febc8000000000000012465ca18f <|
  consChunk 288 0x800000008025abb3e3f7bb9380000000f8130665906fc84080000001f9d9581781b1404c <|
  consChunk 288 0x80000000064bb334975c715b800000003b71ad49fb171e558000000057cb25cdcf3daaaf <|
  consChunk 288 0x8000000009f279e3b50f78e48000000012db53d1d5a705dc8000000024fdea5877e83224 <|
  consChunk 288 0x80000000039f0c665babb44a80000000071df2c70d9a8904800000000354005a6e23c34a <|
  consChunk 288 0x800000000391b02c80a433aa800000000027514e73796b4c8000000005a4f1914ebfa1c2 <|
  consChunk 288 0x80000000019c920ef465e0578000000001df43859808c82f8000000000a613a41bd49580 <|
  consChunk 288 0x8000000000137781a385e27f80000000026b41e06c7c97508000000000413386d87270db <|
  consChunk 288 0x800000000000000382cc79598000000000111f8d1611986080000000011cbd60d0ebe51a <|
  0x8000000000090e2f630c091280000000000908c7edc6475380000000000000000dc2bebc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4560` pass. -/
theorem node4560_first : firstCheck 4560 node4560 = true := by
  cega

/-- The fields `13` to `24` of the node `4560` pass. -/
theorem node4560_second : fieldsCheck 13 12 4560 node4560 = true := by
  cega

/-- The stored value of the node `4561`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4561 : ℕ :=
  consChunk 288 0x7ffffffffffffcab5f61254e7ffffffffffffbc74efad89b8000000000000396f9a12c5f <|
  consChunk 288 0x7ffffffffffffede63203bfa80000000000000e0df5487a280000000000001977616de04 <|
  consChunk 288 0x80000000000000ad89f7f0107fffffffffffffa355940010800000000000012f2ad05f73 <|
  consChunk 288 0x7fffffffffffffbcef7d40b78000000000000056ec3eb59b7fffffffffffffb6b413b163 <|
  consChunk 288 0x800000000000004bbf6964b18000000000000041b1412b947fffffffffffff88da5f9fcf <|
  consChunk 288 0x7ffffffffffffffe0651e37e7fffffffffffffe8fe7c6b7a800000000000000a160a3223 <|
  consChunk 288 0x8000000000000016f1b189617fffffffffffffe0e9fab8078000000000000034ec3b835b <|
  consChunk 288 0x800000000000000f3ea7aa587fffffffffffffef0299cf3c800000000000004b3f948679 <|
  consChunk 288 0x80000002f765b21d0924afbb800000035e842ceb058337828000000000000011ba9441c7 <|
  consChunk 288 0x800000007ffc9a32835adeb580000000f7fe9a96abe4c16080000001f9d155824fd54c8e <|
  consChunk 288 0x80000000064af1cb58fbafc6800000003b7ddb6d939aa4be8000000057c9ee9f4c101183 <|
  consChunk 288 0x8000000009f37bc039ccfac88000000012d1ee9f9d291a5a8000000024ede933a00cabf1 <|
  consChunk 288 0x80000000039e71529cf4308b80000000072152ce43f800778000000003583a3a82bd98e6 <|
  consChunk 288 0x80000000038f39bfacbeece780000000002781ed0faefa0c8000000005a19db445636b57 <|
  consChunk 288 0x80000000019cb5d46e750b098000000001df6c05e7aee8ed8000000000a531c96b07b96b <|
  consChunk 288 0x8000000000139820e98ea69f80000000026d5ae341ed176f8000000000404647fbddde26 <|
  consChunk 288 0x8000000000000003938f5139800000000010b84cb6c3dc3080000000011b598a16a58e72 <|
  0x80000000000905b98c816165800000000009003a88a680ed80000000000000000dea6820

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4561` pass. -/
theorem node4561_first : firstCheck 4561 node4561 = true := by
  cega

/-- The fields `13` to `24` of the node `4561` pass. -/
theorem node4561_second : fieldsCheck 13 12 4561 node4561 = true := by
  cega

/-- The stored value of the node `4562`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4562 : ℕ :=
  consChunk 288 0x7ffffffffffffc97ae403a657ffffffffffffba7be58206880000000000003ba093d05ca <|
  consChunk 288 0x7ffffffffffffed47faed4f580000000000000e97f3cdce380000000000001a17189becb <|
  consChunk 288 0x80000000000000b0cb768fe87fffffffffffffa15886abe58000000000000136261e26b6 <|
  consChunk 288 0x7fffffffffffffbac80bb191800000000000005afbafff3e7fffffffffffffb3a8245037 <|
  consChunk 288 0x800000000000004c5f73a470800000000000004360d907437fffffffffffff8622e97d05 <|
  consChunk 288 0x7ffffffffffffffe2756adaf7fffffffffffffe81be296178000000000000009afcfa7b2 <|
  consChunk 288 0x8000000000000016a0a810f97fffffffffffffdea542c4968000000000000036a5ab77c3 <|
  consChunk 288 0x800000000000000ecbb55c877fffffffffffffeeb55d2571800000000000004cc7085dbc <|
  consChunk 288 0x80000002f59ba961a84be4eb800000035a62db5a749177518000000000000011294cd6d3 <|
  consChunk 288 0x800000007fd5849ebe91057e80000000f7ed593b3bceffeb80000001f9d2c1fb2b67d7df <|
  consChunk 288 0x80000000064a41c40a061e9a800000003b8aeaeab60d7d978000000057caa3b2ace37342 <|
  consChunk 288 0x8000000009f4de23e0023a778000000012c8ed187f8f36c98000000024de449e7d9c2ff0 <|
  consChunk 288 0x80000000039de9eb7be39e78800000000724ade79ce154bd80000000035c910138e66819 <|
  consChunk 288 0x80000000038ccfdf0d011129800000000027b72b111286d980000000059e3ea71d290cef <|
  consChunk 288 0x80000000019cfed17edc66698000000001df98faacdadaae8000000000a45437b3c4753c <|
  consChunk 288 0x800000000013b68a8760456080000000026f77cdd108abae80000000003f5cde4cbd06dc <|
  consChunk 288 0x8000000000000003a4a3520e80000000001052f62fbe6d32800000000119ee1c125d47b0 <|
  0x800000000008fd27050f90b0800000000008f7902cf5883880000000000000000e126ec2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4562` pass. -/
theorem node4562_first : firstCheck 4562 node4562 = true := by
  cega

/-- The fields `13` to `24` of the node `4562` pass. -/
theorem node4562_second : fieldsCheck 13 12 4562 node4562 = true := by
  cega

/-- The stored value of the node `4563`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4563 : ℕ :=
  consChunk 288 0x7ffffffffffffc84151034d87ffffffffffffb881e0ab31080000000000003dd440a0893 <|
  consChunk 288 0x7ffffffffffffeca9b50dfc580000000000000f21916c1b280000000000001ab52e22e3f <|
  consChunk 288 0x80000000000000b3ff4315ce7fffffffffffff9f60e7530b800000000000013d147e24f3 <|
  consChunk 288 0x7fffffffffffffb8a34e0f64800000000000005f112618297fffffffffffffb09802c141 <|
  consChunk 288 0x800000000000004cf3841fa480000000000000450fb2806f7fffffffffffff8375dd02c4 <|
  consChunk 288 0x7ffffffffffffffe4febb03f7fffffffffffffe73739be778000000000000009497d7ce3 <|
  consChunk 288 0x80000000000000164dc854f37fffffffffffffdc5767f47b80000000000000385fea34c7 <|
  consChunk 288 0x800000000000000e51ce39a87fffffffffffffee6f720595800000000000004e42350537 <|
  consChunk 288 0x80000002f3dfe698a3f4131a80000003564afff4e1f4db8a800000000000001092ccedd3 <|
  consChunk 288 0x800000007fb0588a15ce4b7980000000f7df1e81076a492880000001f9dd5e198b491fab <|
  consChunk 288 0x800000000649a17a66ab4dde800000003b98cd0b5561e1dc8000000057cd35942f7850cf <|
  consChunk 288 0x8000000009f69ea39e7eae778000000012c04c23a307e8ab8000000024cef44c224a37ff <|
  consChunk 288 0x80000000039d761d74cb5d4580000000072800041f59668a80000000036102d02f67b1fd <|
  consChunk 288 0x80000000038a72349ea71bce800000000027f0e5dda444be80000000059ad39dca79f872 <|
  consChunk 288 0x80000000019d6da799ccb7838000000001dfca647bf63e708000000000a37a9d8fe858a2 <|
  consChunk 288 0x800000000013d27bdd691d05800000000271961a063ca34e80000000003e7782e3011a00 <|
  consChunk 288 0x8000000000000003b60a18a080000000000feff7732cf5088000000001187bb853268794 <|
  0x800000000008f477df4ee6ce800000000008eec8ec8a93ea80000000000000000e3ad36a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4563` pass. -/
theorem node4563_first : firstCheck 4563 node4563 = true := by
  cega

/-- The fields `13` to `24` of the node `4563` pass. -/
theorem node4563_second : fieldsCheck 13 12 4563 node4563 = true := by
  cega

/-- The stored value of the node `4564`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4564 : ℕ :=
  consChunk 288 0x7ffffffffffffc709529a8bc7ffffffffffffb686f317b7b8000000000000400a93187b9 <|
  consChunk 288 0x7ffffffffffffec0b69d8bc480000000000000faac5fe7bd80000000000001b5193f129c <|
  consChunk 288 0x80000000000000b7251116437fffffffffffff9d6eeb682f8000000000000143f540b3fa <|
  consChunk 288 0x7fffffffffffffb681a6a67680000000000000632c43d1fa7fffffffffffffad83bbbf1d <|
  consChunk 288 0x800000000000004d7b943a9c8000000000000046bdbbde4f7fffffffffffff80d3b2ce65 <|
  consChunk 288 0x7ffffffffffffffe804684f57fffffffffffffe65053e6968000000000000008e33a1395 <|
  consChunk 288 0x8000000000000015f96091377fffffffffffffda00c9cc4c800000000000003a1aeaa201 <|
  consChunk 288 0x800000000000000dd15839607fffffffffffffee310b6a1d800000000000004fb0960ba7 <|
  consChunk 288 0x80000002f2323a4e52507ed480000003523c7768639685a0800000000000000ff75b455e <|
  consChunk 288 0x800000007f8d04b0dd7d4be580000000f7d3c7cf699ecf4580000001f9f0eecae4fac890 <|
  consChunk 288 0x8000000006490f6fc65ba060800000003ba774641eb1b9338000000057d1967340f8b3fe <|
  consChunk 288 0x8000000009f8bb1a7751c81a8000000012b8091b6e1dc8cc8000000024bff0c96ce3e5ea <|
  consChunk 288 0x80000000039d15cacaf7003c80000000072b457347f97af48000000003658dd815b1a685 <|
  consChunk 288 0x800000000388207585ea7c878000000000282eff98d047838000000005975c0247f6d35b <|
  consChunk 288 0x80000000019e02f692f880618000000001e0003d2501572e8000000000a2a4bcdffdd746 <|
  consChunk 288 0x800000000013ebc0c740c134800000000273b34b61efa48080000000003d965d89b3c996 <|
  consChunk 288 0x8000000000000003c7c54af580000000000f8fbca90d870580000000011702ff2426a64c <|
  0x800000000008ebac2c129f98800000000008e5e4d775c59d80000000000000000e6396de

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4564` pass. -/
theorem node4564_first : firstCheck 4564 node4564 = true := by
  cega

/-- The fields `13` to `24` of the node `4564` pass. -/
theorem node4564_second : fieldsCheck 13 12 4564 node4564 = true := by
  cega

/-- The stored value of the node `4565`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4565 : ℕ :=
  consChunk 288 0x7ffffffffffffc5d2ff8daf47ffffffffffffb48b2ffaf6a800000000000042437cab794 <|
  consChunk 288 0x7ffffffffffffeb6d23a3e76800000000000010338874d2780000000000001bec3aec8a3 <|
  consChunk 288 0x80000000000000ba3c8b13297fffffffffffff9b82cc10e0800000000000014ac7aa89c3 <|
  consChunk 288 0x7fffffffffffffb4637cc68180000000000000674ca2a9dc7fffffffffffffaa6b6546db <|
  consChunk 288 0x800000000000004df79b5ebf80000000000000486ae287cd7fffffffffffff7e3ce8172a <|
  consChunk 288 0x7ffffffffffffffeb897408d7fffffffffffffe567062d3780000000000000087d2b6fd4 <|
  consChunk 288 0x8000000000000015a3c11c2c7fffffffffffffd7a1d0871a800000000000003bd69eed69 <|
  consChunk 288 0x800000000000000d4abcd7f57fffffffffffffedfa598c14800000000000005111a6d114 <|
  consChunk 288 0x80000002f0928e4a51b7ca7e800000034e373aea93dcba83800000000000000f5740aa84 <|
  consChunk 288 0x800000007f6b7caad01f02f980000000f7cb39850893b0b180000001fa0d47e1cb17c628 <|
  consChunk 288 0x8000000006488a8ae7714893800000003bb6d71bb06c60198000000057d7bd45e0eaa64c <|
  consChunk 288 0x8000000009fb3234edc40c958000000012b0229b477f48c48000000024b134eef009ff90 <|
  consChunk 288 0x80000000039cc8d1f20a60e980000000072e7b540da57b8780000000036a308e405f04bc <|
  consChunk 288 0x800000000385da83e78d9e31800000000028715e7a4633a5800000000593d7bca9bfabb0 <|
  consChunk 288 0x80000000019ebf7573df4f398000000001e03a7c5ac7557b8000000000a1d273195e4fd8 <|
  consChunk 288 0x800000000014023731e9703e800000000275cd0a35d51fc880000000003cb9822c6bef58 <|
  consChunk 288 0x8000000000000003d9d6988d80000000000f32b0e89b676380000000011584978235cdd7 <|
  0x800000000008e2c3fa35a11c800000000008dce3fbcce71580000000000000000e8cb9e7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4565` pass. -/
theorem node4565_first : firstCheck 4565 node4565 = true := by
  cega

/-- The fields `13` to `24` of the node `4565` pass. -/
theorem node4565_second : fieldsCheck 13 12 4565 node4565 = true := by
  cega

/-- The stored value of the node `4566`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4566 : ℕ :=
  consChunk 288 0x7ffffffffffffc49e6f6adb17ffffffffffffb28eab6e2f98000000000000447eee08344 <|
  consChunk 288 0x7ffffffffffffeaceed2b388800000000000010bbcf4d3bc80000000000001c85136278d <|
  consChunk 288 0x80000000000000bd455a55dd7fffffffffffff999cc34f0480000000000001518afc699e <|
  consChunk 288 0x7fffffffffffffb2493893a2800000000000006b71d9005f7fffffffffffffa74f175182 <|
  consChunk 288 0x800000000000004e6793881a800000000000004a17117e937fffffffffffff7bb1f928b9 <|
  consChunk 288 0x7ffffffffffffffef90c814d7fffffffffffffe47b272be38000000000000008177a7251 <|
  consChunk 288 0x80000000000000154d3925117fffffffffffffd53aea0137800000000000003d92f6db07 <|
  consChunk 288 0x800000000000000cbe688cf57fffffffffffffedcb86cac5800000000000005264e38218 <|
  consChunk 288 0x80000002ef00ee05d82cb8a2800000034a3b67800eb3c175800000000000000eb2ca29bb <|
  consChunk 288 0x800000007f4bbb8201bf5b7f80000000f7c5631c01286f1980000001fa325337872bd6f7 <|
  consChunk 288 0x8000000006481240babecf3d800000003bc6f0617e50aa4f8000000057dfa7d670a5f022 <|
  consChunk 288 0x8000000009fe03caa02ff69e8000000012a89907314c087e8000000024a2becde1f7145e <|
  consChunk 288 0x80000000039c8f148a2161a58000000007319fd9a2fec0f680000000036ee9d143ef0d8c <|
  consChunk 288 0x800000000383a086dc4e6b52800000000028b7ea17d59020800000000590475f4f20c2d5 <|
  consChunk 288 0x80000000019fa40294bba5468000000001e0791cdc5769038000000000a103bdab2327b2 <|
  consChunk 288 0x80000000001415d129c7786a800000000277e1377c279fa980000000003be0f1a930d346 <|
  consChunk 288 0x8000000000000003ec3fbaa880000000000ed93cf5f35d37800000000114013577bc634b <|
  0x800000000008d9bf58148084800000000008d3c667256cb380000000000000000eb63d4e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4566` pass. -/
theorem node4566_first : firstCheck 4566 node4566 = true := by
  cega

/-- The fields `13` to `24` of the node `4566` pass. -/
theorem node4566_second : fieldsCheck 13 12 4566 node4566 = true := by
  cega

/-- The stored value of the node `4567`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4567 : ℕ :=
  consChunk 288 0x7ffffffffffffc36bb9e869e7ffffffffffffb09179d7dd0800000000000046bcd7a72d3 <|
  consChunk 288 0x7ffffffffffffea30d0f8d3680000000000001143912c3ea80000000000001d1c0d9fe76 <|
  consChunk 288 0x80000000000000c03f2fa3e37fffffffffffff97bd08d2ed80000000000001583e7bf85d <|
  consChunk 288 0x7fffffffffffffb0333eb6aa800000000000006f9b80bcae7fffffffffffffa42ee3fbe0 <|
  consChunk 288 0x800000000000004ecb7e1aa3800000000000004bc23048b27fffffffffffff79335b9b5e <|
  consChunk 288 0x7fffffffffffffff41d76fb87fffffffffffffe38c8ce70d8000000000000007b255c523 <|
  consChunk 288 0x8000000000000014f613c7a57fffffffffffffd2cc866bd2800000000000003f4fde9728 <|
  consChunk 288 0x800000000000000c2ccab3aa7fffffffffffffeda4b4db4e8000000000000053a9ca895b <|
  consChunk 288 0x80000002ed7d87b1024f8d0b8000000346493d64a81fdf8f800000000000000e0a4b0b5f <|
  consChunk 288 0x800000007f2dc4a63af5af3980000000f7c240d93cb5359a80000001fa6012e5ecb19ac4 <|
  consChunk 288 0x800000000647a69dde4c788e800000003bd7c0c6f6f6d5e38000000057e95b4dc3beafa2 <|
  consChunk 288 0x800000000a0130f2d69041a18000000012a16eb1806506d08000000024948fe87d0f8ef0 <|
  consChunk 288 0x80000000039c687d65609d51800000000734b255c1ecbba2800000000373b8f4d0c754a3 <|
  consChunk 288 0x80000000038172f3a5ec4a24800000000029028757d3515980000000058cac2e674a228c <|
  consChunk 288 0x8000000001a0b1a710538b758000000001e0bc2101d68a588000000000a038b9ed16093c <|
  consChunk 288 0x8000000000142694d3c57cd0800000000279edf5865ebe8880000000003b0c9db0c0792d <|
  consChunk 288 0x8000000000000003ff02747e80000000000e83c43e80cd25800000000112799d4ad4957d <|
  0x800000000008d09e56cc0ecd800000000008ca8c29d2fdae80000000000000000ee021de

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4567` pass. -/
theorem node4567_first : firstCheck 4567 node4567 = true := by
  cega

/-- The fields `13` to `24` of the node `4567` pass. -/
theorem node4567_second : fieldsCheck 13 12 4567 node4567 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
