/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0619
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5048` to `5055` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5048` to `5055`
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

* `node5048` to `node5055`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5048_first`, `_second` to `node5055_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5048`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5048 : ℕ :=
  consChunk 288 0x8000000000000d1d726928fc80000000000037098c773b237fffffffffffca3691293dc4 <|
  consChunk 288 0x80000000000006d3d4070ebe7ffffffffffff233f604352d7ffffffffffff1f9db2301ee <|
  consChunk 288 0x7ffffffffffffc113bd5dd0c80000000000003134d0a27187ffffffffffff73d6e84931e <|
  consChunk 288 0x80000000000001bb8ae810477ffffffffffffe5e05858ae580000000000005eceddfa2c0 <|
  consChunk 288 0x7fffffffffffff0a5f1ed9b27ffffffffffffe32808a983280000000000003b9ae7da217 <|
  consChunk 288 0x7ffffffffffffe8c881328fa800000000000025ca29f2213800000000000006c752a32bf <|
  consChunk 288 0x7fffffffffffffacab7b941d80000000000000af9dffcd667ffffffffffffec3a9969cce <|
  consChunk 288 0x7fffffffffffff3b44d0fd757ffffffffffffffbcc66199b7ffffffffffffe543e3eece7 <|
  consChunk 288 0x80000000004cc486586848bb80000000062111d73186fa1a800000000000002651991ef9 <|
  consChunk 288 0x80000000004d79bb90043fa480000000000c9e3376a345508000000000ab079c94de82ba <|
  consChunk 288 0x80000000000cad62d3cf7bc28000000000364e9f466038a68000000000089210f23ff74e <|
  consChunk 288 0x800000000003a51804f1f57d800000000014cf9107516ca2800000000002fe2eb14afe13 <|
  consChunk 288 0x80000000000088ca93263e5b8000000000146a8fba2cb8b08000000000064d3d5b2fd9a4 <|
  consChunk 288 0x8000000000016ce5cdeb42e98000000000034c3beaf8fa63800000000004a4902a0f90ba <|
  consChunk 288 0x800000000002063500d9cdab8000000000006fbab7a4f2be80000000000828904cb958a4 <|
  consChunk 288 0x800000000003b2a01ff431dc80000000000195f4f91d7a8080000000000190a739118076 <|
  consChunk 288 0x800000000000061c7931fd0e800000000003f8f0298f7c048000000000003f6d35f5b132 <|
  0x800000000000d96c4f3c9e3e800000000001af37a680656c8000000000000001cd1a5e2a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5048` pass. -/
theorem node5048_first : firstCheck 5048 node5048 = true := by
  cega

/-- The fields `13` to `24` of the node `5048` pass. -/
theorem node5048_second : fieldsCheck 13 12 5048 node5048 = true := by
  cega

/-- The stored value of the node `5049`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5049 : ℕ :=
  consChunk 288 0x8000000000000ca7d9c273eb80000000000034fcef8c318c7fffffffffffcc12326c4909 <|
  consChunk 288 0x80000000000006936304aa1b7ffffffffffff2b34da01abd7ffffffffffff27de8906767 <|
  consChunk 288 0x7ffffffffffffc37004c0a3580000000000002f44acd8c347ffffffffffff78d01639004 <|
  consChunk 288 0x80000000000001ad14f4b27f7ffffffffffffe70d09840d380000000000005b820f4496f <|
  consChunk 288 0x7fffffffffffff180312f1537ffffffffffffe42b3844133800000000000039a3bfa5742 <|
  consChunk 288 0x7ffffffffffffe970e041328800000000000024968b440778000000000000067efb77665 <|
  consChunk 288 0x7fffffffffffffb1c00f9db380000000000000a478fba4fd7ffffffffffffece72d7d022 <|
  consChunk 288 0x7fffffffffffff45fab0193b7ffffffffffffffc0be9ea007ffffffffffffe60139beaf1 <|
  consChunk 288 0x80000000004acee1b80c6008800000000620ed5adafc65048000000000000027303f4585 <|
  consChunk 288 0x8000000000470e9bcdbc3fad80000000000c4390145e859380000000009cada7f175ccf6 <|
  consChunk 288 0x80000000000c393b3359295f80000000003281fe506ae62280000000000854d09b208c77 <|
  consChunk 288 0x800000000003b427493164638000000000138983ad00f673800000000002f4d077137756 <|
  consChunk 288 0x80000000000081f499da4aa780000000001344636309551d800000000005f1dafdee0a06 <|
  consChunk 288 0x8000000000016370804288ca8000000000030f359e0f3c23800000000004a8e0503df53e <|
  consChunk 288 0x8000000000021553ebb49cbf8000000000006a2dad39d105800000000007cbf154a8848f <|
  consChunk 288 0x80000000000377d75fb874d280000000000192530b72ea258000000000016ec77acb1bc9 <|
  consChunk 288 0x80000000000005e12a991cb6800000000003cd20d7aa543180000000000046253d296f32 <|
  0x800000000000dbd4eab508ba800000000001a8f8f7c1fb138000000000000001c2b5afe4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5049` pass. -/
theorem node5049_first : firstCheck 5049 node5049 = true := by
  cega

/-- The fields `13` to `24` of the node `5049` pass. -/
theorem node5049_second : fieldsCheck 13 12 5049 node5049 = true := by
  cega

/-- The stored value of the node `5050`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5050 : ℕ :=
  consChunk 288 0x8000000000000c35b9ab367d8000000000003304656170407fffffffffffcddc2aad65f3 <|
  consChunk 288 0x80000000000006551dd5e6d77ffffffffffff32e2ea9b0bf7ffffffffffff2fd3be9dfa2 <|
  consChunk 288 0x7ffffffffffffc5b843bed5e80000000000002d686489bb27ffffffffffff7d9cf647476 <|
  consChunk 288 0x800000000000019f29656da47ffffffffffffe82f46eb9c580000000000005852c3fd0e2 <|
  consChunk 288 0x7fffffffffffff2512b955cf7ffffffffffffe5254a25b18800000000000037bc90b7892 <|
  consChunk 288 0x7ffffffffffffea15612d9948000000000000236cafc593380000000000000638bf22b6f <|
  consChunk 288 0x7fffffffffffffb69fd9b6268000000000000099dda57cbe7ffffffffffffed8df62da91 <|
  consChunk 288 0x7fffffffffffff502ff870397ffffffffffffffc3906cad57ffffffffffffe6b9fecb85a <|
  consChunk 288 0x8000000000493821ba9711748000000006203f083403767a8000000000000027e64943b1 <|
  consChunk 288 0x8000000000417c90d9e6cfdb80000000000be53fd6c1be8d8000000000903f0fa239d8c9 <|
  consChunk 288 0x80000000000bc67f8da818b380000000002f24b7ffd70ab180000000000811aa69ca5b0e <|
  consChunk 288 0x800000000003bceda798c85d80000000001266de470e54bf800000000002e791239fbd40 <|
  consChunk 288 0x8000000000007c0808ac81a380000000001238ee1c125afb8000000000059d84b35a71e5 <|
  consChunk 288 0x8000000000015ba17b53ffb7800000000002d7c60fdceb90800000000004a8396fffca54 <|
  consChunk 288 0x80000000000221be0e74b4f4800000000000654b7a1e39fb80000000000775544e5dd260 <|
  consChunk 288 0x8000000000034138b30a8f898000000000018f5536fbaf8b80000000000150a7e4cef73b <|
  consChunk 288 0x80000000000005a8745a88cc800000000003a38d4f3914518000000000004cb125a4c7c8 <|
  0x800000000000de3946756960800000000001a2e3ee90803a8000000000000001b89f3a7b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5050` pass. -/
theorem node5050_first : firstCheck 5050 node5050 = true := by
  cega

/-- The fields `13` to `24` of the node `5050` pass. -/
theorem node5050_second : fieldsCheck 13 12 5050 node5050 = true := by
  cega

/-- The stored value of the node `5051`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5051 : ℕ :=
  consChunk 288 0x8000000000000bc727d526f5800000000000311f71bb2a4d7fffffffffffcf94f289f51d <|
  consChunk 288 0x8000000000000619068f89b97ffffffffffff3a4a628d8037ffffffffffff377e29f3dc9 <|
  consChunk 288 0x7ffffffffffffc7ec48165a580000000000002b9f8f2a96c7ffffffffffff823e24e595f <|
  consChunk 288 0x8000000000000191c50b268b7ffffffffffffe946dba7725800000000000055407aff2d0 <|
  consChunk 288 0x7fffffffffffff318e84b6707ffffffffffffe61659621ad800000000000035e52e9652e <|
  consChunk 288 0x7ffffffffffffeab5f65e1418000000000000224c88d90fd800000000000005f4a553082 <|
  consChunk 288 0x7fffffffffffffbb4b03060f800000000000008fc92135107ffffffffffffee2f02142e9 <|
  consChunk 288 0x7fffffffffffff59e821c2117ffffffffffffffc55e0457a7ffffffffffffe76e1aa5a1a <|
  consChunk 288 0x800000000047e3df394d621a80000000061efa120b1fe6c7800000000000002877a5ac98 <|
  consChunk 288 0x80000000003c9fa3f2be4fb080000000000b84227c765810800000000085696cf0f5bb72 <|
  consChunk 288 0x80000000000b55ec318dc85f80000000002c261a29299937800000000007ca3413540bc4 <|
  consChunk 288 0x800000000003c01d95ea66c08000000000116267b6d429a4800000000002d7133130aeee <|
  consChunk 288 0x80000000000076da4520f54c80000000001144d22111e53b8000000000054fa110a75184 <|
  consChunk 288 0x8000000000015525dad01f5b800000000002a5494d3a4be2800000000004a34ecd37f67d <|
  consChunk 288 0x8000000000022bab1170b7c680000000000060f6a827a8b8800000000007242deffa3a98 <|
  consChunk 288 0x8000000000030e700cac711c8000000000018cce717502b380000000000135c9a2caa495 <|
  consChunk 288 0x800000000000057236b913b08000000000037c11169c46eb80000000000052f4feb8ad76 <|
  0x800000000000e09951ea935d8000000000019cf722602eb98000000000000001aed4416a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5051` pass. -/
theorem node5051_first : firstCheck 5051 node5051 = true := by
  cega

/-- The fields `13` to `24` of the node `5051` pass. -/
theorem node5051_second : fieldsCheck 13 12 5051 node5051 = true := by
  cega

/-- The stored value of the node `5052`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5052 : ℕ :=
  consChunk 288 0x8000000000000b5c312c6a9d8000000000002f4d8ce2e3127fffffffffffd13d085620a2 <|
  consChunk 288 0x80000000000005df1ba2dc177ffffffffffff416c55df6477ffffffffffff3edef621a77 <|
  consChunk 288 0x7ffffffffffffca0c0285203800000000000029e9b56c5fe7ffffffffffff86b45f91472 <|
  consChunk 288 0x8000000000000184e48bf7187ffffffffffffea53a81b94a8000000000000524aa2b735c <|
  consChunk 288 0x7fffffffffffff3d77a49d5a7ffffffffffffe6fe8ca04218000000000000341d62ed6eb <|
  consChunk 288 0x7ffffffffffffeb5293f97d180000000000002135fd77712800000000000005b2af2247c <|
  consChunk 288 0x7fffffffffffffbfc22c5a4f80000000000000863837949d7ffffffffffffeeca6740288 <|
  consChunk 288 0x7fffffffffffff6326ef88a67ffffffffffffffc64a095187ffffffffffffe81d7d387e3 <|
  consChunk 288 0x800000000046bf9eb867f58680000000061d1b4edf7ec0598000000000000028e7e3454a <|
  consChunk 288 0x8000000000385a415887fc6c80000000000b217d674e5f3780000000007be93b0f18751c <|
  consChunk 288 0x80000000000ae8160000a7fd800000000029782239f8b7ee8000000000077ffa5b36a5d9 <|
  consChunk 288 0x800000000003be7372c5158380000000001077b3711f4b32800000000002c4043cf8ccad <|
  consChunk 288 0x8000000000007249360f52de8000000000106525b33a69ee80000000000507a0ade2e5c1 <|
  consChunk 288 0x8000000000014fb8288f223b8000000000027731e0eea8878000000000049aca34ef2a7a <|
  consChunk 288 0x80000000000233567985240e8000000000005d174506fb30800000000006d7fe2c8cac9e <|
  consChunk 288 0x800000000002df2f1368179d8000000000018a9918207d938000000000011dc148e098ec <|
  consChunk 288 0x800000000000053e536d0550800000000003568aea05d03c80000000000058dec2762ec2 <|
  0x800000000000e2f505d3d35d80000000000197314448c4c08000000000000001a55220f8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5052` pass. -/
theorem node5052_first : firstCheck 5052 node5052 = true := by
  cega

/-- The fields `13` to `24` of the node `5052` pass. -/
theorem node5052_second : fieldsCheck 13 12 5052 node5052 = true := by
  cega

/-- The stored value of the node `5053`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5053 : ℕ :=
  consChunk 288 0x8000000000000af4daf9fa508000000000002d8e269bbc7a7fffffffffffd2d4eeac1325 <|
  consChunk 288 0x80000000000005a75866c0ac7ffffffffffff484a1169ec57ffffffffffff45f7927e8fd <|
  consChunk 288 0x7ffffffffffffcc1782dfc1380000000000002846547ec397ffffffffffff8b007f72a40 <|
  consChunk 288 0x800000000000017884652e8e7ffffffffffffeb55a001b3d80000000000004f709c1c9e7 <|
  consChunk 288 0x7fffffffffffff48cfed891a7ffffffffffffe7de13d3fdc80000000000003264eed5621 <|
  consChunk 288 0x7ffffffffffffebeb309ac7e80000000000002028eb93eed80000000000000572d8915df <|
  consChunk 288 0x7fffffffffffffc40655b26d800000000000007d2769a9f17ffffffffffffef6041cf660 <|
  consChunk 288 0x7fffffffffffff6bf05ce5687ffffffffffffffc67656a097ffffffffffffe8c81e007b1 <|
  consChunk 288 0x800000000045bf85748e9a9880000000061aa62b683be36c80000000000000293a345eb9 <|
  consChunk 288 0x80000000003493fa4d30ba8b80000000000abeb95a61e33980000000007386ebc091f4ad <|
  consChunk 288 0x80000000000a7d7060a467258000000000270f0011f7a1b7800000000007346eace45cfc <|
  consChunk 288 0x800000000003b8ad89abab9f80000000000fa2fba3595c6b800000000002af119440a6f9 <|
  consChunk 288 0x8000000000006e396318812580000000000f97601002fbcf800000000004c4fdf329ac3c <|
  consChunk 288 0x8000000000014b1d81c7a53b8000000000024d0585f312bb8000000000048f4a88f01312 <|
  consChunk 288 0x80000000000238fd4a0a74208000000000005999d0bf4e29800000000006904eac7f84ee <|
  consChunk 288 0x800000000002b32d041add9080000000000188957effa37280000000000108338653e00b <|
  consChunk 288 0x800000000000050cad9a798c80000000000332dc76380cbc8000000000005e63d72a99f2 <|
  0x800000000000e54c48b7d30b8000000000019190f219396f80000000000000019c164dcd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5053` pass. -/
theorem node5053_first : firstCheck 5053 node5053 = true := by
  cega

/-- The fields `13` to `24` of the node `5053` pass. -/
theorem node5053_second : fieldsCheck 13 12 5053 node5053 = true := by
  cega

/-- The stored value of the node `5054`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5054 : ℕ :=
  consChunk 288 0x8000000000000a9123b4c7df8000000000002be0a88807fb7fffffffffffd45d2b5e69d3 <|
  consChunk 288 0x8000000000000571b56cc7957ffffffffffff4ee513f718e7ffffffffffff4cc9a72da69 <|
  consChunk 288 0x7ffffffffffffce0ef687c27800000000000026b4e00fd707ffffffffffff8f2376a6683 <|
  consChunk 288 0x800000000000016ca0ddd1ad7ffffffffffffec4cca171a480000000000004cb1bbae8af <|
  consChunk 288 0x7fffffffffffff5399d4b6647ffffffffffffe8b52638141800000000000030bb8aefd15 <|
  consChunk 288 0x7ffffffffffffec7fc68d7af80000000000001f2528bb213800000000000005351a69cc6 <|
  consChunk 288 0x7fffffffffffffc818c01542800000000000007492f746087ffffffffffffeff0b2a7d68 <|
  consChunk 288 0x7fffffffffffff74488c7d8b7ffffffffffffffc602aaf497ffffffffffffe96dfbc82e7 <|
  consChunk 288 0x800000000044dc073d739cff800000000617a25e05834a0e800000000000002971778897 <|
  consChunk 288 0x80000000003138932d7e04f680000000000a5d343feaabeb80000000006c14a95917ed23 <|
  consChunk 288 0x80000000000a165188fb4828800000000024e0b94153e628800000000006e8d96c87cea5 <|
  consChunk 288 0x800000000003af84b2dadc1080000000000ee107501070d680000000000298dee46774ae <|
  consChunk 288 0x8000000000006a94891c0bf880000000000ed94c896d9bcd800000000004873caacb0e64 <|
  consChunk 288 0x8000000000014723c12cb1f1800000000002265a21f4575e8000000000048161d6fcc8a2 <|
  consChunk 288 0x8000000000023cdbd57d577d800000000000566e627178b98000000000064cb28fe11999 <|
  consChunk 288 0x8000000000028a26aaf823cc80000000000186a909b3ee4f800000000000f4d25bda0b16 <|
  consChunk 288 0x80000000000004dd29c6823680000000000310e9fef8718a800000000000637f1a55e157 <|
  0x800000000000e79f13aef4c58000000000018c14ed4b90ae8000000000000001931e5471

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5054` pass. -/
theorem node5054_first : firstCheck 5054 node5054 = true := by
  cega

/-- The fields `13` to `24` of the node `5054` pass. -/
theorem node5054_second : fieldsCheck 13 12 5054 node5054 = true := by
  cega

/-- The stored value of the node `5055`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5055 : ℕ :=
  consChunk 288 0x8000000000000a3103a486c08000000000002a4478170a007fffffffffffd5d646a4440e <|
  consChunk 288 0x800000000000053e28b80e8b7ffffffffffff553f099d3137ffffffffffff53570cc7238 <|
  consChunk 288 0x7ffffffffffffcff2a8008d980000000000002534c37dddd7ffffffffffff931e4f1af37 <|
  consChunk 288 0x800000000000016135f393b47ffffffffffffed39408a9ab80000000000004a0d4940eb5 <|
  consChunk 288 0x7fffffffffffff5dd87637c47ffffffffffffe984008395980000000000002f20e6da410 <|
  consChunk 288 0x7ffffffffffffed10552f95b80000000000001e2a82511e3800000000000004f96c2a3d0 <|
  consChunk 288 0x7fffffffffffffcbface77db800000000000006c76dd478d7fffffffffffff07bde510cb <|
  consChunk 288 0x7fffffffffffff7c33bbd95c7ffffffffffffffc50b6f7347ffffffffffffea0f1c9f6a9 <|
  consChunk 288 0x800000000044104941f67bcd8000000006141a29d3f71113800000000000002990441d6a <|
  consChunk 288 0x80000000002e374b3d30ba06800000000009fe2193a5bca38000000000656c9d60143cef <|
  consChunk 288 0x800000000009b2f57dd0a2b3800000000022e4e4701bb4308000000000069e4fcc5a4baf <|
  consChunk 288 0x800000000003a3a55fb240ef80000000000e2f1932e03dee80000000000281fe8b56ffdb <|
  consChunk 288 0x800000000000674883fdbccc80000000000e29020ace0d248000000000044de9a5ba32f3 <|
  consChunk 288 0x80000000000143a071ebc43680000000000202d31a95230d800000000004719312e7cefd <|
  consChunk 288 0x8000000000023f2ba9aef0f78000000000005387f6f5e2eb8000000000060cc70c1d6b35 <|
  consChunk 288 0x80000000000263de615d58dd80000000000184bdaf90c127800000000000e35ad118bb5f <|
  consChunk 288 0x80000000000004afadcb5c1c800000000002f099fa94c93a800000000000682f528fcf1a <|
  0x800000000000e9ed562c673380000000000186bbf654538980000000000000018a67d8c1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5055` pass. -/
theorem node5055_first : firstCheck 5055 node5055 = true := by
  cega

/-- The fields `13` to `24` of the node `5055` pass. -/
theorem node5055_second : fieldsCheck 13 12 5055 node5055 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
