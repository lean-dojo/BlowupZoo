/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0384
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3168` to `3175` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3168` to `3175`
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

* `node3168` to `node3175`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3168_first`, `_second` to `node3175_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3168`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3168 : ℕ :=
  consChunk 288 0x800000000008ac16082358d680000000000d96ac4c6afeca7ffffffffff7ac8fa874e65d <|
  consChunk 288 0x800000000003cefe8c7d51247ffffffffffaec5f06b9c67f7ffffffffffa8dce5c7de246 <|
  consChunk 288 0x7ffffffffffd86a8ee13cd768000000000014711b1312af77ffffffffffd47dc53a2244a <|
  consChunk 288 0x800000000000cce54f74913a7ffffffffffea5d2a3f011f1800000000001ad8eccc74d5e <|
  consChunk 288 0x7fffffffffff3395c70d76f37fffffffffff40d3517b69ca800000000000fbe28b97339d <|
  consChunk 288 0x7fffffffffffa918f1f45a6d800000000000e65fe341911a8000000000000c1beb5b889b <|
  consChunk 288 0x7fffffffffffe2a60b20864b800000000000780046284da07fffffffffff7f20ada55895 <|
  consChunk 288 0x7fffffffffff952300f738407fffffffffffec62f7f13b447fffffffffff67c4930b5763 <|
  consChunk 288 0x8000005bd5c02b55b86d9820800000250c8892f13c8626e880000000000009bf2095edeb <|
  consChunk 288 0x8000000cd6f2db409e9edbd68000000e7fc2255d04e45220800000258360e1f51457c708 <|
  consChunk 288 0x80000000c787a418ba1e161e80000003ae6c871d919593c78000000727aaf899eed00c8c <|
  consChunk 288 0x80000000eb725deb8b5b34bd8000000164e1c0ad948714d580000003079a6deba07df9ff <|
  consChunk 288 0x8000000045a103208d2f8ad0800000007e95ee415616da29800000004cded5d0beb105df <|
  consChunk 288 0x80000000655892adc7304ec780000000008198a9d4d5c0c88000000050f615cead805ce5 <|
  consChunk 288 0x800000001cbdbf5b8686d94680000000200b08fffd0d2cff800000000f055c93c7347031 <|
  consChunk 288 0x8000000000cbecd6150dcb43800000002c874f56bc3c8a158000000001f4a7bfac308e9a <|
  consChunk 288 0x8000000000000f75e6ec726080000000002d7f2bbf9007d28000000016b2abe6f056faca <|
  0x8000000000455f16b2c1b5a880000000004694a2faee0d57800000000000000322a0b849

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3168` pass. -/
theorem node3168_first : firstCheck 3168 node3168 = true := by
  cega

/-- The fields `13` to `24` of the node `3168` pass. -/
theorem node3168_second : fieldsCheck 13 12 3168 node3168 = true := by
  cega

/-- The stored value of the node `3169`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3169 : ℕ :=
  consChunk 288 0x800000000008524c3cb75cdd80000000000cfed6684a99f87ffffffffff80e84988522e8 <|
  consChunk 288 0x800000000003a87eecb1e3cd7ffffffffffb24014d9feffd7ffffffffffac754e499c5e5 <|
  consChunk 288 0x7ffffffffffda038ec7975ae80000000000139b2b608e99f7ffffffffffd6668e1596147 <|
  consChunk 288 0x800000000000c58ef5feb6917ffffffffffeb5918b32d9d68000000000019bed10707746 <|
  consChunk 288 0x7fffffffffff3d141800d56a7fffffffffff487dce7cdb7d800000000000f23ec13544ba <|
  consChunk 288 0x7fffffffffffac2f90286096800000000000dcbe4efe1c7b8000000000000b9629e4bdc7 <|
  consChunk 288 0x7fffffffffffe3ec2bfb199e8000000000007328530544a67fffffffffff840f5e6d811e <|
  consChunk 288 0x7fffffffffff989a681fec407fffffffffffed11af6323967fffffffffff6ed0747b405b <|
  consChunk 288 0x800000586d75b0abd7987f0080000023a0050b81d2fb2ce8800000000000092a98d331e2 <|
  consChunk 288 0x8000000c5df5a2ee2ef9bd9c8000000dff99cf96da4c210c800000244098fa67026cf700 <|
  consChunk 288 0x80000000c0dc95ecfece95af8000000389e44996e2b6ac8680000006ed8fd28c990785b9 <|
  consChunk 288 0x80000000e1b7b1b319a1765f8000000158d105560ddbe7aa80000002ede1b655102932cb <|
  consChunk 288 0x800000004352671dd83c8b78800000007b00e46cdfe467dd800000004ac42e252d1418c2 <|
  consChunk 288 0x8000000061cbbc8fd3ac2b3a80000000007e4f52b3698a81800000004d6e8990766b54e0 <|
  consChunk 288 0x800000001bd8104ab47f5bd0800000001f0f2137a0bc5952800000000e9fcb9d6e84a973 <|
  consChunk 288 0x8000000000c9efaffdb7daf2800000002aa1789167445d3e8000000001e2fcfe6ab19b7d <|
  consChunk 288 0x8000000000000f1388a58ed6800000000029abbd4d0a826b80000000163afa4d9b82ae2c <|
  0x80000000004486fc3f22bde0800000000045b24b571cdd68800000000000000310986890

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3169` pass. -/
theorem node3169_first : firstCheck 3169 node3169 = true := by
  cega

/-- The fields `13` to `24` of the node `3169` pass. -/
theorem node3169_second : fieldsCheck 13 12 3169 node3169 = true := by
  cega

/-- The stored value of the node `3170`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3170 : ℕ :=
  consChunk 288 0x800000000007fa9f13a2f84b80000000000c6b14cd8f5b7b7ffffffffff86d7ea1cb6ba3 <|
  consChunk 288 0x80000000000382dd069121f67ffffffffffb5a332ef2aab77ffffffffffaff74b6958ca4 <|
  consChunk 288 0x7ffffffffffdb9330bba789d8000000000012ca0421123a97ffffffffffd841fa8503731 <|
  consChunk 288 0x800000000000be523c4f46917ffffffffffec4e03292a3d08000000000018abddbca1d67 <|
  consChunk 288 0x7fffffffffff46460b4f5e8d7fffffffffff4ffc2db9b536800000000000e8d28bce3a5e <|
  consChunk 288 0x7fffffffffffaf3d9b538c91800000000000d353f785ef928000000000000b16b48c1a8e <|
  consChunk 288 0x7fffffffffffe52adab118718000000000006e7620e768eb7fffffffffff88e2ed43911d <|
  consChunk 288 0x7fffffffffff9c04bd2c4d177fffffffffffedb97ec474397fffffffffff75ad208883c8 <|
  consChunk 288 0x8000005516a0ba7f09e19070800000223c35416228aec9e8800000000000089ba924b0b9 <|
  consChunk 288 0x8000000be753e758dbbdd4888000000d81ab07ce94077d2480000023032df79f2efb5688 <|
  consChunk 288 0x80000000ba469f54d4ee74bc80000003662ebf6156fcd9e880000006b44bc11b51c8dea7 <|
  consChunk 288 0x80000000d83611aae29997d3800000014cfddeb080d6e7bd80000002d487e7ec00e66acb <|
  consChunk 288 0x80000000410c31407ab1fc248000000077786d485729b12d8000000048a876630922cda1 <|
  consChunk 288 0x800000005e4aab93eb58432c80000000007b369704ebb9b8800000004a02ad030f02d550 <|
  consChunk 288 0x800000001af94b044c9e96a4800000001e16c289a61d081c800000000e390f4f0479b127 <|
  consChunk 288 0x8000000000c83417e84093d18000000028c587c999ed56de8000000001d175c162283fbd <|
  consChunk 288 0x8000000000000eb4261e775b8000000000261826fca016118000000015c3058b8bc5b18e <|
  0x800000000043a7eda4d154dd800000000044c92f8edba50c8000000000000002fee42f25

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3170` pass. -/
theorem node3170_first : firstCheck 3170 node3170 = true := by
  cega

/-- The fields `13` to `24` of the node `3170` pass. -/
theorem node3170_second : fieldsCheck 13 12 3170 node3170 = true := by
  cega

/-- The stored value of the node `3171`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3171 : ℕ :=
  consChunk 288 0x800000000007a51c9ef10eb680000000000bdb770cfb2d637ffffffffff8c97aaed9a48a <|
  consChunk 288 0x8000000000035e1f77050f427ffffffffffb8eedfec466c87ffffffffffb362572d5dbc6 <|
  consChunk 288 0x7ffffffffffdd193096080358000000000011fdce7ed32297ffffffffffda0fdb1f3de0d <|
  consChunk 288 0x800000000000b731b3d2dd8b7ffffffffffed3bd08317bcc8000000000017a034b22de45 <|
  consChunk 288 0x7fffffffffff4f2b48f125e37fffffffffff574d0a733a08800000000000df9f343ab269 <|
  consChunk 288 0x7fffffffffffb241faa0a9e6800000000000ca22c8a3a8858000000000000a9d28cb1aa5 <|
  consChunk 288 0x7fffffffffffe6620d8b89d680000000000069e97906459d7fffffffffff8d9a63f236a4 <|
  consChunk 288 0x7fffffffffff9f6161c2f2867fffffffffffee5a9b18619f7fffffffffff7c59545186fe <|
  consChunk 288 0x80000051d1fa4672fed3b4b080000020e1555d8409a74308800000000000081280b65aa1 <|
  consChunk 288 0x8000000b73273b7892131f4c8000000d06138aeeec1cc0ca80000021cb6a47eac2444ac0 <|
  consChunk 288 0x80000000b3c7e2386f9ce34780000003435242d2f39c28c2800000067bed70f542f87612 <|
  consChunk 288 0x80000000ceef760480c3ed8780000001416a745762117d8c80000002bb93c584dc21e943 <|
  consChunk 288 0x800000003ecf04bae6f7306d8000000073fd267430a77e6080000000468ca93772c60824 <|
  consChunk 288 0x800000005ad6939185b8949a800000000078497eeb37e6a48000000046b2c6601717d6d1 <|
  consChunk 288 0x800000001a214ffb30f56e0e800000001d222f1ad89ae969800000000dd15b5a41202c97 <|
  consChunk 288 0x8000000000c6b6aaa38467a18000000026f4212eeeddf2ec8000000001c0149871f282d8 <|
  consChunk 288 0x8000000000000e579deae26c800000000022c51fd63844cd80000000154adc3331fb6725 <|
  0x800000000042c28319a65b8f800000000043d9e7b8967c588000000000000002edf6030e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3171` pass. -/
theorem node3171_first : firstCheck 3171 node3171 = true := by
  cega

/-- The fields `13` to `24` of the node `3171` pass. -/
theorem node3171_second : fieldsCheck 13 12 3171 node3171 = true := by
  cega

/-- The stored value of the node `3172`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3172 : ℕ :=
  consChunk 288 0x80000000000751d06c7c8f9580000000000b5008a68136527ffffffffff922780a2e1c95 <|
  consChunk 288 0x8000000000033a4bc4d0c0377ffffffffffbc22c928dc3237ffffffffffb6b605570e3da <|
  consChunk 288 0x7ffffffffffde95558498b1c800000000001136ad55acc6f7ffffffffffdbd00d8df9e1b <|
  consChunk 288 0x800000000000b02fafcc9b2b7ffffffffffee226e7361d6080000000000169bf00e0f7ab <|
  consChunk 288 0x7fffffffffff57c3ba82bb707fffffffffff5e6f393f4420800000000000d6a5c781810d <|
  consChunk 288 0x7fffffffffffb53ba9072f6b800000000000c12c653ddb808000000000000a2927d0e688 <|
  consChunk 288 0x7fffffffffffe791bcd6419f80000000000065820c47a6e37fffffffffff9234f21ddda1 <|
  consChunk 288 0x7fffffffffffa2afc70660fa7fffffffffffeef53edd6e337fffffffffff82d40803b85c <|
  consChunk 288 0x8000004ea025129b744cd6508000001f8f979855b4a074d8800000000000078f452ca9db <|
  consChunk 288 0x8000000b01863a5fde8674ee8000000c8cee08c1bee3a3288000002099910382406dd4e8 <|
  consChunk 288 0x80000000ad6258cf97722f108000000321543eae9588404680000006448244f17aa91d6b <|
  consChunk 288 0x80000000c5e59190ca2b7a92800000013618a4495a0fe59a80000002a30b7f3bfe6bdc97 <|
  consChunk 288 0x800000003c9b77568d1a83d380000000708f9e6cda816156800000004471b9e85feab940 <|
  consChunk 288 0x800000005770923df6f9955380000000007583598a29b9f480000000437f0024863a30d4 <|
  consChunk 288 0x80000000194ffbe80d80d946800000001c31a3730bdcd8cf800000000d68e3beb8d879fb <|
  consChunk 288 0x8000000000c573dee043821980000000252dd77fa694594b8000000001aedc70dc214d60 <|
  consChunk 288 0x8000000000000dfdd006d52880000000001fb2dd89021fc08000000014d28dcfcd6f8674 <|
  0x800000000041d75013649ff8800000000042e50735c6a1878000000000000002dff86d77

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3172` pass. -/
theorem node3172_first : firstCheck 3172 node3172 = true := by
  cega

/-- The fields `13` to `24` of the node `3172` pass. -/
theorem node3172_second : fieldsCheck 13 12 3172 node3172 = true := by
  cega

/-- The stored value of the node `3173`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3173 : ℕ :=
  consChunk 288 0x80000000000700c3ab01c3c480000000000ac8d14c02c4b17ffffffffff9787831421afe <|
  consChunk 288 0x80000000000317666fe0d6287ffffffffffbf3eb29a3b6447ffffffffffb9f201e35a421 <|
  consChunk 288 0x7ffffffffffe007716c02104800000000001074bd883ee087ffffffffffdd827bbb4ba0d <|
  consChunk 288 0x800000000000a94e4782dd447ffffffffffef01d1114fcbf80000000000159f22ccf1cfc <|
  consChunk 288 0x7fffffffffff600f8697e3297fffffffffff6561c4d5b0fa800000000000cde71a3f3eaf <|
  consChunk 288 0x7fffffffffffb829b5108df9800000000000b8722afe12cc80000000000009ba56ccce15 <|
  consChunk 288 0x7fffffffffffe8b9e2ada2fe800000000000613f758e95127fffffffffff96b1eb2dcdca <|
  consChunk 288 0x7fffffffffffa5ef6cd305727fffffffffffef89a90e0fd87fffffffffff891c6bbba645 <|
  consChunk 288 0x8000004b81ae25b57ce6a8308000001e47249cd09122d5988000000000000712131cd564 <|
  consChunk 288 0x8000000a9284976442bbe11c8000000c16522e9ccd2336348000001f6dde08227b32a7b8 <|
  consChunk 288 0x80000000a717d53dac35b30e80000003003934b33dc08e50800000060e16580d1d8858e3 <|
  consChunk 288 0x80000000bd19d38a41bffbdf800000012b0a045aec787518800000028af4b3485976261a <|
  consChunk 288 0x800000003a721182e45b7e02800000006d3054affa41e95c80000000425893626d2af895 <|
  consChunk 288 0x800000005419aee9905524aa800000000072dfbd791291e48000000040676a763adb4fe2 <|
  consChunk 288 0x80000000188528300c9fe943800000001b455684d1faf3aa800000000cffdc846904d295 <|
  consChunk 288 0x8000000000c4680b82c7e9808000000023732c27b812b37180000000019dd0902d609e64 <|
  consChunk 288 0x8000000000000da69dd4d81580000000001ce11c249b0c5a80000000145a2ad66ac9f7bb <|
  0x800000000040e6e345e58f29800000000041eb1c87f4f7298000000000000002dbd824fc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3173` pass. -/
theorem node3173_first : firstCheck 3173 node3173 = true := by
  cega

/-- The fields `13` to `24` of the node `3173` pass. -/
theorem node3173_second : fieldsCheck 13 12 3173 node3173 = true := by
  cega

/-- The stored value of the node `3174`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3174 : ℕ :=
  consChunk 288 0x800000000006b1fd4ddf08f480000000000a45d52260561b7ffffffffff9cb7ea9ed42f5 <|
  consChunk 288 0x800000000002f572ffefad637ffffffffffc242756b14bdd7ffffffffffbd160f97b3d31 <|
  consChunk 288 0x7ffffffffffe16f60529c446800000000000fb81650f89e07ffffffffffdf271b09a9682 <|
  consChunk 288 0x800000000000a28f583f4a047ffffffffffefd9f2751aa748000000000014a9d92f8f705 <|
  consChunk 288 0x7fffffffffff680f0c673ffd7fffffffffff6c23eae4e0f9800000000000c563cbc8ee70 <|
  consChunk 288 0x7fffffffffffbb0b40bc9730800000000000aff535d0316480000000000009505f4f84cb <|
  consChunk 288 0x7fffffffffffe9da7ab7e4998000000000005d213bcf535c7fffffffffff9b10c4378faf <|
  consChunk 288 0x7fffffffffffa91fe107eb2a7ffffffffffff0181c1109c57fffffffffff8f31e4823aac <|
  consChunk 288 0x80000048770d74df86ff47408000001d081bf15a12c344b0800000000000069afe8d5a4d <|
  consChunk 288 0x8000000a26333232075311f28000000ba254b7da10e5d5a48000001e48861e64e751f140 <|
  consChunk 288 0x80000000a0ea017a52eb220c80000002e004c5b1c75df34f80000005d8b48212d0739075 <|
  consChunk 288 0x80000000b48d69b1f8ac444580000001203fe465a56b6c5d8000000273546fdd19eabc59 <|
  consChunk 288 0x8000000038534e764eb4611f8000000069dfba22541a69b8800000004042176edb4ae32b <|
  consChunk 288 0x8000000050d2da6627b5abd68000000000705a887e6ea3e6800000003d6bfca994749545 <|
  consChunk 288 0x8000000017c0ab556d6da29d800000001a5d79bdb842a7d8800000000c96798016bec815 <|
  consChunk 288 0x8000000000c38f6cf1329a548000000021c48f7a6e61c34080000000018cf48d745cee5d <|
  consChunk 288 0x8000000000000d51ea1a9c5480000000001a4f267430c8bb8000000013e1c49b9e9bd2b7 <|
  0x80000000003ff1c63c89e371800000000040ecb112dcb8a28000000000000002d77fa17f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3174` pass. -/
theorem node3174_first : firstCheck 3174 node3174 = true := by
  cega

/-- The fields `13` to `24` of the node `3174` pass. -/
theorem node3174_second : fieldsCheck 13 12 3174 node3174 = true := by
  cega

/-- The stored value of the node `3175`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3175 : ℕ :=
  consChunk 288 0x80000000000665822fc45e1b800000000009c71500e633a37ffffffffffa1b90d9c95729 <|
  consChunk 288 0x800000000002d47412ad9f5a7ffffffffffc52dfe9fc32f07ffffffffffc0220698e844a <|
  consChunk 288 0x7ffffffffffe2cd07d1c3087800000000000f00c9903511a7ffffffffffe0bdeb938026b <|
  consChunk 288 0x8000000000009bf4873ac40d7fffffffffff0aad2593f0518000000000013bc1923e770d <|
  consChunk 288 0x7fffffffffff6fc2dfb33bcc7fffffffffff72b518f0f6b1800000000000bd1c49234292 <|
  consChunk 288 0x7fffffffffffbddf817302c5800000000000a7b663469ffe80000000000008eaefb2b908 <|
  consChunk 288 0x7fffffffffffeaf381d7f08f8000000000005926d3fad4c27fffffffffff9f5111ef04b9 <|
  consChunk 288 0x7fffffffffffac40bed6585a7ffffffffffff0a0dca4f2a47fffffffffff9514095f2e03 <|
  consChunk 288 0x8000004580a6a30283ac92b08000001bd29465ebb4bb89b8800000000000062a13778f41 <|
  consChunk 288 0x80000009bca02e9002ec6cc08000000b3107839a106b1cc28000001d29b7285b5259b938 <|
  consChunk 288 0x800000009ada5f880f9fdc4980000002c0b9bb0cd1b3be5280000005a4665ec52c80086a <|
  consChunk 288 0x80000000ac4142bad47516cb8000000115bb512dbda0d7ad800000025c2f360e3a2337a5 <|
  consChunk 288 0x80000000363f9c5f47a5535880000000669e31b30e20fbfb800000003e2f1e139fa9e6da <|
  consChunk 288 0x800000004d9cef159787475580000000006defde950e1f5b800000003a8c96e5e75ffa4e <|
  consChunk 288 0x8000000017025972c161194380000000197a391e49b4c5cf800000000c2cee209edcd272 <|
  consChunk 288 0x8000000000c2e6293a8ba831800000002022610511f6b7ad80000000017c4c48cdff6c45 <|
  consChunk 288 0x8000000000000cff98fc3ac5800000000017fbdeeff0f0f88000000013696d4e25317494 <|
  0x80000000003ef87db307df6180000000003fea495e3538798000000000000002d2f0f6f0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3175` pass. -/
theorem node3175_first : firstCheck 3175 node3175 = true := by
  cega

/-- The fields `13` to `24` of the node `3175` pass. -/
theorem node3175_second : fieldsCheck 13 12 3175 node3175 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
