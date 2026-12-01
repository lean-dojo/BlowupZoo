/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0073
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `680` to `687` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `680` to `687`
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

* `node0680` to `node0687`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0680_first`, `_second` to `node0687_first`, `_second`: the two tests of a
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

/-- The stored value of the node `680`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0680 : ℕ :=
  consChunk 288 0x80000000000002178503fb4680000000000003d5489c46b8800000000000031a2523d783 <|
  consChunk 288 0x80000000000001c3753c258b7fffffffffffff42934e568680000000000001d9d00989c3 <|
  consChunk 288 0x800000000000004f8ee0756d7fffffffffffff918b55e25a80000000000000b035a2fff7 <|
  consChunk 288 0x7fffffffffffffc43672aa3c800000000000002c6d033eb580000000000001609834aedc <|
  consChunk 288 0x7fffffffffffff44e47adcaf7fffffffffffffeac62e83d07fffffffffffff49d395df4d <|
  consChunk 288 0x7fffffffffffffb37a319e8580000000000000364eaea3437fffffffffffffb414ddebff <|
  consChunk 288 0x7fffffffffffff9f98a0c15d7fffffffffffff5ac623a0837fffffffffffffe8c35db4df <|
  consChunk 288 0x7fffffffffffffbfbf8e7e578000000000000073b2da7b307fffffffffffffcee3d9183b <|
  consChunk 288 0x80000000008c2c47983118df8000000003a9d75b1193f1dc7fffffffffffffac744d1ce8 <|
  consChunk 288 0x80000000000b112e80b304e58000000000f24a55e2e136ea80000000007f6801dd1a3bac <|
  consChunk 288 0x80000000001205812f17ad328000000000273ece943c79a480000000005d2f7021910b10 <|
  consChunk 288 0x80000000000a8ffdd2bce7d880000000004158fe6157335d80000000000ed083e1d3d1fe <|
  consChunk 288 0x8000000000014214ffb6721d80000000001da842bd312f068000000000056a1aa24cf41e <|
  consChunk 288 0x80000000000e40f849029a1e800000000005891bbc6c9e7280000000001ffff7404adec6 <|
  consChunk 288 0x8000000000189ee324cc5817800000000006ab442927705280000000000428ebcfe5503c <|
  consChunk 288 0x80000000000a129334c39cbe80000000000976fe050ae504800000000006b80eac7078f8 <|
  consChunk 288 0x8000000000000034ba75b412800000000006163b68e077ca80000000000651f73cb13f44 <|
  0x800000000000a5bf67da34e48000000000008f38edff4d9580000000000000003af9d145

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `680` pass. -/
theorem node0680_first : firstCheck 680 node0680 = true := by
  cega

/-- The fields `13` to `24` of the node `680` pass. -/
theorem node0680_second : fieldsCheck 13 12 680 node0680 = true := by
  cega

/-- The stored value of the node `681`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0681 : ℕ :=
  consChunk 288 0x8000000000000219d1e0c84980000000000003e90c9a025e800000000000031b71dd4e6b <|
  consChunk 288 0x80000000000001c5acc22b147fffffffffffff38bae3cb9b80000000000001ddc85b28fb <|
  consChunk 288 0x80000000000000489c5610b87fffffffffffff908af18ba080000000000000b60e0644df <|
  consChunk 288 0x7fffffffffffffc1dee77586800000000000003375ee9dbb8000000000000164a9f84428 <|
  consChunk 288 0x7fffffffffffff3de74e77097fffffffffffffeae0c32ab47fffffffffffff4d431a75a4 <|
  consChunk 288 0x7fffffffffffffb94838ee938000000000000033fc5608ee7fffffffffffffb2aa73d58c <|
  consChunk 288 0x7fffffffffffffa25de36e897fffffffffffff586bb0b5587fffffffffffffe77e9d6ec9 <|
  consChunk 288 0x7fffffffffffffc22e4f99e280000000000000784be83e187fffffffffffffc9164e69d2 <|
  consChunk 288 0x80000000008e38b6d1158a638000000003a9870e21c942047fffffffffffffb03e18feb8 <|
  consChunk 288 0x80000000000bd99dc869cd1f8000000000f37027799a449480000000007d38296d660a94 <|
  consChunk 288 0x8000000000121ec2284410fc800000000028c3679ca70d2d80000000005bcb1f68aa20bc <|
  consChunk 288 0x80000000000b4d67b36f5eaf80000000004163d86bcfecca80000000000dd6931ebd10a2 <|
  consChunk 288 0x800000000001424172369fe080000000001c54dd10d9f746800000000005aee8b6fbac24 <|
  consChunk 288 0x80000000000e5b16f853c8078000000000059426bfbc60cf8000000000211781861512cc <|
  consChunk 288 0x800000000018b695f79eafb5800000000006b535b22e54638000000000038b571f7ce06f <|
  consChunk 288 0x80000000000a889dbd2725d8800000000009de27c26d920480000000000648b3e7e92533 <|
  consChunk 288 0x8000000000000035f1d5574e80000000000599118721d2f18000000000064bbb77813100 <|
  0x800000000000a6253e18b2b28000000000008f3d62343cb180000000000000003b89e657

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `681` pass. -/
theorem node0681_first : firstCheck 681 node0681 = true := by
  cega

/-- The fields `13` to `24` of the node `681` pass. -/
theorem node0681_second : fieldsCheck 13 12 681 node0681 = true := by
  cega

/-- The stored value of the node `682`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0682 : ℕ :=
  consChunk 288 0x800000000000021c211980b080000000000003fd3ba3dacc800000000000031c946c00ca <|
  consChunk 288 0x80000000000001c7d020a71a7fffffffffffff2eb07585ca80000000000001e1af40a36b <|
  consChunk 288 0x800000000000004172e1e8557fffffffffffff8f9a725f6580000000000000bbe0f8bc82 <|
  consChunk 288 0x7fffffffffffffbfa00c479b800000000000003a93e925968000000000000168977c2220 <|
  consChunk 288 0x7fffffffffffff36f6b1e5087fffffffffffffeafab09db77fffffffffffff50f6593121 <|
  consChunk 288 0x7fffffffffffffbf3f376dab8000000000000031815d3c4d7fffffffffffffb15bfe9f39 <|
  consChunk 288 0x7fffffffffffffa54e993b147fffffffffffff56573ab2007fffffffffffffe63485f102 <|
  consChunk 288 0x7fffffffffffffc4da794a87800000000000007cc428a0527fffffffffffffc33c872acd <|
  consChunk 288 0x8000000000904abe13a0661d8000000003a939d521fee45f7fffffffffffffb4408b03d5 <|
  consChunk 288 0x80000000000cb06fb26844958000000000f48bc32c9c962680000000007b0c469eb18d87 <|
  consChunk 288 0x800000000012356eb227254f80000000002a48c65cd83a3e80000000005a5eca3d40f0aa <|
  consChunk 288 0x80000000000c187e285547348000000000415c2e2aca5bdf80000000000cea453941f583 <|
  consChunk 288 0x8000000000014293c2f862af80000000001afee651243dc1800000000005f2944cf0feaf <|
  consChunk 288 0x80000000000e7731878e112d8000000000059d3fa80a924f8000000000222b3e6d9eab4c <|
  consChunk 288 0x800000000018bdc452df6a5c800000000006bf63a4a504de800000000002fbe82a446b4b <|
  consChunk 288 0x80000000000afa55e18d3c4d80000000000a4b40629d3669800000000005daea7d78c4da <|
  consChunk 288 0x80000000000000373150dc648000000000051fbc70194050800000000006473a297f5971 <|
  0x800000000000a68b760e09a58000000000008f41fdf773de80000000000000003c1aa483

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `682` pass. -/
theorem node0682_first : firstCheck 682 node0682 = true := by
  cega

/-- The fields `13` to `24` of the node `682` pass. -/
theorem node0682_second : fieldsCheck 13 12 682 node0682 = true := by
  cega

/-- The stored value of the node `683`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0683 : ℕ :=
  consChunk 288 0x800000000000021e715c52028000000000000411d6cfa20b800000000000031d8c605f08 <|
  consChunk 288 0x80000000000001c9ddce55af7fffffffffffff2474a2633a80000000000001e5851f4740 <|
  consChunk 288 0x800000000000003a135718c27fffffffffffff8eba240ab080000000000000c1ae608742 <|
  consChunk 288 0x7fffffffffffffbd7ac9ffc28000000000000041c62b4b97800000000000016c5ea0b327 <|
  consChunk 288 0x7fffffffffffff30158c39247fffffffffffffeb13aebcb07fffffffffffff54ed124993 <|
  consChunk 288 0x7fffffffffffffc55dd33ba9800000000000002edda5a4157fffffffffffffb02a9ee9c0 <|
  consChunk 288 0x7fffffffffffffa869eac7d47fffffffffffff548aeeffa37fffffffffffffe4e5157e79 <|
  consChunk 288 0x7fffffffffffffc7c3a78e7a800000000000008118a20b637fffffffffffffbd59970c1d <|
  consChunk 288 0x80000000009261b4b628a4798000000003a8f1c868161d537fffffffffffffb87ab2febb <|
  consChunk 288 0x80000000000d95861e1f6e058000000000f59df627518b40800000000078e3b36078d83e <|
  consChunk 288 0x800000000012498a400fbf7280000000002bcea08273c7d2800000000058ea53bd5be626 <|
  consChunk 288 0x80000000000cf0e5eae7650880000000004141b628de2fa380000000000c0c4031d20222 <|
  consChunk 288 0x800000000001430b0c576623800000000019a798f3299b6780000000000634e66cdbf9af <|
  consChunk 288 0x80000000000e959a16d43572800000000005a45311b8fbbd8000000000233a05210c287c <|
  consChunk 288 0x800000000018b45d06486278800000000006c9cbb3f5b5d58000000000027afd5f36ab9e <|
  consChunk 288 0x80000000000b66de6eb5158680000000000abdc19ab81d1c8000000000056f3df1347ad2 <|
  consChunk 288 0x80000000000000387925084b800000000004ab0483856653800000000006450f4838ec2c <|
  0x800000000000a6f2116bbc688000000000008f4701b6f57480000000000000003cb397c4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `683` pass. -/
theorem node0683_first : firstCheck 683 node0683 = true := by
  cega

/-- The fields `13` to `24` of the node `683` pass. -/
theorem node0683_second : fieldsCheck 13 12 683 node0683 = true := by
  cega

/-- The stored value of the node `684`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0684 : ℕ :=
  consChunk 288 0x8000000000000220c11e13768000000000000426df10f2df800000000000031e59786514 <|
  consChunk 288 0x80000000000001cbd417538c7fffffffffffff1a083892c480000000000001e94a858acf <|
  consChunk 288 0x80000000000000327eb6c8747fffffffffffff8dea469cd680000000000000c7764309d4 <|
  consChunk 288 0x7fffffffffffffbb6ff8973a80000000000000490bfa1b44800000000000016ffd2979c6 <|
  consChunk 288 0x7fffffffffffff2946df09e57fffffffffffffeb2b7241817fffffffffffff5926de6ab8 <|
  consChunk 288 0x7fffffffffffffcba2a7b47a800000000000002c111833d07fffffffffffffaf17781b4a <|
  consChunk 288 0x7fffffffffffffabaee08f447fffffffffffff5308dc00447fffffffffffffe39049e19c <|
  consChunk 288 0x7fffffffffffffcae94d04c68000000000000085465784947fffffffffffffb770afb35c <|
  consChunk 288 0x8000000000947cd023a001128000000003a8b1456ec3b46a7fffffffffffffbceb805a6f <|
  consChunk 288 0x80000000000e88b38cc333628000000000f6a7b37968f001800000000076bdb64173527b <|
  consChunk 288 0x8000000000125b1a99c35b2280000000002d54bbf5e1c5c08000000000576d91d85655c6 <|
  consChunk 288 0x80000000000dd63e46340bc380000000004114284c6004da80000000000b3d2271aafdc7 <|
  consChunk 288 0x80000000000143a67f13505680000000001850308b72b7e880000000000675af4935c80e <|
  consChunk 288 0x80000000000eb6a064d4357c800000000005a9515e0a600380000000002442aa0b18110a <|
  consChunk 288 0x8000000000189a6ba6e0b8cd800000000006d46c57c67bba80000000000208e45cf61dc9 <|
  consChunk 288 0x80000000000bcd625a4cbe1680000000000b35163cb0481d800000000005063463086543 <|
  consChunk 288 0x8000000000000039c99091cc8000000000043ba8c438940180000000000645d5ab5b7715 <|
  0x800000000000a75911159af58000000000008f4cad2b78f780000000000000003d4d1603

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `684` pass. -/
theorem node0684_first : firstCheck 684 node0684 = true := by
  cega

/-- The fields `13` to `24` of the node `684` pass. -/
theorem node0684_second : fieldsCheck 13 12 684 node0684 = true := by
  cega

/-- The stored value of the node `685`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0685 : ℕ :=
  consChunk 288 0x80000000000002230ef43f4d800000000000043c5593a141800000000000031efb473579 <|
  consChunk 288 0x80000000000001cdb163db367fffffffffffff0f6beb1edc80000000000001ecffda7093 <|
  consChunk 288 0x800000000000002ab5f5e1b37fffffffffffff8d2b24cdec80000000000000cd38865c5b <|
  consChunk 288 0x7fffffffffffffb9807995b08000000000000050647e2477800000000000017370f1690b <|
  consChunk 288 0x7fffffffffffff228da7b3f27fffffffffffffeb41adc3df7fffffffffffff5da351fdeb <|
  consChunk 288 0x7fffffffffffffd20c2e95ae80000000000000291bb6a2a97fffffffffffffae23a1e351 <|
  consChunk 288 0x7fffffffffffffaf1c6eeac57fffffffffffff51d30452c87fffffffffffffe236212e2e <|
  consChunk 288 0x7fffffffffffffce4aac35ad80000000000000894a5698e87fffffffffffffb185149f88 <|
  consChunk 288 0x8000000000969b53a238b5aa8000000003a87a72bb34a22f7fffffffffffffc191b81908 <|
  consChunk 288 0x80000000000f89c3390cf2338000000000f7a9dadc191f8780000000007499aff170d8c6 <|
  consChunk 288 0x8000000000126a24fdc280b180000000002edadcc51ba70a800000000055e86bbbb8de51 <|
  consChunk 288 0x80000000000ec81e7582e2be800000000040d3502c26ad9980000000000a7d7a6b3f6a4b <|
  consChunk 288 0x800000000001446568a7cb39800000000016f9e15ebb2d9a800000000006b4c30a9e44fa <|
  consChunk 288 0x80000000000eda91f9ecfa5c800000000005ac30000a816b8000000000254405ccd591d0 <|
  consChunk 288 0x800000000018701444356eef800000000006df44e84c88df800000000001a5db2852aa99 <|
  consChunk 288 0x80000000000c2d17f3c5487a80000000000bb09b8bcd6fb2800000000004a04cc8134663 <|
  consChunk 288 0x800000000000003b22d43213800000000003d25e2c8fa5228000000000064a25c6dd1d8c <|
  0x800000000000a7c0754d46ec8000000000008f532fca556b80000000000000003de71610

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `685` pass. -/
theorem node0685_first : firstCheck 685 node0685 = true := by
  cega

/-- The fields `13` to `24` of the node `685` pass. -/
theorem node0685_second : fieldsCheck 13 12 685 node0685 = true := by
  cega

/-- The stored value of the node `686`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0686 : ℕ :=
  consChunk 288 0x800000000000022559eb33ad80000000000004523c10da65800000000000031f70df111d <|
  consChunk 288 0x80000000000001cf747b9f327fffffffffffff04a00abcd680000000000001f0a511333f <|
  consChunk 288 0x8000000000000022b9c551f87fffffffffffff8c7d2961a380000000000000d2f4b5c69a <|
  consChunk 288 0x7fffffffffffffb7ad5168c78000000000000057ce9c0b958000000000000176b81c8fd4 <|
  consChunk 288 0x7fffffffffffff1becc1ee187fffffffffffffeb5612bdcf7fffffffffffff62621e941c <|
  consChunk 288 0x7fffffffffffffd898aa3dd48000000000000025fdabf9567fffffffffffffad501a3544 <|
  consChunk 288 0x7fffffffffffffb2b181b33f7fffffffffffff50eb70f8317fffffffffffffe0d69a8faa <|
  consChunk 288 0x7fffffffffffffd1e6d16665800000000000008d21c4d0827fffffffffffffab9a0f533a <|
  consChunk 288 0x800000000098bcbd4f67fc5c8000000003a84ed09240c02a7fffffffffffffc66beb6373 <|
  consChunk 288 0x8000000000109883643b8bf88000000000f8a503de6417288000000000727741b618d72a <|
  consChunk 288 0x80000000001276ab96908d4480000000003060b2cb7442cb8000000000545af4301611fa <|
  consChunk 288 0x80000000000fc611cfc337688000000000407f1d73883498800000000009cdc138431d03 <|
  consChunk 288 0x80000000000145472c20b8eb800000000015a5d1e4b77169800000000006f1f67801fa7d <|
  consChunk 288 0x80000000000f01ba4bb9f96d800000000005aceab359c4278000000000263cfc311c767a <|
  consChunk 288 0x800000000018358f742f775c800000000006ea5586a3ed6f80000000000152104d9e4c39 <|
  consChunk 288 0x80000000000c854405b9158c80000000000c2fa2ecaf7a768000000000043dfdac8955c5 <|
  consChunk 288 0x800000000000003c8532b5d18000000000036fceb912b2ab80000000000652944360f2f3 <|
  0x800000000000a8283e035add8000000000008f5aa25a3b7c80000000000000003e818e42

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `686` pass. -/
theorem node0686_first : firstCheck 686 node0686 = true := by
  cega

/-- The fields `13` to `24` of the node `686` pass. -/
theorem node0686_second : fieldsCheck 13 12 686 node0686 = true := by
  cega

/-- The stored value of the node `687`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0687 : ℕ :=
  consChunk 288 0x8000000000000227a1c636448000000000000468950cc3f2800000000000031fb88ff623 <|
  consChunk 288 0x80000000000001d11cb749cf7ffffffffffffef9a45132f480000000000001f43971947e <|
  consChunk 288 0x800000000000001a8a68dd9d7fffffffffffff8be0ef0c3580000000000000d8a9d6134f <|
  consChunk 288 0x7fffffffffffffb5f7ba1110800000000000005f48d738ef8000000000000179d13c786d <|
  consChunk 288 0x7fffffffffffff1566d1df567fffffffffffffeb6852577d7fffffffffffff67632b21ae <|
  consChunk 288 0x7fffffffffffffdf4615c4158000000000000022b759005c7fffffffffffffac9dbaa6f8 <|
  consChunk 288 0x7fffffffffffffb66d04f1667fffffffffffff50543e1b5f7fffffffffffffdf71b6f5d0 <|
  consChunk 288 0x7fffffffffffffd5bc8e21a88000000000000090c9ea1a487fffffffffffffa5b2e610b0 <|
  consChunk 288 0x80000000009ae0e66ea2b3f28000000003a82eeed63133f77fffffffffffffcb7870b034 <|
  consChunk 288 0x800000000011b4cf7035c9b78000000000f99959311e9c428000000000705664adb978c8 <|
  consChunk 288 0x80000000001280abd625feeb800000000031e5cb62ba623b800000000052c57a3a24507d <|
  consChunk 288 0x800000000010cf93d1462c5680000000004017aeb416026c8000000000092e59378a491f <|
  consChunk 288 0x800000000001464b2f59004480000000001455176870926e8000000000072d1c54d2e34f <|
  consChunk 288 0x80000000000f2c62b7510500800000000005ab84531b54898000000000272c81be30178f <|
  consChunk 288 0x800000000017eb27a3b30e26800000000006f59ed65c72498000000000010da1ed9f4d85 <|
  consChunk 288 0x80000000000cd53c74f3494680000000000cb173c3e47a16800000000003dfb499cd91dc <|
  consChunk 288 0x800000000000003df0f10edf800000000003149817fb8b4a8000000000065fb06a867c77 <|
  0x800000000000a8906b3ca4d98000000000008f62fbe809e880000000000000003f1c747a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `687` pass. -/
theorem node0687_first : firstCheck 687 node0687 = true := by
  cega

/-- The fields `13` to `24` of the node `687` pass. -/
theorem node0687_second : fieldsCheck 13 12 687 node0687 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
