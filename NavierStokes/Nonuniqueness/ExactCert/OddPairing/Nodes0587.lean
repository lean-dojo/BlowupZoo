/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0575
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4696` to `4703` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4696` to `4703`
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

* `node4696` to `node4703`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4696_first`, `_second` to `node4703_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4696`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4696 : ℕ :=
  consChunk 288 0x7ffffffffffffbc71b081a807fffffffffffea0e668de7c780000000000019e1d661d98b <|
  consChunk 288 0x7ffffffffffffbfcd72949ee80000000000003918bd24cbb7fffffffffffffb320098409 <|
  consChunk 288 0x80000000000000e2b9a58e447fffffffffffffbfb98a12338000000000000008741a8e19 <|
  consChunk 288 0x80000000000000c6dc40433c8000000000000096ce32fbf37ffffffffffffda9fb97a979 <|
  consChunk 288 0x80000000000000bb520083e4800000000000005febaab40a7fffffffffffffb06b3c3018 <|
  consChunk 288 0x7fffffffffffffecace502af7ffffffffffffef4f2434dee80000000000000bd11bd01bd <|
  consChunk 288 0x7fffffffffffffaee9930d2f80000000000000595fb70bff80000000000000bd9855114d <|
  consChunk 288 0x80000000000000f32be9098e7fffffffffffff7cd536c1b57ffffffffffffffa06c73576 <|
  consChunk 288 0x800000042255b7b50140b95d80000002db9cc113876e1cec7fffffffffffffaab7907282 <|
  consChunk 288 0x80000000a9e1db90d81f778d80000001240ab30d196e310780000002c64e3460d10d7688 <|
  consChunk 288 0x8000000006b6354ec720548d800000004b0ebd9c8115f362800000008a4dbb3ec7565769 <|
  consChunk 288 0x800000000ebd9d2d0212c340800000001f8d00873ba5118b8000000028f5c49051b4b2f3 <|
  consChunk 288 0x8000000004fc7b05d4675b948000000007336fd9fbbeac51800000000485936cfbeb7eb8 <|
  consChunk 288 0x800000000579caf5faabbdbb80000000001cec56d0836cea8000000006e9e1943ab470a6 <|
  consChunk 288 0x800000000220665ceb1622b88000000002d516de3daa7c8580000000012d9864963ce93e <|
  consChunk 288 0x80000000000f3f014117fcae800000000289b9eaba3286ca80000000004e1481e912c753 <|
  consChunk 288 0x8000000000000034ba75b4128000000000082f4e91c4b1e88000000001a2c481ca337e67 <|
  0x80000000000f4eafb919ffab80000000000f640d00b6d6e880000000000000003e4c8f12

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4696` pass. -/
theorem node4696_first : firstCheck 4696 node4696 = true := by
  cega

/-- The fields `13` to `24` of the node `4696` pass. -/
theorem node4696_second : fieldsCheck 13 12 4696 node4696 = true := by
  cega

/-- The stored value of the node `4697`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4697 : ℕ :=
  consChunk 288 0x7ffffffffffffbd097dccbf57fffffffffffe9c2f3e8101f8000000000001a245f6a0aba <|
  consChunk 288 0x7ffffffffffffbf806ff62b7800000000000039fab50afe97fffffffffffffa84274774d <|
  consChunk 288 0x80000000000000e9e15346b17fffffffffffffbe2c7144ef7ffffffffffffffcddd02c5b <|
  consChunk 288 0x80000000000000cd3e19b1fd800000000000008f771c9e7e7ffffffffffffda3ccbcf71b <|
  consChunk 288 0x80000000000000c138fbca8c800000000000005eaf7e57477fffffffffffffab97cab2d3 <|
  consChunk 288 0x7fffffffffffffe5868d23707ffffffffffffef3bf5f055080000000000000bea7df96bd <|
  consChunk 288 0x7fffffffffffffa91120b0d8800000000000005c6fcb2b2b80000000000000bd7a26ea13 <|
  consChunk 288 0x80000000000000f4ae3c22887fffffffffffff7b1a852e3f7ffffffffffffffea2c41239 <|
  consChunk 288 0x8000000428a5f0ecb6d1764180000002ddc374d7a87a24837fffffffffffffa4702c1b89 <|
  consChunk 288 0x80000000aa9e16eb8d1f4bd380000001246ab014fc08383880000002c83a97dc13f2c133 <|
  consChunk 288 0x8000000006b82da45467793c800000004b1e24f511641ef3800000008ad0332bf91250a9 <|
  consChunk 288 0x800000000ebb8381a5fa4a95800000001fb6ffdcbb67f70b80000000291f9c05bdff0488 <|
  consChunk 288 0x8000000004ff7262489b80cd80000000073a912321f9876780000000048436d1a2659946 <|
  consChunk 288 0x80000000057d929131a4d2b680000000001cabe3e4499f808000000006f7b0aeb4ec67c5 <|
  consChunk 288 0x80000000021f2168d02679398000000002d862319a93bc2480000000012b6969feeb467e <|
  consChunk 288 0x80000000000f4cc135304d8d80000000028e4ac7fbf4f4ab80000000004d806a3e459069 <|
  consChunk 288 0x8000000000000035f1d5574e8000000000085750c1e74e088000000001a416d6b5c8ce6d <|
  0x80000000000f613f30d7c18780000000000f76c78589f95780000000000000003eeed079

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4697` pass. -/
theorem node4697_first : firstCheck 4697 node4697 = true := by
  cega

/-- The fields `13` to `24` of the node `4697` pass. -/
theorem node4697_second : fieldsCheck 13 12 4697 node4697 = true := by
  cega

/-- The stored value of the node `4698`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4698 : ℕ :=
  consChunk 288 0x7ffffffffffffbd933cea6067fffffffffffe9747a9e444a8000000000001a687991a2f5 <|
  consChunk 288 0x7ffffffffffffbf2c5c8444680000000000003aec63ef8d17fffffffffffff9e033990d6 <|
  consChunk 288 0x80000000000000f1a44a5bd87fffffffffffffbc55158fbf7ffffffffffffff16c804229 <|
  consChunk 288 0x80000000000000d38b9d6ac78000000000000088127f1f417ffffffffffffd9d753d9e38 <|
  consChunk 288 0x80000000000000c7467ce235800000000000005d830870897fffffffffffffa653c0a7bc <|
  consChunk 288 0x7fffffffffffffde2b8f57977ffffffffffffef28ef8bdf380000000000000c01d1051ae <|
  consChunk 288 0x7fffffffffffffa30acdad99800000000000005f3fe858a080000000000000bd5ead0b30 <|
  consChunk 288 0x80000000000000f60d277aac7fffffffffffff798ac0e838800000000000000376e25656 <|
  consChunk 288 0x800000042f0a8366db0eb0bb80000002dff57e0ce24d79827fffffffffffff9dede84bc1 <|
  consChunk 288 0x80000000ab5c3dd1341fb2788000000124ca647617c6cb3180000002ca257572d3f4bcae <|
  consChunk 288 0x8000000006ba3dcd8855fe2e800000004b2d4339ea57d195800000008b524d996c9d62a1 <|
  consChunk 288 0x800000000eb941f071528b7b800000001fe0a641e52efae580000000294a4a2c56e3ec2f <|
  consChunk 288 0x80000000050266a9ea44801d800000000742145e05ffcef2800000000482dfb7ec579a9e <|
  consChunk 288 0x800000000581313904251fd480000000001c658fdcfd64ef80000000070581e3bd377ea1 <|
  consChunk 288 0x80000000021df35c0620853b8000000002dbaf3ec9bc0cb280000000012937663c6bd2ee <|
  consChunk 288 0x80000000000f54e2bcf06753800000000292f562e07e5ba580000000004cea54f1c82b22 <|
  consChunk 288 0x80000000000000373150dc648000000000088cde4d5aa99b8000000001a541aca0d1e2f6 <|
  0x80000000000f73e1194de76080000000000f8994343e2ec380000000000000003f920273

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4698` pass. -/
theorem node4698_first : firstCheck 4698 node4698 = true := by
  cega

/-- The fields `13` to `24` of the node `4698` pass. -/
theorem node4698_second : fieldsCheck 13 12 4698 node4698 = true := by
  cega

/-- The stored value of the node `4699`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4699 : ℕ :=
  consChunk 288 0x7ffffffffffffbe0db071ad67fffffffffffe922d34c3ac28000000000001aae3a5791d1 <|
  consChunk 288 0x7ffffffffffffbed0b99c9bc80000000000003beeab78be07fffffffffffff946f9114ed <|
  consChunk 288 0x80000000000000fa0a1a402e7fffffffffffffba2f416ad97fffffffffffffe626188048 <|
  consChunk 288 0x80000000000000d9c1e710688000000000000080a2e2b9ed7ffffffffffffd96f31f7986 <|
  consChunk 288 0x80000000000000cd7aa8c0bf800000000000005c6820939d7fffffffffffffa09a9a0e2f <|
  consChunk 288 0x7fffffffffffffd69c4701337ffffffffffffef1601b635b80000000000000c16f39afc6 <|
  consChunk 288 0x7fffffffffffff9cd6bfa59f8000000000000061cb9603a380000000000000bd46a730a9 <|
  consChunk 288 0x80000000000000f74853d46a7fffffffffffff78295341eb80000000000000088350ee85 <|
  consChunk 288 0x800000043583d8eb5035302e80000002e232f76bf950ea3a7fffffffffffff9730a7e5cc <|
  consChunk 288 0x80000000ac1c55c44e8c60dc800000012529ce524f42f8fd80000002cc0ec1b0a598876a <|
  consChunk 288 0x8000000006bc6700ccc718e9800000004b3c17c501f0be5f800000008bd405b22149c426 <|
  consChunk 288 0x800000000eb6d9b6c1f658cb800000002009eee54b58cf2a800000002975d06be25d24be <|
  consChunk 288 0x8000000005055809564d9731800000000749fb9759ddbc708000000004818e35d99e76fa <|
  consChunk 288 0x800000000584a723bc01f08380000000001c193ed9456e75800000000713515632431c7a <|
  consChunk 288 0x80000000021cdcff4f74c4388000000002defddad59b9dfe80000000012703a767e020fa <|
  consChunk 288 0x80000000000f56af91979d32800000000297b807692f6f6e80000000004c53054c4af4ac <|
  consChunk 288 0x80000000000000387925084b800000000008d0ce3bbe80a48000000001a645824c8e2eca <|
  0x80000000000f8695e7d46adb80000000000f9c737a8780ce8000000000000000403db21b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4699` pass. -/
theorem node4699_first : firstCheck 4699 node4699 = true := by
  cega

/-- The fields `13` to `24` of the node `4699` pass. -/
theorem node4699_second : fieldsCheck 13 12 4699 node4699 = true := by
  cega

/-- The stored value of the node `4700`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4700 : ℕ :=
  consChunk 288 0x7ffffffffffffbe77789505d7fffffffffffe8cdd3a7d42c8000000000001af5b97a802e <|
  consChunk 288 0x7ffffffffffffbe6cf3efa9d80000000000003d02871be377fffffffffffff8b9662b68b <|
  consChunk 288 0x80000000000001031b6586bf7fffffffffffffb7b64743f97fffffffffffffdb11adc684 <|
  consChunk 288 0x80000000000000dfdd92fb1c80000000000000792b8bc1577ffffffffffffd9043a1c1a7 <|
  consChunk 288 0x80000000000000d3d6059e4e800000000000005b60b30b487fffffffffffff9a673a587e <|
  consChunk 288 0x7fffffffffffffced97a5f677ffffffffffffef0317fc78e80000000000000c29c6477c6 <|
  consChunk 288 0x7fffffffffffff96750b432880000000000000640df0da6a80000000000000bd32dcfc99 <|
  consChunk 288 0x80000000000000f85f9a9db07fffffffffffff76f9986cd2800000000000000dc853a2da <|
  consChunk 288 0x800000043c1270d1676e516480000002e47c0d4db435c6f17fffffffffffff90388f13f3 <|
  consChunk 288 0x80000000acde67d542892134800000012588eef0e30dab4e80000002cdf6788b515e9f45 <|
  consChunk 288 0x8000000006beaaa13d055919800000004b4aa2e29add2c92800000008c555984f7b046c1 <|
  consChunk 288 0x800000000eb44c5fb39c54a8800000002032d6067152601b8000000029a2310c026b2d17 <|
  consChunk 288 0x80000000050846b6aad36c1880000000075249087ce14806800000000480425af427f3cd <|
  consChunk 288 0x800000000587f4c0def6e55780000000001bc6e7b95a7a0d8000000007211b5652bd7b0d <|
  consChunk 288 0x80000000021bdf2b9182bcd68000000002e24de0cfe61d4d800000000124cf743d93b98c <|
  consChunk 288 0x80000000000f5184fb70253880000000029c90f013fea66780000000004bbb3e3c61bf28 <|
  consChunk 288 0x8000000000000039c99091cc80000000000923e3c43015608000000001a72302d9ed88bb <|
  0x80000000000f995e16d53f2980000000000faf65cae0083f800000000000000040ea367f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4700` pass. -/
theorem node4700_first : firstCheck 4700 node4700 = true := by
  cega

/-- The fields `13` to `24` of the node `4700` pass. -/
theorem node4700_second : fieldsCheck 13 12 4700 node4700 = true := by
  cega

/-- The stored value of the node `4701`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4701 : ℕ :=
  consChunk 288 0x7ffffffffffffbecf126f7f97fffffffffffe8754e6ef7588000000000001b3f11063921 <|
  consChunk 288 0x7ffffffffffffbe00633209b80000000000003e290c991007fffffffffffff83884d4daa <|
  consChunk 288 0x800000000000010ce1e60e447fffffffffffffb4e4ffd0c77fffffffffffffd037815b77 <|
  consChunk 288 0x80000000000000e5dabc7e398000000000000071b07ed3c37ffffffffffffd89633b2bdf <|
  consChunk 288 0x80000000000000da597bc93b800000000000005a6ec177377fffffffffffff93b3eb597d <|
  consChunk 288 0x7fffffffffffffc6e45d2bfe7ffffffffffffeef018a8a5f80000000000000c3a2b80193 <|
  consChunk 288 0x7fffffffffffff8fe5b55f9b800000000000006601aa36ed80000000000000bd241e19a5 <|
  consChunk 288 0x80000000000000f9530816647fffffffffffff75feded88c80000000000000134642fcd9 <|
  consChunk 288 0x8000000442b6e104b523246280000002e6d0fcd308de17637fffffffffffff890605ed86 <|
  consChunk 288 0x80000000ada2817c830c0a508000000125e7cc69840691e380000002cfdc9fe103ed015d <|
  consChunk 288 0x8000000006c10a4e904b9fea800000004b58e6551c86b83f800000008cd64a8b8e6e9ff7 <|
  consChunk 288 0x800000000eb19bd9280f750780000000205b591815d20a158000000029cf6f92fbf7c48b <|
  consChunk 288 0x80000000050b32f3db06e46f80000000075aff2e0bd148ed80000000047efc434116f3d1 <|
  consChunk 288 0x80000000058b1abc9bed697e80000000001b6e9096ca7d6480000000072edc756af76ee3 <|
  consChunk 288 0x80000000021afad3b3dbe3928000000002e59f3450b13dd88000000001229c0cac9e938a <|
  consChunk 288 0x80000000000f44d45739299b8000000002a17e4ecb8e1cf080000000004b23bf5b04ab0c <|
  consChunk 288 0x800000000000003b22d4321380000000000986cc52c365a58000000001a7db055e31685a <|
  0x80000000000fac3a26a0498980000000000fc26b9d598f47800000000000000041978794

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4701` pass. -/
theorem node4701_first : firstCheck 4701 node4701 = true := by
  cega

/-- The fields `13` to `24` of the node `4701` pass. -/
theorem node4701_second : fieldsCheck 13 12 4701 node4701 = true := by
  cega

/-- The stored value of the node `4702`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4702 : ℕ :=
  consChunk 288 0x7ffffffffffffbf12db6d8777fffffffffffe819139682ff8000000000001b8a5d20eaee <|
  consChunk 288 0x7ffffffffffffbd8a4d0717980000000000003f63690bf507fffffffffffff7c57743b4b <|
  consChunk 288 0x80000000000001176846173b7fffffffffffffb1b5d8dd067fffffffffffffc5a0d87a75 <|
  consChunk 288 0x80000000000000ebb50fbde9800000000000006a36668b547ffffffffffffd824dbdf35a <|
  consChunk 288 0x80000000000000e10640332c8000000000000059946466a57fffffffffffff8c7a76636c <|
  consChunk 288 0x7fffffffffffffbebe8259cf7ffffffffffffeedce564b4280000000000000c480700dd2 <|
  consChunk 288 0x7fffffffffffff8928bd6aa38000000000000067a116e53280000000000000bd1b432a69 <|
  consChunk 288 0x80000000000000fa22d98e007fffffffffffff753c6f9f5c8000000000000018fd83e600 <|
  consChunk 288 0x800000044971d39ca774653b80000002e932101691fb5ec67fffffffffffff8199b3c640 <|
  consChunk 288 0x80000000ae68b4ac7c779aed800000012646726ec0498b8b80000002d1c1482ca8697a2b <|
  consChunk 288 0x8000000006c387ecb65acd16800000004b66e5922abb9baf800000008d56dd881df466f3 <|
  consChunk 288 0x800000000eaeca75680d6d8380000000208376a6c45582228000000029fd90e76b87abb6 <|
  consChunk 288 0x80000000050e1d0f357c493580000000076420d0edbab81380000000047dbc2857bdb80a <|
  consChunk 288 0x80000000058e19fa96908df980000000001b10498e2621cb80000000073c9189be9847eb <|
  consChunk 288 0x80000000021a310d64ed08938000000002e8f1c2367a1d138000000001206aa90cb24291 <|
  consChunk 288 0x80000000000f30225432cb678000000002a67e521090ae9280000000004a8d414655104c <|
  consChunk 288 0x800000000000003c8532b5d1800000000009fa1e5ff24ec98000000001a86e8986a0773e <|
  0x80000000000fbf2a9e209ec580000000000fd5857050698d800000000000000042459ce0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4702` pass. -/
theorem node4702_first : firstCheck 4702 node4702 = true := by
  cega

/-- The fields `13` to `24` of the node `4702` pass. -/
theorem node4702_second : fieldsCheck 13 12 4702 node4702 = true := by
  cega

/-- The stored value of the node `4703`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4703 : ℕ :=
  consChunk 288 0x7ffffffffffffbf41180cd5f7fffffffffffe7b8f0ae3be68000000000001bd7bba460e5 <|
  consChunk 288 0x7ffffffffffffbd09ea8b0db800000000000040b2db342c47fffffffffffff76171d5f0e <|
  consChunk 288 0x8000000000000122b9d634237fffffffffffffae22f175927fffffffffffffbb57aeb70c <|
  consChunk 288 0x80000000000000f167eb617c8000000000000062c26032fb7ffffffffffffd7afe9aa930 <|
  consChunk 288 0x80000000000000e7ddaccf6a8000000000000058d3cdd1627fffffffffffff84b452b43d <|
  consChunk 288 0x7fffffffffffffb669c015437ffffffffffffeec95c7e1a180000000000000c533ca1a99 <|
  consChunk 288 0x7fffffffffffff823e2f674f8000000000000068e64a6aa380000000000000bd192f6f7a <|
  consChunk 288 0x80000000000000facf7889ea7fffffffffffff74b59e50b5800000000000001eee787673 <|
  consChunk 288 0x800000045044019cff8078bb80000002eb9f9845c24b37c17fffffffffffff79f47475c7 <|
  consChunk 288 0x80000000af311719e24d034e8000000126a4f20fcdae702380000002d3a48b51b684fe3e <|
  consChunk 288 0x8000000006c625a1a81a4e9e800000004b74a5ad434c4c00800000008dd719c3cef5263c <|
  consChunk 288 0x800000000eabdad997dc16198000000020ab2e09f56c96b2800000002a2c9b2dbdad7583 <|
  consChunk 288 0x8000000005110562095f0db780000000076db0ff7070d3d380000000047c826d1e7aa2e7 <|
  consChunk 288 0x800000000590f3894c1ad94680000000001aac271cfd89f680000000074a37a2265d971e <|
  consChunk 288 0x800000000219831704b38da98000000002ec457f811ad4b880000000011e3c7824b556bd <|
  consChunk 288 0x80000000000f1305818e3e548000000002ab8f2557cde121800000000049f871c3e663fb <|
  consChunk 288 0x800000000000003df0f10edf80000000000a7e590317cd6f8000000001a8deb1d1b23b1b <|
  0x80000000000fd2300b54b6b680000000000fe8b3c8e1324b800000000000000042fd1d5e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4703` pass. -/
theorem node4703_first : firstCheck 4703 node4703 = true := by
  cega

/-- The fields `13` to `24` of the node `4703` pass. -/
theorem node4703_second : fieldsCheck 13 12 4703 node4703 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
