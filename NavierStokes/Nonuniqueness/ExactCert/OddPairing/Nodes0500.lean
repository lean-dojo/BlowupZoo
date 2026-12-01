/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0488
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4000` to `4007` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4000` to `4007`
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

* `node4000` to `node4007`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4000_first`, `_second` to `node4007_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4000`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4000 : ℕ :=
  consChunk 288 0x7fffffffffffffe827f460547fffffffffffffe666f2e35e8000000000000018d151fe58 <|
  consChunk 288 0x7ffffffffffffff0fa6f8fbf80000000000000112a345f048000000000000013ef4d8701 <|
  consChunk 288 0x800000000000000a8f5d83387ffffffffffffffbcb215915800000000000000c43b3fa52 <|
  consChunk 288 0x7ffffffffffffffc27fcd43c800000000000000673e241c67ffffffffffffff76ae365db <|
  consChunk 288 0x80000000000000046fcfd33780000000000000014f188e287ffffffffffffffae74e871c <|
  consChunk 288 0x8000000000000002523912477ffffffffffffffcac92820c80000000000000009825f46d <|
  consChunk 288 0x7fffffffffffffffdb8eefdb7ffffffffffffffd33e33ebe8000000000000001aaf94d79 <|
  consChunk 288 0x8000000000000001dbb59c307fffffffffffffffc77edac98000000000000002832f768d <|
  consChunk 288 0x800000001cf41cce1982bd39800000001b368b9b54dfc8ba80000000000000001d28dd5b <|
  consChunk 288 0x800000000d028fd12188ad4880000000118c631e6255d139800000001919d6eb38c73226 <|
  consChunk 288 0x8000000000c813bad55c5d5a8000000006a45268963d244e8000000009f6bb9650804302 <|
  consChunk 288 0x8000000001d6b55675f53c3b800000000340ba0ccbbff4758000000004ec916ab1307962 <|
  consChunk 288 0x8000000000135f6b6aba6541800000000125ae026eea6b6b8000000000a70f07b4393562 <|
  consChunk 288 0x80000000007d0fbd253f12ff800000000004045897ee350d8000000000de93a694368d11 <|
  consChunk 288 0x8000000000588425221df91e80000000001f7120eb27dedc80000000003cf72299564e2a <|
  consChunk 288 0x800000000000970d7cb9ec5080000000004761932c7f4421800000000000426210ed6910 <|
  consChunk 288 0x8000000000000000005aa29f8000000000002e56b86c12b08000000000270ce41d5aa431 <|
  0x8000000000012a59060dede2800000000000adc29ec3996c80000000000000000038541c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4000` pass. -/
theorem node4000_first : firstCheck 4000 node4000 = true := by
  cega

/-- The fields `13` to `24` of the node `4000` pass. -/
theorem node4000_second : fieldsCheck 13 12 4000 node4000 = true := by
  cega

/-- The stored value of the node `4001`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4001 : ℕ :=
  consChunk 288 0x7fffffffffffffeaffbd2eea7fffffffffffffe974c64cb98000000000000015db165e49 <|
  consChunk 288 0x7ffffffffffffff2c38c5da6800000000000000f1f46928a80000000000000118f5ee497 <|
  consChunk 288 0x80000000000000094ef3b9b07ffffffffffffffc4ae405af800000000000000acefe930d <|
  consChunk 288 0x7ffffffffffffffc9c1626b28000000000000005b0b47f777ffffffffffffff86edccddf <|
  consChunk 288 0x8000000000000003e9d438d48000000000000001268d0d8f7ffffffffffffffb812a2c7a <|
  consChunk 288 0x80000000000000020cc8ec2f7ffffffffffffffd118d41a28000000000000000871e00e0 <|
  consChunk 288 0x7fffffffffffffffdee96c8b7ffffffffffffffd88332976800000000000000177892019 <|
  consChunk 288 0x8000000000000001a30061587fffffffffffffffcd52dd0e800000000000000236d572da <|
  consChunk 288 0x800000001985715cca857ca38000000017fc2ed6431cd63380000000000000001a5ae41b <|
  consChunk 288 0x800000000b79bc982b1db48c800000000f7974a7aece5327800000001621133b7358c5fa <|
  consChunk 288 0x8000000000b09f408acf98ba8000000005dcc4996412df388000000008ca92bc48bfe2d2 <|
  consChunk 288 0x80000000019ff8efa880897c8000000002df9e8e2d19549980000000045914a41fcc3c8e <|
  consChunk 288 0x80000000001102d40119b34c800000000103a856a224b5fd800000000093afe90fbc684d <|
  consChunk 288 0x80000000006e686e7489b299800000000003986529d5c5618000000000c4c63541767598 <|
  consChunk 288 0x80000000004e49961ef2b02380000000001ba44b6650451380000000003606124c6d6245 <|
  consChunk 288 0x80000000000087d4449caee580000000003eff980e5da6ac8000000000003c4fd9785f86 <|
  consChunk 288 0x8000000000000000004fbfec80000000000028f09dcfb39e8000000000226cbbe9c7ca88 <|
  0x80000000000120d3f61f35f2800000000000a2d92a8407e1800000000000000000385a51

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4001` pass. -/
theorem node4001_first : firstCheck 4001 node4001 = true := by
  cega

/-- The fields `13` to `24` of the node `4001` pass. -/
theorem node4001_second : fieldsCheck 13 12 4001 node4001 = true := by
  cega

/-- The stored value of the node `4002`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4002 : ℕ :=
  consChunk 288 0x7fffffffffffffedab5541407fffffffffffffec5300fd2780000000000000131312ddc3 <|
  consChunk 288 0x7ffffffffffffff4713fbc8d800000000000000d33da9a9c800000000000000f54383f47 <|
  consChunk 288 0x8000000000000008218621aa7ffffffffffffffcc30cc6c08000000000000009708340f7 <|
  consChunk 288 0x7ffffffffffffffd097006588000000000000004f8f0d6fe7ffffffffffffff9638a5fc9 <|
  consChunk 288 0x80000000000000036ba0c2cc8000000000000001009ded0e7ffffffffffffffc12193404 <|
  consChunk 288 0x8000000000000001cb3729ce7ffffffffffffffd7087b0b7800000000000000076d8a785 <|
  consChunk 288 0x7fffffffffffffffe24e61e47ffffffffffffffdd7a7bb728000000000000001475a1a5b <|
  consChunk 288 0x80000000000000016dbbb93c7fffffffffffffffd30587928000000000000001ef093665 <|
  consChunk 288 0x80000000164ae23f1078e7f88000000014f2f4c3f20bf55e8000000000000000178e283a <|
  consChunk 288 0x800000000a07b89d893abe6c800000000d859db257b990d5800000001355300695c13d85 <|
  consChunk 288 0x80000000009a7e7ebd9ab3cc8000000005208f276522135a8000000007afaca17d131c17 <|
  consChunk 288 0x80000000016c399c7bdda754800000000283e181e7a49d448000000003cdddf49a528985 <|
  consChunk 288 0x80000000000ece4f3553ed998000000000e37647f8a200bc8000000000815c1cf16089d0 <|
  consChunk 288 0x80000000006095105b36582f8000000000032fa4837d3d188000000000ac5c8f3655d3de <|
  consChunk 288 0x8000000000449a2e0b36176d80000000001815c4d6f3192b80000000002f6cf5b5818943 <|
  consChunk 288 0x80000000000079180e0026d58000000000371812b1d56c28800000000000366025199f9a <|
  consChunk 288 0x800000000000000000458b62800000000000240678538ccf80000000001e12a0fcd5a5ad <|
  0x800000000001170b926a27708000000000009800eaa7ad20800000000000000000385ab4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4002` pass. -/
theorem node4002_first : firstCheck 4002 node4002 = true := by
  cega

/-- The fields `13` to `24` of the node `4002` pass. -/
theorem node4002_second : fieldsCheck 13 12 4002 node4002 = true := by
  cega

/-- The stored value of the node `4003`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4003 : ℕ :=
  consChunk 288 0x7ffffffffffffff02a3652547fffffffffffffef0118ce73800000000000001079ca88bd <|
  consChunk 288 0x7ffffffffffffff603249efb800000000000000b685cdce7800000000000000d3e503083 <|
  consChunk 288 0x800000000000000707669ecd7ffffffffffffffd337c74e58000000000000008289a6157 <|
  consChunk 288 0x7ffffffffffffffd6fe683a980000000000000044cd057777ffffffffffffffa48a48024 <|
  consChunk 288 0x8000000000000002f55f146b8000000000000000dd4b750d7ffffffffffffffc99eb293f <|
  consChunk 288 0x80000000000000018da12b327ffffffffffffffdc969002e800000000000000067662bdf <|
  consChunk 288 0x7fffffffffffffffe5b1a04a7ffffffffffffffe2224f7a580000000000000011a6f763e <|
  consChunk 288 0x80000000000000013bf232487fffffffffffffffd88b47908000000000000001abdcabca <|
  consChunk 288 0x8000000013455134994ade6380000000121bab81de45cb7f800000000000000014cadfc0 <|
  consChunk 288 0x8000000008acffde90a82f58800000000bb179704b543dd38000000010b6fc36e472e805 <|
  consChunk 288 0x800000000085ba7cc58b7d1d80000000046ffc58c3efdcb88000000006a66fe39319f45e <|
  consChunk 288 0x80000000013b915a71f0981c80000000022dae0252a7eed380000000034b29617b0722d9 <|
  consChunk 288 0x80000000000cc1ae8b4e16ab8000000000c5295b94834dcc8000000000701d6f53849c1d <|
  consChunk 288 0x8000000000539b4d8c29e41f800000000002cab2b362249480000000009563c321d4e377 <|
  consChunk 288 0x80000000003b7b5be5b6ce8b800000000014c5aefe5d77a080000000002930992446ee9b <|
  consChunk 288 0x8000000000006ad8cb6c194e80000000002fadfed9db35bb800000000000308a1d42db87 <|
  consChunk 288 0x8000000000000000003c06168000000000001f80375268a9800000000019ffc4299d3b03 <|
  0x8000000000010cf84e803cbb8000000000008d39a8a7350980000000000000000038540a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4003` pass. -/
theorem node4003_first : firstCheck 4003 node4003 = true := by
  cega

/-- The fields `13` to `24` of the node `4003` pass. -/
theorem node4003_second : fieldsCheck 13 12 4003 node4003 = true := by
  cega

/-- The stored value of the node `4004`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4004 : ℕ :=
  consChunk 288 0x7ffffffffffffff27be231557ffffffffffffff17e8be4fc800000000000000e0fb88f38 <|
  consChunk 288 0x7ffffffffffffff778dc0ed78000000000000009bd33352b800000000000000b4e162bbf <|
  consChunk 288 0x800000000000000600e22f777ffffffffffffffd9c15c8318000000000000006f79701f5 <|
  consChunk 288 0x7ffffffffffffffdcf57c54d8000000000000003ac88b52e7ffffffffffffffb1de7d2a5 <|
  consChunk 288 0x800000000000000287366e708000000000000000bc95ce727ffffffffffffffd18726664 <|
  consChunk 288 0x80000000000000015422b9387ffffffffffffffe1c19d4b5800000000000000058d5f4f6 <|
  consChunk 288 0x7fffffffffffffffe90788857ffffffffffffffe679067eb8000000000000000f0cc2b32 <|
  consChunk 288 0x80000000000000010dadc9e87fffffffffffffffddd90ea880000000000000016d60c036 <|
  consChunk 288 0x80000000107592c4495297ea800000000f7715096523235580000000000000001218ec4d <|
  consChunk 288 0x80000000076a076c6738dcd88000000009fd9a3c16ad8241800000000e473aba63ea7da6 <|
  consChunk 288 0x8000000000725bc917ee05288000000003cb5286bde04eae8000000005af3d8899e02b49 <|
  consChunk 288 0x80000000010e18f11182fa4e8000000001dd2d110b0502ad8000000002d12fe21c0ea78a <|
  consChunk 288 0x80000000000adcc295a312488000000000a8d253b88b54e380000000005ffd3d660cfea8 <|
  consChunk 288 0x80000000004780879d459d268000000000026a30c44c8e7f80000000007fe850a46d1ab6 <|
  consChunk 288 0x800000000032f25edb1e4319800000000011b425aa072a6e80000000002355a869c55ef0 <|
  consChunk 288 0x8000000000005d225b7693fa800000000028c436d750e25f8000000000002ad0563596ea <|
  consChunk 288 0x80000000000000000033310f8000000000001b4f8642dacf80000000001635499f3cd68b <|
  0x800000000001028debb8b251800000000000827fdd6ef210800000000000000000384623

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4004` pass. -/
theorem node4004_first : firstCheck 4004 node4004 = true := by
  cega

/-- The fields `13` to `24` of the node `4004` pass. -/
theorem node4004_second : fieldsCheck 13 12 4004 node4004 = true := by
  cega

/-- The stored value of the node `4005`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4005 : ℕ :=
  consChunk 288 0x7ffffffffffffff49fe1fb6c7ffffffffffffff3cadfe3b0800000000000000bd5510b4e <|
  consChunk 288 0x7ffffffffffffff8d20c9ed3800000000000000832bd911d800000000000000983f32b17 <|
  consChunk 288 0x80000000000000050e415a697ffffffffffffffdfcbd2d858000000000000005ddc75adf <|
  consChunk 288 0x7ffffffffffffffe27a3dc538000000000000003184c915e7ffffffffffffffbe314dd66 <|
  consChunk 288 0x8000000000000002214be0a380000000000000009e7d0ac37ffffffffffffffd8d83d9b6 <|
  consChunk 288 0x80000000000000011ed624637ffffffffffffffe6884267b80000000000000004b369c4b <|
  consChunk 288 0x7fffffffffffffffec45019d7ffffffffffffffea7d0fd438000000000000000ca72f5ee <|
  consChunk 288 0x8000000000000000e2f7fa8f7fffffffffffffffe2e447ad800000000000000133a5797f <|
  consChunk 288 0x800000000ddc6b4724418c81800000000d05e47ffeb4874b80000000000000000f7fe43d <|
  consChunk 288 0x80000000063f3bdbd220cf1980000000086a879f8900830c800000000c069fd934ba7d21 <|
  consChunk 288 0x8000000000606a5b69f9c724800000000332d32a6d0954fe8000000004ca6fb338da6309 <|
  consChunk 288 0x8000000000e3e792038b3f3780000000019284ff9c6a38058000000002602695c3c634ea <|
  consChunk 288 0x8000000000091f58bb6eec0780000000008e80e9a30cd90d800000000051045026e25b7f <|
  consChunk 288 0x80000000003c49c043ac47b78000000000020ebca6c5577280000000006bf5f27f86e374 <|
  consChunk 288 0x80000000002b042a84065d8780000000000ee13b5a23a1f280000000001de093e9652180 <|
  consChunk 288 0x800000000000500554aa3e9c8000000000225d64eb63a2ad800000000000253a1e630a30 <|
  consChunk 288 0x8000000000000000002b0d43800000000000176ad0b9d563800000000012b4413ee6d7e1 <|
  0x800000000000f7baecd91d2c80000000000077cd3e01811c80000000000000000038320e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4005` pass. -/
theorem node4005_first : firstCheck 4005 node4005 = true := by
  cega

/-- The fields `13` to `24` of the node `4005` pass. -/
theorem node4005_second : fieldsCheck 13 12 4005 node4005 = true := by
  cega

/-- The stored value of the node `4006`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4006 : ℕ :=
  consChunk 288 0x7ffffffffffffff695c5b8f77ffffffffffffff5e5a188fd8000000000000009cb0160ff <|
  consChunk 288 0x7ffffffffffffffa0e621e858000000000000006c95641dc8000000000000007e04a076a <|
  consChunk 288 0x80000000000000042fc86a2e7ffffffffffffffe5558af3e8000000000000004db751002 <|
  consChunk 288 0x7ffffffffffffffe78acae098000000000000002904ba0567ffffffffffffffc97efd6fe <|
  consChunk 288 0x8000000000000001c3c261f6800000000000000083012d827ffffffffffffffdf8f6e74e <|
  consChunk 288 0x8000000000000000edd450557ffffffffffffffeae93308d80000000000000003e95f31e <|
  consChunk 288 0x7fffffffffffffffef5f78437ffffffffffffffee2cf03e88000000000000000a7665d47 <|
  consChunk 288 0x8000000000000000bbd9bd617fffffffffffffffe7a2d5d98000000000000000feb9fd1e <|
  consChunk 288 0x800000000b7a8d9810f48c07800000000ac8bd0ba796715380000000000000000d07124d <|
  consChunk 288 0x80000000052d007e7b746c4e8000000006f8bd639149e2208000000009f5cffe91569da1 <|
  consChunk 288 0x80000000004fed84173477178000000002a6ba576e01386b8000000003f858f5edf8ba2b <|
  consChunk 288 0x8000000000bd129d1128975f80000000014dd913cbb0718a8000000001f83e4f0494241a <|
  consChunk 288 0x800000000007893b256651d080000000007643a00143ccf58000000000433ac3e08288cd <|
  consChunk 288 0x800000000031fb8d5f9a6c0f800000000001b8ea49f285db800000000059977bea4ec3db <|
  consChunk 288 0x800000000023b554275b99ce80000000000c4cf875a7cb8f800000000018d57c4e9d75a9 <|
  consChunk 288 0x80000000000043913d42c9b680000000001c7bfaf8c2ed338000000000001fcdfffb0e9b <|
  consChunk 288 0x800000000000000000239b9580000000000013c9520e7c0780000000000f7da2596fceef <|
  0x800000000000ec6913ae0cb78000000000006d1a83ec712b8000000000000000003819c5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4006` pass. -/
theorem node4006_first : firstCheck 4006 node4006 = true := by
  cega

/-- The fields `13` to `24` of the node `4006` pass. -/
theorem node4006_second : fieldsCheck 13 12 4006 node4006 = true := by
  cega

/-- The stored value of the node `4007`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4007 : ℕ :=
  consChunk 288 0x7ffffffffffffff85d247f347ffffffffffffff7ce64d5548000000000000007f13018bb <|
  consChunk 288 0x7ffffffffffffffb2d8daca480000000000000058151e662800000000000000663775dc0 <|
  consChunk 288 0x800000000000000365b75ecf7ffffffffffffffea5cffa168000000000000003f0e521d1 <|
  consChunk 288 0x7ffffffffffffffec255fded800000000000000214b29d487ffffffffffffffd3c40b44b <|
  consChunk 288 0x80000000000000016ebac33f80000000000000006a2236477ffffffffffffffe5aa575c2 <|
  consChunk 288 0x8000000000000000c134a3767ffffffffffffffeee33769080000000000000003300f8c4 <|
  consChunk 288 0x7ffffffffffffffff24cebf87fffffffffffffff187432af800000000000000087a8b475 <|
  consChunk 288 0x8000000000000000985b7ea97fffffffffffffffec0b22948000000000000000ceac8486 <|
  consChunk 288 0x8000000009509d4c5dff292a8000000008c033e4b93a0c2d80000000000000000ab568a3 <|
  consChunk 288 0x800000000433b072e1a9d4eb8000000005a8acf77f00c28580000000081561b02645f55f <|
  consChunk 288 0x800000000040ebfd5bb82d8f8000000002273f4b68150a33800000000339452749440525 <|
  consChunk 288 0x800000000099adc912368a7680000000010f49cf4b945889800000000199a3ffae5142a1 <|
  consChunk 288 0x8000000000061a33fc6aa22c80000000006027dcae1a8216800000000036a815dad979c8 <|
  consChunk 288 0x8000000000289a25b54973948000000000016943589964db800000000048d6ebea66e8c0 <|
  consChunk 288 0x80000000001d0a19f7242e5e800000000009f75ebc4ec5cf80000000001438363a1e7841 <|
  consChunk 288 0x80000000000037d472f990e38000000000172238c048e5b08000000000001a918ff0947d <|
  consChunk 288 0x8000000000000000001cdcd980000000000010630637f88580000000000c924ed6ce306e <|
  0x800000000000e07bd9708228800000000000625f7d7d1ee1800000000000000000380099

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4007` pass. -/
theorem node4007_first : firstCheck 4007 node4007 = true := by
  cega

/-- The fields `13` to `24` of the node `4007` pass. -/
theorem node4007_second : fieldsCheck 13 12 4007 node4007 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
