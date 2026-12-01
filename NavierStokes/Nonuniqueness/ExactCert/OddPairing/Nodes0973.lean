/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0961
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7784` to `7791` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7784` to `7791`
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

* `node7784` to `node7791`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7784_first`, `_second` to `node7791_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7784`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7784 : ℕ :=
  consChunk 288 0x7fffffffffffffda06acfc967fffffffffffffd167082fd2800000000000003546dfcbec <|
  consChunk 288 0x800000000000000fff3217407ffffffffffffffc3508a4dc800000000000000f002e15e3 <|
  consChunk 288 0x7ffffffffffffff1eb56298f800000000000000727af9fac7fffffffffffffed967da6d3 <|
  consChunk 288 0x7ffffffffffffffe457edef67fffffffffffffffd609d30f80000000000000064eef918b <|
  consChunk 288 0x8000000000000001cc2a6f6c7ffffffffffffffb67418f567ffffffffffffffd43113127 <|
  consChunk 288 0x80000000000000000c27589e80000000000000014ee4613380000000000000026bf25749 <|
  consChunk 288 0x8000000000000000e71ff70e80000000000000038e409bea7ffffffffffffffe07db508e <|
  consChunk 288 0x7ffffffffffffffd02a0ab8180000000000000022a89179d7ffffffffffffffb0e504998 <|
  consChunk 288 0x800000038a89104a9f07d19a8000000368b18c5572ae8de77ffffffffffffffdf69bb66f <|
  consChunk 288 0x800000014fa10cf25d9396bd80000001f246abb0ec35da1480000002f9f3bcf2364ce93a <|
  consChunk 288 0x800000000dd72870d0e3854c800000007e560b75bf29006180000000e10d7ce3cc419265 <|
  consChunk 288 0x8000000014b4ba96a3fb977280000000298bcd21896450d4800000004c78e21f50431e5f <|
  consChunk 288 0x800000000408a81f3c38ed96800000000b98ead16cc1a6328000000006850b667218f857 <|
  consChunk 288 0x8000000009596f534ac1633c80000000004478078edae2768000000009ebe0c044159dc4 <|
  consChunk 288 0x8000000004828e02c17adb0e80000000057a116294d430d68000000001556f850231ea27 <|
  consChunk 288 0x8000000000491f79c8c0222b8000000005ccc5dd97c37c5a80000000009005dc6a1443f4 <|
  consChunk 288 0x80000000000000001fe767b3800000000025daf2307d8f31800000000302f1f29681a472 <|
  0x8000000000071794a02874c080000000000716fb84249f2b80000000000000000269d4ef

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7784` pass. -/
theorem node7784_first : firstCheck 7784 node7784 = true := by
  cega

/-- The fields `13` to `24` of the node `7784` pass. -/
theorem node7784_second : fieldsCheck 13 12 7784 node7784 = true := by
  cega

/-- The stored value of the node `7785`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7785 : ℕ :=
  consChunk 288 0x7fffffffffffffd70f26030d7fffffffffffffce637097dc800000000000003819ab5f83 <|
  consChunk 288 0x800000000000000e3a4feee57ffffffffffffffe6b3e21c68000000000000011972fd839 <|
  consChunk 288 0x7ffffffffffffff2aec6eed68000000000000006c44fe3e97fffffffffffffeec76702b8 <|
  consChunk 288 0x7ffffffffffffffe185aac5b80000000000000002bc6b0268000000000000005d89be725 <|
  consChunk 288 0x80000000000000023063c03c7ffffffffffffffbb102d8617ffffffffffffffce9f78c93 <|
  consChunk 288 0x80000000000000004789c0908000000000000000e7d49af2800000000000000270269ef3 <|
  consChunk 288 0x8000000000000000ee1e66ee8000000000000003390915e27ffffffffffffffe3d9c3361 <|
  consChunk 288 0x7ffffffffffffffd13904337800000000000000232bc57197ffffffffffffffb4b118869 <|
  consChunk 288 0x800000038317ba4bdbc1f14080000003612294e15a16bda87ffffffffffffffde649114f <|
  consChunk 288 0x800000014df0a06e3a8e572f80000001ef205669b06db25980000002f44cb461675a2f09 <|
  consChunk 288 0x800000000dd1496552bb45f4800000007e0ed60556f3ce9080000000e03dd1d5d93a16e6 <|
  consChunk 288 0x8000000014a561026bdd8bb080000000297b29a5d0d3d20f800000004c5ddea7f4866f08 <|
  consChunk 288 0x8000000003fde10944f5221b800000000b89c0cff470c2b880000000067f5177f6cae6a9 <|
  consChunk 288 0x800000000942ed2db246069b8000000000438808f829cd2c8000000009d876e185248e73 <|
  consChunk 288 0x80000000047a484b141f1ccc80000000056f3174dced71f0800000000152dcf3e6a415ae <|
  consChunk 288 0x800000000049ad425af33f5f8000000005ca4e4760b731b180000000008fdf0d544ef4c0 <|
  consChunk 288 0x80000000000000001fd50868800000000026ab70bed500cb800000000306decd20f9bfe6 <|
  0x8000000000070e510f6e36c08000000000070db7a77c4fe5800000000000000002683321

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7785` pass. -/
theorem node7785_first : firstCheck 7785 node7785 = true := by
  cega

/-- The fields `13` to `24` of the node `7785` pass. -/
theorem node7785_second : fieldsCheck 13 12 7785 node7785 = true := by
  cega

/-- The stored value of the node `7786`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7786 : ℕ :=
  consChunk 288 0x7fffffffffffffd41f675dcd7fffffffffffffcb68fcf15b800000000000003ae30ff45b <|
  consChunk 288 0x800000000000000c75dd621380000000000000009efce40880000000000000142936e7d9 <|
  consChunk 288 0x7ffffffffffffff372c7c0b3800000000000000660a27c527fffffffffffffeff8fcbd4a <|
  consChunk 288 0x7ffffffffffffffdec55a18580000000000000008034ff1e800000000000000562ac5983 <|
  consChunk 288 0x800000000000000292ea45437ffffffffffffffbfa9990237ffffffffffffffc92c53e51 <|
  consChunk 288 0x8000000000000000828a039d8000000000000000819d07e0800000000000000273ff0685 <|
  consChunk 288 0x8000000000000000f49a8f788000000000000002e3541f6d7ffffffffffffffe73288d83 <|
  consChunk 288 0x7ffffffffffffffd258eee4480000000000000023a25dadd7ffffffffffffffb890a804e <|
  consChunk 288 0x800000037ba2f2f96ff80cff80000003599274069c8781607ffffffffffffffdd675f103 <|
  consChunk 288 0x800000014c3ab34c639502b580000001ebf3f4a761b2c98a80000002ee9fe4bbd629d44f <|
  consChunk 288 0x800000000dcb2d7b65e96e51800000007dc54ac3b0e2907680000000df69d7a1b9316792 <|
  consChunk 288 0x80000000149623de815b437680000000296a6c438ebc7c20800000004c41f28aa657491b <|
  consChunk 288 0x8000000003f32027d65a3adf800000000b7abcead74e2f99800000000679a5a36ac4637a <|
  consChunk 288 0x80000000092c5d3c9e3432e38000000000429c901ffb39478000000009c52ab7919492e3 <|
  consChunk 288 0x800000000471ca1f8bf9b908800000000564235962de4bb58000000001504f67b3adb1ca <|
  consChunk 288 0x80000000004a327342d068308000000005c76978dd18792880000000008faf863901a720 <|
  consChunk 288 0x80000000000000001fc273cf8000000000277ad6c123ad3f80000000030aa62c2395f8e8 <|
  0x8000000000070502d0dd9b3e80000000000704691deafe6e800000000000000002668c24

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7786` pass. -/
theorem node7786_first : firstCheck 7786 node7786 = true := by
  cega

/-- The fields `13` to `24` of the node `7786` pass. -/
theorem node7786_second : fieldsCheck 13 12 7786 node7786 = true := by
  cega

/-- The stored value of the node `7787`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7787 : ℕ :=
  consChunk 288 0x7fffffffffffffd137128cb37fffffffffffffc877423740800000000000003da379e6c0 <|
  consChunk 288 0x800000000000000ab19c67b68000000000000002d0849cf58000000000000016b68d805a <|
  consChunk 288 0x7ffffffffffffff4379d903b8000000000000005fc904d917ffffffffffffff12b7d39df <|
  consChunk 288 0x7ffffffffffffffdc1500e748000000000000000d389cacb8000000000000004ecddf1c4 <|
  consChunk 288 0x8000000000000002f3d586347ffffffffffffffc44085aba7ffffffffffffffc3d556ba4 <|
  consChunk 288 0x8000000000000000bd2f1f1180000000000000001c33c17680000000000000027780685c <|
  consChunk 288 0x8000000000000000fa90298580000000000000028d1bf03a7ffffffffffffffea8824f4c <|
  consChunk 288 0x7ffffffffffffffd38b0f1f1800000000000000240bbc5fb7ffffffffffffffbc845b3f4 <|
  consChunk 288 0x80000003742a8a8c20f5b1dd800000035200fdabeb7699f07ffffffffffffffdc73026ba <|
  consChunk 288 0x800000014a7f222e647e0c7980000001e8c15fc5d8539f9380000002e8ed20270eb3944c <|
  consChunk 288 0x800000000dc4d19e13002a1c800000007d79507ece5d525e80000000de916d1cc84aff75 <|
  consChunk 288 0x800000001486ff869369d72e8000000029598c05548c9fc1800000004c250bd9727e694c <|
  consChunk 288 0x8000000003e8655187dec5eb800000000b6bdd2bcc3215e880000000067406f84e3629ef <|
  consChunk 288 0x800000000915c025f2a80ffb800000000041b5ba51a1ae4c8000000009b1fb56ae27db1d <|
  consChunk 288 0x8000000004691478fe726065800000000558e7b5595bfa0480000000014dc758931f7dbf <|
  consChunk 288 0x80000000004aae8302d0b4248000000005c4159fec192dc780000000008f7746ba202bdd <|
  consChunk 288 0x80000000000000001fafa87a8000000000284865ed822b2380000000030e44a5fa89edf1 <|
  0x800000000006fbaa0b5dfa7d800000000006fb100e5ea74380000000000000000264e00b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7787` pass. -/
theorem node7787_first : firstCheck 7787 node7787 = true := by
  cega

/-- The fields `13` to `24` of the node `7787` pass. -/
theorem node7787_second : fieldsCheck 13 12 7787 node7787 = true := by
  cega

/-- The stored value of the node `7788`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7788 : ℕ :=
  consChunk 288 0x7fffffffffffffce55db0cd97fffffffffffffc58de83bfd80000000000000405b43829a <|
  consChunk 288 0x8000000000000008ed5c23d980000000000000050006d08880000000000000193f6e387e <|
  consChunk 288 0x7ffffffffffffff4fd83046b8000000000000005980637e97ffffffffffffff25f1b70d0 <|
  consChunk 288 0x7ffffffffffffffd972e002d800000000000000125f3ce4c800000000000000476f63576 <|
  consChunk 288 0x80000000000000035338d2c17ffffffffffffffc8d511d0f7ffffffffffffffbe988204b <|
  consChunk 288 0x8000000000000000f77d19067fffffffffffffffb791d98680000000000000027aae6b60 <|
  consChunk 288 0x8000000000000000fffc4a548000000000000002365e64a67ffffffffffffffeddaa8bb6 <|
  consChunk 288 0x7ffffffffffffffd4d08204e80000000000000024675eaa87ffffffffffffffc08ca6b6f <|
  consChunk 288 0x800000036cae62c2b5079314800000034a6e15a086a2f8e67ffffffffffffffdb88432a2 <|
  consChunk 288 0x8000000148bdd2a6bc9ac55a80000001e5887ce7c613030580000002e33448cd2e660b34 <|
  consChunk 288 0x800000000dbe3336cde340f3800000007d2ad25b187d76f780000000ddb477e8c8702ec5 <|
  consChunk 288 0x800000001477f17729261bd780000000294881dcd92fd760800000004c071ba1097b5269 <|
  consChunk 288 0x8000000003ddb0669e8c588b800000000b5d206297d1006480000000066e74f59aca550e <|
  consChunk 288 0x8000000008ff16e51b26697c800000000040d3a170073c9080000000099ee86d39ad1769 <|
  consChunk 288 0x80000000046028af14f5a30580000000054d7f3f35169c6880000000014b456bc4b2e466 <|
  consChunk 288 0x80000000004b20e830e8d7d98000000005c0514a528b012a80000000008f364d20875166 <|
  consChunk 288 0x80000000000000001f9ca50780000000002913568ccb2b45800000000311b6e7cd4bb85c <|
  0x800000000006f246eb197e64800000000006f1aca5080599800000000000000002632ee4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7788` pass. -/
theorem node7788_first : firstCheck 7788 node7788 = true := by
  cega

/-- The fields `13` to `24` of the node `7788` pass. -/
theorem node7788_second : fieldsCheck 13 12 7788 node7788 = true := by
  cega

/-- The stored value of the node `7789`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7789 : ℕ :=
  consChunk 288 0x7fffffffffffffcb7ba095b87fffffffffffffc2acc547a780000000000000430a9a6c2e <|
  consChunk 288 0x8000000000000007290ac78580000000000000072d92f9f8800000000000001bc3ed8c7a <|
  consChunk 288 0x7ffffffffffffff5c49b03b5800000000000000532fa56cc7ffffffffffffff393efddd1 <|
  consChunk 288 0x7ffffffffffffffd6ddcad0f800000000000000177929923800000000000000400ce8835 <|
  consChunk 288 0x8000000000000003b11cd73c7ffffffffffffffcd673c5c37ffffffffffffffb9749a8da <|
  consChunk 288 0x8000000000000001317101397fffffffffffffff53b7cdce80000000000000027d89dbf2 <|
  consChunk 288 0x800000000000000104de92768000000000000001df216c3d7fffffffffffffff12a003a1 <|
  consChunk 288 0x7ffffffffffffffd62a151f180000000000000024b4f319d7ffffffffffffffc4a993610 <|
  consChunk 288 0x80000003652e80b516586d7c8000000342d9c0053e7cc86e7ffffffffffffffdaa7c19c3 <|
  consChunk 288 0x8000000146f6bbdc095219ef80000001e24948869b2dd0b580000002dd7560dd6aee6286 <|
  consChunk 288 0x800000000db75099c22342dd800000007cd9c38f27309bbc80000000dcd2eacaa5024160 <|
  consChunk 288 0x800000001468f8b8c0c58bff80000000293749a2739d8dde800000004be81815ceb35190 <|
  consChunk 288 0x8000000003d301693db440a8800000000b4e8668f34470ca800000000668ef9e1f46255e <|
  consChunk 288 0x8000000008e863239cd0f08180000000003ff65342c518ee80000000098bf293f15f2f40 <|
  consChunk 288 0x80000000045708c35c490d72800000000541ead841be7e55800000000148ca8ade41f4b7 <|
  consChunk 288 0x80000000004b892ce4dab1f28000000005bc1b9f85560af680000000008eec9f56903abb <|
  consChunk 288 0x80000000000000001f896821800000000029dae6bede4e40800000000314f9d2473e4caf <|
  0x800000000006e8d98b28f566800000000006e83efd0666748000000000000000026178c2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7789` pass. -/
theorem node7789_first : firstCheck 7789 node7789 = true := by
  cega

/-- The fields `13` to `24` of the node `7789` pass. -/
theorem node7789_second : fieldsCheck 13 12 7789 node7789 = true := by
  cega

/-- The stored value of the node `7790`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7790 : ℕ :=
  consChunk 288 0x7fffffffffffffc8a87f64ac7fffffffffffffbfd3ef431c8000000000000045b16f11c9 <|
  consChunk 288 0x800000000000000564c09a5e8000000000000009590a4235800000000000001e43ebf1eb <|
  consChunk 288 0x7ffffffffffffff68ce86b968000000000000004cd6f3d987ffffffffffffff4c9ef362b <|
  consChunk 288 0x7ffffffffffffffd4555c7b88000000000000001c8711fe380000000000000038a5b2a60 <|
  consChunk 288 0x80000000000000040d7bae8a7ffffffffffffffd1f6d84387ffffffffffffffb4697136d <|
  consChunk 288 0x80000000000000016afe86837ffffffffffffffef0b047718000000000000002800fb2ba <|
  consChunk 288 0x80000000000000010939dc5f80000000000000018775be557fffffffffffffff475e357b <|
  consChunk 288 0x7ffffffffffffffd7982cdd480000000000000024f466de47ffffffffffffffc8da9bfae <|
  consChunk 288 0x800000035dab17061b6e724b800000033b442ab8d7ca43617ffffffffffffffd9d1eb48e <|
  consChunk 288 0x800000014529eb71866a940580000001df03dd04952258a780000002d7b093a945ec5f58 <|
  consChunk 288 0x800000000db02940db85ef55800000007c86216ebbe16d9d80000000dbecc93e2897a623 <|
  consChunk 288 0x80000000145a15f37afdea39800000002925e273a4657c73800000004bc7fda916efd6dd <|
  consChunk 288 0x8000000003c8588e3c11bc61800000000b4010281b1f12a0800000000663776f37a5801d <|
  consChunk 288 0x8000000008d1a7686e1eaf4880000000003f1dca0ef4d59f8000000009791b639a9e3049 <|
  consChunk 288 0x80000000044db78a3b312edf8000000005362b9e5736bda680000000014657e73cf3282a <|
  consChunk 288 0x80000000004be6ffca86118c8000000005b77484764a150580000000008e9a524b2ad304 <|
  consChunk 288 0x80000000000000001f75f08680000000002a9e69293ec2498000000003180a8ce5576609 <|
  0x800000000006df620d428e02800000000006dec73816643b8000000000000000025fbdb5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7790` pass. -/
theorem node7790_first : firstCheck 7790 node7790 = true := by
  cega

/-- The fields `13` to `24` of the node `7790` pass. -/
theorem node7790_second : fieldsCheck 13 12 7790 node7790 = true := by
  cega

/-- The stored value of the node `7791`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7791 : ℕ :=
  consChunk 288 0x7fffffffffffffc5dcd30bea7fffffffffffffbd03beb52580000000000000484f71bf45 <|
  consChunk 288 0x8000000000000003a0c1c683800000000000000b821d75388000000000000020bf137cfb <|
  consChunk 288 0x7ffffffffffffff7564cc390800000000000000467747cf77ffffffffffffff600e8ecb4 <|
  consChunk 288 0x7ffffffffffffffd1d9fff8780000000000000021884e7c8800000000000000313ac4fc0 <|
  consChunk 288 0x800000000000000468404d3a7ffffffffffffffd683898e57ffffffffffffffaf77edb9f <|
  consChunk 288 0x8000000000000001a40fa9ab7ffffffffffffffe8e908c568000000000000002823900a8 <|
  consChunk 288 0x80000000000000010d14433480000000000000012f773bca7fffffffffffffff7bdd2530 <|
  consChunk 288 0x7ffffffffffffffd91abf6e48000000000000002525e6e407ffffffffffffffcd1ea72d0 <|
  consChunk 288 0x800000035624863595c5c8228000000333adadb4813d56b17ffffffffffffffd906f9c5e <|
  consChunk 288 0x800000014357859e564a4a8080000001dbb872ce316a2a7980000002d1e635dd2b202003 <|
  consChunk 288 0x800000000da8bdc8193b3694800000007c2ff34e5ae240d880000000db022779ba7000aa <|
  consChunk 288 0x80000000144b4b26f70e13a78000000029144e5a612819be800000004ba6cec699b1616f <|
  consChunk 288 0x8000000003bdb642e075383e800000000b31bf5fda9a81ee80000000065e0d3c2e0fa3be <|
  consChunk 288 0x8000000008bae713b16b6ed580000000003e49e859f0c39d800000000966654c545a0f6d <|
  consChunk 288 0x80000000044438a83a8567a680000000052a42f1af413f0e800000000143eee92f249aec <|
  consChunk 288 0x80000000004c3a3ee8d66b438000000005b25ca13239eb0080000000008e3f8e07c42de4 <|
  consChunk 288 0x80000000000000001f623d0380000000002b5d4fbb08885880000000031ae68bf1885e57 <|
  0x800000000006d5e0991f8a0a800000000006d5457df799da8000000000000000025dfdcc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7791` pass. -/
theorem node7791_first : firstCheck 7791 node7791 = true := by
  cega

/-- The fields `13` to `24` of the node `7791` pass. -/
theorem node7791_second : fieldsCheck 13 12 7791 node7791 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
