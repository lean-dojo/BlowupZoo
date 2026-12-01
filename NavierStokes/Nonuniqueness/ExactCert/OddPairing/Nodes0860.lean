/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0848
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6880` to `6887` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6880` to `6887`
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

* `node6880` to `node6887`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6880_first`, `_second` to `node6887_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6880`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6880 : ℕ :=
  consChunk 288 0x7ffffffffffffdcdb2cfd6557ffffffffffffab7a3d9cd0980000000000000f2cd43409c <|
  consChunk 288 0x7ffffffffffffe70a4646c68800000000000013decd505a7800000000000026a54ebccf9 <|
  consChunk 288 0x80000000000000def175803d7fffffffffffff43050c202b80000000000000a643dbd1b8 <|
  consChunk 288 0x7fffffffffffff9340afdb088000000000000075a77ecb047fffffffffffff7e311dba1f <|
  consChunk 288 0x80000000000000633ff3fc0e80000000000000453f5aa8857fffffffffffffd80ac90bc5 <|
  consChunk 288 0x7ffffffffffffffdbb8d555f7fffffffffffffbd2cdacdcc800000000000000f3978af85 <|
  consChunk 288 0x8000000000000005e7fe51027fffffffffffffc09774031c800000000000002b7bfa19e2 <|
  consChunk 288 0x800000000000002a49e1d7f48000000000000012acbcc5d480000000000000264d55bf44 <|
  consChunk 288 0x80000000093ebe6ba403ba0980000000013fc768c8726703800000000000000b8169ee0f <|
  consChunk 288 0x8000000000e53f84e22bdc1d8000000001adca7e0c6ef2a180000000027b470cdd5c941d <|
  consChunk 288 0x800000000015c0151a971b36800000000052aadb5e9efdc08000000000abe0ec237a2672 <|
  consChunk 288 0x80000000001517fd374d4f6080000000002128934cb8bbdb80000000003d96dd03bc9499 <|
  consChunk 288 0x800000000005871a8facdb1c80000000000c93605d8629588000000000062338d4640067 <|
  consChunk 288 0x800000000006c8dc193d6742800000000000c645e9d15fce800000000008ea1a9689587c <|
  consChunk 288 0x800000000002ff5b9eb3d729800000000002eb21baa932008000000000020f67217bd4c6 <|
  consChunk 288 0x80000000000058cb841b4cfb800000000003d03448c5a1258000000000005f9250b3d3d5 <|
  consChunk 288 0x8000000000000031fa9c07d880000000000078ee8b93535c800000000001a0702ca4af5c <|
  0x8000000000015e15185dad9b800000000000e450206d475a800000000000000047baf7c5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6880` pass. -/
theorem node6880_first : firstCheck 6880 node6880 = true := by
  cega

/-- The fields `13` to `24` of the node `6880` pass. -/
theorem node6880_second : fieldsCheck 13 12 6880 node6880 = true := by
  cega

/-- The stored value of the node `6881`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6881 : ℕ :=
  consChunk 288 0x7ffffffffffffdc96a018f3b7ffffffffffffaa93c4b7fa580000000000000f42955dcad <|
  consChunk 288 0x7ffffffffffffe6c49b243118000000000000140426bc9a78000000000000271378ac267 <|
  consChunk 288 0x80000000000000e11143c8037fffffffffffff4061eab23a80000000000000a75b4d486f <|
  consChunk 288 0x7fffffffffffff912d93865780000000000000763fe9425a7fffffffffffff7ccfda7ce8 <|
  consChunk 288 0x800000000000006400417d1680000000000000461f42caee7fffffffffffffd7f0ef748a <|
  consChunk 288 0x7ffffffffffffffd82a96ee57fffffffffffffbc4293b13b800000000000000fe1c1c613 <|
  consChunk 288 0x8000000000000005974999737fffffffffffffc023782899800000000000002c01b4a4b9 <|
  consChunk 288 0x800000000000002a91eb22fe80000000000000132a728fc88000000000000026cfea40e1 <|
  consChunk 288 0x80000000095f186f1ab3f0c4800000000146724cde1f50cc800000000000000bc76abb85 <|
  consChunk 288 0x8000000000e8fa277590fbeb8000000001b3651d74163135800000000285649d99dab86f <|
  consChunk 288 0x800000000016018a1ba196e6800000000054144face842e18000000000ae13ed42655163 <|
  consChunk 288 0x80000000001558a2c9b6e5bc800000000021b8610afd730c80000000003e61860009dc68 <|
  consChunk 288 0x8000000000059b53ed3bcf1d80000000000cd21d778465858000000000063e8ffe5add76 <|
  consChunk 288 0x800000000006e69ce33d2bcc800000000000cc01ed8d395a800000000008fe9a351c1e02 <|
  consChunk 288 0x80000000000304b3bb4dc18b800000000002f59102c2f8888000000000021ac469bc71de <|
  consChunk 288 0x8000000000005bc342ce505b800000000003e20afdca61ba800000000000626a0231a4c7 <|
  consChunk 288 0x80000000000000331a554e898000000000007c94f337f1ce800000000001a3b7f7c30414 <|
  0x8000000000015f9cfb034483800000000000e66f4e97b75a800000000000000047f3e2a3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6881` pass. -/
theorem node6881_first : firstCheck 6881 node6881 = true := by
  cega

/-- The fields `13` to `24` of the node `6881` pass. -/
theorem node6881_second : fieldsCheck 13 12 6881 node6881 = true := by
  cega

/-- The stored value of the node `6882`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6882 : ℕ :=
  consChunk 288 0x7ffffffffffffdc5319081e87ffffffffffffa9aca543c8180000000000000f571bc336b <|
  consChunk 288 0x7ffffffffffffe67ea85197e80000000000001428d63b6a7800000000000027822fae9ca <|
  consChunk 288 0x80000000000000e33013c8db7fffffffffffff3db6e3277b80000000000000a86bdad242 <|
  consChunk 288 0x7fffffffffffff8f100e20708000000000000076d2161a097fffffffffffff7b6e19a75d <|
  consChunk 288 0x8000000000000064bdb9d1e780000000000000470132c1737fffffffffffffd7da50d6bf <|
  consChunk 288 0x7ffffffffffffffd47f819cf7fffffffffffffbb55d2e98d80000000000000108f723e78 <|
  consChunk 288 0x800000000000000541ff0a577fffffffffffffbfb204ff86800000000000002c88d7b6f4 <|
  consChunk 288 0x800000000000002ad833d4418000000000000013abc8f3238000000000000027540ed5e3 <|
  consChunk 288 0x80000000097ff98a7a255d2a80000000014d473ddb57a269800000000000000c0f3b6bb6 <|
  consChunk 288 0x8000000000ecc85f2f9ca7738000000001b9152bafe00d4180000000028fb6cf6aae1fee <|
  consChunk 288 0x80000000001643b202fef33f80000000005585579b7cda9f8000000000b04f275ea866fa <|
  consChunk 288 0x8000000000159a56200730848000000000224b0f570de55980000000003f2f3e9241a0de <|
  consChunk 288 0x800000000005afe2d7673a6780000000000d123f4d8759f78000000000065a5db899ec92 <|
  consChunk 288 0x80000000000704ee26becfd3800000000000d1ec8631218b800000000009134f10bb1abd <|
  consChunk 288 0x8000000000030a12c7202588800000000003002a09fe629c8000000000022660f571e0d5 <|
  consChunk 288 0x8000000000005ed51110cb5e800000000003f43c146bccaf80000000000065635c30f918 <|
  consChunk 288 0x80000000000000344178111b8000000000008056b9d2cdc3800000000001a7070ff6be0c <|
  0x80000000000161289fc97400800000000000e8965aeb7c2c8000000000000000482cf168

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6882` pass. -/
theorem node6882_first : firstCheck 6882 node6882 = true := by
  cega

/-- The fields `13` to `24` of the node `6882` pass. -/
theorem node6882_second : fieldsCheck 13 12 6882 node6882 = true := by
  cega

/-- The stored value of the node `6883`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6883 : ℕ :=
  consChunk 288 0x7ffffffffffffdc10bf6e1137ffffffffffffa8c5096b48f80000000000000f6a42832a4 <|
  consChunk 288 0x7ffffffffffffe6388155b3c8000000000000144cbfd4ddd800000000000027f15c2821a <|
  consChunk 288 0x80000000000000e54cdaffaf7fffffffffffff3b0439228680000000000000a97449f89d <|
  consChunk 288 0x7fffffffffffff8ce838ba3780000000000000775d2123057fffffffffffff7a0ca1cd54 <|
  consChunk 288 0x800000000000006577bdc5b78000000000000047e52915747fffffffffffffd7c78062bb <|
  consChunk 288 0x7ffffffffffffffd0b2b61e07fffffffffffffba66cd807c8000000000000011428b1fc1 <|
  consChunk 288 0x8000000000000004e81314507fffffffffffffbf438ea0a0800000000000002d116965b3 <|
  consChunk 288 0x800000000000002b1c8c20ce8000000000000014310069018000000000000027d9a3459b <|
  consChunk 288 0x8000000009a1615f549445cf8000000001544695e6d2c9a9800000000000000c58c78280 <|
  consChunk 288 0x8000000000f0a9c8a0bbce7f8000000001bed9c3be0b305b80000000029a3d3b01d42a21 <|
  consChunk 288 0x800000000016867c0163842b800000000056fdaea13304488000000000b2920961ed9af0 <|
  consChunk 288 0x800000000015dcf9b12c1d4d800000000022e0707b6cd35980000000003fffba78eaf5f1 <|
  consChunk 288 0x800000000005c4c9c1f96e6f80000000000d53b5719e1610800000000006769812fcf9b1 <|
  consChunk 288 0x80000000000723c98ccd8fdb800000000000d8083e99ddd78000000000092829179db516 <|
  consChunk 288 0x8000000000030f7267f50c468000000000030aee21128b7680000000000232389000e60c <|
  consChunk 288 0x800000000000620288d9217d80000000000406c4d8f890b58000000000006880b8a05bb1 <|
  consChunk 288 0x8000000000000035703c0c0f8000000000008434fc30a3c3800000000001aa5c87a22d2a <|
  0x80000000000162b821bec396800000000000eac581a02848800000000000000048661d5a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6883` pass. -/
theorem node6883_first : firstCheck 6883 node6883 = true := by
  cega

/-- The fields `13` to `24` of the node `6883` pass. -/
theorem node6883_second : fieldsCheck 13 12 6883 node6883 = true := by
  cega

/-- The stored value of the node `6884`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6884 : ℕ :=
  consChunk 288 0x7ffffffffffffdbcfb85f49e7ffffffffffffa7dd193fd3c80000000000000f7be75f0ef <|
  consChunk 288 0x7ffffffffffffe5f23742a0a8000000000000146fc9ed9c980000000000002860e92fc6e <|
  consChunk 288 0x80000000000000e766afc5a17fffffffffffff384a2501e880000000000000aa7383dab0 <|
  consChunk 288 0x7fffffffffffff8ab61a08ca8000000000000077e03b8ded7fffffffffffff78ac199afb <|
  consChunk 288 0x80000000000000662dbdd9d48000000000000048cb22ef017fffffffffffffd7b8fae3bb <|
  consChunk 288 0x7ffffffffffffffccc04bd167fffffffffffffb975ae3ade8000000000000011fb17a3a1 <|
  consChunk 288 0x8000000000000004897078047fffffffffffffbed87e7922800000000000002d9b6f5743 <|
  consChunk 288 0x800000000000002b5ec675038000000000000014ba51e84b8000000000000028608e8e12 <|
  consChunk 288 0x8000000009c35087957b517380000000015b71010a8b76b5800000000000000ca4011931 <|
  consChunk 288 0x8000000000f49e40fb6bb2948000000001c4b25c854767138000000002a4f7ff9f95e030 <|
  consChunk 288 0x800000000016c9dbc67c11a28000000000587d3052e038e68000000000b4dc34d89853df <|
  consChunk 288 0x800000000016207a7906a02e800000000023786754a13238800000000040d2c6b8d1fb53 <|
  consChunk 288 0x800000000005da0b008b042780000000000d96763fe1ec178000000000069337f49874fb <|
  consChunk 288 0x800000000007432b25a047af800000000000de576261d2fa8000000000093d1d0d4405fc <|
  consChunk 288 0x80000000000314ce238eaf0880000000000315de81ef41388000000000023e4882ee9693 <|
  consChunk 288 0x800000000000654d1de2361f80000000000419a3cd3e437c8000000000006bc44c675bb0 <|
  consChunk 288 0x8000000000000036a6dad59a8000000000008830cc1ec38e800000000001adb7d7b92ef4 <|
  0x800000000001644b7d42218b800000000000ecfcd18fe1828000000000000000489f6e18

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6884` pass. -/
theorem node6884_first : firstCheck 6884 node6884 = true := by
  cega

/-- The fields `13` to `24` of the node `6884` pass. -/
theorem node6884_second : fieldsCheck 13 12 6884 node6884 = true := by
  cega

/-- The stored value of the node `6885`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6885 : ℕ :=
  consChunk 288 0x7ffffffffffffdb902399b707ffffffffffffa6f4f7ca04980000000000000f8bed50cd5 <|
  consChunk 288 0x7ffffffffffffe5abd67120580000000000001491dfa68ba800000000000028d0c7257fb <|
  consChunk 288 0x80000000000000e97ce7c71f7fffffffffffff3588c80de080000000000000ab68b5241a <|
  consChunk 288 0x7fffffffffffff8879994a9180000000000000785ac23f1a7fffffffffffff774ced6d87 <|
  consChunk 288 0x8000000000000066df4a87d78000000000000049b31b04397fffffffffffffd7af1481ea <|
  consChunk 288 0x7ffffffffffffffc8a60dca07fffffffffffffb8828d08e28000000000000012b9345eeb <|
  consChunk 288 0x800000000000000425f2001f7fffffffffffffbe71284d54800000000000002e26edb289 <|
  consChunk 288 0x800000000000002b9eb9d4a1800000000000001547e8505c8000000000000028e8c4d714 <|
  consChunk 288 0x8000000009e5c9303ff81ea6800000000162c7a0558c4633800000000000000cf0e67e4a <|
  consChunk 288 0x8000000000f8a60ddb0e9e8c8000000001ca9f0372314d938000000002afe8123a4f61a2 <|
  consChunk 288 0x8000000000170dcc8d5ef56380000000005a03eccf706c008000000000b72d9e22b5ef48 <|
  consChunk 288 0x80000000001664d66fd6770c80000000002412f21d74c708800000000041a859a9f3f8c8 <|
  consChunk 288 0x800000000005efa8a7c081e680000000000dda834356a4d9800000000006b03b149d8511 <|
  consChunk 288 0x80000000000763130022fd7a800000000000e4dbd5fd0cc780000000000952278df0474b <|
  consChunk 288 0x8000000000031a2485f9eb7880000000000320fc3cbee9fb8000000000024a9091c08867 <|
  consChunk 288 0x80000000000068b5fca90ded8000000000042cd9750877e28000000000006f30067dca07 <|
  consChunk 288 0x8000000000000037e58fef2c8000000000008c4b1fcbd845800000000001b119179a5657 <|
  0x80000000000165e3194b3c1c800000000000ef3d05e0a869800000000000000048d8b6e0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6885` pass. -/
theorem node6885_first : firstCheck 6885 node6885 = true := by
  cega

/-- The fields `13` to `24` of the node `6885` pass. -/
theorem node6885_second : fieldsCheck 13 12 6885 node6885 = true := by
  cega

/-- The stored value of the node `6886`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6886 : ℕ :=
  consChunk 288 0x7ffffffffffffdb521a1cbce7ffffffffffffa60cc18455d80000000000000f9a3dcded7 <|
  consChunk 288 0x7ffffffffffffe565655309e800000000000014b2f216bdf80000000000002940ed084d8 <|
  consChunk 288 0x80000000000000eb8f27ff927fffffffffffff32c025cf2280000000000000ac535e729a <|
  consChunk 288 0x7fffffffffffff8632779bc28000000000000078cc49e90b7fffffffffffff75ef41caa7 <|
  consChunk 288 0x80000000000000678c1d0c4c800000000000004a9d08dda37fffffffffffffd7a9ef74f4 <|
  consChunk 288 0x7ffffffffffffffc463db8507fffffffffffffb78d6a92d280000000000000137d1308fb <|
  consChunk 288 0x8000000000000003bd5f3c427fffffffffffffbe0dc45d50800000000000002eb3e64c79 <|
  consChunk 288 0x800000000000002bdc42e7158000000000000015d9dcebeb8000000000000029724a98a3 <|
  consChunk 288 0x800000000a08cf646a06f64480000000016a4c16af4c54dd800000000000000d3f854fc0 <|
  consChunk 288 0x8000000000fcc1eff405edf28000000001d0a077e11f66658000000002bb0f622728e2d2 <|
  consChunk 288 0x80000000001752528d35792080000000005b92326f8a32d58000000000b9869b55798357 <|
  consChunk 288 0x800000000016aa1f731d3049800000000024b02f8f5fb6bc800000000042809a5ab06cf6 <|
  consChunk 288 0x80000000000605a47ee09bcb80000000000e1feb4de34140800000000006cda4eef366b4 <|
  consChunk 288 0x8000000000078385ee462dc5800000000000eb97076365b4800000000009674e6906e8a1 <|
  consChunk 288 0x8000000000031f77a44213738000000000032c482f46a2f180000000000257137214d12a <|
  consChunk 288 0x8000000000006c3df97b77428000000000044068b965879380000000000072c581a8377b <|
  consChunk 288 0x80000000000000392c98d7b28000000000009084c7ab41c7800000000001b481148e6636 <|
  0x800000000001677ec307c030800000000000f185c44676c080000000000000004912204f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6886` pass. -/
theorem node6886_first : firstCheck 6886 node6886 = true := by
  cega

/-- The fields `13` to `24` of the node `6886` pass. -/
theorem node6886_second : fieldsCheck 13 12 6886 node6886 = true := by
  cega

/-- The stored value of the node `6887`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6887 : ℕ :=
  consChunk 288 0x7ffffffffffffdb15ae76d857ffffffffffffa5248c9d14880000000000000fa6c86a95c <|
  consChunk 288 0x7ffffffffffffe51ee4a32ca800000000000014d2f815e38800000000000029b1583ca41 <|
  consChunk 288 0x80000000000000ed9d62838c7fffffffffffff2ff02413b080000000000000ad335155e4 <|
  consChunk 288 0x7fffffffffffff83e05141658000000000000079349e20137fffffffffffff7492f5da68 <|
  consChunk 288 0x80000000000000683416b206800000000000004b88e096a07fffffffffffffd7a97dd05b <|
  consChunk 288 0x7ffffffffffffffbffb96eeb7fffffffffffffb69630ead6800000000000001446fa07b1 <|
  consChunk 288 0x80000000000000034f6cf8da7fffffffffffffbdae700704800000000000002f425840dc <|
  consChunk 288 0x800000000000002c17436e5280000000000000167037d9fd8000000000000029fd343a86 <|
  consChunk 288 0x800000000a2c68f762351c6d800000000172007c4fd50d7f800000000000000d8ffa5c7b <|
  consChunk 288 0x800000000100f31c51eac2678000000001d6b820ff22a2f78000000002c670cac316c20e <|
  consChunk 288 0x800000000017977a7a3158b280000000005d288a71333b678000000000bbe7de5b8f045f <|
  consChunk 288 0x800000000016f079f552309c800000000025505d1ff5c0e58000000000435bdd92bed144 <|
  consChunk 288 0x8000000000061c000542d65080000000000e66c9c320040f800000000006eb7e7a57f9c9 <|
  consChunk 288 0x800000000007a48d47873ff5800000000000f289faa0ad688000000000097ca003d9beb0 <|
  consChunk 288 0x80000000000324ccde35802080000000000337c308b799b680000000000263d6a278ae6a <|
  consChunk 288 0x8000000000006fe5936ee2f28000000000045456cb09e3be80000000000076860bd46240 <|
  consChunk 288 0x800000000000003a7c351ea880000000000094de6d4a84dc800000000001b7f143ba48dd <|
  0x800000000001691e804b1918800000000000f3d7556469038000000000000000494ba14d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6887` pass. -/
theorem node6887_first : firstCheck 6887 node6887 = true := by
  cega

/-- The fields `13` to `24` of the node `6887` pass. -/
theorem node6887_second : fieldsCheck 13 12 6887 node6887 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
