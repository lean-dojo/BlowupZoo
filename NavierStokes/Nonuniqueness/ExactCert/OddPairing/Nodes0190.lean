/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0178
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1520` to `1527` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1520` to `1527`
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

* `node1520` to `node1527`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1520_first`, `_second` to `node1527_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1520`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1520 : ℕ :=
  consChunk 288 0x8000000000000000317c3bd780000000000000011257bd857fffffffffffffff0bacaf85 <|
  consChunk 288 0x8000000000000000285374517fffffffffffffffc8d31d527fffffffffffffffb3d37b7a <|
  consChunk 288 0x7fffffffffffffffe8ce6b06800000000000000015dca1fa7fffffffffffffffe05f4e80 <|
  consChunk 288 0x80000000000000000b115eb37ffffffffffffffff44770ff800000000000000016391d2e <|
  consChunk 288 0x7ffffffffffffffff7040fd17ffffffffffffffff74a75fc80000000000000000ae9557d <|
  consChunk 288 0x7ffffffffffffffffd67abf080000000000000000a29ff5c8000000000000000000cbceb <|
  consChunk 288 0x7ffffffffffffffffea19370800000000000000006098c347ffffffffffffffffab0500d <|
  consChunk 288 0x7ffffffffffffffffb78840a7ffffffffffffffffe8f46707ffffffffffffffff98ecb33 <|
  consChunk 288 0x80000000000000007cb479ab800000000000000072cf3fe87fffffffffffffffffe1de5a <|
  consChunk 288 0x80000000000000004208601080000000000000005346166a800000000000000070ad0b4d <|
  consChunk 288 0x800000000000000004b78e77800000000000000027b3619c800000000000000036385b9a <|
  consChunk 288 0x80000000000000000e4e8949800000000000000016dcbd8d80000000000000001f493f7d <|
  consChunk 288 0x800000000000000000572622800000000000000009fe47c2800000000000000005511081 <|
  consChunk 288 0x80000000000000000354ed83800000000000000000d7ab328000000000000000078d017e <|
  consChunk 288 0x800000000000000003ab8940800000000000000000775d3e80000000000000000347b4be <|
  consChunk 288 0x800000000000000000aecd98800000000000000002034ca8800000000000000000985667 <|
  consChunk 288 0x80000000000000001c7081048000000000000000006d4fb180000000000000000108021e <|
  0x8000000000000209fd5aae59800000000000019a564349398000000000000001a713107c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1520` pass. -/
theorem node1520_first : firstCheck 1520 node1520 = true := by
  cega

/-- The fields `13` to `24` of the node `1520` pass. -/
theorem node1520_second : fieldsCheck 13 12 1520 node1520 = true := by
  cega

/-- The stored value of the node `1521`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1521 : ℕ :=
  consChunk 288 0x80000000000000003073a76380000000000000010ddb03157fffffffffffffff0fae459e <|
  consChunk 288 0x8000000000000000277d7bcc7fffffffffffffffc9e6811c7fffffffffffffffb53e08d5 <|
  consChunk 288 0x7fffffffffffffffe957d2d58000000000000000157543917fffffffffffffffe10cd6a0 <|
  consChunk 288 0x80000000000000000ad1580a7ffffffffffffffff49676b0800000000000000015b8e831 <|
  consChunk 288 0x7ffffffffffffffff73f6e4d7ffffffffffffffff76b8a1680000000000000000aa23402 <|
  consChunk 288 0x7ffffffffffffffffd84127b800000000000000009f4e10a80000000000000000017821c <|
  consChunk 288 0x7ffffffffffffffffe9d40ed800000000000000005e1556e7ffffffffffffffffac43de6 <|
  consChunk 288 0x7ffffffffffffffffb8e8fbd7ffffffffffffffffe8b263f7ffffffffffffffff9b10a93 <|
  consChunk 288 0x80000000000000009b5ce50180000000000000008d07c62e7fffffffffffffffffea63fe <|
  consChunk 288 0x800000000000000057b1b62580000000000000006c06edff80000000000000008e8ba27c <|
  consChunk 288 0x800000000000000006b1ba548000000000000000376d521f800000000000000049f45d5b <|
  consChunk 288 0x80000000000000001587acf9800000000000000021e33dfd80000000000000002d4ff1f9 <|
  consChunk 288 0x80000000000000000053eac080000000000000000f5071cd8000000000000000082c12c7 <|
  consChunk 288 0x8000000000000000046d11ca800000000000000001b1923980000000000000000b669737 <|
  consChunk 288 0x800000000000000005790de78000000000000000007173a58000000000000000058a3e47 <|
  consChunk 288 0x8000000000000000015af7108000000000000000027b6b7280000000000000000142abf8 <|
  consChunk 288 0x80000000000000001c00ec57800000000000000000e164768000000000000000011b1fda <|
  0x800000000000021f3996636880000000000001972761c6f18000000000000001a71a53e7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1521` pass. -/
theorem node1521_first : firstCheck 1521 node1521 = true := by
  cega

/-- The fields `13` to `24` of the node `1521` pass. -/
theorem node1521_second : fieldsCheck 13 12 1521 node1521 = true := by
  cega

/-- The stored value of the node `1522`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1522 : ℕ :=
  consChunk 288 0x80000000000000002f9ae64c8000000000000001099bb9fa7fffffffffffffff13770e2b <|
  consChunk 288 0x800000000000000026cd79997fffffffffffffffcad1156c7fffffffffffffffb67bb879 <|
  consChunk 288 0x7fffffffffffffffe9c2264c8000000000000000151a51ab7fffffffffffffffe198eae3 <|
  consChunk 288 0x80000000000000000a9f3ce67ffffffffffffffff4cf98f1800000000000000015543176 <|
  consChunk 288 0x7ffffffffffffffff76acff17ffffffffffffffff78cdbbd80000000000000000a6dd0ea <|
  consChunk 288 0x7ffffffffffffffffd949db2800000000000000009c8cfd18000000000000000001b2780 <|
  consChunk 288 0x7ffffffffffffffffe9f2656800000000000000005c40b417ffffffffffffffffad87dc5 <|
  consChunk 288 0x7ffffffffffffffffba1a9337ffffffffffffffffe8d444c7ffffffffffffffff9cd33d8 <|
  consChunk 288 0x800000000000000085036d07800000000000000077130c857fffffffffffffffffedb765 <|
  consChunk 288 0x80000000000000005028053b8000000000000000605d981e80000000000000007bf99df9 <|
  consChunk 288 0x80000000000000000673c4088000000000000000353e423a8000000000000000454966dc <|
  consChunk 288 0x800000000000000015dfd370800000000000000021e7084080000000000000002c67ccf4 <|
  consChunk 288 0x80000000000000000032279c80000000000000000fc2319e80000000000000000863bddd <|
  consChunk 288 0x8000000000000000040a52de800000000000000002070f6780000000000000000b9a71f5 <|
  consChunk 288 0x8000000000000000058bb09980000000000000000041e5cb8000000000000000060e340a <|
  consChunk 288 0x800000000000000001a13a0f8000000000000000021a220a8000000000000000018b38da <|
  consChunk 288 0x80000000000000001b92f6da800000000000000001103aad800000000000000000ca4fbe <|
  0x80000000000002346e557cec8000000000000193f8bd391f8000000000000001a7275208

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1522` pass. -/
theorem node1522_first : firstCheck 1522 node1522 = true := by
  cega

/-- The fields `13` to `24` of the node `1522` pass. -/
theorem node1522_second : fieldsCheck 13 12 1522 node1522 = true := by
  cega

/-- The stored value of the node `1523`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1523 : ℕ :=
  consChunk 288 0x80000000000000002ef6543e8000000000000001059e48947fffffffffffffff170311e4 <|
  consChunk 288 0x80000000000000002646e2137fffffffffffffffcb8f35da7fffffffffffffffb7889426 <|
  consChunk 288 0x7fffffffffffffffea0a8b05800000000000000014cce43e7fffffffffffffffe200793b <|
  consChunk 288 0x80000000000000000a7c4d727ffffffffffffffff4f0ce138000000000000000150d8507 <|
  consChunk 288 0x7ffffffffffffffff784b6ec7ffffffffffffffff7ae7c0480000000000000000a4defac <|
  consChunk 288 0x7ffffffffffffffffd982df5800000000000000009a69cff8000000000000000001704b8 <|
  consChunk 288 0x7ffffffffffffffffea7d8f2800000000000000005b2b5787ffffffffffffffffaed1cc2 <|
  consChunk 288 0x7ffffffffffffffffbb189f77ffffffffffffffffe9639987ffffffffffffffff9e2b81e <|
  consChunk 288 0x80000000000000004c16a1058000000000000000430a39c07fffffffffffffffffeb5a2a <|
  consChunk 288 0x800000000000000031b6a68d800000000000000039f1f22b8000000000000000484c2ac7 <|
  consChunk 288 0x800000000000000004307d808000000000000000230b200980000000000000002c251691 <|
  consChunk 288 0x80000000000000000f173138800000000000000016ee51b180000000000000001d556558 <|
  consChunk 288 0x8000000000000000000d72d880000000000000000afc10d1800000000000000005cc65b4 <|
  consChunk 288 0x8000000000000000027edabf80000000000000000192421f800000000000000008024ded <|
  consChunk 288 0x800000000000000003d6d3ed8000000000000000000fa6a380000000000000000468ca5d <|
  consChunk 288 0x8000000000000000014861978000000000000000012fad70800000000000000001369420 <|
  consChunk 288 0x80000000000000001b269a93800000000000000000d36b4e8000000000000000005828df <|
  0x8000000000000214f67b33bb8000000000000190e0b267368000000000000001a7228659

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1523` pass. -/
theorem node1523_first : firstCheck 1523 node1523 = true := by
  cega

/-- The fields `13` to `24` of the node `1523` pass. -/
theorem node1523_second : fieldsCheck 13 12 1523 node1523 = true := by
  cega

/-- The stored value of the node `1524`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1524 : ℕ :=
  consChunk 288 0x80000000000000002e7f8ccc800000000000000101dc1c3b7fffffffffffffff1a589513 <|
  consChunk 288 0x800000000000000025e4a4887fffffffffffffffcc263da57fffffffffffffffb86a5777 <|
  consChunk 288 0x7fffffffffffffffea3540188000000000000000148b66a07fffffffffffffffe247ff57 <|
  consChunk 288 0x80000000000000000a669f8b7ffffffffffffffff4fd1c84800000000000000014e12af8 <|
  consChunk 288 0x7ffffffffffffffff78f57067ffffffffffffffff7d04fa980000000000000000a3fff6b <|
  consChunk 288 0x7ffffffffffffffffd906e938000000000000000098d13ec8000000000000000000c22e8 <|
  consChunk 288 0x7ffffffffffffffffeb66f02800000000000000005abd4c07ffffffffffffffffb0202b3 <|
  consChunk 288 0x7ffffffffffffffffbbe90f37ffffffffffffffffea51d9e7ffffffffffffffff9f26683 <|
  consChunk 288 0x80000000000000001f98447f80000000000000001be4051c7fffffffffffffffffe40a75 <|
  consChunk 288 0x8000000000000000159ee2c48000000000000000188baffe80000000000000001e3626c1 <|
  consChunk 288 0x800000000000000001c529c08000000000000000100013f2800000000000000013683301 <|
  consChunk 288 0x800000000000000006d4dbd880000000000000000a14f8fa80000000000000000c8f82c1 <|
  consChunk 288 0x80000000000000000003cfa9800000000000000004f8712d8000000000000000028cb5ef <|
  consChunk 288 0x800000000000000001124321800000000000000000b45b078000000000000000039c8268 <|
  consChunk 288 0x800000000000000001c764b180000000000000000003e30d800000000000000001f8a449 <|
  consChunk 288 0x8000000000000000009ae7d68000000000000000007dacf08000000000000000008b1ae8 <|
  consChunk 288 0x80000000000000001abbd19c8000000000000000005d53cc80000000000000000022f0e0 <|
  0x800000000000020d211e89c8800000000000018de6f36e6a8000000000000001a7034de4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1524` pass. -/
theorem node1524_first : firstCheck 1524 node1524 = true := by
  cega

/-- The fields `13` to `24` of the node `1524` pass. -/
theorem node1524_second : fieldsCheck 13 12 1524 node1524 = true := by
  cega

/-- The stored value of the node `1525`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1525 : ℕ :=
  consChunk 288 0x80000000000000002e26f4058000000000000000fe4532c07fffffffffffffff1d86a098 <|
  consChunk 288 0x8000000000000000259a624e7fffffffffffffffcca33f567fffffffffffffffb92f10f0 <|
  consChunk 288 0x7fffffffffffffffea4c990680000000000000001451f8417fffffffffffffffe27a7697 <|
  consChunk 288 0x80000000000000000a59944f7ffffffffffffffff4fbe090800000000000000014c60c24 <|
  consChunk 288 0x7ffffffffffffffff7900dfb7ffffffffffffffff7f2160880000000000000000a3db906 <|
  consChunk 288 0x7ffffffffffffffffd816ed88000000000000000097944077ffffffffffffffffffcfce8 <|
  consChunk 288 0x7ffffffffffffffffec8b809800000000000000005abbee67ffffffffffffffffb16f82e <|
  consChunk 288 0x7ffffffffffffffffbc9aba97ffffffffffffffffeb7be657ffffffffffffffff9fe3a6b <|
  consChunk 288 0x8000000000000000247778a080000000000000002222c7f47fffffffffffffffffd9951f <|
  consChunk 288 0x8000000000000000134b488b800000000000000017ec627f800000000000000020aaa90a <|
  consChunk 288 0x80000000000000000130f18e80000000000000000c0c194180000000000000000fb2c085 <|
  consChunk 288 0x800000000000000003fc66238000000000000000060a087a800000000000000007fbbfc3 <|
  consChunk 288 0x8000000000000000001d1d60800000000000000002bae28280000000000000000157959c <|
  consChunk 288 0x800000000000000000f3e24d800000000000000000253c34800000000000000002138f25 <|
  consChunk 288 0x800000000000000001167757800000000000000000284982800000000000000000c4462c <|
  consChunk 288 0x800000000000000000293d6480000000000000000097f35980000000000000000016bd1b <|
  consChunk 288 0x80000000000000001a52962a8000000000000000000f7a56800000000000000000572eda <|
  0x800000000000020f64c22367800000000000018aeb2ce5d68000000000000001a6eba605

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1525` pass. -/
theorem node1525_first : firstCheck 1525 node1525 = true := by
  cega

/-- The fields `13` to `24` of the node `1525` pass. -/
theorem node1525_second : fieldsCheck 13 12 1525 node1525 = true := by
  cega

/-- The stored value of the node `1526`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1526 : ℕ :=
  consChunk 288 0x80000000000000002dd738258000000000000000fac3a9407fffffffffffffff20a1aa53 <|
  consChunk 288 0x8000000000000000255736127fffffffffffffffcd1815947fffffffffffffffb9e9fae8 <|
  consChunk 288 0x7fffffffffffffffea5eab898000000000000000141b4b437fffffffffffffffe2a6dccd <|
  consChunk 288 0x80000000000000000a4ee1dc7ffffffffffffffff4f72495800000000000000014afbd44 <|
  consChunk 288 0x7ffffffffffffffff78e2e937ffffffffffffffff813780680000000000000000a3e8886 <|
  consChunk 288 0x7ffffffffffffffffd70b82c8000000000000000096729d07fffffffffffffffffecf067 <|
  consChunk 288 0x7ffffffffffffffffedbbb05800000000000000005ad71df7ffffffffffffffffb2bb344 <|
  consChunk 288 0x7ffffffffffffffffbd420ea7ffffffffffffffffecb1f177ffffffffffffffffa08e983 <|
  consChunk 288 0x8000000000000000571d307e80000000000000005106d49c7fffffffffffffffffce6df9 <|
  consChunk 288 0x80000000000000002cfa2582800000000000000038e9ec8e80000000000000004e0ae05b <|
  consChunk 288 0x800000000000000002efd0e080000000000000001ab4ed058000000000000000245b9659 <|
  consChunk 288 0x800000000000000008fcc37980000000000000000e3df2dc80000000000000001378c01b <|
  consChunk 288 0x80000000000000000044a8c98000000000000000062bb45080000000000000000331e538 <|
  consChunk 288 0x8000000000000000024075c78000000000000000005bb8b9800000000000000004b6cde7 <|
  consChunk 288 0x8000000000000000025c9a458000000000000000005f1eb6800000000000000001ce01a4 <|
  consChunk 288 0x800000000000000000526e538000000000000000016aa58580000000000000000039e1aa <|
  consChunk 288 0x800000000000000019eae2878000000000000000002a244d800000000000000000caf079 <|
  0x800000000000020ef0bd21c98000000000000187e5e9e92f8000000000000001a6e3bc7d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1526` pass. -/
theorem node1526_first : firstCheck 1526 node1526 = true := by
  cega

/-- The fields `13` to `24` of the node `1526` pass. -/
theorem node1526_second : fieldsCheck 13 12 1526 node1526 = true := by
  cega

/-- The stored value of the node `1527`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1527 : ℕ :=
  consChunk 288 0x80000000000000002d7a026b8000000000000000f74083717fffffffffffffff23bf1d69 <|
  consChunk 288 0x800000000000000025096b847fffffffffffffffcd97760f7fffffffffffffffbaaf41b3 <|
  consChunk 288 0x7fffffffffffffffea7a35dd800000000000000013e1cede7fffffffffffffffe2dce7a5 <|
  consChunk 288 0x80000000000000000a3ff59e7ffffffffffffffff4f96b09800000000000000014913abd <|
  consChunk 288 0x7ffffffffffffffff79163cb7ffffffffffffffff8341ba580000000000000000a3970b9 <|
  consChunk 288 0x7ffffffffffffffffd6415cc8000000000000000095290e97fffffffffffffffffdf8014 <|
  consChunk 288 0x7ffffffffffffffffeec5e26800000000000000005abae1f7ffffffffffffffffb3fe7f7 <|
  consChunk 288 0x7ffffffffffffffffbdf48ec7ffffffffffffffffedc20997ffffffffffffffffa154b20 <|
  consChunk 288 0x80000000000000008e38d377800000000000000082521f2b7fffffffffffffffffc5256c <|
  consChunk 288 0x80000000000000004dca8f49800000000000000060a2018480000000000000008156a95e <|
  consChunk 288 0x8000000000000000059396658000000000000000301d7d498000000000000000409a7c8b <|
  consChunk 288 0x800000000000000011c9100980000000000000001c0552c6800000000000000025a5c3e9 <|
  consChunk 288 0x8000000000000000005a206b80000000000000000c818f4b80000000000000000699dc91 <|
  consChunk 288 0x800000000000000003e943478000000000000000012b866b80000000000000000963187e <|
  consChunk 288 0x8000000000000000049266198000000000000000007b959e8000000000000000043e1be8 <|
  consChunk 288 0x800000000000000000f58dc380000000000000000249eb7a800000000000000000d7e79e <|
  consChunk 288 0x80000000000000001984b11c8000000000000000009761ec8000000000000000011fed91 <|
  0x80000000000002110764104e8000000000000184d5d252b58000000000000001a6ed5873

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1527` pass. -/
theorem node1527_first : firstCheck 1527 node1527 = true := by
  cega

/-- The fields `13` to `24` of the node `1527` pass. -/
theorem node1527_second : fieldsCheck 13 12 1527 node1527 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
