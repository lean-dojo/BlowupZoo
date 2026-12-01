/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0711
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5784` to `5791` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5784` to `5791`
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

* `node5784` to `node5791`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5784_first`, `_second` to `node5791_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5784`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5784 : ℕ :=
  consChunk 288 0x800000000000000000a912d8800000000000000001e77ff47ffffffffffffffff9cca72b <|
  consChunk 288 0x8000000000000000006589467fffffffffffffffff644fc37fffffffffffffffff558047 <|
  consChunk 288 0x7fffffffffffffffffc30fe6800000000000000000493ea27fffffffffffffffffa94b08 <|
  consChunk 288 0x8000000000000000002064ad7fffffffffffffffffdd316d800000000000000000426a69 <|
  consChunk 288 0x7fffffffffffffffffe47b8f7fffffffffffffffffed17ea80000000000000000022d876 <|
  consChunk 288 0x7ffffffffffffffffff3f04e8000000000000000001b7ec87ffffffffffffffffffcf182 <|
  consChunk 288 0x7fffffffffffffffffff251a80000000000000000013419b7ffffffffffffffffff566c9 <|
  consChunk 288 0x7ffffffffffffffffff505af80000000000000000000af5b7fffffffffffffffffee700f <|
  consChunk 288 0x8000000000004416766708c880000000000ca2002a386a8f7ffffffffffffffffffcbcf6 <|
  consChunk 288 0x8000000000000085564eb17e80000000000001435f5ffdad8000000000000403175be3f0 <|
  consChunk 288 0x800000000000011ed43aad418000000000000000dbc87d108000000000000028a21382b5 <|
  consChunk 288 0x80000000000000055bb5d69f8000000000000008909fcd02800000000000001a8d097a2c <|
  consChunk 288 0x80000000000000000332a0458000000000000000b828f72380000000000000009867fb13 <|
  consChunk 288 0x80000000000000002fbb9dc4800000000000000037c274bf80000000000000006d22c891 <|
  consChunk 288 0x800000000000000006e8ea5a8000000000000000b25b0aa580000000000000000d48fa61 <|
  consChunk 288 0x800000000000000031a1fb53800000000000000016eef2658000000000000000dfa676e7 <|
  consChunk 288 0x8000000000000000003f809c80000000000000002103db1880000000000000003c46c7d1 <|
  0x80000000000048fa1b05ed998000000000000a88d5ce0fe28000000000000000060b9abb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5784` pass. -/
theorem node5784_first : firstCheck 5784 node5784 = true := by
  cega

/-- The fields `13` to `24` of the node `5784` pass. -/
theorem node5784_second : fieldsCheck 13 12 5784 node5784 = true := by
  cega

/-- The stored value of the node `5785`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5785 : ℕ :=
  consChunk 288 0x800000000000000000a4cba1800000000000000001dafcac7ffffffffffffffff9f53294 <|
  consChunk 288 0x80000000000000000062fc027fffffffffffffffff6840057fffffffffffffffff59d2c3 <|
  consChunk 288 0x7fffffffffffffffffc497978000000000000000004761e67fffffffffffffffffab75bd <|
  consChunk 288 0x8000000000000000001f933f7fffffffffffffffffde0d0d80000000000000000040c130 <|
  consChunk 288 0x7fffffffffffffffffe529977fffffffffffffffffed953d80000000000000000021fc5d <|
  consChunk 288 0x7ffffffffffffffffff43aa98000000000000000001acd027ffffffffffffffffffd03d4 <|
  consChunk 288 0x7fffffffffffffffffff2c9480000000000000000012c8917ffffffffffffffffff5acff <|
  consChunk 288 0x7ffffffffffffffffff54c9980000000000000000000adbb7fffffffffffffffffeee167 <|
  consChunk 288 0x8000000000004373f58688f180000000000c8428e11352807ffffffffffffffffffcd05d <|
  consChunk 288 0x800000000000008422fae29e80000000000001402dee1be480000000000003f9cefea7cb <|
  consChunk 288 0x800000000000011c3685aacd8000000000000000d208f75180000000000000282d9316dd <|
  consChunk 288 0x80000000000000054af6abdf80000000000000087c426f29800000000000001a427807a1 <|
  consChunk 288 0x8000000000000000031123f08000000000000000b5c05277800000000000000096b67689 <|
  consChunk 288 0x80000000000000002ed287b9800000000000000037212c1180000000000000006aaed87b <|
  consChunk 288 0x8000000000000000065d42128000000000000000b08d5c1d80000000000000000cef711c <|
  consChunk 288 0x80000000000000003143b3aa8000000000000000165b2ebe8000000000000000dd6d4273 <|
  consChunk 288 0x8000000000000000003ddd8d800000000000000020c38a9b80000000000000003b6728ad <|
  0x80000000000048cbacf2ede38000000000000a7b2d841736800000000000000005ff5411

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5785` pass. -/
theorem node5785_first : firstCheck 5785 node5785 = true := by
  cega

/-- The fields `13` to `24` of the node `5785` pass. -/
theorem node5785_second : fieldsCheck 13 12 5785 node5785 = true := by
  cega

/-- The stored value of the node `5786`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5786 : ℕ :=
  consChunk 288 0x8000000000000000009c212e800000000000000001ca2d917ffffffffffffffffa211f5f <|
  consChunk 288 0x8000000000000000005cf0bc7fffffffffffffffff6fd96f7fffffffffffffffff621703 <|
  consChunk 288 0x7fffffffffffffffffc90ade8000000000000000004472a17fffffffffffffffffb0b9ff <|
  consChunk 288 0x8000000000000000001d74d77fffffffffffffffffe0fe5d8000000000000000003c85a0 <|
  consChunk 288 0x7fffffffffffffffffe75cdd7fffffffffffffffffedfe178000000000000000001f57f1 <|
  consChunk 288 0x7ffffffffffffffffff5aca48000000000000000001947877ffffffffffffffffffdc9c4 <|
  consChunk 288 0x7ffffffffffffffffffe95028000000000000000001144f37ffffffffffffffffff5e311 <|
  consChunk 288 0x7ffffffffffffffffff5d7a5800000000000000000000c227fffffffffffffffffefe1dd <|
  consChunk 288 0x80000000000042d1a69f852e80000000000c668057b935fd7ffffffffffffffffffd6671 <|
  consChunk 288 0x8000000000000082e4ce127f800000000000013cd1f04bc880000000000003f09618ef43 <|
  consChunk 288 0x8000000000000119a097123e8000000000000000b7b1384580000000000000279ef5dd21 <|
  consChunk 288 0x8000000000000005326ab71f80000000000000085fa5238d8000000000000019e6c15f2a <|
  consChunk 288 0x800000000000000002e4d97d8000000000000000aee35d03800000000000000092b6d138 <|
  consChunk 288 0x80000000000000002ccb49b4800000000000000035bf35148000000000000000646cebcf <|
  consChunk 288 0x800000000000000004272b058000000000000000aeb657fb80000000000000000aba50d3 <|
  consChunk 288 0x80000000000000003077889d80000000000000001535445a8000000000000000da899fd5 <|
  consChunk 288 0x8000000000000000003c43c280000000000000002036f7ba80000000000000003a460684 <|
  0x800000000000489d58c2061a8000000000000a6d96007e60800000000000000005f3136e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5786` pass. -/
theorem node5786_first : firstCheck 5786 node5786 = true := by
  cega

/-- The fields `13` to `24` of the node `5786` pass. -/
theorem node5786_second : fieldsCheck 13 12 5786 node5786 = true := by
  cega

/-- The stored value of the node `5787`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5787 : ℕ :=
  consChunk 288 0x8000000000000000009042e0800000000000000001b645d57ffffffffffffffffa4f507d <|
  consChunk 288 0x8000000000000000005457887fffffffffffffffff7a1e9e7fffffffffffffffff6d3c62 <|
  consChunk 288 0x7fffffffffffffffffcfa17e80000000000000000040bbce7fffffffffffffffffb842f7 <|
  consChunk 288 0x8000000000000000001a63187fffffffffffffffffe576d8800000000000000000366816 <|
  consChunk 288 0x7fffffffffffffffffeaad697fffffffffffffffffee57328000000000000000001b64fe <|
  consChunk 288 0x7ffffffffffffffffff7f78e80000000000000000017275d7fffffffffffffffffff1361 <|
  consChunk 288 0x7ffffffffffffffffffd88a78000000000000000000efde27ffffffffffffffffff60cec <|
  consChunk 288 0x7ffffffffffffffffff6947d7ffffffffffffffffffef5087ffffffffffffffffff14b00 <|
  consChunk 288 0x800000000000422ffc691c8c80000000000c49012d20ea667ffffffffffffffffffe5c81 <|
  consChunk 288 0x8000000000000081b3e80adf80000000000001397a9f391980000000000003e78916caac <|
  consChunk 288 0x80000000000001171179f91180000000000000009fe77b58800000000000002712d1094c <|
  consChunk 288 0x800000000000000519fc409d8000000000000008453f48e580000000000000198b956507 <|
  consChunk 288 0x800000000000000002cb9cf38000000000000000a8865cf280000000000000008f09c722 <|
  consChunk 288 0x80000000000000002b21e9ad80000000000000003437ad7880000000000000005e58fc4b <|
  consChunk 288 0x8000000000000000021932828000000000000000acfd3d6e8000000000000000087e8144 <|
  consChunk 288 0x80000000000000002fa272968000000000000000145698bf8000000000000000d7799efe <|
  consChunk 288 0x8000000000000000003ab30f80000000000000001fa2f9118000000000000000394cfb31 <|
  0x800000000000486f9ac349038000000000000a6032602ed7800000000000000005e6c4cb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5787` pass. -/
theorem node5787_first : firstCheck 5787 node5787 = true := by
  cega

/-- The fields `13` to `24` of the node `5787` pass. -/
theorem node5787_second : fieldsCheck 13 12 5787 node5787 = true := by
  cega

/-- The stored value of the node `5788`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5788 : ℕ :=
  consChunk 288 0x800000000000000000830e02800000000000000001a12a8a7ffffffffffffffffa7e02f7 <|
  consChunk 288 0x8000000000000000004aaa3c7fffffffffffffffff8580b57fffffffffffffffff799548 <|
  consChunk 288 0x7fffffffffffffffffd720a38000000000000000003cb3b57fffffffffffffffffc0c196 <|
  consChunk 288 0x80000000000000000016eab77fffffffffffffffffea96598000000000000000002f7e37 <|
  consChunk 288 0x7fffffffffffffffffee77ab7fffffffffffffffffeea7f980000000000000000016e348 <|
  consChunk 288 0x7ffffffffffffffffffa9fa780000000000000000014c637800000000000000000009585 <|
  consChunk 288 0x7ffffffffffffffffffc49cd8000000000000000000c63547ffffffffffffffffff630af <|
  consChunk 288 0x7ffffffffffffffffff766327ffffffffffffffffffdab1c7ffffffffffffffffff2e046 <|
  consChunk 288 0x800000000000418f72b46eff80000000000c2ba6ed4eef1f7fffffffffffffffffff7bf8 <|
  consChunk 288 0x8000000000000080a2005e0d800000000000013651b42c1780000000000003deb5cfb986 <|
  consChunk 288 0x8000000000000114876cc5c080000000000000009b81f9ec8000000000000026a279178a <|
  consChunk 288 0x8000000000000005093a26a48000000000000008366294548000000000000019416b5f06 <|
  consChunk 288 0x800000000000000002d412928000000000000000a75196c280000000000000008e236d0c <|
  consChunk 288 0x80000000000000002b0b21b78000000000000000333d331180000000000000005c37a3a5 <|
  consChunk 288 0x800000000000000001e585e98000000000000000ab73d4908000000000000000081a6d07 <|
  consChunk 288 0x80000000000000002f3858fd80000000000000001460d3b88000000000000000d4d36999 <|
  consChunk 288 0x800000000000000000392b4b80000000000000001f56b9b3800000000000000038c08dfa <|
  0x8000000000004841f06ec2158000000000000a52dd78a4c2800000000000000005da7da4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5788` pass. -/
theorem node5788_first : firstCheck 5788 node5788 = true := by
  cega

/-- The fields `13` to `24` of the node `5788` pass. -/
theorem node5788_second : fieldsCheck 13 12 5788 node5788 = true := by
  cega

/-- The stored value of the node `5789`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5789 : ℕ :=
  consChunk 288 0x80000000000000000076a1f78000000000000000018d04d17ffffffffffffffffaab34a6 <|
  consChunk 288 0x8000000000000000004197127fffffffffffffffff9039797fffffffffffffffff853835 <|
  consChunk 288 0x7fffffffffffffffffde21fc80000000000000000038e1277fffffffffffffffffc8b84b <|
  consChunk 288 0x80000000000000000013abba7fffffffffffffffffef5dbe800000000000000000290435 <|
  consChunk 288 0x7ffffffffffffffffff2016d7fffffffffffffffffeef8da80000000000000000012ad36 <|
  consChunk 288 0x7ffffffffffffffffffd1814800000000000000000128a3780000000000000000001faca <|
  consChunk 288 0x7ffffffffffffffffffb23d280000000000000000009f4cd7ffffffffffffffffff6554d <|
  consChunk 288 0x7ffffffffffffffffff82bc87ffffffffffffffffffc7a3c7ffffffffffffffffff45cbd <|
  consChunk 288 0x80000000000040f05a75d9b680000000000c0e6ee5fbcd678000000000000000000086b6 <|
  consChunk 288 0x800000000000007fa76ce38680000000000001336024563980000000000003d601012b0f <|
  consChunk 288 0x8000000000000111ff054dcc8000000000000000ab7340038000000000000026517565a0 <|
  consChunk 288 0x80000000000000050196d957800000000000000832c2eaf480000000000000190b7598dd <|
  consChunk 288 0x800000000000000002f16f378000000000000000aba587b38000000000000000902994ce <|
  consChunk 288 0x80000000000000002c6db20f8000000000000000330f938780000000000000005e94bb7a <|
  consChunk 288 0x800000000000000003b72c658000000000000000aa06a1f0800000000000000009e68701 <|
  consChunk 288 0x80000000000000002f54c9878000000000000000153547cf8000000000000000d2d8bf0b <|
  consChunk 288 0x80000000000000000037ac4c80000000000000001f6613678000000000000000388c00f6 <|
  0x800000000000481425c4824a8000000000000a458899c607800000000000000005ce461b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5789` pass. -/
theorem node5789_first : firstCheck 5789 node5789 = true := by
  cega

/-- The fields `13` to `24` of the node `5789` pass. -/
theorem node5789_second : fieldsCheck 13 12 5789 node5789 = true := by
  cega

/-- The stored value of the node `5790`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5790 : ℕ :=
  consChunk 288 0x8000000000000000006ce8df8000000000000000017bc82f7ffffffffffffffffad515f1 <|
  consChunk 288 0x8000000000000000003aa2307fffffffffffffffff98af1c7fffffffffffffffff8e6b50 <|
  consChunk 288 0x7fffffffffffffffffe3626780000000000000000035bde17fffffffffffffffffcecec5 <|
  consChunk 288 0x8000000000000000001136557ffffffffffffffffff2e6e480000000000000000024176a <|
  consChunk 288 0x7ffffffffffffffffff4a2b57fffffffffffffffffef51728000000000000000000f87e6 <|
  consChunk 288 0x7ffffffffffffffffffee1c780000000000000000010cf7b80000000000000000002f64a <|
  consChunk 288 0x7ffffffffffffffffffa5a9b8000000000000000000825627ffffffffffffffffff68106 <|
  consChunk 288 0x7ffffffffffffffffff8c7747ffffffffffffffffffba6ca7ffffffffffffffffff58229 <|
  consChunk 288 0x8000000000004052cb94e1f380000000000bf158b2e13ff78000000000000000000144b1 <|
  consChunk 288 0x800000000000007ea559dd0080000000000001308d876c7780000000000003cd2eb7a6ca <|
  consChunk 288 0x800000000000010f73df17b28000000000000000c04a8a5780000000000000260cc9de70 <|
  consChunk 288 0x8000000000000004fda91f3480000000000000082ff71c8d8000000000000018de6dd350 <|
  consChunk 288 0x80000000000000000305c4188000000000000000b128c5e9800000000000000092ba470f <|
  consChunk 288 0x80000000000000002def7006800000000000000033501431800000000000000062688ba3 <|
  consChunk 288 0x8000000000000000060dcfda8000000000000000a88bd1f380000000000000000c67cfb3 <|
  consChunk 288 0x80000000000000002f9cd3338000000000000000160ae2848000000000000000d1501095 <|
  consChunk 288 0x8000000000000000003635e580000000000000001f95049880000000000000003856b3d2 <|
  0x80000000000047e62d9cc27f8000000000000a383021e446800000000000000005c22048

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5790` pass. -/
theorem node5790_first : firstCheck 5790 node5790 = true := by
  cega

/-- The fields `13` to `24` of the node `5790` pass. -/
theorem node5790_second : fieldsCheck 13 12 5790 node5790 = true := by
  cega

/-- The stored value of the node `5791`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5791 : ℕ :=
  consChunk 288 0x800000000000000000672ee78000000000000000016ec7a37ffffffffffffffffafa6d99 <|
  consChunk 288 0x80000000000000000036d2c67fffffffffffffffff9dcbc27fffffffffffffffff9402cb <|
  consChunk 288 0x7fffffffffffffffffe606ea800000000000000000339c817fffffffffffffffffd21b80 <|
  consChunk 288 0x8000000000000000000fec1d7ffffffffffffffffff495ca80000000000000000021795e <|
  consChunk 288 0x7ffffffffffffffffff5e99e7fffffffffffffffffefb6ee8000000000000000000df90e <|
  consChunk 288 0x7fffffffffffffffffffa6a08000000000000000000fd474800000000000000000035400 <|
  consChunk 288 0x7ffffffffffffffffffa1c1a8000000000000000000743227ffffffffffffffffff6b815 <|
  consChunk 288 0x7ffffffffffffffffff924fc7ffffffffffffffffffb5f167ffffffffffffffffff62656 <|
  consChunk 288 0x8000000000003fb6bccaeb3a80000000000bd46660bcf7b4800000000000000000018fe9 <|
  consChunk 288 0x800000000000007d7c4288bb800000000000012db9371aa980000000000003c409bd0f32 <|
  consChunk 288 0x800000000000010ce2b8c4cc8000000000000000c72392178000000000000025bc36e954 <|
  consChunk 288 0x8000000000000004f5f47947800000000000000821850ee58000000000000018aaead884 <|
  consChunk 288 0x800000000000000002fa62838000000000000000b2456c33800000000000000092cf9dc1 <|
  consChunk 288 0x80000000000000002e0d1b11800000000000000033567d89800000000000000063a97a15 <|
  consChunk 288 0x800000000000000006fa3f208000000000000000a6e4d1d880000000000000000d8556d0 <|
  consChunk 288 0x80000000000000002f847d07800000000000000016115c008000000000000000cfc00991 <|
  consChunk 288 0x80000000000000000034c7ed80000000000000001f861965800000000000000037d0996b <|
  0x80000000000047b8038f4bd98000000000000a2ad2ebd756800000000000000005b60ca3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5791` pass. -/
theorem node5791_first : firstCheck 5791 node5791 = true := by
  cega

/-- The fields `13` to `24` of the node `5791` pass. -/
theorem node5791_second : fieldsCheck 13 12 5791 node5791 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
