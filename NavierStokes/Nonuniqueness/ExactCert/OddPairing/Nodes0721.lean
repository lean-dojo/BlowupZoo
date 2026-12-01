/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0709
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5768` to `5775` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5768` to `5775`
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

* `node5768` to `node5775`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5768_first`, `_second` to `node5775_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5768`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5768 : ℕ :=
  consChunk 288 0x800000000000000000df9d2a800000000000000002bd96247ffffffffffffffff6d7133f <|
  consChunk 288 0x800000000000000000809d5a7fffffffffffffffff2fa0f77fffffffffffffffff1b05f1 <|
  consChunk 288 0x7fffffffffffffffffb81c74800000000000000000665fd07fffffffffffffffff931f4e <|
  consChunk 288 0x80000000000000000027ce5a7fffffffffffffffffd9de1e8000000000000000005234a7 <|
  consChunk 288 0x7fffffffffffffffffe100177fffffffffffffffffe32de38000000000000000002830ba <|
  consChunk 288 0x7ffffffffffffffffff5a60980000000000000000023a0ce800000000000000000001638 <|
  consChunk 288 0x7ffffffffffffffffffa99bd80000000000000000015ce107fffffffffffffffffefb86e <|
  consChunk 288 0x7ffffffffffffffffff1597b7ffffffffffffffffffcd3177fffffffffffffffffe96dee <|
  consChunk 288 0x8000000000004ebc91a3105280000000000e99e1e37d8c307ffffffffffffffffffe7f97 <|
  consChunk 288 0x80000000000000998a854c9b8000000000000175e570668880000000000004a13f3dfec1 <|
  consChunk 288 0x800000000000014b6c1f26af8000000000000000c4c79527800000000000002ec4b1ce28 <|
  consChunk 288 0x80000000000000061c878e2b8000000000000009bfe8dbcd800000000000001e89b9ec7a <|
  consChunk 288 0x8000000000000000038ffc478000000000000000c41dcf5f8000000000000000a766d9cd <|
  consChunk 288 0x8000000000000000324095d780000000000000003dfe010d80000000000000007204d1f3 <|
  consChunk 288 0x800000000000000002138cc48000000000000000ce9aab4580000000000000000937f4b0 <|
  consChunk 288 0x80000000000000003832c9a6800000000000000017d3a9308000000000000001001b9f62 <|
  consChunk 288 0x8000000000000000005f341b8000000000000000254eedaa800000000000000044c59040 <|
  0x8000000000004bd6d15216d98000000000000b655df1771a800000000000000006d73c3d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5768` pass. -/
theorem node5768_first : firstCheck 5768 node5768 = true := by
  cega

/-- The fields `13` to `24` of the node `5768` pass. -/
theorem node5768_second : fieldsCheck 13 12 5768 node5768 = true := by
  cega

/-- The stored value of the node `5769`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5769 : ℕ :=
  consChunk 288 0x800000000000000000e5e2bd800000000000000002b866c57ffffffffffffffff7049b6b <|
  consChunk 288 0x80000000000000000086c1b67fffffffffffffffff2ae6b67fffffffffffffffff160d7b <|
  consChunk 288 0x7fffffffffffffffffb226d080000000000000000066cb5f7fffffffffffffffff8d89c6 <|
  consChunk 288 0x8000000000000000002a483f7fffffffffffffffffd54bb5800000000000000000570568 <|
  consChunk 288 0x7fffffffffffffffffddbd8c7fffffffffffffffffe40ff58000000000000000002bec45 <|
  consChunk 288 0x7ffffffffffffffffff2ddb280000000000000000024f6217ffffffffffffffffffe3f64 <|
  consChunk 288 0x7ffffffffffffffffffc5a6c8000000000000000001806a67ffffffffffffffffff04438 <|
  consChunk 288 0x7ffffffffffffffffff0fecb7ffffffffffffffffffe89997fffffffffffffffffe87e64 <|
  consChunk 288 0x8000000000004e0ba78893e880000000000e78f8a10d89697ffffffffffffffffffd328b <|
  consChunk 288 0x8000000000000098416165128000000000000172d7c8426c8000000000000496dd03f64b <|
  consChunk 288 0x80000000000001487aee6d358000000000000000d76bb7ec800000000000002e7dbd8357 <|
  consChunk 288 0x800000000000000617c023778000000000000009b221a7f6800000000000001e5a664b6f <|
  consChunk 288 0x800000000000000003a80fb98000000000000000c6d2e74c8000000000000000a8265d29 <|
  consChunk 288 0x8000000000000000334c1c2580000000000000003e232a2b8000000000000000753b5ea1 <|
  consChunk 288 0x800000000000000003dbd3eb8000000000000000cce69cd980000000000000000acbeb9f <|
  consChunk 288 0x800000000000000037e966b3800000000000000018822ea48000000000000000fe911bf9 <|
  consChunk 288 0x8000000000000000005ce32080000000000000002524ab29800000000000000044b280c2 <|
  0x8000000000004ba93e74bda98000000000000b5760aaefca800000000000000006ca2998

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5769` pass. -/
theorem node5769_first : firstCheck 5769 node5769 = true := by
  cega

/-- The fields `13` to `24` of the node `5769` pass. -/
theorem node5769_second : fieldsCheck 13 12 5769 node5769 = true := by
  cega

/-- The stored value of the node `5770`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5770 : ℕ :=
  consChunk 288 0x800000000000000000e8f86d800000000000000002b0394e7ffffffffffffffff73419f6 <|
  consChunk 288 0x8000000000000000008a5a4b7fffffffffffffffff28d3497fffffffffffffffff13eea8 <|
  consChunk 288 0x7fffffffffffffffffae552380000000000000000066731d7fffffffffffffffff8a36d5 <|
  consChunk 288 0x8000000000000000002bcdd37fffffffffffffffffd2411480000000000000000059f5ca <|
  consChunk 288 0x7fffffffffffffffffdb986a7fffffffffffffffffe4e1368000000000000000002e59ee <|
  consChunk 288 0x7ffffffffffffffffff0ef0580000000000000000025b14d7ffffffffffffffffffcedf1 <|
  consChunk 288 0x7ffffffffffffffffffda4d4800000000000000000197c0c7ffffffffffffffffff0c301 <|
  consChunk 288 0x7ffffffffffffffffff0d5417fffffffffffffffffffc9857fffffffffffffffffe7f6f7 <|
  consChunk 288 0x8000000000004d5b390cba4380000000000e584c59ae82f87ffffffffffffffffffc45e2 <|
  consChunk 288 0x80000000000000970ca57ff8800000000000016fbc34c714800000000000048cbf13b83f <|
  consChunk 288 0x80000000000001459631d9558000000000000000ecf359ea800000000000002e342e9bd2 <|
  consChunk 288 0x8000000000000006139cdba68000000000000009aa2e8d2f800000000000001e2a39d60d <|
  consChunk 288 0x800000000000000003b70fba8000000000000000cba2fba78000000000000000aa20c4c1 <|
  consChunk 288 0x800000000000000034a8c9a780000000000000003e81039a8000000000000000794381c5 <|
  consChunk 288 0x8000000000000000062e41528000000000000000cb2bce2480000000000000000d379904 <|
  consChunk 288 0x800000000000000037fceded8000000000000000194447f98000000000000000fd1d73cf <|
  consChunk 288 0x8000000000000000005a9e8c800000000000000025362f0080000000000000004483f26b <|
  0x8000000000004b7b64b428048000000000000b4957b33699800000000000000006bd2e14

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5770` pass. -/
theorem node5770_first : firstCheck 5770 node5770 = true := by
  cega

/-- The fields `13` to `24` of the node `5770` pass. -/
theorem node5770_second : fieldsCheck 13 12 5770 node5770 = true := by
  cega

/-- The stored value of the node `5771`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5771 : ℕ :=
  consChunk 288 0x800000000000000000e724d2800000000000000002a3490d7ffffffffffffffff76738a8 <|
  consChunk 288 0x8000000000000000008a09937fffffffffffffffff2ad8047fffffffffffffffff163806 <|
  consChunk 288 0x7fffffffffffffffffadca1980000000000000000064e9067fffffffffffffffff8a5c96 <|
  consChunk 288 0x8000000000000000002bdd857fffffffffffffffffd18d408000000000000000005a04d2 <|
  consChunk 288 0x7fffffffffffffffffdb27d87fffffffffffffffffe59ae48000000000000000002ec83b <|
  consChunk 288 0x7ffffffffffffffffff04c40800000000000000000257f5f7ffffffffffffffffffc66d4 <|
  consChunk 288 0x7ffffffffffffffffffe3c1080000000000000000019c6aa7ffffffffffffffffff12f3c <|
  consChunk 288 0x7ffffffffffffffffff0f7be8000000000000000000055757fffffffffffffffffe80fb9 <|
  consChunk 288 0x8000000000004caaf10633d180000000000e37da008495dd7ffffffffffffffffffbec01 <|
  consChunk 288 0x8000000000000095d028f57b800000000000016c6c5992cf8000000000000482bac938d8 <|
  consChunk 288 0x8000000000000142bc3423548000000000000000f25c2df1800000000000002dce213d5a <|
  consChunk 288 0x80000000000000060854ee7580000000000000099c414d9f800000000000001de8beae7a <|
  consChunk 288 0x800000000000000003a763098000000000000000cd19d4f08000000000000000aa6a7cc1 <|
  consChunk 288 0x800000000000000034dbec9780000000000000003e65bb6380000000000000007a03ecde <|
  consChunk 288 0x8000000000000000071e32c08000000000000000c94d3ae280000000000000000e66ca1d <|
  consChunk 288 0x800000000000000037e917408000000000000000194ed2d28000000000000000fb354dab <|
  consChunk 288 0x8000000000000000005866278000000000000000252a0a82800000000000000043e52707 <|
  0x8000000000004b4d4b91bff68000000000000b3b456482c0800000000000000006b04807

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5771` pass. -/
theorem node5771_first : firstCheck 5771 node5771 = true := by
  cega

/-- The fields `13` to `24` of the node `5771` pass. -/
theorem node5771_second : fieldsCheck 13 12 5771 node5771 = true := by
  cega

/-- The stored value of the node `5772`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5772 : ℕ :=
  consChunk 288 0x800000000000000000dfcf6580000000000000000290f7847ffffffffffffffff79e8e02 <|
  consChunk 288 0x8000000000000000008556af7fffffffffffffffff3174c77fffffffffffffffff1d7405 <|
  consChunk 288 0x7fffffffffffffffffb0e9df8000000000000000006206c27fffffffffffffffff8e665d <|
  consChunk 288 0x8000000000000000002a4ae47fffffffffffffffffd377a480000000000000000056d988 <|
  consChunk 288 0x7fffffffffffffffffdca0067fffffffffffffffffe63ab98000000000000000002cf9b8 <|
  consChunk 288 0x7ffffffffffffffffff11cc78000000000000000002443b07ffffffffffffffffffcc193 <|
  consChunk 288 0x7ffffffffffffffffffe0b5180000000000000000018c2a37ffffffffffffffffff1870e <|
  consChunk 288 0x7ffffffffffffffffff16fa28000000000000000000018587fffffffffffffffffe8dc15 <|
  consChunk 288 0x8000000000004bfac8b770f180000000000e179cbc6281697ffffffffffffffffffc3649 <|
  consChunk 288 0x8000000000000094812cd9948000000000000168e18de1d48000000000000478bd544e53 <|
  consChunk 288 0x800000000000013feafab4158000000000000000e13c98bf800000000000002d44923864 <|
  consChunk 288 0x8000000000000005f3065ca6800000000000000983462343800000000000001d90bcb66e <|
  consChunk 288 0x8000000000000000037d3b2b8000000000000000c8d5d2948000000000000000a7ba3358 <|
  consChunk 288 0x80000000000000003371986080000000000000003d6fb5ff800000000000000075de15a4 <|
  consChunk 288 0x800000000000000005e40eee8000000000000000c750a12b80000000000000000d545667 <|
  consChunk 288 0x8000000000000000375bb2688000000000000000187512a48000000000000000f88da257 <|
  consChunk 288 0x8000000000000000005639bc800000000000000024c923a4800000000000000042d52351 <|
  0x8000000000004b1f185ae02e8000000000000b2d34cf2c17800000000000000006a370f7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5772` pass. -/
theorem node5772_first : firstCheck 5772 node5772 = true := by
  cega

/-- The fields `13` to `24` of the node `5772` pass. -/
theorem node5772_second : fieldsCheck 13 12 5772 node5772 = true := by
  cega

/-- The stored value of the node `5773`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5773 : ℕ :=
  consChunk 288 0x800000000000000000d39a4b80000000000000000279e7217ffffffffffffffff7d98495 <|
  consChunk 288 0x8000000000000000007cc1df7fffffffffffffffff3c22567fffffffffffffffff29118c <|
  consChunk 288 0x7fffffffffffffffffb749338000000000000000005df41d7fffffffffffffffff95e28a <|
  consChunk 288 0x8000000000000000002746217fffffffffffffffffd7b3f280000000000000000050d211 <|
  consChunk 288 0x7fffffffffffffffffdfc9587fffffffffffffffffe6c346800000000000000000292f6b <|
  consChunk 288 0x7ffffffffffffffffff33672800000000000000000221cbb7ffffffffffffffffffde449 <|
  consChunk 288 0x7ffffffffffffffffffd29628000000000000000001695f27ffffffffffffffffff1cca0 <|
  consChunk 288 0x7ffffffffffffffffff233327fffffffffffffffffff29017fffffffffffffffffea478c <|
  consChunk 288 0x8000000000004b4b1006909880000000000df78eef3bd1507ffffffffffffffffffd1224 <|
  consChunk 288 0x80000000000000932df4e91f80000000000001653c30e2e0800000000000046ed6a2da19 <|
  consChunk 288 0x800000000000013d2133c62c8000000000000000c5265625800000000000002ca9cfbe57 <|
  consChunk 288 0x8000000000000005d83d7df9800000000000000964df71c5800000000000001d2cfac952 <|
  consChunk 288 0x800000000000000003532c658000000000000000c175dbbf8000000000000000a37229ef <|
  consChunk 288 0x80000000000000003159f2cf80000000000000003be00c3580000000000000006f0c430c <|
  consChunk 288 0x8000000000000000038206518000000000000000c5595a4280000000000000000ae0c02f <|
  consChunk 288 0x800000000000000036771b338000000000000000174cd0f28000000000000000f55c4447 <|
  consChunk 288 0x8000000000000000005419158000000000000000242b5152800000000000000041a7c19e <|
  0x8000000000004af1344fcd7e8000000000000b1f44d4fb34800000000000000006969665

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5773` pass. -/
theorem node5773_first : firstCheck 5773 node5773 = true := by
  cega

/-- The fields `13` to `24` of the node `5773` pass. -/
theorem node5773_second : fieldsCheck 13 12 5773 node5773 = true := by
  cega

/-- The stored value of the node `5774`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5774 : ℕ :=
  consChunk 288 0x800000000000000000c437658000000000000000025fcfdd7ffffffffffffffff81683d4 <|
  consChunk 288 0x80000000000000000071a2907fffffffffffffffff4976347fffffffffffffffff378a6f <|
  consChunk 288 0x7fffffffffffffffffbfc9be800000000000000000591c737fffffffffffffffff9fa09c <|
  consChunk 288 0x800000000000000000234f527fffffffffffffffffdd765380000000000000000048eabf <|
  consChunk 288 0x7fffffffffffffffffe40f147fffffffffffffffffe73b54800000000000000000241799 <|
  consChunk 288 0x7ffffffffffffffffff628b68000000000000000001f5c0e7fffffffffffffffffff8a7a <|
  consChunk 288 0x7ffffffffffffffffffbd2aa80000000000000000013a65a7ffffffffffffffffff20590 <|
  consChunk 288 0x7ffffffffffffffffff328317ffffffffffffffffffdc4297fffffffffffffffffec1b1a <|
  consChunk 288 0x8000000000004a9c45b1e22580000000000dd7ab4cf1af5d7ffffffffffffffffffe4dea <|
  consChunk 288 0x8000000000000091ef006e768000000000000161adc9b0ba8000000000000465219e68f8 <|
  consChunk 288 0x800000000000013a5da9d3408000000000000000b256bafd800000000000002c1c01f5c6 <|
  consChunk 288 0x8000000000000005c08d101480000000000000094c399885800000000000001cd06f5d68 <|
  consChunk 288 0x80000000000000000344449a8000000000000000bc582eb28000000000000000a06a2704 <|
  consChunk 288 0x8000000000000000301dd32a80000000000000003a6a9d2b800000000000000069de257d <|
  consChunk 288 0x800000000000000001ef09568000000000000000c38a613d8000000000000000091612dd <|
  consChunk 288 0x800000000000000035b11790800000000000000016b0e5ff8000000000000000f234cccb <|
  consChunk 288 0x800000000000000000520400800000000000000023a0f135800000000000000040c2f407 <|
  0x8000000000004ac3c80155618000000000000b11811fe55e80000000000000000689b1a4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5774` pass. -/
theorem node5774_first : firstCheck 5774 node5774 = true := by
  cega

/-- The fields `13` to `24` of the node `5774` pass. -/
theorem node5774_second : fieldsCheck 13 12 5774 node5774 = true := by
  cega

/-- The stored value of the node `5775`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5775 : ℕ :=
  consChunk 288 0x800000000000000000b4039d8000000000000000024518ce7ffffffffffffffff8534ffa <|
  consChunk 288 0x80000000000000000065d7ae7fffffffffffffffff5776ca7fffffffffffffffff46be0d <|
  consChunk 288 0x7fffffffffffffffffc8dc7c8000000000000000005415be7fffffffffffffffffa9f7d7 <|
  consChunk 288 0x8000000000000000001f18c37fffffffffffffffffe3a2ab800000000000000000408388 <|
  consChunk 288 0x7fffffffffffffffffe8a1e87fffffffffffffffffe7ac4b8000000000000000001ea55d <|
  consChunk 288 0x7ffffffffffffffffff956b78000000000000000001c735d8000000000000000000154f1 <|
  consChunk 288 0x7ffffffffffffffffffa5b2b8000000000000000001081ca7ffffffffffffffffff239a3 <|
  consChunk 288 0x7ffffffffffffffffff429f57ffffffffffffffffffc3e557fffffffffffffffffee0a02 <|
  consChunk 288 0x80000000000049eeda90ba9b80000000000db7edd60f5c8f7fffffffffffffffffffa46d <|
  consChunk 288 0x8000000000000090ceb380d5800000000000015e56eee3ac800000000000045b9f90684e <|
  consChunk 288 0x80000000000001379e0982058000000000000000b553efae800000000000002bae8a0bf4 <|
  consChunk 288 0x8000000000000005b1f29ca680000000000000094016fec8800000000000001c881516cb <|
  consChunk 288 0x80000000000000000355a7168000000000000000bd0af4d98000000000000000a07d750a <|
  consChunk 288 0x8000000000000000309359dc800000000000000039aa0ead800000000000000069440174 <|
  consChunk 288 0x8000000000000000027790108000000000000000c1e85cab80000000000000000974cf88 <|
  consChunk 288 0x8000000000000000356a872d80000000000000001709e19b8000000000000000ef9cea1d <|
  consChunk 288 0x8000000000000000004ffa468000000000000000236c92598000000000000000404e9de7 <|
  0x8000000000004a964dc6b2d28000000000000b03c27d67b58000000000000000067cd9e1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5775` pass. -/
theorem node5775_first : firstCheck 5775 node5775 = true := by
  cega

/-- The fields `13` to `24` of the node `5775` pass. -/
theorem node5775_second : fieldsCheck 13 12 5775 node5775 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
