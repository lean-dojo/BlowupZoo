/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0206
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1744` to `1751` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1744` to `1751`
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

* `node1744` to `node1751`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1744_first`, `_second` to `node1751_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1744`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1744 : ℕ :=
  consChunk 288 0x800000000000000000dad6268000000000000000046cf35d7ffffffffffffffffc0e3e10 <|
  consChunk 288 0x800000000000000000b2d8877fffffffffffffffff1018d67ffffffffffffffffeba3265 <|
  consChunk 288 0x7fffffffffffffffff9616188000000000000000005d06047fffffffffffffffff718fdb <|
  consChunk 288 0x80000000000000000032696e7fffffffffffffffffc7455b8000000000000000006521a0 <|
  consChunk 288 0x7fffffffffffffffffd4e44b7fffffffffffffffffdcf9f2800000000000000000341c85 <|
  consChunk 288 0x7ffffffffffffffffff095768000000000000000002cc0737ffffffffffffffffffd43b6 <|
  consChunk 288 0x7ffffffffffffffffffd072c8000000000000000001d36ee7fffffffffffffffffeab0ab <|
  consChunk 288 0x7fffffffffffffffffec79557ffffffffffffffffffcf4327fffffffffffffffffe3948b <|
  consChunk 288 0x800000000000000018dce0fd8000000000000000161f4c3a7ffffffffffffffffffd7995 <|
  consChunk 288 0x800000000000000010e8589380000000000000001340dde5800000000000000017cc2d1f <|
  consChunk 288 0x80000000000000000164102180000000000000000c6ff87180000000000000000f257f60 <|
  consChunk 288 0x80000000000000000550e89a800000000000000007dffbc6800000000000000009d983cf <|
  consChunk 288 0x80000000000000000003899a800000000000000003de7281800000000000000001fef6dd <|
  consChunk 288 0x800000000000000000d7028a8000000000000000008d10d7800000000000000002cf860e <|
  consChunk 288 0x8000000000000000016113c880000000000000000003843680000000000000000189ad46 <|
  consChunk 288 0x800000000000000000789b7280000000000000000063174d8000000000000000006cd171 <|
  consChunk 288 0x80000000000000000073962b80000000000000000048bb768000000000000000001b8ce2 <|
  0x8000000000000001b34c528d80000000000000349b042adc80000000000000000055cb45

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1744` pass. -/
theorem node1744_first : firstCheck 1744 node1744 = true := by
  cega

/-- The fields `13` to `24` of the node `1744` pass. -/
theorem node1744_second : fieldsCheck 13 12 1744 node1744 = true := by
  cega

/-- The stored value of the node `1745`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1745 : ℕ :=
  consChunk 288 0x800000000000000000c8e7fb8000000000000000044523227ffffffffffffffffc324d27 <|
  consChunk 288 0x800000000000000000a488107fffffffffffffffff206c787ffffffffffffffffecd636d <|
  consChunk 288 0x7fffffffffffffffffa1002c80000000000000000057a7697fffffffffffffffff7ddd9a <|
  consChunk 288 0x8000000000000000002d76ea7fffffffffffffffffce96cf8000000000000000005b539b <|
  consChunk 288 0x7fffffffffffffffffda46057fffffffffffffffffdd9c068000000000000000002dc383 <|
  consChunk 288 0x7ffffffffffffffffff43fdd800000000000000000294c2e7fffffffffffffffffff551a <|
  consChunk 288 0x7ffffffffffffffffffb54bc800000000000000000198a007fffffffffffffffffeb082a <|
  consChunk 288 0x7fffffffffffffffffedb55f7ffffffffffffffffffb40077fffffffffffffffffe5ded1 <|
  consChunk 288 0x80000000000000000add0fcf80000000000000000ab7c3697ffffffffffffffffffefdf1 <|
  consChunk 288 0x800000000000000005fd0c448000000000000000073789e4800000000000000009cfaa8f <|
  consChunk 288 0x8000000000000000005ff6078000000000000000040f4966800000000000000004f26180 <|
  consChunk 288 0x8000000000000000015af58d800000000000000001ee30f580000000000000000276dd3b <|
  consChunk 288 0x80000000000000000009036f800000000000000000ee79fd8000000000000000006f9462 <|
  consChunk 288 0x8000000000000000004ab6d78000000000000000000f0113800000000000000000b31deb <|
  consChunk 288 0x800000000000000000628d3d8000000000000000000bf0dd80000000000000000043c521 <|
  consChunk 288 0x8000000000000000001374fd8000000000000000002d676480000000000000000009d1dc <|
  consChunk 288 0x80000000000000000070d987800000000000000000062b0680000000000000000019c6d1 <|
  0x8000000000000001b64072c980000000000000341047fc1080000000000000000054c61b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1745` pass. -/
theorem node1745_first : firstCheck 1745 node1745 = true := by
  cega

/-- The fields `13` to `24` of the node `1745` pass. -/
theorem node1745_second : fieldsCheck 13 12 1745 node1745 = true := by
  cega

/-- The stored value of the node `1746`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1746 : ℕ :=
  consChunk 288 0x800000000000000000b6eb718000000000000000041dafaf7ffffffffffffffffc56053d <|
  consChunk 288 0x800000000000000000962c2c7fffffffffffffffff30c5ed7ffffffffffffffffee09406 <|
  consChunk 288 0x7fffffffffffffffffabf80380000000000000000052492b7fffffffffffffffff8a37e3 <|
  consChunk 288 0x800000000000000000287f6d7fffffffffffffffffd5f4ba80000000000000000051791b <|
  consChunk 288 0x7fffffffffffffffffdfb0ca7fffffffffffffffffde3922800000000000000000275f8f <|
  consChunk 288 0x7ffffffffffffffffff7f31080000000000000000025d5a0800000000000000000016bc9 <|
  consChunk 288 0x7ffffffffffffffffff99ccb80000000000000000015d68c7fffffffffffffffffeb5c9f <|
  consChunk 288 0x7fffffffffffffffffeef1cf7ffffffffffffffffff986017fffffffffffffffffe82b0f <|
  consChunk 288 0x80000000000000003795cc0f800000000000000033f9c2898000000000000000000086b9 <|
  consChunk 288 0x80000000000000001cffbcb1800000000000000024b6e55f8000000000000000320daffa <|
  consChunk 288 0x80000000000000000205a94a80000000000000001155d68d800000000000000017a3223e <|
  consChunk 288 0x800000000000000006106831800000000000000009ab428880000000000000000d48a3e8 <|
  consChunk 288 0x80000000000000000029aeba800000000000000004350fc380000000000000000237cac9 <|
  consChunk 288 0x80000000000000000175b2828000000000000000004fa544800000000000000003312382 <|
  consChunk 288 0x80000000000000000192ce69800000000000000000390b6680000000000000000151e3c1 <|
  consChunk 288 0x80000000000000000043762b800000000000000000e67ced8000000000000000003673bc <|
  consChunk 288 0x8000000000000000006e2b35800000000000000000276eba8000000000000000007ae40e <|
  0x8000000000000001ba3805ef8000000000000033829430b680000000000000000053c32d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1746` pass. -/
theorem node1746_first : firstCheck 1746 node1746 = true := by
  cega

/-- The fields `13` to `24` of the node `1746` pass. -/
theorem node1746_second : fieldsCheck 13 12 1746 node1746 = true := by
  cega

/-- The stored value of the node `1747`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1747 : ℕ :=
  consChunk 288 0x800000000000000000a7bfa6800000000000000003f985367ffffffffffffffffc76abef <|
  consChunk 288 0x8000000000000000008a0ae77fffffffffffffffff3ebe9f7ffffffffffffffffef12dd2 <|
  consChunk 288 0x7fffffffffffffffffb518f58000000000000000004da1e07fffffffffffffffff949a64 <|
  consChunk 288 0x800000000000000000245b527fffffffffffffffffdc05ee800000000000000000493e0e <|
  consChunk 288 0x7fffffffffffffffffe428a67fffffffffffffffffdedcb8800000000000000000221841 <|
  consChunk 288 0x7ffffffffffffffffffaf07780000000000000000022e6ef800000000000000000031451 <|
  consChunk 288 0x7ffffffffffffffffff8454380000000000000000012c9267fffffffffffffffffebb778 <|
  consChunk 288 0x7ffffffffffffffffff002047ffffffffffffffffff82cc17fffffffffffffffffea1bf6 <|
  consChunk 288 0x800000000000000079e1ba6f80000000000000006f9fa18780000000000000000001bfd7 <|
  consChunk 288 0x800000000000000042b8f06180000000000000005332453b80000000000000006f128b76 <|
  consChunk 288 0x800000000000000004f7cf708000000000000000291b2191800000000000000037967459 <|
  consChunk 288 0x80000000000000000f7bb9978000000000000000189deed38000000000000000214d8a8f <|
  consChunk 288 0x8000000000000000004a9a1d80000000000000000af0fa39800000000000000005d9d652 <|
  consChunk 288 0x8000000000000000035eaf5d8000000000000000011881d4800000000000000008317e77 <|
  consChunk 288 0x800000000000000003f13cad800000000000000000659b70800000000000000003d113af <|
  consChunk 288 0x800000000000000000df89dd800000000000000001f498a3800000000000000000cd1c4b <|
  consChunk 288 0x8000000000000000006b8af680000000000000000090bff3800000000000000000ee3f70 <|
  0x8000000000000001e8527b678000000000000032ee61c05680000000000000000052c278

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1747` pass. -/
theorem node1747_first : firstCheck 1747 node1747 = true := by
  cega

/-- The fields `13` to `24` of the node `1747` pass. -/
theorem node1747_second : fieldsCheck 13 12 1747 node1747 = true := by
  cega

/-- The stored value of the node `1748`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1748 : ℕ :=
  consChunk 288 0x8000000000000000009d9b9f800000000000000003dae5817ffffffffffffffffc92273b <|
  consChunk 288 0x80000000000000000081e5577fffffffffffffffff487c607ffffffffffffffffefd3174 <|
  consChunk 288 0x7fffffffffffffffffbaed408000000000000000004a3e887fffffffffffffffff9b76ab <|
  consChunk 288 0x80000000000000000021b1467fffffffffffffffffdfc02d80000000000000000043ecb0 <|
  consChunk 288 0x7fffffffffffffffffe6eb3b7fffffffffffffffffdf8fa38000000000000000001ed1c0 <|
  consChunk 288 0x7ffffffffffffffffffca51180000000000000000020eaae80000000000000000003f5d5 <|
  consChunk 288 0x7ffffffffffffffffff79ca080000000000000000010e7007fffffffffffffffffec1ff8 <|
  consChunk 288 0x7ffffffffffffffffff0c3827ffffffffffffffffff783617fffffffffffffffffeb6985 <|
  consChunk 288 0x80000000000000009af07af380000000000000008c576e51800000000000000000026870 <|
  consChunk 288 0x800000000000000057ea9f3780000000000000006c34db5080000000000000008e67264d <|
  consChunk 288 0x800000000000000006c75285800000000000000037a6c34280000000000000004a53f185 <|
  consChunk 288 0x800000000000000015ccf7b8800000000000000022644b4d80000000000000002df5c264 <|
  consChunk 288 0x80000000000000000050a41880000000000000000f8c74bd800000000000000008534867 <|
  consChunk 288 0x80000000000000000470e7c7800000000000000001c31d8e80000000000000000b8e7173 <|
  consChunk 288 0x800000000000000005867a0b8000000000000000006ce87b800000000000000005af86dd <|
  consChunk 288 0x8000000000000000016604388000000000000000027865a580000000000000000150f668 <|
  consChunk 288 0x80000000000000000068f888800000000000000000eafb13800000000000000001147d30 <|
  0x80000000000000022521ce36800000000000003251f03f2f80000000000000000051c3f8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1748` pass. -/
theorem node1748_first : firstCheck 1748 node1748 = true := by
  cega

/-- The fields `13` to `24` of the node `1748` pass. -/
theorem node1748_second : fieldsCheck 13 12 1748 node1748 = true := by
  cega

/-- The stored value of the node `1749`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1749 : ℕ :=
  consChunk 288 0x80000000000000000099977e800000000000000003c2ee737ffffffffffffffffca76e95 <|
  consChunk 288 0x8000000000000000007e99847fffffffffffffffff4d14c77fffffffffffffffff03a1bd <|
  consChunk 288 0x7fffffffffffffffffbcbc558000000000000000004864fd7fffffffffffffffff9e07a0 <|
  consChunk 288 0x80000000000000000020d3607fffffffffffffffffe09fe580000000000000000042286a <|
  consChunk 288 0x7fffffffffffffffffe798737fffffffffffffffffe0564b8000000000000000001dfcfc <|
  consChunk 288 0x7ffffffffffffffffffcc83880000000000000000020158180000000000000000003e4a2 <|
  consChunk 288 0x7ffffffffffffffffff7c9848000000000000000001072057fffffffffffffffffec99b0 <|
  consChunk 288 0x7ffffffffffffffffff1252d7ffffffffffffffffff7b0e57fffffffffffffffffebf019 <|
  consChunk 288 0x80000000000000007f76f51e8000000000000000726b8c44800000000000000000026074 <|
  consChunk 288 0x80000000000000004b17194580000000000000005b1910dc8000000000000000762d5846 <|
  consChunk 288 0x800000000000000005f5529f800000000000000030f8ae038000000000000000406460d9 <|
  consChunk 288 0x800000000000000013cd866f80000000000000001eecbdf3800000000000000028cda096 <|
  consChunk 288 0x80000000000000000036c97b80000000000000000e3a1e16800000000000000007992d2f <|
  consChunk 288 0x800000000000000003ca0209800000000000000001c29e5780000000000000000a81769f <|
  consChunk 288 0x8000000000000000050432da80000000000000000048e98c800000000000000005624a01 <|
  consChunk 288 0x80000000000000000167e5c28000000000000000020514788000000000000000015525a4 <|
  consChunk 288 0x8000000000000000006673ae800000000000000000eba0d0800000000000000000ce1301 <|
  0x80000000000000022e6213e58000000000000031af274e8b80000000000000000050c7aa

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1749` pass. -/
theorem node1749_first : firstCheck 1749 node1749 = true := by
  cega

/-- The fields `13` to `24` of the node `1749` pass. -/
theorem node1749_second : fieldsCheck 13 12 1749 node1749 = true := by
  cega

/-- The stored value of the node `1750`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1750 : ℕ :=
  consChunk 288 0x8000000000000000009b76a3800000000000000003b162a77ffffffffffffffffcb6be11 <|
  consChunk 288 0x8000000000000000007ff7b57fffffffffffffffff4cba497fffffffffffffffff04b474 <|
  consChunk 288 0x7fffffffffffffffffbaae4a8000000000000000004806807fffffffffffffffff9c7765 <|
  consChunk 288 0x80000000000000000021af5b7fffffffffffffffffdec17a80000000000000000043ce5f <|
  consChunk 288 0x7fffffffffffffffffe644f57fffffffffffffffffe12fd38000000000000000001f81f6 <|
  consChunk 288 0x7ffffffffffffffffffb6993800000000000000000205c0580000000000000000002ea92 <|
  consChunk 288 0x7ffffffffffffffffff8c354800000000000000000115c307fffffffffffffffffed23d7 <|
  consChunk 288 0x7ffffffffffffffffff12a937ffffffffffffffffff8acc17fffffffffffffffffebb749 <|
  consChunk 288 0x80000000000000003e31ab0d8000000000000000374ffa3280000000000000000001aec6 <|
  consChunk 288 0x800000000000000026ee6c0480000000000000002e104fcf80000000000000003a75b6d7 <|
  consChunk 288 0x8000000000000000032f1d1b80000000000000001aaf57d480000000000000002213c317 <|
  consChunk 288 0x80000000000000000b2d5ae18000000000000000111e77ab8000000000000000161d9a65 <|
  consChunk 288 0x80000000000000000012447a800000000000000008182ead800000000000000004479ec5 <|
  consChunk 288 0x800000000000000001f4c70c800000000000000001181231800000000000000005ed89f2 <|
  consChunk 288 0x800000000000000002d8f46c8000000000000000001739048000000000000000032b40e3 <|
  consChunk 288 0x800000000000000000e47d21800000000000000000fa15e3800000000000000000d6a772 <|
  consChunk 288 0x80000000000000000063fc268000000000000000009257e080000000000000000055404a <|
  0x8000000000000001c7afb08c80000000000000311520acb38000000000000000004fcd8b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1750` pass. -/
theorem node1750_first : firstCheck 1750 node1750 = true := by
  cega

/-- The fields `13` to `24` of the node `1750` pass. -/
theorem node1750_second : fieldsCheck 13 12 1750 node1750 = true := by
  cega

/-- The stored value of the node `1751`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1751 : ℕ :=
  consChunk 288 0x800000000000000000a1bce6800000000000000003a4be8c7ffffffffffffffffcc18208 <|
  consChunk 288 0x80000000000000000084d32d7fffffffffffffffff48aa947fffffffffffffffff01bf77 <|
  consChunk 288 0x7fffffffffffffffffb5bdd580000000000000000048c4e67fffffffffffffffff97d090 <|
  consChunk 288 0x80000000000000000023d4ef7fffffffffffffffffdad74d8000000000000000004801b3 <|
  consChunk 288 0x7fffffffffffffffffe372e37fffffffffffffffffe2166c80000000000000000022c838 <|
  consChunk 288 0x7ffffffffffffffffff8eb988000000000000000002176c78000000000000000000143a3 <|
  consChunk 288 0x7ffffffffffffffffffa5531800000000000000000134c7b7fffffffffffffffffedb993 <|
  consChunk 288 0x7ffffffffffffffffff0eaae7ffffffffffffffffffa41da7fffffffffffffffffeaef3e <|
  consChunk 288 0x80000000000000000d290c7f80000000000000000bf4e4bd800000000000000000007ed0 <|
  consChunk 288 0x8000000000000000097b80c080000000000000000a6f0cc280000000000000000cb6412e <|
  consChunk 288 0x800000000000000000bf6de980000000000000000760e9bd80000000000000000896993a <|
  consChunk 288 0x8000000000000000031cdef580000000000000000472cde68000000000000000056186e8 <|
  consChunk 288 0x800000000000000000011a58800000000000000002430e4080000000000000000120941f <|
  consChunk 288 0x800000000000000000769dd980000000000000000051603c800000000000000001a305a2 <|
  consChunk 288 0x800000000000000000d469b080000000000000000000bd6d800000000000000000e251e6 <|
  consChunk 288 0x80000000000000000049be4b80000000000000000034779d8000000000000000003eaaa6 <|
  consChunk 288 0x8000000000000000006191b48000000000000000002925568000000000000000000e14b7 <|
  0x8000000000000001d0766f8980000000000000309996ee6f8000000000000000004ed597

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1751` pass. -/
theorem node1751_first : firstCheck 1751 node1751 = true := by
  cega

/-- The fields `13` to `24` of the node `1751` pass. -/
theorem node1751_second : fieldsCheck 13 12 1751 node1751 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
