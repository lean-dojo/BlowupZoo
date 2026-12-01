/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0697
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5672` to `5679` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5672` to `5679`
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

* `node5672` to `node5679`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5672_first`, `_second` to `node5679_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5672`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5672 : ℕ :=
  consChunk 288 0x800000000000000006626e6f800000000000000015135dbe7fffffffffffffffba4c87b1 <|
  consChunk 288 0x8000000000000000039bfadf7ffffffffffffffffa01c8c77ffffffffffffffff95bcc0a <|
  consChunk 288 0x7ffffffffffffffffe0bdce0800000000000000003007a837ffffffffffffffffcf91e9d <|
  consChunk 288 0x8000000000000000011923677fffffffffffffffff059bd680000000000000000246837f <|
  consChunk 288 0x7fffffffffffffffff30b1e97fffffffffffffffff1e81398000000000000000011074dd <|
  consChunk 288 0x7fffffffffffffffffc85cc880000000000000000102f0438000000000000000000f75f4 <|
  consChunk 288 0x7fffffffffffffffffc93881800000000000000000918de17fffffffffffffffff8013ee <|
  consChunk 288 0x7fffffffffffffffff93d16c7fffffffffffffffffd8fe697fffffffffffffffff5c3d56 <|
  consChunk 288 0x800000000000a8d2e33a897580000000001f1156250876337ffffffffffffffffffec66b <|
  consChunk 288 0x800000000000013e18903e0a8000000000000330971d3cd780000000000009ad9e6d012e <|
  consChunk 288 0x80000000000002bda5d301ef800000000000000225ed6ba080000000000000686687d2ca <|
  consChunk 288 0x800000000000000daa37f40880000000000000140c9641d5800000000000004359913d26 <|
  consChunk 288 0x80000000000000000c35937e80000000000000018cc676258000000000000001584a89b7 <|
  consChunk 288 0x800000000000000060afd3c7800000000000000081a4a82a800000000000000115f006e5 <|
  consChunk 288 0x80000000000000000662127d8000000000000001cd4cd49d800000000000000015e37ccf <|
  consChunk 288 0x80000000000000007b1df98980000000000000002d71b60380000000000000021a85adfc <|
  consChunk 288 0x800000000000000002e357a2800000000000000050e995b580000000000000009c45b792 <|
  0x8000000000005d1363477031800000000000115f03f2539680000000000000000c7c760e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5672` pass. -/
theorem node5672_first : firstCheck 5672 node5672 = true := by
  cega

/-- The fields `13` to `24` of the node `5672` pass. -/
theorem node5672_second : fieldsCheck 13 12 5672 node5672 = true := by
  cega

/-- The stored value of the node `5673`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5673 : ℕ :=
  consChunk 288 0x8000000000000000065639ec800000000000000014c08ced7fffffffffffffffbb84b75d <|
  consChunk 288 0x800000000000000003991baf7ffffffffffffffffa0f2d097ffffffffffffffff96b4720 <|
  consChunk 288 0x7ffffffffffffffffe093927800000000000000002f6afee7ffffffffffffffffcfacdad <|
  consChunk 288 0x8000000000000000011944e07fffffffffffffffff01ba468000000000000000024638f8 <|
  consChunk 288 0x7fffffffffffffffff2e52c97fffffffffffffffff2300e980000000000000000112aeb2 <|
  consChunk 288 0x7fffffffffffffffffc4adac80000000000000000101861a8000000000000000000c4adf <|
  consChunk 288 0x7fffffffffffffffffccc80d800000000000000000931bc37fffffffffffffffff82b626 <|
  consChunk 288 0x7fffffffffffffffff94bfda7fffffffffffffffffdc478b7fffffffffffffffff5cfe9d <|
  consChunk 288 0x800000000000a79b44c7554680000000001ed8ab9a9e60237ffffffffffffffffffcb667 <|
  consChunk 288 0x800000000000013bb6099244800000000000032a7d653d11800000000000099c0e99fe67 <|
  consChunk 288 0x80000000000002b8a1a5d3eb80000000000000020cd72e23800000000000006789b69da4 <|
  consChunk 288 0x800000000000000d89d595ad8000000000000013d74c06b18000000000000042cf24eebc <|
  consChunk 288 0x80000000000000000be78bf18000000000000001830b718f800000000000000151e0e5ad <|
  consChunk 288 0x80000000000000005e33f54c8000000000000000804c9cc980000000000000010faade36 <|
  consChunk 288 0x80000000000000000421f7b28000000000000001c96e577c800000000000000013417219 <|
  consChunk 288 0x8000000000000000795d276f80000000000000002c2a1870800000000000000216b58540 <|
  consChunk 288 0x800000000000000002d589e280000000000000004fcc420b80000000000000009ab45992 <|
  0x8000000000005ce49b341d9b800000000000114cf0d668f480000000000000000c6b761b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5673` pass. -/
theorem node5673_first : firstCheck 5673 node5673 = true := by
  cega

/-- The fields `13` to `24` of the node `5673` pass. -/
theorem node5673_second : fieldsCheck 13 12 5673 node5673 = true := by
  cega

/-- The stored value of the node `5674`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5674 : ℕ :=
  consChunk 288 0x8000000000000000065520aa8000000000000000147a4a397fffffffffffffffbcad6f68 <|
  consChunk 288 0x8000000000000000039eed857ffffffffffffffffa1337e07ffffffffffffffff970a5d0 <|
  consChunk 288 0x7ffffffffffffffffdff6fc1800000000000000002efc60c7ffffffffffffffffcf4ca23 <|
  consChunk 288 0x8000000000000000011c997d7ffffffffffffffffef8c9608000000000000000024c4aca <|
  consChunk 288 0x7fffffffffffffffff2840177fffffffffffffffff279908800000000000000001194343 <|
  consChunk 288 0x7fffffffffffffffffbe3a6c800000000000000001022efb80000000000000000007786d <|
  consChunk 288 0x7fffffffffffffffffd1ca6f80000000000000000097335a7fffffffffffffffff857119 <|
  consChunk 288 0x7fffffffffffffffff9500a27fffffffffffffffffe107e87fffffffffffffffff5c59ac <|
  consChunk 288 0x800000000000a6650530f3c580000000001ea05ce5db647f7ffffffffffffffffff96f7e <|
  consChunk 288 0x80000000000001397360520c80000000000003246df67635800000000000098adc9041c1 <|
  consChunk 288 0x80000000000002b3aa8099198000000000000001fc1ece9c8000000000000066b4ace564 <|
  consChunk 288 0x800000000000000d6af8c5b58000000000000013a92da48d800000000000004247f12338 <|
  consChunk 288 0x80000000000000000bb936d080000000000000017bb2a33780000000000000014ccd8e4a <|
  consChunk 288 0x80000000000000005cabf62080000000000000007ef3b61a80000000000000010aa579b9 <|
  consChunk 288 0x800000000000000002a4e3ca8000000000000001c5c56b0480000000000000001133fb7e <|
  consChunk 288 0x800000000000000077b9f55380000000000000002b7efbc0800000000000000212d1160d <|
  consChunk 288 0x800000000000000002c7f69d80000000000000004ec43833800000000000000099760157 <|
  0x8000000000005cb6017f9a86800000000000113af8b2c92d80000000000000000c5a76d1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5674` pass. -/
theorem node5674_first : firstCheck 5674 node5674 = true := by
  cega

/-- The fields `13` to `24` of the node `5674` pass. -/
theorem node5674_second : fieldsCheck 13 12 5674 node5674 = true := by
  cega

/-- The stored value of the node `5675`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5675 : ℕ :=
  consChunk 288 0x800000000000000006586dd380000000000000001439bcba7fffffffffffffffbdcd2452 <|
  consChunk 288 0x800000000000000003a821147ffffffffffffffffa1385557ffffffffffffffff971f277 <|
  consChunk 288 0x7ffffffffffffffffdf2ed6b800000000000000002ea126e7ffffffffffffffffcebc9bc <|
  consChunk 288 0x8000000000000000012127157ffffffffffffffffeedeff580000000000000000254d1e9 <|
  consChunk 288 0x7fffffffffffffffff20c67c7fffffffffffffffff2c2ec2800000000000000001218099 <|
  consChunk 288 0x7fffffffffffffffffb6c04280000000000000000103a812800000000000000000020d18 <|
  consChunk 288 0x7fffffffffffffffffd750ef8000000000000000009c41dd7fffffffffffffffff882e50 <|
  consChunk 288 0x7fffffffffffffffff94fb447fffffffffffffffffe64f7c7fffffffffffffffff5b285d <|
  consChunk 288 0x800000000000a530100fc4bd80000000001e686ca5361fd87ffffffffffffffffff5b669 <|
  consChunk 288 0x8000000000000137646a6b7a800000000000031e73cc0af2800000000000097a2d2af7f7 <|
  consChunk 288 0x80000000000002aec4adb7418000000000000001fe889cb08000000000000065f2fea5d1 <|
  consChunk 288 0x800000000000000d523501e780000000000000138ad0019a8000000000000041cc41edad <|
  consChunk 288 0x80000000000000000baaf6a080000000000000017a97fb6380000000000000014b2f0ca5 <|
  consChunk 288 0x80000000000000005ce880e680000000000000007e23a6fe80000000000000010973c4e2 <|
  consChunk 288 0x8000000000000000032d5d358000000000000001c25395378000000000000000114fe6f4 <|
  consChunk 288 0x800000000000000076b4343680000000000000002bcc0be680000000000000020f39ef90 <|
  consChunk 288 0x800000000000000002ba9cf380000000000000004e24f04180000000000000009897078b <|
  0x8000000000005c874cffc0be800000000000112900ddf66680000000000000000c498b3d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5675` pass. -/
theorem node5675_first : firstCheck 5675 node5675 = true := by
  cega

/-- The fields `13` to `24` of the node `5675` pass. -/
theorem node5675_second : fieldsCheck 13 12 5675 node5675 = true := by
  cega

/-- The stored value of the node `5676`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5676 : ℕ :=
  consChunk 288 0x80000000000000000658b4fb800000000000000013f74d347fffffffffffffffbeeafa3d <|
  consChunk 288 0x800000000000000003aed5707ffffffffffffffffa164b4e7ffffffffffffffff975de72 <|
  consChunk 288 0x7ffffffffffffffffde8976d800000000000000002e3bc7f7ffffffffffffffffce5038a <|
  consChunk 288 0x80000000000000000124be3d7ffffffffffffffffee4aacf8000000000000000025b7c16 <|
  consChunk 288 0x7fffffffffffffffff1a717d7fffffffffffffffff30a483800000000000000001286aaa <|
  consChunk 288 0x7fffffffffffffffffb02bce800000000000000001048c0d7ffffffffffffffffffd337f <|
  consChunk 288 0x7fffffffffffffffffdc53f1800000000000000000a089407fffffffffffffffff8ad51f <|
  consChunk 288 0x7fffffffffffffffff9522a27fffffffffffffffffeb14f37fffffffffffffffff5a5bf7 <|
  consChunk 288 0x800000000000a3fc4895ae2480000000001e30da207928377ffffffffffffffffff264c6 <|
  consChunk 288 0x80000000000001357e84577f80000000000003187eac67a08000000000000969ed73465f <|
  consChunk 288 0x80000000000002a9f0ab923c80000000000000020e3b76f880000000000000653b83fe96 <|
  consChunk 288 0x800000000000000d3ded1335800000000000001379a51f8d8000000000000041579ceb97 <|
  consChunk 288 0x80000000000000000ba413ab80000000000000017ec0ec0780000000000000014c83f6b6 <|
  consChunk 288 0x80000000000000005e56764e80000000000000007de34b1a80000000000000010b3cd829 <|
  consChunk 288 0x8000000000000000055251db8000000000000001bef708768000000000000000136ac528 <|
  consChunk 288 0x8000000000000000765b5f3c80000000000000002ca74d7b80000000000000020bf5f3f4 <|
  consChunk 288 0x800000000000000002ad7c0880000000000000004df6927d800000000000000097d0a153 <|
  0x8000000000005c586b1b0459800000000000111702b11d6b80000000000000000c38b818

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5676` pass. -/
theorem node5676_first : firstCheck 5676 node5676 = true := by
  cega

/-- The fields `13` to `24` of the node `5676` pass. -/
theorem node5676_second : fieldsCheck 13 12 5676 node5676 = true := by
  cega

/-- The stored value of the node `5677`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5677 : ℕ :=
  consChunk 288 0x8000000000000000064f70cb800000000000000013ac4d317fffffffffffffffc00d39ce <|
  consChunk 288 0x800000000000000003ade0867ffffffffffffffffa20feb07ffffffffffffffff9824c41 <|
  consChunk 288 0x7ffffffffffffffffde4ba02800000000000000002db248f7ffffffffffffffffce50c84 <|
  consChunk 288 0x80000000000000000125745d7ffffffffffffffffee009c38000000000000000025c7d60 <|
  consChunk 288 0x7fffffffffffffffff177d3c7fffffffffffffffff34e0788000000000000000012b6227 <|
  consChunk 288 0x7fffffffffffffffffac2d8080000000000000000103a1167ffffffffffffffffff9f128 <|
  consChunk 288 0x7fffffffffffffffffdfec83800000000000000000a2819f7fffffffffffffffff8d5010 <|
  consChunk 288 0x7fffffffffffffffff95dbec7fffffffffffffffffee6fa07fffffffffffffffff5ac886 <|
  consChunk 288 0x800000000000a2c99d89f63d80000000001df9a16bde10597ffffffffffffffffff03991 <|
  consChunk 288 0x8000000000000133a1baa02180000000000003126fc05df78000000000000959e40790fd <|
  consChunk 288 0x80000000000002a52b7cd30980000000000000021972f3e98000000000000064777bd927 <|
  consChunk 288 0x800000000000000d279b462c80000000000000136a3515608000000000000040dc3b19ab <|
  consChunk 288 0x80000000000000000b8746f28000000000000001832d3e8e80000000000000014e1b8f9b <|
  consChunk 288 0x80000000000000005f775a3880000000000000007dade1cc80000000000000010c6753db <|
  consChunk 288 0x80000000000000000753e7db8000000000000001bb873885800000000000000015bde415 <|
  consChunk 288 0x800000000000000076449c8f80000000000000002d378e76800000000000000208a58ab8 <|
  consChunk 288 0x800000000000000002a0930680000000000000004defb4f4800000000000000096c0e496 <|
  0x8000000000005c295d5ace878000000000001104feec1b6480000000000000000c27fca9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5677` pass. -/
theorem node5677_first : firstCheck 5677 node5677 = true := by
  cega

/-- The fields `13` to `24` of the node `5677` pass. -/
theorem node5677_second : fieldsCheck 13 12 5677 node5677 = true := by
  cega

/-- The stored value of the node `5678`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5678 : ℕ :=
  consChunk 288 0x8000000000000000063867eb8000000000000000135463ce7fffffffffffffffc137fbf5 <|
  consChunk 288 0x800000000000000003a1e9d77ffffffffffffffffa3728bd7ffffffffffffffff99b0d80 <|
  consChunk 288 0x7ffffffffffffffffdea1d07800000000000000002cf3c9f7ffffffffffffffffceedcac <|
  consChunk 288 0x800000000000000001220c997ffffffffffffffffee20804800000000000000002555ffe <|
  consChunk 288 0x7fffffffffffffffff195c137fffffffffffffffff38d22680000000000000000128b417 <|
  consChunk 288 0x7fffffffffffffffffabdd13800000000000000001001bee7ffffffffffffffffff8ee96 <|
  consChunk 288 0x7fffffffffffffffffe185cb800000000000000000a12d0c7fffffffffffffffff8f917f <|
  consChunk 288 0x7fffffffffffffffff9768fd7fffffffffffffffffefc9457fffffffffffffffff5cf784 <|
  consChunk 288 0x800000000000a1982c0d56c680000000001dc2bc4845bb927fffffffffffffffffefb043 <|
  consChunk 288 0x8000000000000131b15368e2800000000000030c361a9ace8000000000000949da8bf970 <|
  consChunk 288 0x80000000000002a070a410068000000000000002113c656b8000000000000063963b0012 <|
  consChunk 288 0x800000000000000d096ee2f68000000000000013514dfdaf80000000000000404f0ec6ac <|
  consChunk 288 0x80000000000000000b4ad0ce800000000000000182e88e9080000000000000014d46d50d <|
  consChunk 288 0x80000000000000005f186a5780000000000000007ce20db08000000000000001099b7e1d <|
  consChunk 288 0x8000000000000000078ba0c78000000000000001b7f5d8e18000000000000000165b8815 <|
  consChunk 288 0x800000000000000075e1b21080000000000000002ce54680800000000000000204d533f8 <|
  consChunk 288 0x80000000000000000293e11c80000000000000004db02bd78000000000000000953afaf9 <|
  0x8000000000005bfa369ef51780000000000010f2fc9e43b480000000000000000c1753e5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5678` pass. -/
theorem node5678_first : firstCheck 5678 node5678 = true := by
  cega

/-- The fields `13` to `24` of the node `5678` pass. -/
theorem node5678_second : fieldsCheck 13 12 5678 node5678 = true := by
  cega

/-- The stored value of the node `5679`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5679 : ℕ :=
  consChunk 288 0x800000000000000006128bd0800000000000000012ee723d7fffffffffffffffc26c5543 <|
  consChunk 288 0x8000000000000000038a1b057ffffffffffffffffa59ac9e7ffffffffffffffff9c1197a <|
  consChunk 288 0x7ffffffffffffffffdf97131800000000000000002bfbff37ffffffffffffffffd033265 <|
  consChunk 288 0x8000000000000000011a391e7ffffffffffffffffeeb238880000000000000000245862f <|
  consChunk 288 0x7fffffffffffffffff206a347fffffffffffffffff3c75d78000000000000000011ff393 <|
  consChunk 288 0x7fffffffffffffffffaf7fd9800000000000000000f9c9cf7ffffffffffffffffffa5481 <|
  consChunk 288 0x7fffffffffffffffffe0fbbb8000000000000000009c4bf77fffffffffffffffff919672 <|
  consChunk 288 0x7fffffffffffffffff99dac27fffffffffffffffffeefd167fffffffffffffffff610b7d <|
  consChunk 288 0x800000000000a0684f84275b80000000001d8c237816f2647ffffffffffffffffff0e760 <|
  consChunk 288 0x800000000000012fa7e791458000000000000305e2fec36b8000000000000939be4b48aa <|
  consChunk 288 0x800000000000029bbc42d0dc8000000000000001f615024580000000000000629cfbb6f3 <|
  consChunk 288 0x800000000000000ce39095b180000000000000132ca7c3a1800000000000003fb2477288 <|
  consChunk 288 0x80000000000000000b00536280000000000000017d05084a8000000000000001497d09d3 <|
  consChunk 288 0x80000000000000005d4916d780000000000000007b4ca3d08000000000000001029e0c0e <|
  consChunk 288 0x800000000000000005c8a2068000000000000001b4594267800000000000000014c2f8c3 <|
  consChunk 288 0x800000000000000074f16c7180000000000000002bd4c666800000000000000200668505 <|
  consChunk 288 0x80000000000000000287657c80000000000000004d0cc2568000000000000000936daa70 <|
  0x8000000000005bcb2a55f5c580000000000010e10e7cd28680000000000000000c06b05d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5679` pass. -/
theorem node5679_first : firstCheck 5679 node5679 = true := by
  cega

/-- The fields `13` to `24` of the node `5679` pass. -/
theorem node5679_second : fieldsCheck 13 12 5679 node5679 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
