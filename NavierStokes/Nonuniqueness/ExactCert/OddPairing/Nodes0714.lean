/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0702
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5712` to `5719` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5712` to `5719`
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

* `node5712` to `node5719`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5712_first`, `_second` to `node5719_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5712`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5712 : ℕ :=
  consChunk 288 0x800000000000000002da5ffa8000000000000000097c00527fffffffffffffffe0295565 <|
  consChunk 288 0x800000000000000001987b807ffffffffffffffffd51d86e7ffffffffffffffffd09920d <|
  consChunk 288 0x7fffffffffffffffff26bc668000000000000000015a721e7ffffffffffffffffea95a2d <|
  consChunk 288 0x8000000000000000007b94407fffffffffffffffff94c0da800000000000000001009acf <|
  consChunk 288 0x7fffffffffffffffffa68a1f7fffffffffffffffff99599d8000000000000000007654cb <|
  consChunk 288 0x7fffffffffffffffffea5bb180000000000000000072fdce8000000000000000000949b3 <|
  consChunk 288 0x7fffffffffffffffffe5145b8000000000000000003f041a7fffffffffffffffffc5beba <|
  consChunk 288 0x7fffffffffffffffffcfbad97fffffffffffffffffec73477fffffffffffffffffb7714f <|
  consChunk 288 0x8000000000007d184ae362a38000000000171e7a07c909eb800000000000000000011ae0 <|
  consChunk 288 0x80000000000000f08c24b56f8000000000000256d9ae3f4a80000000000007469391f296 <|
  consChunk 288 0x800000000000020bb0ebcb6b800000000000000174022fb2800000000000004bab438126 <|
  consChunk 288 0x8000000000000009e87787e1800000000000000f4d9fdeef80000000000000312372f291 <|
  consChunk 288 0x8000000000000000072341f380000000000000013891033d80000000000000010a615580 <|
  consChunk 288 0x80000000000000004e1a592b800000000000000061d8a4758000000000000000c3dcd0c0 <|
  consChunk 288 0x800000000000000006545db880000000000000014e8e944a8000000000000000127d5743 <|
  consChunk 288 0x80000000000000005b714564800000000000000024e25f8b8000000000000001932cd55c <|
  consChunk 288 0x8000000000000000014fd85080000000000000003c60ca5880000000000000007036b265 <|
  0x80000000000055d3812c5c528000000000000eb0cfd08464800000000000000009f53467

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5712` pass. -/
theorem node5712_first : firstCheck 5712 node5712 = true := by
  cega

/-- The fields `13` to `24` of the node `5712` pass. -/
theorem node5712_second : fieldsCheck 13 12 5712 node5712 = true := by
  cega

/-- The stored value of the node `5713`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5713 : ℕ :=
  consChunk 288 0x800000000000000002d8095380000000000000000956c3347fffffffffffffffe0c3789e <|
  consChunk 288 0x8000000000000000019a15a37ffffffffffffffffd555d6d7ffffffffffffffffd0dd44b <|
  consChunk 288 0x7fffffffffffffffff22e1188000000000000000015678777ffffffffffffffffea78333 <|
  consChunk 288 0x8000000000000000007cc6137fffffffffffffffff91042480000000000000000102ae0f <|
  consChunk 288 0x7fffffffffffffffffa40b427fffffffffffffffff9ba83c80000000000000000078fa39 <|
  consChunk 288 0x7fffffffffffffffffe786768000000000000000007300e4800000000000000000071991 <|
  consChunk 288 0x7fffffffffffffffffe7649880000000000000000040b0267fffffffffffffffffc71bc8 <|
  consChunk 288 0x7fffffffffffffffffcff6437fffffffffffffffffeea0107fffffffffffffffffb7559f <|
  consChunk 288 0x8000000000007c21b64cafc7800000000016f1137ad6969f7fffffffffffffffffffa30e <|
  consChunk 288 0x80000000000000ee80ef85be80000000000002522519d63e8000000000000737feae15da <|
  consChunk 288 0x8000000000000207a0cedde180000000000000015c1c2274800000000000004b01779a75 <|
  consChunk 288 0x8000000000000009cea35596800000000000000f1cc29fd28000000000000030b7b08843 <|
  consChunk 288 0x800000000000000006ea2bbb80000000000000012ed691d180000000000000010425f28f <|
  consChunk 288 0x80000000000000004b897d16800000000000000060a4cc7e8000000000000000be2cb55d <|
  consChunk 288 0x80000000000000000400353c80000000000000014b9a020480000000000000000fcfecb4 <|
  consChunk 288 0x800000000000000059e41ed18000000000000000238cf4c08000000000000001900b4cbf <|
  consChunk 288 0x80000000000000000148f2a980000000000000003b618d4f80000000000000006ef719df <|
  0x80000000000055a5b95a2ac08000000000000ea0adb0dda7800000000000000009e5cdbc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5713` pass. -/
theorem node5713_first : firstCheck 5713 node5713 = true := by
  cega

/-- The fields `13` to `24` of the node `5713` pass. -/
theorem node5713_second : fieldsCheck 13 12 5713 node5713 = true := by
  cega

/-- The stored value of the node `5714`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5714 : ℕ :=
  consChunk 288 0x800000000000000002dce6478000000000000000093986d17fffffffffffffffe1540c23 <|
  consChunk 288 0x800000000000000001a154cc7ffffffffffffffffd52d4707ffffffffffffffffd0b8b68 <|
  consChunk 288 0x7fffffffffffffffff1a5f4b8000000000000000015459827ffffffffffffffffea0ac04 <|
  consChunk 288 0x800000000000000000800ca47fffffffffffffffff89fbc980000000000000000108e3c1 <|
  consChunk 288 0x7fffffffffffffffff9f236a7fffffffffffffffff9e08b98000000000000000007e754a <|
  consChunk 288 0x7fffffffffffffffffe2e333800000000000000000745c8a80000000000000000003d4ba <|
  consChunk 288 0x7fffffffffffffffffeaa7868000000000000000004403387fffffffffffffffffc88a00 <|
  consChunk 288 0x7fffffffffffffffffcfc1207ffffffffffffffffff1c2467fffffffffffffffffb65172 <|
  consChunk 288 0x8000000000007b2c8d1135c9800000000016c3f6a5d9eddf7ffffffffffffffffffd6046 <|
  consChunk 288 0x80000000000000ec8dbd53ba800000000000024d85b9cc9f8000000000000729ab5e9e90 <|
  consChunk 288 0x8000000000000203994e79f380000000000000014d2d9a6f800000000000004a635cf2a5 <|
  consChunk 288 0x8000000000000009b74e1909800000000000000ef1dc7714800000000000003051e7b74b <|
  consChunk 288 0x800000000000000006ce211e80000000000000012751cf018000000000000000ff1f0b53 <|
  consChunk 288 0x800000000000000049dd117580000000000000005f82c9fb8000000000000000b9f81395 <|
  consChunk 288 0x800000000000000002728b41800000000000000148d409f980000000000000000db9494a <|
  consChunk 288 0x8000000000000000586c21bd800000000000000022ca928380000000000000018cf1ea66 <|
  consChunk 288 0x800000000000000001422cb080000000000000003a71d02280000000000000006e0be7c1 <|
  0x80000000000055783237f9fa8000000000000e90aa9176c2800000000000000009d6640e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5714` pass. -/
theorem node5714_first : firstCheck 5714 node5714 = true := by
  cega

/-- The fields `13` to `24` of the node `5714` pass. -/
theorem node5714_second : fieldsCheck 13 12 5714 node5714 = true := by
  cega

/-- The stored value of the node `5715`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5715 : ℕ :=
  consChunk 288 0x800000000000000002e462818000000000000000091f9ea57fffffffffffffffe1df7709 <|
  consChunk 288 0x800000000000000001aa98fa7ffffffffffffffffd4e11ce7ffffffffffffffffd06d73c <|
  consChunk 288 0x7fffffffffffffffff103c1f80000000000000000152f2207ffffffffffffffffe980bb3 <|
  consChunk 288 0x800000000000000000840e757fffffffffffffffff81ce528000000000000000011091e8 <|
  consChunk 288 0x7fffffffffffffffff9964527fffffffffffffffffa068e780000000000000000084ef09 <|
  consChunk 288 0x7fffffffffffffffffdda1bf80000000000000000076345e8000000000000000000033ae <|
  consChunk 288 0x7fffffffffffffffffee3a5c80000000000000000047ea5f7fffffffffffffffffc9fa3d <|
  consChunk 288 0x7fffffffffffffffffcf62497ffffffffffffffffff5362d7fffffffffffffffffb4f982 <|
  consChunk 288 0x8000000000007a38a09ed5c58000000000169726e75f687b7ffffffffffffffffffad8aa <|
  consChunk 288 0x80000000000000eac9473a6c800000000000024904afe2d9800000000000071bc6e818a1 <|
  consChunk 288 0x80000000000001ff9f6cb91c80000000000000015254fb678000000000000049dc4fabe3 <|
  consChunk 288 0x8000000000000009a6edfa46800000000000000ed5ffcee0800000000000002ffa1074dd <|
  consChunk 288 0x800000000000000006d1f9b7800000000000000125fbafb18000000000000000fd7c6886 <|
  consChunk 288 0x800000000000000049f66d6f80000000000000005ef5dfcd8000000000000000b9d5686d <|
  consChunk 288 0x800000000000000002f536868000000000000001464179a580000000000000000dcefb20 <|
  consChunk 288 0x8000000000000000578854ab80000000000000002302a40380000000000000018a39b9a3 <|
  consChunk 288 0x8000000000000000013b85e4800000000000000039e4e74080000000000000006d86e21d <|
  0x800000000000554a889701348000000000000e80a5231aab800000000000000009c70de4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5715` pass. -/
theorem node5715_first : firstCheck 5715 node5715 = true := by
  cega

/-- The fields `13` to `24` of the node `5715` pass. -/
theorem node5715_second : fieldsCheck 13 12 5715 node5715 = true := by
  cega

/-- The stored value of the node `5716`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5716 : ℕ :=
  consChunk 288 0x800000000000000002e97ff580000000000000000903f07d7fffffffffffffffe26a857e <|
  consChunk 288 0x800000000000000001b1ee4c7ffffffffffffffffd4b42807ffffffffffffffffd0437d5 <|
  consChunk 288 0x7fffffffffffffffff07c2228000000000000000015104977ffffffffffffffffe9123d4 <|
  consChunk 288 0x80000000000000000087535c7fffffffffffffffff7ad3d280000000000000000116d0c0 <|
  consChunk 288 0x7fffffffffffffffff9483ea7fffffffffffffffffa2b5038000000000000000008a65ce <|
  consChunk 288 0x7fffffffffffffffffd90d3f8000000000000000007798237ffffffffffffffffffcff1b <|
  consChunk 288 0x7ffffffffffffffffff16bf98000000000000000004b39ba7fffffffffffffffffcb5c10 <|
  consChunk 288 0x7fffffffffffffffffcf27257ffffffffffffffffff849767fffffffffffffffffb3f006 <|
  consChunk 288 0x8000000000007945a7adc9a68000000000166aa4bd3f5ad07ffffffffffffffffff89e6a <|
  consChunk 288 0x80000000000000e92c62bc4d80000000000002448cf93e06800000000000070e4997bfcc <|
  consChunk 288 0x80000000000001fbb4df8444800000000000000165a34d09800000000000004961c001f9 <|
  consChunk 288 0x80000000000000099b82cde8800000000000000ec71f7f45800000000000002faa9e85dc <|
  consChunk 288 0x800000000000000006ded7db800000000000000129eb4d6c8000000000000000fec965ff <|
  consChunk 288 0x80000000000000004b4db9b280000000000000005efad60c8000000000000000bcd5e46f <|
  consChunk 288 0x8000000000000000051ed680800000000000000143c35f6b80000000000000000fe20c5b <|
  consChunk 288 0x800000000000000057486d63800000000000000023d349a4800000000000000187db175e <|
  consChunk 288 0x80000000000000000134fdc8800000000000000039c3838c80000000000000006d236055 <|
  0x800000000000551ca7c060f58000000000000e709699beba800000000000000009b7cf9e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5716` pass. -/
theorem node5716_first : firstCheck 5716 node5716 = true := by
  cega

/-- The fields `13` to `24` of the node `5716` pass. -/
theorem node5716_second : fieldsCheck 13 12 5716 node5716 = true := by
  cega

/-- The stored value of the node `5717`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5717 : ℕ :=
  consChunk 288 0x800000000000000002e7ed9d800000000000000008e210d97fffffffffffffffe2f95f2b <|
  consChunk 288 0x800000000000000001b3e9bd7ffffffffffffffffd4e03037ffffffffffffffffd079237 <|
  consChunk 288 0x7fffffffffffffffff03c97c8000000000000000014d7dd37ffffffffffffffffe8efcaf <|
  consChunk 288 0x8000000000000000008896917fffffffffffffffff7712f0800000000000000001191d06 <|
  consChunk 288 0x7fffffffffffffffff91fccb7fffffffffffffffffa4dc048000000000000000008d1d53 <|
  consChunk 288 0x7fffffffffffffffffd643e780000000000000000077b8237ffffffffffffffffffae41b <|
  consChunk 288 0x7ffffffffffffffffff3a3888000000000000000004cedef7fffffffffffffffffcca160 <|
  consChunk 288 0x7fffffffffffffffffcf52c77ffffffffffffffffffa62277fffffffffffffffffb3c150 <|
  consChunk 288 0x80000000000078535b90c7b38000000000163e6da8675d297ffffffffffffffffff72fd8 <|
  consChunk 288 0x80000000000000e79a2f5fd4800000000000023ff8bee8318000000000000701051fe8fa <|
  consChunk 288 0x80000000000001f7d81ae19c800000000000000174c593698000000000000048da84a344 <|
  consChunk 288 0x80000000000000098df9245d800000000000000eba2eb60f800000000000002f543553ab <|
  consChunk 288 0x800000000000000006d7367b80000000000000012e27fe178000000000000001005d5948 <|
  consChunk 288 0x80000000000000004c65094180000000000000005f046a7d8000000000000000bf396912 <|
  consChunk 288 0x80000000000000000728cc1680000000000000014131769f80000000000000001227e16a <|
  consChunk 288 0x8000000000000000574533c48000000000000000246307938000000000000001856967db <|
  consChunk 288 0x8000000000000000012e93e0800000000000000039c6f66380000000000000006c7b46e9 <|
  0x80000000000054ee90f1e5298000000000000e607f93b79e800000000000000009a8a8e4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5717` pass. -/
theorem node5717_first : firstCheck 5717 node5717 = true := by
  cega

/-- The fields `13` to `24` of the node `5717` pass. -/
theorem node5717_second : fieldsCheck 13 12 5717 node5717 = true := by
  cega

/-- The stored value of the node `5718`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5718 : ℕ :=
  consChunk 288 0x800000000000000002dcf2fa800000000000000008b7338d7fffffffffffffffe38ea6b6 <|
  consChunk 288 0x800000000000000001ae63a97ffffffffffffffffd589a5a7ffffffffffffffffd135be4 <|
  consChunk 288 0x7fffffffffffffffff061cb080000000000000000147affa7ffffffffffffffffe937fc1 <|
  consChunk 288 0x800000000000000000870be97fffffffffffffffff77d25380000000000000000115e116 <|
  consChunk 288 0x7fffffffffffffffff92bd7d7fffffffffffffffffa6d34c8000000000000000008bfd70 <|
  consChunk 288 0x7fffffffffffffffffd5f9ea80000000000000000076117a7ffffffffffffffffffa4f43 <|
  consChunk 288 0x7ffffffffffffffffff4811f8000000000000000004c63747fffffffffffffffffcdc168 <|
  consChunk 288 0x7fffffffffffffffffd00f9d7ffffffffffffffffffb1f757fffffffffffffffffb4c5e6 <|
  consChunk 288 0x8000000000007761a733f0f0800000000016127cc48970c97ffffffffffffffffff6dc7c <|
  consChunk 288 0x80000000000000e5f8409890800000000000023b2fbe3f9c80000000000006f3cc1e4cba <|
  consChunk 288 0x80000000000001f40602e7758000000000000001700f281f8000000000000048334e3313 <|
  consChunk 288 0x800000000000000977f8765e800000000000000ea456c7c8800000000000002eea2c6aca <|
  consChunk 288 0x800000000000000006af51fd80000000000000012dc6320a8000000000000000ff91e094 <|
  consChunk 288 0x80000000000000004c030ecc80000000000000005e6d964f8000000000000000bd82a867 <|
  consChunk 288 0x80000000000000000765709680000000000000013e7b73a7800000000000000012b507c9 <|
  consChunk 288 0x800000000000000056f7d07380000000000000002413c978800000000000000182688b92 <|
  consChunk 288 0x8000000000000000012847b68000000000000000399425a380000000000000006b5912de <|
  0x80000000000054c0575a2f908000000000000e5066bd4e3f800000000000000009999515

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5718` pass. -/
theorem node5718_first : firstCheck 5718 node5718 = true := by
  cega

/-- The fields `13` to `24` of the node `5718` pass. -/
theorem node5718_second : fieldsCheck 13 12 5718 node5718 = true := by
  cega

/-- The stored value of the node `5719`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5719 : ℕ :=
  consChunk 288 0x800000000000000002c7fe2f80000000000000000882bd7c7fffffffffffffffe42af21e <|
  consChunk 288 0x800000000000000001a0e86b7ffffffffffffffffd6b83187ffffffffffffffffd281a67 <|
  consChunk 288 0x7fffffffffffffffff0f1aff8000000000000000013f75df7ffffffffffffffffe9f13ce <|
  consChunk 288 0x80000000000000000082897f7fffffffffffffffff7d55eb8000000000000000010cc7c3 <|
  consChunk 288 0x7fffffffffffffffff96f7bb7fffffffffffffffffa898d480000000000000000086cb53 <|
  consChunk 288 0x7fffffffffffffffffd854b08000000000000000007288c77ffffffffffffffffffb567b <|
  consChunk 288 0x7ffffffffffffffffff3f1528000000000000000004977f87fffffffffffffffffceba8d <|
  consChunk 288 0x7fffffffffffffffffd166cb7ffffffffffffffffffa6d8b7fffffffffffffffffb7106c <|
  consChunk 288 0x8000000000007670c3183674800000000015e6cbda6ea9617ffffffffffffffffff7b4d0 <|
  consChunk 288 0x80000000000000e442c982e280000000000002363de34c1e80000000000006e691f667c2 <|
  consChunk 288 0x80000000000001f03bc853ce8000000000000001578392bc80000000000000476f70c34e <|
  consChunk 288 0x80000000000000095954783f800000000000000e83a61d23800000000000002e6d9a9967 <|
  consChunk 288 0x80000000000000000676d79c800000000000000127ea4dfd8000000000000000fbeb229c <|
  consChunk 288 0x80000000000000004a3237c480000000000000005d03ca108000000000000000b76255cc <|
  consChunk 288 0x800000000000000005a22c8b80000000000000013bb5cd7b80000000000000001111598b <|
  consChunk 288 0x800000000000000056277d4b80000000000000002303e38980000000000000017eb65f6c <|
  consChunk 288 0x8000000000000000012218d580000000000000003905603e800000000000000069e3e9f6 <|
  0x80000000000054922bd6df7f8000000000000e405c8113cb8000000000000000098a8903

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5719` pass. -/
theorem node5719_first : firstCheck 5719 node5719 = true := by
  cega

/-- The fields `13` to `24` of the node `5719` pass. -/
theorem node5719_second : fieldsCheck 13 12 5719 node5719 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
