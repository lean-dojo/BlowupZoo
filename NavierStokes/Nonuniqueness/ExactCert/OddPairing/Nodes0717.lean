/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0705
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5736` to `5743` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5736` to `5743`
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

* `node5736` to `node5743`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5736_first`, `_second` to `node5743_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5736`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5736 : ℕ :=
  consChunk 288 0x800000000000000001b8e869800000000000000005ad1c307fffffffffffffffece13375 <|
  consChunk 288 0x800000000000000000f737647ffffffffffffffffe62439f7ffffffffffffffffe37849c <|
  consChunk 288 0x7fffffffffffffffff7bee85800000000000000000d04cfa7fffffffffffffffff3031b2 <|
  consChunk 288 0x8000000000000000004af60d7fffffffffffffffffbe0aec8000000000000000009bad77 <|
  consChunk 288 0x7fffffffffffffffffc92a027fffffffffffffffffc2b05c80000000000000000048609a <|
  consChunk 288 0x7ffffffffffffffffff216308000000000000000004574bd8000000000000000000501d1 <|
  consChunk 288 0x7ffffffffffffffffff0609480000000000000000026aafe7fffffffffffffffffdd3a13 <|
  consChunk 288 0x7fffffffffffffffffe2e92b7ffffffffffffffffff4e3f57fffffffffffffffffd42aef <|
  consChunk 288 0x80000000000067571be4941e80000000001322c5f1b33efb80000000000000000000435c <|
  consChunk 288 0x80000000000000c8a76195ff80000000000001ec37352b85800000000000060d06e051eb <|
  consChunk 288 0x80000000000001b2187805f680000000000000011ecea8c3800000000000003dcb790bc6 <|
  consChunk 288 0x800000000000000812475124800000000000000cd168742180000000000000283af72a0b <|
  consChunk 288 0x8000000000000000056c708c800000000000000107b308dd8000000000000000dfbbc671 <|
  consChunk 288 0x8000000000000000431ebea18000000000000000506bef5580000000000000009b26c2dd <|
  consChunk 288 0x800000000000000004fb447c8000000000000001121a9c2080000000000000000ec605a0 <|
  consChunk 288 0x80000000000000004b5a4aac80000000000000001febd78d80000000000000014d6d54dc <|
  consChunk 288 0x800000000000000000c8d448800000000000000031d6fcc780000000000000005b99afaf <|
  0x8000000000005189beb796468000000000000d38572983e38000000000000000088f6e4a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5736` pass. -/
theorem node5736_first : firstCheck 5736 node5736 = true := by
  cega

/-- The fields `13` to `24` of the node `5736` pass. -/
theorem node5736_second : fieldsCheck 13 12 5736 node5736 = true := by
  cega

/-- The stored value of the node `5737`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5737 : ℕ :=
  consChunk 288 0x800000000000000001a445df80000000000000000581dce17fffffffffffffffed567877 <|
  consChunk 288 0x800000000000000000e9195e7ffffffffffffffffe7483c07ffffffffffffffffe4b7773 <|
  consChunk 288 0x7fffffffffffffffff861269800000000000000000c9001f7fffffffffffffffff3c7440 <|
  consChunk 288 0x80000000000000000046186a7fffffffffffffffffc4a2cb80000000000000000091df0b <|
  consChunk 288 0x7fffffffffffffffffce1fe07fffffffffffffffffc3ddb68000000000000000004260fa <|
  consChunk 288 0x7ffffffffffffffffff53bbe80000000000000000041de6c800000000000000000069cc1 <|
  consChunk 288 0x7fffffffffffffffffef3461800000000000000000233f387fffffffffffffffffddd9fe <|
  consChunk 288 0x7fffffffffffffffffe437a87ffffffffffffffffff39c337fffffffffffffffffd68695 <|
  consChunk 288 0x800000000000667fe0ac89ed800000000012fb20962b4f1a80000000000000000001834d <|
  consChunk 288 0x80000000000000c72bfb6a4180000000000001e84e1e23568000000000000600d7a09272 <|
  consChunk 288 0x80000000000001ae9b93068e800000000000000130054df6800000000000003d622a76d3 <|
  consChunk 288 0x800000000000000809ccf72f800000000000000cc3f8e0ec8000000000000027f7c963a7 <|
  consChunk 288 0x8000000000000000056c8b5680000000000000010b87094d8000000000000000e124e03c <|
  consChunk 288 0x8000000000000000441927ab8000000000000000509926f280000000000000009e450526 <|
  consChunk 288 0x800000000000000007022f0080000000000000010fdae1e4800000000000000010fb9067 <|
  consChunk 288 0x80000000000000004b59c82080000000000000002072ea3480000000000000014b62df6d <|
  consChunk 288 0x800000000000000000c46b56800000000000000031d701d180000000000000005b10ee1f <|
  0x800000000000515c12d698198000000000000d29280231328000000000000000088109f0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5737` pass. -/
theorem node5737_first : firstCheck 5737 node5737 = true := by
  cega

/-- The fields `13` to `24` of the node `5737` pass. -/
theorem node5737_second : fieldsCheck 13 12 5737 node5737 = true := by
  cega

/-- The stored value of the node `5738`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5738 : ℕ :=
  consChunk 288 0x80000000000000000197abc38000000000000000055f39567fffffffffffffffedc23ed4 <|
  consChunk 288 0x800000000000000000e14cb17ffffffffffffffffe8007b57ffffffffffffffffe582795 <|
  consChunk 288 0x7fffffffffffffffff8afaa6800000000000000000c3bc1c7fffffffffffffffff431dad <|
  consChunk 288 0x8000000000000000004392ff7fffffffffffffffffc783d08000000000000000008cb275 <|
  consChunk 288 0x7fffffffffffffffffd05f2c7fffffffffffffffffc523c08000000000000000003f9095 <|
  consChunk 288 0x7ffffffffffffffffff656d38000000000000000003fc94680000000000000000006fbfa <|
  consChunk 288 0x7fffffffffffffffffef1d9580000000000000000021af017fffffffffffffffffde901d <|
  consChunk 288 0x7fffffffffffffffffe509697ffffffffffffffffff36bf77fffffffffffffffffd7de97 <|
  consChunk 288 0x80000000000065aa598a7d76800000000012d3aceee464fc80000000000000000001dd54 <|
  consChunk 288 0x80000000000000c58579100880000000000001e45cbc7cb180000000000005f45405f86c <|
  consChunk 288 0x80000000000001ab1960ba0c80000000000000012f81e01a800000000000003ce7f32b00 <|
  consChunk 288 0x8000000000000007fbdf7883800000000000000ca893495b8000000000000027aabd74dd <|
  consChunk 288 0x8000000000000000054a42bf800000000000000109d50bff8000000000000000df76ccd9 <|
  consChunk 288 0x8000000000000000436a8a1080000000000000005062a08980000000000000009df5437c <|
  consChunk 288 0x80000000000000000739f20880000000000000010d6c1a1a800000000000000011584e55 <|
  consChunk 288 0x80000000000000004ad872048000000000000000200890f58000000000000001493132e8 <|
  consChunk 288 0x800000000000000000c017ea80000000000000003184666680000000000000005a2c3872 <|
  0x800000000000512e48b5ad578000000000000d19f8b28f9d80000000000000000872b6a1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5738` pass. -/
theorem node5738_first : firstCheck 5738 node5738 = true := by
  cega

/-- The fields `13` to `24` of the node `5738` pass. -/
theorem node5738_second : fieldsCheck 13 12 5738 node5738 = true := by
  cega

/-- The stored value of the node `5739`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5739 : ℕ :=
  consChunk 288 0x800000000000000001937d5e8000000000000000054598017fffffffffffffffee242ed0 <|
  consChunk 288 0x800000000000000000e020757ffffffffffffffffe847c267ffffffffffffffffe5d3a27 <|
  consChunk 288 0x7fffffffffffffffff8a65e8800000000000000000c099ff7fffffffffffffffff43e79d <|
  consChunk 288 0x80000000000000000043826a7fffffffffffffffffc67f438000000000000000008c621a <|
  consChunk 288 0x7fffffffffffffffffcfc5b27fffffffffffffffffc684198000000000000000004017dc <|
  consChunk 288 0x7ffffffffffffffffff54da28000000000000000003f47fa800000000000000000061062 <|
  consChunk 288 0x7ffffffffffffffffff0299f8000000000000000002211f37fffffffffffffffffdf5dae <|
  consChunk 288 0x7fffffffffffffffffe558347ffffffffffffffffff460fb7fffffffffffffffffd82634 <|
  consChunk 288 0x80000000000064d6662bee82800000000012ac7047c21e3980000000000000000001460d <|
  consChunk 288 0x80000000000000c3b98b290880000000000001e05eb3758a80000000000005e7909cb2ac <|
  consChunk 288 0x80000000000001a7940d379580000000000000011c799098800000000000003c5aa81c00 <|
  consChunk 288 0x8000000000000007e72a8f12800000000000000c7ef4aa2c8000000000000027514e0c17 <|
  consChunk 288 0x80000000000000000514783d800000000000000102128db68000000000000000da6f0109 <|
  consChunk 288 0x8000000000000000412c257e80000000000000004f873690800000000000000099ab4c0f <|
  consChunk 288 0x800000000000000005715acf80000000000000010ae4dd8c80000000000000000f71e45f <|
  consChunk 288 0x800000000000000049ae758f80000000000000001ecee6b68000000000000001469c785f <|
  consChunk 288 0x800000000000000000bbd9a7800000000000000030c3f0d68000000000000000590a7416 <|
  0x80000000000051008300d5898000000000000d0ad441d264800000000000000008646d44

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5739` pass. -/
theorem node5739_first : firstCheck 5739 node5739 = true := by
  cega

/-- The fields `13` to `24` of the node `5739` pass. -/
theorem node5739_second : fieldsCheck 13 12 5739 node5739 = true := by
  cega

/-- The stored value of the node `5740`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5740 : ℕ :=
  consChunk 288 0x8000000000000000019653b2800000000000000005338bc87fffffffffffffffee7da54e <|
  consChunk 288 0x800000000000000000e478dd7ffffffffffffffffe830cf67ffffffffffffffffe5bf162 <|
  consChunk 288 0x7fffffffffffffffff854104800000000000000000bf40fc7fffffffffffffffff3fcd96 <|
  consChunk 288 0x800000000000000000457c6f7fffffffffffffffffc23da0800000000000000000901d9d <|
  consChunk 288 0x7fffffffffffffffffccce537fffffffffffffffffc7f941800000000000000000436702 <|
  consChunk 288 0x7ffffffffffffffffff27d2880000000000000000040170f8000000000000000000412d5 <|
  consChunk 288 0x7ffffffffffffffffff2266b8000000000000000002414177fffffffffffffffffe03e09 <|
  consChunk 288 0x7fffffffffffffffffe5399b7ffffffffffffffffff649047fffffffffffffffffd78ada <|
  consChunk 288 0x8000000000006403f30d8fd28000000000128570735a51c77fffffffffffffffffffe67e <|
  consChunk 288 0x80000000000000c1e85ff44680000000000001dc69b0c7bd80000000000005dacf37abe0 <|
  consChunk 288 0x80000000000001a410f19310800000000000000105ec049a800000000000003bcc00d533 <|
  consChunk 288 0x8000000000000007d0b53fd6800000000000000c518ec7b18000000000000026f5d2b6f2 <|
  consChunk 288 0x800000000000000004e9b1488000000000000000f88583018000000000000000d466e23c <|
  consChunk 288 0x80000000000000003eb6f0ff80000000000000004e5d92788000000000000000944d16f8 <|
  consChunk 288 0x8000000000000000031e410480000000000000010870f6b180000000000000000cb5bc6b <|
  consChunk 288 0x80000000000000004833639880000000000000001d8ed9c2800000000000000143d77ced <|
  consChunk 288 0x800000000000000000b7b03080000000000000002fcf404580000000000000005805df4c <|
  0x80000000000050d3301cc15e8000000000000cfbdd89604e80000000000000000856175c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5740` pass. -/
theorem node5740_first : firstCheck 5740 node5740 = true := by
  cega

/-- The fields `13` to `24` of the node `5740` pass. -/
theorem node5740_second : fieldsCheck 13 12 5740 node5740 = true := by
  cega

/-- The stored value of the node `5741`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5741 : ℕ :=
  consChunk 288 0x8000000000000000019d552a800000000000000005262cd57fffffffffffffffeed1606e <|
  consChunk 288 0x800000000000000000ec14997ffffffffffffffffe7e1c077ffffffffffffffffe56ddde <|
  consChunk 288 0x7fffffffffffffffff7d6d12800000000000000000befc147fffffffffffffffff38cf8a <|
  consChunk 288 0x80000000000000000048a9e17fffffffffffffffffbc1560800000000000000000963cd5 <|
  consChunk 288 0x7fffffffffffffffffc872f17fffffffffffffffffc977fb800000000000000000485929 <|
  consChunk 288 0x7fffffffffffffffffeea26980000000000000000041ad6680000000000000000001763f <|
  consChunk 288 0x7ffffffffffffffffff4ae9e800000000000000000270a717fffffffffffffffffe127cc <|
  consChunk 288 0x7fffffffffffffffffe4d9b47ffffffffffffffffff8be2d7fffffffffffffffffd66907 <|
  consChunk 288 0x8000000000006332dfc5126d8000000000125eb26063b8297ffffffffffffffffffe1211 <|
  consChunk 288 0x80000000000000c036185d5f80000000000001d895095fab80000000000005ce567ac8ef <|
  consChunk 288 0x80000000000001a09646bfcb8000000000000000fdf9f73b800000000000003b50cf686c <|
  consChunk 288 0x8000000000000007bf46d264800000000000000c2d9fece88000000000000026a587ffae <|
  consChunk 288 0x800000000000000004df2d5e8000000000000000f2de4b3b8000000000000000d07bfd8c <|
  consChunk 288 0x80000000000000003d8ea9ea80000000000000004d849441800000000000000091b59b63 <|
  consChunk 288 0x8000000000000000022983cc8000000000000001062ec42d80000000000000000b3f6cdd <|
  consChunk 288 0x800000000000000046fc79b480000000000000001d158f798000000000000001414c8975 <|
  consChunk 288 0x800000000000000000b39b2d80000000000000002f08edbc80000000000000005766a411 <|
  0x80000000000050a5f543f2a78000000000000cecf7aba03980000000000000000847c7ae

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5741` pass. -/
theorem node5741_first : firstCheck 5741 node5741 = true := by
  cega

/-- The fields `13` to `24` of the node `5741` pass. -/
theorem node5741_second : fieldsCheck 13 12 5741 node5741 = true := by
  cega

/-- The stored value of the node `5742`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5742 : ℕ :=
  consChunk 288 0x800000000000000001a4db9a80000000000000000519c1787fffffffffffffffef22e173 <|
  consChunk 288 0x800000000000000000f410397ffffffffffffffffe78b67b7ffffffffffffffffe514929 <|
  consChunk 288 0x7fffffffffffffffff7551e8800000000000000000bee33e7fffffffffffffffff317d4a <|
  consChunk 288 0x8000000000000000004bf7a07fffffffffffffffffb5bd058000000000000000009ca056 <|
  consChunk 288 0x7fffffffffffffffffc3f38f7fffffffffffffffffcaf1df8000000000000000004d770d <|
  consChunk 288 0x7fffffffffffffffffeaaf67800000000000000000435b6b7ffffffffffffffffffecd6e <|
  consChunk 288 0x7ffffffffffffffffff740af8000000000000000002a19eb7fffffffffffffffffe20f01 <|
  consChunk 288 0x7fffffffffffffffffe471127ffffffffffffffffffb3e1b7fffffffffffffffffd5373e <|
  consChunk 288 0x8000000000006262e711293f8000000000123838e1165cc97ffffffffffffffffffc338f <|
  consChunk 288 0x80000000000000beb165c0ba80000000000001d4df2a81f380000000000005c246e17b52 <|
  consChunk 288 0x800000000000019d28679efa80000000000000010a9a912a800000000000003aed63da45 <|
  consChunk 288 0x8000000000000007b54e4a3a800000000000000c191104e58000000000000026640ad9a6 <|
  consChunk 288 0x800000000000000004efb1248000000000000000f3a9e95d8000000000000000d019c419 <|
  consChunk 288 0x80000000000000003e2a05cb80000000000000004d56a33d8000000000000000936a28d2 <|
  consChunk 288 0x8000000000000000035bd31f80000000000000010417c95580000000000000000c1fc69d <|
  consChunk 288 0x8000000000000000466946b980000000000000001d8e766280000000000000013f35be66 <|
  consChunk 288 0x800000000000000000af9a4580000000000000002eaf67af800000000000000057233e05 <|
  0x800000000000507886ac6e908000000000000cde0acae432800000000000000008398d4f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5742` pass. -/
theorem node5742_first : firstCheck 5742 node5742 = true := by
  cega

/-- The fields `13` to `24` of the node `5742` pass. -/
theorem node5742_second : fieldsCheck 13 12 5742 node5742 = true := by
  cega

/-- The stored value of the node `5743`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5743 : ℕ :=
  consChunk 288 0x800000000000000001a942e18000000000000000050a90c87fffffffffffffffef75a7eb <|
  consChunk 288 0x800000000000000000f989c87ffffffffffffffffe75e7ea7ffffffffffffffffe4e7ba8 <|
  consChunk 288 0x7fffffffffffffffff6f55d6800000000000000000be0eb37fffffffffffffffff2c656c <|
  consChunk 288 0x8000000000000000004e53767fffffffffffffffffb0ea05800000000000000000a129b6 <|
  consChunk 288 0x7fffffffffffffffffc08f7a7fffffffffffffffffcc5895800000000000000000514a15 <|
  consChunk 288 0x7fffffffffffffffffe795918000000000000000004471ed7ffffffffffffffffffcaa9a <|
  consChunk 288 0x7ffffffffffffffffff95b918000000000000000002c67d77fffffffffffffffffe2e7c4 <|
  consChunk 288 0x7fffffffffffffffffe438437ffffffffffffffffffd46db7fffffffffffffffffd46bd0 <|
  consChunk 288 0x8000000000006193a6b16b708000000000121203fda6eb477ffffffffffffffffffab580 <|
  consChunk 288 0x80000000000000bd4b4e847780000000000001d1284b6cb980000000000005b68d6ece87 <|
  consChunk 288 0x8000000000000199c861e3b08000000000000001205dd642800000000000003a8fc9ce2a <|
  consChunk 288 0x8000000000000007ae6ec885800000000000000c0e4aa91d800000000000002626f063b4 <|
  consChunk 288 0x800000000000000005001aa58000000000000000f856b3268000000000000000d1e6dd50 <|
  consChunk 288 0x80000000000000003f9761d780000000000000004d961ab18000000000000000973f60f7 <|
  consChunk 288 0x800000000000000005b7dd4480000000000000010207578580000000000000000e7f8956 <|
  consChunk 288 0x8000000000000000465c438280000000000000001e6210ae80000000000000013d5dea82 <|
  consChunk 288 0x800000000000000000abad2380000000000000002ead5753800000000000000056e3eaaa <|
  0x800000000000504ad92172318000000000000ccf137db5d98000000000000000082b6a8e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5743` pass. -/
theorem node5743_first : firstCheck 5743 node5743 = true := by
  cega

/-- The fields `13` to `24` of the node `5743` pass. -/
theorem node5743_second : fieldsCheck 13 12 5743 node5743 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
