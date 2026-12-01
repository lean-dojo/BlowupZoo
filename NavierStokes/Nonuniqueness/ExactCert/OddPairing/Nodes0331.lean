/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0319
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2648` to `2655` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2648` to `2655`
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

* `node2648` to `node2655`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2648_first`, `_second` to `node2655_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2648`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2648 : ℕ :=
  consChunk 288 0x7fffffffffffffd37198a5c37ffffffffffffface54e35b8800000000000001ba013418b <|
  consChunk 288 0x7fffffffffffffe7839185448000000000000019986ccc088000000000000025ea1a90a0 <|
  consChunk 288 0x800000000000000ea4d6398a7ffffffffffffff77b55205e800000000000000ec495e1eb <|
  consChunk 288 0x7ffffffffffffffc2498bb778000000000000008d86da2137ffffffffffffff67c624021 <|
  consChunk 288 0x80000000000000061dddf92d80000000000000042fa8864b7ffffffffffffffaf2c40575 <|
  consChunk 288 0x80000000000000017bea802b7ffffffffffffffbbc69194a7fffffffffffffff59fefc7e <|
  consChunk 288 0x8000000000000000ee4477367ffffffffffffffc5d43c7d5800000000000000302f8e70a <|
  consChunk 288 0x8000000000000002a489f79d80000000000000006fc787618000000000000002f81afe40 <|
  consChunk 288 0x800000000091945006496a568000000000dc436825254e9e7ffffffffffffffffa6be2b6 <|
  consChunk 288 0x80000000000df1070d1a3bf880000000001c2589f8f3540e8000000000281df91db51876 <|
  consChunk 288 0x8000000000017816d50a46cc800000000004bbd8a2087bcb80000000000b75b2cc7cc1cf <|
  consChunk 288 0x80000000000179db4f7ee5ad800000000001f2e42f2c65a48000000000041f5a393a3dd2 <|
  consChunk 288 0x8000000000005a9fe1d37fe9800000000000981acf9de5508000000000004a30594248fd <|
  consChunk 288 0x80000000000062ece20e9e2880000000000002aaf32e2123800000000000aebb19af9e3d <|
  consChunk 288 0x8000000000003d120170f1fb8000000000002fc3f3a9ef768000000000000f7a53a546d5 <|
  consChunk 288 0x800000000000011188e6bf5f80000000000031c64687308d80000000000003ea2292ce3b <|
  consChunk 288 0x8000000000000001184ce5ae8000000000000026aba08be380000000000021539aac477e <|
  0x800000000000b13ed39ea35380000000000039a594ab153280000000000000002535b443

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2648` pass. -/
theorem node2648_first : firstCheck 2648 node2648 = true := by
  cega

/-- The fields `13` to `24` of the node `2648` pass. -/
theorem node2648_second : fieldsCheck 13 12 2648 node2648 = true := by
  cega

/-- The stored value of the node `2649`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2649 : ℕ :=
  consChunk 288 0x7fffffffffffffd2dd003de27fffffffffffffabc949cbe3800000000000001bff114c95 <|
  consChunk 288 0x7fffffffffffffe72f9c0cef8000000000000019edd48a9c80000000000000266ba23866 <|
  consChunk 288 0x800000000000000ed6ebca8e7ffffffffffffff75cc45562800000000000000ef55504f3 <|
  consChunk 288 0x7ffffffffffffffc16c2a5ed8000000000000008f6c3d5447ffffffffffffff65c8a165e <|
  consChunk 288 0x800000000000000633509ecf80000000000000043dc4e3827ffffffffffffffae271beed <|
  consChunk 288 0x8000000000000001807469b67ffffffffffffffbae1ebc247fffffffffffffff5826f325 <|
  consChunk 288 0x8000000000000000f1856cb37ffffffffffffffc50524d5080000000000000030cf23098 <|
  consChunk 288 0x8000000000000002adbafcb680000000000000007131a30d800000000000000301d73d5a <|
  consChunk 288 0x8000000000936f3a0823a5758000000000ddd5b3cf90456d7ffffffffffffffffa9bcc7a <|
  consChunk 288 0x80000000000e1ef2d2f50a1e80000000001c8275c9f8d0c0800000000028a13aa4c083ea <|
  consChunk 288 0x8000000000017d043f2a7581800000000004cb7d725e9a9680000000000b9bb1826aca92 <|
  consChunk 288 0x8000000000017ec77b239214800000000001f95e9c602cb68000000000042d0bcae6abd6 <|
  consChunk 288 0x8000000000005bc7a573b8bd8000000000009a184d3556b38000000000004b30f8417aa1 <|
  consChunk 288 0x800000000000643450da6b7a80000000000002b3aae2bab5800000000000b108ecfc3ddb <|
  consChunk 288 0x8000000000003de2e9aa9e68800000000000305eeb58f9f58000000000000fb1153fc1d0 <|
  consChunk 288 0x8000000000000114bcedecfa800000000000326ad3e5520d80000000000003f6d2fe23d9 <|
  consChunk 288 0x80000000000000011c99051480000000000000279f7262fc80000000000021c29497047f <|
  0x800000000000b1a36196a4fb80000000000039e538feb2ac800000000000000025568f7c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2649` pass. -/
theorem node2649_first : firstCheck 2649 node2649 = true := by
  cega

/-- The fields `13` to `24` of the node `2649` pass. -/
theorem node2649_second : fieldsCheck 13 12 2649 node2649 = true := by
  cega

/-- The stored value of the node `2650`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2650 : ℕ :=
  consChunk 288 0x7fffffffffffffd2462259897fffffffffffffaaa9215a3d800000000000001c5fa9b03a <|
  consChunk 288 0x7fffffffffffffe6da37b994800000000000001a44a6b4a08000000000000026ef3b6995 <|
  consChunk 288 0x800000000000000f09ef88f07ffffffffffffff73dab0a42800000000000000f26f82e37 <|
  consChunk 288 0x7ffffffffffffffc089b4aa0800000000000000915b273a27ffffffffffffff63c0d638c <|
  consChunk 288 0x80000000000000064932d39180000000000000044c0d8d6e7ffffffffffffffad1c38803 <|
  consChunk 288 0x8000000000000001852607827ffffffffffffffb9f923fd47fffffffffffffff565bc264 <|
  consChunk 288 0x8000000000000000f4c2b2e17ffffffffffffffc43197c7a800000000000000317097e6d <|
  consChunk 288 0x8000000000000002b711f57780000000000000007291398e80000000000000030bbf2420 <|
  consChunk 288 0x8000000000955181572378998000000000df6bf80e9d47c07ffffffffffffffffada6812 <|
  consChunk 288 0x80000000000e4dd23990fb9080000000001ce11e01add23d80000000002926def8a77d80 <|
  consChunk 288 0x800000000001820ae1059bb2800000000004db847a58f75a80000000000bc27d0cbbb88d <|
  consChunk 288 0x80000000000183d558a482c7800000000002000768c0db908000000000043b130b5a2073 <|
  consChunk 288 0x8000000000005cf2b74bf4be8000000000009c2626cb8e688000000000004c39c9181c3f <|
  consChunk 288 0x80000000000065837f652f5180000000000002bc011abfac800000000000b367091b0f65 <|
  consChunk 288 0x8000000000003eba0b18cca980000000000030fb958e61c78000000000000feaa1d4b566 <|
  consChunk 288 0x8000000000000117b27c538e800000000000331334ced0df80000000000004032ad20d83 <|
  consChunk 288 0x800000000000000120f6b51b80000000000000288f86763b80000000000022339fab2a8c <|
  0x800000000000b2083a6b5a1e8000000000003a2530d54ebe800000000000000025778f30

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2650` pass. -/
theorem node2650_first : firstCheck 2650 node2650 = true := by
  cega

/-- The fields `13` to `24` of the node `2650` pass. -/
theorem node2650_second : fieldsCheck 13 12 2650 node2650 = true := by
  cega

/-- The stored value of the node `2651`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2651 : ℕ :=
  consChunk 288 0x7fffffffffffffd1ad2f0ce07fffffffffffffa984ff7730800000000000001cc1acd0f5 <|
  consChunk 288 0x7fffffffffffffe6838b99c6800000000000001a9cb9a5ff800000000000002774bb2408 <|
  consChunk 288 0x800000000000000f3dc002417ffffffffffffff71e14e46f800000000000000f595b63f0 <|
  consChunk 288 0x7ffffffffffffffbfa31bd0c800000000000000935216e427ffffffffffffff61b0a2455 <|
  consChunk 288 0x80000000000000065f7319b180000000000000045a83f14c7ffffffffffffffac0ce72e3 <|
  consChunk 288 0x800000000000000189f17db87ffffffffffffffb90cd27407fffffffffffffff5494fbed <|
  consChunk 288 0x8000000000000000f803ded77ffffffffffffffc35a55aa68000000000000003213fde7a <|
  consChunk 288 0x8000000000000002c08c0112800000000000000073ede300800000000000000315cc3c03 <|
  consChunk 288 0x8000000000973a82d1636a6e8000000000e105f6629618167ffffffffffffffffb219a8e <|
  consChunk 288 0x80000000000e7d785d88e5e380000000001d413eb4d105ad800000000029ae8c7d04b4fd <|
  consChunk 288 0x8000000000018726c2588b6f800000000004ebd75a33df3180000000000be9eed7c3e4c3 <|
  consChunk 288 0x80000000000188fc936df1e480000000000206d2af26231d800000000004495c7ab492f9 <|
  consChunk 288 0x8000000000005e2145ae56a48000000000009e3fc9cc4a348000000000004d488a56c92e <|
  consChunk 288 0x80000000000066d8bb5078d980000000000002c432ecbaaf800000000000b5d15618e220 <|
  consChunk 288 0x8000000000003f95c08f1ae6800000000000319a0d12aaa580000000000010260a418b43 <|
  consChunk 288 0x800000000000011a8cbda98b80000000000033be9946e366800000000000040f68cfe29f <|
  consChunk 288 0x8000000000000001256643148000000000000029816c49e580000000000022a66c319091 <|
  0x800000000000b26d52429d308000000000003a6573a5aedc80000000000000002598b99a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2651` pass. -/
theorem node2651_first : firstCheck 2651 node2651 = true := by
  cega

/-- The fields `13` to `24` of the node `2651` pass. -/
theorem node2651_second : fieldsCheck 13 12 2651 node2651 = true := by
  cega

/-- The stored value of the node `2652`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2652 : ℕ :=
  consChunk 288 0x7fffffffffffffd112636b377fffffffffffffa85d1c1fac800000000000001d24ded4c6 <|
  consChunk 288 0x7fffffffffffffe62bc92bab800000000000001af5d8b9498000000000000027fbea8b7e <|
  consChunk 288 0x800000000000000f723304597ffffffffffffff6fe10c848800000000000000f8c51599c <|
  consChunk 288 0x7ffffffffffffffbeb98e873800000000000000954f268db7ffffffffffffff5f9a60ebf <|
  consChunk 288 0x800000000000000675fb600d80000000000000046929c2bf7ffffffffffffffaafacf1d1 <|
  consChunk 288 0x80000000000000018ec574867ffffffffffffffb81db70217fffffffffffffff52c81749 <|
  consChunk 288 0x8000000000000000fb52682b7ffffffffffffffc28050ac680000000000000032b969bd6 <|
  consChunk 288 0x8000000000000002ca2582a5800000000000000075511aef80000000000000031ff65e95 <|
  consChunk 288 0x800000000099296b10a5e0108000000000e2a3559f7f2f9b7ffffffffffffffffb69b61d <|
  consChunk 288 0x80000000000eadaba0b016d780000000001da280c611937080000000002a37cfc7ca9f33 <|
  consChunk 288 0x8000000000018c52c74a21d3800000000004fc596a7978e380000000000c11d58d1eb992 <|
  consChunk 288 0x8000000000018e3287973ebc8000000000020db1375bd63180000000000457cf332bd9bd <|
  consChunk 288 0x8000000000005f5388cf5605800000000000a05f5a775e748000000000004e5a5d755616 <|
  consChunk 288 0x8000000000006831d883154680000000000002cc8d8d48fa800000000000b8429b4a50b9 <|
  consChunk 288 0x8000000000004073f1a6fd14800000000000323a728dab4580000000000010621afd4929 <|
  consChunk 288 0x800000000000011d77b3e580800000000000346bf67509ef800000000000041bdbc80d06 <|
  consChunk 288 0x800000000000000129e7fdcd800000000000002a7be64aa1800000000000231a94b8c1d6 <|
  0x800000000000b2d2a7c509518000000000003aa6007c888b800000000000000025ba1006

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2652` pass. -/
theorem node2652_first : firstCheck 2652 node2652 = true := by
  cega

/-- The fields `13` to `24` of the node `2652` pass. -/
theorem node2652_second : fieldsCheck 13 12 2652 node2652 = true := by
  cega

/-- The stored value of the node `2653`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2653 : ℕ :=
  consChunk 288 0x7fffffffffffffd075fb15837fffffffffffffa731ade49e800000000000001d89056118 <|
  consChunk 288 0x7fffffffffffffe5d320dd88800000000000001b4fd05ce980000000000000288493fd92 <|
  consChunk 288 0x800000000000000fa71f32e27ffffffffffffff6ddad479b800000000000000fbfad9922 <|
  consChunk 288 0x7ffffffffffffffbdce350d18000000000000009750791247ffffffffffffff5d80629d4 <|
  consChunk 288 0x80000000000000068cb5ff6180000000000000047800bf497ffffffffffffffa9e7906b4 <|
  consChunk 288 0x80000000000000019390d9a37ffffffffffffffb72c8dd127fffffffffffffff50eab765 <|
  consChunk 288 0x8000000000000000feb7a72b7ffffffffffffffc1a4763d18000000000000003360f0d10 <|
  consChunk 288 0x8000000000000002d3db01ea800000000000000076c4386c80000000000000032a358a65 <|
  consChunk 288 0x80000000009b1d67f782aabc8000000000e443b6cf4240747ffffffffffffffffbab25b1 <|
  consChunk 288 0x80000000000ede326bd1771980000000001e048d67056c0980000000002ac23581837409 <|
  consChunk 288 0x8000000000019189d5a2aec38000000000050cee03ac623c80000000000c39ffff09181d <|
  consChunk 288 0x800000000001936c95235d2a8000000000021493c7c0b25d80000000000466525ede7900 <|
  consChunk 288 0x8000000000006089b8ff7b23800000000000a27ef9d6ca448000000000004f6c66bb5524 <|
  consChunk 288 0x800000000000698cab2b0e0780000000000002d55d96f843800000000000bab5a349e9dc <|
  consChunk 288 0x800000000000415287ac937880000000000032dce6a36ed0800000000000109d9e59ea4e <|
  consChunk 288 0x80000000000001209e9ce2b0800000000000351a4132c3b08000000000000428d1942281 <|
  consChunk 288 0x80000000000000012e7c359d800000000000002b856987d5800000000000238fb4bde12c <|
  0x800000000000b338426b847f8000000000003ae6df63ca0a800000000000000025db8e02

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2653` pass. -/
theorem node2653_first : firstCheck 2653 node2653 = true := by
  cega

/-- The fields `13` to `24` of the node `2653` pass. -/
theorem node2653_second : fieldsCheck 13 12 2653 node2653 = true := by
  cega

/-- The stored value of the node `2654`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2654 : ℕ :=
  consChunk 288 0x7fffffffffffffcfd821e5e37fffffffffffffa602db2c56800000000000001dedf534cb <|
  consChunk 288 0x7fffffffffffffe579b6a03b800000000000001baa7a167d80000000000000290e901389 <|
  consChunk 288 0x800000000000000fdc6590027ffffffffffffff6bcf514e3800000000000000ff34ea017 <|
  consChunk 288 0x7ffffffffffffffbce1edb9d8000000000000009954a70117ffffffffffffff5b6466ea9 <|
  consChunk 288 0x8000000000000006a392b20d8000000000000004870a6f307ffffffffffffffa8d46779f <|
  consChunk 288 0x800000000000000198469f2f7ffffffffffffffb639e431b7fffffffffffffff4ef4ee30 <|
  consChunk 288 0x8000000000000001023ad3607ffffffffffffffc0c778ba9800000000000000340aa5f90 <|
  consChunk 288 0x8000000000000002ddaa07428000000000000000784e675280000000000000033483b60b <|
  consChunk 288 0x80000000009d15dab77a904d8000000000e5e6cba9fa606e7ffffffffffffffffbe018fd <|
  consChunk 288 0x80000000000f0ee02457871b80000000001e6721d66f075280000000002b4d64a7da68b7 <|
  consChunk 288 0x80000000000196c7fe8218fa8000000000051d7ee2aaee2480000000000c624839549ebb <|
  consChunk 288 0x80000000000198a27dc7af4d8000000000021b6e87b0fa4980000000000474d2c3627dd0 <|
  consChunk 288 0x80000000000061c404c0297f800000000000a49a134e5ba8800000000000507c7002428d <|
  consChunk 288 0x8000000000006ae783cb12c480000000000002dedeaab9e5800000000000bd2664f737b5 <|
  consChunk 288 0x800000000000422fe494700d800000000000338183fa497e80000000000010d7a13dd89a <|
  consChunk 288 0x800000000000012422ba4ff880000000000035c8a9a27ef5800000000000043686665fd9 <|
  consChunk 288 0x800000000000000133233c69800000000000002ca2e49eba80000000000024057f71b348 <|
  0x800000000000b39e3311d3408000000000003b281a7f6e30800000000000000025fd2dbc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2654` pass. -/
theorem node2654_first : firstCheck 2654 node2654 = true := by
  cega

/-- The fields `13` to `24` of the node `2654` pass. -/
theorem node2654_second : fieldsCheck 13 12 2654 node2654 = true := by
  cega

/-- The stored value of the node `2655`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2655 : ℕ :=
  consChunk 288 0x7fffffffffffffcf38e8da837fffffffffffffa4d0aec14a800000000000001e539ca4b4 <|
  consChunk 288 0x7fffffffffffffe51f990b80800000000000001c05c5d3dc800000000000002999cfb79f <|
  consChunk 288 0x800000000000001011f8e2617ffffffffffffff69bec41f080000000000000102725baf4 <|
  consChunk 288 0x7ffffffffffffffbbf518c638000000000000009b5b137687ffffffffffffff59473476e <|
  consChunk 288 0x8000000000000006ba8a704680000000000000049647f1a57ffffffffffffffa7c1e4ca1 <|
  consChunk 288 0x80000000000000019ce0a6237ffffffffffffffb545f71c67fffffffffffffff4ce2ffa9 <|
  consChunk 288 0x800000000000000105df72937ffffffffffffffbfe9a54a780000000000000034b696b81 <|
  consChunk 288 0x8000000000000002e791c2d2800000000000000079f3143680000000000000033ede3b58 <|
  consChunk 288 0x80000000009f127f6c0af8f38000000000e78c69c526fee07ffffffffffffffffc05d32e <|
  consChunk 288 0x80000000000f3f9f83fe9b6080000000001eca1f105eda4480000000002bd9337dba8180 <|
  consChunk 288 0x8000000000019c0b6b91ca1b8000000000052e0144d582fe80000000000c8a9c4e8fffa9 <|
  consChunk 288 0x8000000000019dd04870e9db800000000002223bb506cba080000000000483472ccfbe91 <|
  consChunk 288 0x800000000000630288ef4dcf800000000000a6ae687b868d80000000000051896a896c9d <|
  consChunk 288 0x8000000000006c419260889380000000000002e92eca4b16800000000000bf92f0547618 <|
  consChunk 288 0x800000000000430b41e227aa80000000000034285a9079f9800000000000110faafb284b <|
  consChunk 288 0x8000000000000128145680a08000000000003676caf7b348800000000000044517e9ead9 <|
  consChunk 288 0x800000000000000137dd65a3800000000000002dd6f67bde800000000000247bd1c730e7 <|
  0x800000000000b40484b6a8028000000000003b69b9bd4aad8000000000000000261eeade

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2655` pass. -/
theorem node2655_first : firstCheck 2655 node2655 = true := by
  cega

/-- The fields `13` to `24` of the node `2655` pass. -/
theorem node2655_second : fieldsCheck 13 12 2655 node2655 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
