/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0084
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `768` to `775` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `768` to `775`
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

* `node0768` to `node0775`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0768_first`, `_second` to `node0775_first`, `_second`: the two tests of a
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

/-- The stored value of the node `768`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0768 : ℕ :=
  consChunk 288 0x80000000000003ea936bb505800000000000192ccdc9af6a7ffffffffffff8fee5f56ba8 <|
  consChunk 288 0x80000000000001be9acd95807ffffffffffff80b008dc7ab7ffffffffffffed9d7e4b5f1 <|
  consChunk 288 0x7ffffffffffffc03e571915880000000000001ac7738adc87fffffffffffff7023153526 <|
  consChunk 288 0x800000000000018265cfb398800000000000000dacec67f9800000000000005b28e84f5f <|
  consChunk 288 0x8000000000000033513395ea7fffffffffffff51034258a18000000000000230cb273ec8 <|
  consChunk 288 0x7fffffffffffffd31306e56c800000000000000cb30c8335800000000000007ce5b33bab <|
  consChunk 288 0x8000000000000015d3faca7380000000000001a98134e7d57fffffffffffff4bfe56f8cc <|
  consChunk 288 0x7fffffffffffff3d494c67107fffffffffffff5060e9250c800000000000009bf213680f <|
  consChunk 288 0x8000000001aaa8a5a139471a800000000436aa53fd7be56e7fffffffffffffffd82ad59e <|
  consChunk 288 0x8000000000e151ac35ab81718000000000c593f53a12438080000000000980642c210240 <|
  consChunk 288 0x8000000000052e3256465d818000000000241eac8e3e24a3800000000025719ed8a5a2be <|
  consChunk 288 0x80000000000ff019718ad654800000000021fe6ee115357c8000000000527f11ed41ca65 <|
  consChunk 288 0x800000000002048c9d158cb680000000001820df19516c1880000000002783a98ee11dc1 <|
  consChunk 288 0x80000000001607b8ad4481eb80000000000d2831a4efc3bf80000000000910b137f704ce <|
  consChunk 288 0x800000000018d43b00fc315180000000000c472463a6991080000000000ee413c626bdbe <|
  consChunk 288 0x800000000009548d536a487c80000000001679448f6913b480000000000523820f3438d5 <|
  consChunk 288 0x80000000000001fccbae74678000000000048d562855da9480000000000760e630af70a9 <|
  0x800000000000d07e5fc5f623800000000000c726b569da948000000000000000fbce875f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `768` pass. -/
theorem node0768_first : firstCheck 768 node0768 = true := by
  cega

/-- The fields `13` to `24` of the node `768` pass. -/
theorem node0768_second : fieldsCheck 13 12 768 node0768 = true := by
  cega

/-- The stored value of the node `769`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0769 : ℕ :=
  consChunk 288 0x80000000000003fb96c4a27b80000000000019c166325c4b7ffffffffffff88cccfa2625 <|
  consChunk 288 0x80000000000001c631eee69c7ffffffffffff7e85ba6fc257ffffffffffffeb07e71ef12 <|
  consChunk 288 0x7ffffffffffffbf9440e954480000000000001bfb49256607fffffffffffff578a2eb569 <|
  consChunk 288 0x800000000000018afa9080447ffffffffffffffb2406768a800000000000005bcafdc37f <|
  consChunk 288 0x800000000000003a3f891d027fffffffffffff4c0ad7e8668000000000000232ec6377ce <|
  consChunk 288 0x7fffffffffffffc8853b437d800000000000001bbf7b1f08800000000000007b8cca0955 <|
  consChunk 288 0x80000000000000105a12c44880000000000001a7a65c07eb7fffffffffffff4afdcbd9f4 <|
  consChunk 288 0x7fffffffffffff2eccb45a677fffffffffffff4ff7bef51d800000000000009e53aa89bc <|
  consChunk 288 0x8000000001afd168c2a1ade680000000043af0e9ae7610a27ffffffffffffff9330f501f <|
  consChunk 288 0x8000000000e3e75afa1c06b68000000000c34878dcda527d8000000000098a9324fd4b4c <|
  consChunk 288 0x80000000000538f7d2e29c12800000000022a07b2da4438b800000000027dc895a42e0eb <|
  consChunk 288 0x80000000000ea6dfff3d0d96800000000023d5f3e10096198000000000520341b59a1c78 <|
  consChunk 288 0x8000000000020b850753a0478000000000178e40dd1237b38000000000289381fa6f2e56 <|
  consChunk 288 0x800000000014fdadd8cd0eb280000000000d0b8ca94e0e8d800000000009fd6d15ac09cb <|
  consChunk 288 0x80000000001808a332be78f580000000000c5c49d2b2d53e80000000000f95d066be00ca <|
  consChunk 288 0x8000000000097295b15726b880000000001723302f7e9e68800000000005635693cfe925 <|
  consChunk 288 0x800000000000020b24d5bec2800000000004e73b943260aa800000000007c2475a1c6a8c <|
  0x800000000000d1106b802ab8800000000000caa7cee4b023800000000000000100cce1c2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `769` pass. -/
theorem node0769_first : firstCheck 769 node0769 = true := by
  cega

/-- The fields `13` to `24` of the node `769` pass. -/
theorem node0769_second : fieldsCheck 13 12 769 node0769 = true := by
  cega

/-- The stored value of the node `770`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0770 : ℕ :=
  consChunk 288 0x800000000000040d4aa0820c8000000000001a5956cb0aff7ffffffffffff8168e0fc117 <|
  consChunk 288 0x80000000000001ce8c12421e7ffffffffffff7c5714c4c677ffffffffffffe85b571cbf9 <|
  consChunk 288 0x7ffffffffffffbeedbd72b7680000000000001d35de9dc867fffffffffffff3e4cbb20ef <|
  consChunk 288 0x80000000000001934d90774b7fffffffffffffe838208c10800000000000005d20044a85 <|
  consChunk 288 0x8000000000000040b38dda077fffffffffffff47022c447f8000000000000234cb20c13e <|
  consChunk 288 0x7fffffffffffffbe1d4f0220800000000000002b4e2d3c5b8000000000000079ed3678f1 <|
  consChunk 288 0x800000000000000af390c98880000000000001a53d9e48c37fffffffffffff4a12020157 <|
  consChunk 288 0x7fffffffffffff207d804e9d7fffffffffffff4fdb88e221800000000000009ffa725ac2 <|
  consChunk 288 0x8000000001b508cb20e9f29180000000043f473ca1c7d54c7ffffffffffffff2c2eee2bd <|
  consChunk 288 0x8000000000e66f73609f13088000000000c0f33ebc712909800000000009a14218baf51e <|
  consChunk 288 0x80000000000547cdc3b592718000000000212ab904e2b97d80000000002a604d81ef75a0 <|
  consChunk 288 0x80000000000d6c6ca7152aa7800000000025b1af68bd64f58000000000516dd8566a962a <|
  consChunk 288 0x80000000000212b3573c9973800000000016f41a00aab4848000000000299f2713f5b3ae <|
  consChunk 288 0x800000000013f43d7dc9ef6480000000000ce8f457c7c99280000000000af1136305d28f <|
  consChunk 288 0x8000000000172c310d962d1480000000000c717e0b3bbe6b80000000001055ac4f4bf6e8 <|
  consChunk 288 0x8000000000098df416dc46a6800000000017bff3972e3b75800000000005a85967801e18 <|
  consChunk 288 0x8000000000000219e40dcc5b800000000005467f91c27d4880000000000832bd3665f51b <|
  0x800000000000d1a28521b910800000000000ce3608b36cb6800000000000000105d97f29

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `770` pass. -/
theorem node0770_first : firstCheck 770 node0770 = true := by
  cega

/-- The fields `13` to `24` of the node `770` pass. -/
theorem node0770_second : fieldsCheck 13 12 770 node0770 = true := by
  cega

/-- The stored value of the node `771`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0771 : ℕ :=
  consChunk 288 0x800000000000041fbd51b8e68000000000001af4b3ac6da27ffffffffffff79c027fccfe <|
  consChunk 288 0x80000000000001d7b8eb8ba87ffffffffffff7a23d814a427ffffffffffffe596ee6fa23 <|
  consChunk 288 0x7ffffffffffffbe4a7b0bfc280000000000001e7757531aa7fffffffffffff24679fdaa0 <|
  consChunk 288 0x800000000000019b5c8da7637fffffffffffffd4eb800eef800000000000005f346023d6 <|
  consChunk 288 0x8000000000000046a37011da7fffffffffffff41e9e9a55680000000000002366ea9dcd9 <|
  consChunk 288 0x7fffffffffffffb3e2903d36800000000000003b5d0a4940800000000000007806c7deb5 <|
  consChunk 288 0x8000000000000005a708939c80000000000001a24d56b0607fffffffffffff493bddd600 <|
  consChunk 288 0x7fffffffffffff1266690a747fffffffffffff5008f20c8f80000000000000a0df0559de <|
  consChunk 288 0x8000000001ba4fdff3dd7610800000000443ab3cd7f6aa687fffffffffffffec8c8fe2ff <|
  consChunk 288 0x8000000000e8e9f4a90a4ab98000000000be93bfb4e18878800000000009c4a728499e8f <|
  consChunk 288 0x8000000000055acc1388be2d80000000001fbe4ce6c732b380000000002cfc6f9e098c11 <|
  consChunk 288 0x80000000000c41f3ed0a44df8000000000278ff28bc803c7800000000050bf3e1ca8533f <|
  consChunk 288 0x8000000000021a13af1312e780000000001653bdcc1ee27a80000000002aa5bbe3722362 <|
  consChunk 288 0x800000000012ec6bf2947d5980000000000cc08afed2119380000000000bea0899c493d7 <|
  consChunk 288 0x800000000016409d2d4135f380000000000c86be44ac5e9c80000000001122f7397bd9e0 <|
  consChunk 288 0x800000000009a73c9adbd6418000000000184dec34b8481a800000000005f23c46cd1427 <|
  consChunk 288 0x80000000000002290bb2748f800000000005aa671f77b592800000000008b13be33f80c6 <|
  0x800000000000d234a57ba27b800000000000d1d181b80f5980000000000000010af36c1d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `771` pass. -/
theorem node0771_first : firstCheck 771 node0771 = true := by
  cega

/-- The fields `13` to `24` of the node `771` pass. -/
theorem node0771_second : fieldsCheck 13 12 771 node0771 = true := by
  cega

/-- The stored value of the node `772`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0772 : ℕ :=
  consChunk 288 0x8000000000000432fd6e56ac8000000000001b9390c9572b7ffffffffffff71d02e1c841 <|
  consChunk 288 0x80000000000001e1c8837c227ffffffffffff77ebc62aa487ffffffffffffe2b9ccfdc62 <|
  consChunk 288 0x7ffffffffffffbdaa2346da680000000000001fbfd4ab6da7fffffffffffff09d8129f4f <|
  consChunk 288 0x80000000000001a325550b247fffffffffffffc140c68fab80000000000000621476799b <|
  consChunk 288 0x800000000000004c058546d57fffffffffffff3cc2bcfae48000000000000237dec9d9a1 <|
  consChunk 288 0x7fffffffffffffa9dc60fc71800000000000004be99d22088000000000000075d9a12b3c <|
  consChunk 288 0x80000000000000007b06d0f7800000000000019edca30b877fffffffffffff487c404bf4 <|
  consChunk 288 0x7fffffffffffff049219d3b97fffffffffffff507c0f06b280000000000000a0fa849e0c <|
  consChunk 288 0x8000000001bfa7787e753fdf8000000004481b34eef17ea37fffffffffffffe6945cee71 <|
  consChunk 288 0x8000000000eb56ba543919f28000000000bc29a16a5956f9800000000009f4efddcd6b6d <|
  consChunk 288 0x8000000000057209c45ed44880000000001e5c2ef2c32e7380000000002fb070fce7b74c <|
  consChunk 288 0x80000000000b28a69cb75da58000000000296f0c6cdaedda80000000004ff7db727b40d4 <|
  consChunk 288 0x80000000000221a1ba452fa1800000000015ae8aaee3080880000000002ba65db035af26 <|
  consChunk 288 0x800000000011e741e1152a0b80000000000c927e7dbea22680000000000ce6a88e2ea8f7 <|
  consChunk 288 0x80000000001547c2b673fc4f80000000000c9c06ddca47ef800000000011fcded75cf776 <|
  consChunk 288 0x800000000009bf12cabaa509800000000018cb901082a96680000000000640a263d49880 <|
  consChunk 288 0x80000000000002389e258635800000000006122f860ae84e8000000000093c8ebd048228 <|
  0x800000000000d2c6c5c7a31e800000000000d57a5f05e85d8000000000000001101a4e08

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `772` pass. -/
theorem node0772_first : firstCheck 772 node0772 = true := by
  cega

/-- The fields `13` to `24` of the node `772` pass. -/
theorem node0772_second : fieldsCheck 13 12 772 node0772 = true := by
  cega

/-- The stored value of the node `773`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0773 : ℕ :=
  consChunk 288 0x80000000000004471855369d8000000000001c36007feb3b7ffffffffffff6996896725f <|
  consChunk 288 0x80000000000001ecca14e20d7ffffffffffff75aeb5e7a957ffffffffffffdfc326ffd98 <|
  consChunk 288 0x7ffffffffffffbd0c69e0b098000000000000210f700d4487ffffffffffffeee9c9e0af5 <|
  consChunk 288 0x80000000000001aaa55639617fffffffffffffad3b9e8cf08000000000000065cbd3f023 <|
  consChunk 288 0x8000000000000050d0d01ef67fffffffffffff378d514e828000000000000239233e875b <|
  consChunk 288 0x7fffffffffffffa0128ce267800000000000005cf0cd89838000000000000073667814ba <|
  consChunk 288 0x7ffffffffffffffb75d5ea8e800000000000019af311fbdf7fffffffffffff47d4030f72 <|
  consChunk 288 0x7ffffffffffffef70b38edeb7fffffffffffff51302a2ad280000000000000a046d33475 <|
  consChunk 288 0x8000000001c50ff362f65e3e80000000044c9618926e9cec7fffffffffffffe0de802021 <|
  consChunk 288 0x8000000000edb55c81d74ddb8000000000b9b4d118ca277b80000000000a3244748d5955 <|
  consChunk 288 0x8000000000058d9b2656b48980000000001d056ebe8b76248000000000327bdcf0ff7225 <|
  consChunk 288 0x80000000000a21b140b5762c80000000002b4d547b32226380000000004f180c59f2085d <|
  consChunk 288 0x8000000000022958b4a380a380000000001505e54e499d0780000000002ca0221eeb5401 <|
  consChunk 288 0x800000000010e5cb7f6d980980000000000c5f097eb5a55280000000000de54c4f0cdb6e <|
  consChunk 288 0x800000000014439aa5ccfcd880000000000cb15381905375800000000012e26d7047ca4f <|
  consChunk 288 0x800000000009d6287dacf6e8800000000019377326a11e24800000000006932101bd0ec1 <|
  consChunk 288 0x80000000000002489dce78918000000000067d104e1ad72c800000000009d35a3273ed9f <|
  0x800000000000d358df171b3c800000000000d930c100a53c8000000000000001154dc988

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `773` pass. -/
theorem node0773_first : firstCheck 773 node0773 = true := by
  cega

/-- The fields `13` to `24` of the node `773` pass. -/
theorem node0773_second : fieldsCheck 13 12 773 node0773 = true := by
  cega

/-- The stored value of the node `774`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0774 : ℕ :=
  consChunk 288 0x800000000000045c18fd71de8000000000001cdc126e14287ffffffffffff6110ef9b8e6 <|
  consChunk 288 0x80000000000001f8cb22c5f07ffffffffffff736ca2fc3137ffffffffffffdcb255b356f <|
  consChunk 288 0x7ffffffffffffbc7118ba85b8000000000000226636293017ffffffffffffed2b5f5265d <|
  consChunk 288 0x80000000000001b1d94e19687fffffffffffff98e1470873800000000000006a647cdf97 <|
  consChunk 288 0x8000000000000054fd6ebc257fffffffffffff324a4bfce7800000000000023a4347ae10 <|
  consChunk 288 0x7fffffffffffff968d8b254c800000000000006e6ea7dcd78000000000000070aec857be <|
  consChunk 288 0x7ffffffffffffff69d4c2f9980000000000001969860c5fc7fffffffffffff4743f5b42b <|
  consChunk 288 0x7ffffffffffffee9dc6b0e697fffffffffffff521f9bcd45800000000000009ebec871e0 <|
  consChunk 288 0x8000000001ca8923ee7c053a8000000004511bac8d9ce7f47fffffffffffffdb6ef78dbc <|
  consChunk 288 0x8000000000f0051e9fe898788000000000b7358ed83d453d80000000000a7cccf03ff810 <|
  consChunk 288 0x800000000005ad905349b44980000000001bbb344070f5978000000000355e51f9d0967f <|
  consChunk 288 0x8000000000092e397760036f80000000002d29314b07dd7680000000004e201afa939f2a <|
  consChunk 288 0x80000000000231336ee87b758000000000145b360f36d8f480000000002d9216779c8a23 <|
  consChunk 288 0x80000000000fe916a0b8547680000000000c267415c5d58080000000000ee44f2d2336e8 <|
  consChunk 288 0x80000000001336382b76c23e80000000000cc69f6515da8f800000000013d2891777dc20 <|
  consChunk 288 0x800000000009ed3bfe862078800000000019904c099d6328800000000006e940471962af <|
  consChunk 288 0x80000000000002590d1a1af6800000000006ea3d58b0fadc80000000000a741e3725b9a1 <|
  0x800000000000d3eae9aec68d800000000000dcf4b8b115c180000000000000011ac0bd5f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `774` pass. -/
theorem node0774_first : firstCheck 774 node0774 = true := by
  cega

/-- The fields `13` to `24` of the node `774` pass. -/
theorem node0774_second : fieldsCheck 13 12 774 node0774 = true := by
  cega

/-- The stored value of the node `775`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0775 : ℕ :=
  consChunk 288 0x8000000000000472075649cf8000000000001d85d2cb99db7ffffffffffff583d404e56e <|
  consChunk 288 0x8000000000000205d6fcf1e87ffffffffffff7125b6417ee7ffffffffffffd986e068a3e <|
  consChunk 288 0x7ffffffffffffbbd8160a791800000000000023c424a64a57ffffffffffffeb62766d263 <|
  consChunk 288 0x80000000000001b8bd1d41ba7fffffffffffff8438de28e8800000000000006fe68dfb49 <|
  consChunk 288 0x800000000000005884da71537fffffffffffff2cfa4a7498800000000000023b456d6858 <|
  consChunk 288 0x7fffffffffffff8d569b93e180000000000000805e3fff15800000000000006db4f0110d <|
  consChunk 288 0x7ffffffffffffff1f6ace75d8000000000000191d4584f4d7fffffffffffff46ccdc6087 <|
  consChunk 288 0x7ffffffffffffedd104dad597fffffffffffff5343b7b7a4800000000000009c5e504cdf <|
  consChunk 288 0x8000000001d012570b789a9c800000000455ac7fd7a483017fffffffffffffd6499c01b7 <|
  consChunk 288 0x8000000000f244f06b6862be8000000000b4ac673f7cfa8380000000000ad4b6911d6ee1 <|
  consChunk 288 0x800000000005d1f4509cb25380000000001a7ebb8836a108800000000038578493508202 <|
  consChunk 288 0x8000000000084f59a66ef85c80000000002f011a85d7cd5680000000004d10427e6fc2aa <|
  consChunk 288 0x800000000002392c4f683d05800000000013afe92f3e493480000000002e7b4086517197 <|
  consChunk 288 0x80000000000ef22fc7af921d80000000000be9139d38cf3d80000000000fe21230fa3763 <|
  consChunk 288 0x80000000001221c61247f3be80000000000cdbe5904d2dcc800000000014cbf3fdad34f0 <|
  consChunk 288 0x80000000000a05157ef16d26800000000019d4f7903932ea800000000007427c34626c29 <|
  consChunk 288 0x8000000000000269ee7a43b880000000000758e93b8f348c80000000000b1d396e410881 <|
  0x800000000000d47cdc8e1421800000000000e0c63f9f1c3d8000000000000001204c6124

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `775` pass. -/
theorem node0775_first : firstCheck 775 node0775 = true := by
  cega

/-- The fields `13` to `24` of the node `775` pass. -/
theorem node0775_second : fieldsCheck 13 12 775 node0775 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
