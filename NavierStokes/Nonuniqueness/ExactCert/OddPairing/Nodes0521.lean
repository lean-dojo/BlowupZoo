/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0509
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4168` to `4175` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4168` to `4175`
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

* `node4168` to `node4175`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4168_first`, `_second` to `node4175_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4168`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4168 : ℕ :=
  consChunk 288 0x7ffffffffffffc84ea3454447ffffffffffffc1d8343112680000000000003d81ff0a1c6 <|
  consChunk 288 0x7ffffffffffffe309b8bd2528000000000000239eaa6505980000000000002c1a1972389 <|
  consChunk 288 0x800000000000010ee32718127fffffffffffff8d1d10df0e800000000000015ad76bddab <|
  consChunk 288 0x7fffffffffffffb4edbea795800000000000008b08e60bf77fffffffffffff3935eb249b <|
  consChunk 288 0x800000000000005d5d732ac6800000000000004cef4b79e67fffffffffffff9af158e411 <|
  consChunk 288 0x800000000000001bc13344897fffffffffffffa3365d89b07fffffffffffffe856ac56e6 <|
  consChunk 288 0x8000000000000014c65ab77e7fffffffffffffc6478c7d59800000000000004556010b63 <|
  consChunk 288 0x8000000000000032c4db2fda800000000000000bfb7771f5800000000000004332cf1ed4 <|
  consChunk 288 0x8000000582389c46e8a0de958000000555e684efd7c933c07ffffffffffffff8a5617054 <|
  consChunk 288 0x80000001f77264cb4173c6ae80000002e9ba67d2642bc22c8000000483246b030d611b4a <|
  consChunk 288 0x8000000016bb674f775b587e80000000cb4f5307e75ba78b800000015a3b2255c3aa55cb <|
  consChunk 288 0x8000000025592ace092b4fd3800000004a24812607738b1080000000828c585d810d90d1 <|
  consChunk 288 0x8000000007ff89bc86eb1b238000000014477796169a5c74800000000b9c2546a9822f5b <|
  consChunk 288 0x800000000e03f7d4ae890b3b8000000001036da6933925048000000010504c6138d02f85 <|
  consChunk 288 0x80000000060820e3bae969008000000007befe41c1ed0bfc800000000254ad2f42ddd510 <|
  consChunk 288 0x8000000000b6fa54d8d1ab4680000000078b94ffe03b0e3380000000011f12174e533186 <|
  consChunk 288 0x8000000000000000142579ac80000000006c8b57dd4f1e9c80000000046a336ca1b96efa <|
  0x800000000005d4042c3c27ff800000000005d386489614488000000000000000018f0db5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4168` pass. -/
theorem node4168_first : firstCheck 4168 node4168 = true := by
  cega

/-- The fields `13` to `24` of the node `4168` pass. -/
theorem node4168_second : fieldsCheck 13 12 4168 node4168 = true := by
  cega

/-- The stored value of the node `4169`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4169 : ℕ :=
  consChunk 288 0x7ffffffffffffc83af3834147ffffffffffffc1b842a4f7180000000000003da6e49831b <|
  consChunk 288 0x7ffffffffffffe314be3d2ea8000000000000239a948649880000000000002c2001b993b <|
  consChunk 288 0x800000000000010de8b4272a7fffffffffffff8d75a106278000000000000159f00426b9 <|
  consChunk 288 0x7fffffffffffffb54df8b65f800000000000008a700304707fffffffffffff3a14788eb5 <|
  consChunk 288 0x800000000000005d355cac24800000000000004d4239a2bb7fffffffffffff9b4c26c647 <|
  consChunk 288 0x800000000000001bb5b7be2d7fffffffffffffa32ea967377fffffffffffffe82ccbb37e <|
  consChunk 288 0x8000000000000014a70cd2997fffffffffffffc63bde032980000000000000454c7af0a7 <|
  consChunk 288 0x8000000000000032a5bc8f03800000000000000bcebca5a1800000000000004328a33fcb <|
  consChunk 288 0x800000058b7ba2770d1ecbb7800000055f6d9adb19706bd67ffffffffffffff8cf086584 <|
  consChunk 288 0x80000001f93f0428012afc5a80000002ed46b7eb1ea9906c8000000489d913095dd60bab <|
  consChunk 288 0x8000000016bd7fc1ebf9cecc80000000cb7e351eeeb89eed800000015b069c8cbdab6366 <|
  consChunk 288 0x80000000254571576b02c835800000004a055c8032f76b7980000000827ceb30a1190fff <|
  consChunk 288 0x800000000814fc7c3011573880000000143d078c256f3e7e800000000b9342f8e84b837b <|
  consChunk 288 0x800000000e102834db183492800000000107b26168ed698a80000000104f5014d49ce3d6 <|
  consChunk 288 0x800000000609c7846931a26c8000000007c999446e8a70b2800000000252719cc4674f76 <|
  consChunk 288 0x8000000000b5ed5e970e344f80000000078fac8c316fbd4e80000000011fc2b35eab1757 <|
  consChunk 288 0x80000000000000001450eb0780000000006afbd582cb83f880000000046aac9521cf2551 <|
  0x800000000005db1abe7c0979800000000005da9cd79bf94180000000000000000191b948

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4169` pass. -/
theorem node4169_first : firstCheck 4169 node4169 = true := by
  cega

/-- The fields `13` to `24` of the node `4169` pass. -/
theorem node4169_second : fieldsCheck 13 12 4169 node4169 = true := by
  cega

/-- The stored value of the node `4170`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4170 : ℕ :=
  consChunk 288 0x7ffffffffffffc829c6c437f7ffffffffffffc19af92cee380000000000003dc93f0bb49 <|
  consChunk 288 0x7ffffffffffffe321418dd7680000000000002394b4c52b780000000000002c23cd9b301 <|
  consChunk 288 0x800000000000010ce1560e707fffffffffffff8dd3fbc05f8000000000000158f6dae52e <|
  consChunk 288 0x7fffffffffffffb5b01325528000000000000089d2bb174f7fffffffffffff3afb2a3249 <|
  consChunk 288 0x800000000000005d0b9dca55800000000000004d914efc237fffffffffffff9ba8c74846 <|
  consChunk 288 0x800000000000001bab6f908f7fffffffffffffa32a5ab6437fffffffffffffe806014a17 <|
  consChunk 288 0x8000000000000014852710937fffffffffffffc631873e0b80000000000000453e4d0d5b <|
  consChunk 288 0x8000000000000032830010e4800000000000000ba07b0f8380000000000000431ab6d236 <|
  consChunk 288 0x8000000594ab1506478be9468000000568e4768f6686e6dc7ffffffffffffff8f945a715 <|
  consChunk 288 0x80000001faff2e25304f51f580000002f0c3242e5199d516800000049079bde5d3f111ff <|
  consChunk 288 0x8000000016befc23dc45dc3580000000cba78cf85951e0bd800000015bc8c4f1a4bae397 <|
  consChunk 288 0x80000000253160ae756ef40c8000000049e4e23203192c9480000000826a5072239f0f0e <|
  consChunk 288 0x80000000082a4bff291f033d800000001432afb105da21d5800000000b8a5a1bbcf8253d <|
  consChunk 288 0x800000000e1c3f4928cf274980000000010be82061e483fd80000000104e72784dd1f3c4 <|
  consChunk 288 0x80000000060b79586abe906d8000000007d3e031c69e6f59800000000250490050546785 <|
  consChunk 288 0x8000000000b4bb7886e7096f8000000007939baccaff2fdc80000000012046ba45f08bed <|
  consChunk 288 0x8000000000000000147c30fd800000000069578767d5a28180000000046b00645931a762 <|
  0x800000000005e226be73e046800000000005e1a8d72d5ba28000000000000000019463dc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4170` pass. -/
theorem node4170_first : firstCheck 4170 node4170 = true := by
  cega

/-- The fields `13` to `24` of the node `4170` pass. -/
theorem node4170_second : fieldsCheck 13 12 4170 node4170 = true := by
  cega

/-- The stored value of the node `4171`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4171 : ℕ :=
  consChunk 288 0x7ffffffffffffc81b2606d2a7ffffffffffffc1806211bc780000000000003de9041bb91 <|
  consChunk 288 0x7ffffffffffffe32f460b8d18000000000000238d0638d9a80000000000002c25765cc6f <|
  consChunk 288 0x800000000000010bccfd74687fffffffffffff8e3829c1928000000000000157ebd1ca8e <|
  consChunk 288 0x7fffffffffffffb61413350380000000000000893106b68c7fffffffffffff3bea0785e0 <|
  consChunk 288 0x800000000000005ce01e970f800000000000004ddc7b6aa37fffffffffffff9c0748c2e6 <|
  consChunk 288 0x800000000000001ba241ad917fffffffffffffa3298c4eec7fffffffffffffe7e24ac231 <|
  consChunk 288 0x800000000000001460bead377fffffffffffffc628ade80180000000000000452b70e4bf <|
  consChunk 288 0x80000000000000325c972676800000000000000b70cf93de800000000000004308ed823a <|
  consChunk 288 0x800000059dc79e7b156467c080000005724bb1b65e3d89e47ffffffffffffff923fee446 <|
  consChunk 288 0x80000001fcb3510cb117901480000002f4302cfe6dba71528000000497070cb94f332037 <|
  consChunk 288 0x8000000016bfe5728cc0166480000000cbcba41c2c4b655f800000015c81fd05877a79da <|
  consChunk 288 0x80000000251d0df7fde006e68000000049c339e77de11b39800000008254c335f5e6a3d9 <|
  consChunk 288 0x80000000083f772ee2623b3a8000000014287ab0d2857e2d800000000b81718fc5c15d89 <|
  consChunk 288 0x800000000e28407152ebf5338000000001100c9fd353438c80000000104dba1ea73ff803 <|
  consChunk 288 0x80000000060d36c496f7edfb8000000007ddd2a8de27627080000000024e323f4bcf1f24 <|
  consChunk 288 0x8000000000b363fc6dfee9d880000000079763955024eaf68000000001209cacb8e15c27 <|
  consChunk 288 0x800000000000000014a74a778000000000679ece294f796280000000046b2fdce7e996b8 <|
  0x800000000005e92909b0ba78800000000005e8ab24d70ca0800000000000000001970d6b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4171` pass. -/
theorem node4171_first : firstCheck 4171 node4171 = true := by
  cega

/-- The fields `13` to `24` of the node `4171` pass. -/
theorem node4171_second : fieldsCheck 13 12 4171 node4171 = true := by
  cega

/-- The stored value of the node `4172`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4172 : ℕ :=
  consChunk 288 0x7ffffffffffffc80f19942747ffffffffffffc16886dbae080000000000003e062a3a483 <|
  consChunk 288 0x7ffffffffffffe33ecea1da980000000000002383847bf2080000000000002c24f5dcbe8 <|
  consChunk 288 0x800000000000010aab9f45537fffffffffffff8ea231e4e28000000000000156ced007ad <|
  consChunk 288 0x7fffffffffffffb679fd61e280000000000000888ae0047a7fffffffffffff3ce11515dc <|
  consChunk 288 0x800000000000005cb2c7b9ac800000000000004e23b0197c7fffffffffffff9c67b8c833 <|
  consChunk 288 0x800000000000001b9a1495f37fffffffffffffa32c57ec357fffffffffffffe7c1a4cc84 <|
  consChunk 288 0x800000000000001439e9ddf87fffffffffffffc621774178800000000000004513e191c7 <|
  consChunk 288 0x800000000000003232751825800000000000000b3fd79a968000000000000042f32c8b3d <|
  consChunk 288 0x80000005a6d1aa2f7e35fb03800000057ba3abd226b0a2ea7ffffffffffffff94f19b50e <|
  consChunk 288 0x80000001fe5bbb86d099f0fd80000002f78e29a2dae7dbae800000049d816816d9e65748 <|
  consChunk 288 0x8000000016c0429e9bc685da80000000cbeab2d6e3380a2f800000015d328d34c364effd <|
  consChunk 288 0x800000002508899b35139db78000000049a082b0e4c5b0fe80000000823c7189e4269be2 <|
  consChunk 288 0x8000000008547cf27d2b41d980000000141e707d39a7be43800000000b788e948d24c248 <|
  consChunk 288 0x800000000e342dec6ce9c0e58000000001141deba8b2a49a80000000104d2ba6c2aa2427 <|
  consChunk 288 0x80000000060effb45ee7cc328000000007e770484332562980000000024c2c28fe4f9d54 <|
  consChunk 288 0x8000000000b1e6cc4c8d4f9180000000079b04f665af199d800000000120c38d9ebe95d7 <|
  consChunk 288 0x800000000000000014d23663800000000065d2696f8d7ee480000000046b3bc3be8749c8 <|
  0x800000000005f02206becae6800000000005efa42724e50380000000000000000199b5ed

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4172` pass. -/
theorem node4172_first : firstCheck 4172 node4172 = true := by
  cega

/-- The fields `13` to `24` of the node `4172` pass. -/
theorem node4172_second : fieldsCheck 13 12 4172 node4172 = true := by
  cega

/-- The stored value of the node `4173`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4173 : ℕ :=
  consChunk 288 0x7ffffffffffffc805a7a1ce07ffffffffffffc1536ee410180000000000003e20a9f4977 <|
  consChunk 288 0x7ffffffffffffe34fdcd8673800000000000023782cb8b5480000000000002c2247bf7f7 <|
  consChunk 288 0x80000000000001097d4049be7fffffffffffff8f1214addd80000000000001559fcf3036 <|
  consChunk 288 0x7fffffffffffffb6e1d0a3528000000000000087e04a8a1a7fffffffffffff3de04aaa14 <|
  consChunk 288 0x800000000000005c838811f1800000000000004e66e04c8e7fffffffffffff9cca1daf7a <|
  consChunk 288 0x800000000000001b92d209527fffffffffffffa332d2641c7fffffffffffffe7a40ccd72 <|
  consChunk 288 0x800000000000001410be82347fffffffffffffc61c041d738000000000000044f79cca5d <|
  consChunk 288 0x800000000000003204910bc1800000000000000b0daf94648000000000000042d95daa07 <|
  consChunk 288 0x80000005afc944cd9d39f05e8000000584ec6d3f362d7d7a7ffffffffffffff97a7cd23d <|
  consChunk 288 0x80000001fff88d1830c617e380000002fadd33ee2f5ac4f980000004a3e8e3dbbec801fd <|
  consChunk 288 0x8000000016c0179b27d8a4b780000000cc04d830a7c22b03800000015dda98c5372a6fa7 <|
  consChunk 288 0x8000000024f3dd8088b6a0cd80000000497ccf7e7ef71b5380000000822176b44b53c787 <|
  consChunk 288 0x8000000008695c191423397580000000141495782ffaf681800000000b6fb43d0fdcb650 <|
  consChunk 288 0x800000000e40085ee949de1d8000000001181a8ed1cefa7980000000104cc92879349f14 <|
  consChunk 288 0x800000000610d37f71dded918000000007f0b894db6e950e80000000024a359b0de60867 <|
  consChunk 288 0x8000000000b0447f4b36e29480000000079e7fbad696bc28800000000120bb136cb53dea <|
  consChunk 288 0x800000000000000014fcf3ad800000000063f390748af72480000000046b24780671c9af <|
  0x800000000005f711a79cee43800000000005f693d01540a08000000000000000019c5d5b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4173` pass. -/
theorem node4173_first : firstCheck 4173 node4173 = true := by
  cega

/-- The fields `13` to `24` of the node `4173` pass. -/
theorem node4173_second : fieldsCheck 13 12 4173 node4173 = true := by
  cega

/-- The stored value of the node `4174`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4174 : ℕ :=
  consChunk 288 0x7ffffffffffffc7fed35d6d47ffffffffffffc1411e5605980000000000003e387ee782d <|
  consChunk 288 0x7ffffffffffffe362702674f8000000000000236afe665c480000000000002c1d6a4312d <|
  consChunk 288 0x800000000000010841fd79a87fffffffffffff8f87c9118480000000000001545ee46eb0 <|
  consChunk 288 0x7fffffffffffffb74b82f3d780000000000000873158d0927fffffffffffff3ee78c276c <|
  consChunk 288 0x800000000000005c5258d34c800000000000004ea601d5537fffffffffffff9d2e71df64 <|
  consChunk 288 0x800000000000001b8c69cc9c7fffffffffffffa33d08fade7fffffffffffffe789823211 <|
  consChunk 288 0x8000000000000013e55109e47fffffffffffffc6186dfc838000000000000044d6a375aa <|
  consChunk 288 0x8000000000000031d2e763fb800000000000000ada71c5338000000000000042bb712dbf <|
  consChunk 288 0x80000005b8ae11b639d4d083800000058e259d72321209777ffffffffffffff9a611155a <|
  consChunk 288 0x800000020189b115cd33d1c480000002fe1d218365e520a880000004aa3d35c4b7a600ca <|
  consChunk 288 0x8000000016bf65161a4dc5df80000000cc1a177bdfd8858d800000015e7a1a028a768555 <|
  consChunk 288 0x8000000024df0cb7048f3bca80000000495826413606fefe800000008203d99479144aef <|
  consChunk 288 0x80000000087e134a85478c3180000000140aea5ed0eb3231800000000b66e35b0e87e7c8 <|
  consChunk 288 0x800000000e4bceaee753a4b980000000011c01a8475a96c380000000104c922803e775b5 <|
  consChunk 288 0x800000000612b0ed2605b91a8000000007f9aae91e7c5ba08000000002484da17f98445f <|
  consChunk 288 0x8000000000ae7e6b4bcdab038000000007a1d2ef4a6a934d80000000012083b65353b5fa <|
  consChunk 288 0x80000000000000001527814280000000006203f2a936a38f80000000046ae9e1468cc704 <|
  0x800000000005fdf76d55c5f0800000000005fd79a0b216ac8000000000000000019f03ad

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4174` pass. -/
theorem node4174_first : firstCheck 4174 node4174 = true := by
  cega

/-- The fields `13` to `24` of the node `4174` pass. -/
theorem node4174_second : fieldsCheck 13 12 4174 node4174 = true := by
  cega

/-- The stored value of the node `4175`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4175 : ℕ :=
  consChunk 288 0x7ffffffffffffc7fa9c98b327ffffffffffffc13195d817e80000000000003e4da8114f4 <|
  consChunk 288 0x7ffffffffffffe37685b3b248000000000000235bfb8cf6d80000000000002c165e8970c <|
  consChunk 288 0x8000000000000106fa0f2bb47fffffffffffff90033b40b180000000000001530c43f632 <|
  consChunk 288 0x7fffffffffffffb7b6ffea5780000000000000867e2e9a917fffffffffffff3ff6a6c870 <|
  consChunk 288 0x800000000000005c1f3f2cea800000000000004ee10d10987fffffffffffff9d94a1e538 <|
  consChunk 288 0x800000000000001b86d2e95d7fffffffffffffa34b006a557fffffffffffffe7720723d4 <|
  consChunk 288 0x8000000000000013b7b3cf557fffffffffffffc616c5da128000000000000044b0f9b314 <|
  consChunk 288 0x80000000000000319d7a2bff800000000000000aa63595bc8000000000000042995eb372 <|
  consChunk 288 0x80000005c17f57b79d4fe0b780000005974e8ea8654b9a8b7ffffffffffffff9d1c209f7 <|
  consChunk 288 0x80000002030ee52ca67603de80000003014d8c3b638798ef80000004b07dc0df920ef1c6 <|
  consChunk 288 0x8000000016be28e87bd06f8580000000cc2a5bfeff720d20800000015f10e77d2c50c87c <|
  consChunk 288 0x8000000024ca148e22eed2a280000000493281d8ffb21d998000000081e38f782aae0668 <|
  consChunk 288 0x800000000892a1021a1dec388000000014016cf4765455e3800000000b5e1ae32d44dc7d <|
  consChunk 288 0x800000000e577e3e31c2e4a680000000011fd2e02a0f0ff480000000104c840f9f1c9d3a <|
  consChunk 288 0x8000000006149654a37809e780000000080246705468d32f8000000002467389edbd7712 <|
  consChunk 288 0x8000000000ac9689595a8ee38000000007a4fcda10947ee18000000001201e98239614c6 <|
  consChunk 288 0x80000000000000001551de0d80000000006005a0bad7408180000000046a8b77bebaad11 <|
  0x80000000000604d2816e57518000000000060454c27f9eb1800000000000000001a1a8db

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4175` pass. -/
theorem node4175_first : firstCheck 4175 node4175 = true := by
  cega

/-- The fields `13` to `24` of the node `4175` pass. -/
theorem node4175_second : fieldsCheck 13 12 4175 node4175 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
