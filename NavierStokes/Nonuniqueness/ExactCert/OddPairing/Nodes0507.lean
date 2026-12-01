/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0495
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4056` to `4063` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4056` to `4063`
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

* `node4056` to `node4063`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4056_first`, `_second` to `node4063_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4056`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4056 : ℕ :=
  consChunk 288 0x7fffffffffffff7149008ebe7fffffffffffff669e134e188000000000000094cccd68ea <|
  consChunk 288 0x7fffffffffffffa69f86d56380000000000000665fa42d2d8000000000000077206fe627 <|
  consChunk 288 0x800000000000003e67308b487fffffffffffffe713f0e4518000000000000048c01d441a <|
  consChunk 288 0x7fffffffffffffe99298c6778000000000000025cf5ca7d67fffffffffffffcd815320d7 <|
  consChunk 288 0x8000000000000019cf3276138000000000000008116e7eff7fffffffffffffe24f9b79b2 <|
  consChunk 288 0x800000000000000d33e75b6a7fffffffffffffec7a4761d6800000000000000318458d1a <|
  consChunk 288 0x7fffffffffffffff84e419687fffffffffffffefe1e34abf800000000000000a0cda4144 <|
  consChunk 288 0x800000000000000adb06ddb77fffffffffffffff01c02fba800000000000000ea524eb40 <|
  consChunk 288 0x80000000aff81ac502d9a66880000000a59367a04ca792d1800000000000000079f5fd89 <|
  consChunk 288 0x800000004e6d6d8240963ccc800000006a25c0a9a80d51148000000098423c221070a5f0 <|
  consChunk 288 0x8000000004a88231b87fee9e8000000027aaae270159180d800000003bd0c1c00c78d9c4 <|
  consChunk 288 0x800000000ac4183a4db0679980000000132a93941aaba60d800000001d38c4741806ddc2 <|
  consChunk 288 0x80000000007c69dea0a7467c8000000006a94d9247521b7e8000000003cba6ed9256de84 <|
  consChunk 288 0x8000000002e00a3ad086b2e18000000000152c7b190e8a7c80000000050ac607af158d2e <|
  consChunk 288 0x8000000001fe377b209c39648000000000c11a8872499bb280000000015899006f622a07 <|
  consChunk 288 0x80000000000639b944829d768000000001a25936b86b4eb0800000000003875148c0b291 <|
  consChunk 288 0x8000000000000000021dd8ab8000000000042f5f469c42938000000000e7242d5531a261 <|
  0x800000000001db3f78256f4a800000000001b8eb93f4ca0a80000000000000000061ded0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4056` pass. -/
theorem node4056_first : firstCheck 4056 node4056 = true := by
  cega

/-- The fields `13` to `24` of the node `4056` pass. -/
theorem node4056_second : fieldsCheck 13 12 4056 node4056 = true := by
  cega

/-- The stored value of the node `4057`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4057 : ℕ :=
  consChunk 288 0x7fffffffffffff6a8ca0f95c7fffffffffffff5f5c73e957800000000000009bd92491f2 <|
  consChunk 288 0x7fffffffffffffa274b32976800000000000006b2b85a2dd800000000000007cbb05250d <|
  consChunk 288 0x80000000000000414624e78d7fffffffffffffe5ecf9605a800000000000004c1f4b5c3d <|
  consChunk 288 0x7fffffffffffffe890d7ca1c8000000000000027857213ea7fffffffffffffcb33a74ead <|
  consChunk 288 0x800000000000001af658a0af8000000000000008787806367fffffffffffffe0fb84da8a <|
  consChunk 288 0x800000000000000dc38375ee7fffffffffffffeb9651b1328000000000000003327f297a <|
  consChunk 288 0x7fffffffffffffff88e38f5e7fffffffffffffef2d060de1800000000000000a896ed9ab <|
  consChunk 288 0x800000000000000b598c600c7ffffffffffffffefefed34f800000000000000f4e8098fb <|
  consChunk 288 0x80000000b85e4e0c27715ce480000000ad7efaf5471af181800000000000000078ed0ead <|
  consChunk 288 0x80000000521bc7616a79615d800000006f2a0f9a0eb3fab2800000009f7f23945a491e04 <|
  consChunk 288 0x8000000004df3c34bfa72a9580000000297e9c2a2c9ab3b6800000003e998f2e3dd8aa65 <|
  consChunk 288 0x800000000b3e5d1ef69a25ee800000001406e1de52afa467800000001e8d4932063ae03a <|
  consChunk 288 0x800000000082fa2a9cfce6408000000006f3bfb28c5007548000000003f638b92384aa0e <|
  consChunk 288 0x8000000003014bb511609e46800000000015e75b15de1bba80000000054319c7b3493d99 <|
  consChunk 288 0x800000000214388f7540af798000000000cabcfa76e10f0f800000000166c5e4d9e0faf1 <|
  consChunk 288 0x800000000006b70d848654bf8000000001b53b120e448759800000000003ddac370acb89 <|
  consChunk 288 0x80000000000000000237e2718000000000049d508067ba548000000000f1d5e5f04623c5 <|
  0x800000000001e138265e4f66800000000001c41215196727800000000000000000646909

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4057` pass. -/
theorem node4057_first : firstCheck 4057 node4057 = true := by
  cega

/-- The fields `13` to `24` of the node `4057` pass. -/
theorem node4057_second : fieldsCheck 13 12 4057 node4057 = true := by
  cega

/-- The stored value of the node `4058`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4058 : ℕ :=
  consChunk 288 0x7fffffffffffff63b20db6ee7fffffffffffff57f9d1311080000000000000a305cab19d <|
  consChunk 288 0x7fffffffffffff9e389ee1b780000000000000700bea3a7f80000000000000826e3460c2 <|
  consChunk 288 0x80000000000000442fe4e0647fffffffffffffe4c183abe2800000000000004f8bdc788d <|
  consChunk 288 0x7fffffffffffffe78c01f57a8000000000000029412a0a2f7fffffffffffffc8dde111e4 <|
  consChunk 288 0x800000000000001c20dbbe518000000000000008e1e6ddea7fffffffffffffdfa37e92b1 <|
  consChunk 288 0x800000000000000e53ea66cb7fffffffffffffeaaf3927cc80000000000000034bf8b274 <|
  consChunk 288 0x7fffffffffffffff8e089bd97fffffffffffffee767fbf28800000000000000b088bf035 <|
  consChunk 288 0x800000000000000bd9c5673c7ffffffffffffffefd39acc8800000000000000ffa009d32 <|
  consChunk 288 0x80000000c0ec44dfe8b1d00480000000b59086eb8b52129f80000000000000007716b453 <|
  consChunk 288 0x8000000055d9d3d9c2102001800000007444bd3127cf2c2a80000000a6dd7c861d0c7604 <|
  consChunk 288 0x800000000516bcf7103376de800000002b5963e72e3c068580000000416d97025747a354 <|
  consChunk 288 0x800000000bb9e909e4e1e5ad8000000014e5c8a4bdb14c2f800000001fe654b5c8ece77a <|
  consChunk 288 0x800000000089baf1e25f2a0e80000000073ed68fa009ec998000000004212d648b17fa6f <|
  consChunk 288 0x800000000322f7b9e585d8fa8000000000169f3d391053d680000000057be9c65d9b4333 <|
  consChunk 288 0x80000000022a61cb738f088b8000000000d499699533c432800000000174f95a49618cb5 <|
  consChunk 288 0x8000000000073bc119a4cede8000000001c858900445afe88000000000043abeb7fed98b <|
  consChunk 288 0x80000000000000000252717b80000000000512ef39778eda8000000000fcb06e12bed1c2 <|
  0x800000000001e719a6dd0e2f800000000001cf3025a2c7cc80000000000000000066f499

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4058` pass. -/
theorem node4058_first : firstCheck 4058 node4058 = true := by
  cega

/-- The fields `13` to `24` of the node `4058` pass. -/
theorem node4058_second : fieldsCheck 13 12 4058 node4058 = true := by
  cega

/-- The stored value of the node `4059`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4059 : ℕ :=
  consChunk 288 0x7fffffffffffff5cba09c9737fffffffffffff5076f5503480000000000000aa51ff93ae <|
  consChunk 288 0x7fffffffffffff99ebda7a178000000000000075003687af8000000000000088395298da <|
  consChunk 288 0x800000000000004723fb1e8a7fffffffffffffe391bc48ab8000000000000053055248aa <|
  consChunk 288 0x7fffffffffffffe6844b88f2800000000000002b0231eaef7fffffffffffffc680677f7b <|
  consChunk 288 0x800000000000001d4e7daaef80000000000000094db873677fffffffffffffde47cf8755 <|
  consChunk 288 0x800000000000000ee4f10ce37fffffffffffffe9c52548c98000000000000003649c496f <|
  consChunk 288 0x7fffffffffffffff946323287fffffffffffffedbe7c5c22800000000000000b8a288f18 <|
  consChunk 288 0x800000000000000c5b9b2e857ffffffffffffffefc80c1fd8000000000000010a784c103 <|
  consChunk 288 0x80000000c9a0f3c924043a8d80000000bdc718d0803a3406800000000000000074670483 <|
  consChunk 288 0x8000000059a6fbef1b35cf4a8000000079750ea38f32dce380000000ae5c505f65fdff56 <|
  consChunk 288 0x80000000054ef9172d624e45800000002d3aa83a3a271cec80000000444c5a8959be34b6 <|
  consChunk 288 0x800000000c3699e74da06e418000000015c7101c1656b8b68000000021439a7d3bb60248 <|
  consChunk 288 0x800000000090ac953deb201680000000078a7ac7a6026fb180000000044c7803b43b5bfd <|
  consChunk 288 0x800000000345062a17db36d58000000000175384c3065baa8000000005b5243d9537fe22 <|
  consChunk 288 0x800000000240ab3c44a5297b8000000000deaf875d8ff9018000000001832ce796b7d45a <|
  consChunk 288 0x800000000007c7c90e8ffef78000000001dbaccc3ae552b48000000000049eaac517e985 <|
  consChunk 288 0x8000000000000000026d83ff800000000005903d08e817cd800000000107b162da46c8d4 <|
  0x800000000001ece3e5b97b69800000000001da4406544e3280000000000000000069817b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4059` pass. -/
theorem node4059_first : firstCheck 4059 node4059 = true := by
  cega

/-- The fields `13` to `24` of the node `4059` pass. -/
theorem node4059_second : fieldsCheck 13 12 4059 node4059 = true := by
  cega

/-- The stored value of the node `4060`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4060 : ℕ :=
  consChunk 288 0x7fffffffffffff55a55e79117fffffffffffff48d4b113d680000000000000b1bcfc91f0 <|
  consChunk 288 0x7fffffffffffff958efa8b64800000000000007a07ca791f800000000000008e1baf7cf9 <|
  consChunk 288 0x800000000000004a21ef5dcc7fffffffffffffe25dd0e3b980000000000000568b2b18a2 <|
  consChunk 288 0x7fffffffffffffe579e9c5ef800000000000002cc8355a2d7fffffffffffffc41ba407fb <|
  consChunk 288 0x800000000000001e7eff29128000000000000009bbe9aaf37fffffffffffffdce8bfecaa <|
  consChunk 288 0x800000000000000f766be5c87fffffffffffffe8d83e82f780000000000000037c541565 <|
  consChunk 288 0x7fffffffffffffff9c02c2397fffffffffffffed052874f9800000000000000c0e3b1d1e <|
  consChunk 288 0x800000000000000cdef668367ffffffffffffffefce3d4d0800000000000001156ec26be <|
  consChunk 288 0x80000000d27b67ed9ae554b580000000c621d46c68cf4435800000000000000070d25714 <|
  consChunk 288 0x800000005d82b5ebba145739800000007eba59cc9363396f80000000b5fabedf73437de2 <|
  consChunk 288 0x800000000587e63356994f43800000002f221421b8e28ebd800000004735661f0112db1d <|
  consChunk 288 0x800000000cb450dc58189c968000000016aa858e6f3cda7f8000000022a4d4ccd864e037 <|
  consChunk 288 0x800000000097cf7c753773628000000007d69754027a97108000000004780cee06a4db5f <|
  consChunk 288 0x8000000003676fa8ea18d4dc80000000001803cc869079e88000000005eeb938ff854885 <|
  consChunk 288 0x8000000002570dddbd9da8ae8000000000e8ff0de6fb28878000000001915af35d7e8590 <|
  consChunk 288 0x8000000000085b3d4d99dbf28000000001ef335d5a2c215f80000000000509b307c718f9 <|
  consChunk 288 0x800000000000000002891832800000000006154f17b8516d800000000112d6980893f74e <|
  0x800000000001f297adbb5147800000000001e54dae2d33d68000000000000000006c0fae

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4060` pass. -/
theorem node4060_first : firstCheck 4060 node4060 = true := by
  cega

/-- The fields `13` to `24` of the node `4060` pass. -/
theorem node4060_second : fieldsCheck 13 12 4060 node4060 = true := by
  cega

/-- The stored value of the node `4061`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4061 : ℕ :=
  consChunk 288 0x7fffffffffffff4e74e045f37fffffffffffff4113e10e1e80000000000000b945efa87c <|
  consChunk 288 0x7fffffffffffff91229b57c9800000000000007f21fd7901800000000000009414911f21 <|
  consChunk 288 0x800000000000004d2943a8557fffffffffffffe125f16646800000000000005a1cdec50f <|
  consChunk 288 0x7fffffffffffffe46d141849800000000000002e92dc61c97fffffffffffffc1b004d7a6 <|
  consChunk 288 0x800000000000001fb21e8916800000000000000a2c76c9537fffffffffffffdb869ad64e <|
  consChunk 288 0x8000000000000010082e20ea7fffffffffffffe7e8af06de80000000000000039309c8cd <|
  consChunk 288 0x7fffffffffffffffa4f731ef7fffffffffffffec4ab21834800000000000000c94b93931 <|
  consChunk 288 0x800000000000000d63bed8177ffffffffffffffefe72cbaf80000000000000120814ab10 <|
  consChunk 288 0x80000000db7accae8a83890580000000ce9ff926d752bf3380000000000000006c4cf006 <|
  consChunk 288 0x80000000616c884ed5d49e0780000000841408e597790b2180000000bdb80328dfc01398 <|
  consChunk 288 0x8000000005c17b217d66a4d180000000310f5c847537e3d3800000004a28539a67bae519 <|
  consChunk 288 0x800000000d32f2fc2fdeb0b080000000178ffc771fdefd1d800000002409c629c80760fa <|
  consChunk 288 0x80000000009f241d032621998000000008231a0f28086b1c8000000004a3e20499861581 <|
  consChunk 288 0x80000000038a2dcef2f79bd9800000000018aff358e8d3018000000006289aff5f552019 <|
  consChunk 288 0x80000000026d83d2f2af07078000000000f387c7d8fae9a380000000019f7ef439a62f85 <|
  consChunk 288 0x800000000008f661876206e6800000000202e8785d7c0edc8000000000057c431cf6727e <|
  consChunk 288 0x800000000000000002a52c4a800000000006a2539fb1519a80000000011e1e2b2eb4b679 <|
  0x800000000001f836889a57b8800000000001f04ea45d3a988000000000000000006e9f2e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4061` pass. -/
theorem node4061_first : firstCheck 4061 node4061 = true := by
  cega

/-- The fields `13` to `24` of the node `4061` pass. -/
theorem node4061_second : fieldsCheck 13 12 4061 node4061 = true := by
  cega

/-- The stored value of the node `4062`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4062 : ℕ :=
  consChunk 288 0x7fffffffffffff47297217c77fffffffffffff393570dda280000000000000c0ebf85856 <|
  consChunk 288 0x7fffffffffffff8ca7632bbe80000000000000844e1bdd1c800000000000009a23312455 <|
  consChunk 288 0x800000000000005039726f587fffffffffffffdfea50afe6800000000000005db9dca969 <|
  consChunk 288 0x7fffffffffffffe35e04e891800000000000003061ca22b07fffffffffffffbf3dfe7d74 <|
  consChunk 288 0x8000000000000020e796b852800000000000000a9f5b77747fffffffffffffda21af51bc <|
  consChunk 288 0x80000000000000109a08f0277fffffffffffffe6f6a350cb8000000000000003a8a63d3f <|
  consChunk 288 0x7fffffffffffffffaf509d307fffffffffffffeb8f497665800000000000000d1d97b436 <|
  consChunk 288 0x800000000000000de9db1b107fffffffffffffff013e08cf8000000000000012bada82f2 <|
  consChunk 288 0x80000000e49e69d2d9de65b880000000d740e05e3c6909dc800000000000000066cab7d3 <|
  consChunk 288 0x80000000656408b23bcf7d9d800000008981992e22af830480000000c5937206357e6115 <|
  consChunk 288 0x8000000005fbafda1ecb49198000000033023f830324c0af800000004d24c95fe648df72 <|
  consChunk 288 0x800000000db2690ad6536dd38000000018774e1ce17c540880000000257238cc4180805a <|
  consChunk 288 0x8000000000a6aafe01814db280000000086ff38b23b5fa368000000004cfee9a88052bfe <|
  consChunk 288 0x8000000003ad3b2235c2ffd0800000000019581978efe79d800000000662bdf4a7cb7584 <|
  consChunk 288 0x80000000028408585b5675d48000000000fe499460d0cf088000000001ad9561884494f6 <|
  consChunk 288 0x80000000000999a20bed488d800000000216c8ed67394670800000000005f6ed9d2ff067 <|
  consChunk 288 0x800000000000000002c1be7d800000000007378f4e8ed0ca8000000001298683d966612d <|
  0x800000000001fdc27aeef326800000000001fb498cba1a17800000000000000000712ff9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4062` pass. -/
theorem node4062_first : firstCheck 4062 node4062 = true := by
  cega

/-- The fields `13` to `24` of the node `4062` pass. -/
theorem node4062_second : fieldsCheck 13 12 4062 node4062 = true := by
  cega

/-- The stored value of the node `4063`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4063 : ℕ :=
  consChunk 288 0x7fffffffffffff3fc405bb9a7fffffffffffff313a5ba21d80000000000000c8ae2743a4 <|
  consChunk 288 0x7fffffffffffff881e02e2d280000000000000898b66656880000000000000a046bc45a2 <|
  consChunk 288 0x800000000000005351ee0e227fffffffffffffdeab24c3ef8000000000000061618b21f5 <|
  consChunk 288 0x7fffffffffffffe24cf9da068000000000000032349c76b17fffffffffffffbcc60c5e28 <|
  consChunk 288 0x80000000000000221f1effae800000000000000b1492e0dd7fffffffffffffd8ba50b7bb <|
  consChunk 288 0x80000000000000112bcb49bd7fffffffffffffe6024a3c4c8000000000000003bd11417a <|
  consChunk 288 0x7fffffffffffffffbb1fd09d7fffffffffffffead3210ba8800000000000000da8caacc7 <|
  consChunk 288 0x800000000000000e7130afb57fffffffffffffff0556961b80000000000000136f18362a <|
  consChunk 288 0x80000000ede59a808bb20dc380000000e003f52ead9d1f458000000000000000603f173d <|
  consChunk 288 0x800000006968d6d67c92af82800000008f0294bb9130a9c980000000cd8c71aa06c264d5 <|
  consChunk 288 0x8000000006367d19eaccfba18000000034fa81744aedf6a980000000502a7641f24bbe88 <|
  consChunk 288 0x800000000e329e5a0700c94a80000000196057be267d3cfb8000000026ddfc251d4648b8 <|
  consChunk 288 0x8000000000ae64b8302088468000000008bd16417d76eab28000000004fc2b044e1ac661 <|
  consChunk 288 0x8000000003d092d46dbb193c800000000019fc8fc81f680080000000069d17facb139efd <|
  consChunk 288 0x80000000029a97724a9781748000000001094465f5c3ab348000000001bb9b684692434c <|
  consChunk 288 0x80000000000a4585a4f8c71480000000022ad1fe263083918000000000067a60ad6272a4 <|
  consChunk 288 0x800000000000000002decd02800000000007d5536db27be38000000001350e40392e5970 <|
  0x80000000000206809926aa65800000000002064182e235e680000000000000000073c20a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4063` pass. -/
theorem node4063_first : firstCheck 4063 node4063 = true := by
  cega

/-- The fields `13` to `24` of the node `4063` pass. -/
theorem node4063_second : fieldsCheck 13 12 4063 node4063 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
