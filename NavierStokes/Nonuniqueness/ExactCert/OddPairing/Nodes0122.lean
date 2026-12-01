/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0110
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `976` to `983` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `976` to `983`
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

* `node0976` to `node0983`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0976_first`, `_second` to `node0983_first`, `_second`: the two tests of a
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

/-- The stored value of the node `976`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0976 : ℕ :=
  consChunk 288 0x8000000000007a78f1bdf1ba8000000000019ff8aeb1a8ab7ffffffffffe22464ad0845f <|
  consChunk 288 0x80000000000031fd8c7caf247fffffffffff87b153cb213a7fffffffffff9cd9b03d0dd7 <|
  consChunk 288 0x7fffffffffffdc2768f11ba1800000000000164f3e9f76847fffffffffffb87106c67261 <|
  consChunk 288 0x80000000000000a971c779357fffffffffffe105138937fb8000000000002633506dd8d8 <|
  consChunk 288 0x7fffffffffffe6a7ad81d9f37ffffffffffff4a7eee99e3b80000000000013a3e256f79f <|
  consChunk 288 0x7ffffffffffffffaec411df88000000000000a470df9f1fa80000000000005f3ee9cabc1 <|
  consChunk 288 0x7ffffffffffff8c6ef6c339a8000000000001548cd634d887ffffffffffff92571132786 <|
  consChunk 288 0x7ffffffffffff0af8c816c437ffffffffffffd3221e93f8a7ffffffffffffd0b09e241d2 <|
  consChunk 288 0x8000000001662e6fcc67f68c8000000001e8b4455d45d84b7ffffffffffffb97d21a9a22 <|
  consChunk 288 0x800000000055cdfecf29ac8880000000008041a6fd2a42f58000000000b43c929b98272e <|
  consChunk 288 0x800000000037f2fd69fc21ac8000000000296d9a5e97aba9800000000031a2e007014ad7 <|
  consChunk 288 0x80000000001c302e4716f7478000000000010ffbf4bb367f800000000003596e74c851eb <|
  consChunk 288 0x800000000005445bf692cf2f80000000000698a3287e862680000000006685b517a71e6c <|
  consChunk 288 0x80000000000a75e2656eb6de80000000001a719c82665de880000000000e3a07d9e7247d <|
  consChunk 288 0x80000000001386fb8bcd0fc8800000000004ed79e821d98580000000000568cbf5820493 <|
  consChunk 288 0x800000000016dcf1db57be6680000000000acd998c2f557b8000000000202471a1fe58e3 <|
  consChunk 288 0x80000000000030731bba99e080000000000b8737b658371b800000000008bac7cb818662 <|
  0x8000000000009c7c6147742e800000000004700edd49aecd800000000000000725a7c1c2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `976` pass. -/
theorem node0976_first : firstCheck 976 node0976 = true := by
  cega

/-- The fields `13` to `24` of the node `976` pass. -/
theorem node0976_second : fieldsCheck 13 12 976 node0976 = true := by
  cega

/-- The stored value of the node `977`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0977 : ℕ :=
  consChunk 288 0x8000000000007713113e773e800000000001965d9e265f2a7ffffffffffe2e8901a03f92 <|
  consChunk 288 0x80000000000030ca57f82bf57fffffffffff8acc4b8cec497fffffffffff9ef8b332ee53 <|
  consChunk 288 0x7fffffffffffdd4ed0b10aa580000000000015f20de2e1577fffffffffffba1e9718a988 <|
  consChunk 288 0x80000000000000e22087b5bc7fffffffffffe25e1f69cdd080000000000025aed674573a <|
  consChunk 288 0x7fffffffffffe7c5b49d3dc37ffffffffffff4e10ace4a01800000000000139a1f26443d <|
  consChunk 288 0x7fffffffffffff950eda679c8000000000000a2a8b78fba780000000000005e292ab3190 <|
  consChunk 288 0x7ffffffffffff8e2d42d2eeb8000000000001474886858ac7ffffffffffff9421be4be89 <|
  consChunk 288 0x7ffffffffffff11d55949bab7ffffffffffffd794c6f79c97ffffffffffffcfd5d4f9abe <|
  consChunk 288 0x80000000015e7f1e0ef407508000000001dee989d02b1aac7ffffffffffffbd345c171e2 <|
  consChunk 288 0x800000000054d7921c41f19480000000007df0e5dc4cf5118000000000b05f878b314327 <|
  consChunk 288 0x8000000000361af2c39dfdb4800000000029cd7332cdf8a9800000000031a7e0c3706ac3 <|
  consChunk 288 0x800000000019f511b57f2c71800000000000ff5d4c6e0a3b800000000003a270074452bb <|
  consChunk 288 0x8000000000051eafdf325343800000000006d4ef78f952688000000000640444d6ced234 <|
  consChunk 288 0x80000000000a105abfaf594780000000001a37cc1dc58ef880000000000ccb72f114c9aa <|
  consChunk 288 0x8000000000125d425d1da127800000000004c1c3a9ae9c108000000000051571aaa2a0f2 <|
  consChunk 288 0x800000000016fe2c994e365a80000000000a6d84bb663b0780000000001fc877ffacae32 <|
  consChunk 288 0x8000000000002f44142203af80000000000bc85afb381d188000000000089425945a0195 <|
  0x8000000000009aeeca6b25998000000000045b76f4a6ba1e8000000000000007024f2ec2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `977` pass. -/
theorem node0977_first : firstCheck 977 node0977 = true := by
  cega

/-- The fields `13` to `24` of the node `977` pass. -/
theorem node0977_second : fieldsCheck 13 12 977 node0977 = true := by
  cega

/-- The stored value of the node `978`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0978 : ℕ :=
  consChunk 288 0x80000000000073b3367be52f8000000000018cd3e6a528bc7ffffffffffe3ab5ca0a3f86 <|
  consChunk 288 0x8000000000002f9e20543d347fffffffffff8de4d85633be7fffffffffffa112590e7c00 <|
  consChunk 288 0x7fffffffffffde6cd457a4c48000000000001594202c0a6c7fffffffffffbbcee1e4bc53 <|
  consChunk 288 0x800000000000011c104108a47fffffffffffe3ac9a04fdb18000000000002522e34d268a <|
  consChunk 288 0x7fffffffffffe8dc6a1de3b57ffffffffffff5196d655a8d8000000000001387dfaf5821 <|
  consChunk 288 0x7fffffffffffff35166e33138000000000000a0edfda89dc80000000000005cd5c615ef0 <|
  consChunk 288 0x7ffffffffffff902c54c9d7680000000000013a1db7f0e437ffffffffffff95e67e62d50 <|
  consChunk 288 0x7ffffffffffff18e0e9835727ffffffffffffdbbffd9fe027ffffffffffffced79ec9049 <|
  consChunk 288 0x8000000001567fda71c789e68000000001d4aef59704a8057ffffffffffffc0e47cc0c67 <|
  consChunk 288 0x800000000053ba91b80f482b80000000007b75e10c4d281a8000000000ac55c20a7dc761 <|
  consChunk 288 0x800000000034492eb9ba4ba980000000002a13c92f7f6eaf8000000000318efca212ffac <|
  consChunk 288 0x800000000017d6fb1464c66e800000000000fb53136cf933800000000003ec392f5652f3 <|
  consChunk 288 0x800000000004f77b091f1dd48000000000071a6458551c088000000000616402479bfc51 <|
  consChunk 288 0x800000000009a7439ac7dc2b800000000019f0cb8889d34780000000000b6f8a59b0d414 <|
  consChunk 288 0x800000000011320de104959880000000000494d4a9595328800000000004cc111908ec82 <|
  consChunk 288 0x80000000001711fdeb4b6b4680000000000a05dea2fe99f280000000001f592e1c2f3ed2 <|
  consChunk 288 0x8000000000002e1736e21fec80000000000c033627c179c180000000000863a9af82fd04 <|
  0x800000000000994b1a6f605080000000000446b199b2cc1f8000000000000006deb945d3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `978` pass. -/
theorem node0978_first : firstCheck 978 node0978 = true := by
  cega

/-- The fields `13` to `24` of the node `978` pass. -/
theorem node0978_second : fieldsCheck 13 12 978 node0978 = true := by
  cega

/-- The stored value of the node `979`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0979 : ℕ :=
  consChunk 288 0x8000000000007059f9cef42c8000000000018357d94bfeb97ffffffffffe46cd2fe59426 <|
  consChunk 288 0x8000000000002e77c963fc687fffffffffff90fa8ee8b7ac7fffffffffffa32839db5f54 <|
  consChunk 288 0x7fffffffffffdf820cceb31b8000000000001534fc7f61cf7fffffffffffbd8174efa479 <|
  consChunk 288 0x800000000000015661dbfeb67fffffffffffe4f06526bb04800000000000248f856f350c <|
  consChunk 288 0x7fffffffffffe9eb76ec6d307ffffffffffff5515432af23800000000000136d39bf5e35 <|
  consChunk 288 0x7ffffffffffffedb41ee229880000000000009f38e27000a80000000000005b4a631b0c5 <|
  consChunk 288 0x7ffffffffffff92661b79cde80000000000012d16e09100b7ffffffffffff97a85f186b6 <|
  consChunk 288 0x7ffffffffffff201211321d37ffffffffffffdfa41ef26637ffffffffffffcdc07fd7371 <|
  consChunk 288 0x80000000014e3917b9a6f76a8000000001ca11422d3108bc7ffffffffffffc48868880d9 <|
  consChunk 288 0x8000000000527978c56c8659800000000078d3d4a4de06918000000000a824ba352fbeb3 <|
  consChunk 288 0x8000000000327eb88dd6e9c080000000002a40be72d249e580000000003158c4381139f0 <|
  consChunk 288 0x800000000015d6b50cbc1d8f800000000001029698849fb380000000000435acc4b6e1b6 <|
  consChunk 288 0x800000000004cefc8c15717b800000000007678d26b40f8c80000000005ea8fe69611925 <|
  consChunk 288 0x8000000000093b645ba31a248000000000199d3fe4c131a580000000000a277d9b57dbc0 <|
  consChunk 288 0x80000000001007a6e9183bd680000000000466f4329213398000000000048cb1c6cfb26f <|
  consChunk 288 0x80000000001718768a85301780000000000997c87130a5ae80000000001ed7ab9e32ec51 <|
  consChunk 288 0x8000000000002cec4585d1ce80000000000c37692212c78b8000000000082a2427f1b4a5 <|
  0x8000000000009792759c5b3980000000000431bf1184103b8000000000000006bb046156

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `979` pass. -/
theorem node0979_first : firstCheck 979 node0979 = true := by
  cega

/-- The fields `13` to `24` of the node `979` pass. -/
theorem node0979_second : fieldsCheck 13 12 979 node0979 = true := by
  cega

/-- The stored value of the node `980`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0980 : ℕ :=
  consChunk 288 0x8000000000006d07fa81fee380000000000179e659b0ecc67ffffffffffe52cf6533eadf <|
  consChunk 288 0x8000000000002d564e35ecb27fffffffffff940cf43933667fffffffffffa53bbe15cfa8 <|
  consChunk 288 0x7fffffffffffe08f0ed2a0ea80000000000014d43b8e82be7fffffffffffbf35d1f27269 <|
  consChunk 288 0x800000000000019046c8ecdb7fffffffffffe629720f04aa80000000000023f4e144930e <|
  consChunk 288 0x7fffffffffffeaf2949c01827ffffffffffff588f62821e2800000000000134a573f725a <|
  consChunk 288 0x7ffffffffffffe87bded944980000000000009d82565a3d88000000000000598cc7e2080 <|
  consChunk 288 0x7ffffffffffff94d45de4ae28000000000001203d9ea10487ffffffffffff996a1e62fce <|
  consChunk 288 0x7ffffffffffff275fa32b7f37ffffffffffffe342207b8de7ffffffffffffcc9a4525dbf <|
  consChunk 288 0x800000000145b3e43669efce8000000001bf1d6a655d800f7ffffffffffffc81b8e0ad27 <|
  consChunk 288 0x80000000005116ea6bbac8118000000000760e577e34f3c18000000000a3d1efd5a716e7 <|
  consChunk 288 0x800000000030bc7d636c106980000000002a54a6f1c1a9428000000000310615bdae6d13 <|
  consChunk 288 0x800000000013f4ba837a650080000000000113dad997a4a18000000000047dc3a8e945b9 <|
  consChunk 288 0x800000000004a5735546116a800000000007baec35d64c3c80000000005bd756792f42f2 <|
  consChunk 288 0x800000000008cd832b85b7d68000000000193ddf4a28e055800000000008f434c2e4ccc4 <|
  consChunk 288 0x80000000000ee037aa81b35f8000000000043868cd0817b780000000000457391a9e194a <|
  consChunk 288 0x80000000001711c2fc5b977d800000000009246b6f63445080000000001e4526da39ff5c <|
  consChunk 288 0x8000000000002bc30eab78b580000000000c64ab31e6beb3800000000007e87aa3b5905e <|
  0x80000000000095c56bd38daf8000000000041cae037d473180000000000000069735d14c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `980` pass. -/
theorem node0980_first : firstCheck 980 node0980 = true := by
  cega

/-- The fields `13` to `24` of the node `980` pass. -/
theorem node0980_second : fieldsCheck 13 12 980 node0980 = true := by
  cega

/-- The stored value of the node `981`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0981 : ℕ :=
  consChunk 288 0x80000000000069bddf68e301800000000001707ced865b997ffffffffffe5ebc389f28d2 <|
  consChunk 288 0x8000000000002c38c4b30ea27fffffffffff971b7cab8aff7fffffffffffa74e1967a071 <|
  consChunk 288 0x7fffffffffffe194684ca02a800000000000147188ff9a467fffffffffffc0eb6f125538 <|
  consChunk 288 0x80000000000001c9030bbac17fffffffffffe757c007b2178000000000002353307b4fb6 <|
  consChunk 288 0x7fffffffffffebf18ca1e3df7ffffffffffff5c082dd0036800000000000131f74ce0361 <|
  consChunk 288 0x7ffffffffffffe3aa556d00c80000000000009bc41b672b0800000000000057a2c49cfaa <|
  consChunk 288 0x7ffffffffffff9770d1700d48000000000001139aae51b427ffffffffffff9b2e2143720 <|
  consChunk 288 0x7ffffffffffff2ec0c1b22ca7ffffffffffffe69b7fe4cd57ffffffffffffcb6decc6025 <|
  consChunk 288 0x80000000013cf9eba00f2b408000000001b3e06ba0f660ff7ffffffffffffcb99eb4c5ad <|
  consChunk 288 0x80000000004f959eab782958800000000073295cb1c5311880000000009f62ca0d73aaef <|
  consChunk 288 0x80000000002f0350df336de680000000002a500015e95bad800000000030981fc70c53a1 <|
  consChunk 288 0x800000000012313a9aa7e2688000000000012dcf4903948d800000000004c392d8dd3031 <|
  consChunk 288 0x8000000000047b1d820f360a80000000000813017436d73e800000000058f3291587c53f <|
  consChunk 288 0x8000000000085e62c6b6d153800000000018d36ed1b6b75f800000000007d6505efc9dc4 <|
  consChunk 288 0x80000000000dbdc4187374e7800000000004097773f3f9798000000000042b6cb91a427b <|
  consChunk 288 0x800000000016fe29e5efc1ba800000000008acf46690468780000000001da2f042cea3db <|
  consChunk 288 0x8000000000002a9b6f73bd3780000000000c8ac9726b43738000000000079fa33d70a77c <|
  0x80000000000093e502bd678f8000000000040786452fe0998000000000000006735da062

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `981` pass. -/
theorem node0981_first : firstCheck 981 node0981 = true := by
  cega

/-- The fields `13` to `24` of the node `981` pass. -/
theorem node0981_second : fieldsCheck 13 12 981 node0981 = true := by
  cega

/-- The stored value of the node `982`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0982 : ℕ :=
  consChunk 288 0x800000000000667c56be4f498000000000016719c799e7307ffffffffffe6a93106947e2 <|
  consChunk 288 0x8000000000002b1e6078f8427fffffffffff9a258bff766a7fffffffffffa96046a8de0e <|
  consChunk 288 0x7fffffffffffe2929e173d42800000000000140ca4310ac57fffffffffffc2a1b788b240 <|
  consChunk 288 0x80000000000001ffeebf102d7fffffffffffe87b5aec10d680000000000022aac11bdb18 <|
  consChunk 288 0x7fffffffffffece8375b3aa07ffffffffffff5f82205429b80000000000012ece03c50a7 <|
  consChunk 288 0x7ffffffffffffdf4025440bc800000000000099f8d10a9a780000000000005592207947d <|
  consChunk 288 0x7ffffffffffff9a352edae8c80000000000010735e5070557ffffffffffff9cf66d6ec1a <|
  consChunk 288 0x7ffffffffffff362cf05450c7ffffffffffffe9b230b2af47ffffffffffffca43944c8e4 <|
  consChunk 288 0x800000000134155db269f51e8000000001a86714813233a67ffffffffffffcf000e6b18d <|
  consChunk 288 0x80000000004df855e059f1478000000000702928a95d66b480000000009adc829d24205b <|
  consChunk 288 0x80000000002d53ed9273692480000000002a336b1f759817800000000030105daa45cb5a <|
  consChunk 288 0x8000000000108c1e45a2fafc8000000000014f22e000bdbf800000000005064f79160097 <|
  consChunk 288 0x8000000000045037bed3a0708000000000086e503fe097e7800000000056008b05026629 <|
  consChunk 288 0x800000000007eec02ad733b98000000000185ec07463defc800000000006ce2bb07eb1f7 <|
  consChunk 288 0x80000000000ca223fe181166800000000003da62d4c46f4b80000000000408f4dbf09817 <|
  consChunk 288 0x800000000016de0a08162cf4800000000008328ed85ebfb580000000001cf26d9ddb7124 <|
  consChunk 288 0x8000000000002975546c1a7680000000000ca9a55e0f4b66800000000007509f61842204 <|
  0x80000000000091f278247296800000000003f2500b636f2c80000000000000064f9270a0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `982` pass. -/
theorem node0982_first : firstCheck 982 node0982 = true := by
  cega

/-- The fields `13` to `24` of the node `982` pass. -/
theorem node0982_second : fieldsCheck 13 12 982 node0982 = true := by
  cega

/-- The stored value of the node `983`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0983 : ℕ :=
  consChunk 288 0x80000000000063441552f97e8000000000015dbbcdfc32fa7ffffffffffe7652e9a3ac8b <|
  consChunk 288 0x8000000000002a0674e1c29a7fffffffffff9d2a75ef6fc97fffffffffffab73054087bc <|
  consChunk 288 0x7fffffffffffe38a2a3616dd80000000000013a5607ac10d7fffffffffffc4580c86f40b <|
  consChunk 288 0x8000000000000234770daaa27fffffffffffe99459ae622180000000000021fbf45de397 <|
  consChunk 288 0x7fffffffffffedd67af0567d7ffffffffffff62ff327b1c980000000000012b2f6f1dfc7 <|
  consChunk 288 0x7ffffffffffffdb3cf656d1e8000000000000981bfa67eed8000000000000536088be3a1 <|
  consChunk 288 0x7ffffffffffff9d1b45548a38000000000000fb163149cac7ffffffffffff9ec4a5e5b20 <|
  consChunk 288 0x7ffffffffffff3d9c22997137ffffffffffffec88898eed27ffffffffffffc9226d609d0 <|
  consChunk 288 0x80000000012b10ba7117774c80000000019cbde46305df417ffffffffffffd24b122d70e <|
  consChunk 288 0x80000000004c41d3883b639980000000006d1239dddaef30800000000096441ddde4ccb7 <|
  consChunk 288 0x80000000002baef5234a0a9c800000000029ffaaf099b8d680000000002f708d397849f5 <|
  consChunk 288 0x80000000000f050ed2e390be8000000000017687eed8b310800000000005455055c5049b <|
  consChunk 288 0x80000000000424fcae61a197800000000008cb649619bcd3800000000053037bfa028a23 <|
  consChunk 288 0x8000000000077f5036e2c9d6800000000017e0b0c2306298800000000005dbe0b22f559e <|
  consChunk 288 0x80000000000b8efee586c806800000000003ab6a99d4f6a1800000000003ef5ea78ac1f5 <|
  consChunk 288 0x800000000016b1d7e7ab4949800000000007b6602cea5a7b80000000001c35150efe6adc <|
  consChunk 288 0x8000000000002850b9f5c6bb80000000000cc13390ed5bc8800000000006fc76d6bdb954 <|
  0x8000000000008feee759a29f800000000003dd17765c022980000000000000062bda7b4f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `983` pass. -/
theorem node0983_first : firstCheck 983 node0983 = true := by
  cega

/-- The fields `13` to `24` of the node `983` pass. -/
theorem node0983_second : fieldsCheck 13 12 983 node0983 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
