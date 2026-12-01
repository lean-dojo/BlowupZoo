/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0611
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4984` to `4991` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4984` to `4991`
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

* `node4984` to `node4991`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4984_first`, `_second` to `node4991_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4984`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4984 : ℕ :=
  consChunk 288 0x80000000000533c5106861c98000000000096826e20043de7ffffffffff946bfe794235b <|
  consChunk 288 0x8000000000021eb6579fac0f7ffffffffffc9702976a02437ffffffffffcb4312c548fa6 <|
  consChunk 288 0x7ffffffffffe987eb089af62800000000000b2c1f11fafdb7ffffffffffe0bfd162a1906 <|
  consChunk 288 0x8000000000004afae77ddaec7fffffffffff12b59c2a5e7b8000000000011eb5108021ed <|
  consChunk 288 0x7fffffffffff5b0d7fb7d0927fffffffffff93894426788c8000000000009ca325bcd125 <|
  consChunk 288 0x7fffffffffffdfad12b7387480000000000078c4a6d1a7df8000000000001841928b4025 <|
  consChunk 288 0x7fffffffffffe01c53b6854f8000000000006e1acfc030e07fffffffffffb91b162282e5 <|
  consChunk 288 0x7fffffffffffb46bc2bc6d897ffffffffffff0a49d2042007fffffffffffb2e4b133bc4f <|
  consChunk 288 0x800000315994fdcc7a922530800000138723e3d1429a2b007ffffffffffffd0ffd7d16d9 <|
  consChunk 288 0x80000006f801fa1aa53d23ec80000007724e1c6bc91b3fb280000012e9cdf4b83935d5c4 <|
  consChunk 288 0x8000000060989c05c95f1270800000022eaee3a830ccb6af800000035d4f4089ff40615f <|
  consChunk 288 0x800000008b29417a2a01a74380000000c3468db5e09dac2e800000016ad9c3a4976353fa <|
  consChunk 288 0x8000000020f76ef207cc0b568000000037a3b7ee00e04b61800000001a17b478b0ecb47d <|
  consChunk 288 0x800000002a6618c8835b034380000000009bcd95c53364168000000040150146291c9f5e <|
  consChunk 288 0x8000000018869e9675e6df2a800000000e926080bead8cdc8000000003012e840aad3c70 <|
  consChunk 288 0x8000000000fd899457650bad80000000135244ad797cfae2800000000160e11e76dcaa55 <|
  consChunk 288 0x8000000000003a5ff176aace80000000000884433dbf5588800000000b666739e0a0bcd3 <|
  0x800000000020f13803f0e61280000000001f79e45715afc880000000000000082bebad19

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4984` pass. -/
theorem node4984_first : firstCheck 4984 node4984 = true := by
  cega

/-- The fields `13` to `24` of the node `4984` pass. -/
theorem node4984_second : fieldsCheck 13 12 4984 node4984 = true := by
  cega

/-- The stored value of the node `4985`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4985 : ℕ :=
  consChunk 288 0x800000000004cad61b7ee31c800000000008baab05b550617ffffffffff9b393acc4f759 <|
  consChunk 288 0x800000000001f192f9b6bf087ffffffffffcd6dfdbd293fd7ffffffffffcf72059357ab5 <|
  consChunk 288 0x7ffffffffffeb60216b74819800000000000a3795c482edb7ffffffffffe2f4e2c5d56cb <|
  consChunk 288 0x80000000000042a2ff7452567fffffffffff2509f1339cbd8000000000010a093882afc2 <|
  consChunk 288 0x7fffffffffff679dd8ed10817fffffffffff9c69d63a3de2800000000000922bbd910381 <|
  consChunk 288 0x7fffffffffffe1bab3073e188000000000006ebca655dba080000000000017d54ce789a1 <|
  consChunk 288 0x7fffffffffffe134cd53b8588000000000006693c81ee2997fffffffffffbf05c732f3d2 <|
  consChunk 288 0x7fffffffffffb952dd533d4e7ffffffffffff2a890bb1e297fffffffffffb9bb6084459f <|
  consChunk 288 0x800000308ba76d9663ded090800000138294ee576d9832147ffffffffffffd51ed083cc4 <|
  consChunk 288 0x80000006db8e85a80b8841708000000744eea9ac7da705cc8000001280de7b4f37d64820 <|
  consChunk 288 0x800000005d4014fea9e09e3e8000000227bbb3e6d07b47b38000000345bec926e1ac3d18 <|
  consChunk 288 0x8000000088d3b23380fe15cf80000000c0139aee7a6ac97a80000001619ffb3dcddf93bf <|
  consChunk 288 0x800000002001bd8086e695e9800000003744f1b84ade2f2080000000186cc9c25caaa9bd <|
  consChunk 288 0x8000000029240b2538627f1f8000000000adefee6d977875800000003efdd23221f2dda8 <|
  consChunk 288 0x80000000185e770b4b6b4bd5800000000e19cecd1de57dea8000000002ff992e1c4ac471 <|
  consChunk 288 0x8000000000e6c12abe6db0d68000000012ab6e45743b914980000000017adc833be01c28 <|
  consChunk 288 0x8000000000003913e81a8d8d800000000008ec884017533c800000000b56a8cb00462791 <|
  0x800000000020cc6e4023218f80000000001f3c18552bc4e380000000000000080d0e9aa8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4985` pass. -/
theorem node4985_first : firstCheck 4985 node4985 = true := by
  cega

/-- The fields `13` to `24` of the node `4985` pass. -/
theorem node4985_second : fieldsCheck 13 12 4985 node4985 = true := by
  cega

/-- The stored value of the node `4986`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4986 : ℕ :=
  consChunk 288 0x8000000000046420b8911ea4800000000008101c8e4c89897ffffffffffa1fefb906252d <|
  consChunk 288 0x800000000001c5a3bac5f8a27ffffffffffd15b697af4a1e7ffffffffffd387c6ee6b752 <|
  consChunk 288 0x7ffffffffffed2c9f34582ae80000000000094b102d6871f7ffffffffffe522bc5f1547d <|
  consChunk 288 0x8000000000003ac79c1a15827fffffffffff37111de00e1a800000000000f5b57b0730b3 <|
  consChunk 288 0x7fffffffffff73fbd4ef9fb97fffffffffffa50a4f4b4c2280000000000087c9a24e242a <|
  consChunk 288 0x7fffffffffffe3c37aa4daa780000000000065007a93246a80000000000017416741bd2e <|
  consChunk 288 0x7fffffffffffe26f69d266ba8000000000005f14e5c9c2647fffffffffffc4c1375107fe <|
  consChunk 288 0x7fffffffffffbe36f828085e7ffffffffffff48b33b285697fffffffffffc0552eee2a28 <|
  consChunk 288 0x8000002f6e3dcce645bcc0508000001358d95606d44d5dec7ffffffffffffd90453d1360 <|
  consChunk 288 0x80000006b48f41597bac4469800000070cd96d9d1c30d14080000011fddf5600fba604ac <|
  consChunk 288 0x80000000597073228715686b800000021d6086eb16c6486d8000000329a4366b96c41eeb <|
  consChunk 288 0x8000000085a45cccb791296e80000000bbbde7ddcd6abce580000001566e6e0f547abd60 <|
  consChunk 288 0x800000001ee1629800f570ec80000000368e38f23bc008cc8000000016b66cced1aea290 <|
  consChunk 288 0x8000000027ab5935be7754758000000000c00bd691244bca800000003d816411762284f3 <|
  consChunk 288 0x80000000180bd2e172d48daf800000000d8fbfdb867472798000000002f9ee8dc2f43963 <|
  consChunk 288 0x8000000000d0299ba679d0868000000011ed4d2c8c2a2b28800000000192cd0931a5a409 <|
  consChunk 288 0x80000000000037cc98bc43c680000000000969d65fda105e800000000b342abf62ff0131 <|
  0x800000000020871a808bfc8d80000000001edee6ae82e3f78000000000000007ed8e7ab9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4986` pass. -/
theorem node4986_first : firstCheck 4986 node4986 = true := by
  cega

/-- The fields `13` to `24` of the node `4986` pass. -/
theorem node4986_second : fieldsCheck 13 12 4986 node4986 = true := by
  cega

/-- The stored value of the node `4987`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4987 : ℕ :=
  consChunk 288 0x8000000000040069a368bc3c80000000000769dbe66a65077ffffffffffa8ad3cebc3da9 <|
  consChunk 288 0x8000000000019b39551d12687ffffffffffd5306af363dbb7ffffffffffd77c8153eeef4 <|
  consChunk 288 0x7ffffffffffeeea04be60aa48000000000008681f15e41e37ffffffffffe744c4569eeac <|
  consChunk 288 0x8000000000003371070860607fffffffffff48a5bab58e42800000000000e1e2f55cf88e <|
  consChunk 288 0x7fffffffffff800da892991e7fffffffffffad5b5dab85028000000000007d93c216f05b <|
  consChunk 288 0x7fffffffffffe5c3375048458000000000005ba1530369f2800000000000168a8c3dab00 <|
  consChunk 288 0x7fffffffffffe3c68287f05380000000000057af8fdbbad57fffffffffffca43bb18c0c8 <|
  consChunk 288 0x7fffffffffffc30cefa2a36e7ffffffffffff64a5fe47bb17fffffffffffc6a7199ab3bd <|
  consChunk 288 0x8000002e07e1770fce8c0a98800000130ba3b731482d70e07ffffffffffffdca654d277c <|
  consChunk 288 0x8000000683dcc4b8e1b3d2ca80000006cb2c6e39c5bb83a780000011635850aff7885d3c <|
  consChunk 288 0x80000000553b14eeb70d445a800000020fdad9718069d62d800000030986b32b8145bc84 <|
  consChunk 288 0x8000000081acf1f11b4b6d3980000000b65d46914df1abec80000001497c2bb4df120250 <|
  consChunk 288 0x800000001d9baffb5b5eb2338000000035846097e1dc02ae8000000014faa5b7793069ad <|
  consChunk 288 0x80000000260304a98001926f8000000000d1b2b3972e6cda800000003ba7f2219d04dfef <|
  consChunk 288 0x800000001790de85159adea0800000000cf6a33333c197438000000002f059676700b088 <|
  consChunk 288 0x8000000000ba1d3c52f68c4080000000111b552a796ca4e48000000001a83a736ed52209 <|
  consChunk 288 0x8000000000003689c1244d04800000000009fcc760749d99800000000affc9fadccedcc6 <|
  0x80000000002022e521e6679a80000000001e64046d1831368000000000000007cd5d86bf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4987` pass. -/
theorem node4987_first : firstCheck 4987 node4987 = true := by
  cega

/-- The fields `13` to `24` of the node `4987` pass. -/
theorem node4987_second : fieldsCheck 13 12 4987 node4987 = true := by
  cega

/-- The stored value of the node `4988`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4988 : ℕ :=
  consChunk 288 0x800000000003a05ecd546973800000000006c922ff1014147ffffffffffaf3566efd8112 <|
  consChunk 288 0x800000000001729a1978ff1d7ffffffffffd8e5da2e7767a7ffffffffffdb49542fe1ae5 <|
  consChunk 288 0x7fffffffffff0955db5a090d800000000000790182103c177ffffffffffe956d6f778de0 <|
  consChunk 288 0x8000000000002ca5357333e77fffffffffff59a650ceff92800000000000ceb6516a8c09 <|
  consChunk 288 0x7fffffffffff8bbc3533c2f17fffffffffffb54fc0aca119800000000000739eefea30d7 <|
  consChunk 288 0x7fffffffffffe7b61a5babe780000000000052adf9a12f2c80000000000015b59696bedb <|
  consChunk 288 0x7fffffffffffe5345f7d05398000000000005073bb6a5bd87fffffffffffcf850c76ed6f <|
  consChunk 288 0x7fffffffffffc7ca7e65cd5d7ffffffffffff7e49bc850787fffffffffffcca7d5f6524a <|
  consChunk 288 0x8000002c60366de4ba63cdc0800000129d4a136892199e347ffffffffffffdffd11b374a <|
  consChunk 288 0x800000064a73cba6237f403a8000000681261f96bea802ee80000010b41fe1d6cf0a940c <|
  consChunk 288 0x8000000050b25a00a7b1b81180000001ff7478c8934cbdf380000002e5f9e4a41ec26feb <|
  consChunk 288 0x800000007d0226bcb650004380000000b00d54abb7f1f2ac800000013b05f9c5a49b2520 <|
  consChunk 288 0x800000001c3662c52f6164ac80000000342d895c79ad7a6880000000133f3596223e805e <|
  consChunk 288 0x80000000243292517093edc78000000000e27c6ad211f6b380000000397b2454dbc1fb7a <|
  consChunk 288 0x8000000016f07a70952f57c1800000000c510dc6d09fa5338000000002e3126c6cf2746e <|
  consChunk 288 0x8000000000a4ed1188c7b3f4800000001039261a60c293818000000001babd5f6791eb0c <|
  consChunk 288 0x800000000000354b1360d9fb80000000000aa53af26a0282800000000abab142dbcb4215 <|
  0x80000000001fa1a6ad65247280000000001dcd5ad7a476968000000000000007ac83a582

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4988` pass. -/
theorem node4988_first : firstCheck 4988 node4988 = true := by
  cega

/-- The fields `13` to `24` of the node `4988` pass. -/
theorem node4988_second : fieldsCheck 13 12 4988 node4988 = true := by
  cega

/-- The stored value of the node `4989`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4989 : ℕ :=
  consChunk 288 0x8000000000034495c74290178000000000062f0230c4103e7ffffffffffb58a78437ea0e <|
  consChunk 288 0x8000000000014c0158353db27ffffffffffdc757b05192e57ffffffffffdee863952b393 <|
  consChunk 288 0x7fffffffffff22c27acc4a488000000000006c4136a626997ffffffffffeb5551830f58c <|
  consChunk 288 0x8000000000002667d1ee3b987fffffffffff69f5b10b570b800000000000bc4f6be4f27a <|
  consChunk 288 0x7fffffffffff96f34653b8f87fffffffffffbcdc630d913980000000000069fdab14177e <|
  consChunk 288 0x7fffffffffffe998c193635d8000000000004a32b7bb7d5580000000000014c778b2d365 <|
  consChunk 288 0x7fffffffffffe6b35286f52e800000000000496fba6d12007fffffffffffd47e592fa320 <|
  consChunk 288 0x7fffffffffffcc665de7c14e7ffffffffffff9591713c5c77fffffffffffd24fdecd8db1 <|
  consChunk 288 0x8000002a7fbface32922b8e88000001210af82699598c5f47ffffffffffffe3031c4e13a <|
  consChunk 288 0x80000006096dc4a1ea142b7280000006301c8051869338408000000ff347382c936d1200 <|
  consChunk 288 0x800000004be92add70c04ee680000001ec8143801c757ecf80000002bf99f4c351ead2aa <|
  consChunk 288 0x8000000077bb17274a4f2f5b80000000a8ecaf43db1bff4b800000012b4cab9d0ae91f90 <|
  consChunk 288 0x800000001ab77c6f069caca0800000003290f08be7f87484800000001189791b79d79a8c <|
  consChunk 288 0x800000002241d79e9212c0778000000000f209fdf860b920800000003705c574860a0399 <|
  consChunk 288 0x80000000162e22b6533acfac800000000ba1a90847bf72968000000002d25eb10f538c99 <|
  consChunk 288 0x800000000090deffaff537d1800000000f4a744f7265f4fb8000000001ca01a94e4bf394 <|
  consChunk 288 0x800000000000341039770e1e80000000000b624b050dd616800000000a664fac9fbc73d1 <|
  0x80000000001f0564f26bf99c80000000001d1db03276f8fe80000000000000078b251f4b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4989` pass. -/
theorem node4989_first : firstCheck 4989 node4989 = true := by
  cega

/-- The fields `13` to `24` of the node `4989` pass. -/
theorem node4989_second : fieldsCheck 13 12 4989 node4989 = true := by
  cega

/-- The stored value of the node `4990`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4990 : ℕ :=
  consChunk 288 0x800000000002ed8abfbfaeab8000000000059c5e2275cb0d7ffffffffffbba1262ac728a <|
  consChunk 288 0x800000000001279f0c5501437ffffffffffdfda09725a42a7ffffffffffe254e1c5f37a4 <|
  consChunk 288 0x7fffffffffff3ac5603c27fd800000000000604ea8dc745f7ffffffffffed3d19db6764f <|
  consChunk 288 0x80000000000020ba524c60907fffffffffff797b3068d3d9800000000000aac917fc39fd <|
  consChunk 288 0x7fffffffffffa1a1bcc2d42c7fffffffffffc3f8687ab03580000000000060bff535bfce <|
  consChunk 288 0x7fffffffffffeb683dd08fd88000000000004239497ccc5680000000000013c52498b20c <|
  consChunk 288 0x7fffffffffffe83dd132df7080000000000042b0159046f37fffffffffffd92a48e2b365 <|
  consChunk 288 0x7fffffffffffd0d8605d487d7ffffffffffffaa7a38eeefb7fffffffffffd79977458d71 <|
  consChunk 288 0x800000286f9f9a139bd2308880000011692aba0e4efe72cc7ffffffffffffe5b5520c643 <|
  consChunk 288 0x80000005c1f8e1f81b5e6cf180000005d973eb6454fc27bc8000000f240581d36e85d768 <|
  consChunk 288 0x8000000046f2821dd95c5fcd80000001d75cba1be0537afb8000000297078a05f66588ea <|
  consChunk 288 0x8000000071f09d394846cad080000000a11c1a1c8708c3ac800000011a936ec8a87b6cfa <|
  consChunk 288 0x8000000019251bb28be69e7c8000000030b6b918a68657ca800000000fde4f8a141a638d <|
  consChunk 288 0x800000002038c840e61fdf7580000000010007c710cab94480000000345373c83a686f33 <|
  consChunk 288 0x80000000154dd2d734cab28f800000000aeb223903853c4b8000000002be8de57973d7ec <|
  consChunk 288 0x80000000007e2c79709c179c800000000e52f1a12fde01ba8000000001d5c8233913379e <|
  consChunk 288 0x80000000000032d8d918d77f80000000000c3248a3a08aa1800000000a044d5fc3971bdd <|
  0x80000000001e504b7a71d28c80000000001c59a09d64a4d98000000000000007694ac330

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4990` pass. -/
theorem node4990_first : firstCheck 4990 node4990 = true := by
  cega

/-- The fields `13` to `24` of the node `4990` pass. -/
theorem node4990_second : fieldsCheck 13 12 4990 node4990 = true := by
  cega

/-- The stored value of the node `4991`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4991 : ℕ :=
  consChunk 288 0x8000000000029ba0166a685f80000000000511eebb733f4a7ffffffffffc16ff16bf039c <|
  consChunk 288 0x8000000000010597c835fc517ffffffffffe30f400acb6ed7ffffffffffe58b12847434f <|
  consChunk 288 0x7fffffffffff514531ee892280000000000055339111ad527ffffffffffef0ba2ee51a08 <|
  consChunk 288 0x8000000000001b9c18815fef7fffffffffff8822c8f1c5a88000000000009a3900e96dd9 <|
  consChunk 288 0x7fffffffffffabb9a6ec06d07fffffffffffca9d2e34be6380000000000057f33760322d <|
  consChunk 288 0x7fffffffffffed221733fb9d8000000000003ac8dfe8568780000000000012b374f9e007 <|
  consChunk 288 0x7fffffffffffe9ce8cc871978000000000003c3f71920ad17fffffffffffdd84fab064e3 <|
  consChunk 288 0x7fffffffffffd519837bdebc7ffffffffffffbd0aa66c3c87fffffffffffdc80a4047395 <|
  consChunk 288 0x800000263956e462ef308a6080000010aa6a6a37b66ec8f07ffffffffffffe812c4c5f27 <|
  consChunk 288 0x80000005754ff48bc7b52cb2800000057e95efda0108d14d8000000e49a320ffb61986a6 <|
  consChunk 288 0x8000000041e0fad46a23fe6280000001c067756958b7fd53800000026ce3cf2ce03b180f <|
  consChunk 288 0x800000006bbca2dc545b31f68000000098bda1626c5c752080000001091e1a86971d3157 <|
  consChunk 288 0x800000001785569ada00f6b9800000002ea7b0a3944e56d8800000000e4206a76e23958a <|
  consChunk 288 0x800000001e1f45833267757180000000010c2f42c120321c8000000031704f03e75d4b58 <|
  consChunk 288 0x800000001453e6ebfcf68ba7800000000a301a84a69854848000000002a7f8591d811ab4 <|
  consChunk 288 0x80000000006d01b652e8b105800000000d5637d3324fba738000000001dde7941c129832 <|
  consChunk 288 0x80000000000031a49745508a80000000000d12c1a41958fb8000000009967f18dec484a4 <|
  0x80000000001d84a57468a34280000000001b82ae6c217fec800000000000000746f8cd36

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4991` pass. -/
theorem node4991_first : firstCheck 4991 node4991 = true := by
  cega

/-- The fields `13` to `24` of the node `4991` pass. -/
theorem node4991_second : fieldsCheck 13 12 4991 node4991 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
