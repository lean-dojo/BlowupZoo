/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0960
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7776` to `7783` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7776` to `7783`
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

* `node7776` to `node7783`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7776_first`, `_second` to `node7783_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7776`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7776 : ℕ :=
  consChunk 288 0x7ffffffffffffff2d80dbd5d7fffffffffffffeacd233883800000000000001d5b38bc70 <|
  consChunk 288 0x800000000000001e33bef79f7fffffffffffffea300ee76c7ffffffffffffff99a5aa8b9 <|
  consChunk 288 0x7fffffffffffffebdb0331f3800000000000000a398665af7fffffffffffffe42441e051 <|
  consChunk 288 0x7fffffffffffffffdbe892497ffffffffffffffcf0357d54800000000000000a1b081c80 <|
  consChunk 288 0x7ffffffffffffffe6e392a5c7ffffffffffffff9142bb9fc800000000000000053f6b946 <|
  consChunk 288 0x7ffffffffffffffe272222868000000000000004a2433b1a80000000000000023e359049 <|
  consChunk 288 0x80000000000000009d3c51cd800000000000000621b8fbe97ffffffffffffffc542e88e8 <|
  consChunk 288 0x7ffffffffffffffc9b5019a18000000000000001cf66c4ba7ffffffffffffff954642627 <|
  consChunk 288 0x80000003c590a14f9271627180000003a4f8c82d57f14e2f7ffffffffffffffe863ccd8a <|
  consChunk 288 0x800000015c610b16dad70cf0800000020a9eda49e08ad615800000032657267a66cc6e03 <|
  consChunk 288 0x800000000dfe5b0d84584c58800000008041ac090c62ec8380000000e6f53b81f169b565 <|
  consChunk 288 0x800000001534b284c3afa108800000002a100a3a93faf3ac800000004d355ef8b3e77a74 <|
  consChunk 288 0x80000000045fa75ddbe72ecf800000000c181f24daee50788000000006b53916611f03db <|
  consChunk 288 0x800000000a0aa0d208d6d62580000000004c97e0ca36bf4a800000000a8b385ae7984265 <|
  consChunk 288 0x8000000004bbf537b2783f0a8000000005ca1f19552d792380000000016a4ea948812b36 <|
  consChunk 288 0x800000000043a0335b1cd0aa8000000005d1dfb9fb42b8e280000000008ff3717c7ccd48 <|
  consChunk 288 0x800000000000000020739a0980000000001f6a7353ace4a78000000002dfb01179feae3c <|
  0x800000000007602139ed1a0b8000000000075f8a9b84764e8000000000000000027620c3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7776` pass. -/
theorem node7776_first : firstCheck 7776 node7776 = true := by
  cega

/-- The fields `13` to `24` of the node `7776` pass. -/
theorem node7776_second : fieldsCheck 13 12 7776 node7776 = true := by
  cega

/-- The stored value of the node `7777`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7777 : ℕ :=
  consChunk 288 0x7fffffffffffffefa71ccc647fffffffffffffe7847a8e7f800000000000002076167f36 <|
  consChunk 288 0x800000000000001c6ead9eee7fffffffffffffec7566fcf47ffffffffffffffc542f08c5 <|
  consChunk 288 0x7fffffffffffffec9ab05d3c8000000000000009d8d0dd9d7fffffffffffffe54e86996a <|
  consChunk 288 0x7fffffffffffffffa52959e27ffffffffffffffd51b6e0c080000000000000099fda6ecd <|
  consChunk 288 0x7ffffffffffffffedebbc6e37ffffffffffffff95ecc6de37fffffffffffffffebb6ed73 <|
  consChunk 288 0x7ffffffffffffffe63d2abdc8000000000000004362e2b52800000000000000244c63cd3 <|
  consChunk 288 0x8000000000000000a8575b9e8000000000000005d270ded47ffffffffffffffc8ad7c99e <|
  consChunk 288 0x7ffffffffffffffca53f538a8000000000000001dd3aae247ffffffffffffff986dded15 <|
  consChunk 288 0x80000003be3fc67f7d257514800000039d77ac7b196a94ba7ffffffffffffffe733df0b8 <|
  consChunk 288 0x800000015add29d50d4cbf8f8000000207aaec2cadd09c708000000320e24aa68339a089 <|
  consChunk 288 0x800000000dfa37b79d9d6cfb80000000800bed27af01f78d80000000e6475aecb5bb4f4f <|
  consChunk 288 0x800000001524352e4ca2bc7c8000000029ff9429cf39ee31800000004d2078689eb57cc1 <|
  consChunk 288 0x800000000454b95150a01592800000000c07adc6fc7f7ec98000000006aef8502826cfc2 <|
  consChunk 288 0x8000000009f4e3fc054d8a9380000000004b83e62272a6f5800000000a76ff414d00822b <|
  consChunk 288 0x8000000004b5bcff5c4b4eac8000000005c0d607fd9f1d55800000000167b9eb277b058d <|
  consChunk 288 0x80000000004468fada4613b38000000005d29eef1cf77f728000000000901773dfa40915 <|
  consChunk 288 0x80000000000000002062ad9a800000000020335953e7008a8000000002e4607a44899bf3 <|
  0x8000000000075737e1cd383180000000000756a0f103f8fc80000000000000000274aada

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7777` pass. -/
theorem node7777_first : firstCheck 7777 node7777 = true := by
  cega

/-- The fields `13` to `24` of the node `7777` pass. -/
theorem node7777_second : fieldsCheck 13 12 7777 node7777 = true := by
  cega

/-- The stored value of the node `7778`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7778 : ℕ :=
  consChunk 288 0x7fffffffffffffec7b6167367fffffffffffffe4427bd6ad800000000000002389c3b5a9 <|
  consChunk 288 0x800000000000001aa85007297fffffffffffffeeba6ba3087fffffffffffffff0b6cd1e4 <|
  consChunk 288 0x7fffffffffffffed5b83b68280000000000000097775b1a27fffffffffffffe67a956433 <|
  consChunk 288 0x7fffffffffffffff6f5b23b67ffffffffffffffdb2231dcc800000000000000924cd9f8d <|
  consChunk 288 0x7fffffffffffffff4e37ddfc7ffffffffffffff9a96d60f87fffffffffffffff84e93492 <|
  consChunk 288 0x7ffffffffffffffea0c023208000000000000003ca4ca8bf80000000000000024b323d5e <|
  consChunk 288 0x8000000000000000b2def96b800000000000000581fc716c7ffffffffffffffcc18a9068 <|
  consChunk 288 0x7ffffffffffffffcb0079f048000000000000001ea5acccb7ffffffffffffff9bad8d6b5 <|
  consChunk 288 0x80000003b6e94ad4980434618000000395f363a710ae9add7ffffffffffffffe6082d129 <|
  consChunk 288 0x80000001595324da9cf7b2ab8000000204afcb7fffec769d800000031b65cd272786ae78 <|
  consChunk 288 0x800000000df5da4116803cf2800000007fd3e1d4af5adb1d80000000e594efe43c6d0ff0 <|
  consChunk 288 0x800000001513d73a38a116348000000029ef125113ff4ea6800000004d0ac42e4c6d5af1 <|
  consChunk 288 0x800000000449cded4efa5693800000000bf75f59019efabe8000000006a8c6f593f99c31 <|
  consChunk 288 0x8000000009df000428fd477880000000004a74a08307ac9e800000000a62d4d3de37a060 <|
  consChunk 288 0x8000000004af385ff18415ba8000000005b7557aa46180148000000001651f2f95bec74a <|
  consChunk 288 0x8000000000452b16d57b5fe98000000005d2faafc1e41c3980000000009031868aeacee8 <|
  consChunk 288 0x80000000000000002051988e800000000020fe66e90605168000000002e900cc285bf37a <|
  0x8000000000074e42b8d4cf858000000000074dab766063d1800000000000000002732f36

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7778` pass. -/
theorem node7778_first : firstCheck 7778 node7778 = true := by
  cega

/-- The fields `13` to `24` of the node `7778` pass. -/
theorem node7778_second : fieldsCheck 13 12 7778 node7778 = true := by
  cega

/-- The stored value of the node `7779`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7779 : ℕ :=
  consChunk 288 0x7fffffffffffffe955833cac7fffffffffffffe107d021c8800000000000002695a36e1c <|
  consChunk 288 0x8000000000000018e115fb0c7ffffffffffffff0fe98ea648000000000000001bf7ec8e5 <|
  consChunk 288 0x7fffffffffffffee1d402754800000000000000915902e297fffffffffffffe7a81b93cd <|
  consChunk 288 0x7fffffffffffffff3a968fb07ffffffffffffffe1154f8518000000000000008aa0f046c <|
  consChunk 288 0x7fffffffffffffffbc8151f47ffffffffffffff9f405aa997fffffffffffffff1fb63f3f <|
  consChunk 288 0x7ffffffffffffffeddc98ada80000000000000035ec204688000000000000002516c831e <|
  consChunk 288 0x8000000000000000bcd845068000000000000005307e2a547ffffffffffffffcf83acc81 <|
  consChunk 288 0x7ffffffffffffffcbbaa21998000000000000001f6c790fe7ffffffffffffff9f0437790 <|
  consChunk 288 0x80000003af8db7c1205ae9aa800000038e6c6c264a338b647ffffffffffffffe4e0fbe79 <|
  consChunk 288 0x8000000157c330d1d858b77e8000000201adc87d06b3a1eb8000000315e225cb95c00854 <|
  consChunk 288 0x800000000df144166312cb10800000007f999829109fd2f880000000e4de19e0e2cce646 <|
  consChunk 288 0x8000000015039bf66fffb02a8000000029de898d2dedeb47800000004cf449958ff79224 <|
  consChunk 288 0x80000000043ee5dd02cee5fe800000000be736e8342f7d658000000006a2a628fc6b354e <|
  consChunk 288 0x8000000009c8f997d319c0b48000000000496a020902578c800000000a4ebd75fcccc248 <|
  consChunk 288 0x8000000004a86a7cf0f4ca0d8000000005ad9ebf77eb22518000000001628092af04385c <|
  consChunk 288 0x800000000045e631b84c997f8000000005d2f1eb0232d9b480000000009041bcda622015 <|
  consChunk 288 0x800000000000000020405927800000000021cb382abea3068000000002ed8edba3ea62b7 <|
  0x8000000000074541e7cedf9780000000000744aa546bfbf680000000000000000271ade8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7779` pass. -/
theorem node7779_first : firstCheck 7779 node7779 = true := by
  cega

/-- The fields `13` to `24` of the node `7779` pass. -/
theorem node7779_second : fieldsCheck 13 12 7779 node7779 = true := by
  cega

/-- The stored value of the node `7780`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7780 : ℕ :=
  consChunk 288 0x7fffffffffffffe6363f9eb97fffffffffffffddd537445280000000000000299902b850 <|
  consChunk 288 0x8000000000000017197e8ebd7ffffffffffffff3415a2eab80000000000000046fbd0fd0 <|
  consChunk 288 0x7fffffffffffffeedf9d1f648000000000000008b34029d67fffffffffffffe8d6b978eb <|
  consChunk 288 0x7fffffffffffffff06f856da7ffffffffffffffe6f204f4680000000000000082fd549e8 <|
  consChunk 288 0x8000000000000000296727447ffffffffffffffa3e8b47097ffffffffffffffebc4c33f6 <|
  consChunk 288 0x7fffffffffffffff1aca84818000000000000002f3b53a0680000000000000025766cf7b <|
  consChunk 288 0x8000000000000000c6499cfe8000000000000004de1ccb9c7ffffffffffffffd2edb1960 <|
  consChunk 288 0x7ffffffffffffffcc82546e980000000000000020282f4e37ffffffffffffffa27089811 <|
  consChunk 288 0x80000003a82da251ee3642f68000000386e34f1dbb32bf937ffffffffffffffe3be7f77c <|
  consChunk 288 0x80000001562d8809de475a6680000001fea53afa63f79f33800000031057d6e10be2a990 <|
  consChunk 288 0x800000000dec76d74d945fd4800000007f5d2022ff89478580000000e422fc43f2f8ef73 <|
  consChunk 288 0x8000000014f3866cd5c4057d8000000029cdfe8a3eb79a65800000004cdd107b6ebea728 <|
  consChunk 288 0x80000000043401e3b724d633800000000bd737503faf15b780000000069c96dc45ac1d99 <|
  consChunk 288 0x8000000009b2d598295a4ed580000000004863f6076e8e6f800000000a3abd792d33acd5 <|
  consChunk 288 0x8000000004a156d8149349898000000005a3b34562be04c680000000015fe036bab1bf4b <|
  consChunk 288 0x8000000000469a1967bc966f8000000005d283dda7f1c50280000000009048414c2ac2ce <|
  consChunk 288 0x8000000000000000202eedb9800000000022997a7f08dbe38000000002f2087c0b145921 <|
  0x8000000000073c359aa56b528000000000073b9db717f4f6800000000000000002702704

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7780` pass. -/
theorem node7780_first : firstCheck 7780 node7780 = true := by
  cega

/-- The fields `13` to `24` of the node `7780` pass. -/
theorem node7780_second : fieldsCheck 13 12 7780 node7780 = true := by
  cega

/-- The stored value of the node `7781`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7781 : ℕ :=
  consChunk 288 0x7fffffffffffffe31e4ae4f47fffffffffffffdaab67a1e4800000000000002c93379df4 <|
  consChunk 288 0x8000000000000015520333887ffffffffffffff582214f4380000000000000071b876343 <|
  consChunk 288 0x7fffffffffffffefa25655a0800000000000000850a3e23a7fffffffffffffea06140614 <|
  consChunk 288 0x7ffffffffffffffed49af0b57ffffffffffffffecb5c7b698000000000000007b653246e <|
  consChunk 288 0x800000000000000094bb16b17ffffffffffffffa88f47abf7ffffffffffffffe5ad60bc0 <|
  consChunk 288 0x7fffffffffffffff57a0170e8000000000000002894bb1ae80000000000000025d13b367 <|
  consChunk 288 0x8000000000000000cf39337680000000000000048afe1e007ffffffffffffffd655e6aaa <|
  consChunk 288 0x7ffffffffffffffcd5779efa80000000000000020d8ed25c7ffffffffffffffa5f134a74 <|
  consChunk 288 0x80000003a0c9957c350562d5800000037f588c79e97e62827ffffffffffffffe2a0f0299 <|
  consChunk 288 0x8000000154925ffc378f296480000001fb9674500ae2f612800000030ac759a844115978 <|
  consChunk 288 0x800000000de773d3e311bd0e800000007f1e871efb99e44980000000e363b6b28554ff5c <|
  consChunk 288 0x8000000014e398a63bfd1f408000000029bd745262ab19c1800000004cc51e8d8c5c6208 <|
  consChunk 288 0x80000000042922c3b3ea0fe5800000000bc762b197fcb9d08000000006969998adf045c1 <|
  consChunk 288 0x80000000099c98a655387e798000000000476265b7c7f2b4800000000a26d8905f5a73bd <|
  consChunk 288 0x80000000049a00f0884e20c280000000059994814d5d0c2580000000015d401349c2af89 <|
  consChunk 288 0x80000000004746b2441205208000000005d1afd637385208800000000090454d1476bf04 <|
  consChunk 288 0x8000000000000000201d54a180000000002368e57e7356008000000002f66b66c72b105e <|
  0x800000000007331dfd23f2298000000000073285ca36ea1a8000000000000000026e9a9a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7781` pass. -/
theorem node7781_first : firstCheck 7781 node7781 = true := by
  cega

/-- The fields `13` to `24` of the node `7781` pass. -/
theorem node7781_second : fieldsCheck 13 12 7781 node7781 = true := by
  cega

/-- The stored value of the node `7782`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7782 : ℕ :=
  consChunk 288 0x7fffffffffffffe00e33afb37fffffffffffffd78aefeff3800000000000002f83be3bc6 <|
  consChunk 288 0x80000000000000138b041d567ffffffffffffff7c07c75778000000000000009c25db81d <|
  consChunk 288 0x7ffffffffffffff0653a84da8000000000000007edd23c217fffffffffffffeb35e55430 <|
  consChunk 288 0x7ffffffffffffffea390a3f67fffffffffffffff25edff0380000000000000073daadf33 <|
  consChunk 288 0x8000000000000000fe58a04c7ffffffffffffffad339244b7ffffffffffffffdfb738106 <|
  consChunk 288 0x7fffffffffffffff942d22b780000000000000021fa4553e800000000000000262686805 <|
  consChunk 288 0x8000000000000000d7abba4c8000000000000004374202f67ffffffffffffffd9bb9a34a <|
  consChunk 288 0x7ffffffffffffffce3a292ee800000000000000217eb59287ffffffffffffffa9852c1e9 <|
  consChunk 288 0x800000039961fea7f55652598000000377cc890c9aca47ef7ffffffffffffffe1889ebbb <|
  consChunk 288 0x8000000152f1dfec9e76b2b380000001f881b2b67312dff58000000305310cd5335c0ea4 <|
  consChunk 288 0x800000000de23b99da9fadb7800000007eddd3dfb7d07f5280000000e2a05e45ac3b733a <|
  consChunk 288 0x8000000014d3d3252538cbdd8000000029aceb3162b8f2a9800000004cac74f9be39cb97 <|
  consChunk 288 0x80000000041e49252710926e800000000bb7ba115e9b0fff800000000690ae5e2288321d <|
  consChunk 288 0x80000000098646bd3820fd2a800000000046653db8bb7a6e800000000a1311643bf5fe86 <|
  consChunk 288 0x8000000004926bea3844295980000000058f43d37ba51b2180000000015aa1ceac8c3de5 <|
  consChunk 288 0x800000000047ebe5e82950ab8000000005d074fca2d79434800000000090391d91db6fa9 <|
  consChunk 288 0x8000000000000000200b8c4c800000000024392fedbb63a68000000002fab524588e538a <|
  0x80000000000729fb3661520e8000000000072962b4e6c07e8000000000000000026d08bd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7782` pass. -/
theorem node7782_first : firstCheck 7782 node7782 = true := by
  cega

/-- The fields `13` to `24` of the node `7782` pass. -/
theorem node7782_second : fieldsCheck 13 12 7782 node7782 = true := by
  cega

/-- The stored value of the node `7783`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7783 : ℕ :=
  consChunk 288 0x7fffffffffffffdd064e56487fffffffffffffd474218e9980000000000000326a4d9cd5 <|
  consChunk 288 0x8000000000000011c4ba454c7ffffffffffffff9fc25a314800000000000000c63f1d5ae <|
  consChunk 288 0x7ffffffffffffff12835e7df80000000000000078ad6aa407fffffffffffffec66086818 <|
  consChunk 288 0x7ffffffffffffffe73df50887fffffffffffffff7ecd65c98000000000000006c5e584ce <|
  consChunk 288 0x8000000000000001662a12ec7ffffffffffffffb1d53b3537ffffffffffffffd9e3355aa <|
  consChunk 288 0x7fffffffffffffffd05d88db8000000000000001b6d40c318000000000000002675e18d5 <|
  consChunk 288 0x8000000000000000dfa377b88000000000000003e2fef0c77ffffffffffffffdd1e4bf53 <|
  consChunk 288 0x7ffffffffffffffcf2ac56ef80000000000000022195fcd47ffffffffffffffad2bd13d4 <|
  consChunk 288 0x8000000391f720b471ac623c80000003703f829614a81a677ffffffffffffffe07602027 <|
  consChunk 288 0x80000001514c1aaf38347f9c80000001f56718e23c70080180000002ff9528e961da8340 <|
  consChunk 288 0x800000000ddccdab902469b8800000007e9b04033a6fdc5980000000e1d8f90d6cf3451f <|
  consChunk 288 0x8000000014c434b4db3544f980000000299c602af5fdeffc800000004c930f0f350c906c <|
  consChunk 288 0x8000000004137582990189a4800000000ba83d378443f98180000000068ad4a108c2461d <|
  consChunk 288 0x80000000096fe2eec780f8bc8000000000456c733ab024b38000000009ff695fdf86c489 <|
  consChunk 288 0x80000000048a9a50af46cafd800000000584c272d2ce727480000000015806aa32f65e41 <|
  consChunk 288 0x8000000000488991c4e1d2f28000000005ced22a8febf8cc80000000009023ea19fb1a2f <|
  consChunk 288 0x80000000000000001ff9932a8000000000250a037661b37e8000000002fee2fca132eed1 <|
  0x80000000000720cd62790c0680000000000720349349ebcb8000000000000000026b717f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7783` pass. -/
theorem node7783_first : firstCheck 7783 node7783 = true := by
  cega

/-- The fields `13` to `24` of the node `7783` pass. -/
theorem node7783_second : fieldsCheck 13 12 7783 node7783 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
