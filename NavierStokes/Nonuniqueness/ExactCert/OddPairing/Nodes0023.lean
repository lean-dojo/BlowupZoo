/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0011
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `184` to `191` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `184` to `191`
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

* `node0184` to `node0191`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0184_first`, `_second` to `node0191_first`, `_second`: the two tests of a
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

/-- The stored value of the node `184`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0184 : ℕ :=
  consChunk 288 0x800000000000002a8bc955b1800000000000003b2863a81a7fffffffffffffc230bdf66e <|
  consChunk 288 0x7ffffffffffffffd7e508afd7ffffffffffffff6d1243fcf7fffffffffffffe7c62c3e2d <|
  consChunk 288 0x800000000000000e817472827ffffffffffffffaf2d1f7378000000000000009feb2b219 <|
  consChunk 288 0x7ffffffffffffffb94ed674f800000000000000a958b8e9d7ffffffffffffff1daad1175 <|
  consChunk 288 0x7fffffffffffffff6f6827df80000000000000007e523cad7ffffffffffffff9c752185d <|
  consChunk 288 0x7ffffffffffffffd675cd52880000000000000050dd5cd338000000000000004cafd3345 <|
  consChunk 288 0x80000000000000027e7cfb2f8000000000000006e67e547b7ffffffffffffff91ed96e02 <|
  consChunk 288 0x7ffffffffffffffa30e81b2c8000000000000003dc90591b7ffffffffffffff7b64d4185 <|
  consChunk 288 0x800000000278422bb685a1b18000000002b815f5577be65b7ffffffffffffffbae44407f <|
  consChunk 288 0x80000000001a032c893dec4f8000000000699f4cdab2dedd80000000014954f1b950eada <|
  consChunk 288 0x80000000000a493d288d2467800000000030b4a8874d1fc480000000001afbd900830605 <|
  consChunk 288 0x80000000001cf243aef2d90880000000003741e92b94b347800000000044d8a17d7f89c7 <|
  consChunk 288 0x80000000001e69f21adad9b880000000000ad419c059cbec800000000004b3d28b66a655 <|
  consChunk 288 0x80000000000d9be43dc8004a80000000000672f62ab2f5b9800000000005c76ce65cfea0 <|
  consChunk 288 0x8000000000155debe05b0a238000000000138c8121932c8780000000000b17ae72926692 <|
  consChunk 288 0x80000000000732213316fd4280000000001fa7d07823fe8e8000000000086d2f3098d798 <|
  consChunk 288 0x8000000000000000192c0cd1800000000006f027010e700d8000000000139faa8a743942 <|
  0x80000000000044a5f67df1da800000000000454d315818468000000000000000019be584

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `184` pass. -/
theorem node0184_first : firstCheck 184 node0184 = true := by
  cega

/-- The fields `13` to `24` of the node `184` pass. -/
theorem node0184_second : fieldsCheck 13 12 184 node0184 = true := by
  cega

/-- The stored value of the node `185`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0185 : ℕ :=
  consChunk 288 0x800000000000002a8079e5f8800000000000003b547da54e7fffffffffffffc1ea7a1f0e <|
  consChunk 288 0x7ffffffffffffffd21f356c07ffffffffffffff725c7593a7fffffffffffffe7fed88315 <|
  consChunk 288 0x800000000000000eaa5067a67ffffffffffffffadb4cd181800000000000000a49773dfa <|
  consChunk 288 0x7ffffffffffffffbb7a6739a800000000000000a6eeefac67ffffffffffffff1dd40a42c <|
  consChunk 288 0x7fffffffffffffff1c44bb658000000000000000617392267ffffffffffffffa0fd2c58e <|
  consChunk 288 0x7ffffffffffffffd27588ea4800000000000000547783ff58000000000000004ad855ac4 <|
  consChunk 288 0x8000000000000002a1246b3680000000000000071a15ecf07ffffffffffffff929eb9eee <|
  consChunk 288 0x7ffffffffffffffa617f8b928000000000000003f33560bc7ffffffffffffff7bdae0b6e <|
  consChunk 288 0x80000000027a1c64902263708000000002bc5c9249303cd77ffffffffffffffbad86edce <|
  consChunk 288 0x8000000000193a376a9bb05880000000006766acf2c584ce80000000014790f4b29b08d5 <|
  consChunk 288 0x80000000000a7b73ad5a11758000000000320286226fa14580000000001bd91a123193c8 <|
  consChunk 288 0x80000000001bed16580ed405800000000036a19aa0e1508f8000000000456c96ac1b4b42 <|
  consChunk 288 0x80000000001e9b1769e2220b80000000000a0ad623ba431d80000000000479e7f08daf6e <|
  consChunk 288 0x80000000000e2c72eb4ea16280000000000657003ba1d09e80000000000621126c7733d8 <|
  consChunk 288 0x800000000015fe8131e504c0800000000013adabd40c0e8880000000000bb26dac821059 <|
  consChunk 288 0x80000000000755b9d7dab15280000000001f55718e5bab12800000000008a032bed93a25 <|
  consChunk 288 0x800000000000000019503405800000000006ef30ee5d5f05800000000012bd950e1a59b2 <|
  0x80000000000044fd5a8aa17f80000000000045a4b5675fb48000000000000000019db900

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `185` pass. -/
theorem node0185_first : firstCheck 185 node0185 = true := by
  cega

/-- The fields `13` to `24` of the node `185` pass. -/
theorem node0185_second : fieldsCheck 13 12 185 node0185 = true := by
  cega

/-- The stored value of the node `186`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0186 : ℕ :=
  consChunk 288 0x800000000000002a741f8619800000000000003b7fac3b6e7fffffffffffffc1a4e45593 <|
  consChunk 288 0x7ffffffffffffffcc608282b7ffffffffffffff77ac393c57fffffffffffffe8385d2bf4 <|
  consChunk 288 0x800000000000000ed0ed1e617ffffffffffffffac4670d96800000000000000a92e9c948 <|
  consChunk 288 0x7ffffffffffffffbdbaa4b90800000000000000a46118d4b7ffffffffffffff1e276754b <|
  consChunk 288 0x7ffffffffffffffec8dd8b58800000000000000044d544f97ffffffffffffffa59ca9ea5 <|
  consChunk 288 0x7ffffffffffffffce842b0ce8000000000000005801cbb7e80000000000000048fa342e9 <|
  consChunk 288 0x8000000000000002c285ca9380000000000000074b10b0fc7ffffffffffffff935dfb354 <|
  consChunk 288 0x7ffffffffffffffa94b8139a80000000000000040798e0347ffffffffffffff7c83a4fde <|
  consChunk 288 0x80000000027beb188f94c37a8000000002c09f62cfc02f797ffffffffffffffbaf224688 <|
  consChunk 288 0x8000000000187c38451063058000000000652eb7c03bde71800000000145c15cd350a7b6 <|
  consChunk 288 0x80000000000aac90c5b6e44a8000000000334f21982842d880000000001cc0c45b6eec3d <|
  consChunk 288 0x80000000001ae53547b7eed2800000000035f32408c62d0b800000000045f1f4314f006e <|
  consChunk 288 0x80000000001ecb87836d7ce08000000000094c7b2ca97ecd800000000004431561a5f45b <|
  consChunk 288 0x80000000000ec0d36cae1ef68000000000063c20739af4c580000000000689b53d531b0f <|
  consChunk 288 0x800000000016954b7428eba3800000000013cd918b9f859780000000000c4f63877dfc2a <|
  consChunk 288 0x800000000007760de37a157680000000001ef24f93fdceb1800000000008d1a2c8d1e897 <|
  consChunk 288 0x800000000000000019741413800000000006eb476b449715800000000011d88804b62547 <|
  0x8000000000004554d3bd32f380000000000045fc4b407f4f8000000000000000019f89eb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `186` pass. -/
theorem node0186_first : firstCheck 186 node0186 = true := by
  cega

/-- The fields `13` to `24` of the node `186` pass. -/
theorem node0186_second : fieldsCheck 13 12 186 node0186 = true := by
  cega

/-- The stored value of the node `187`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0187 : ℕ :=
  consChunk 288 0x800000000000002a6651bfea800000000000003ba97eb4927fffffffffffffc1606a69e0 <|
  consChunk 288 0x7ffffffffffffffc6a5159f97ffffffffffffff7d06104e07fffffffffffffe873100a53 <|
  consChunk 288 0x800000000000000ef57a98617ffffffffffffffaae0ed207800000000000000adb3d18f7 <|
  consChunk 288 0x7ffffffffffffffc00d927eb800000000000000a1b20c48c7ffffffffffffff1ea1f44a5 <|
  consChunk 288 0x7ffffffffffffffe75663e7d8000000000000000287d49397ffffffffffffffaa5075fd2 <|
  consChunk 288 0x7ffffffffffffffcaa443d368000000000000005b79f5eeb8000000000000004716ab6fd <|
  consChunk 288 0x8000000000000002e28fa7b080000000000000077947a6537ffffffffffffff942b8498f <|
  consChunk 288 0x7ffffffffffffffaca874e6b800000000000000419afa0787ffffffffffffff7d6001a14 <|
  consChunk 288 0x80000000027da9a5a76857a98000000002c4d98f95055e977ffffffffffffffbb314f47f <|
  consChunk 288 0x800000000017ca5b667a5a7a800000000062f745f4c85726800000000143e3b0e1112bda <|
  consChunk 288 0x80000000000adcd0c7e10be18000000000349bf9408d36fa80000000001db486c09b323d <|
  consChunk 288 0x800000000019dbf247d403e280000000003538312a53da4a8000000000466a583d5f4bbb <|
  consChunk 288 0x80000000001efb2694aba74480000000000899ad59e81d458000000000040fa63757005a <|
  consChunk 288 0x80000000000f5847a0b16eea8000000000062258572f7e2a80000000000700ba6ad533b9 <|
  consChunk 288 0x80000000001720e1595bce70800000000013ec3a563ca10780000000000ced67365cb764 <|
  consChunk 288 0x800000000007930763977f6f80000000001e7e8bb8f1f5748000000000090133b969fe67 <|
  consChunk 288 0x80000000000000001997ac5f800000000006e4a4eea6c890800000000010f1b6483be130 <|
  0x80000000000045ab990cc492800000000000465329d54bba800000000000000001a1583c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `187` pass. -/
theorem node0187_first : firstCheck 187 node0187 = true := by
  cega

/-- The fields `13` to `24` of the node `187` pass. -/
theorem node0187_second : fieldsCheck 13 12 187 node0187 = true := by
  cega

/-- The stored value of the node `188`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0188 : ℕ :=
  consChunk 288 0x800000000000002a56a5fd4b800000000000003bd181907e7fffffffffffffc11d7d135f <|
  consChunk 288 0x7ffffffffffffffc0e911e337ffffffffffffff826e8615f7fffffffffffffe8af48340f <|
  consChunk 288 0x800000000000000f18288a5f7ffffffffffffffa98325d25800000000000000b22a3ccaf <|
  consChunk 288 0x7ffffffffffffffc271398e78000000000000009ee49c30a7ffffffffffffff1f40c3054 <|
  consChunk 288 0x7ffffffffffffffe2211db6d80000000000000000c7262d67ffffffffffffffaf1574dd6 <|
  consChunk 288 0x7ffffffffffffffc6d84b8ce8000000000000005eddc72d9800000000000000452ee76bd <|
  consChunk 288 0x800000000000000301326c7a8000000000000007a49573217ffffffffffffff95078d373 <|
  consChunk 288 0x7ffffffffffffffb02e205f880000000000000042970b29a7ffffffffffffff7e70c575d <|
  consChunk 288 0x80000000027f543fe4758ed88000000002c9070edc9701977ffffffffffffffbb95b7a1a <|
  consChunk 288 0x80000000001725eb126e5975800000000060c0879f222bab800000000141f61a525ceaa7 <|
  consChunk 288 0x80000000000b0c692d01b132800000000035ea63f90b10cf80000000001eb60123aee58d <|
  consChunk 288 0x800000000018d277af52fa80800000000034723b6793f4c9800000000046d72bf30f3d43 <|
  consChunk 288 0x80000000001f29d907cce20c800000000007f2ebe0d61d2b800000000003dfd62a540dbf <|
  consChunk 288 0x80000000000ff21048c61ec680000000000609a2d7dd32d3800000000007856f7667fd76 <|
  consChunk 288 0x8000000000179ff54ecb333480000000001409ade6f0932680000000000d8b4f5a5093f7 <|
  consChunk 288 0x800000000007ac9d261d1b7280000000001dfa6a922fcde18000000000092e9f2855756b <|
  consChunk 288 0x800000000000000019bafc56800000000006db8d7bc257268000000000100a5c40e81a20 <|
  0x800000000000460108cc002180000000000046a8af732894800000000000000001a323eb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `188` pass. -/
theorem node0188_first : firstCheck 188 node0188 = true := by
  cega

/-- The fields `13` to `24` of the node `188` pass. -/
theorem node0188_second : fieldsCheck 13 12 188 node0188 = true := by
  cega

/-- The stored value of the node `189`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0189 : ℕ :=
  consChunk 288 0x800000000000002a44c71627800000000000003bf7575c9d7fffffffffffffc0dc77f679 <|
  consChunk 288 0x7ffffffffffffffbb2995a497ffffffffffffff87e914aa57fffffffffffffe8ed49edef <|
  consChunk 288 0x800000000000000f391a867b7ffffffffffffffa82c4a5ea800000000000000b69430efc <|
  consChunk 288 0x7ffffffffffffffc4e3f41228000000000000009bfb191957ffffffffffffff20018aa57 <|
  consChunk 288 0x7ffffffffffffffdcf0d20d57ffffffffffffffff0baf60d7ffffffffffffffb3e8fa321 <|
  consChunk 288 0x7ffffffffffffffc3226b0c9800000000000000622b46d048000000000000004343ed9e7 <|
  consChunk 288 0x80000000000000031e614ebc8000000000000007ccda4f137ffffffffffffff95f242acc <|
  consChunk 288 0x7ffffffffffffffb3db9ee9a800000000000000436d68dda7ffffffffffffff7fb67ab92 <|
  consChunk 288 0x800000000280e8c82c0c06658000000002cd25880b1343ea7ffffffffffffffbc1ef4ef6 <|
  consChunk 288 0x800000000016900c336ca84580000000005e8b091a9f83be80000000013ff7d6b7ca8bf0 <|
  consChunk 288 0x80000000000b3b7861bf36668000000000373b25df44ca5780000000001fc65611feeb99 <|
  consChunk 288 0x800000000017c9b18b7d6595800000000033a24f970fa91b800000000047394396c7b087 <|
  consChunk 288 0x80000000001f5785242d71e1800000000007589326c58939800000000003b3d4d272a6a4 <|
  consChunk 288 0x8000000000108d78419f49ca800000000005f1f87648a85180000000000817212548e0f9 <|
  consChunk 288 0x800000000018116fcd04957e80000000001425f31c9814e580000000000e280c3798a297 <|
  consChunk 288 0x800000000007c2d49298f0d180000000001d6661767794fa80000000000959a93cb9c88a <|
  consChunk 288 0x800000000000000019de0368800000000006d04da1b4fed680000000000f23c296c9449e <|
  0x8000000000004654c2d0e21c80000000000046fc7bb24780800000000000000001a4eced

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `189` pass. -/
theorem node0189_first : firstCheck 189 node0189 = true := by
  cega

/-- The fields `13` to `24` of the node `189` pass. -/
theorem node0189_second : fieldsCheck 13 12 189 node0189 = true := by
  cega

/-- The stored value of the node `190`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0190 : ℕ :=
  consChunk 288 0x800000000000002a308858b2800000000000003c1acce3817fffffffffffffc09d8e1ec1 <|
  consChunk 288 0x7ffffffffffffffb56582a5d7ffffffffffffff8d774390b7fffffffffffffe92d368ee8 <|
  consChunk 288 0x800000000000000f585ed30f7ffffffffffffffa6dc0f634800000000000000baf282d82 <|
  consChunk 288 0x7ffffffffffffffc764a68f780000000000000098f6f394e7ffffffffffffff20e321b68 <|
  consChunk 288 0x7ffffffffffffffd7c7a36377fffffffffffffffd55be6207ffffffffffffffb8c916c62 <|
  consChunk 288 0x7ffffffffffffffbf84534578000000000000006560f23bb80000000000000041568f910 <|
  consChunk 288 0x80000000000000033a12cff08000000000000007f1ff060a7ffffffffffffff96ebb3b58 <|
  consChunk 288 0x7ffffffffffffffb7afbbd1e800000000000000441dfb82a7ffffffffffffff81313dcbe <|
  consChunk 288 0x800000000282674932fc2d658000000002d134dcc7e43bbc7ffffffffffffffbccc65c66 <|
  consChunk 288 0x8000000000160983114bc2ac80000000005c57a481d6a19580000000013de96f29cb8736 <|
  consChunk 288 0x80000000000b69fafde33fb68000000000388e2704a6a565800000000020e5d8104e2077 <|
  consChunk 288 0x800000000016c2477aebe876800000000032c8f101a3b15880000000004790a3e89dcb8d <|
  consChunk 288 0x80000000001f84146b9525f3800000000006cae6c3c283868000000000038bcc8550f430 <|
  consChunk 288 0x80000000001129dd63ae9e4a800000000005db539ce1ca30800000000008b530fb15b7e8 <|
  consChunk 288 0x800000000018748149484fd2800000000014410fb8e9c08f80000000000ec2bc3699e532 <|
  consChunk 288 0x800000000007d5c1b132ff1a80000000001cc31da5de4bee80000000000982244ee3d79c <|
  consChunk 288 0x80000000000000001a00c110800000000006c3383a47a52680000000000e3f3e13226620 <|
  0x80000000000046a6b195197a800000000000474e797478f6800000000000000001a6b338

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `190` pass. -/
theorem node0190_first : firstCheck 190 node0190 = true := by
  cega

/-- The fields `13` to `24` of the node `190` pass. -/
theorem node0190_second : fieldsCheck 13 12 190 node0190 = true := by
  cega

/-- The stored value of the node `191`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0191 : ℕ :=
  consChunk 288 0x800000000000002a19efdcb2800000000000003c3be443e07fffffffffffffc060bf38b2 <|
  consChunk 288 0x7ffffffffffffffaf9de4b417ffffffffffffff931831c4f7fffffffffffffe96f03e6f7 <|
  consChunk 288 0x800000000000000f75e9f1a77ffffffffffffffa592cb378800000000000000bf443632e <|
  consChunk 288 0x7ffffffffffffffc9f2da1d880000000000000095d8900a57ffffffffffffff21e5b8574 <|
  consChunk 288 0x7ffffffffffffffd2a6ea5a47fffffffffffffffba57c1f37ffffffffffffffbdb4bc46e <|
  consChunk 288 0x7ffffffffffffffbbff2cf11800000000000000687dd7e748000000000000003f67689d8 <|
  consChunk 288 0x80000000000000035440b174800000000000000813f664f47ffffffffffffff97f3c0dbb <|
  consChunk 288 0x7ffffffffffffffbba8e058780000000000000044a8ed4237ffffffffffffff82e0a6727 <|
  consChunk 288 0x800000000283d1fac631f0278000000002d5373524f65b8d7ffffffffffffffbd9d2f83d <|
  consChunk 288 0x800000000015928be16a4d8b80000000005a2760f0442e8c80000000013bcca63ab083a5 <|
  consChunk 288 0x80000000000b97c89b27adb8800000000039e25b2871561580000000002213e3b0122c7c <|
  consChunk 288 0x800000000015bca6d2407b6a800000000031e61df430199a800000000047dc77ff91fb75 <|
  consChunk 288 0x80000000001faf746798a9da8000000000064a1f38b3a99280000000000367ea433b677d <|
  consChunk 288 0x800000000011c6b4b97431bf800000000005c5b41a07a5c78000000000095f236b7d45d9 <|
  consChunk 288 0x800000000018c8a7b5791a5d8000000000145b085588afe880000000000f5ab5d7eb9db2 <|
  consChunk 288 0x800000000007e5855dea8aeb80000000001c118381330b1d800000000009a7f202192ee3 <|
  consChunk 288 0x80000000000000001a2334d4800000000006b4a3585132e880000000000d5e2c5d9761b2 <|
  0x80000000000046f71f0c7b43800000000000479ef273a7f0800000000000000001a876c4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `191` pass. -/
theorem node0191_first : firstCheck 191 node0191 = true := by
  cega

/-- The fields `13` to `24` of the node `191` pass. -/
theorem node0191_second : fieldsCheck 13 12 191 node0191 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
