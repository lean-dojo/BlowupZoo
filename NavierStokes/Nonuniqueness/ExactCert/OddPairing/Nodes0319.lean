/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0307
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2552` to `2559` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2552` to `2559`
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

* `node2552` to `node2559`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2552_first`, `_second` to `node2559_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2552`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2552 : ℕ :=
  consChunk 288 0x7ffffffffffffff3951517287fffffffffffffe953339e2180000000000000075ad54beb <|
  consChunk 288 0x7ffffffffffffff95224e9e68000000000000007242d0067800000000000000a5d588ac8 <|
  consChunk 288 0x800000000000000402cc44847ffffffffffffffdc6be52c180000000000000042b0610c3 <|
  consChunk 288 0x7ffffffffffffffefb38fb5980000000000000026b21746e7ffffffffffffffd5737a17a <|
  consChunk 288 0x8000000000000001a42b34df8000000000000001273d5b9e7ffffffffffffffe8b76e087 <|
  consChunk 288 0x80000000000000007336ce737ffffffffffffffecfef4a527fffffffffffffffce4099f0 <|
  consChunk 288 0x80000000000000003dd666a07fffffffffffffff094cea4d8000000000000000d7965a7d <|
  consChunk 288 0x8000000000000000b62ce9c080000000000000001ec2de678000000000000000d7598cbf <|
  consChunk 288 0x80000000002a1ecbd7e917fb8000000000722e48f18615647ffffffffffffffffb643bfb <|
  consChunk 288 0x800000000003f6aca44c2a5c800000000007f8f8a9909d5380000000000b7440477fbc47 <|
  consChunk 288 0x8000000000006b30efba7b1980000000000158f86ffd9f9e8000000000033cdefcb018d8 <|
  consChunk 288 0x8000000000006ae04ba328108000000000008dc5e247d7038000000000012afb95d1e585 <|
  consChunk 288 0x80000000000019ac5fb3574f8000000000002b3b1770c2a680000000000014746a971433 <|
  consChunk 288 0x8000000000001c1348346ff580000000000000bab2dfd56180000000000030e706d286d1 <|
  consChunk 288 0x80000000000010eee71384fc8000000000000d9d26cb81d880000000000004505293390c <|
  consChunk 288 0x800000000000004d9a8e89fb8000000000000e26dc4e99d08000000000000112a8ce54e5 <|
  consChunk 288 0x80000000000000004281369b8000000000000004f42a46c0800000000000095a711db8f9 <|
  0x800000000000900d13338c13800000000000268f1e91f54f80000000000000001ae8eda0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2552` pass. -/
theorem node2552_first : firstCheck 2552 node2552 = true := by
  cega

/-- The fields `13` to `24` of the node `2552` pass. -/
theorem node2552_second : fieldsCheck 13 12 2552 node2552 = true := by
  cega

/-- The stored value of the node `2553`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2553 : ℕ :=
  consChunk 288 0x7ffffffffffffff369454f837fffffffffffffe9021e4827800000000000000775bfb280 <|
  consChunk 288 0x7ffffffffffffff93a7189b980000000000000073d3efced800000000000000a8235b00c <|
  consChunk 288 0x800000000000000410ecace97ffffffffffffffdbea76fcd8000000000000004397a5b37 <|
  consChunk 288 0x7ffffffffffffffef79f4adf800000000000000273a0f38e7ffffffffffffffd4e00d291 <|
  consChunk 288 0x8000000000000001a9fb18cb80000000000000012b5fa6297ffffffffffffffe8687d3a5 <|
  consChunk 288 0x800000000000000074a5c0807ffffffffffffffecbc868987fffffffffffffffcd84407f <|
  consChunk 288 0x80000000000000003ec9da987fffffffffffffff05e15fa38000000000000000da959434 <|
  consChunk 288 0x8000000000000000b8b9f67780000000000000001f3f10118000000000000000da44e2f5 <|
  consChunk 288 0x80000000002aadb9d8cf6736800000000072f0b79d607a047ffffffffffffffffb4c55ac <|
  consChunk 288 0x800000000004043de522f5ad800000000008147b66fcef7e80000000000b9ba1591c85e3 <|
  consChunk 288 0x8000000000006c980a9e674b8000000000015d8677d8130d80000000000347fccedde3d9 <|
  consChunk 288 0x8000000000006c482747a7378000000000008f9fe900e7728000000000012ef09fc3d24c <|
  consChunk 288 0x8000000000001a073fb70f478000000000002bc97e67d80d80000000000014b8de38bf5a <|
  consChunk 288 0x8000000000001c72a038bb8880000000000000bdc6cec375800000000000318c32cf6984 <|
  consChunk 288 0x8000000000001127edd0d88a8000000000000dcd28b07d6e800000000000045d9ead36e2 <|
  consChunk 288 0x800000000000004eeef62d598000000000000e56eb2897f18000000000000116fd4160e0 <|
  consChunk 288 0x80000000000000004382122f800000000000000514e19589800000000000097af0b47a42 <|
  0x800000000000905b43285b8880000000000026b7ad6a950a80000000000000001b007abb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2553` pass. -/
theorem node2553_first : firstCheck 2553 node2553 = true := by
  cega

/-- The fields `13` to `24` of the node `2553` pass. -/
theorem node2553_second : fieldsCheck 13 12 2553 node2553 = true := by
  cega

/-- The stored value of the node `2554`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2554 : ℕ :=
  consChunk 288 0x7ffffffffffffff33ca091777fffffffffffffe8afb1c137800000000000000791471899 <|
  consChunk 288 0x7ffffffffffffff92238543e800000000000000756dc9b55800000000000000aa7cc4d16 <|
  consChunk 288 0x80000000000000041f696df57ffffffffffffffdb6636be18000000000000004484d932d <|
  consChunk 288 0x7ffffffffffffffef3e5265580000000000000027c5d037a7ffffffffffffffd44842c49 <|
  consChunk 288 0x8000000000000001aff6312a80000000000000012f8eb7a97ffffffffffffffe816db38f <|
  consChunk 288 0x8000000000000000762aa3f27ffffffffffffffec7870b8e7fffffffffffffffccd03e54 <|
  consChunk 288 0x80000000000000003fb742177fffffffffffffff025a0c4b8000000000000000dd9dd54a <|
  consChunk 288 0x8000000000000000bb53d8b780000000000000001fb364598000000000000000dd4256da <|
  consChunk 288 0x80000000002b3f5cda7784ad800000000073b4df21ddc8997ffffffffffffffffb3c0423 <|
  consChunk 288 0x80000000000412368c12d1dd80000000000830b2b0c98c8c80000000000bc3fa3d37618e <|
  consChunk 288 0x8000000000006e092154d83f800000000001624075e88e8a8000000000035371d0afd86e <|
  consChunk 288 0x8000000000006dbf6cd5865f800000000000918f665c1b96800000000001330c015867f9 <|
  consChunk 288 0x8000000000001a631be455da8000000000002c5f9cf5251e800000000000150126301de8 <|
  consChunk 288 0x8000000000001cd5677411d680000000000000c098e35caa8000000000003238d192b5f7 <|
  consChunk 288 0x8000000000001163d5180dc58000000000000dfdabedef60800000000000046c4a4849cd <|
  consChunk 288 0x80000000000000501be8df058000000000000e88a7355ff3800000000000011b116ab7a7 <|
  consChunk 288 0x80000000000000004486bb5780000000000000052fe8125e800000000000099c45b5e5ca <|
  0x80000000000090a9b4d7b42f80000000000026e0739b1d8980000000000000001b181127

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2554` pass. -/
theorem node2554_first : firstCheck 2554 node2554 = true := by
  cega

/-- The fields `13` to `24` of the node `2554` pass. -/
theorem node2554_second : fieldsCheck 13 12 2554 node2554 = true := by
  cega

/-- The stored value of the node `2555`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2555 : ℕ :=
  consChunk 288 0x7ffffffffffffff30f1b45287fffffffffffffe85be061808000000000000007ad75dfde <|
  consChunk 288 0x7ffffffffffffff90970686f8000000000000007710f2a31800000000000000ace26e7c6 <|
  consChunk 288 0x80000000000000042e49b4827ffffffffffffffdadef6d7b800000000000000457874d32 <|
  consChunk 288 0x7ffffffffffffffef0077b598000000000000002855aba6c7ffffffffffffffd3abb7e33 <|
  consChunk 288 0x8000000000000001b620306d800000000000000133ca8a0f7ffffffffffffffe7c24475c <|
  consChunk 288 0x800000000000000077c821657ffffffffffffffec3292a5b7fffffffffffffffcc262215 <|
  consChunk 288 0x8000000000000000409d3ea17ffffffffffffffefeb46f988000000000000000e0af10c3 <|
  consChunk 288 0x8000000000000000bdfb3d308000000000000000201e765b8000000000000000e0534917 <|
  consChunk 288 0x80000000002bd3deb203279f8000000000747adf18d777df7ffffffffffffffffb3475b2 <|
  consChunk 288 0x80000000000420a0e062a3838000000000084dae23ac4da780000000000bed6063ffb07f <|
  consChunk 288 0x8000000000006f85288e20f3800000000001672b58979d248000000000035f46961c02c1 <|
  consChunk 288 0x8000000000006f47e63e03da8000000000009396f1e0cab88000000000013751f15ecdce <|
  consChunk 288 0x8000000000001abff06d0c9d8000000000002cfe70b51df5800000000000154dbb82c54d <|
  consChunk 288 0x8000000000001d3bfe0f9f7b80000000000000c31c09a99c80000000000032edc2a07667 <|
  consChunk 288 0x80000000000011a2f5c19d888000000000000e2eae0689f2800000000000047c886f06d2 <|
  consChunk 288 0x80000000000000511a352d7c8000000000000ebc3f1d56a7800000000000011ed86ba361 <|
  consChunk 288 0x8000000000000000458f40c880000000000000054401b27d80000000000009be82002b38 <|
  0x80000000000090f87a363a5580000000000027097cd8f1e680000000000000001b2fa914

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2555` pass. -/
theorem node2555_first : firstCheck 2555 node2555 = true := by
  cega

/-- The fields `13` to `24` of the node `2555` pass. -/
theorem node2555_second : fieldsCheck 13 12 2555 node2555 = true := by
  cega

/-- The stored value of the node `2556`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2556 : ℕ :=
  consChunk 288 0x7ffffffffffffff2e0ba5bbb7fffffffffffffe806ad641f8000000000000007ca46aab9 <|
  consChunk 288 0x7ffffffffffffff8f01e08b480000000000000078bd220a5800000000000000af54114fe <|
  consChunk 288 0x80000000000000043d89b8e77ffffffffffffffda54cb36680000000000000046723796d <|
  consChunk 288 0x7ffffffffffffffeec0817a280000000000000028e975e757ffffffffffffffd30aa3ca5 <|
  consChunk 288 0x8000000000000001bc77161e800000000000000138135cb07ffffffffffffffe76ae0142 <|
  consChunk 288 0x8000000000000000797c92aa7ffffffffffffffebeafd8427fffffffffffffffcb84de2f <|
  consChunk 288 0x8000000000000000417cc0557ffffffffffffffefaf1ef1c8000000000000000e3c97309 <|
  consChunk 288 0x8000000000000000c0afd0d48000000000000000208134da8000000000000000e37700c2 <|
  consChunk 288 0x80000000002c6b308456efd780000000007542be0acc33a07ffffffffffffffffb34ef9a <|
  consChunk 288 0x8000000000042f788046dc668000000000086b66fe1571e780000000000c17cb7bc2bda2 <|
  consChunk 288 0x800000000000710bc1a0824a8000000000016c44dba17c968000000000036b772d069a5a <|
  consChunk 288 0x80000000000070e0b47852f880000000000095b55547989f8000000000013bc0657f2793 <|
  consChunk 288 0x8000000000001b1dc48b50518000000000002da582f07f69800000000000159e5f734ad4 <|
  consChunk 288 0x8000000000001da637e0d9cb80000000000000c556b53cd780000000000033aa97259237 <|
  consChunk 288 0x80000000000011e522ab72ce8000000000000e60330c570b800000000000048e412a2cfe <|
  consChunk 288 0x8000000000000051edefe0368000000000000ef19e0d26ed8000000000000122596382c3 <|
  consChunk 288 0x8000000000000000469bb177800000000000000551d1ead180000000000009e19d3f5bdc <|
  0x8000000000009147782aa4778000000000002732b930952b80000000000000001b474ded

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2556` pass. -/
theorem node2556_first : firstCheck 2556 node2556 = true := by
  cega

/-- The fields `13` to `24` of the node `2556` pass. -/
theorem node2556_second : fieldsCheck 13 12 2556 node2556 = true := by
  cega

/-- The stored value of the node `2557`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2557 : ℕ :=
  consChunk 288 0x7ffffffffffffff2b1920e677fffffffffffffe7b02ba62d8000000000000007e7a5947a <|
  consChunk 288 0x7ffffffffffffff8d651a00b8000000000000007a7142639800000000000000b1d0895f1 <|
  consChunk 288 0x80000000000000044d1b8ebc7ffffffffffffffd9c804759800000000000000477133f10 <|
  consChunk 288 0x7ffffffffffffffee7ed4b5880000000000000029808f7947ffffffffffffffd265ccb8b <|
  consChunk 288 0x8000000000000001c2f399ef80000000000000013c69b1437ffffffffffffffe71138258 <|
  consChunk 288 0x80000000000000007b4252b77ffffffffffffffeba1f09937fffffffffffffffcae8f94f <|
  consChunk 288 0x80000000000000004258dbfe7ffffffffffffffef7178d0e8000000000000000e6ed5fed <|
  consChunk 288 0x8000000000000000c37055ff800000000000000020deb7528000000000000000e6aad308 <|
  consChunk 288 0x80000000002d050e897221508000000000760c6863954c8d7ffffffffffffffffb3af03d <|
  consChunk 288 0x8000000000043eab45b986bb80000000000889c190a4a4f080000000000c43173c20b737 <|
  consChunk 288 0x800000000000729b4e298b7a8000000000017183f975eea680000000000377f3ea6068e4 <|
  consChunk 288 0x80000000000072867a1e97c980000000000097e5c76d85ac800000000001404f783e8ba7 <|
  consChunk 288 0x8000000000001b7ca9f0ee398000000000002e52fe9c660780000000000015f22755f377 <|
  consChunk 288 0x8000000000001e13653a09c980000000000000c7619b2204800000000000346da71e6a67 <|
  consChunk 288 0x8000000000001229b14e8fc68000000000000e9245581b1780000000000004a1159d30c4 <|
  consChunk 288 0x8000000000000052a5986c9e8000000000000f286ffb6ce48000000000000125ae0d8ae6 <|
  consChunk 288 0x800000000000000047ac1c9980000000000000055ba8c2e58000000000000a0576dc78e6 <|
  0x800000000000919697486dbb800000000000275c1c1821ef80000000000000001b5f08be

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2557` pass. -/
theorem node2557_first : firstCheck 2557 node2557 = true := by
  cega

/-- The fields `13` to `24` of the node `2557` pass. -/
theorem node2557_second : fieldsCheck 13 12 2557 node2557 = true := by
  cega

/-- The stored value of the node `2558`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2558 : ℕ :=
  consChunk 288 0x7ffffffffffffff281c13dc57fffffffffffffe75878f105800000000000000805749e6e <|
  consChunk 288 0x7ffffffffffffff8bc2418488000000000000007c2baee5b800000000000000b456182df <|
  consChunk 288 0x80000000000000045cea317f7ffffffffffffffd9391da438000000000000004874038c1 <|
  consChunk 288 0x7ffffffffffffffee3c08cd38000000000000002a1a07ab77ffffffffffffffd1be5d0d4 <|
  consChunk 288 0x8000000000000001c98ac0e8800000000000000140ce3a727ffffffffffffffe6b61c15a <|
  consChunk 288 0x80000000000000007d10ef007ffffffffffffffeb57cb6057fffffffffffffffca4d4773 <|
  consChunk 288 0x8000000000000000433628507ffffffffffffffef32cd2be8000000000000000ea1b6494 <|
  consChunk 288 0x8000000000000000c63aed7c8000000000000000213b99378000000000000000e9eab89b <|
  consChunk 288 0x80000000002da10f62455b6f800000000076d7b50d6e745e7ffffffffffffffffb42b58f <|
  consChunk 288 0x8000000000044e1d257371de800000000008a89339b6998280000000000c6f0b43415bd6 <|
  consChunk 288 0x80000000000074314907701880000000000176dad09d79fe80000000000384a4c07da88f <|
  consChunk 288 0x80000000000074340f2ee7918000000000009a20eb41bd8580000000000144f311db0951 <|
  consChunk 288 0x8000000000001bdcb9de5b248000000000002f041107676e8000000000001647acf1590d <|
  consChunk 288 0x8000000000001e8277fb23a980000000000000c962201a17800000000000353469a45f5d <|
  consChunk 288 0x800000000000126f9d1558948000000000000ec4f3cea04080000000000004b472d795b1 <|
  consChunk 288 0x800000000000005356baf62b8000000000000f603373ec8d8000000000000128fd108ad8 <|
  consChunk 288 0x800000000000000048c091a8800000000000000564cc64ee8000000000000a29dd18fce4 <|
  0x80000000000091e5d211c2c08000000000002785a3ff7a2e80000000000000001b76daee

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2558` pass. -/
theorem node2558_first : firstCheck 2558 node2558 = true := by
  cega

/-- The fields `13` to `24` of the node `2558` pass. -/
theorem node2558_second : fieldsCheck 13 12 2558 node2558 = true := by
  cega

/-- The stored value of the node `2559`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2559 : ℕ :=
  consChunk 288 0x7ffffffffffffff2516a69357fffffffffffffe6ffb6cbca8000000000000008239264af <|
  consChunk 288 0x7ffffffffffffff8a1b145708000000000000007dea91903800000000000000b6e2ca44b <|
  consChunk 288 0x80000000000000046cde2adc7ffffffffffffffd8a8a07458000000000000004979164bd <|
  consChunk 288 0x7ffffffffffffffedf8c66888000000000000002ab4d19b57ffffffffffffffd115a1da2 <|
  consChunk 288 0x8000000000000001d030481b80000000000000014541bf8d7ffffffffffffffe65a73767 <|
  consChunk 288 0x80000000000000007edefa727ffffffffffffffeb0cf86d07fffffffffffffffc9ac04d7 <|
  consChunk 288 0x80000000000000004419c43f7ffffffffffffffeef3a291b8000000000000000ed54203a <|
  consChunk 288 0x8000000000000000c90d84148000000000000000219cfdd98000000000000000ed3231c3 <|
  consChunk 288 0x80000000002e3ebbd7bd29cb800000000077a46ec8e754ce7ffffffffffffffffb480baa <|
  consChunk 288 0x8000000000045dae40eeed84800000000008c7abb4e63aa480000000000c9b676aef31e3 <|
  consChunk 288 0x80000000000075cad2d8284e8000000000017c399db8d703800000000003916e738340ca <|
  consChunk 288 0x80000000000075e39b4006f98000000000009c5e61beaab2800000000001499d80a8ddb8 <|
  consChunk 288 0x8000000000001c3e107754928000000000002fb58321bf0d800000000000169d5a6ea951 <|
  consChunk 288 0x8000000000001ef23d88ae2980000000000000cb820035cf80000000000035fbff748c01 <|
  consChunk 288 0x80000000000012b5bec4ba628000000000000ef84f0895a380000000000004c7b05a5b19 <|
  consChunk 288 0x8000000000000054190cba228000000000000f985556224f800000000000012c71792364 <|
  consChunk 288 0x800000000000000049d92067800000000000000570966a298000000000000a4e97d972fc <|
  0x80000000000092352e47185080000000000027af534a97c280000000000000001b8ec31d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2559` pass. -/
theorem node2559_first : firstCheck 2559 node2559 = true := by
  cega

/-- The fields `13` to `24` of the node `2559` pass. -/
theorem node2559_second : fieldsCheck 13 12 2559 node2559 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
