/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0450
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3696` to `3703` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3696` to `3703`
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

* `node3696` to `node3703`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3696_first`, `_second` to `node3703_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3696`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3696 : ℕ :=
  consChunk 288 0x80000000000000b866ef7746800000000000008ef7e235837fffffffffffff968803d35c <|
  consChunk 288 0x80000000000000886059afa47fffffffffffff59857ee5e27fffffffffffff46a24907b7 <|
  consChunk 288 0x7fffffffffffffb72e8e9aa4800000000000001f68c0e79f7fffffffffffff9cb72808e4 <|
  consChunk 288 0x80000000000000183332cc437fffffffffffffdc21975c418000000000000034f388134a <|
  consChunk 288 0x7fffffffffffffe2dd3be5d37ffffffffffffff4fa0b3364800000000000001adc28b0c5 <|
  consChunk 288 0x7ffffffffffffff9be3ac4288000000000000023632acb8c800000000000000d65b8f6dd <|
  consChunk 288 0x7ffffffffffffffac6f659c68000000000000012f6eb60c07fffffffffffffe23be20c34 <|
  consChunk 288 0x7ffffffffffffff7e17428d9800000000000000145f8a28f7fffffffffffffee9145bc8a <|
  consChunk 288 0x80000005e299bd3b6085b70180000005d4f9714d4e858fe57ffffffffffffffcc12060e7 <|
  consChunk 288 0x80000001a0e2ed8236093ca780000002b4af55eb7c2891928000000491c8a0e54da955c3 <|
  consChunk 288 0x800000000db9cc1c766f272580000000816361e88448e64580000000faa2697c755466a4 <|
  consChunk 288 0x800000001a83e954f7955d0b800000002d9ade92bdc78074800000004d78fc6ca89c0930 <|
  consChunk 288 0x800000000891ad9dcf2c60a18000000011bf298e8df313018000000008dc968e81cb25de <|
  consChunk 288 0x800000000d690fd3699a593b800000000089695cb695aed7800000001054678b80a754ba <|
  consChunk 288 0x8000000004866fd4507579ac80000000057ca3a22f474c2180000000020ac1c57c498763 <|
  consChunk 288 0x8000000000252ba604e707d88000000003e71593b7d7edfd800000000043908e61833580 <|
  consChunk 288 0x8000000000000000255bb0b280000000001fd431037de6548000000001edd4bae14d7e8e <|
  0x80000000000ae96863d8704e80000000000ae94857af1e82800000000000000002d39ef4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3696` pass. -/
theorem node3696_first : firstCheck 3696 node3696 = true := by
  cega

/-- The fields `13` to `24` of the node `3696` pass. -/
theorem node3696_second : fieldsCheck 13 12 3696 node3696 = true := by
  cega

/-- The stored value of the node `3697`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3697 : ℕ :=
  consChunk 288 0x80000000000000ad2a48cd1c8000000000000081fd6fdf227fffffffffffffa38d4caa6f <|
  consChunk 288 0x80000000000000839abe2d9e7fffffffffffff5fd9ab56f97fffffffffffff4f0e562f54 <|
  consChunk 288 0x7fffffffffffffb9d394685e800000000000001e4e0e11b27fffffffffffffa016cd2222 <|
  consChunk 288 0x8000000000000017482810d27fffffffffffffddc19a40e48000000000000032dfeb2cda <|
  consChunk 288 0x7fffffffffffffe42a02e6167ffffffffffffff614ec32e7800000000000001983978868 <|
  consChunk 288 0x7ffffffffffffffa3a7629d68000000000000022409a0325800000000000000d2d3be364 <|
  consChunk 288 0x7ffffffffffffffabe3a25ab80000000000000125077cd267fffffffffffffe2c082cf28 <|
  consChunk 288 0x7ffffffffffffff83e7ceba180000000000000013f5193157fffffffffffffef0b12a7e1 <|
  consChunk 288 0x80000005e042208f65748ad280000005d24f1714b9096e117ffffffffffffffcb4f48e6d <|
  consChunk 288 0x80000001a184efd4c0c9110780000002b4c93756e9a224ec8000000490acccc738968a55 <|
  consChunk 288 0x800000000dc3fe756f2450288000000081c76734542aa9c980000000fb50ea79daad2511 <|
  consChunk 288 0x800000001a69f3feaf600dc7800000002d88c0163d247bea800000004d9483d721844292 <|
  consChunk 288 0x80000000088e3c77db17c3708000000011afc154d02451d68000000008d2e194f5c554e9 <|
  consChunk 288 0x800000000d7366510640d2b580000000008869e15f80169b800000001053652cfeb89314 <|
  consChunk 288 0x800000000493eafd6c98ece5800000000583dc25b182057880000000020fe8f063a6829e <|
  consChunk 288 0x800000000024b43baba391728000000003f0427f0a6fe5aa8000000000438fbf755d7aaa <|
  consChunk 288 0x8000000000000000253ae1ca80000000001fca328a0eda898000000001ecb6166049b8eb <|
  0x80000000000ae3f9e94bfa2980000000000ae3d75e6ccf92800000000000000002d1012a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3697` pass. -/
theorem node3697_first : firstCheck 3697 node3697 = true := by
  cega

/-- The fields `13` to `24` of the node `3697` pass. -/
theorem node3697_second : fieldsCheck 13 12 3697 node3697 = true := by
  cega

/-- The stored value of the node `3698`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3698 : ℕ :=
  consChunk 288 0x80000000000000a1f5168e1080000000000000750f12a3c77fffffffffffffb084acc95c <|
  consChunk 288 0x800000000000007ed40ffd387fffffffffffff662de0731b7fffffffffffff5777a08d74 <|
  consChunk 288 0x7fffffffffffffbc77cc4f0a800000000000001d334d12e67fffffffffffffa3772125ca <|
  consChunk 288 0x80000000000000165e77054a7fffffffffffffdf5f2f764b8000000000000030ce5e503b <|
  consChunk 288 0x7fffffffffffffe57610e4367ffffffffffffff72f5526e480000000000000182cf48414 <|
  consChunk 288 0x7ffffffffffffffab6ee38f880000000000000211d201167800000000000000cf406275a <|
  consChunk 288 0x7ffffffffffffffab4da95d28000000000000011a88349927fffffffffffffe346423998 <|
  consChunk 288 0x7ffffffffffffff89a8199d880000000000000013768356b7fffffffffffffef859fbfc7 <|
  consChunk 288 0x80000005dde6238854fc7ecf80000005cfa18fc258fb79d77ffffffffffffffca9d7e1a9 <|
  consChunk 288 0x80000001a223ffa508982e6080000002b4de627744cb86e8800000048f8b6dd57e0a8145 <|
  consChunk 288 0x800000000dce50f27873100e80000000822c193c489d0ef780000000fbfe9a5bad30e423 <|
  consChunk 288 0x800000001a5023ecb194ac2a800000002d777304867a9ede800000004db13ba4ab05bebf <|
  consChunk 288 0x80000000088acd552b57416780000000119fd498804f35c48000000008c91824705592fc <|
  consChunk 288 0x800000000d7d4540ec09cdb1800000000087748c8e73b9e28000000010519f71a5ad27eb <|
  consChunk 288 0x8000000004a17c11bac10cf280000000058b0072734182b9800000000214f0e4ecf2171f <|
  consChunk 288 0x800000000024361b79e0dbad8000000003f9cd9b3952f6af8000000000438e99e0b7657c <|
  consChunk 288 0x8000000000000000251aee4c80000000001fb70ea98956fa8000000001ebddbbdb3409c8 <|
  0x80000000000ade8503082de280000000000ade6000bc0fc6800000000000000002ce5d7b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3698` pass. -/
theorem node3698_first : firstCheck 3698 node3698 = true := by
  cega

/-- The fields `13` to `24` of the node `3698` pass. -/
theorem node3698_second : fieldsCheck 13 12 3698 node3698 = true := by
  cega

/-- The stored value of the node `3699`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3699 : ℕ :=
  consChunk 288 0x8000000000000096c7fa737a80000000000000682d72341b7fffffffffffffbd6d849748 <|
  consChunk 288 0x800000000000007a0cb4d1b57fffffffffffff6c81a5123d7fffffffffffff5fdd9c6c09 <|
  consChunk 288 0x7fffffffffffffbf1afe2565800000000000001c189640207fffffffffffffa6d7d8f9c7 <|
  consChunk 288 0x8000000000000015763b458c7fffffffffffffe0fa2fe604800000000000002ebf0d868d <|
  consChunk 288 0x7fffffffffffffe6c1335f557ffffffffffffff8493b11808000000000000016d86d616b <|
  consChunk 288 0x7ffffffffffffffb337ee3b5800000000000001ff8e24ca5800000000000000cba09dcc5 <|
  consChunk 288 0x7ffffffffffffffaaae23ce08000000000000010ff2be79b7fffffffffffffe3cd1b8908 <|
  consChunk 288 0x7ffffffffffffff8f58c046c80000000000000012e3db3337ffffffffffffff000ea376c <|
  consChunk 288 0x80000005db85527284dadc4280000005ccf06a82bd3fa0047ffffffffffffffc9fd2777e <|
  consChunk 288 0x80000001a2bfe7b23a447b4980000002b4ee9310cbebc311800000048e6422beee8eed5e <|
  consChunk 288 0x800000000dd8c0ddd33f9bfb8000000082915ee706a64fd980000000fcab4f9f12fc2ec4 <|
  consChunk 288 0x800000001a36783f10bd81a6800000002d66f12ffce793e2800000004dcf15333c16c16b <|
  consChunk 288 0x80000000088760694f086e7180000000118f636f6bb25e018000000008bf3a754c5b98c1 <|
  consChunk 288 0x800000000d86a81b2fb0016e80000000008689c7d80fa96c80000000104f130ce4c64f7d <|
  consChunk 288 0x8000000004af1d7ff394443a8000000005920fd572640409800000000219d6110319e0cc <|
  consChunk 288 0x800000000023b1d354afe1b6800000000403b4ef649fd73a8000000000438d8ee64f075e <|
  consChunk 288 0x800000000000000024fbcf3780000000001f9ab71608389d8000000001eb4c067175abe0 <|
  0x80000000000ad90940f2f78780000000000ad8e1ce771a95800000000000000002cbb3fc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3699` pass. -/
theorem node3699_first : firstCheck 3699 node3699 = true := by
  cega

/-- The fields `13` to `24` of the node `3699` pass. -/
theorem node3699_second : fieldsCheck 13 12 3699 node3699 = true := by
  cega

/-- The stored value of the node `3700`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3700 : ℕ :=
  consChunk 288 0x800000000000008ba366f956800000000000005b590438d77fffffffffffffca47649e16 <|
  consChunk 288 0x800000000000007544f307af7fffffffffffff72d4a342f67fffffffffffff683fe64ad1 <|
  consChunk 288 0x7fffffffffffffc1bd08dcfb800000000000001afdf8ed857fffffffffffffaa38c39294 <|
  consChunk 288 0x80000000000000148f86d7347fffffffffffffe2928407a0800000000000002cb2113899 <|
  consChunk 288 0x7fffffffffffffe80b433e217ffffffffffffff96295749a80000000000000158622bdf5 <|
  consChunk 288 0x7ffffffffffffffbb00a7156800000000000001ed3fe33c4800000000000000c7f3bad42 <|
  consChunk 288 0x7ffffffffffffffaa05ac32b800000000000001054890d8e7fffffffffffffe4550cea07 <|
  consChunk 288 0x7ffffffffffffff94faa90e4800000000000000123d20e8e7ffffffffffffff07cf4ac52 <|
  consChunk 288 0x80000005d91f37dcd1de8a8980000005ca3b3556c39b6b3e7ffffffffffffffc96eda05e <|
  consChunk 288 0x80000001a3587090e1034c0a80000002b4f982ae59d32a19800000048d36881585819eb0 <|
  consChunk 288 0x800000000de34b518da771a98000000082f71d9f4cd66c5080000000fd56deb89ed0991e <|
  consChunk 288 0x800000001a1cefc3821baca8800000002d5733c33bf05246800000004dee00d25bf83435 <|
  consChunk 288 0x800000000883f5e5c742177d80000000117e6de2da1942978000000008b548aa7bcef6dc <|
  consChunk 288 0x800000000d8f8a575fce561d800000000085aa01f05011d780000000104bbcc8da2e92f9 <|
  consChunk 288 0x8000000004bcc977a6ca6fb6800000000599099f6ef6181e80000000021e94df097da200 <|
  consChunk 288 0x80000000002327fbd76e717280000000040df64f2b2ac29d8000000000438d14a2afcb4e <|
  consChunk 288 0x800000000000000024dd7da580000000001f7527f03686058000000001eb01444a66d825 <|
  0x80000000000ad3863068349d80000000000ad35c54ee37a7800000000000000002c904c7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3700` pass. -/
theorem node3700_first : firstCheck 3700 node3700 = true := by
  cega

/-- The fields `13` to `24` of the node `3700` pass. -/
theorem node3700_second : fieldsCheck 13 12 3700 node3700 = true := by
  cega

/-- The stored value of the node `3701`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3701 : ℕ :=
  consChunk 288 0x800000000000008087902b15800000000000004e91fc56a27fffffffffffffd7121ce19a <|
  consChunk 288 0x80000000000000707ce7328f7fffffffffffff7926b3dc837fffffffffffff709e4fecf5 <|
  consChunk 288 0x7fffffffffffffc45dea66a88000000000000019e3785a847fffffffffffffad99d2c705 <|
  consChunk 288 0x8000000000000013aa5efa5b7fffffffffffffe428291368800000000000002aa7678296 <|
  consChunk 288 0x7fffffffffffffe954289dd47ffffffffffffffa7b5eff7e80000000000000143623c052 <|
  consChunk 288 0x7ffffffffffffffc2c7beb41800000000000001dae86cc0a800000000000000c4393d853 <|
  consChunk 288 0x7ffffffffffffffa954c2950800000000000000fa8a8cd297fffffffffffffe4de18492c <|
  consChunk 288 0x7ffffffffffffff9a8f19bb6800000000000000118234d897ffffffffffffff0f9c92c20 <|
  consChunk 288 0x80000005d6b3795552fadb2580000005c781989e2e0e87d47ffffffffffffffc8f3485ea <|
  consChunk 288 0x80000001a3ed6baf255a436e80000002b4fef8b05e5e86e0800000048c0250a4b6342863 <|
  consChunk 288 0x800000000dededc12b85200d80000000835d3e1038c4045480000000fe0121cba31e58c6 <|
  consChunk 288 0x800000001a038a72abce1675800000002d4835989db318cb800000004e0df129b4b127d4 <|
  consChunk 288 0x8000000008808df25c6be64680000000116cf506a41a7a6b8000000008ab435e12d962ed <|
  consChunk 288 0x800000000d97e7dafd117a1e800000000084d5a07d62cfae8000000010479a70813673d3 <|
  consChunk 288 0x8000000004ca7a3892e5da8680000000059fed21641f8a2f80000000022329fc1288cf8f <|
  consChunk 288 0x800000000022992fcefe39e68000000004188f7c50cc95d58000000000438d9fa03c992c <|
  consChunk 288 0x800000000000000024bff2c980000000001f46619b00d3988000000001eafdc2abb920e6 <|
  0x80000000000acdfb75b2db7080000000000acdcf3860e8f5800000000000000002c64ff2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3701` pass. -/
theorem node3701_first : firstCheck 3701 node3701 = true := by
  cega

/-- The fields `13` to `24` of the node `3701` pass. -/
theorem node3701_second : fieldsCheck 13 12 3701 node3701 = true := by
  cega

/-- The stored value of the node `3702`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3702 : ℕ :=
  consChunk 288 0x8000000000000075746a029d8000000000000041d84a8c1b7fffffffffffffe3cdbe6bae <|
  consChunk 288 0x800000000000006bb482c6617fffffffffffff7f77dfe4ab7fffffffffffff78f8e1d417 <|
  consChunk 288 0x7fffffffffffffc6fdc0d1ce8000000000000018c90b42b77fffffffffffffb0fb1c8286 <|
  consChunk 288 0x8000000000000012c6bba8757fffffffffffffe5bb31cdac80000000000000289ef33628 <|
  consChunk 288 0x7fffffffffffffea9bdb6df37ffffffffffffffb939586818000000000000012e86d656a <|
  consChunk 288 0x7ffffffffffffffca8c799d7800000000000001c888449c8800000000000000c070e7efe <|
  consChunk 288 0x7ffffffffffffffa89bc86e5800000000000000efb8f73f97fffffffffffffe5684349db <|
  consChunk 288 0x7ffffffffffffffa017b814980000000000000010b2d3fda7ffffffffffffff177796679 <|
  consChunk 288 0x80000005d441ee4eeff2b75880000005c4c36ce7f5de0d147ffffffffffffffc88b451c9 <|
  consChunk 288 0x80000001a47ebc824ccf1be680000002b4fed7720b220649800000048ac759056fb2ece3 <|
  consChunk 288 0x800000000df8a66fb983969c8000000083c3b02dfbe749d080000000fea9ff31563fa833 <|
  consChunk 288 0x8000000019ea4aa6fa8f33f0800000002d39f52c322e031a800000004e2ede188e32a3e2 <|
  consChunk 288 0x80000000087d28a6dd37ce5b80000000115afbdc194c659d8000000008a12c13365fe845 <|
  consChunk 288 0x800000000d9fbd586ed4f69e8000000000840cf3539d07d4800000001042ab9076f629de <|
  consChunk 288 0x8000000004d82a59c3a4dda78000000005a6b9a969078b3780000000022792929f368fd1 <|
  consChunk 288 0x800000000022060570c6138d8000000004237e44e7d42f408000000000438f9cd83766d9 <|
  consChunk 288 0x800000000000000024a327f080000000001f0e63e8639ce68000000001eb41d813bafa74 <|
  0x80000000000ac868e18fc62680000000000ac83a4980ba89800000000000000002c39593

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3702` pass. -/
theorem node3702_first : firstCheck 3702 node3702 = true := by
  cega

/-- The fields `13` to `24` of the node `3702` pass. -/
theorem node3702_second : fieldsCheck 13 12 3702 node3702 = true := by
  cega

/-- The stored value of the node `3703`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3703 : ℕ :=
  consChunk 288 0x800000000000006a69b4a9e380000000000000352ba83a0f7ffffffffffffff07a8ec108 <|
  consChunk 288 0x8000000000000066eb9420db7fffffffffffff85c85783dc7fffffffffffff814fd0df55 <|
  consChunk 288 0x7fffffffffffffc99cc46d3a8000000000000017ae9e297c7fffffffffffffb45cd419c0 <|
  consChunk 288 0x8000000000000011e489db5a7fffffffffffffe74bc2c19580000000000000269880bdab <|
  consChunk 288 0x7fffffffffffffebe260baea7ffffffffffffffcab3946a080000000000000119ced9535 <|
  consChunk 288 0x7ffffffffffffffd24e97a12800000000000001b61f613a7800000000000000bc9ab2621 <|
  consChunk 288 0x7ffffffffffffffa7db05208800000000000000e4d3969b67fffffffffffffe5f3966516 <|
  consChunk 288 0x7ffffffffffffffa596749858000000000000000fce9ebc17ffffffffffffff1f61d0097 <|
  consChunk 288 0x80000005d1caac1abe26bd3280000005c200c63211b26a957ffffffffffffffc837bcb80 <|
  consChunk 288 0x80000001a50c5dd094707f7080000002b4f923961b68c4af800000048985b214c146e3f7 <|
  consChunk 288 0x800000000e0374b8072b672280000000842a6da4ee90514d80000000ff516d5a856fc6d0 <|
  consChunk 288 0x8000000019d135c8850fd6e1800000002d2c75ba98688fb5800000004e50c66b58f7bde4 <|
  consChunk 288 0x800000000879c607ae6a78ed80000000114887ce1678f9bb8000000008970574310ab1d7 <|
  consChunk 288 0x800000000da708895b43dffd800000000083502bf38ca67580000000103cf1e31fd69b1c <|
  consChunk 288 0x8000000004e5d4f8a95e92318000000005ad6e80b42322d580000000022bcc6cdc9299ee <|
  consChunk 288 0x8000000000216f0a9a4eaf3d80000000042ec097145522a9800000000043936d3b5925ed <|
  consChunk 288 0x80000000000000002487168180000000001ecd2bd1149d548000000001ebcdea3bd26fa6 <|
  0x80000000000ac2ce7b97063880000000000ac29d8fda96de800000000000000002c0d5c0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3703` pass. -/
theorem node3703_first : firstCheck 3703 node3703 = true := by
  cega

/-- The fields `13` to `24` of the node `3703` pass. -/
theorem node3703_second : fieldsCheck 13 12 3703 node3703 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
