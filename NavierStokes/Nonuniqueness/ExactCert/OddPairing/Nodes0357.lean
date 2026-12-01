/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0345
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2856` to `2863` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2856` to `2863`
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

* `node2856` to `node2863`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2856_first`, `_second` to `node2863_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2856`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2856 : ℕ :=
  consChunk 288 0x7ffffffffffffdf6a76e0e3a7ffffffffffffb405967b5c9800000000000013f049879da <|
  consChunk 288 0x7ffffffffffffe9669bf8e848000000000000126b996ffe6800000000000022de9709b1f <|
  consChunk 288 0x80000000000000cbb65176a47fffffffffffff55fad024428000000000000099bc33e6fd <|
  consChunk 288 0x7fffffffffffffa31fec1b90800000000000006f565a14b07fffffffffffff8ac5b04305 <|
  consChunk 288 0x800000000000005cb4e61be2800000000000003dc8238bbd7fffffffffffffda76a60e4b <|
  consChunk 288 0x7ffffffffffffffebde79f1c7fffffffffffffc51d81cfb7800000000000000aa87e05e0 <|
  consChunk 288 0x800000000000000807b923437fffffffffffffc4745678338000000000000026daacda6d <|
  consChunk 288 0x8000000000000027bd254d22800000000000000f07c06aec8000000000000021a0b8fcbc <|
  consChunk 288 0x8000000007dd8ca69ff27c838000000004b17b1c62d1ffcf8000000000000009cb9ec0a1 <|
  consChunk 288 0x8000000000c85b9ba9ceff1c800000000177dd1eb997106d800000000231ab68daec042d <|
  consChunk 288 0x80000000001533577aaf59528000000000466f6497822ec0800000000097b32044f69dbb <|
  consChunk 288 0x800000000012f2ffa591e33a80000000001c849912ed18bf8000000000363fc9b130c854 <|
  consChunk 288 0x800000000004d16ddaa390fc80000000000a855ccc16db6180000000000543c36523393e <|
  consChunk 288 0x800000000005c1b7b5575dbe8000000000009f1ca777f6458000000000084d592aae778a <|
  consChunk 288 0x800000000002dea876e047c38000000000028666da139b94800000000001b14946256dd5 <|
  consChunk 288 0x800000000000434a97aa2e58800000000003310b05d07667800000000000507102aa2f97 <|
  consChunk 288 0x8000000000000029efb795b58000000000005ec1ea063992800000000001868dde82f67d <|
  0x80000000000144fa53f02041800000000000c33855c29ac180000000000000004ba5b3dd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2856` pass. -/
theorem node2856_first : firstCheck 2856 node2856 = true := by
  cega

/-- The fields `13` to `24` of the node `2856` pass. -/
theorem node2856_second : fieldsCheck 13 12 2856 node2856 = true := by
  cega

/-- The stored value of the node `2857`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2857 : ℕ :=
  consChunk 288 0x7ffffffffffffdf23d48c3d77ffffffffffffb32bdcc6ce080000000000001415d81a825 <|
  consChunk 288 0x7ffffffffffffe925207e21b8000000000000129269fb1998000000000000234568f5986 <|
  consChunk 288 0x80000000000000cdc73dd03a7fffffffffffff5395eea7d1800000000000009ae0010dc6 <|
  consChunk 288 0x7fffffffffffffa162214a748000000000000070124725b37fffffffffffff8981383859 <|
  consChunk 288 0x800000000000005d8494a439800000000000003e92ae59fd7fffffffffffffda56079e9d <|
  consChunk 288 0x7ffffffffffffffe8af302197fffffffffffffc450c8397f800000000000000b28b2ee46 <|
  consChunk 288 0x8000000000000007d8e747b97fffffffffffffc3f1402fec8000000000000027521a018a <|
  consChunk 288 0x8000000000000028103813cd800000000000000f6c33ba4e80000000000000220f65721f <|
  consChunk 288 0x8000000007f89a5fdf380de58000000004bdc3137c28494d800000000000000a057db5b3 <|
  consChunk 288 0x8000000000cb69dc2370952b80000000017ca8f75f59f11680000000023a0b1a78233e2b <|
  consChunk 288 0x800000000015735ece24b7d08000000000478f9e2f58837c80000000009998d2d28d90b2 <|
  consChunk 288 0x8000000000132c2fadf7896080000000001cf72928dcdc9d800000000036ed82a7a22ed5 <|
  consChunk 288 0x800000000004e273cff652e380000000000ab65f647db1dd8000000000055a320cb35012 <|
  consChunk 288 0x800000000005d9583a518192800000000000a3adbfe0ed728000000000086116db022948 <|
  consChunk 288 0x800000000002e43cde88be1b8000000000028f3607fc04ec800000000001ba2b7c79bc2c <|
  consChunk 288 0x800000000000458e7a2b6f9e8000000000033f1456038241800000000000528d0211ec86 <|
  consChunk 288 0x800000000000002adb32132180000000000061a2f8a284f980000000000189daaf90041a <|
  0x8000000000014665844cfe08800000000000c50a2c5909e480000000000000004bda8d1e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2857` pass. -/
theorem node2857_first : firstCheck 2857 node2857 = true := by
  cega

/-- The fields `13` to `24` of the node `2857` pass. -/
theorem node2857_second : fieldsCheck 13 12 2857 node2857 = true := by
  cega

/-- The stored value of the node `2858`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2858 : ℕ :=
  consChunk 288 0x7ffffffffffffdeddc773bc37ffffffffffffb250ff4aa3c8000000000000143a87b7094 <|
  consChunk 288 0x7ffffffffffffe8e34898f9f800000000000012b8d0acf5c800000000000023ace4c521f <|
  consChunk 288 0x80000000000000cfd88be8e67fffffffffffff5129a92610800000000000009bfed57e56 <|
  consChunk 288 0x7fffffffffffff9f9beb57cb8000000000000070ca1141157fffffffffffff883c40015a <|
  consChunk 288 0x800000000000005e52c7a7d9800000000000003f5f4ed8aa7fffffffffffffda384caec9 <|
  consChunk 288 0x7ffffffffffffffe560bba5b7fffffffffffffc381f9c749800000000000000bacf1120e <|
  consChunk 288 0x8000000000000007a6f98d557fffffffffffffc36f91638e8000000000000027caddb74c <|
  consChunk 288 0x80000000000000286265234d800000000000000fd3b04cd980000000000000227f3b2206 <|
  consChunk 288 0x8000000008141290e895de778000000004ca3705ac0b5712800000000000000a40b936d9 <|
  consChunk 288 0x8000000000ce8669660e4a4a8000000001818565ae5d2c3b80000000024291e5f6a1ab1e <|
  consChunk 288 0x800000000015b408af32522c800000000048b52f39d7b9ee80000000009b84bd50d095ba <|
  consChunk 288 0x800000000013661e7e75195a80000000001d6bb0153b8eba8000000000379d7003fa6e08 <|
  consChunk 288 0x800000000004f3bee688bd5c80000000000ae85942a37efd80000000000570f68ba8b737 <|
  consChunk 288 0x800000000005f15f18214b13800000000000a863d3707d5180000000000874f615dc1070 <|
  consChunk 288 0x800000000002e9d1f8d61f958000000000029827344b5f1a800000000001c3398064a370 <|
  consChunk 288 0x80000000000047e729d548338000000000034d5e1a6f03ef80000000000054c1c83201be <|
  consChunk 288 0x800000000000002bcc935e68800000000000649a2485ffb18000000000018d2d2a7b51ba <|
  0x80000000000147d4465640c6800000000000c6e2c8f90be680000000000000004c0f71bf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2858` pass. -/
theorem node2858_first : firstCheck 2858 node2858 = true := by
  cega

/-- The fields `13` to `24` of the node `2858` pass. -/
theorem node2858_second : fieldsCheck 13 12 2858 node2858 = true := by
  cega

/-- The stored value of the node `2859`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2859 : ℕ :=
  consChunk 288 0x7ffffffffffffde9851340ad7ffffffffffffb174fd1fe0b8000000000000145e55298fa <|
  consChunk 288 0x7ffffffffffffe8a10c0aef4800000000000012decfe5ee38000000000000241513508a4 <|
  consChunk 288 0x80000000000000d1eaa0f1307fffffffffffff4eb5bdca67800000000000009d18fb766a <|
  consChunk 288 0x7fffffffffffff9dccdaba6a80000000000000717de56cd87fffffffffffff86f65d2383 <|
  consChunk 288 0x800000000000005f1fa6f2ce80000000000000402dfe85197fffffffffffffda1d35f6e3 <|
  consChunk 288 0x7ffffffffffffffe1f6591cc7fffffffffffffc2b0eb3b26800000000000000c357e0ecd <|
  consChunk 288 0x800000000000000771ab7b1f7fffffffffffffc2ef346382800000000000002844f6f5ee <|
  consChunk 288 0x8000000000000028b3a47be580000000000000103e2b1b1d8000000000000022f059e15e <|
  consChunk 288 0x80000000082ffae6e52592698000000004d6d9433ac8152e800000000000000a7d7706a8 <|
  consChunk 288 0x8000000000d1b27d2cecdf39800000000186740a6f31c74580000000024b42877ca28059 <|
  consChunk 288 0x800000000015f56871b1dd64800000000049e0a8ad3ca78d80000000009d77b87d763b39 <|
  consChunk 288 0x800000000013a0f90925094d80000000001de2737ae681d18000000000384ffada80daab <|
  consChunk 288 0x800000000005054fc30ce66880000000000b1b67c1416fdc800000000005881c72079cb4 <|
  consChunk 288 0x80000000000609d69ebe0a75800000000000ad3f0bd52144800000000008890a7ef588c2 <|
  consChunk 288 0x800000000002ef6f3863dbd0800000000002a13aa3ac897a800000000001cc7951e80af9 <|
  consChunk 288 0x8000000000004a54b085594e8000000000035bedb888c03d800000000000570f81a16a04 <|
  consChunk 288 0x800000000000002cc40692d580000000000067a7d3b990cf8000000000019086ffc7776e <|
  0x80000000000149467acb257a800000000000c8c241ac906480000000000000004c4465a3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2859` pass. -/
theorem node2859_first : firstCheck 2859 node2859 = true := by
  cega

/-- The fields `13` to `24` of the node `2859` pass. -/
theorem node2859_second : fieldsCheck 13 12 2859 node2859 = true := by
  cega

/-- The stored value of the node `2860`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2860 : ℕ :=
  consChunk 288 0x7ffffffffffffde5372fe19c7ffffffffffffb097d507556800000000000014813d8611a <|
  consChunk 288 0x7ffffffffffffe85e61d88b2800000000000013046aa24978000000000000247dfe33f14 <|
  consChunk 288 0x80000000000000d3fdeca2987fffffffffffff4c39e50e9d800000000000009e2ec73349 <|
  consChunk 288 0x7fffffffffffff9bf47987fe80000000000000722df885ef7fffffffffffff85af1b46ae <|
  consChunk 288 0x800000000000005feb6004c28000000000000040feb58a0c7fffffffffffffda047d7095 <|
  consChunk 288 0x7ffffffffffffffde739520a7fffffffffffffc1dd6dc4be800000000000000cc2a3ce72 <|
  consChunk 288 0x800000000000000738b49ad67fffffffffffffc270100a2c8000000000000028c0637166 <|
  consChunk 288 0x800000000000002903edaa4a8000000000000010ab968e59800000000000002362e440d7 <|
  consChunk 288 0x80000000084c5955df93d0588000000004e3ac317ccc513e800000000000000abbdffa4d <|
  consChunk 288 0x8000000000d4ef605db4f64380000000018b769b2adc1e888000000002541fda9775b008 <|
  consChunk 288 0x80000000001637927ef1225580000000004b12a2e59a3bf480000000009f72a7ca600025 <|
  consChunk 288 0x800000000013dcee5982599980000000001e5bbca9b06b2e8000000000390591741d68fc <|
  consChunk 288 0x800000000005172708b685f580000000000b4fa9c21ae0048000000000059faff829bf86 <|
  consChunk 288 0x80000000000622c9b05b4944800000000000b23f9408a9088000000000089d68aad69d99 <|
  consChunk 288 0x800000000002f51c6a71bc08800000000002aa70998a0617800000000001d5f13f115d30 <|
  consChunk 288 0x8000000000004cd70e820f3f8000000000036ac8e2bf77be80000000000059765a1eb822 <|
  consChunk 288 0x800000000000002dc1b82f118000000000006acc66e7347580000000000193e9efcda251 <|
  0x8000000000014abc42ae0ed0800000000000caa8b6ac6e8480000000000000004c796905

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2860` pass. -/
theorem node2860_first : firstCheck 2860 node2860 = true := by
  cega

/-- The fields `13` to `24` of the node `2860` pass. -/
theorem node2860_second : fieldsCheck 13 12 2860 node2860 = true := by
  cega

/-- The stored value of the node `2861`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2861 : ℕ :=
  consChunk 288 0x7ffffffffffffde0f3111de67ffffffffffffafb9890ccc6800000000000014a33adb4d3 <|
  consChunk 288 0x7ffffffffffffe81b430e83980000000000001329a18efff800000000000024e7aca46be <|
  consChunk 288 0x80000000000000d612c451327fffffffffffff49b5df99f0800000000000009f406fb7d8 <|
  consChunk 288 0x7fffffffffffff9a125b8a558000000000000072da6cabd37fffffffffffff84661c8f1a <|
  consChunk 288 0x8000000000000060b612a8098000000000000041d16bc0677fffffffffffffd9edecb5a3 <|
  consChunk 288 0x7ffffffffffffffdadb65ba17fffffffffffffc107596925800000000000000d54a7f48a <|
  consChunk 288 0x8000000000000006fbcffd427fffffffffffffc1f21501cb80000000000000293d20852a <|
  consChunk 288 0x800000000000002953348d4080000000000000111bea65f08000000000000023d6f87190 <|
  consChunk 288 0x800000000869335ed189b6888000000004f0b1fd8ada07f5800000000000000afc196bd1 <|
  consChunk 288 0x8000000000d83e3a1131228f8000000001908e99119eb11880000000025d2c77bf3c6666 <|
  consChunk 288 0x8000000000167a9841a8cbf580000000004c4ba50b78e2368000000000a17650bb2357de <|
  consChunk 288 0x8000000000141a271ce08b6c80000000001ed7cb9c661801800000000039be92ff6ff68f <|
  consChunk 288 0x80000000000529457f25338580000000000b853a81631920800000000005b7bba39a6641 <|
  consChunk 288 0x8000000000063c41e019a2d3800000000000b765d4f6c8a3800000000008b22211ee5844 <|
  consChunk 288 0x800000000002fae0203b2762800000000002b3c96ef71597800000000001dfa6c6844d57 <|
  consChunk 288 0x8000000000004f6e613a89d280000000000379f4ab9756348000000000005bf6b2bdec03 <|
  consChunk 288 0x800000000000002ec5d621fe8000000000006e0846b7fad480000000000197577b754abb <|
  0x8000000000014c355dbdda4c800000000000cc95e919633f80000000000000004caea003

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2861` pass. -/
theorem node2861_first : firstCheck 2861 node2861 = true := by
  cega

/-- The fields `13` to `24` of the node `2861` pass. -/
theorem node2861_second : fieldsCheck 13 12 2861 node2861 = true := by
  cega

/-- The stored value of the node `2862`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2862 : ℕ :=
  consChunk 288 0x7ffffffffffffddcb95c8a947ffffffffffffaeda21be695800000000000014c44156163 <|
  consChunk 288 0x7ffffffffffffe7d7ad304148000000000000134e70799838000000000000255220a8099 <|
  consChunk 288 0x80000000000000d829426a907fffffffffffff472982c2d580000000000000a04dec7956 <|
  consChunk 288 0x7fffffffffffff98262c35a980000000000000738339975c7fffffffffffff831b35e124 <|
  consChunk 288 0x80000000000000617fbfaf1a8000000000000042a619aa237fffffffffffffd9d9708450 <|
  consChunk 288 0x7ffffffffffffffd72f615997fffffffffffffc02e96239c800000000000000debc45af3 <|
  consChunk 288 0x8000000000000006bac2c7247fffffffffffffc17549852b8000000000000029bb2c3157 <|
  consChunk 288 0x8000000000000029a1669be080000000000000118f2aae7080000000000000244caa0172 <|
  consChunk 288 0x8000000008868d70f286744d8000000004fdec5c1d64f989800000000000000b3e3f601e <|
  consChunk 288 0x8000000000db9fe6263c3513800000000195bd131449bdcf8000000002666a615c46acfc <|
  consChunk 288 0x800000000016be84ae7a02cd80000000004d8c1034be5b6f8000000000a38338980ec385 <|
  consChunk 288 0x80000000001458be8a8a5ffb80000000001f56cbed7033ea80000000003a7b3e73d93daf <|
  consChunk 288 0x8000000000053bac330fe5f580000000000bbc2d2f8ad9a2800000000005d04644ee1ebf <|
  consChunk 288 0x8000000000065645d736ebf9800000000000bcb2a7951d1a800000000008c741ace319eb <|
  consChunk 288 0x80000000000300be5c113dda800000000002bd45a64c361b800000000001e99da509ff7b <|
  consChunk 288 0x800000000000521b05ab95818000000000038974bacb56628000000000005e914f995765 <|
  consChunk 288 0x800000000000002fd08fd818800000000000715bf1107c628000000000019ad0a2fe307f <|
  0x8000000000014db20b38ed0f800000000000ce8a3b73976980000000000000004ce3f201

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2862` pass. -/
theorem node2862_first : firstCheck 2862 node2862 = true := by
  cega

/-- The fields `13` to `24` of the node `2862` pass. -/
theorem node2862_second : fieldsCheck 13 12 2862 node2862 = true := by
  cega

/-- The stored value of the node `2863`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2863 : ℕ :=
  consChunk 288 0x7ffffffffffffdd88b3871687ffffffffffffadf9b0474c9800000000000014e43d72e63 <|
  consChunk 288 0x7ffffffffffffe793a3c886080000000000001372cca92b2800000000000025bd554b513 <|
  consChunk 288 0x80000000000000da413172e47fffffffffffff4494c0fe6180000000000000a156df6910 <|
  consChunk 288 0x7fffffffffffff962fb7722a8000000000000074281cff2f7fffffffffffff81ce80e585 <|
  consChunk 288 0x8000000000000062483d971e80000000000000437cb92f187fffffffffffffd9c7252735 <|
  consChunk 288 0x7ffffffffffffffd36f3f5727fffffffffffffbf5321c2c6800000000000000e88224394 <|
  consChunk 288 0x8000000000000006756055d67fffffffffffffc0f9d10e84800000000000002a3a85f02b <|
  consChunk 288 0x8000000000000029ee6943288000000000000012056c44648000000000000024c3fdcce7 <|
  consChunk 288 0x8000000008a46a895aacdb4a80000000050b5c64cd2ee44f800000000000000b8260a803 <|
  consChunk 288 0x8000000000df14dc83e17f3480000000019b0280d38b736980000000026fdad2acfbd43f <|
  consChunk 288 0x800000000017035a2b376a2e80000000004ed412d8070cb68000000000a5999001f35b51 <|
  consChunk 288 0x80000000001498be396550d480000000001fd8ce2e36d34180000000003b3ba867ecf21f <|
  consChunk 288 0x8000000000054e5c8aa8534280000000000bf48a485773a0800000000005e951be7c8d29 <|
  consChunk 288 0x80000000000670d85b35db82800000000000c22770f6bc29800000000008dcc9f7bbe63e <|
  consChunk 288 0x80000000000306b7cc26cc61800000000002c6e5f74a5372800000000001f3d742caff83 <|
  consChunk 288 0x80000000000054ddae878b5f800000000003994ad14bc6fe800000000000614772cec31a <|
  consChunk 288 0x8000000000000030e216496080000000000074c8030ea5dd8000000000019e55c16cb0b7 <|
  0x8000000000014f32464a8efa800000000000d085b9fd973780000000000000004d19672e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2863` pass. -/
theorem node2863_first : firstCheck 2863 node2863 = true := by
  cega

/-- The fields `13` to `24` of the node `2863` pass. -/
theorem node2863_second : fieldsCheck 13 12 2863 node2863 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
