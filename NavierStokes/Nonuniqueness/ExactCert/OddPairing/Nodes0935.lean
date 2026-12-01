/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0923
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7480` to `7487` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7480` to `7487`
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

* `node7480` to `node7487`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7480_first`, `_second` to `node7487_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7480`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7480 : ℕ :=
  consChunk 288 0x7ffffffffffff803f238745e7ffffffffffff61960e3f3e68000000000000995ca6b249c <|
  consChunk 288 0x7ffffffffffffcd3e6870373800000000000037e3cd4a3ba800000000000051d77863c38 <|
  consChunk 288 0x800000000000020b698311af7fffffffffffff062b70f49080000000000002cb8bc17505 <|
  consChunk 288 0x7fffffffffffff5d36d6ecea800000000000010c406305ce7ffffffffffffec1562c1fcf <|
  consChunk 288 0x80000000000000d947f6afab80000000000000abdcb642027ffffffffffffef2fa6d236d <|
  consChunk 288 0x800000000000002eedf8ac417fffffffffffff8287e9737a7fffffffffffffef7c56fb48 <|
  consChunk 288 0x800000000000001fe29afe177fffffffffffffa39faa7ef48000000000000079859f38cb <|
  consChunk 288 0x8000000000000053687aa5c1800000000000000035fa9fb580000000000000a83876ee28 <|
  consChunk 288 0x800000041860ffca2bd9705980000004dc754700fb9a9ad9800000000000000b36518553 <|
  consChunk 288 0x800000008d941aa76486b6a7800000010d0462c84d64d94c80000002768583a1909666eb <|
  consChunk 288 0x8000000007aec68557ef82e780000000488ac8c75f3742eb800000006c600bd24064c364 <|
  consChunk 288 0x800000000c83fd912ca5fc268000000014a24c9905a27dc4800000002992905ca8051467 <|
  consChunk 288 0x800000000486db0a9d2249688000000008f532bb81cf3e278000000004266a1a9f1c906d <|
  consChunk 288 0x80000000039408c337b62727800000000017137ca80a394c8000000006547d96d7bfc00f <|
  consChunk 288 0x8000000001fb0a5d7bcd281b8000000001f1a05e02e152998000000000b1ecbd0898e764 <|
  consChunk 288 0x80000000001aaa558f998a12800000000367200039c5b680800000000038447e29dd408f <|
  consChunk 288 0x80000000000000041220938a8000000000083f9beb4aa87e8000000001362153ff463309 <|
  0x800000000009838d8db3c4c68000000000098194918cb03280000000000000000f0a6860

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7480` pass. -/
theorem node7480_first : firstCheck 7480 node7480 = true := by
  cega

/-- The fields `13` to `24` of the node `7480` pass. -/
theorem node7480_second : fieldsCheck 13 12 7480 node7480 = true := by
  cega

/-- The stored value of the node `7481`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7481 : ℕ :=
  consChunk 288 0x7ffffffffffff81743f4904d7ffffffffffff63681f722cf8000000000000974d27cfed3 <|
  consChunk 288 0x7ffffffffffffcdd1664512480000000000003765351bd19800000000000051346b995b1 <|
  consChunk 288 0x800000000000020820ce0dbd7fffffffffffff085ae2235780000000000002c470102a67 <|
  consChunk 288 0x7fffffffffffff5f82d5616f8000000000000108593079067ffffffffffffec3d48fe05a <|
  consChunk 288 0x80000000000000d898b03cb480000000000000aa283ca9dd7ffffffffffffef5e270266c <|
  consChunk 288 0x800000000000002ee81b1e597fffffffffffff82ded064877ffffffffffffff011fe8bac <|
  consChunk 288 0x800000000000002038a222697fffffffffffffa5e0dfc85b8000000000000077e83121d9 <|
  consChunk 288 0x80000000000000542f486766800000000000000076d9752a80000000000000a62aa741b3 <|
  consChunk 288 0x800000041caf1727e7d1c55380000004e17dd61c0d75d037800000000000000bc5b1cffb <|
  consChunk 288 0x800000008e69483fd590344c800000010ed958a46bb01eec8000000279e2d46b863d58e7 <|
  consChunk 288 0x8000000007bacca5e075c3f88000000048e1c7ad91d94306800000006cba5c5a49933528 <|
  consChunk 288 0x800000000c873f1c0df0575b8000000014c350186fa2536d8000000029ecb2a18e15c5fb <|
  consChunk 288 0x80000000048d716e338f238e8000000008ff8d0e5bb85232800000000427138dc9cd5dd7 <|
  consChunk 288 0x80000000039b57cdfc1f4244800000000016e03907fa72a880000000066717587b0b54b9 <|
  consChunk 288 0x8000000001f802fd81e2e6d58000000001f1d6625147d7508000000000b3cb086f90cc2f <|
  consChunk 288 0x80000000001b1b270889017380000000036abba4021d620980000000003906f800354990 <|
  consChunk 288 0x8000000000000003ff02747e800000000008573337a57b0b80000000013c18e8a4be2f3d <|
  0x8000000000097fb17179552b8000000000097dbe822dde9480000000000000000ee021de

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7481` pass. -/
theorem node7481_first : firstCheck 7481 node7481 = true := by
  cega

/-- The fields `13` to `24` of the node `7481` pass. -/
theorem node7481_second : fieldsCheck 13 12 7481 node7481 = true := by
  cega

/-- The stored value of the node `7482`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7482 : ℕ :=
  consChunk 288 0x7ffffffffffff82aa7da551f7ffffffffffff653998d17d5800000000000095402e51344 <|
  consChunk 288 0x7ffffffffffffce6446f54a9800000000000036e61cf446e8000000000000508ff9acca9 <|
  consChunk 288 0x8000000000000204c987283c7fffffffffffff0a8efd16cf80000000000002bd4bb087f0 <|
  consChunk 288 0x7fffffffffffff61cf06c432800000000000010479ea10807ffffffffffffec6516248b3 <|
  consChunk 288 0x80000000000000d7db59c47c80000000000000a873d7c5277ffffffffffffef8d370799d <|
  consChunk 288 0x800000000000002ee944362f7fffffffffffff83366a4cc87ffffffffffffff0a64474db <|
  consChunk 288 0x80000000000000208cce36f17fffffffffffffa8151a64b580000000000000764d190633 <|
  consChunk 288 0x8000000000000054e9987a9c8000000000000000bf55576980000000000000a4121d89f8 <|
  consChunk 288 0x8000000421023bbf0395441680000004e683cb5c4938229b800000000000000c4ea89cce <|
  consChunk 288 0x800000008f40d11c9381d66d8000000110b1d18e53eaa60c800000027d44eab47f46b647 <|
  consChunk 288 0x8000000007c6d15cc6de7bd980000000493877122b58f75c800000006d158ec7d4235b24 <|
  consChunk 288 0x800000000c8abad99bfe291c8000000014e511d9591dc499800000002a4753531e28dcfd <|
  consChunk 288 0x80000000049417ea5ab810fc8000000009098f6009a50268800000000427ad2c5e81dc7e <|
  consChunk 288 0x8000000003a2dd489aaaf8a9800000000016b0b99ff24dd6800000000679ba5521dd6c00 <|
  consChunk 288 0x8000000001f51ce84a261b258000000001f20a7c68fed7e48000000000b5bbc4d3336950 <|
  consChunk 288 0x80000000001b8b6dfc751a4180000000036e0eae4be09b21800000000039d040c8b46696 <|
  consChunk 288 0x8000000000000003ec3fbaa880000000000875d132241ed78000000001422a22e58ccd2d <|
  0x8000000000097bca33648e1e80000000000979dd3beb95f880000000000000000eb63d4e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7482` pass. -/
theorem node7482_first : firstCheck 7482 node7482 = true := by
  cega

/-- The fields `13` to `24` of the node `7482` pass. -/
theorem node7482_second : fieldsCheck 13 12 7482 node7482 = true := by
  cega

/-- The stored value of the node `7483`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7483 : ℕ :=
  consChunk 288 0x7ffffffffffff83e1cd1da087ffffffffffff670a6a9366c80000000000009335c2207ff <|
  consChunk 288 0x7ffffffffffffcef703f583a800000000000036668bf0bba80000000000004fea2ead13a <|
  consChunk 288 0x800000000000020163f9cff57fffffffffffff0cc791775b80000000000002b61f28df80 <|
  consChunk 288 0x7fffffffffffff641b2303748000000000000100a2bc8e607ffffffffffffec8ccaef75b <|
  consChunk 288 0x80000000000000d7100c908b80000000000000a6bf9916997ffffffffffffefbccfb857d <|
  consChunk 288 0x800000000000002ef11c7e5f7fffffffffffff838eeb95217ffffffffffffff138fd6aa2 <|
  consChunk 288 0x8000000000000020dedc3f127fffffffffffffaa3c2c69be8000000000000074b45f9aa1 <|
  consChunk 288 0x8000000000000055972596bd80000000000000010f2ff6d680000000000000a1ef83b629 <|
  consChunk 288 0x80000004255a27402545da5680000004eb86ec3801d3cfc6800000000000000cd0f43388 <|
  consChunk 288 0x80000000901ab0bab20f8b8b80000001128dc2d8d4f6db3b8000000280aba47fbcec49ef <|
  consChunk 288 0x8000000007d2d3dd60dacd8e80000000498ed251e785027d800000006d71a0c0c455be2f <|
  consChunk 288 0x800000000c8e731f702bc024800000001507910d229d9b28800000002aa26cafb097a388 <|
  consChunk 288 0x80000000049ace67c1f1c24f80000000091338d2de6b259f8000000004283815337bc1fc <|
  consChunk 288 0x8000000003aa989bae9ef98480000000001685482c1be96680000000068c6336ba2116a0 <|
  consChunk 288 0x8000000001f259c328c9c5d98000000001f23cba7416d0728000000000b7bee91fdbf436 <|
  consChunk 288 0x80000000001bfae02b29124280000000037119785e98e1f980000000003aa053c78da919 <|
  consChunk 288 0x8000000000000003d9d6988d8000000000089b656102d08a800000000148535082bd78ea <|
  0x80000000000977d7825841f580000000000975f06e23dccf80000000000000000e8cb9e7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7483` pass. -/
theorem node7483_first : firstCheck 7483 node7483 = true := by
  cega

/-- The fields `13` to `24` of the node `7483` pass. -/
theorem node7483_second : fieldsCheck 13 12 7483 node7483 = true := by
  cega

/-- The stored value of the node `7484`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7484 : ℕ :=
  consChunk 288 0x7ffffffffffff851a1bae6457ffffffffffff68da848b8738000000000000912deba0f65 <|
  consChunk 288 0x7ffffffffffffcf8995f25f1800000000000035e689e391780000000000004f431745969 <|
  consChunk 288 0x80000000000001fdf08003f37fffffffffffff0f046a7a4880000000000002aeeb0c15b0 <|
  consChunk 288 0x7fffffffffffff6666db87dd80000000000000fcd3de30977ffffffffffffecb46742d3d <|
  consChunk 288 0x80000000000000d636ece55780000000000000a50b8e59627ffffffffffffefece94973a <|
  consChunk 288 0x800000000000002eff540bfe7fffffffffffff83e884e20a7ffffffffffffff1ca064e55 <|
  consChunk 288 0x80000000000000212e8496427fffffffffffffac55e7c8d980000000000000731e09a743 <|
  consChunk 288 0x800000000000005637afa9ff80000000000000016621bc3e800000000000009fc38490e1 <|
  consChunk 288 0x8000000429b6b0e071dbba9d80000004f08719c17122c205800000000000000d4c5bebd2 <|
  consChunk 288 0x8000000090f6eacd645f526880000001146d2e7f3225f506800000028416f6615cd073e8 <|
  consChunk 288 0x8000000007ded3e7f5ed72138000000049e4d9df542bd29e800000006dce96d5fb6b9ee9 <|
  consChunk 288 0x800000000c926b685f6e38aa80000000152acea867e9a77b800000002afdfc117964c584 <|
  consChunk 288 0x8000000004a194da8767521c80000000091c89a1f56a09bc800000000428b5e4d590a398 <|
  consChunk 288 0x8000000003b289725554f3488000000000165e2744dbd0ae80000000069f0f3e8fa7785c <|
  consChunk 288 0x8000000001efbb5244cfb23e8000000001f26d35e1069fab8000000000b9d48665a73b33 <|
  consChunk 288 0x80000000001c694263341f5e800000000373dcc1fc23d02080000000003b771f0d4fc36a <|
  consChunk 288 0x8000000000000003c7c54af5800000000008c7d4bd656e7c80000000014e92bc64510095 <|
  0x80000000000973d94394fdb480000000000971f7fe8f021e80000000000000000e6396de

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7484` pass. -/
theorem node7484_first : firstCheck 7484 node7484 = true := by
  cega

/-- The fields `13` to `24` of the node `7484` pass. -/
theorem node7484_second : fieldsCheck 13 12 7484 node7484 = true := by
  cega

/-- The stored value of the node `7485`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7485 : ℕ :=
  consChunk 288 0x7ffffffffffff865357771e97ffffffffffff6aa9d6d173780000000000008f28b312fa8 <|
  consChunk 288 0x7ffffffffffffd01bf55a17d800000000000035661ec519d80000000000004e9ac0277aa <|
  consChunk 288 0x80000000000001fa6f7aeaab7fffffffffffff114551897d80000000000002a7aff1f2f2 <|
  consChunk 288 0x7fffffffffffff68b1de989e80000000000000f90d894d2d7ffffffffffffecdbea938e2 <|
  consChunk 288 0x80000000000000d5502611bd80000000000000a357c1e7567fffffffffffff01d7b9701a <|
  consChunk 288 0x800000000000002f139f8d157fffffffffffff8443650c8c7ffffffffffffff2594238b8 <|
  consChunk 288 0x80000000000000217b7cd19f7fffffffffffffae6220df4680000000000000718a186a42 <|
  consChunk 288 0x8000000000000056cafb65158000000000000001c3dbb9b4800000000000009d8eca3113 <|
  consChunk 288 0x800000042e17c8a5d1076ac080000004f5844cea8df20d59800000000000000dc0aed57f <|
  consChunk 288 0x8000000091d5896c28a0de92800000011650208b0e5f1a2d800000028786e7b53a4ed214 <|
  consChunk 288 0x8000000007ead1b1a1566056800000004a3a928534bce6fa800000006e2c7b42babc5a4f <|
  consChunk 288 0x800000000c96a80e6a33a3cc80000000154ecce9569ce848800000002b5a0155202a6b55 <|
  consChunk 288 0x8000000004a86b40d4506a1080000000092583004e060a2380000000042928a270f4859e <|
  consChunk 288 0x8000000003baafa9b0316d658000000000163b94154778458000000006b1bc2f2d29e82c <|
  consChunk 288 0x8000000001ed4368aa0dc7e58000000001f29c11ebd0d9078000000000bbfcbcf5762719 <|
  consChunk 288 0x80000000001cd66bf8cd359480000000037659a84d9104eb80000000003c548200c0aecf <|
  consChunk 288 0x8000000000000003b60a18a0800000000008fafd4487c27d800000000154e6ab6ad1b901 <|
  0x8000000000096fcfa0f55d538000000000096df4177c134380000000000000000e3ad36a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7485` pass. -/
theorem node7485_first : firstCheck 7485 node7485 = true := by
  cega

/-- The fields `13` to `24` of the node `7485` pass. -/
theorem node7485_second : fieldsCheck 13 12 7485 node7485 = true := by
  cega

/-- The stored value of the node `7486`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7486 : ℕ :=
  consChunk 288 0x7ffffffffffff878d6f59bf27ffffffffffff6c78525552080000000000008d262006d25 <|
  consChunk 288 0x7ffffffffffffd0ae1af29a4800000000000034e5521e08780000000000004df13573dac <|
  consChunk 288 0x80000000000001f6e14a25157fffffffffffff138a114af780000000000002a06e6e6e94 <|
  consChunk 288 0x7fffffffffffff6afbdba3df80000000000000f54ff5c4557ffffffffffffed035463b63 <|
  consChunk 288 0x80000000000000d45be59da180000000000000a1a43bcbad7fffffffffffff04e7e7f813 <|
  consChunk 288 0x800000000000002f2db446ea7fffffffffffff849fbb319e7ffffffffffffff2e6978763 <|
  consChunk 288 0x8000000000000021c57a9af87fffffffffffffb060b19a0b800000000000006ff88abd36 <|
  consChunk 288 0x800000000000005750d22bfe8000000000000002280a86ee800000000000009b51fc961d <|
  consChunk 288 0x80000004327d6d5e9d96119380000004fa7e8dad02fd3502800000000000000e2dc1a7b5 <|
  consChunk 288 0x8000000092b699d8eef54bf6800000011836aa3e7bdde66e800000028afb8ab128059f13 <|
  consChunk 288 0x8000000007f6cdb3076d27a8800000004a9003b9712d348f800000006e8b5b6e2106baca <|
  consChunk 288 0x800000000c9b2dcfcda23e528000000015738e932c9e53d6800000002bb67db088242621 <|
  consChunk 288 0x8000000004af519eddbf349680000000092e26c93c0c2b70800000000429929604ccf37e <|
  consChunk 288 0x8000000003c30b33d9f4f0348000000000161dc8ab3882648000000006c468184361674d <|
  consChunk 288 0x8000000001eaf3ce743559428000000001f2c978448cf2db8000000000be37afc42b3723 <|
  consChunk 288 0x80000000001d424816dc8657800000000378919225e6859c80000000003d384d81632188 <|
  consChunk 288 0x8000000000000003a4a3520e80000000000934b85fa54fcc80000000015b4d55dbfdd268 <|
  0x8000000000096bbaefca157280000000000969e50ead000680000000000000000e126ec2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7486` pass. -/
theorem node7486_first : firstCheck 7486 node7486 = true := by
  cega

/-- The fields `13` to `24` of the node `7486` pass. -/
theorem node7486_second : fieldsCheck 13 12 7486 node7486 = true := by
  cega

/-- The stored value of the node `7487`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7487 : ℕ :=
  consChunk 288 0x7ffffffffffff88c85369f797ffffffffffff6e45e93d9ac80000000000008b263900975 <|
  consChunk 288 0x7ffffffffffffd1400057cff800000000000034642a901cb80000000000004d46824b966 <|
  consChunk 288 0x80000000000001f34643f1527fffffffffffff15d2784d668000000000000299270a0c56 <|
  consChunk 288 0x7fffffffffffff6d448767f080000000000000f19b52d7727ffffffffffffed2aa4b6ac0 <|
  consChunk 288 0x80000000000000d35a56bb43800000000000009ff103468d7fffffffffffff07fea3bbec <|
  consChunk 288 0x800000000000002f4d43fc647fffffffffffff84fdb854657ffffffffffffff371ec9d0d <|
  consChunk 288 0x80000000000000220c36e2357fffffffffffffb2517c6a32800000000000006e695ebd43 <|
  consChunk 288 0x8000000000000057c902754480000000000000029259697080000000000000990dc0ba87 <|
  consChunk 288 0x8000000436e79f6d396beba980000004ff75e6fd847467ce800000000000000e936c75dc <|
  consChunk 288 0x80000000939a288f5608f64c800000011a20dc0a06e9010e800000028e74f204ba6fd2bd <|
  consChunk 288 0x800000000802c8684e9e2357800000004ae5355c4b960f35800000006eeb44b8a74a4c80 <|
  consChunk 288 0x800000000ca0013a30d48d9d8000000015991609082e5ef4800000002c1372384a20e9da <|
  consChunk 288 0x8000000004b647f9228a0c918000000009367713401e211f800000000429f610f571b998 <|
  consChunk 288 0x8000000003cb9bf462cbe04d80000000001604fe36b254be8000000006d7110f806a5772 <|
  consChunk 288 0x8000000001e8ce22fd71446f8000000001f2f594897e528b8000000000c08578aa8b4fb1 <|
  consChunk 288 0x80000000001dacd4c1d6adb380000000037a86159b39b83e80000000003e2245b0aab757 <|
  consChunk 288 0x8000000000000003938f513980000000000974db849f99c2800000000161c4df07a872eb <|
  0x800000000009679ba90f2f6480000000000965cb5d8bf14f80000000000000000dea6820

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7487` pass. -/
theorem node7487_first : firstCheck 7487 node7487 = true := by
  cega

/-- The fields `13` to `24` of the node `7487` pass. -/
theorem node7487_second : fieldsCheck 13 12 7487 node7487 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
