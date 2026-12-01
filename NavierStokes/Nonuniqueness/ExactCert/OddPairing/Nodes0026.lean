/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0014
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `208` to `215` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `208` to `215`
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

* `node0208` to `node0215`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0208_first`, `_second` to `node0215_first`, `_second`: the two tests of a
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

/-- The stored value of the node `208`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0208 : ℕ :=
  consChunk 288 0x8000000000000027cd1feb4c800000000000003d9a83e3fa7fffffffffffffbd0d9acdf7 <|
  consChunk 288 0x7ffffffffffffff53ef0c5807fffffffffffffff4f8cd2f17fffffffffffffee59c60556 <|
  consChunk 288 0x80000000000000100de421897ffffffffffffff9650a9ca8800000000000000f9dd97846 <|
  consChunk 288 0x7fffffffffffffffc7cd77d7800000000000000514a351517ffffffffffffff4963a4ee5 <|
  consChunk 288 0x7ffffffffffffff840c8e99a7ffffffffffffffe212490a4800000000000000157c24284 <|
  consChunk 288 0x7ffffffffffffff920dc6ffe8000000000000008ce4d95d58000000000000001fbaa2f22 <|
  consChunk 288 0x80000000000000041dd9fc4780000000000000086697f3d87ffffffffffffffb0ae17258 <|
  consChunk 288 0x8000000000000000d0b285678000000000000003952559977ffffffffffffffba9a26a9f <|
  consChunk 288 0x800000000295943121fef2d980000000031746dfd975e5047ffffffffffffffdc3350c43 <|
  consChunk 288 0x800000000015a929d91eb48380000000003830b6d35e0cb38000000001130d2a33366829 <|
  consChunk 288 0x80000000000d96e0f0e8515780000000004cb6ad786effea80000000003ac3f2c9334037 <|
  consChunk 288 0x80000000000775ea2c60b01580000000001e2d9b7d7e6d9c800000000043768859ce15f8 <|
  consChunk 288 0x800000000021ae9bfdfad10c800000000005eb191e0d96e78000000000043d98e1743566 <|
  consChunk 288 0x80000000001a76efe3fb67328000000000050ac24d1e1a9d80000000001983e0ea14fd16 <|
  consChunk 288 0x80000000001531177b4cdc7280000000001577fd20e227d6800000000015eef4c7667c42 <|
  consChunk 288 0x800000000007e31d48566d6d80000000000c26d5f00d3f7e80000000000a7d57d620e6dd <|
  consChunk 288 0x80000000000000001c3f6b52800000000005fb5d9669667d800000000004b4403f793bf5 <|
  0x8000000000004c5b8afec4598000000000004d01fd53fd04800000000000000001c4a7cb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `208` pass. -/
theorem node0208_first : firstCheck 208 node0208 = true := by
  cega

/-- The fields `13` to `24` of the node `208` pass. -/
theorem node0208_second : fieldsCheck 13 12 208 node0208 = true := by
  cega

/-- The stored value of the node `209`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0209 : ℕ :=
  consChunk 288 0x80000000000000279de84946800000000000003da14d935e7fffffffffffffbce7f45df7 <|
  consChunk 288 0x7ffffffffffffff4f04f52147fffffffffffffffac925e167fffffffffffffeeaba41ef2 <|
  consChunk 288 0x80000000000000100291a06a7ffffffffffffff95d23cb3f800000000000000fc606d112 <|
  consChunk 288 0x7ffffffffffffffffaf085588000000000000004c94d11c97ffffffffffffff4ce1b52aa <|
  consChunk 288 0x7ffffffffffffff804297d017ffffffffffffffe0c2d58ab8000000000000001a8e35bad <|
  consChunk 288 0x7ffffffffffffff90d90599c8000000000000008de657e308000000000000001e17d46cb <|
  consChunk 288 0x80000000000000041b3d48af80000000000000084dc9de7e7ffffffffffffffb27ea3784 <|
  consChunk 288 0x8000000000000001229417db800000000000000379b225767ffffffffffffffbf34245e4 <|
  consChunk 288 0x80000000029638381ac22c3d80000000031aff400573f2d27ffffffffffffffdeb02ce2e <|
  consChunk 288 0x800000000016251201df909580000000003670e5f930758f80000000011065f30d30cea4 <|
  consChunk 288 0x80000000000da30c8a2f836680000000004d8399cadfeeac80000000003c691e28156881 <|
  consChunk 288 0x800000000006f066317fc6d380000000001cea099af94f33800000000042af5b3108f7bf <|
  consChunk 288 0x800000000021bcf8266c064c8000000000065909ea1b9eda8000000000047f67e8e7f2cc <|
  consChunk 288 0x80000000001ac12c1898b1c080000000000509b847addaa980000000001a8ccde674441c <|
  consChunk 288 0x8000000000147cf6dc690d5b80000000001580a5f4d9d42e800000000016001b7ec9b6b7 <|
  consChunk 288 0x800000000007e25300c515e680000000000b404b0c328cc180000000000a729926ecd16d <|
  consChunk 288 0x80000000000000001c5c77e2800000000006019d486fdde6800000000004b8df15093c81 <|
  0x8000000000004cac027bd5f08000000000004d523ea12638800000000000000001c632f0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `209` pass. -/
theorem node0209_first : firstCheck 209 node0209 = true := by
  cega

/-- The fields `13` to `24` of the node `209` pass. -/
theorem node0209_second : fieldsCheck 13 12 209 node0209 = true := by
  cega

/-- The stored value of the node `210`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0210 : ℕ :=
  consChunk 288 0x80000000000000276e607075800000000000003da79a51db7fffffffffffffbcc2b6f9c5 <|
  consChunk 288 0x7ffffffffffffff4a372814d800000000000000008b553ee7fffffffffffffeefd5a8143 <|
  consChunk 288 0x800000000000000ff48346f67ffffffffffffff956313b2d800000000000000febd08ccb <|
  consChunk 288 0x80000000000000002e57c3f480000000000000047cd945597ffffffffffffff5083bf759 <|
  consChunk 288 0x7ffffffffffffff7c9478f9d7ffffffffffffffdf78369dc8000000000000001f992aaf7 <|
  consChunk 288 0x7ffffffffffffff8fc97f0708000000000000008ec73e1198000000000000001c7e5090f <|
  consChunk 288 0x800000000000000417274399800000000000000831fe44bb7ffffffffffffffb45661f77 <|
  consChunk 288 0x8000000000000001740478ab80000000000000035cd8b5b07ffffffffffffffc3e759d66 <|
  consChunk 288 0x800000000296da0904ca76d480000000031ebcc7e2fbb0737ffffffffffffffe1363b2ce <|
  consChunk 288 0x800000000016aab9f00d413d800000000034b9262d20322180000000010dbd134a3800e9 <|
  consChunk 288 0x80000000000dac66a7b7c4d180000000004e411dd5320b2480000000003e0bf2f12b5d3b <|
  consChunk 288 0x80000000000676f286211d6f80000000001ba73b4dde5c26800000000041d7e5107e8916 <|
  consChunk 288 0x800000000021c97c59a41793800000000006d249730151c6800000000004c7a0dca5fb36 <|
  consChunk 288 0x80000000001b0301151f65d280000000000509d467d2c87180000000001b935b4c7db4ab <|
  consChunk 288 0x800000000013bfbd94e98da0800000000015887795803dbf80000000001607512074e2d0 <|
  consChunk 288 0x800000000007e30264bb181c80000000000a632f7b941fb780000000000a6601b8c6d0ea <|
  consChunk 288 0x80000000000000001c7936448000000000060a5979b2b78e800000000004ce12a472c615 <|
  0x8000000000004cfdcf2811c48000000000004da3d1466400800000000000000001c7ba8b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `210` pass. -/
theorem node0210_first : firstCheck 210 node0210 = true := by
  cega

/-- The fields `13` to `24` of the node `210` pass. -/
theorem node0210_second : fieldsCheck 13 12 210 node0210 = true := by
  cega

/-- The stored value of the node `211`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0211 : ℕ :=
  consChunk 288 0x80000000000000273e880502800000000000003dad66e3457fffffffffffffbc9de73f2c <|
  consChunk 288 0x7ffffffffffffff4585da1f1800000000000000063f198977fffffffffffffef4ee6a279 <|
  consChunk 288 0x800000000000000fe3c23fd77ffffffffffffff95031b19780000000000000100f378f25 <|
  consChunk 288 0x800000000000000061f231ce80000000000000042f5ee2ab7ffffffffffffff54489db66 <|
  consChunk 288 0x7ffffffffffffff79037e17d7ffffffffffffffde3255a85800000000000000249b630de <|
  consChunk 288 0x7ffffffffffffff8edfb16c38000000000000008f8737ba58000000000000001aeec222b <|
  consChunk 288 0x8000000000000004119ce48a8000000000000008133f59a27ffffffffffffffb634ddefd <|
  consChunk 288 0x8000000000000001c4dcc03280000000000000033eab57a47ffffffffffffffc8b1ddcac <|
  consChunk 288 0x8000000002977748de0089f88000000003227cfe981bb1c17ffffffffffffffe3c3f5900 <|
  consChunk 288 0x8000000000173a3c424a0de78000000000330939ee4de84280000000010b1148ce742c5f <|
  consChunk 288 0x80000000000db305fdec5b5680000000004eef9dc944bb5c80000000003fac97c9ee9461 <|
  consChunk 288 0x8000000000060a0249b9754a80000000001a66619ecbc7da800000000040f132691d5429 <|
  consChunk 288 0x800000000021d426996b124880000000000756349ef523e080000000000516226d1bf1f6 <|
  consChunk 288 0x80000000001b3c079f7191498000000000050b17b66a020e80000000001c965ab66590c4 <|
  consChunk 288 0x800000000012fa42cde670f98000000000158f75b292f44f8000000000160468305b75bb <|
  consChunk 288 0x800000000007e55cafc8735e8000000000099090c34b47f680000000000a57b4936dbd1b <|
  consChunk 288 0x80000000000000001c95a67f800000000006158b55025439800000000004f38d182017f8 <|
  0x8000000000004d50929d15e58000000000004df656d81314800000000000000001c93e8f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `211` pass. -/
theorem node0211_first : firstCheck 211 node0211 = true := by
  cega

/-- The fields `13` to `24` of the node `211` pass. -/
theorem node0211_second : fieldsCheck 13 12 211 node0211 = true := by
  cega

/-- The stored value of the node `212`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0212 : ℕ :=
  consChunk 288 0x80000000000000270e29f814800000000000003db27859b67fffffffffffffbc79bf948b <|
  consChunk 288 0x7ffffffffffffff40ef07fc58000000000000000be6a9b5a7fffffffffffffefa072d88f <|
  consChunk 288 0x800000000000000fd07269ce7ffffffffffffff94b1988e58000000000000010305aa814 <|
  consChunk 288 0x800000000000000095a466b98000000000000003e10621c57ffffffffffffff582dc2b55 <|
  consChunk 288 0x7ffffffffffffff7591aebb77ffffffffffffffdcf148124800000000000000299261570 <|
  consChunk 288 0x7ffffffffffffff8e1c826a580000000000000090256e0f18000000000000001969fafcf <|
  consChunk 288 0x80000000000000040aa1f5e68000000000000007f19004437ffffffffffffffb819d6cff <|
  consChunk 288 0x800000000000000214fb74fc80000000000000031f3a9e5c7ffffffffffffffcd922c6a3 <|
  consChunk 288 0x8000000002980c0acfb199828000000003263ba80a2d1d5e7ffffffffffffffe657f33a8 <|
  consChunk 288 0x800000000017d472dc6a1c2a800000000031611f7bac042b80000000010860ae3d749d34 <|
  consChunk 288 0x80000000000db71f065abffa80000000004f904b681eb6b08000000000414c2c0af66e77 <|
  consChunk 288 0x800000000005a9ef5582278280000000001928d41dc17a2180000000003ffcdde4af182c <|
  consChunk 288 0x800000000021dcf2a77d13e5800000000007e3ee9ec3d7dc8000000000056aa5657f19e6 <|
  consChunk 288 0x80000000001b6bc7616f531a8000000000050d7dff212cff80000000001d945ca0ae47e8 <|
  consChunk 288 0x8000000000122d4e896bc9a980000000001595a5514efa6d800000000015f716c04f75e9 <|
  consChunk 288 0x800000000007e9969fcb8bbf800000000008c963fa690a3380000000000a47d4f4b1d3ad <|
  consChunk 288 0x80000000000000001cb1c89e800000000006232e84268c2580000000000528e69ee6e50c <|
  0x8000000000004da3bcfd71948000000000004e493f736a1c800000000000000001cabef1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `212` pass. -/
theorem node0212_first : firstCheck 212 node0212 = true := by
  cega

/-- The fields `13` to `24` of the node `212` pass. -/
theorem node0212_second : fieldsCheck 13 12 212 node0212 = true := by
  cega

/-- The stored value of the node `213`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0213 : ℕ :=
  consChunk 288 0x8000000000000026dce894b7800000000000003db66892497fffffffffffffbc56a42f36 <|
  consChunk 288 0x7ffffffffffffff3c6f0192880000000000000011861dba67fffffffffffffeff24bd8d9 <|
  consChunk 288 0x800000000000000fbacb7c8c7ffffffffffffff946d5550c80000000000000104f6f1291 <|
  consChunk 288 0x8000000000000000c94b811980000000000000039203cb967ffffffffffffff5c2f98ef0 <|
  consChunk 288 0x7ffffffffffffff7241972a57ffffffffffffffdbb54b1808000000000000002e7b0a0df <|
  consChunk 288 0x7ffffffffffffff8d811981480000000000000090a0a9dce80000000000000017f0e08d3 <|
  consChunk 288 0x8000000000000004023a0c878000000000000007ccee33b87ffffffffffffffba053a9ad <|
  consChunk 288 0x80000000000000026443a1ff8000000000000002fe9662297ffffffffffffffd2870f0ac <|
  consChunk 288 0x80000000029893ac4d0c2d90800000000329f3ae56e8ca287ffffffffffffffe8f0dbfb7 <|
  consChunk 288 0x8000000000187ac11be76f1880000000002fc11efb92730a800000000105a932af0c5850 <|
  consChunk 288 0x80000000000db8f7024584b780000000005024ce6e5bdaf9800000000042ec6c0dcd189c <|
  consChunk 288 0x80000000000556f17a74d228800000000017efea81e203c680000000003efcc7154adb68 <|
  consChunk 288 0x800000000021e3daab0041f68000000000087a6d27414cd1800000000005c4c39433d924 <|
  consChunk 288 0x80000000001b91c4338a9c0380000000000510ff55a00fa480000000001e8bcb723c33b7 <|
  consChunk 288 0x80000000001159ab2a5d296e8000000000159b0c38251170800000000015df09ed776bb6 <|
  consChunk 288 0x800000000007efe760ebcbd98000000000080e8cf813414f80000000000a368818ede6c3 <|
  consChunk 288 0x80000000000000001ccd9cb0800000000006333f6c3a17ea8000000000056d9fc25947a4 <|
  0x8000000000004df69b0f36f68000000000004e9bd7d91366800000000000000001cc3ba6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `213` pass. -/
theorem node0213_first : firstCheck 213 node0213 = true := by
  cega

/-- The fields `13` to `24` of the node `213` pass. -/
theorem node0213_second : fieldsCheck 13 12 213 node0213 = true := by
  cega

/-- The stored value of the node `214`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0214 : ℕ :=
  consChunk 288 0x8000000000000026aa527bee800000000000003db8bc2f6c7fffffffffffffbc350dec4b <|
  consChunk 288 0x7ffffffffffffff380152c2780000000000000017226d7797ffffffffffffff044ceaa65 <|
  consChunk 288 0x800000000000000fa30debce7ffffffffffffff9434e34f280000000000000106cb41a5e <|
  consChunk 288 0x8000000000000000fcc1b79d80000000000000034291d0897ffffffffffffff604a19fdb <|
  consChunk 288 0x7ffffffffffffff6f15f1ea67ffffffffffffffda7eb6c55800000000000000335206f12 <|
  consChunk 288 0x7ffffffffffffff8d0ea85b880000000000000090f78d862800000000000000168452a8d <|
  consChunk 288 0x8000000000000003f869b0e68000000000000007a55692ed7ffffffffffffffbbf715eea <|
  consChunk 288 0x8000000000000002b29afe9f8000000000000002dccf07b07ffffffffffffffd78f70789 <|
  consChunk 288 0x80000000029909d7d4e1f02b80000000032da03afaf6002a7ffffffffffffffeb8d57ef5 <|
  consChunk 288 0x8000000000192ebc2c4329ef80000000002e29c49263f268800000000102e917e4762e74 <|
  consChunk 288 0x80000000000db8d393ee78f7800000000050aed42d6ea2088000000000448f3115bfc0ef <|
  consChunk 288 0x800000000005111d948105b7800000000016bcd8bd48574b80000000003df2bd5e446028 <|
  consChunk 288 0x800000000021e8d857dac649800000000009188ea1a9b34d80000000000624057029e395 <|
  consChunk 288 0x80000000001bad8e63d6b8c880000000000515929417aa3a80000000001f7b10dd792708 <|
  consChunk 288 0x80000000001080382a7d769f8000000000159fb01c5f3308800000000015bbfe01d87236 <|
  consChunk 288 0x800000000007f8851dcbac5880000000000760e5020b6b2180000000000a23f667d024eb <|
  consChunk 288 0x80000000000000001ce922c780000000000645b743fa8d16800000000005c122e35ffcd8 <|
  0x8000000000004e488c5ce44e8000000000004eed7f7916f0800000000000000001cdb4a1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `214` pass. -/
theorem node0214_first : firstCheck 214 node0214 = true := by
  cega

/-- The fields `13` to `24` of the node `214` pass. -/
theorem node0214_second : fieldsCheck 13 12 214 node0214 = true := by
  cega

/-- The stored value of the node `215`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0215 : ℕ :=
  consChunk 288 0x800000000000002675fc0703800000000000003db8fd51197fffffffffffffbc15708e34 <|
  consChunk 288 0x7ffffffffffffff33a1d75a98000000000000001cc03dc957ffffffffffffff09852f213 <|
  consChunk 288 0x800000000000000f8975efb17ffffffffffffff9406ee1e08000000000000010886494a3 <|
  consChunk 288 0x80000000000000012fe393998000000000000002f2e6bf5c7ffffffffffffff64797de4f <|
  consChunk 288 0x7ffffffffffffff6c11445557ffffffffffffffd94deaeb2800000000000000381438864 <|
  consChunk 288 0x7ffffffffffffff8cc62d1098000000000000009128da38080000000000000015251228f <|
  consChunk 288 0x8000000000000003ed37780a80000000000000077ac8cd997ffffffffffffffbdef7d146 <|
  consChunk 288 0x8000000000000002ffe792f88000000000000002b9f6c49a7ffffffffffffffdcaa27870 <|
  consChunk 288 0x8000000002996b78fba6cf758000000003313dc52bc4bade7ffffffffffffffee2bff3d7 <|
  consChunk 288 0x800000000019f1c6d2b6b71080000000002c9bca0b4a79008000000001001f5e5640b496 <|
  consChunk 288 0x80000000000db6eac5b1d0578000000000512fa0db0f2b1280000000004635eb0d896f15 <|
  consChunk 288 0x800000000004d86d4c9104e180000000001590969a2cb99a80000000003ce03376d27c8f <|
  consChunk 288 0x800000000021ebe6574c7ce7800000000009bd35d11a31b980000000000687f3b66b23ce <|
  consChunk 288 0x80000000001bbed267f276ed8000000000051b3039aab24080000000002060bd963b5d02 <|
  consChunk 288 0x80000000000fa1f94fc799c6800000000015a395c0fcdb018000000000158dd5b1b0fc11 <|
  consChunk 288 0x800000000008039fd7bd2525800000000006c13f1cc4e39280000000000a104b9f1c8c39 <|
  consChunk 288 0x80000000000000001d045b008000000000065a86f5bd85f680000000000622c4b96785be <|
  0x8000000000004e991b218d298000000000004f3dc0b1d09d800000000000000001cf29d6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `215` pass. -/
theorem node0215_first : firstCheck 215 node0215 = true := by
  cega

/-- The fields `13` to `24` of the node `215` pass. -/
theorem node0215_second : fieldsCheck 13 12 215 node0215 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
