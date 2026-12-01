/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0026
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `304` to `311` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `304` to `311`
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

* `node0304` to `node0311`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0304_first`, `_second` to `node0311_first`, `_second`: the two tests of a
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

/-- The stored value of the node `304`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0304 : ℕ :=
  consChunk 288 0x800000000000000a197bdb1080000000000000271f32fb177fffffffffffffcb5d87e3ae <|
  consChunk 288 0x7ffffffffffffff3eefbd95f800000000000000fa99e16d28000000000000008ed6044e3 <|
  consChunk 288 0x7ffffffffffffffa7642ee117fffffffffffffffee9e847b80000000000000032f9f923a <|
  consChunk 288 0x80000000000000025f87eec17ffffffffffffff9b4683cf580000000000000089b536462 <|
  consChunk 288 0x80000000000000029ecd6d6a7ffffffffffffffcc0a2e35780000000000000010af0342d <|
  consChunk 288 0x8000000000000003b7ba14467ffffffffffffffb4002d12c800000000000000188eae665 <|
  consChunk 288 0x800000000000000073b647f57ffffffffffffffb3d36f524800000000000000367b87eb6 <|
  consChunk 288 0x7ffffffffffffffc6ac91a7480000000000000009856f31680000000000000013317ceeb <|
  consChunk 288 0x800000000221228078f1af4480000000041c55d80f5e6baf7fffffffffffffff0469d1d0 <|
  consChunk 288 0x80000000009b3230a34f9a5080000000005665e60523727080000000002060927bc4342a <|
  consChunk 288 0x8000000000009a1324f6ea00800000000006d7b35a98bed680000000004835951758d52b <|
  consChunk 288 0x800000000013dc1134a0b94080000000003acb2f17ed427c800000000029957ee81d9705 <|
  consChunk 288 0x80000000001750a7dc305db880000000000595dbfb7abdf9800000000005bdbca09f3174 <|
  consChunk 288 0x80000000000b3e705ceb7c3d80000000002585425e6c03f58000000000075b1b65ded7ae <|
  consChunk 288 0x80000000000f5c817c07aa9780000000000d31b68e0a4ba0800000000011fb84c858a4f0 <|
  consChunk 288 0x80000000000da30532e7e4c98000000000022bd9b24eced68000000000087d47e174bfa6 <|
  consChunk 288 0x800000000000000023a70a1080000000000c11b2ccbaad74800000000008ab57dd90bc43 <|
  0x80000000000067ec79ed0321800000000000682e358645d3800000000000000002a7303d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `304` pass. -/
theorem node0304_first : firstCheck 304 node0304 = true := by
  cega

/-- The fields `13` to `24` of the node `304` pass. -/
theorem node0304_second : fieldsCheck 13 12 304 node0304 = true := by
  cega

/-- The stored value of the node `305`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0305 : ℕ :=
  consChunk 288 0x8000000000000009ce26a80c8000000000000026a9bc1b287fffffffffffffcbd9948913 <|
  consChunk 288 0x7ffffffffffffff42d327504800000000000000f8994d25c8000000000000008ff12fc50 <|
  consChunk 288 0x7ffffffffffffffa5b9d0554800000000000000002ea50fd8000000000000002f573f214 <|
  consChunk 288 0x80000000000000023ca2e8337ffffffffffffff9dddb833d80000000000000088a419cdc <|
  consChunk 288 0x8000000000000002bf8a096a7ffffffffffffffcd07b856c8000000000000000de28321b <|
  consChunk 288 0x8000000000000003a978bde87ffffffffffffffb394cabd180000000000000017df9436c <|
  consChunk 288 0x80000000000000007b225eb27ffffffffffffffb6a000ec2800000000000000361b2a2fa <|
  consChunk 288 0x7ffffffffffffffc4e5f49158000000000000000a343f1cc8000000000000000f9e3ec73 <|
  consChunk 288 0x80000000021e9032183d544b80000000041e2ed774bc14447fffffffffffffff03126069 <|
  consChunk 288 0x80000000009b92bed620969080000000005870ca0132ae8780000000001f1ec20afa63a6 <|
  consChunk 288 0x800000000000a27d2fc3e8bb800000000006b62d2f7ea25a80000000004666114fe4b577 <|
  consChunk 288 0x800000000012f04e648a8f5b80000000003aa224e8af1e0980000000002b13ab7f45dbc5 <|
  consChunk 288 0x8000000000173e59da8a68f08000000000060a656b2b7aea8000000000054dbf9e09d069 <|
  consChunk 288 0x80000000000b76af0c5e2fdc800000000025a2b0d53fe859800000000007f54b5734e3c8 <|
  consChunk 288 0x80000000000e5a33f929ea0a80000000000d17febbd6777b8000000000118dfd5b5986a8 <|
  consChunk 288 0x80000000000e17e5f62ad7d6800000000001e5d05b288971800000000008fd6e7d188dbc <|
  consChunk 288 0x800000000000000023bdac2880000000000c0d4770d4f55f8000000000093cfc74594183 <|
  0x8000000000006830ebd3934480000000000068709c828ba8800000000000000002aa1d40

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `305` pass. -/
theorem node0305_first : firstCheck 305 node0305 = true := by
  cega

/-- The fields `13` to `24` of the node `305` pass. -/
theorem node0305_second : fieldsCheck 13 12 305 node0305 = true := by
  cega

/-- The stored value of the node `306`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0306 : ℕ :=
  consChunk 288 0x800000000000000984623ff080000000000000263415ee2b7fffffffffffffcc56e904fd <|
  consChunk 288 0x7ffffffffffffff46c3a9a2c800000000000000f67842a6580000000000000090e6fbae0 <|
  consChunk 288 0x7ffffffffffffffa429a3114800000000000000016d10d2f8000000000000002bbeacb6f <|
  consChunk 288 0x80000000000000021a2092d97ffffffffffffffa0791b3cc800000000000000877cfe0d7 <|
  consChunk 288 0x8000000000000002de38ab1e7ffffffffffffffce0b006e38000000000000000b2b0759b <|
  consChunk 288 0x800000000000000399ce0b587ffffffffffffffb344f7a2080000000000000017247d880 <|
  consChunk 288 0x80000000000000008214b5187ffffffffffffffb97919a2c80000000000000035aeae178 <|
  consChunk 288 0x7ffffffffffffffc344a24158000000000000000ad2807b68000000000000000c19de14d <|
  consChunk 288 0x80000000021bf7a496117a31800000000420017bc965d1c07fffffffffffffff02c94af5 <|
  consChunk 288 0x80000000009be661e8ca293a80000000005a7f093528c3ce80000000001de743c5769e48 <|
  consChunk 288 0x800000000000acd47cb45fea800000000006a368777e2bcc80000000004494c7b5b8b43f <|
  consChunk 288 0x800000000012055d75d020f980000000003a686befa3104780000000002c908bbfdc2d7d <|
  consChunk 288 0x8000000000172c5a137f3a668000000000068b8e1106d22f800000000004e329ecc76162 <|
  consChunk 288 0x80000000000baa97afb41cd3800000000025b7829c67ea7f800000000008911b8fa5f8ea <|
  consChunk 288 0x80000000000d5a0410a604a280000000000cff319178a10a800000000011178b6ece3cd9 <|
  consChunk 288 0x80000000000e8b3dfd2a143b800000000001ad4fe682991080000000000983a14bb20ed1 <|
  consChunk 288 0x800000000000000023d4d1b580000000000c0163c1d05c3b800000000009ccfc7497ab04 <|
  0x8000000000006874f9659fdc80000000000068b2991dc8bb800000000000000002ad0595

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `306` pass. -/
theorem node0306_first : firstCheck 306 node0306 = true := by
  cega

/-- The fields `13` to `24` of the node `306` pass. -/
theorem node0306_second : fieldsCheck 13 12 306 node0306 = true := by
  cega

/-- The stored value of the node `307`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0307 : ℕ :=
  consChunk 288 0x80000000000000093bb5bb1f8000000000000025bdbcf07f7fffffffffffffccd6082fdc <|
  consChunk 288 0x7ffffffffffffff4abb18e6a800000000000000f43d1550780000000000000091be0855a <|
  consChunk 288 0x7ffffffffffffffa2b7d7cd880000000000000002a35cf6980000000000000028358b299 <|
  consChunk 288 0x8000000000000001f7f3f6ac7ffffffffffffffa31a34511800000000000000863d326e3 <|
  consChunk 288 0x8000000000000002faf47d287ffffffffffffffcf145510680000000000000008874b1ba <|
  consChunk 288 0x800000000000000388ddba8b7ffffffffffffffb30ef625b800000000000000165e28e8d <|
  consChunk 288 0x8000000000000000887d0edc7ffffffffffffffbc5b978198000000000000003536a89ba <|
  consChunk 288 0x7ffffffffffffffc1c9878a58000000000000000b5f6da4380000000000000008a6e60a7 <|
  consChunk 288 0x800000000219557f0a6c6898800000000421c8d358dc36ea7fffffffffffffff038dc9e1 <|
  consChunk 288 0x80000000009c2f4bf38b313a80000000005c9287b73a48a980000000001cba60d6a73162 <|
  consChunk 288 0x800000000000b907e1c9aef18000000000069f36f5dc1704800000000042c3653ab3fa97 <|
  consChunk 288 0x8000000000111b9b1d41fb5880000000003a1d1fc4c7d88780000000002e0a50ffbd8046 <|
  consChunk 288 0x8000000000171a9f86e88adb80000000000719363876ad498000000000047e1b3be76bb0 <|
  consChunk 288 0x80000000000bda09194955c0800000000025c3d73d3025498000000000092df48faf6115 <|
  consChunk 288 0x80000000000c5d63ca41184b80000000000ce7571cd626dc80000000001098fc8c2d7fbd <|
  consChunk 288 0x80000000000efc3ff23ce7e08000000000018250e26056c880000000000a0f89f90c6a5e <|
  consChunk 288 0x800000000000000023ec803a80000000000bede37b373c0580000000000a5a42c37d1043 <|
  0x80000000000068b8355a695980000000000068f3be0840b7800000000000000002afe928

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `307` pass. -/
theorem node0307_first : firstCheck 307 node0307 = true := by
  cega

/-- The fields `13` to `24` of the node `307` pass. -/
theorem node0307_second : fieldsCheck 13 12 307 node0307 = true := by
  cega

/-- The stored value of the node `308`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0308 : ℕ :=
  consChunk 288 0x8000000000000008f39e7fc680000000000000254623246b7fffffffffffffcd577f06ed <|
  consChunk 288 0x7ffffffffffffff4eb2e9f80800000000000000f1ee88800800000000000000927d78604 <|
  consChunk 288 0x7ffffffffffffffa168d6db280000000000000003cfa33fb80000000000000024c16c291 <|
  consChunk 288 0x8000000000000001d60e9a417ffffffffffffffa5c2af08680000000000000084e1db984 <|
  consChunk 288 0x800000000000000315db4d487ffffffffffffffd02411cf580000000000000005f5e2206 <|
  consChunk 288 0x800000000000000376ccf3b77ffffffffffffffb2f0e5e34800000000000000158d5b8c8 <|
  consChunk 288 0x80000000000000008e4bd9657ffffffffffffffbf444472580000000000000034b3c0dc2 <|
  consChunk 288 0x7ffffffffffffffc0758a4638000000000000000bda52fdc8000000000000000547e7da9 <|
  consChunk 288 0x800000000216a783fe0312c3800000000423816473a2769f7fffffffffffffff055df41e <|
  consChunk 288 0x80000000009c6f19629ebc7080000000005eacb4916387fb80000000001b9887508dbe97 <|
  consChunk 288 0x800000000000c705624cd6e3800000000006a958993d4f54800000000040f3304a2427dc <|
  consChunk 288 0x80000000001033895d26316a800000000039bfaedcd9704380000000002f7f673afed46a <|
  consChunk 288 0x80000000001709209e9d07a1800000000007b331190af5548000000000041ebcac4d4714 <|
  consChunk 288 0x80000000000c04e322ff793b800000000025c7c598ae3e33800000000009cb36a7a7f8d8 <|
  consChunk 288 0x80000000000b65aaf610062580000000000cd076d54a8c86800000000010131637d8fbf6 <|
  consChunk 288 0x80000000000f6a22716ebc9380000000000164b2549da11e80000000000aa0ca475cdd11 <|
  consChunk 288 0x80000000000000002404bd5280000000000bd2b60dd0ec5380000000000ae3c331a93f8a <|
  0x80000000000068fa5a22e2c18000000000006933c5abeb1b800000000000000002b2c7e2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `308` pass. -/
theorem node0308_first : firstCheck 308 node0308 = true := by
  cega

/-- The fields `13` to `24` of the node `308` pass. -/
theorem node0308_second : fieldsCheck 13 12 308 node0308 = true := by
  cega

/-- The stored value of the node `309`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0309 : ℕ :=
  consChunk 288 0x8000000000000008abae19f78000000000000024cccf9d5c7fffffffffffffcddbc65309 <|
  consChunk 288 0x7ffffffffffffff52a572f30800000000000000ef9269714800000000000000932b59cd9 <|
  consChunk 288 0x7ffffffffffffffa040517ac80000000000000004f0433ca80000000000000021671ce01 <|
  consChunk 288 0x8000000000000001b46667a17ffffffffffffffa873c01fe8000000000000008368bbaa5 <|
  consChunk 288 0x80000000000000032f067f587ffffffffffffffd13a865ac8000000000000000375b8c44 <|
  consChunk 288 0x800000000000000363bdf7a47ffffffffffffffb2e91496380000000000000014b2c7321 <|
  consChunk 288 0x800000000000000093734c717ffffffffffffffc23025c4c8000000000000003426927c4 <|
  consChunk 288 0x7ffffffffffffffbf495a4dd8000000000000000c42a4e2a80000000000000001ff39a9f <|
  consChunk 288 0x800000000213ed12709f038f80000000042529f24368f8177fffffffffffffff0835a95f <|
  consChunk 288 0x80000000009ca6739e41ca1c800000000060ce27b311fdad80000000001a82315378bee9 <|
  consChunk 288 0x800000000000d6bcd29fb186800000000006c18fbae9ce2f80000000003f24e05a84f0ac <|
  consChunk 288 0x80000000000f4dd88d125fa5800000000039500393aeca99800000000030eea908c570c1 <|
  consChunk 288 0x800000000016f7d35e25b98d8000000000085935477cfbcd800000000003c544174479af <|
  consChunk 288 0x80000000000c2b02a6387d79800000000025c3526328059180000000000a682ea8f972bc <|
  consChunk 288 0x80000000000a74115b38647c80000000000cba971a2b034d80000000000f868cba556de5 <|
  consChunk 288 0x80000000000fd424f51e96d2800000000001543c8e6687ad80000000000b36ff5847c568 <|
  consChunk 288 0x8000000000000000241d8eb980000000000bafe1b6ddee2e80000000000b687f0933fb3f <|
  0x800000000000693b5b3a420e8000000000006972a37d09c6800000000000000002b5a1ac

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `309` pass. -/
theorem node0309_first : firstCheck 309 node0309 = true := by
  cega

/-- The fields `13` to `24` of the node `309` pass. -/
theorem node0309_second : fieldsCheck 13 12 309 node0309 = true := by
  cega

/-- The stored value of the node `310`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0310 : ℕ :=
  consChunk 288 0x800000000000000863a3ca2780000000000000245179914e7fffffffffffffce63289cae <|
  consChunk 288 0x7ffffffffffffff568efbb59800000000000000ed2c5e29e80000000000000093cb4a3d4 <|
  consChunk 288 0x7ffffffffffffff9f407868080000000000000006043139e8000000000000001e29c22b9 <|
  consChunk 288 0x800000000000000192fa9a1e7ffffffffffffffab2da368780000000000000081d0da9cb <|
  consChunk 288 0x8000000000000003468522d67ffffffffffffffd257dfe0980000000000000001067f37b <|
  consChunk 288 0x80000000000000034fcc8e5c7ffffffffffffffb2f6431ad80000000000000013cef5bc1 <|
  consChunk 288 0x800000000000000097e842b67ffffffffffffffc51cbf1be800000000000000338f92d4a <|
  consChunk 288 0x7ffffffffffffffbe4548a0a8000000000000000c98108b17fffffffffffffffecebea81 <|
  consChunk 288 0x800000000211274c95b34325800000000426c3c495c875ba7fffffffffffffff0c0dbd9a <|
  consChunk 288 0x80000000009cd4eb5a15d823800000000062f66fc7d46bcc80000000001977c966971060 <|
  consChunk 288 0x800000000000e8221d902707800000000006e7b562381dd480000000003d5897551f1fd8 <|
  consChunk 288 0x80000000000e6b64db0fc04b800000000038ce935a054ca7800000000032577bf796c4b3 <|
  consChunk 288 0x800000000016e6ada12f13e68000000000090ad05c1ef94880000000000371f307e24e5f <|
  consChunk 288 0x80000000000c4c3fb1d60947800000000025b66c0a2761e480000000000b040f5d1be193 <|
  consChunk 288 0x80000000000989aed99c1f1480000000000ca5bcdc0db13f80000000000ef400e3261828 <|
  consChunk 288 0x800000000010399335f592bc80000000000150a4ef177bc180000000000bd1c445754068 <|
  consChunk 288 0x80000000000000002436fa4980000000000b85849c2ff09c80000000000be78896f6bc85 <|
  0x800000000000697b56dcf33980000000000069b075b11f6f800000000000000002b87670

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `310` pass. -/
theorem node0310_first : firstCheck 310 node0310 = true := by
  cega

/-- The fields `13` to `24` of the node `310` pass. -/
theorem node0310_second : fieldsCheck 13 12 310 node0310 = true := by
  cega

/-- The stored value of the node `311`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0311 : ℕ :=
  consChunk 288 0x80000000000000081b7c3b788000000000000023d4190d577fffffffffffffceedb21756 <|
  consChunk 288 0x7ffffffffffffff5a6e62fce800000000000000eabd2bac4800000000000000945da2099 <|
  consChunk 288 0x7ffffffffffffff9e69834ee800000000000000070b25a1d8000000000000001b0a4f667 <|
  consChunk 288 0x800000000000000171d6a2b07ffffffffffffffadef4ef63800000000000000801aea417 <|
  consChunk 288 0x80000000000000035c5873a97ffffffffffffffd37c19a1c7fffffffffffffffea8e8741 <|
  consChunk 288 0x80000000000000033b0bf9ac7ffffffffffffffb317cf96580000000000000012e23ed4b <|
  consChunk 288 0x80000000000000009ba29e117ffffffffffffffc8083a76580000000000000032eefed9b <|
  consChunk 288 0x7ffffffffffffffbd692daf08000000000000000cda8468f7fffffffffffffffbb7c44d6 <|
  consChunk 288 0x80000000020e58db09599817800000000428526195a356b87fffffffffffffff10db94df <|
  consChunk 288 0x80000000009cf911a04aa133800000000065241a9ce6de068000000000187991ff1104e3 <|
  consChunk 288 0x800000000000fb2e70db9eef8000000000071bc7357384a080000000003b8dfc3b6c37c6 <|
  consChunk 288 0x80000000000d8d29489a1acd8000000000383c50ae0a8bd6800000000033b9ce0265c79f <|
  consChunk 288 0x800000000016d5a55dafd152800000000009c7613f0eda088000000000032511f387d8b6 <|
  consChunk 288 0x80000000000c686e69e975bb800000000025a0ecece0327680000000000b9df1b11afa43 <|
  consChunk 288 0x800000000008a780950df08580000000000c91eb8001dc7d80000000000e5c04d0cf407d <|
  consChunk 288 0x80000000001099c653aca2b080000000000159919be8227f80000000000c70b34dae2e32 <|
  consChunk 288 0x8000000000000000245105ff80000000000b53d3afec681880000000000c60052d19010b <|
  0x80000000000069ba9d74565580000000000069ed8caaad9b800000000000000002bb4619

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `311` pass. -/
theorem node0311_first : firstCheck 311 node0311 = true := by
  cega

/-- The fields `13` to `24` of the node `311` pass. -/
theorem node0311_second : fieldsCheck 13 12 311 node0311 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
