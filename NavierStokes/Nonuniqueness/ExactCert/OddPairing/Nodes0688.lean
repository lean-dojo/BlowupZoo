/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0676
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5504` to `5511` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5504` to `5511`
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

* `node5504` to `node5511`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5504_first`, `_second` to `node5511_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5504`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5504 : ℕ :=
  consChunk 288 0x800000000000000067f9aff88000000000000001624769427ffffffffffffffbeef41b80 <|
  consChunk 288 0x80000000000000003e2ad24a7fffffffffffffff9cf9267b7fffffffffffffff8fafcef3 <|
  consChunk 288 0x7fffffffffffffffdce6629b80000000000000002fe02b087fffffffffffffffcc0c9ef6 <|
  consChunk 288 0x8000000000000000130eb2827fffffffffffffffedd606d8800000000000000027276170 <|
  consChunk 288 0x7ffffffffffffffff147c3137ffffffffffffffff2035882800000000000000012fdf1c4 <|
  consChunk 288 0x7ffffffffffffffffb31a02c8000000000000000111d585080000000000000000013f3cb <|
  consChunk 288 0x7ffffffffffffffffd6732d780000000000000000a40a13c7ffffffffffffffff8090f75 <|
  consChunk 288 0x7ffffffffffffffff8e7d19b7ffffffffffffffffe3c7c827ffffffffffffffff5218968 <|
  consChunk 288 0x800000000002115e1b7a7e2a80000000005ceb5e1381da1d7fffffffffffffffff54fdb7 <|
  consChunk 288 0x800000000000031e35e0b74b8000000000000b325e6f21d780000000000019d75fbb8d36 <|
  consChunk 288 0x80000000000007ef340b583d800000000000001340ea95bb800000000000019fe6596766 <|
  consChunk 288 0x800000000000003670c57960800000000000002e5570a33680000000000000f9f2ce0235 <|
  consChunk 288 0x8000000000000000ddbda6cd8000000000000002cd9c95378000000000000002d3d63c51 <|
  consChunk 288 0x80000000000000009510de6580000000000000014d569fb58000000000000006238a3b35 <|
  consChunk 288 0x800000000000000033dfd53c80000000000000072ae20450800000000000000020a64a3e <|
  consChunk 288 0x80000000000000018d6f8b718000000000000000457abec48000000000000005d842a268 <|
  consChunk 288 0x80000000000000002e5a74338000000000000000f86976ce8000000000000002b32ec656 <|
  0x8000000000007ef651f4f99a80000000000021493768599a80000000000000001a19d1e1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5504` pass. -/
theorem node5504_first : firstCheck 5504 node5504 = true := by
  cega

/-- The fields `13` to `24` of the node `5504` pass. -/
theorem node5504_second : fieldsCheck 13 12 5504 node5504 = true := by
  cega

/-- The stored value of the node `5505`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5505 : ℕ :=
  consChunk 288 0x80000000000000006681848580000000000000015cea5e1b7ffffffffffffffbfdb643c7 <|
  consChunk 288 0x80000000000000003d4687f07fffffffffffffff9e6647f27fffffffffffffff9154fbcc <|
  consChunk 288 0x7fffffffffffffffdd64ffdd80000000000000002f2fea7d7fffffffffffffffccca04ab <|
  consChunk 288 0x800000000000000012c98c077fffffffffffffffee15a28680000000000000002699fcf8 <|
  consChunk 288 0x7ffffffffffffffff17b91bf7ffffffffffffffff2390a67800000000000000012baeaaa <|
  consChunk 288 0x7ffffffffffffffffb408fdd800000000000000010de6d2b80000000000000000011ea22 <|
  consChunk 288 0x7ffffffffffffffffd72978d80000000000000000a1ca5617ffffffffffffffff827ca13 <|
  consChunk 288 0x7ffffffffffffffff902245d7ffffffffffffffffe451e907ffffffffffffffff549569f <|
  consChunk 288 0x8000000000020dd128b6247f80000000005c58fcd8f589117fffffffffffffffff56050b <|
  consChunk 288 0x800000000000031b0379a2578000000000000b1adb00ecde80000000000019b7a28d4d28 <|
  consChunk 288 0x80000000000007e395bcfc8c8000000000000012d09b43eb800000000000019bb162b326 <|
  consChunk 288 0x8000000000000035da98a564800000000000002e336ef4f280000000000000f79803f584 <|
  consChunk 288 0x8000000000000000d97fc7e58000000000000002cb396eb28000000000000002d223dded <|
  consChunk 288 0x8000000000000000934e24f280000000000000014b28afd4800000000000000608ad31e1 <|
  consChunk 288 0x800000000000000030bc972580000000000000071a6323c580000000000000002013b417 <|
  consChunk 288 0x80000000000000018b9eecb180000000000000004452b6478000000000000005cedbb2ea <|
  consChunk 288 0x80000000000000002da8596d8000000000000000f75e867d8000000000000002ab3e510b <|
  0x8000000000007ebc188640ed8000000000002128dc46ba6d80000000000000001a0099cc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5505` pass. -/
theorem node5505_first : firstCheck 5505 node5505 = true := by
  cega

/-- The fields `13` to `24` of the node `5505` pass. -/
theorem node5505_second : fieldsCheck 13 12 5505 node5505 = true := by
  cega

/-- The stored value of the node `5506`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5506 : ℕ :=
  consChunk 288 0x800000000000000064d10fa280000000000000015762e8b07ffffffffffffffc0c80b261 <|
  consChunk 288 0x80000000000000003c34c6a47fffffffffffffffa001b9e97fffffffffffffff932b8838 <|
  consChunk 288 0x7fffffffffffffffde0a6b1b80000000000000002e72d2f47fffffffffffffffcdaffb2a <|
  consChunk 288 0x800000000000000012734c407fffffffffffffffee71535b800000000000000025eac1fc <|
  consChunk 288 0x7ffffffffffffffff1c3c8dc7ffffffffffffffff26cf7508000000000000000126010d3 <|
  consChunk 288 0x7ffffffffffffffffb5f442080000000000000001094d40c8000000000000000001995ca <|
  consChunk 288 0x7ffffffffffffffffd754451800000000000000009eab4ea7ffffffffffffffff8453b6c <|
  consChunk 288 0x7ffffffffffffffff91fc5927ffffffffffffffffe4502e07ffffffffffffffff5786738 <|
  consChunk 288 0x8000000000020a4ffcfa8fa580000000005bc75507244fc77fffffffffffffffff5e1ed1 <|
  consChunk 288 0x800000000000031779cf2c6c8000000000000b043b9c345e8000000000001996e1483f5e <|
  consChunk 288 0x80000000000007d7e1ab431d8000000000000012658ea9578000000000000197bbf144f6 <|
  consChunk 288 0x80000000000000354ee4b2f4800000000000002dfe0a1b9380000000000000f56223f5b6 <|
  consChunk 288 0x8000000000000000d553fe898000000000000002c38cdcdd8000000000000002cd0cba81 <|
  consChunk 288 0x800000000000000090d06ea0800000000000000148c37f1a8000000000000005ef0d6ac0 <|
  consChunk 288 0x80000000000000002cce090980000000000000070a0ad1d880000000000000001da58d45 <|
  consChunk 288 0x800000000000000188aa6bc2800000000000000042f08df78000000000000005c5f11761 <|
  consChunk 288 0x80000000000000002cf8d4068000000000000000f58a86318000000000000002a3cf9d38 <|
  0x8000000000007e8242db433f8000000000002108c829a741800000000000000019e75559

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5506` pass. -/
theorem node5506_first : firstCheck 5506 node5506 = true := by
  cega

/-- The fields `13` to `24` of the node `5506` pass. -/
theorem node5506_second : fieldsCheck 13 12 5506 node5506 = true := by
  cega

/-- The stored value of the node `5507`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5507 : ℕ :=
  consChunk 288 0x800000000000000062f47478800000000000000151bd07847ffffffffffffffc1b48797f <|
  consChunk 288 0x80000000000000003aff300c7fffffffffffffffa1c157597fffffffffffffff95289ad5 <|
  consChunk 288 0x7fffffffffffffffdece8d4f80000000000000002dabde4e7fffffffffffffffceb5f522 <|
  consChunk 288 0x8000000000000000120f93d67fffffffffffffffeee3517980000000000000002520c68f <|
  consChunk 288 0x7ffffffffffffffff21c33607ffffffffffffffff29f58f8800000000000000011f24b94 <|
  consChunk 288 0x7ffffffffffffffffb8a8b5880000000000000001042d70d80000000000000000028fda0 <|
  consChunk 288 0x7ffffffffffffffffd70f7f8800000000000000009adacca7ffffffffffffffff86194a5 <|
  consChunk 288 0x7ffffffffffffffff94001097ffffffffffffffffe3de6d57ffffffffffffffff5ad3071 <|
  consChunk 288 0x80000000000206daa319ce8180000000005b3661586c0e467fffffffffffffffff6bde5a <|
  consChunk 288 0x8000000000000313b442150a8000000000000aeea4db5ca9800000000000197547bc6a19 <|
  consChunk 288 0x80000000000007cc1785c65f800000000000001211ccd75180000000000001941f71e4cd <|
  consChunk 288 0x8000000000000034d4ed233c800000000000002dbfcc247680000000000000f360f559d8 <|
  consChunk 288 0x8000000000000000d14b9cfe8000000000000002bb743a018000000000000002c7220af8 <|
  consChunk 288 0x80000000000000008f019a57800000000000000146ba36298000000000000005da7406e5 <|
  consChunk 288 0x800000000000000029d52f4d8000000000000006f9e890a080000000000000001b23df2a <|
  consChunk 288 0x800000000000000184f1ea7b8000000000000000421bf7ec8000000000000005bdf8ec06 <|
  consChunk 288 0x80000000000000002c4bda638000000000000000f333e3ba80000000000000029d36595b <|
  0x8000000000007e48a2df7b8880000000000020e8e243ed98800000000000000019ce17af

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5507` pass. -/
theorem node5507_first : firstCheck 5507 node5507 = true := by
  cega

/-- The fields `13` to `24` of the node `5507` pass. -/
theorem node5507_second : fieldsCheck 13 12 5507 node5507 = true := by
  cega

/-- The stored value of the node `5508`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5508 : ℕ :=
  consChunk 288 0x800000000000000061025d4e80000000000000014c0f88257ffffffffffffffc29f89e40 <|
  consChunk 288 0x800000000000000039b7be3a7fffffffffffffffa3922a1c7fffffffffffffff9737d4f4 <|
  consChunk 288 0x7fffffffffffffffdfa25e6680000000000000002ce0a6987fffffffffffffffcfcbfcdc <|
  consChunk 288 0x800000000000000011a518ad7fffffffffffffffef60e13680000000000000002449439d <|
  consChunk 288 0x7ffffffffffffffff27cff0f7ffffffffffffffff2d0937d8000000000000000117abfd3 <|
  consChunk 288 0x7ffffffffffffffffbbc79a580000000000000000fecbb788000000000000000003c83d2 <|
  consChunk 288 0x7ffffffffffffffffd68e5428000000000000000096ae3e57ffffffffffffffff87d2a65 <|
  consChunk 288 0x7ffffffffffffffff9617f8f7ffffffffffffffffe32ff397ffffffffffffffff5e4d00f <|
  consChunk 288 0x800000000002036fe3b2ca4d80000000005aa6252d76141b7fffffffffffffffff7ca1e9 <|
  consChunk 288 0x800000000000030fd3ae16218000000000000ada03803f418000000000001953257c6207 <|
  consChunk 288 0x80000000000007c03e9e53a68000000000000011df597a038000000000000190df31b9a7 <|
  consChunk 288 0x80000000000000346fd0a5a4800000000000002d83cf31b880000000000000f197e58b05 <|
  consChunk 288 0x8000000000000000cd5ff2238000000000000002b788482d8000000000000002c2ede2a1 <|
  consChunk 288 0x80000000000000008ec61681800000000000000145a983a98000000000000005cd514bfb <|
  consChunk 288 0x800000000000000029340e158000000000000006e9ece23c80000000000000001a6ac1c0 <|
  consChunk 288 0x80000000000000018118f2788000000000000000423255f88000000000000005b751ab4a <|
  consChunk 288 0x80000000000000002ba1630b8000000000000000f0ce192180000000000000029767294b <|
  0x8000000000007e0f0cb8586880000000000020c914f74a5a800000000000000019b4f193

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5508` pass. -/
theorem node5508_first : firstCheck 5508 node5508 = true := by
  cega

/-- The fields `13` to `24` of the node `5508` pass. -/
theorem node5508_second : fieldsCheck 13 12 5508 node5508 = true := by
  cega

/-- The stored value of the node `5509`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5509 : ℕ :=
  consChunk 288 0x80000000000000005f16e98380000000000000014676df5e7ffffffffffffffc3876eb34 <|
  consChunk 288 0x80000000000000003874bea97fffffffffffffffa55ca9a67fffffffffffffff993fe2dc <|
  consChunk 288 0x7fffffffffffffffe07340cd80000000000000002c18243e7fffffffffffffffd0de459a <|
  consChunk 288 0x8000000000000000113c26237fffffffffffffffefdcb88a80000000000000002374a06b <|
  consChunk 288 0x7ffffffffffffffff2dc7b8a7ffffffffffffffff3011fbe80000000000000001104c52f <|
  consChunk 288 0x7ffffffffffffffffbedbb0b80000000000000000f97cd3d8000000000000000004fb42a <|
  consChunk 288 0x7ffffffffffffffffd60fc8180000000000000000928f9d57ffffffffffffffff898625c <|
  consChunk 288 0x7ffffffffffffffff98293d27ffffffffffffffffe2841607ffffffffffffffff61bb181 <|
  consChunk 288 0x800000000002000d7dc817e580000000005a16ab585b3fbe7fffffffffffffffff8d28e6 <|
  consChunk 288 0x800000000000030bed6899e28000000000000ac6065a39188000000000001930cf0dc915 <|
  consChunk 288 0x80000000000007b4634430e68000000000000011c6d78be2800000000000018ddeeb09b1 <|
  consChunk 288 0x80000000000000341a7abc77800000000000002d4e1c536680000000000000eff6e16e68 <|
  consChunk 288 0x8000000000000000c97730a58000000000000002b89466d68000000000000002c109d84e <|
  consChunk 288 0x80000000000000008fce5572800000000000000145a964de8000000000000005c664ef76 <|
  consChunk 288 0x80000000000000002ac713aa8000000000000006d9f2324a80000000000000001be97d33 <|
  consChunk 288 0x80000000000000017d8c9840800000000000000042e079898000000000000005b1d92e78 <|
  consChunk 288 0x80000000000000002af964a78000000000000000eea60d3a800000000000000291f70b6e <|
  0x8000000000007dd575926a0380000000000020a95af023d38000000000000000199be6df

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5509` pass. -/
theorem node5509_first : firstCheck 5509 node5509 = true := by
  cega

/-- The fields `13` to `24` of the node `5509` pass. -/
theorem node5509_second : fieldsCheck 13 12 5509 node5509 = true := by
  cega

/-- The stored value of the node `5510`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5510 : ℕ :=
  consChunk 288 0x80000000000000005d4d7fb78000000000000001410edb517ffffffffffffffc46a9d289 <|
  consChunk 288 0x8000000000000000374bec3d7fffffffffffffffa709e77c7fffffffffffffff9b280df6 <|
  consChunk 288 0x7fffffffffffffffe12f173d80000000000000002b5924ff7fffffffffffffffd1d984ad <|
  consChunk 288 0x800000000000000010dccb0b7ffffffffffffffff049e94e800000000000000022b2d8a9 <|
  consChunk 288 0x7ffffffffffffffff3313a7c7ffffffffffffffff331717f8000000000000000109b68de <|
  consChunk 288 0x7ffffffffffffffffc172eae80000000000000000f4935118000000000000000005e3dcd <|
  consChunk 288 0x7ffffffffffffffffd5d0ee0800000000000000008ee62da7ffffffffffffffff8b39d63 <|
  consChunk 288 0x7ffffffffffffffff9a198da7ffffffffffffffffe2185417ffffffffffffffff64e5734 <|
  consChunk 288 0x800000000001fcb0b013bf0080000000005988036e39b5407fffffffffffffffff9a4a4f <|
  consChunk 288 0x80000000000003080ae2c5d28000000000000ab236bf9128800000000000190e9584844a <|
  consChunk 288 0x80000000000007a8942839c98000000000000011b29a3875800000000000018aebd476c8 <|
  consChunk 288 0x8000000000000033c8b23e40800000000000002d1aed4cf780000000000000ee5e902063 <|
  consChunk 288 0x8000000000000000c57ba2338000000000000002bb4207858000000000000002bfe9f2c9 <|
  consChunk 288 0x800000000000000090e10aca8000000000000001461d45d18000000000000005c0f8d8da <|
  consChunk 288 0x80000000000000002ceabc558000000000000006c9ddd10d80000000000000001e4bcfe6 <|
  consChunk 288 0x80000000000000017a4839d58000000000000000436a4b208000000000000005accfef67 <|
  consChunk 288 0x80000000000000002a53d5fe8000000000000000ecb9666c80000000000000028c5e3a36 <|
  0x8000000000007d9bdda679d38000000000002089b4306b8180000000000000001982f75e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5510` pass. -/
theorem node5510_first : firstCheck 5510 node5510 = true := by
  cega

/-- The fields `13` to `24` of the node `5510` pass. -/
theorem node5510_second : fieldsCheck 13 12 5510 node5510 = true := by
  cega

/-- The stored value of the node `5511`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5511 : ℕ :=
  consChunk 288 0x80000000000000005bbade8880000000000000013bec90e07ffffffffffffffc547e15ff <|
  consChunk 288 0x8000000000000000364dbaf37fffffffffffffffa88887637fffffffffffffff9cdd9896 <|
  consChunk 288 0x7fffffffffffffffe1c82fd580000000000000002aa8d1c87fffffffffffffffd2af1e79 <|
  consChunk 288 0x8000000000000000108d1b667ffffffffffffffff09eacf08000000000000000221006f0 <|
  consChunk 288 0x7ffffffffffffffff37419ac7ffffffffffffffff361df148000000000000000104709be <|
  consChunk 288 0x7ffffffffffffffffc33712d80000000000000000f04da6c80000000000000000064e1c6 <|
  consChunk 288 0x7ffffffffffffffffd5ffb7f800000000000000008c002877ffffffffffffffff8cf22f4 <|
  consChunk 288 0x7ffffffffffffffff9bd4d567ffffffffffffffffe21b10c7ffffffffffffffff67a1c11 <|
  consChunk 288 0x800000000001f956eab52e91800000000058fa3e2dc147947fffffffffffffffffa1a370 <|
  consChunk 288 0x800000000000030436811fb78000000000000a9e24e0effc80000000000018ecce0c095e <|
  consChunk 288 0x800000000000079ce03fa43180000000000000118c50e54b8000000000000187d3f1e4ba <|
  consChunk 288 0x80000000000000336d1a9ebf800000000000002ce4e0544880000000000000ecae7a0947 <|
  consChunk 288 0x8000000000000000c1718f8e8000000000000002bb2d87678000000000000002bd782f65 <|
  consChunk 288 0x800000000000000090e006198000000000000001461010848000000000000005b7ad23a5 <|
  consChunk 288 0x80000000000000002daecce58000000000000006b9bd4ab880000000000000001f9406cd <|
  consChunk 288 0x80000000000000017702f3a58000000000000000434531d98000000000000005a72ccd04 <|
  consChunk 288 0x800000000000000029b0adf58000000000000000ead5357f8000000000000002864c6fd0 <|
  0x8000000000007d624ce44ba6800000000000206a24624d0e8000000000000000196a1ff1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5511` pass. -/
theorem node5511_first : firstCheck 5511 node5511 = true := by
  cega

/-- The fields `13` to `24` of the node `5511` pass. -/
theorem node5511_second : fieldsCheck 13 12 5511 node5511 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
