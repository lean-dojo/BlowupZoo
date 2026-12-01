/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0195
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1656` to `1663` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1656` to `1663`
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

* `node1656` to `node1663`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1656_first`, `_second` to `node1663_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1656`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1656 : ℕ :=
  consChunk 288 0x800000000000000004ce91f080000000000000001ba27ed47fffffffffffffffe765afc1 <|
  consChunk 288 0x800000000000000003edef5a7ffffffffffffffffa92aeb67ffffffffffffffff875bbf7 <|
  consChunk 288 0x7ffffffffffffffffdc9eb0b80000000000000000229f01c7ffffffffffffffffcee21ed <|
  consChunk 288 0x8000000000000000010fc69b7ffffffffffffffffee7f496800000000000000002222c78 <|
  consChunk 288 0x7fffffffffffffffff2888fe7fffffffffffffffff1ceca9800000000000000001067714 <|
  consChunk 288 0x7fffffffffffffffffca7384800000000000000000fdf49380000000000000000009b322 <|
  consChunk 288 0x7fffffffffffffffffd4fbb280000000000000000090de527fffffffffffffffff7550ce <|
  consChunk 288 0x7fffffffffffffffff8d93377fffffffffffffffffd375437fffffffffffffffff5fa728 <|
  consChunk 288 0x800000000000000068dac1d980000000000000005d8c114b80000000000000000003494c <|
  consChunk 288 0x80000000000000003ffd6f1080000000000000004c8fe26b8000000000000000620764aa <|
  consChunk 288 0x80000000000000000531568180000000000000002ae8db3f8000000000000000378eb745 <|
  consChunk 288 0x800000000000000011c641d780000000000000001b7a914a800000000000000023d88fdb <|
  consChunk 288 0x800000000000000000244aba80000000000000000cd617b7800000000000000006d3f6fc <|
  consChunk 288 0x800000000000000003393eac800000000000000001afb2388000000000000000096e6c33 <|
  consChunk 288 0x800000000000000004822be48000000000000000002f4186800000000000000004f986f2 <|
  consChunk 288 0x8000000000000000015bc16b800000000000000001a724518000000000000000014999c0 <|
  consChunk 288 0x800000000000000002e357a2800000000000000000e2340c800000000000000000998230 <|
  0x8000000000000002307da88b80000000000000837e1153da800000000000000000d88e74

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1656` pass. -/
theorem node1656_first : firstCheck 1656 node1656 = true := by
  cega

/-- The fields `13` to `24` of the node `1656` pass. -/
theorem node1656_second : fieldsCheck 13 12 1656 node1656 = true := by
  cega

/-- The stored value of the node `1657`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1657 : ℕ :=
  consChunk 288 0x800000000000000004c9d69080000000000000001b30e5b87fffffffffffffffe7c9e1de <|
  consChunk 288 0x800000000000000003e99e877ffffffffffffffffa9d59dd7ffffffffffffffff88960d3 <|
  consChunk 288 0x7ffffffffffffffffdc86f3c800000000000000002241afe7ffffffffffffffffceff57f <|
  consChunk 288 0x800000000000000001101b807ffffffffffffffffee49452800000000000000002229a4d <|
  consChunk 288 0x7fffffffffffffffff2648927fffffffffffffffff21753080000000000000000108e97f <|
  consChunk 288 0x7fffffffffffffffffc6b3f5800000000000000000fca5d2800000000000000000069e9e <|
  consChunk 288 0x7fffffffffffffffffd857e68000000000000000009275087fffffffffffffffff7826a1 <|
  consChunk 288 0x7fffffffffffffffff8e9db07fffffffffffffffffd6dc6b7fffffffffffffffff6055da <|
  consChunk 288 0x800000000000000029eea642800000000000000024f4f8ad80000000000000000001211f <|
  consChunk 288 0x80000000000000001c049143800000000000000020471cc880000000000000002804775b <|
  consChunk 288 0x8000000000000000025925508000000000000000142d7501800000000000000019041698 <|
  consChunk 288 0x800000000000000008b0820080000000000000000d0ee3a18000000000000000108732cb <|
  consChunk 288 0x80000000000000000006029a80000000000000000654bcc08000000000000000034f38c9 <|
  consChunk 288 0x800000000000000001666c94800000000000000000e913b08000000000000000049aeab5 <|
  consChunk 288 0x8000000000000000023ab2e4800000000000000000067ef98000000000000000028a02ea <|
  consChunk 288 0x800000000000000000c1e35b800000000000000000a70e3e800000000000000000b40e9a <|
  consChunk 288 0x800000000000000002d589e280000000000000000079a8ba8000000000000000002e7733 <|
  0x8000000000000001ec0b3523800000000000008253f35306800000000000000000d687e8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1657` pass. -/
theorem node1657_first : firstCheck 1657 node1657 = true := by
  cega

/-- The fields `13` to `24` of the node `1657` pass. -/
theorem node1657_second : fieldsCheck 13 12 1657 node1657 = true := by
  cega

/-- The stored value of the node `1658`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1658 : ℕ :=
  consChunk 288 0x800000000000000004d0176180000000000000001acc59ad7fffffffffffffffe8220ac2 <|
  consChunk 288 0x800000000000000003ee04517ffffffffffffffffa9eb7357ffffffffffffffff892d883 <|
  consChunk 288 0x7ffffffffffffffffdbfc96380000000000000000221163d7ffffffffffffffffcea1645 <|
  consChunk 288 0x80000000000000000113a2b67ffffffffffffffffedc230e800000000000000002296146 <|
  consChunk 288 0x7fffffffffffffffff2054577fffffffffffffffff2615f48000000000000000010fb588 <|
  consChunk 288 0x7fffffffffffffffffc030a3800000000000000000fd698f80000000000000000001e267 <|
  consChunk 288 0x7fffffffffffffffffdd27b78000000000000000009695307fffffffffffffffff7b1448 <|
  consChunk 288 0x7fffffffffffffffff8ef9fd7fffffffffffffffffdbba4b7fffffffffffffffff5f9ebb <|
  consChunk 288 0x80000000000000000e8c48d880000000000000000d89579d7ffffffffffffffffffdc293 <|
  consChunk 288 0x8000000000000000095b5fcd80000000000000000aa08e2880000000000000000d951a71 <|
  consChunk 288 0x800000000000000000a41439800000000000000006ec212a8000000000000000082712a7 <|
  consChunk 288 0x800000000000000002a61fb8800000000000000003bf5de68000000000000000048d1fdc <|
  consChunk 288 0x800000000000000000065c05800000000000000001e2abd6800000000000000000e84dc7 <|
  consChunk 288 0x8000000000000000007423d880000000000000000035651380000000000000000161e1d3 <|
  consChunk 288 0x800000000000000000ba1f058000000000000000000854d8800000000000000000a8d3d9 <|
  consChunk 288 0x800000000000000000350dd68000000000000000003b6dcc80000000000000000027b3cc <|
  consChunk 288 0x800000000000000002c7f69d80000000000000000019a89d80000000000000000019c501 <|
  0x8000000000000001f383afa280000000000000813653185d800000000000000000d48516

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1658` pass. -/
theorem node1658_first : firstCheck 1658 node1658 = true := by
  cega

/-- The fields `13` to `24` of the node `1658` pass. -/
theorem node1658_second : fieldsCheck 13 12 1658 node1658 = true := by
  cega

/-- The stored value of the node `1659`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1659 : ℕ :=
  consChunk 288 0x800000000000000004da9a4d80000000000000001a6dfac37fffffffffffffffe8749947 <|
  consChunk 288 0x800000000000000003f5ccfc7ffffffffffffffffa9c67437ffffffffffffffff898328b <|
  consChunk 288 0x7ffffffffffffffffdb469dc8000000000000000021f361b7ffffffffffffffffce13dd7 <|
  consChunk 288 0x80000000000000000118605c7ffffffffffffffffed1ca16800000000000000002329716 <|
  consChunk 288 0x7fffffffffffffffff18fad07fffffffffffffffff2ab40f8000000000000000011826fc <|
  consChunk 288 0x7fffffffffffffffffb8a83d800000000000000000fefbf37ffffffffffffffffffc8de0 <|
  consChunk 288 0x7fffffffffffffffffe27ba58000000000000000009baaaf7fffffffffffffffff7e0343 <|
  consChunk 288 0x7fffffffffffffffff8f100a7fffffffffffffffffe11e0f7fffffffffffffffff5e5c4c <|
  consChunk 288 0x80000000000000002da5205f80000000000000002aefa4a57ffffffffffffffffff9f2f8 <|
  consChunk 288 0x800000000000000017b5731c80000000000000001dc22dff800000000000000028e07c4a <|
  consChunk 288 0x8000000000000000017c516080000000000000000e57c44980000000000000001326d858 <|
  consChunk 288 0x800000000000000004ba452e800000000000000007565fb8800000000000000009e41871 <|
  consChunk 288 0x80000000000000000025152e8000000000000000033b220f800000000000000001a0e889 <|
  consChunk 288 0x8000000000000000012db41c8000000000000000002a0f0080000000000000000277e522 <|
  consChunk 288 0x80000000000000000144af2e8000000000000000003359a1800000000000000000e7a5df <|
  consChunk 288 0x8000000000000000002b12a8800000000000000000be8a33800000000000000000191377 <|
  consChunk 288 0x800000000000000002ba9cf380000000000000000011abca8000000000000000006d5858 <|
  0x8000000000000001f5c2847b80000000000000800e86d316800000000000000000d285fa

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1659` pass. -/
theorem node1659_first : firstCheck 1659 node1659 = true := by
  cega

/-- The fields `13` to `24` of the node `1659` pass. -/
theorem node1659_second : fieldsCheck 13 12 1659 node1659 = true := by
  cega

/-- The stored value of the node `1660`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1660 : ℕ :=
  consChunk 288 0x800000000000000004e1ef4280000000000000001a0e2c167fffffffffffffffe8c8a8c0 <|
  consChunk 288 0x800000000000000003fb14697ffffffffffffffffa9ca3157ffffffffffffffff8a02401 <|
  consChunk 288 0x7ffffffffffffffffdab38898000000000000000021ca11e7ffffffffffffffffcdaa602 <|
  consChunk 288 0x8000000000000000011c23c17ffffffffffffffffec907f380000000000000000239e72c <|
  consChunk 288 0x7fffffffffffffffff12c8cf7fffffffffffffffff2f31dc8000000000000000011f4036 <|
  consChunk 288 0x7fffffffffffffffffb2086f800000000000000000fff6f17ffffffffffffffffff7cc52 <|
  consChunk 288 0x7fffffffffffffffffe74b7f8000000000000000009ff6897fffffffffffffffff80dae2 <|
  consChunk 288 0x7fffffffffffffffff8f530d7fffffffffffffffffe5fdc97fffffffffffffffff5d804c <|
  consChunk 288 0x80000000000000006dff41228000000000000000654dd0fc7ffffffffffffffffff68c4f <|
  consChunk 288 0x80000000000000003b8ce3f180000000000000004a35d1d4800000000000000063ca210c <|
  consChunk 288 0x80000000000000000431a7b6800000000000000024919ca3800000000000000031368ece <|
  consChunk 288 0x80000000000000000d4bb3ea800000000000000014f8dbdc80000000000000001c3e30a7 <|
  consChunk 288 0x80000000000000000049053380000000000000000951043f800000000000000004e6d447 <|
  consChunk 288 0x800000000000000002fdae44800000000000000000d1549780000000000000000702b720 <|
  consChunk 288 0x8000000000000000036e7aa4800000000000000000645a9380000000000000000316ca99 <|
  consChunk 288 0x800000000000000000ad843d800000000000000001c608c680000000000000000094ca6c <|
  consChunk 288 0x800000000000000002ad7c088000000000000000006871b4800000000000000000e552af <|
  0x8000000000000001fa8a0941800000000000007ed8a8465a800000000000000000d08a8d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1660` pass. -/
theorem node1660_first : firstCheck 1660 node1660 = true := by
  cega

/-- The fields `13` to `24` of the node `1660` pass. -/
theorem node1660_second : fieldsCheck 13 12 1660 node1660 = true := by
  cega

/-- The stored value of the node `1661`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1661 : ℕ :=
  consChunk 288 0x800000000000000004df8fb9800000000000000019a63bbb7fffffffffffffffe9247541 <|
  consChunk 288 0x800000000000000003f8af2f7ffffffffffffffffaa4e0b67ffffffffffffffff8b09106 <|
  consChunk 288 0x7ffffffffffffffffda882b480000000000000000217b7587ffffffffffffffffcdae4d5 <|
  consChunk 288 0x8000000000000000011d01bf7ffffffffffffffffec4ed208000000000000000023b84a8 <|
  consChunk 288 0x7fffffffffffffffff0ffaf57fffffffffffffffff337587800000000000000001226142 <|
  consChunk 288 0x7fffffffffffffffffae021a800000000000000000ff206b7ffffffffffffffffff4a391 <|
  consChunk 288 0x7fffffffffffffffffeab012800000000000000000a1f0757fffffffffffffffff8385b3 <|
  consChunk 288 0x7fffffffffffffffff90285f7fffffffffffffffffe9708a7fffffffffffffffff5ddef2 <|
  consChunk 288 0x80000000000000009ad99f7080000000000000008cce22b77ffffffffffffffffff44db8 <|
  consChunk 288 0x800000000000000057893cd680000000000000006b8ca2ef80000000000000008e07ee71 <|
  consChunk 288 0x80000000000000000689d7ee8000000000000000376e4c76800000000000000049b9b33c <|
  consChunk 288 0x80000000000000001556ea9f800000000000000021793d8a80000000000000002c89d4a1 <|
  consChunk 288 0x80000000000000000054c02180000000000000000f28b9e88000000000000000080ac7ec <|
  consChunk 288 0x80000000000000000467ec0e800000000000000001a1aea180000000000000000b4a361d <|
  consChunk 288 0x80000000000000000572b8f8800000000000000000733a578000000000000000056b7c9b <|
  consChunk 288 0x8000000000000000015189ff80000000000000000279f3b880000000000000000135098f <|
  consChunk 288 0x800000000000000002a09306800000000000000000d66b358000000000000000011f97ee <|
  0x8000000000000002193af8d2800000000000007d9549d622800000000000000000ce92ca

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1661` pass. -/
theorem node1661_first : firstCheck 1661 node1661 = true := by
  cega

/-- The fields `13` to `24` of the node `1661` pass. -/
theorem node1661_second : fieldsCheck 13 12 1661 node1661 = true := by
  cega

/-- The stored value of the node `1662`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1662 : ℕ :=
  consChunk 288 0x800000000000000004cf43da80000000000000001931cfd57fffffffffffffffe98c07a9 <|
  consChunk 288 0x800000000000000003eb458f7ffffffffffffffffab8a85a7ffffffffffffffff8cd4a80 <|
  consChunk 288 0x7ffffffffffffffffdaf0f948000000000000000020f6b447ffffffffffffffffce4f193 <|
  consChunk 288 0x80000000000000000119bdbb7ffffffffffffffffec7744b80000000000000000234fa62 <|
  consChunk 288 0x7fffffffffffffffff12033c7fffffffffffffffff376e988000000000000000011fd797 <|
  consChunk 288 0x7fffffffffffffffffadacb7800000000000000000fbad577ffffffffffffffffff3bbfd <|
  consChunk 288 0x7fffffffffffffffffec14a2800000000000000000a09ac87fffffffffffffffff85f61d <|
  consChunk 288 0x7fffffffffffffffff91d1d57fffffffffffffffffeae0377fffffffffffffffff60018e <|
  consChunk 288 0x80000000000000008f464e1e800000000000000080ed45ca7ffffffffffffffffff3b287 <|
  consChunk 288 0x8000000000000000549d853a800000000000000066514b21800000000000000084d1db2f <|
  consChunk 288 0x80000000000000000695fe978000000000000000376424d08000000000000000487eda8b <|
  consChunk 288 0x8000000000000000163ac3e5800000000000000022897a2c80000000000000002d581417 <|
  consChunk 288 0x8000000000000000003eb77d80000000000000000ff166c180000000000000000875fa35 <|
  consChunk 288 0x800000000000000004420af6800000000000000001ef30d280000000000000000bc77635 <|
  consChunk 288 0x800000000000000005a7fe6380000000000000000053d552800000000000000005f99f9a <|
  consChunk 288 0x8000000000000000018fe3bd800000000000000002462dd3800000000000000001759186 <|
  consChunk 288 0x80000000000000000293e11c80000000000000000100c8c2800000000000000000ec4c6f <|
  0x80000000000000024c80789d800000000000007c4aa1f165800000000000000000cc9eab

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1662` pass. -/
theorem node1662_first : firstCheck 1662 node1662 = true := by
  cega

/-- The fields `13` to `24` of the node `1662` pass. -/
theorem node1662_second : fieldsCheck 13 12 1662 node1662 = true := by
  cega

/-- The stored value of the node `1663`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1663 : ℕ :=
  consChunk 288 0x800000000000000004b000fa800000000000000018afcad87fffffffffffffffea006203 <|
  consChunk 288 0x800000000000000003d203bf7ffffffffffffffffad8da2a7ffffffffffffffff8f744f7 <|
  consChunk 288 0x7ffffffffffffffffdbf8dbc8000000000000000020379497ffffffffffffffffcf98843 <|
  consChunk 288 0x800000000000000001120adf7ffffffffffffffffed119dc80000000000000000225ac9f <|
  consChunk 288 0x7fffffffffffffffff193cad7fffffffffffffffff3b196a8000000000000000011737ae <|
  consChunk 288 0x7fffffffffffffffffb14cb5800000000000000000f56b927ffffffffffffffffff53dcc <|
  consChunk 288 0x7fffffffffffffffffeb55938000000000000000009bb6bf7fffffffffffffffff882936 <|
  consChunk 288 0x7fffffffffffffffff94602a7fffffffffffffffffea287f7fffffffffffffffff640a42 <|
  consChunk 288 0x8000000000000000549302e680000000000000004b3ecc8e7ffffffffffffffffff4d8db <|
  consChunk 288 0x800000000000000035056cbc80000000000000003ea5e3f180000000000000004f867a63 <|
  consChunk 288 0x8000000000000000044a7f9f80000000000000002458c7c680000000000000002e62ee9b <|
  consChunk 288 0x80000000000000000f2f780b80000000000000001739a84080000000000000001def40ad <|
  consChunk 288 0x800000000000000000190b5c80000000000000000afd49f5800000000000000005cc8f42 <|
  consChunk 288 0x800000000000000002a93be680000000000000000179639d8000000000000000080d13d7 <|
  consChunk 288 0x800000000000000003dee6fc8000000000000000001fef65800000000000000004499b27 <|
  consChunk 288 0x800000000000000001347c8a8000000000000000015464bd80000000000000000120d333 <|
  consChunk 288 0x80000000000000000287657c800000000000000000c46bc780000000000000000075281f <|
  0x80000000000000020c96f295800000000000007b08bbaf4b800000000000000000caae2c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1663` pass. -/
theorem node1663_first : firstCheck 1663 node1663 = true := by
  cega

/-- The fields `13` to `24` of the node `1663` pass. -/
theorem node1663_second : fieldsCheck 13 12 1663 node1663 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
