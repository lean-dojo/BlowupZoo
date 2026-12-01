/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0723
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5880` to `5887` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5880` to `5887`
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

* `node5880` to `node5887`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5880_first`, `_second` to `node5887_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5880`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5880 : ℕ :=
  consChunk 288 0x800000000000000000088af28000000000000000001542ef7fffffffffffffffffb55694 <|
  consChunk 288 0x800000000000000000054c077ffffffffffffffffff83b077ffffffffffffffffff7c539 <|
  consChunk 288 0x7ffffffffffffffffffcb3da800000000000000000037d867ffffffffffffffffffb56fe <|
  consChunk 288 0x80000000000000000001bd977ffffffffffffffffffdea68800000000000000000039021 <|
  consChunk 288 0x7ffffffffffffffffffe62f47fffffffffffffffffff374c80000000000000000002041f <|
  consChunk 288 0x7fffffffffffffffffff2ab18000000000000000000166c57fffffffffffffffffffaf04 <|
  consChunk 288 0x800000000000000000001f8a8000000000000000000125427fffffffffffffffffff9181 <|
  consChunk 288 0x7fffffffffffffffffff75938000000000000000000039227fffffffffffffffffff1b77 <|
  consChunk 288 0x80000000000016c48dda07a38000000000043b540b076e457fffffffffffffffffffbb67 <|
  consChunk 288 0x800000000000002cdd0e57ab800000000000006ba1211e51800000000000015952e5947b <|
  consChunk 288 0x80000000000000603153e02780000000000000003e6cedc7800000000000000d6d6b10de <|
  consChunk 288 0x8000000000000001c449c3d88000000000000002def16fa58000000000000008cccd55e8 <|
  consChunk 288 0x800000000000000000ded07680000000000000003c5381288000000000000000325bdb1c <|
  consChunk 288 0x80000000000000000f945be5800000000000000012a932b68000000000000000223349c4 <|
  consChunk 288 0x800000000000000001953b2a80000000000000003afbbdc3800000000000000003ca0ec6 <|
  consChunk 288 0x80000000000000001066f4788000000000000000075e5bbf80000000000000004b1dd18d <|
  consChunk 288 0x80000000000000000002bab280000000000000000aecb5c2800000000000000013af86ab <|
  0x80000000000036edf7758c7780000000000005eb9c44175080000000000000000240aa29

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5880` pass. -/
theorem node5880_first : firstCheck 5880 node5880 = true := by
  cega

/-- The fields `13` to `24` of the node `5880` pass. -/
theorem node5880_second : fieldsCheck 13 12 5880 node5880 = true := by
  cega

/-- The stored value of the node `5881`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5881 : ℕ :=
  consChunk 288 0x80000000000000000006392a8000000000000000001257697fffffffffffffffffba2369 <|
  consChunk 288 0x8000000000000000000384d07ffffffffffffffffffa32177ffffffffffffffffff9e3e8 <|
  consChunk 288 0x7ffffffffffffffffffe23a180000000000000000002dbe77ffffffffffffffffffce97d <|
  consChunk 288 0x8000000000000000000116bd7ffffffffffffffffffeecab800000000000000000024570 <|
  consChunk 288 0x7fffffffffffffffffff206b7fffffffffffffffffff380d8000000000000000000124ad <|
  consChunk 288 0x7fffffffffffffffffffb5ec80000000000000000000f92e800000000000000000000176 <|
  consChunk 288 0x7fffffffffffffffffffd87580000000000000000000a3387fffffffffffffffffff8fde <|
  consChunk 288 0x7fffffffffffffffffff9a047ffffffffffffffffffff0bd7fffffffffffffffffff64ef <|
  consChunk 288 0x800000000000166f526289648000000000042bc96d3ec2397ffffffffffffffffffff7c0 <|
  consChunk 288 0x800000000000002c46611def8000000000000069dd74a9d98000000000000154a3751efa <|
  consChunk 288 0x800000000000005edac4fa1580000000000000003405190d800000000000000d2486e1a2 <|
  consChunk 288 0x8000000000000001b780b5978000000000000002d387022e80000000000000089ca6baa0 <|
  consChunk 288 0x800000000000000000dbe78d800000000000000039b7ac75800000000000000030df176d <|
  consChunk 288 0x80000000000000000efdd41e800000000000000011cb870b80000000000000001f4309d8 <|
  consChunk 288 0x800000000000000000b46bb680000000000000003a2754a3800000000000000002c5e896 <|
  consChunk 288 0x8000000000000000100561e6800000000000000007188fea800000000000000049611ae6 <|
  consChunk 288 0x800000000000000000029d9c80000000000000000aa896e58000000000000000133fd951 <|
  0x80000000000036ba7473a9e980000000000005e06db7312d80000000000000000238dca2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5881` pass. -/
theorem node5881_first : firstCheck 5881 node5881 = true := by
  cega

/-- The fields `13` to `24` of the node `5881` pass. -/
theorem node5881_second : fieldsCheck 13 12 5881 node5881 = true := by
  cega

/-- The stored value of the node `5882`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5882 : ℕ :=
  consChunk 288 0x8000000000000000000405148000000000000000000f8ec17fffffffffffffffffbebd62 <|
  consChunk 288 0x80000000000000000001d4817ffffffffffffffffffc10367ffffffffffffffffffbe7d3 <|
  consChunk 288 0x7fffffffffffffffffff809b8000000000000000000242097ffffffffffffffffffe67ca <|
  consChunk 288 0x8000000000000000000078767fffffffffffffffffffe1be800000000000000000010b61 <|
  consChunk 288 0x7fffffffffffffffffffd43c7fffffffffffffffffff38e4800000000000000000005086 <|
  consChunk 288 0x8000000000000000000039fc80000000000000000000911a800000000000000000004f88 <|
  consChunk 288 0x7fffffffffffffffffff95268000000000000000000027c47fffffffffffffffffff8e65 <|
  consChunk 288 0x7fffffffffffffffffffbca97fffffffffffffffffffac267fffffffffffffffffffaabb <|
  consChunk 288 0x800000000000161af10e9b0c8000000000041c56393b9ef98000000000000000000030fc <|
  consChunk 288 0x800000000000002bd16633a180000000000000684ab9dbe480000000000001502c5be8b0 <|
  consChunk 288 0x800000000000005d8805be2580000000000000003fe8dafb800000000000000cfac906af <|
  consChunk 288 0x8000000000000001b3ce8aff8000000000000002d5b24248800000000000000880136b13 <|
  consChunk 288 0x800000000000000000f6cb0e80000000000000003d566e1d800000000000000032b83ac9 <|
  consChunk 288 0x800000000000000010272050800000000000000011af6ec88000000000000000210c11ed <|
  consChunk 288 0x8000000000000000020a87508000000000000000397c43848000000000000000041698c0 <|
  consChunk 288 0x800000000000000010353f5d800000000000000007c9ac27800000000000000048398643 <|
  consChunk 288 0x80000000000000000002818d80000000000000000ac65f178000000000000000133ac805 <|
  0x8000000000003686d0064b2980000000000005d542f664f8800000000000000002311c55

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5882` pass. -/
theorem node5882_first : firstCheck 5882 node5882 = true := by
  cega

/-- The fields `13` to `24` of the node `5882` pass. -/
theorem node5882_second : fieldsCheck 13 12 5882 node5882 = true := by
  cega

/-- The stored value of the node `5883`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5883 : ℕ :=
  consChunk 288 0x8000000000000000000258928000000000000000000d54d57fffffffffffffffffc2c027 <|
  consChunk 288 0x800000000000000000008eec7ffffffffffffffffffd7ce37ffffffffffffffffffd718e <|
  consChunk 288 0x80000000000000000000850480000000000000000001ca357fffffffffffffffffff878e <|
  consChunk 288 0x8000000000000000000001e88000000000000000000097f2800000000000000000001f91 <|
  consChunk 288 0x800000000000000000005a257fffffffffffffffffff3b737fffffffffffffffffffb236 <|
  consChunk 288 0x800000000000000000009b7480000000000000000000426b8000000000000000000088a1 <|
  consChunk 288 0x7fffffffffffffffffff64447fffffffffffffffffffcbbe7fffffffffffffffffff8e6d <|
  consChunk 288 0x7fffffffffffffffffffd70f7fffffffffffffffffff7a1c7fffffffffffffffffffdf6b <|
  consChunk 288 0x80000000000015c79001a8928000000000040cf9b2a07a1c800000000000000000005b05 <|
  consChunk 288 0x800000000000002b658c36638000000000000066d8d1e06c800000000000014bbb90cc50 <|
  consChunk 288 0x800000000000005c3547bc3f800000000000000056b74427800000000000000ce2bd2cdb <|
  consChunk 288 0x8000000000000001b56ca91e8000000000000002dd91031c80000000000000086f456769 <|
  consChunk 288 0x800000000000000001176189800000000000000043fa55b780000000000000003623c408 <|
  consChunk 288 0x80000000000000001208f74a8000000000000000121792f3800000000000000025613f52 <|
  consChunk 288 0x8000000000000000047e504c800000000000000038d8a8aa800000000000000006ad3f70 <|
  consChunk 288 0x800000000000000010b67aa3800000000000000008d6897c80000000000000004785fa2f <|
  consChunk 288 0x80000000000000000002667e80000000000000000b1b9b098000000000000000135b065d <|
  0x8000000000003652e5eaf73380000000000005ca1462b8b2800000000000000002296c20

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5883` pass. -/
theorem node5883_first : firstCheck 5883 node5883 = true := by
  cega

/-- The fields `13` to `24` of the node `5883` pass. -/
theorem node5883_second : fieldsCheck 13 12 5883 node5883 = true := by
  cega

/-- The stored value of the node `5884`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5884 : ℕ :=
  consChunk 288 0x800000000000000000017c6a8000000000000000000bf3df7fffffffffffffffffc5e6e0 <|
  consChunk 288 0x7fffffffffffffffffffedb47ffffffffffffffffffe3b437ffffffffffffffffffe3f75 <|
  consChunk 288 0x8000000000000000000100e78000000000000000000186828000000000000000000015a8 <|
  consChunk 288 0x7fffffffffffffffffffc87680000000000000000000ed227fffffffffffffffffffac5d <|
  consChunk 288 0x8000000000000000000099367fffffffffffffffffff40d97fffffffffffffffffff6704 <|
  consChunk 288 0x80000000000000000000c77a800000000000000000001ad080000000000000000000a15b <|
  consChunk 288 0x7fffffffffffffffffff4fdf7fffffffffffffffffffa03b7fffffffffffffffffff90e1 <|
  consChunk 288 0x7fffffffffffffffffffe4c77fffffffffffffffffff64c57ffffffffffffffffffff9c0 <|
  consChunk 288 0x800000000000157533fbeac3800000000003fdb51eea706b800000000000000000006d8a <|
  consChunk 288 0x800000000000002adf4ffaba800000000000006566140e53800000000000014712196631 <|
  consChunk 288 0x800000000000005ade97a25780000000000000006463ab8d800000000000000cc2fdb2ed <|
  consChunk 288 0x8000000000000001b4baec8a8000000000000002ddd87f9d80000000000000085a75ba9f <|
  consChunk 288 0x80000000000000000120ddfa800000000000000047cf5ea9800000000000000037f8e240 <|
  consChunk 288 0x800000000000000012fbe8d180000000000000001262e0ef800000000000000028177cd3 <|
  consChunk 288 0x8000000000000000060b0c22800000000000000038150e0d8000000000000000086a396c <|
  consChunk 288 0x800000000000000010ff9b2f8000000000000000095519d0800000000000000046d5ba1a <|
  consChunk 288 0x800000000000000000024c6680000000000000000b4c6c1480000000000000001340cd3e <|
  0x800000000000361ea1c4d1cc80000000000005beddd75d7180000000000000000221cd54

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5884` pass. -/
theorem node5884_first : firstCheck 5884 node5884 = true := by
  cega

/-- The fields `13` to `24` of the node `5884` pass. -/
theorem node5884_second : fieldsCheck 13 12 5884 node5884 = true := by
  cega

/-- The stored value of the node `5885`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5885 : ℕ :=
  consChunk 288 0x8000000000000000000189f98000000000000000000b85cc7fffffffffffffffffc819da <|
  consChunk 288 0x8000000000000000000004f67ffffffffffffffffffe361b7ffffffffffffffffffe3a93 <|
  consChunk 288 0x80000000000000000000e390800000000000000000017d4480000000000000000000003b <|
  consChunk 288 0x7fffffffffffffffffffd38d80000000000000000000d5627fffffffffffffffffffc096 <|
  consChunk 288 0x8000000000000000000088bc7fffffffffffffffffff497e7fffffffffffffffffff792b <|
  consChunk 288 0x80000000000000000000b778800000000000000000001f0d8000000000000000000095c4 <|
  consChunk 288 0x7fffffffffffffffffff5b757fffffffffffffffffffab357fffffffffffffffffff9610 <|
  consChunk 288 0x7fffffffffffffffffffe4437fffffffffffffffffff6fa77ffffffffffffffffffff680 <|
  consChunk 288 0x8000000000001523e1dc3d11800000000003ee8b952622968000000000000000000065a5 <|
  consChunk 288 0x800000000000002a2b78e2de8000000000000063debb6aa380000000000001421145b0bc <|
  consChunk 288 0x80000000000000598239e32c80000000000000005ce0e7e7800000000000000c8c453b6f <|
  consChunk 288 0x8000000000000001acc4b9f08000000000000002ce6ce8b9800000000000000837a4b78a <|
  consChunk 288 0x800000000000000001094d0d8000000000000000451ff0f080000000000000003637c2d1 <|
  consChunk 288 0x800000000000000012117703800000000000000012160e33800000000000000026823f21 <|
  consChunk 288 0x8000000000000000056a27328000000000000000372469c6800000000000000007db5bd7 <|
  consChunk 288 0x800000000000000010ab791b800000000000000008cb6824800000000000000045cdb355 <|
  consChunk 288 0x80000000000000000002333e80000000000000000b151332800000000000000012c30e6d <|
  0x80000000000035e9fd078d7b80000000000005b39e2bf89c8000000000000000021a4079

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5885` pass. -/
theorem node5885_first : firstCheck 5885 node5885 = true := by
  cega

/-- The fields `13` to `24` of the node `5885` pass. -/
theorem node5885_second : fieldsCheck 13 12 5885 node5885 = true := by
  cega

/-- The stored value of the node `5886`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5886 : ℕ :=
  consChunk 288 0x8000000000000000000267b28000000000000000000bf0a27fffffffffffffffffc971e8 <|
  consChunk 288 0x80000000000000000000c0847ffffffffffffffffffd82ba7ffffffffffffffffffd79d1 <|
  consChunk 288 0x800000000000000000003dd380000000000000000001a82d7fffffffffffffffffff5922 <|
  consChunk 288 0x800000000000000000001b9a800000000000000000005ca8800000000000000000004d6f <|
  consChunk 288 0x8000000000000000000031707fffffffffffffffffff55017fffffffffffffffffffde79 <|
  consChunk 288 0x800000000000000000007208800000000000000000004a568000000000000000000069e6 <|
  consChunk 288 0x7fffffffffffffffffff83797fffffffffffffffffffe6b67fffffffffffffffffff9dac <|
  consChunk 288 0x7fffffffffffffffffffd70f7fffffffffffffffffff97337fffffffffffffffffffd8e4 <|
  consChunk 288 0x80000000000014d3b00182e3800000000003df8159002dac80000000000000000000463c <|
  consChunk 288 0x80000000000000295656d6ac80000000000000624e92a102800000000000013cd24d060d <|
  consChunk 288 0x800000000000005821f076778000000000000000461ad680800000000000000c4666a298 <|
  consChunk 288 0x80000000000000019f6a06ef8000000000000002b2f3015580000000000000080b1810c5 <|
  consChunk 288 0x800000000000000000e1aad680000000000000003d5de09a800000000000000031ab9045 <|
  consChunk 288 0x80000000000000000fd77a8980000000000000001142e9fd800000000000000021abe12e <|
  consChunk 288 0x80000000000000000320210b8000000000000000361eae728000000000000000056c6324 <|
  consChunk 288 0x80000000000000000fcb3a32800000000000000007936d4d80000000000000004476e999 <|
  consChunk 288 0x800000000000000000021afe80000000000000000a80e9148000000000000000121245c0 <|
  0x80000000000035b516c62cbd80000000000005a85c4a78d080000000000000000212c2f2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5886` pass. -/
theorem node5886_first : firstCheck 5886 node5886 = true := by
  cega

/-- The fields `13` to `24` of the node `5886` pass. -/
theorem node5886_second : fieldsCheck 13 12 5886 node5886 = true := by
  cega

/-- The stored value of the node `5887`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5887 : ℕ :=
  consChunk 288 0x80000000000000000003d0c18000000000000000000cee407fffffffffffffffffca3123 <|
  consChunk 288 0x80000000000000000001e9f17ffffffffffffffffffc5aa07ffffffffffffffffffc3b19 <|
  consChunk 288 0x7fffffffffffffffffff3d0780000000000000000001f62f7ffffffffffffffffffe509d <|
  consChunk 288 0x800000000000000000008c577fffffffffffffffffffa333800000000000000000012af2 <|
  consChunk 288 0x7fffffffffffffffffffaad97fffffffffffffffffff625a800000000000000000007b55 <|
  consChunk 288 0x8000000000000000000008f6800000000000000000008fbd800000000000000000002893 <|
  consChunk 288 0x7fffffffffffffffffffbe648000000000000000000042a27fffffffffffffffffffa6d8 <|
  consChunk 288 0x7fffffffffffffffffffc1597fffffffffffffffffffd1d07fffffffffffffffffffa9a5 <|
  consChunk 288 0x8000000000001484b4ab67f0800000000003d09ad8bfe93d800000000000000000001725 <|
  consChunk 288 0x8000000000000028828de4978000000000000060d6067af6800000000000013795236f02 <|
  consChunk 288 0x8000000000000056c223312c800000000000000033027488800000000000000c0966c032 <|
  consChunk 288 0x800000000000000193ba2b1d800000000000000297f687198000000000000007e3894a55 <|
  consChunk 288 0x800000000000000000c7e098800000000000000035f7a63e80000000000000002d481bf8 <|
  consChunk 288 0x80000000000000000de4f2fd80000000000000001077e66080000000000000001d744d5e <|
  consChunk 288 0x8000000000000000010f01df8000000000000000352d44108000000000000000030e91d6 <|
  consChunk 288 0x80000000000000000ed933ae800000000000000006919344800000000000000043349fa2 <|
  consChunk 288 0x8000000000000000000203a0800000000000000009e193ec800000000000000011900888 <|
  0x8000000000003580a6681ed5800000000000059d3e00abfb8000000000000000020b46f4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5887` pass. -/
theorem node5887_first : firstCheck 5887 node5887 = true := by
  cega

/-- The fields `13` to `24` of the node `5887` pass. -/
theorem node5887_second : fieldsCheck 13 12 5887 node5887 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
