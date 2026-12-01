/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0707
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5752` to `5759` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5752` to `5759`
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

* `node5752` to `node5759`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5752_first`, `_second` to `node5759_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5752`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5752 : ℕ :=
  consChunk 288 0x8000000000000000012642e0800000000000000003e4274a7ffffffffffffffff2b94ff9 <|
  consChunk 288 0x800000000000000000a20ab17ffffffffffffffffeea9e317ffffffffffffffffece1f0b <|
  consChunk 288 0x7fffffffffffffffffac82cd8000000000000000008dc4ea7fffffffffffffffff781754 <|
  consChunk 288 0x800000000000000000307b807fffffffffffffffffd7e881800000000000000000650479 <|
  consChunk 288 0x7fffffffffffffffffde16577fffffffffffffffffd532b78000000000000000002d6251 <|
  consChunk 288 0x7ffffffffffffffffff9876e8000000000000000002df311800000000000000000056958 <|
  consChunk 288 0x7ffffffffffffffffff36d428000000000000000001807707fffffffffffffffffe7ae67 <|
  consChunk 288 0x7fffffffffffffffffec8a5f7ffffffffffffffffff6994b7fffffffffffffffffe3209d <|
  consChunk 288 0x8000000000005a74092c7c19800000000010c39c80f254aa800000000000000000019d7c <|
  consChunk 288 0x80000000000000b054d7bfbe80000000000001ae1794cab3800000000000054fc38f23ac <|
  consChunk 288 0x800000000000017c7fe5179d80000000000000010405f2978000000000000035f272d6d5 <|
  consChunk 288 0x8000000000000007121cc2d7800000000000000b4d4d0ccd80000000000000232f15d773 <|
  consChunk 288 0x80000000000000000468d5e28000000000000000ed2918028000000000000000c73c1fc2 <|
  consChunk 288 0x80000000000000003c3f3071800000000000000047c778ec80000000000000008a545d56 <|
  consChunk 288 0x80000000000000000618916d8000000000000000ee936c9980000000000000000f34df50 <|
  consChunk 288 0x800000000000000042720eb180000000000000001c90c41b800000000000000125962766 <|
  consChunk 288 0x8000000000000000008b9d4b80000000000000002c025b8d80000000000000004f91d9e1 <|
  0x8000000000004eafe93670258000000000000c4a14f4915f800000000000000007ae0cdd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5752` pass. -/
theorem node5752_first : firstCheck 5752 node5752 = true := by
  cega

/-- The fields `13` to `24` of the node `5752` pass. -/
theorem node5752_second : fieldsCheck 13 12 5752 node5752 = true := by
  cega

/-- The stored value of the node `5753`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5753 : ℕ :=
  consChunk 288 0x80000000000000000127e39b800000000000000003d5a1747ffffffffffffffff2ff3aac <|
  consChunk 288 0x800000000000000000a4f51a7ffffffffffffffffee9fb9b7ffffffffffffffffecda285 <|
  consChunk 288 0x7fffffffffffffffffa8e6528000000000000000008c95417fffffffffffffffff7550f6 <|
  consChunk 288 0x80000000000000000031d8f37fffffffffffffffffd4e154800000000000000000679369 <|
  consChunk 288 0x7fffffffffffffffffdbfc6a7fffffffffffffffffd6511a8000000000000000002fb75b <|
  consChunk 288 0x7ffffffffffffffffff77f668000000000000000002e783180000000000000000003f572 <|
  consChunk 288 0x7ffffffffffffffffff4e3238000000000000000001973187fffffffffffffffffe85a0c <|
  consChunk 288 0x7fffffffffffffffffec7b6c7ffffffffffffffffff7feba7fffffffffffffffffe2babe <|
  consChunk 288 0x80000000000059b10dc5b9178000000000109f64d4224d68800000000000000000009e04 <|
  consChunk 288 0x80000000000000ae9b9b5fa480000000000001aa6d143ea78000000000000543cf713e73 <|
  consChunk 288 0x80000000000001793b2fcb418000000000000000ec81525880000000000000356c24533d <|
  consChunk 288 0x8000000000000006fcbf386e800000000000000b213501948000000000000022d935ade0 <|
  consChunk 288 0x800000000000000004398e118000000000000000e39fda998000000000000000c14538a0 <|
  consChunk 288 0x800000000000000039ad57e3800000000000000046af794c800000000000000084f2c1f0 <|
  consChunk 288 0x800000000000000003b5d1328000000000000000ec46a0bd80000000000000000c8212a7 <|
  consChunk 288 0x8000000000000000410f9fac80000000000000001b37f34d8000000000000001230209e8 <|
  consChunk 288 0x8000000000000000008864de80000000000000002b1cbddb80000000000000004e88d144 <|
  0x8000000000004e826acca58d8000000000000c3b89d30ab7800000000000000007a04c48

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5753` pass. -/
theorem node5753_first : firstCheck 5753 node5753 = true := by
  cega

/-- The fields `13` to `24` of the node `5753` pass. -/
theorem node5753_second : fieldsCheck 13 12 5753 node5753 = true := by
  cega

/-- The stored value of the node `5754`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5754 : ℕ :=
  consChunk 288 0x8000000000000000012df248800000000000000003cbf6fc7ffffffffffffffff33f8205 <|
  consChunk 288 0x800000000000000000ab59897ffffffffffffffffee5a0917ffffffffffffffffec92112 <|
  consChunk 288 0x7fffffffffffffffffa26b818000000000000000008c88107fffffffffffffffff6f75e3 <|
  consChunk 288 0x800000000000000000347ee17fffffffffffffffffcfd15f8000000000000000006caeb2 <|
  consChunk 288 0x7fffffffffffffffffd865b67fffffffffffffffffd77b7680000000000000000033cc24 <|
  consChunk 288 0x7ffffffffffffffffff459c18000000000000000002fd16080000000000000000001d646 <|
  consChunk 288 0x7ffffffffffffffffff6ef658000000000000000001be3d27fffffffffffffffffe910cc <|
  consChunk 288 0x7fffffffffffffffffec273d7ffffffffffffffffff9fc287fffffffffffffffffe1c5c1 <|
  consChunk 288 0x80000000000058ef7ffab9d48000000000107b69667a930e7fffffffffffffffffff2107 <|
  consChunk 288 0x80000000000000acf4fefb5f80000000000001a6dedc5f80800000000000053809370f71 <|
  consChunk 288 0x8000000000000175fc0d4cbc8000000000000000de615eeb8000000000000034f41c0510 <|
  consChunk 288 0x8000000000000006ea906833800000000000000afa53eafc80000000000000228b2ee59d <|
  consChunk 288 0x800000000000000004254d1f8000000000000000dc3798bb8000000000000000bc71b00f <|
  consChunk 288 0x800000000000000037f521f2800000000000000045b8a17080000000000000008139a1e8 <|
  consChunk 288 0x8000000000000000021e7ab88000000000000000ea235a1580000000000000000a6d4f74 <|
  consChunk 288 0x80000000000000003fbf695a80000000000000001a6acff48000000000000001208aefb7 <|
  consChunk 288 0x800000000000000000853cdc80000000000000002a4476f180000000000000004dd3c3d7 <|
  0x8000000000004e5542e3d3c78000000000000c2d226c1e448000000000000000079285fc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5754` pass. -/
theorem node5754_first : firstCheck 5754 node5754 = true := by
  cega

/-- The fields `13` to `24` of the node `5754` pass. -/
theorem node5754_second : fieldsCheck 13 12 5754 node5754 = true := by
  cega

/-- The stored value of the node `5755`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5755 : ℕ :=
  consChunk 288 0x8000000000000000013570f9800000000000000003c41a547ffffffffffffffff37d05bd <|
  consChunk 288 0x800000000000000000b2d9d07ffffffffffffffffee00d6c7ffffffffffffffffec34c7b <|
  consChunk 288 0x7fffffffffffffffff9b0b418000000000000000008cdf2d7fffffffffffffffff689fb1 <|
  consChunk 288 0x800000000000000000378ba57fffffffffffffffffca20178000000000000000007298e3 <|
  consChunk 288 0x7fffffffffffffffffd4588d7fffffffffffffffffd8a604800000000000000000386d18 <|
  consChunk 288 0x7ffffffffffffffffff0dce6800000000000000000316ead7fffffffffffffffffff843f <|
  consChunk 288 0x7ffffffffffffffffff927cf8000000000000000001ea60d7fffffffffffffffffe9c8db <|
  consChunk 288 0x7fffffffffffffffffebbc397ffffffffffffffffffc26b67fffffffffffffffffe0a2cc <|
  consChunk 288 0x800000000000582f2546337480000000001057adec9d4e7a7ffffffffffffffffffd7e0d <|
  consChunk 288 0x80000000000000ab7953366380000000000001a375a16eb6800000000000052ca29bd4e2 <|
  consChunk 288 0x8000000000000172c7c4da908000000000000000e5079934800000000000003495d10ced <|
  consChunk 288 0x8000000000000006dff954ef800000000000000ae1f6f38680000000000000224ce24e39 <|
  consChunk 288 0x8000000000000000043103218000000000000000daf47fc78000000000000000baf7b47f <|
  consChunk 288 0x800000000000000038031a5180000000000000004560f31e800000000000000081c0cdaa <|
  consChunk 288 0x8000000000000000029fe6858000000000000000e831261d80000000000000000a88e6d9 <|
  consChunk 288 0x80000000000000003efdbca180000000000000001a9972e780000000000000011e842b57 <|
  consChunk 288 0x8000000000000000008224fb800000000000000029cb614f80000000000000004d89999a <|
  0x8000000000004e27ee6b78278000000000000c1eb6910eeb80000000000000000784d2f8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5755` pass. -/
theorem node5755_first : firstCheck 5755 node5755 = true := by
  cega

/-- The fields `13` to `24` of the node `5755` pass. -/
theorem node5755_second : fieldsCheck 13 12 5755 node5755 = true := by
  cega

/-- The stored value of the node `5756`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5756 : ℕ :=
  consChunk 288 0x8000000000000000013b2bf0800000000000000003bac5f97ffffffffffffffff3bad8fe <|
  consChunk 288 0x800000000000000000b8ed067ffffffffffffffffedbefae7ffffffffffffffffebf0797 <|
  consChunk 288 0x7fffffffffffffffff94e1d28000000000000000008cceda7fffffffffffffffff630def <|
  consChunk 288 0x8000000000000000003a0e067fffffffffffffffffc54e2c800000000000000000777511 <|
  consChunk 288 0x7fffffffffffffffffd0edb57fffffffffffffffffd9c4298000000000000000003c50dc <|
  consChunk 288 0x7fffffffffffffffffeddd2480000000000000000032b6077ffffffffffffffffffd7fff <|
  consChunk 288 0x7ffffffffffffffffffb1adb80000000000000000020f9807fffffffffffffffffea77c9 <|
  consChunk 288 0x7fffffffffffffffffeb6c177ffffffffffffffffffe0c187fffffffffffffffffdfb9e3 <|
  consChunk 288 0x800000000000576f9b1692ea800000000010343391c8974a7ffffffffffffffffffc12bf <|
  consChunk 288 0x80000000000000aa2368480680000000000001a019c650a380000000000005219a73940e <|
  consChunk 288 0x800000000000016fa0acfa798000000000000000fa6c67a1800000000000003445e6ae5a <|
  consChunk 288 0x8000000000000006dab4a758800000000000000ad645b77d80000000000000221818c76a <|
  consChunk 288 0x800000000000000004477b998000000000000000deec473c8000000000000000bc635eca <|
  consChunk 288 0x8000000000000000395610208000000000000000459c68f6800000000000000085860fc7 <|
  consChunk 288 0x800000000000000004cd3da68000000000000000e653884b80000000000000000c9cb5d0 <|
  consChunk 288 0x80000000000000003ed7964680000000000000001b67ce2d80000000000000011cdc12c1 <|
  consChunk 288 0x8000000000000000007f1cf5800000000000000029b8b24580000000000000004d6877b7 <|
  0x8000000000004dfa590a7f838000000000000c10402586b68000000000000000077736f9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5756` pass. -/
theorem node5756_first : firstCheck 5756 node5756 = true := by
  cega

/-- The fields `13` to `24` of the node `5756` pass. -/
theorem node5756_second : fieldsCheck 13 12 5756 node5756 = true := by
  cega

/-- The stored value of the node `5757`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5757 : ℕ :=
  consChunk 288 0x8000000000000000013c6c2e800000000000000003ad32987ffffffffffffffff3fb983e <|
  consChunk 288 0x800000000000000000bb6ce97ffffffffffffffffedb8cb07ffffffffffffffffebec559 <|
  consChunk 288 0x7fffffffffffffffff91b9118000000000000000008baa227fffffffffffffffff60a8bf <|
  consChunk 288 0x8000000000000000003b39bd7fffffffffffffffffc2a1b280000000000000000079aeba <|
  consChunk 288 0x7fffffffffffffffffcf13377fffffffffffffffffdacb3b8000000000000000003e6014 <|
  consChunk 288 0x7fffffffffffffffffec0e6f8000000000000000003324d47ffffffffffffffffffc365c <|
  consChunk 288 0x7ffffffffffffffffffc6876800000000000000000223b167fffffffffffffffffeb14c8 <|
  consChunk 288 0x7fffffffffffffffffeb61167fffffffffffffffffff4b827fffffffffffffffffdf6343 <|
  consChunk 288 0x80000000000056b0795de7d880000000001010f8b8f7532b7ffffffffffffffffffb2e83 <|
  consChunk 288 0x80000000000000a8d82e6275800000000000019ca10bdadd8000000000000516c93090d0 <|
  consChunk 288 0x800000000000016c861301d880000000000000010bd1ba368000000000000033e9a3555d <|
  consChunk 288 0x8000000000000006d34d34d7800000000000000acc6515548000000000000021dc6957a1 <|
  consChunk 288 0x8000000000000000044b0ba18000000000000000e322e6078000000000000000be0c50e5 <|
  consChunk 288 0x80000000000000003a6f3c2c800000000000000045d700b0800000000000000088ac0ef2 <|
  consChunk 288 0x800000000000000006d9190a8000000000000000e4626c7c80000000000000000ed7ec2c <|
  consChunk 288 0x80000000000000003ee68f6b80000000000000001bfbd36f80000000000000011b1cf6ee <|
  consChunk 288 0x8000000000000000007c2486800000000000000029c68fc880000000000000004d07d57a <|
  0x8000000000004dcc8286a7268000000000000c01bf3825d480000000000000000769b1d2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5757` pass. -/
theorem node5757_first : firstCheck 5757 node5757 = true := by
  cega

/-- The fields `13` to `24` of the node `5757` pass. -/
theorem node5757_second : fieldsCheck 13 12 5757 node5757 = true := by
  cega

/-- The stored value of the node `5758`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5758 : ℕ :=
  consChunk 288 0x800000000000000001378add80000000000000000399ada57ffffffffffffffff440dcb3 <|
  consChunk 288 0x800000000000000000b90a9a7ffffffffffffffffee0465a7ffffffffffffffffec403db <|
  consChunk 288 0x7fffffffffffffffff92a75680000000000000000089077e7fffffffffffffffff629946 <|
  consChunk 288 0x8000000000000000003a92d37fffffffffffffffffc2e0f2800000000000000000784fa0 <|
  consChunk 288 0x7fffffffffffffffffcf59de7fffffffffffffffffdbb4c68000000000000000003df0af <|
  consChunk 288 0x7fffffffffffffffffebde2f800000000000000000326b9e7ffffffffffffffffffbe945 <|
  consChunk 288 0x7ffffffffffffffffffcd66280000000000000000022078b7fffffffffffffffffeb9a8b <|
  consChunk 288 0x7fffffffffffffffffebb4fa7fffffffffffffffffffaa307fffffffffffffffffdfd4a8 <|
  consChunk 288 0x80000000000055f18953b3d180000000000fedf9687f6fe77ffffffffffffffffffb019c <|
  consChunk 288 0x80000000000000a77ebf29948000000000000198ee3fa3ef800000000000050c075d6a39 <|
  consChunk 288 0x800000000000016975c4092980000000000000010911ae3680000000000000336bf5fabb <|
  consChunk 288 0x8000000000000006c3142b4c800000000000000ab9bffef680000000000000218c1e7acc <|
  consChunk 288 0x8000000000000000042e25268000000000000000e2b5f90f8000000000000000bd535c96 <|
  consChunk 288 0x80000000000000003a108f538000000000000000456a4e058000000000000000879ed2e9 <|
  consChunk 288 0x80000000000000000711fa1f8000000000000000e24b94e280000000000000000f529e81 <|
  consChunk 288 0x80000000000000003ea9764480000000000000001bb24fa2800000000000000118c5f7bf <|
  consChunk 288 0x800000000000000000793b6a8000000000000000299dcbd180000000000000004c2bab45 <|
  0x8000000000004d9e7a4a2cef8000000000000bf338956a5f8000000000000000075c4092

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5758` pass. -/
theorem node5758_first : firstCheck 5758 node5758 = true := by
  cega

/-- The fields `13` to `24` of the node `5758` pass. -/
theorem node5758_second : fieldsCheck 13 12 5758 node5758 = true := by
  cega

/-- The stored value of the node `5759`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5759 : ℕ :=
  consChunk 288 0x8000000000000000012c46518000000000000000037ff0887ffffffffffffffff48aeb33 <|
  consChunk 288 0x800000000000000000b191f77ffffffffffffffffeea53fd7ffffffffffffffffeceff88 <|
  consChunk 288 0x7fffffffffffffffff97d77480000000000000000084d60d7fffffffffffffffff690de5 <|
  consChunk 288 0x8000000000000000003806857fffffffffffffffffc62a7f80000000000000000073314d <|
  consChunk 288 0x7fffffffffffffffffd1d8137fffffffffffffffffdc7fe18000000000000000003ae81e <|
  consChunk 288 0x7fffffffffffffffffed5d3a800000000000000000307e107ffffffffffffffffffca27f <|
  consChunk 288 0x7ffffffffffffffffffc5bf1800000000000000000204f627fffffffffffffffffec0859 <|
  consChunk 288 0x7fffffffffffffffffec6be77fffffffffffffffffff1f3f7fffffffffffffffffe1167b <|
  consChunk 288 0x8000000000005532e9aa669d80000000000fcb303020f8727ffffffffffffffffffb9378 <|
  consChunk 288 0x80000000000000a614a3972380000000000001950978f15880000000000005014d181bf0 <|
  consChunk 288 0x80000000000001666dbe616d8000000000000000f1f2fe0e8000000000000032ceed69dc <|
  consChunk 288 0x8000000000000006a9ae7a3d800000000000000a9cbc6b128000000000000021279b369c <|
  consChunk 288 0x800000000000000003fe93688000000000000000dce358718000000000000000b9cc6d58 <|
  consChunk 288 0x800000000000000038424a638000000000000000442676aa80000000000000008208ddf6 <|
  consChunk 288 0x80000000000000000547df5b8000000000000000e02171fc80000000000000000da0876a <|
  consChunk 288 0x80000000000000003def83db80000000000000001aa54919800000000000000115b41990 <|
  consChunk 288 0x8000000000000000007661618000000000000000291dfdde80000000000000004af4eae4 <|
  0x8000000000004d70741c575d8000000000000be4bc02bc608000000000000000074ed951

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5759` pass. -/
theorem node5759_first : firstCheck 5759 node5759 = true := by
  cega

/-- The fields `13` to `24` of the node `5759` pass. -/
theorem node5759_second : fieldsCheck 13 12 5759 node5759 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
