/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0449
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3688` to `3695` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3688` to `3695`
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

* `node3688` to `node3695`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3688_first`, `_second` to `node3695_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3688`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3688 : ℕ :=
  consChunk 288 0x80000000000001131d89944580000000000000f8416d7b797fffffffffffff2ca2fff50d <|
  consChunk 288 0x80000000000000ae42f95e0c7fffffffffffff27110cb5b97fffffffffffff03116c0998 <|
  consChunk 288 0x7fffffffffffffa1fa69da9b8000000000000028349ccc977fffffffffffff81eb5d12a5 <|
  consChunk 288 0x800000000000001fb264d4c47fffffffffffffced6f396fe8000000000000045cd9ba133 <|
  consChunk 288 0x7fffffffffffffd870beaf597fffffffffffffec1691d88b8000000000000025d4fb190d <|
  consChunk 288 0x7ffffffffffffff5f2804c63800000000000002c488ac61d800000000000000f1508a6eb <|
  consChunk 288 0x7ffffffffffffffaf2c06a3a8000000000000017eab478a77fffffffffffffde4077567b <|
  consChunk 288 0x7ffffffffffffff4ce71b0b080000000000000014f6bcd3c7fffffffffffffeadbc7bd5f <|
  consChunk 288 0x80000005f4b7666007125a3280000005e9d941647bd212167ffffffffffffffd4385aca4 <|
  consChunk 288 0x800000019b6c2589db598b6f80000002b3375eacbc72df4d8000000499de062d855ac4a5 <|
  consChunk 288 0x800000000d6ce9d5279f0aa1800000007e5dad65da63840a80000000f51519602140055a <|
  consChunk 288 0x800000001b562bf30e84c4af800000002e474ec7097c1007800000004cc76ebb03c0fd1e <|
  consChunk 288 0x8000000008ad7206a79928da800000001225c0d4f6b71df38000000009262cb1b29e2dd5 <|
  consChunk 288 0x800000000d06f99932006df5800000000092bbca80d02ed180000000104113e6381d855b <|
  consChunk 288 0x80000000041f81e2a07bdd258000000005406581640961978000000001de53156d0cad5b <|
  consChunk 288 0x800000000027d139aa0244058000000003ab68c5d29235d680000000004364deb472d398 <|
  consChunk 288 0x80000000000000002684796480000000001ef9611673cab78000000002005b1a44097b4e <|
  0x80000000000b13f71ab8d48b80000000000b13ec100ab782800000000000000002e7add3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3688` pass. -/
theorem node3688_first : firstCheck 3688 node3688 = true := by
  cega

/-- The fields `13` to `24` of the node `3688` pass. -/
theorem node3688_second : fieldsCheck 13 12 3688 node3688 = true := by
  cega

/-- The stored value of the node `3689`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3689 : ℕ :=
  consChunk 288 0x8000000000000107b32ba3e980000000000000eaf4a3e91d7fffffffffffff3a09fb007d <|
  consChunk 288 0x80000000000000a98e102d2f7fffffffffffff2d5aaecb7b7fffffffffffff0b8780b24e <|
  consChunk 288 0x7fffffffffffffa4a2b2d06180000000000000271bec8ef47fffffffffffff8540481167 <|
  consChunk 288 0x800000000000001ebebf72dc7fffffffffffffd087bc791e8000000000000043abd2f87b <|
  consChunk 288 0x7fffffffffffffd9be42e2617fffffffffffffed340f6b26800000000000002471263c18 <|
  consChunk 288 0x7ffffffffffffff66959d049800000000000002b30e9d175800000000000000ee0eabe56 <|
  consChunk 288 0x7ffffffffffffffaefd9f2ec80000000000000175278430d7fffffffffffffdebbfb578c <|
  consChunk 288 0x7ffffffffffffff535d0b45e8000000000000001522207ed7fffffffffffffeb50c9a281 <|
  consChunk 288 0x80000005f2868dcb0bfe44b280000005e74ba7c83dff61f87ffffffffffffffd309376f5 <|
  consChunk 288 0x800000019c25dfc6fe54e7eb80000002b378773265e3cc3e8000000498f1c08a855346a5 <|
  consChunk 288 0x800000000d761c6c16f49d6b800000007ebc2565e396e2a280000000f5c9b3e015d4fc77 <|
  consChunk 288 0x800000001b3c0309eb432481800000002e2f7efe050c30c9800000004cd9dac3382879b8 <|
  consChunk 288 0x8000000008a9f42d657dc04280000000121b34410cabd20b80000000091d86451342855b <|
  consChunk 288 0x800000000d14a79717ef5b5580000000009170c4cd4d50e38000000010463aabc8a118c1 <|
  consChunk 288 0x80000000042bcae39e70338a80000000054823263b6d26898000000001e4204b7cd37db5 <|
  consChunk 288 0x8000000000279879f9d728e98000000003b184ed8e862f8e800000000043717194ff8266 <|
  consChunk 288 0x8000000000000000265bc20480000000001f2e192675f0bc8000000001fd24d288fa7f1c <|
  0x80000000000b0ebe43f9cc0480000000000b0eb07ea3a3ab800000000000000002e5428c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3689` pass. -/
theorem node3689_first : firstCheck 3689 node3689 = true := by
  cega

/-- The fields `13` to `24` of the node `3689` pass. -/
theorem node3689_second : fieldsCheck 13 12 3689 node3689 = true := by
  cega

/-- The stored value of the node `3690`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3690 : ℕ :=
  consChunk 288 0x80000000000000fc4edbbd5380000000000000ddb28ae6087fffffffffffff47645a01ef <|
  consChunk 288 0x80000000000000a4d76d5e787fffffffffffff33a55b01df7fffffffffffff13fc0e22d2 <|
  consChunk 288 0x7fffffffffffffa74a0624878000000000000026032b34307fffffffffffff889614d60f <|
  consChunk 288 0x800000000000001dcc4996f77fffffffffffffd23624ccae80000000000000418c4bd464 <|
  consChunk 288 0x7fffffffffffffdb0bc829447fffffffffffffee513f516180000000000000230ec21376 <|
  consChunk 288 0x7ffffffffffffff6e0f2db51800000000000002a17db9f0a800000000000000eac4bf517 <|
  consChunk 288 0x7ffffffffffffffaec3d86c28000000000000016b89128d97fffffffffffffdf388b585d <|
  consChunk 288 0x7ffffffffffffff59b848b6b800000000000000153d918b07fffffffffffffebc6046b54 <|
  consChunk 288 0x80000005f04f6ccf3f96e46580000005e4b9180690798fba7ffffffffffffffd1e3d5fdc <|
  consChunk 288 0x800000019cdc419cd04c9b8280000002b3b3f44d41fa48628000000497fe56786effabc2 <|
  consChunk 288 0x800000000d7f6a5cd749248e800000007f1b2b0730ec1b9080000000f67d55a2d40ae957 <|
  consChunk 288 0x800000001b21ba969c77b3fa800000002e183a85df07fd92800000004ced425798303829 <|
  consChunk 288 0x8000000008a677bc5798138a80000000120ff1f8479bd6af800000000914aebdafa84a70 <|
  consChunk 288 0x800000000d21f207ffb5ebe28000000000902ef5c12bfa5480000000104a9543c2954ce6 <|
  consChunk 288 0x800000000438435f5b2e2b9780000000054fd31608eef4058000000001e9de9d2887c5b7 <|
  consChunk 288 0x80000000002757bdd068ae9f8000000003b8041f9e89d8408000000000437b872b517bea <|
  consChunk 288 0x80000000000000002634234c80000000001f5c788273c09d8000000001fa2e0461552821 <|
  0x80000000000b097d94bd618f80000000000b096d1c677be6800000000000000002e2d0a3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3690` pass. -/
theorem node3690_first : firstCheck 3690 node3690 = true := by
  cega

/-- The fields `13` to `24` of the node `3690` pass. -/
theorem node3690_second : fieldsCheck 13 12 3690 node3690 = true := by
  cega

/-- The stored value of the node `3691`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3691 : ℕ :=
  consChunk 288 0x80000000000000f0f0368d4180000000000000d07ab6952b7fffffffffffff54b285c05c <|
  consChunk 288 0x80000000000000a01ec457897fffffffffffff39f15d67f77fffffffffffff1c6f67cdf8 <|
  consChunk 288 0x7fffffffffffffa9f0b1586f8000000000000024ea3caa967fffffffffffff8bed0f17f6 <|
  consChunk 288 0x800000000000001cdaed8f6f7fffffffffffffd3e257e61c800000000000003f6ec45913 <|
  consChunk 288 0x7fffffffffffffdc595846f97fffffffffffffef6e23fbf08000000000000021adb9caba <|
  consChunk 288 0x7ffffffffffffff7595155838000000000000028fd577d6e800000000000000e772cd7fb <|
  consChunk 288 0x7ffffffffffffffae7e5fe1d80000000000000161ce8c6987fffffffffffffdfb63320f9 <|
  consChunk 288 0x7ffffffffffffff5ffafbb3f8000000000000001547fe3717fffffffffffffec3b9f4c81 <|
  consChunk 288 0x80000005ee12605f2530b43e80000005e221eb6773b754bc7ffffffffffffffd0c977d1f <|
  consChunk 288 0x800000019d8f5f93f9a167c680000002b3ea0050f9aa3f0980000004970413f3d99f62f2 <|
  consChunk 288 0x800000000d88d49262c2b80d800000007f7ac5337934306380000000f73008729caef4ed <|
  consChunk 288 0x800000001b075ca27e95c792800000002e018c45561b80f0800000004d01ae9e2a9d68f8 <|
  consChunk 288 0x8000000008a2fccbb3ae932b800000001204007ae6c473b780000000090baa1c9c3ab2db <|
  consChunk 288 0x800000000d2ed6493d58dc0580000000008ef68142bff56c80000000104e249e545b1c1a <|
  consChunk 288 0x800000000444e8b7d3607c04800000000557747bb2ec0c228000000001ef8c3abf7f786f <|
  consChunk 288 0x8000000000270efe049d2f8d8000000003bee62e307f513d80000000004383603e62c50b <|
  consChunk 288 0x8000000000000000260d950b80000000001f840b330d4ccb8000000001f777c35a89f804 <|
  0x80000000000b04354f53eac180000000000b04222b9a668e800000000000000002e0582e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3691` pass. -/
theorem node3691_first : firstCheck 3691 node3691 = true := by
  cega

/-- The fields `13` to `24` of the node `3691` pass. -/
theorem node3691_second : fieldsCheck 13 12 3691 node3691 = true := by
  cega

/-- The stored value of the node `3692`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3692 : ℕ :=
  consChunk 288 0x80000000000000e596e58dfa80000000000000c34cc8c66e7fffffffffffff61f4d9dc59 <|
  consChunk 288 0x800000000000009b63d0f09e7fffffffffffff403ef8a71c7fffffffffffff24e1d65fc6 <|
  consChunk 288 0x7fffffffffffffac96fbd7188000000000000023d1074c707fffffffffffff8f457b7964 <|
  consChunk 288 0x800000000000001bea977bb67fffffffffffffd58c7de4f8800000000000003d52ff5471 <|
  consChunk 288 0x7fffffffffffffdda6fa7e8a7ffffffffffffff08abef75180000000000000204dfb0216 <|
  consChunk 288 0x7ffffffffffffff7d27916a68000000000000027e1571ffd800000000000000e418d92a4 <|
  consChunk 288 0x7ffffffffffffffae2cf097380000000000000157f6bcd847fffffffffffffe034fd5ced <|
  consChunk 288 0x7ffffffffffffff66273bd4e8000000000000001540632d87fffffffffffffecb1befbf0 <|
  consChunk 288 0x80000005ebcfebd64867da4680000005df869fb3a9d65ce97ffffffffffffffcfbb59ba5 <|
  consChunk 288 0x800000019e3f5dc64fdb093580000002b41adbd40aa3b22a80000004960365e92579c64c <|
  consChunk 288 0x800000000d925cbe6ef4c0fc800000007fdb019717a6514180000000f7e1e11cb64546d0 <|
  consChunk 288 0x800000001aecf5520ebe444a800000002deb826c3e67a7e9800000004d172d915e6059fb <|
  consChunk 288 0x80000000089f8365ab248b518000000011f76806665c49768000000009027d32808a9b60 <|
  consChunk 288 0x800000000d3b526b9971006280000000008dc772ddc14bcb800000001050eb347a346e7f <|
  consChunk 288 0x800000000451b8996ed05e2d80000000055f067d4c1b5f518000000001f527ab4143e205 <|
  consChunk 288 0x800000000026be32cdf8871f8000000003c62b04b9384d8080000000004389343ea5fd8a <|
  consChunk 288 0x800000000000000025e80f3780000000001fa45842e81d348000000001f50324d6bbf618 <|
  0x80000000000afee5dd30452a80000000000afed015a33184800000000000000002ddd946

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3692` pass. -/
theorem node3692_first : firstCheck 3692 node3692 = true := by
  cega

/-- The fields `13` to `24` of the node `3692` pass. -/
theorem node3692_second : fieldsCheck 13 12 3692 node3692 = true := by
  cega

/-- The stored value of the node `3693`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3693 : ℕ :=
  consChunk 288 0x80000000000000da42baf85380000000000000b6288e74417fffffffffffff6f2b887f40 <|
  consChunk 288 0x8000000000000096a66a603c7fffffffffffff468e50f2b37fffffffffffff2d537fd917 <|
  consChunk 288 0x7fffffffffffffaf3d18cb168000000000000022b77966397fffffffffffff929f87a0a4 <|
  consChunk 288 0x800000000000001afb3af2787fffffffffffffd734b26f3f800000000000003b38d02d06 <|
  consChunk 288 0x7fffffffffffffdef4ace0547ffffffffffffff1a70f8902800000000000001eef7d77d4 <|
  consChunk 288 0x7ffffffffffffff84c67cbdf8000000000000026c3db581a800000000000000e0b6c5281 <|
  consChunk 288 0x7ffffffffffffffadcf653368000000000000014e00eac777fffffffffffffe0b4f1f135 <|
  consChunk 288 0x7ffffffffffffff6c3ee33128000000000000001525e1f2d7fffffffffffffed2881e4ff <|
  consChunk 288 0x80000005e9889ef2b2dfa40680000005dce7be0a376866c57ffffffffffffffcebaa13e6 <|
  consChunk 288 0x800000019eec669422205a2080000002b446cfc2c45dc3a08000000494fcc483c1e236cc <|
  consChunk 288 0x800000000d9c04e8cd28cced80000000803bf0bc0e02c6af80000000f892f91377c76293 <|
  consChunk 288 0x800000001ad2918c066867cd800000002dd62c660c111638800000004d2dcf20ad2af9a4 <|
  consChunk 288 0x80000000089c0b8d2284b9bc8000000011ea319a6fc005ea8000000008f92d1f902e26ae <|
  consChunk 288 0x800000000d4764de47d0466d80000000008ca1c8a876c2c4800000001052ec3ffb8af51c <|
  consChunk 288 0x80000000045eb0c2e007c692800000000566883f211cdb698000000001faaf96be01c75a <|
  consChunk 288 0x800000000026655bb1ece9598000000003cdd28c6db85dff8000000000438d36338b9e7c <|
  consChunk 288 0x800000000000000025c389eb80000000001fbce860d0af798000000001f2d1364d28b686 <|
  0x80000000000af98fb4f94d6b80000000000af977511cc139800000000000000002db5401

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3693` pass. -/
theorem node3693_first : firstCheck 3693 node3693 = true := by
  cega

/-- The fields `13` to `24` of the node `3693` pass. -/
theorem node3693_second : fieldsCheck 13 12 3693 node3693 = true := by
  cega

/-- The stored value of the node `3694`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3694 : ℕ :=
  consChunk 288 0x80000000000000cef3c4d59c80000000000000a90e13dad77fffffffffffff7c568712eb <|
  consChunk 288 0x8000000000000091e6903d277fffffffffffff4cdf5d96187fffffffffffff35c45737c5 <|
  consChunk 288 0x7fffffffffffffb1e31d537c80000000000000219d8d07ce7fffffffffffff95fb3f417a <|
  consChunk 288 0x800000000000001a0cd6efd17fffffffffffffd8dafe40dd8000000000000039202328c1 <|
  consChunk 288 0x7fffffffffffffe0425fa5597ffffffffffffff2c311c8b9800000000000001d92485c81 <|
  consChunk 288 0x7ffffffffffffff8c71218628000000000000025a4ef50f6800000000000000dd4c41b3f <|
  consChunk 288 0x7ffffffffffffffad65c57ec80000000000000143ed0c98e7fffffffffffffe13614e691 <|
  consChunk 288 0x7ffffffffffffff72436ff2380000000000000014f7d17027fffffffffffffed9ffd9020 <|
  consChunk 288 0x80000005e73cf8f5ccbfe68480000005da45bf1b108344b47ffffffffffffffcdc84eb9d <|
  consChunk 288 0x800000019f969fe61067a9d780000002b46e1d888a076c098000000493f09ae795be4930 <|
  consChunk 288 0x800000000da5cee9ff75cef980000000809da173edb65f9c80000000f94366f758d92395 <|
  consChunk 288 0x800000001ab83d73f35aecc1800000002dc1987fff21da75800000004d45a1d83e032cd6 <|
  consChunk 288 0x80000000089895455889b8838000000011dc65dc295d7fd18000000008efbec342099524 <|
  consChunk 288 0x800000000d530c08aa0edbce80000000008b8580c6ea67f48000000010542ad51a18eede <|
  consChunk 288 0x80000000046bcebf52490e5580000000056df8e768d1759c800000000200228789750cbd <|
  consChunk 288 0x80000000002604884822388b8000000003d5dc8ac74cfe358000000000438f9b0c32de80 <|
  consChunk 288 0x8000000000000000259ffd6c80000000001fcd4d55a1c8028000000001f0e2f2246e56b6 <|
  0x80000000000af43341734c6180000000000af41848bf762c800000000000000002d8c877

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3694` pass. -/
theorem node3694_first : firstCheck 3694 node3694 = true := by
  cega

/-- The fields `13` to `24` of the node `3694` pass. -/
theorem node3694_second : fieldsCheck 13 12 3694 node3694 = true := by
  cega

/-- The stored value of the node `3695`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3695 : ℕ :=
  consChunk 288 0x80000000000000c3aa5318e3800000000000009bfdaad6ff7fffffffffffff89758827f2 <|
  consChunk 288 0x800000000000008d246ecbc77fffffffffffff5331e43aea7fffffffffffff3e34172e68 <|
  consChunk 288 0x7fffffffffffffb488fd3095800000000000002083494f3b7fffffffffffff99588870f5 <|
  consChunk 288 0x80000000000000191f77346c7fffffffffffffda7f54efd88000000000000037090046a6 <|
  consChunk 288 0x7fffffffffffffe18ff398b87ffffffffffffff3debe67e5800000000000001c36742d44 <|
  consChunk 288 0x7ffffffffffffff942628ffc800000000000002484a99ab5800000000000000d9d8c4d0a <|
  consChunk 288 0x7ffffffffffffffacf04c73680000000000000139bbd9aa47fffffffffffffe1b866249b <|
  consChunk 288 0x7ffffffffffffff7835fa8f580000000000000014b5c53967fffffffffffffee183dcae8 <|
  consChunk 288 0x80000005e4ed4f47ef35ed4c80000005d7a0f2e400b0e0237ffffffffffffffcce5370e5 <|
  consChunk 288 0x80000001a03e2158d0d9c7a480000002b490f0cc5ddc114f8000000492df31ad2788cc78 <|
  consChunk 288 0x800000000dafbbee3b417b328000000081001c921a2997ca80000000f9f337ab145a84fe <|
  consChunk 288 0x800000001a9e030d8b3f98d1800000002dadd1c6b04e4e19800000004d5eafcaf01ffec3 <|
  consChunk 288 0x8000000008952098cac1adf98000000011ce0c1659c5360f8000000008e6363b5b71c67d <|
  consChunk 288 0x800000000d5e45e9c6bcdab580000000008a72a69a9c083e800000001054a910f8121b0b <|
  consChunk 288 0x8000000004790fa23e6ab9da80000000057557a1d20c1f5a8000000002057eb075efc8db <|
  consChunk 288 0x8000000000259bdfd5afb6448000000003de48810c08a013800000000043909fd42af5b0 <|
  consChunk 288 0x8000000000000000257d622780000000001fd528cb85edff8000000001ef3935ba093ec6 <|
  0x80000000000aeed0ca6c879c80000000000aeeb3444db762800000000000000002d636c0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3695` pass. -/
theorem node3695_first : firstCheck 3695 node3695 = true := by
  cega

/-- The fields `13` to `24` of the node `3695` pass. -/
theorem node3695_second : fieldsCheck 13 12 3695 node3695 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
