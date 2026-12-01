/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0198
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1680` to `1687` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1680` to `1687`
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

* `node1680` to `node1687`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1680_first`, `_second` to `node1687_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1680`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1680 : ℕ :=
  consChunk 288 0x8000000000000000030d0d3080000000000000001166baba7ffffffffffffffff081ee0b <|
  consChunk 288 0x8000000000000000027ebeb57ffffffffffffffffc8ff7aa7ffffffffffffffffb3ba94b <|
  consChunk 288 0x7ffffffffffffffffe973d248000000000000000015dfd8a7ffffffffffffffffe0bff80 <|
  consChunk 288 0x800000000000000000ad1c477fffffffffffffffff4c10908000000000000000015bf7b0 <|
  consChunk 288 0x7fffffffffffffffff75ba227fffffffffffffffff716ce1800000000000000000a8573a <|
  consChunk 288 0x7fffffffffffffffffdc42cc800000000000000000a11a6780000000000000000004e0bb <|
  consChunk 288 0x7fffffffffffffffffe60a888000000000000000005d17a37fffffffffffffffffa8f0a5 <|
  consChunk 288 0x7fffffffffffffffffb795937fffffffffffffffffe532cd7fffffffffffffffff9a3fa6 <|
  consChunk 288 0x800000000000000069961e4780000000000000006137e4ed800000000000000000013255 <|
  consChunk 288 0x80000000000000003881fd88800000000000000047018b1480000000000000005fadb8e6 <|
  consChunk 288 0x80000000000000000417ef8a80000000000000002241130d80000000000000002e9e435f <|
  consChunk 288 0x80000000000000000c858b5c800000000000000013fa668d80000000000000001b3c25c7 <|
  consChunk 288 0x80000000000000000046fa42800000000000000008c86fb6800000000000000004ae3ffe <|
  consChunk 288 0x800000000000000002da0c2c800000000000000000c99b008000000000000000069d557c <|
  consChunk 288 0x80000000000000000334a29a80000000000000000061035d800000000000000002f18d4a <|
  consChunk 288 0x800000000000000000a29361800000000000000001b369478000000000000000009042d5 <|
  consChunk 288 0x800000000000000001d0bc6d80000000000000000066c630800000000000000000da33dc <|
  0x80000000000001f37736ae768000000000000068a0298c758000000000000001a45a014b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1680` pass. -/
theorem node1680_first : firstCheck 1680 node1680 = true := by
  cega

/-- The fields `13` to `24` of the node `1680` pass. -/
theorem node1680_second : fieldsCheck 13 12 1680 node1680 = true := by
  cega

/-- The stored value of the node `1681`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1681 : ℕ :=
  consChunk 288 0x800000000000000002ec7063800000000000000010fd3c7f7ffffffffffffffff0e086cc <|
  consChunk 288 0x80000000000000000264885c7ffffffffffffffffcafb4d57ffffffffffffffffb634503 <|
  consChunk 288 0x7ffffffffffffffffea9b20280000000000000000152cb587ffffffffffffffffe21ed13 <|
  consChunk 288 0x800000000000000000a4a6677fffffffffffffffff57ad3d8000000000000000014b1692 <|
  consChunk 288 0x7fffffffffffffffff7e579b7fffffffffffffffff73f8db8000000000000000009e1b7a <|
  consChunk 288 0x7fffffffffffffffffe16b4c8000000000000000009ab1708000000000000000000777f8 <|
  consChunk 288 0x7fffffffffffffffffe42ddd8000000000000000005739447fffffffffffffffffaa7026 <|
  consChunk 288 0x7fffffffffffffffffba0f067fffffffffffffffffe356437fffffffffffffffff9e7173 <|
  consChunk 288 0x80000000000000009798477e800000000000000089c7a4fd800000000000000000032425 <|
  consChunk 288 0x800000000000000054f42024800000000000000069027d0680000000000000008ae68e26 <|
  consChunk 288 0x80000000000000000677338a8000000000000000354d40a480000000000000004775414f <|
  consChunk 288 0x8000000000000000149917928000000000000000208f3eec80000000000000002badf3ca <|
  consChunk 288 0x80000000000000000053edc280000000000000000ea4840b800000000000000007d52f9c <|
  consChunk 288 0x8000000000000000044a5d46800000000000000001980a4180000000000000000ae93aad <|
  consChunk 288 0x8000000000000000053af69380000000000000000071b8a08000000000000000054503c4 <|
  consChunk 288 0x80000000000000000144a4178000000000000000026c36718000000000000000012eca1b <|
  consChunk 288 0x800000000000000001c791f4800000000000000000d3daac80000000000000000117e869 <|
  0x8000000000000209ac4b2e698000000000000067973068ac8000000000000001a45a9f38

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1681` pass. -/
theorem node1681_first : firstCheck 1681 node1681 = true := by
  cega

/-- The fields `13` to `24` of the node `1681` pass. -/
theorem node1681_second : fieldsCheck 13 12 1681 node1681 = true := by
  cega

/-- The stored value of the node `1682`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1682 : ℕ :=
  consChunk 288 0x800000000000000002d7f0ad800000000000000010a154957ffffffffffffffff1327ac9 <|
  consChunk 288 0x80000000000000000253eb1e7ffffffffffffffffcc53d377ffffffffffffffffb7fcafc <|
  consChunk 288 0x7ffffffffffffffffeb436418000000000000000014aa8a57ffffffffffffffffe2f5d1a <|
  consChunk 288 0x8000000000000000009fbdd97fffffffffffffffff5da91f800000000000000001413905 <|
  consChunk 288 0x7fffffffffffffffff82d91d7fffffffffffffffff76a7ef80000000000000000098b199 <|
  consChunk 288 0x7fffffffffffffffffe37de48000000000000000009690bc8000000000000000000831cd <|
  consChunk 288 0x7fffffffffffffffffe3f4a1800000000000000000542ac77fffffffffffffffffac0fa0 <|
  consChunk 288 0x7fffffffffffffffffbbcae37fffffffffffffffffe31f877fffffffffffffffffa1198f <|
  consChunk 288 0x80000000000000008d8f707c80000000000000007f56884d80000000000000000003baa2 <|
  consChunk 288 0x800000000000000052da7c72800000000000000064c1a4c98000000000000000830ca05e <|
  consChunk 288 0x8000000000000000068a5b62800000000000000035c598cf800000000000000046df5f23 <|
  consChunk 288 0x8000000000000000159fe26c800000000000000021d072ca80000000000000002cb5772b <|
  consChunk 288 0x8000000000000000003f318680000000000000000f83ace6800000000000000008497c99 <|
  consChunk 288 0x8000000000000000042e6b0d800000000000000001e458f580000000000000000b782e90 <|
  consChunk 288 0x8000000000000000057aa854800000000000000000545b4f800000000000000005d63082 <|
  consChunk 288 0x80000000000000000182aec68000000000000000023f06398000000000000000016de811 <|
  consChunk 288 0x800000000000000001be902b800000000000000000fd2a16800000000000000000e94175 <|
  0x80000000000002215f1538a9800000000000006687fda8838000000000000001a47cde25

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1682` pass. -/
theorem node1682_first : firstCheck 1682 node1682 = true := by
  cega

/-- The fields `13` to `24` of the node `1682` pass. -/
theorem node1682_second : fieldsCheck 13 12 1682 node1682 = true := by
  cega

/-- The stored value of the node `1683`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1683 : ℕ :=
  consChunk 288 0x800000000000000002d0532980000000000000001053ccaa7ffffffffffffffff17713ed <|
  consChunk 288 0x8000000000000000024d838c7ffffffffffffffffccfeba57ffffffffffffffffb9087ab <|
  consChunk 288 0x7ffffffffffffffffeb6486c80000000000000000145c7107ffffffffffffffffe33c45c <|
  consChunk 288 0x8000000000000000009e9b857fffffffffffffffff5da7b48000000000000000013ed288 <|
  consChunk 288 0x7fffffffffffffffff82fafa7fffffffffffffffff797d3f80000000000000000098698a <|
  consChunk 288 0x7fffffffffffffffffe2478480000000000000000094dd5280000000000000000006f034 <|
  consChunk 288 0x7fffffffffffffffffe57981800000000000000000541ad97fffffffffffffffffadd17f <|
  consChunk 288 0x7fffffffffffffffffbcbcdc7fffffffffffffffffe4a9d17fffffffffffffffffa21ec0 <|
  consChunk 288 0x800000000000000053cb896980000000000000004a8965f180000000000000000002df45 <|
  consChunk 288 0x80000000000000003402a15380000000000000003dcd3fa480000000000000004ea4b497 <|
  consChunk 288 0x80000000000000000441784d80000000000000002359fc1780000000000000002d696d11 <|
  consChunk 288 0x80000000000000000ec7f281800000000000000016bc454280000000000000001d7d92f6 <|
  consChunk 288 0x80000000000000000019c1c380000000000000000ab2a12e800000000000000005ace086 <|
  consChunk 288 0x8000000000000000029df6a28000000000000000016ffb87800000000000000007d7b3bf <|
  consChunk 288 0x800000000000000003c14c818000000000000000002108e98000000000000000042ebefa <|
  consChunk 288 0x8000000000000000012a0ecf80000000000000000151471780000000000000000119cf3e <|
  consChunk 288 0x800000000000000001b5b66f800000000000000000c0be6980000000000000000074d0a3 <|
  0x80000000000002040f5b9bd280000000000000657ede4a8d8000000000000001a48ec491

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1683` pass. -/
theorem node1683_first : firstCheck 1683 node1683 = true := by
  cega

/-- The fields `13` to `24` of the node `1683` pass. -/
theorem node1683_second : fieldsCheck 13 12 1683 node1683 = true := by
  cega

/-- The stored value of the node `1684`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1684 : ℕ :=
  consChunk 288 0x800000000000000002d39e2080000000000000001012a1607ffffffffffffffff1b03965 <|
  consChunk 288 0x8000000000000000024fc1977ffffffffffffffffcd166cc7ffffffffffffffffb974110 <|
  consChunk 288 0x7ffffffffffffffffeb1369680000000000000000143a98b7ffffffffffffffffe30856c <|
  consChunk 288 0x800000000000000000a0a9697fffffffffffffffff5896ad80000000000000000142bd63 <|
  consChunk 288 0x7fffffffffffffffff7f6a7e7fffffffffffffffff7c70ef8000000000000000009c7894 <|
  consChunk 288 0x7fffffffffffffffffde4b61800000000000000000953816800000000000000000040394 <|
  consChunk 288 0x7fffffffffffffffffe875a880000000000000000056931d7fffffffffffffffffafaf14 <|
  consChunk 288 0x7fffffffffffffffffbd03367fffffffffffffffffe7ae277fffffffffffffffffa1c105 <|
  consChunk 288 0x80000000000000001a1370a98000000000000000170c4e2a80000000000000000000cc02 <|
  consChunk 288 0x80000000000000001209bc9480000000000000001469a9538000000000000000190cfc6d <|
  consChunk 288 0x8000000000000000017f5a0380000000000000000d67bd638000000000000000103d2015 <|
  consChunk 288 0x800000000000000005c6308580000000000000000887edab80000000000000000aa0d50d <|
  consChunk 288 0x80000000000000000002589580000000000000000435a44a8000000000000000022b0aaa <|
  consChunk 288 0x800000000000000000e523bc8000000000000000009becfd8000000000000000030daf91 <|
  consChunk 288 0x8000000000000000017fbbe780000000000000000001f20d800000000000000001af6526 <|
  consChunk 288 0x8000000000000000008529bd80000000000000000067a107800000000000000000788abe <|
  consChunk 288 0x800000000000000001ad042180000000000000000050b9368000000000000000001ae5f1 <|
  0x80000000000001f2be9eaa2e80000000000000649695bb708000000000000001a41fdb28

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1684` pass. -/
theorem node1684_first : firstCheck 1684 node1684 = true := by
  cega

/-- The fields `13` to `24` of the node `1684` pass. -/
theorem node1684_second : fieldsCheck 13 12 1684 node1684 = true := by
  cega

/-- The stored value of the node `1685`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1685 : ℕ :=
  consChunk 288 0x800000000000000002dd943980000000000000000fd97ecb7ffffffffffffffff1e1fa0b <|
  consChunk 288 0x800000000000000002574a097ffffffffffffffffccd3a3e7ffffffffffffffffb97c831 <|
  consChunk 288 0x7ffffffffffffffffea7ccef8000000000000000014342cd7ffffffffffffffffe289a3b <|
  consChunk 288 0x800000000000000000a4a7217fffffffffffffffff5073ef8000000000000000014a8241 <|
  consChunk 288 0x7fffffffffffffffff799baf7fffffffffffffffff7f721d800000000000000000a32ac5 <|
  consChunk 288 0x7fffffffffffffffffd8a2f180000000000000000096d4f5800000000000000000001732 <|
  consChunk 288 0x7fffffffffffffffffec52038000000000000000005a95107fffffffffffffffffb19a3d <|
  consChunk 288 0x7fffffffffffffffffbcdf677fffffffffffffffffeb94b97fffffffffffffffffa089fc <|
  consChunk 288 0x8000000000000000104766fa80000000000000000f971da37ffffffffffffffffffdfd1d <|
  consChunk 288 0x80000000000000000939f22080000000000000000af6fa1d80000000000000000ebf54d5 <|
  consChunk 288 0x8000000000000000008ba4c480000000000000000647317d800000000000000007a8dd93 <|
  consChunk 288 0x8000000000000000021ea9ff80000000000000000304d5b7800000000000000003c3a62e <|
  consChunk 288 0x8000000000000000000c32e9800000000000000001765a19800000000000000000ae99ff <|
  consChunk 288 0x800000000000000000727fd0800000000000000000185f6580000000000000000118b2eb <|
  consChunk 288 0x80000000000000000098fb4880000000000000000010b2b78000000000000000006c2e92 <|
  consChunk 288 0x8000000000000000001db32e80000000000000000043ee048000000000000000000ffa8e <|
  consChunk 288 0x800000000000000001a478a380000000000000000009dafd80000000000000000026451e <|
  0x80000000000001f5eba1a70c8000000000000063afacb6248000000000000001a3b151d0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1685` pass. -/
theorem node1685_first : firstCheck 1685 node1685 = true := by
  cega

/-- The fields `13` to `24` of the node `1685` pass. -/
theorem node1685_second : fieldsCheck 13 12 1685 node1685 = true := by
  cega

/-- The stored value of the node `1686`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1686 : ℕ :=
  consChunk 288 0x800000000000000002e8aad180000000000000000fa2baeb7ffffffffffffffff211a191 <|
  consChunk 288 0x8000000000000000025fb9887ffffffffffffffffcc8088d7ffffffffffffffffb971b7f <|
  consChunk 288 0x7ffffffffffffffffe9db3308000000000000000014332657ffffffffffffffffe1fe722 <|
  consChunk 288 0x800000000000000000a8f29d7fffffffffffffffff47d9d280000000000000000152e784 <|
  consChunk 288 0x7fffffffffffffffff7374ce7fffffffffffffffff826ac3800000000000000000aa45f3 <|
  consChunk 288 0x7fffffffffffffffffd2bdfd80000000000000000098a9357ffffffffffffffffffc0a44 <|
  consChunk 288 0x7ffffffffffffffffff049998000000000000000005ed3d47fffffffffffffffffb380a1 <|
  consChunk 288 0x7fffffffffffffffffbca7417fffffffffffffffffef97597fffffffffffffffff9f2daa <|
  consChunk 288 0x80000000000000003edfd02f80000000000000003aadcb127ffffffffffffffffffb14f3 <|
  consChunk 288 0x8000000000000000212a0a4d8000000000000000298f5b698000000000000000389c0d97 <|
  consChunk 288 0x80000000000000000231557f8000000000000000141e07a680000000000000001b0895e2 <|
  consChunk 288 0x800000000000000006ecdc7880000000000000000adbee2280000000000000000ea9a266 <|
  consChunk 288 0x8000000000000000002f4486800000000000000004c97bf480000000000000000277fc4d <|
  consChunk 288 0x800000000000000001a83c69800000000000000000530362800000000000000003a223ef <|
  consChunk 288 0x800000000000000001d26b6f8000000000000000004148bc800000000000000001747d01 <|
  consChunk 288 0x8000000000000000004aa1f080000000000000000105452c800000000000000000371ed4 <|
  consChunk 288 0x8000000000000000019c135b80000000000000000026dec38000000000000000008e7cf2 <|
  0x80000000000001f61f729e5b8000000000000062bc5938718000000000000001a37db052

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1686` pass. -/
theorem node1686_first : firstCheck 1686 node1686 = true := by
  cega

/-- The fields `13` to `24` of the node `1686` pass. -/
theorem node1686_second : fieldsCheck 13 12 1686 node1686 = true := by
  cega

/-- The stored value of the node `1687`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1687 : ℕ :=
  consChunk 288 0x800000000000000002ef43a180000000000000000f68954a7ffffffffffffffff2448db0 <|
  consChunk 288 0x800000000000000002649cf87ffffffffffffffffcc684fc7ffffffffffffffffb9a4c41 <|
  consChunk 288 0x7ffffffffffffffffe969dac80000000000000000142129e7ffffffffffffffffe1a5e94 <|
  consChunk 288 0x800000000000000000abe4927fffffffffffffffff416bbc80000000000000000158a7db <|
  consChunk 288 0x7fffffffffffffffff6ee2d07fffffffffffffffff85449d800000000000000000af87d1 <|
  consChunk 288 0x7fffffffffffffffffce114680000000000000000099a66c7ffffffffffffffffff8be94 <|
  consChunk 288 0x7ffffffffffffffffff3951880000000000000000061fdce7fffffffffffffffffb54fc2 <|
  consChunk 288 0x7fffffffffffffffffbcb1f37ffffffffffffffffff2ed537fffffffffffffffff9e62a9 <|
  consChunk 288 0x80000000000000007fd499cf800000000000000075269c837ffffffffffffffffff8b80e <|
  consChunk 288 0x80000000000000004665b5ba80000000000000005742b3c98000000000000000747cdde4 <|
  consChunk 288 0x80000000000000000516a87580000000000000002bbc3b1080000000000000003aa14677 <|
  consChunk 288 0x8000000000000000104da0be800000000000000019ae33948000000000000000226d282f <|
  consChunk 288 0x8000000000000000004ed29080000000000000000b7e810a8000000000000000061369a1 <|
  consChunk 288 0x8000000000000000038a3ae58000000000000000011c41448000000000000000089c50cc <|
  consChunk 288 0x8000000000000000042f41168000000000000000006bec81800000000000000003f1f961 <|
  consChunk 288 0x800000000000000000e810ba8000000000000000020de038800000000000000000ce2311 <|
  consChunk 288 0x80000000000000000193d3b28000000000000000008ff3b8800000000000000000fe9c3a <|
  0x8000000000000201efc9cdfe8000000000000061b9da19b68000000000000001a39263a5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1687` pass. -/
theorem node1687_first : firstCheck 1687 node1687 = true := by
  cega

/-- The fields `13` to `24` of the node `1687` pass. -/
theorem node1687_second : fieldsCheck 13 12 1687 node1687 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
