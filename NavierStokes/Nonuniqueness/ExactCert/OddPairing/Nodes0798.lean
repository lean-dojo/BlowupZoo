/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0786
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6384` to `6391` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6384` to `6391`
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

* `node6384` to `node6391`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6384_first`, `_second` to `node6391_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6384`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6384 : ℕ :=
  consChunk 288 0x7fffffffffffffff4f73910e7ffffffffffffffeb58291ad80000000000000002c225edc <|
  consChunk 288 0x7fffffffffffffffa0e5b8a880000000000000006601b58f80000000000000009473ba21 <|
  consChunk 288 0x8000000000000000394e29c37fffffffffffffffe2810e9b80000000000000003c6a064c <|
  consChunk 288 0x7ffffffffffffffff1ea296b8000000000000000226a72377fffffffffffffffd9f00d6f <|
  consChunk 288 0x80000000000000001703ce688000000000000000108551947fffffffffffffffeac6180d <|
  consChunk 288 0x800000000000000006b86a177fffffffffffffffeef63a4a7ffffffffffffffffd180817 <|
  consChunk 288 0x800000000000000003464cdd7ffffffffffffffff2a11cac80000000000000000c39f514 <|
  consChunk 288 0x80000000000000000a0d5391800000000000000001ce908680000000000000000c301eab <|
  consChunk 288 0x8000000000026d3e77dde45480000000000019f1e352d4897fffffffffffffffff9ad0c8 <|
  consChunk 288 0x80000000000037e29edbc45b8000000000007534b6d47e0b8000000000009e0376a2a9ee <|
  consChunk 288 0x80000000000004d4bf04dc8c8000000000001392b58e4cb38000000000002f28dcd5409d <|
  consChunk 288 0x800000000000061116dc00bb80000000000007dcddd19ae38000000000001111ae27cfea <|
  consChunk 288 0x800000000000017514759795800000000000026bd8019085800000000000011dc658fa3d <|
  consChunk 288 0x8000000000000193fef5a507800000000000000a5d31b10e80000000000002bc6f16acf5 <|
  consChunk 288 0x80000000000000ef4801a29c80000000000000c8b844718f800000000000003d1f1b9ccc <|
  consChunk 288 0x8000000000000004b886269b80000000000000cc3d02e000800000000000000e192982a9 <|
  consChunk 288 0x8000000000000000035a6c85800000000000000031300b74800000000000008769f0b70d <|
  0x80000000000039349415b5ae80000000000005d715bd7c88800000000000000028033339

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6384` pass. -/
theorem node6384_first : firstCheck 6384 node6384 = true := by
  cega

/-- The fields `13` to `24` of the node `6384` pass. -/
theorem node6384_second : fieldsCheck 13 12 6384 node6384 = true := by
  cega

/-- The stored value of the node `6385`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6385 : ℕ :=
  consChunk 288 0x7fffffffffffffff4c1cda087ffffffffffffffeaf58317d80000000000000002d271c32 <|
  consChunk 288 0x7fffffffffffffff9f1460aa800000000000000067f44caa80000000000000009742f113 <|
  consChunk 288 0x80000000000000003a6a08ac7fffffffffffffffe1ef7ed780000000000000003d94e6b2 <|
  consChunk 288 0x7ffffffffffffffff1a185f580000000000000002316793a7fffffffffffffffd930c272 <|
  consChunk 288 0x800000000000000017779a3a800000000000000010d313e27fffffffffffffffea5a1c83 <|
  consChunk 288 0x800000000000000006dd1db47fffffffffffffffeea20adb7ffffffffffffffffd0d7582 <|
  consChunk 288 0x80000000000000000353282f7ffffffffffffffff25d0e2a80000000000000000c73634b <|
  consChunk 288 0x80000000000000000a3e1b84800000000000000001d44a5980000000000000000c6c1e7a <|
  consChunk 288 0x80000000000278eb07e20a598000000000001a9259856a8c7fffffffffffffffff9b4389 <|
  consChunk 288 0x80000000000038fbff53aa9880000000000077783f8afecf800000000000a1127493b626 <|
  consChunk 288 0x80000000000004ed5253325480000000000013f786a63c5e800000000000301662fc2f0d <|
  consChunk 288 0x8000000000000630e052ed5b800000000000080672a4c57f8000000000001169a1d20a14 <|
  consChunk 288 0x800000000000017beaf682238000000000000278f73a1d948000000000000123e77a339d <|
  consChunk 288 0x800000000000019c174dd207800000000000000a780af07e80000000000002cae9286aa8 <|
  consChunk 288 0x80000000000000f4526ece4980000000000000cc63f87784800000000000003e966ab93e <|
  consChunk 288 0x8000000000000004c152820b80000000000000d04ff1e246800000000000000e45898c23 <|
  consChunk 288 0x8000000000000000036a720880000000000000002fd9863f800000000000008a08f98e34 <|
  0x8000000000003978621ca09480000000000005e4f668fa94800000000000000028031272

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6385` pass. -/
theorem node6385_first : firstCheck 6385 node6385 = true := by
  cega

/-- The fields `13` to `24` of the node `6385` pass. -/
theorem node6385_second : fieldsCheck 13 12 6385 node6385 = true := by
  cega

/-- The stored value of the node `6386`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6386 : ℕ :=
  consChunk 288 0x7fffffffffffffff48ab6b3e7ffffffffffffffea907227f80000000000000002e3ce051 <|
  consChunk 288 0x7fffffffffffffff9d314509800000000000000069f9bda880000000000000009a296fe9 <|
  consChunk 288 0x80000000000000003b9304ee7fffffffffffffffe158588b80000000000000003ecdab87 <|
  consChunk 288 0x7ffffffffffffffff153e7f3800000000000000023cb5c707fffffffffffffffd866db75 <|
  consChunk 288 0x800000000000000017f1b5f180000000000000001121e3317fffffffffffffffe9e7319d <|
  consChunk 288 0x80000000000000000705c22a7fffffffffffffffee4a12567ffffffffffffffffd04bf67 <|
  consChunk 288 0x8000000000000000035e6dfd7ffffffffffffffff214dba780000000000000000cad92d4 <|
  consChunk 288 0x80000000000000000a707542800000000000000001d84d3080000000000000000caab94a <|
  consChunk 288 0x80000000000284f58a6e60518000000000001b3deb47d2837fffffffffffffffff9d34a0 <|
  consChunk 288 0x8000000000003a252c91da3d80000000000079d6b2fe9abe800000000000a444bed33930 <|
  consChunk 288 0x8000000000000507467fee5a80000000000014639191afdd800000000000311186c53b0d <|
  consChunk 288 0x8000000000000653423106638000000000000833a3fb0b6c80000000000011c7e73be43f <|
  consChunk 288 0x8000000000000182d52e2c6280000000000002876dd7c66b800000000000012ab0aafbd3 <|
  consChunk 288 0x80000000000001a4bdbed91b800000000000000a84ebd93c80000000000002daa3f311fc <|
  consChunk 288 0x80000000000000f9d9f6338f80000000000000d019a733d880000000000000404ea1f64a <|
  consChunk 288 0x8000000000000004c1b701e780000000000000d4a7d149a3800000000000000e63ed6ac5 <|
  consChunk 288 0x8000000000000000037abb6180000000000000002d2d9244800000000000008cc6fd3c48 <|
  0x80000000000039bc384aad6080000000000005f2e8a90a6c800000000000000028032750

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6386` pass. -/
theorem node6386_first : firstCheck 6386 node6386 = true := by
  cega

/-- The fields `13` to `24` of the node `6386` pass. -/
theorem node6386_second : fieldsCheck 13 12 6386 node6386 = true := by
  cega

/-- The stored value of the node `6387`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6387 : ℕ :=
  consChunk 288 0x7fffffffffffffff4525ce1d7ffffffffffffffea295e30f80000000000000002f5d4fab <|
  consChunk 288 0x7fffffffffffffff9b419f8280000000000000006c0c85bb80000000000000009d21505e <|
  consChunk 288 0x80000000000000003cc4bdf17fffffffffffffffe0bd3d8b8000000000000000400facbe <|
  consChunk 288 0x7ffffffffffffffff10346ff80000000000000002485fc6c7fffffffffffffffd796374d <|
  consChunk 288 0x8000000000000000186fd9a080000000000000001171dea97fffffffffffffffe9700539 <|
  consChunk 288 0x800000000000000007309ae87fffffffffffffffedef8f727ffffffffffffffffcfcd624 <|
  consChunk 288 0x800000000000000003690e0e7ffffffffffffffff1ca159280000000000000000ce89d06 <|
  consChunk 288 0x80000000000000000aa3faef800000000000000001db8a4580000000000000000ceb185a <|
  consChunk 288 0x800000000002914769af2fb98000000000001bf007bea9837fffffffffffffffff9fdf0a <|
  consChunk 288 0x8000000000003b58878db0f28000000000007c474e0ecdf3800000000000a78f06e37ed9 <|
  consChunk 288 0x80000000000005221dd058e980000000000014d40cb3b7a8800000000000321564270341 <|
  consChunk 288 0x800000000000067732f26a608000000000000862fbe1dc56800000000000122a0c151b1a <|
  consChunk 288 0x8000000000000189d7f29be58000000000000296ad0cfc098000000000000131db04a7b3 <|
  consChunk 288 0x80000000000001adbc25cc9b800000000000000a8bd5b5d380000000000002eb1d889681 <|
  consChunk 288 0x80000000000000ffaacab55380000000000000d3dc4788aa80000000000000422b880192 <|
  consChunk 288 0x8000000000000004be93364b80000000000000d92ac8bff2800000000000000e7c6b52f1 <|
  consChunk 288 0x8000000000000000038b499280000000000000002a2767be800000000000008f99f64e01 <|
  0x8000000000003a00114e5e138000000000000600eb1cb664800000000000000028037a39

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6387` pass. -/
theorem node6387_first : firstCheck 6387 node6387 = true := by
  cega

/-- The fields `13` to `24` of the node `6387` pass. -/
theorem node6387_second : fieldsCheck 13 12 6387 node6387 = true := by
  cega

/-- The stored value of the node `6388`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6388 : ℕ :=
  consChunk 288 0x7fffffffffffffff419417cf7ffffffffffffffe9c0c87518000000000000000308098d2 <|
  consChunk 288 0x7fffffffffffffff994be48580000000000000006e25d5f18000000000000000a02345e7 <|
  consChunk 288 0x80000000000000003df9cccc7fffffffffffffffe0203258800000000000000041552aa6 <|
  consChunk 288 0x7ffffffffffffffff0b20f6d800000000000000025427e7a7fffffffffffffffd6c39ca3 <|
  consChunk 288 0x800000000000000018ef34c2800000000000000011c32c1c7fffffffffffffffe8f7e594 <|
  consChunk 288 0x8000000000000000075b83de7fffffffffffffffed940b937ffffffffffffffffcf46b7c <|
  consChunk 288 0x800000000000000003742fa67ffffffffffffffff17ea9d880000000000000000d24a0c0 <|
  consChunk 288 0x80000000000000000ad82eee800000000000000001df2a8e80000000000000000d2c3267 <|
  consChunk 288 0x8000000000029dc460a85c958000000000001ca32a6769987fffffffffffffffffa24fc9 <|
  consChunk 288 0x8000000000003c8f05b07edb8000000000007ebf1ac60819800000000000aae32c037e8d <|
  consChunk 288 0x800000000000053d3b1c0f1a8000000000001545766e9e7b800000000000331bdacd9d21 <|
  consChunk 288 0x800000000000069b6400ffa68000000000000892a255333f800000000000128cfd3c383c <|
  consChunk 288 0x8000000000000190f92896dc80000000000002a5ffb0fa9e80000000000001390cb3f4cf <|
  consChunk 288 0x80000000000001b6ce7f6400800000000000000a961102de80000000000002fbb20cebb0 <|
  consChunk 288 0x8000000000000105836d531d80000000000000d7af739bd380000000000000440868718b <|
  consChunk 288 0x8000000000000004bd6fdc5f80000000000000ddb85b4334800000000000000e98828a0b <|
  consChunk 288 0x8000000000000000039c1d9f800000000000000027aa6f29800000000000009275614248 <|
  0x8000000000003a43f57141dc800000000000060effd9916d80000000000000002803fd08

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6388` pass. -/
theorem node6388_first : firstCheck 6388 node6388 = true := by
  cega

/-- The fields `13` to `24` of the node `6388` pass. -/
theorem node6388_second : fieldsCheck 13 12 6388 node6388 = true := by
  cega

/-- The stored value of the node `6389`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6389 : ℕ :=
  consChunk 288 0x7fffffffffffffff3dfe1d037ffffffffffffffe9572e3dd8000000000000000319f2b57 <|
  consChunk 288 0x7fffffffffffffff975656748000000000000000703f13ff8000000000000000a3283c9e <|
  consChunk 288 0x80000000000000003f2cf41e7fffffffffffffffdf832c0a800000000000000042989130 <|
  consChunk 288 0x7ffffffffffffffff0629ab2800000000000000025fd250b7fffffffffffffffd5f3ae20 <|
  consChunk 288 0x8000000000000000196d0c2380000000000000001215f0d87fffffffffffffffe882083e <|
  consChunk 288 0x8000000000000000078468ec7fffffffffffffffed39044f7ffffffffffffffffcea3afc <|
  consChunk 288 0x80000000000000000380f1a07ffffffffffffffff13477cb80000000000000000d61bc70 <|
  consChunk 288 0x80000000000000000b0c97c9800000000000000001e44e5e80000000000000000d6d0609 <|
  consChunk 288 0x800000000002aa50aba474f48000000000001d51fbe0e5bd7fffffffffffffffffa39aa4 <|
  consChunk 288 0x8000000000003dc1afb9f6128000000000008133494fa24e800000000000ae33410c8171 <|
  consChunk 288 0x8000000000000558036b0e9f80000000000015b45274af7e800000000000341edbec3437 <|
  consChunk 288 0x80000000000006be88683cef80000000000008c0c067d61d80000000000012edad530317 <|
  consChunk 288 0x80000000000001983e80e0b980000000000002b4b0231bf2800000000000013febb0c1d9 <|
  consChunk 288 0x80000000000001bfb12b2b4a800000000000000aac10f131800000000000030bbe3d27d8 <|
  consChunk 288 0x800000000000010b225f1edf80000000000000db9693d0de8000000000000045bf9403e8 <|
  consChunk 288 0x8000000000000004c338d28b80000000000000e230200f9b800000000000000ec0fbf1d4 <|
  consChunk 288 0x800000000000000003ad38948000000000000000264456eb80000000000000954cc79473 <|
  0x8000000000003a8802bc452f800000000000061d2d66ea68800000000000000028048485

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6389` pass. -/
theorem node6389_first : firstCheck 6389 node6389 = true := by
  cega

/-- The fields `13` to `24` of the node `6389` pass. -/
theorem node6389_second : fieldsCheck 13 12 6389 node6389 = true := by
  cega

/-- The stored value of the node `6390`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6390 : ℕ :=
  consChunk 288 0x7fffffffffffffff3a69ab477ffffffffffffffe8ecebd8b800000000000000032b3687c <|
  consChunk 288 0x7fffffffffffffff95659d258000000000000000725356918000000000000000a62af374 <|
  consChunk 288 0x8000000000000000405a4c6d7fffffffffffffffdee79f8d800000000000000043d5b794 <|
  consChunk 288 0x7ffffffffffffffff016a96c800000000000000026b325ab7fffffffffffffffd529e18a <|
  consChunk 288 0x800000000000000019e755fd8000000000000000126a4a717fffffffffffffffe810d313 <|
  consChunk 288 0x800000000000000007a9bbf97fffffffffffffffecdf95f57ffffffffffffffffcdd5193 <|
  consChunk 288 0x800000000000000003902b307ffffffffffffffff0ece53a80000000000000000da00821 <|
  consChunk 288 0x80000000000000000b40dbbb800000000000000001ebcdbc80000000000000000dacd361 <|
  consChunk 288 0x800000000002b6d7555ffca78000000000001df887ca6c1e7fffffffffffffffffa30e5b <|
  consChunk 288 0x8000000000003eeb339c5559800000000000839b9f59eff8800000000000b174aef27c57 <|
  consChunk 288 0x800000000000057201007c84800000000000161df3ca9c298000000000003519c829d09a <|
  consChunk 288 0x80000000000006dfa0adf85080000000000008ebeb9e30f78000000000001349c5e807fd <|
  consChunk 288 0x800000000000019fac47221980000000000002c231fe9acc8000000000000146327888b1 <|
  consChunk 288 0x80000000000001c8302d21f8800000000000000ad3dadaf6800000000000031ac4b2a33f <|
  consChunk 288 0x80000000000001105521a33980000000000000df9420ebc98000000000000047335fa520 <|
  consChunk 288 0x8000000000000004d35dd49480000000000000e67906ea8c800000000000000efc308bdd <|
  consChunk 288 0x800000000000000003be9b8280000000000000002632d01180000000000000981680c7c7 <|
  0x8000000000003acc9dc80e9f800000000000062b8b48510f800000000000000028047928

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6390` pass. -/
theorem node6390_first : firstCheck 6390 node6390 = true := by
  cega

/-- The fields `13` to `24` of the node `6390` pass. -/
theorem node6390_second : fieldsCheck 13 12 6390 node6390 = true := by
  cega

/-- The stored value of the node `6391`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6391 : ℕ :=
  consChunk 288 0x7fffffffffffffff36d92c7a7ffffffffffffffe882264e1800000000000000033baee16 <|
  consChunk 288 0x7fffffffffffffff937bb1458000000000000000746089268000000000000000a929370e <|
  consChunk 288 0x800000000000000041802a997fffffffffffffffde4e2b058000000000000000450ad5bf <|
  consChunk 288 0x7fffffffffffffffefcefcae800000000000000027634d587fffffffffffffffd467b466 <|
  consChunk 288 0x80000000000000001a5d31e2800000000000000012c049257fffffffffffffffe7a54fa2 <|
  consChunk 288 0x800000000000000007cacfab7fffffffffffffffec8839f47ffffffffffffffffccd4485 <|
  consChunk 288 0x800000000000000003a23b527ffffffffffffffff0a88c6680000000000000000ddf90d7 <|
  consChunk 288 0x80000000000000000b74d5b8800000000000000001f6077d80000000000000000deb486c <|
  consChunk 288 0x800000000002c34f39a1fb868000000000001e95407ec2ca7fffffffffffffffffa05cd6 <|
  consChunk 288 0x80000000000040092d2c7f0680000000000085f470c6b9bb800000000000b4a2bf1ef38c <|
  consChunk 288 0x800000000000058affb4edc4800000000000168123f455d3800000000000360a8cfc59b6 <|
  consChunk 288 0x80000000000006fe3987d7f380000000000009137f80f97a80000000000013a039515702 <|
  consChunk 288 0x80000000000001a7448b204b80000000000002ce4541436c800000000000014bc1992029 <|
  consChunk 288 0x80000000000001d033e37233800000000000000b1012ebc880000000000003288cd57a9a <|
  consChunk 288 0x800000000000011504d42db980000000000000e3a92f0cea8000000000000048561c0ef6 <|
  consChunk 288 0x8000000000000004ef5deee480000000000000ea8781c8b5800000000000000f4cea2691 <|
  consChunk 288 0x800000000000000003d0477f8000000000000000278d22c1800000000000009ace150bf1 <|
  0x8000000000003b119a598df6800000000000063a0f5b37d8800000000000000028042101

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6391` pass. -/
theorem node6391_first : firstCheck 6391 node6391 = true := by
  cega

/-- The fields `13` to `24` of the node `6391` pass. -/
theorem node6391_second : fieldsCheck 13 12 6391 node6391 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
