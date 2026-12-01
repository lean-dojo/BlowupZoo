/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0364
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3008` to `3015` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3008` to `3015`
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

* `node3008` to `node3015`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3008_first`, `_second` to `node3015_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3008`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3008 : ℕ :=
  consChunk 288 0x8000000000007145624fbfa2800000000000acf71580cf057fffffffffff9509726fb159 <|
  consChunk 288 0x80000000000034ba85de44be7fffffffffffc08048f4bce57fffffffffffb8f22c982b99 <|
  consChunk 288 0x7fffffffffffd9da1bef0fad8000000000001071d1a3f2b27fffffffffffe19aabeecdb3 <|
  consChunk 288 0x80000000000005b7d261627f7fffffffffffe271ceef351b8000000000000d049e85d60f <|
  consChunk 288 0x7fffffffffffe9b1ddd3aac47ffffffffffff820a6c0ce2080000000000003028efc9ade <|
  consChunk 288 0x800000000000043db190f055800000000000077dd119565180000000000000deb5980e40 <|
  consChunk 288 0x7ffffffffffffc21ab0681f78000000000000f26398c56d47ffffffffffffc7a500b7bee <|
  consChunk 288 0x7ffffffffffff810c621090d7ffffffffffffc514ccb890c7ffffffffffffc983adb5ac4 <|
  consChunk 288 0x80000001535033a9c1859c4f800000008f5ecb061a712a157ffffffffffffb817fd9bc00 <|
  consChunk 288 0x80000000305ff45d289693048000000031695b09f047c491800000007f4cfdbe98e1c6f4 <|
  consChunk 288 0x8000000001c172c309718b46800000001076ccb915fed40380000000152b964f564c101b <|
  consChunk 288 0x80000000046e5ff9de2882538000000005737883f6ec21598000000009301faf912e02f6 <|
  consChunk 288 0x8000000000a8cd14f0e7253e80000000023172abdbea53098000000000281a28fed1403f <|
  consChunk 288 0x8000000000e518650ed0f880800000000033e035dac4f8d08000000001ea0dd71d78278e <|
  consChunk 288 0x8000000000e6350bcc36bb98800000000040df731fa428cc80000000003e98e11d0e9347 <|
  consChunk 288 0x80000000000f9f8a44460e6c80000000006b861a30a8f857800000000051aa654b2353ff <|
  consChunk 288 0x8000000000001052b6a8d20580000000000e6e7a6c4ad53d80000000005f954f2347b343 <|
  0x80000000000836863bd08fe5800000000008f402234bcb34800000000000000341b6edfb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3008` pass. -/
theorem node3008_first : firstCheck 3008 node3008 = true := by
  cega

/-- The fields `13` to `24` of the node `3008` pass. -/
theorem node3008_second : fieldsCheck 13 12 3008 node3008 = true := by
  cega

/-- The stored value of the node `3009`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3009 : ℕ :=
  consChunk 288 0x800000000000736f4f0b0fdf800000000000b0e82e44cbdf7fffffffffff94671cd9c7b2 <|
  consChunk 288 0x8000000000003683bf8d2d637fffffffffffbfb51f26822b7fffffffffffb6c87e85f890 <|
  consChunk 288 0x7fffffffffffd8a709aa01dd800000000000114b1eee9d767fffffffffffe193adbabfe1 <|
  consChunk 288 0x8000000000000684965126937fffffffffffe1bfd0d0b51a8000000000000cffacfde822 <|
  consChunk 288 0x7fffffffffffe90eb0f132d57ffffffffffff7d1656e3e21800000000000028b424f9ad3 <|
  consChunk 288 0x80000000000004abf114a1b380000000000007c7a705ba608000000000000075f3f0ee00 <|
  consChunk 288 0x7ffffffffffffc6e123a8e088000000000000f799b3a2ffc7ffffffffffffc4f917c9d15 <|
  consChunk 288 0x7ffffffffffff7fbb4104d897ffffffffffffbce438f74c47ffffffffffffc70a1200671 <|
  consChunk 288 0x80000001642757da2a98786b8000000096de175afb97687b7ffffffffffffb138eba13da <|
  consChunk 288 0x8000000032aa9d3916fc38fa8000000033b5655863add70680000000850f9232a17a6738 <|
  consChunk 288 0x8000000001d9ef96480b96fa80000000113a69ed7dbb24fa800000001628184f31d81619 <|
  consChunk 288 0x8000000004a136117ee037e68000000005b4b4f7d609eebc80000000099e278c414a81c4 <|
  consChunk 288 0x8000000000b11d441135d8dd800000000249d32865c7113280000000002a08bde1941eb9 <|
  consChunk 288 0x8000000000f006045400b5ee8000000000356fb1558e6561800000000201a6642a3b23e5 <|
  consChunk 288 0x8000000000f1052d2642c4cd800000000043e3e6675917ed800000000041149fa523be21 <|
  consChunk 288 0x8000000000101f95ad4d3ab68000000000703491e9254afb800000000053f31f2e74497d <|
  consChunk 288 0x8000000000001103edc7c92b80000000000efd75e484e6ca800000000063edf8f0062edb <|
  0x8000000000086cb91b055df3800000000009320d3bb3decb80000000000000035812e52b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3009` pass. -/
theorem node3009_first : firstCheck 3009 node3009 = true := by
  cega

/-- The fields `13` to `24` of the node `3009` pass. -/
theorem node3009_second : fieldsCheck 13 12 3009 node3009 = true := by
  cega

/-- The stored value of the node `3010`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3010 : ℕ :=
  consChunk 288 0x800000000000753190b5df16800000000000b430a07abb7a7fffffffffff9466b1cb669a <|
  consChunk 288 0x8000000000003833c9d46eeb7fffffffffffbf365081ecff7fffffffffffb4ce75b6b803 <|
  consChunk 288 0x7fffffffffffd78688f5491f8000000000001223f6ce1cb37fffffffffffe1bf64622bb8 <|
  consChunk 288 0x800000000000075fa2b4238a7fffffffffffe1210c37de2c8000000000000ce06212572b <|
  consChunk 288 0x7fffffffffffe87649a5eecf7ffffffffffff785a22bd59280000000000001fc5339c3f8 <|
  consChunk 288 0x8000000000000523dc0b57d9800000000000080d14c2922f7fffffffffffffff33631105 <|
  consChunk 288 0x7ffffffffffffcc8d9aace3e8000000000000fc25261de1d7ffffffffffffc263d2a08f3 <|
  consChunk 288 0x7ffffffffffff7ef65a799b67ffffffffffffb40722db0677ffffffffffffc4b37c2a640 <|
  consChunk 288 0x8000000176051076b9146183800000009ee4e2097be8f9477ffffffffffffa9daa1ebcda <|
  consChunk 288 0x800000003516c1b7aa25252c800000003621a08c63d5ceab800000008b1d9ba51c51cefa <|
  consChunk 288 0x8000000001f3fdad1c0e6a8280000000120986958bbda24e800000001731ae370638c2e5 <|
  consChunk 288 0x8000000004d6599425ed85178000000005f9e97e2f7df2ff800000000a11b2a135874d2c <|
  consChunk 288 0x8000000000b9ea88317661b6800000000263c09309f6e5dc80000000002c42cedcb551eb <|
  consChunk 288 0x8000000000fb9c565b2d411c8000000000372131f95dc50c80000000021a4e0511a0dfc7 <|
  consChunk 288 0x8000000000fc49299c74b2b3800000000047182777397d45800000000043bd0efe0b1be0 <|
  consChunk 288 0x800000000010b7c2c8803ce28000000000752ce6a0c01f1e80000000005657dccd0b5b6a <|
  consChunk 288 0x80000000000011bbd4701df080000000000fa092eb7af4b08000000000687a4aa27cc9fb <|
  0x800000000008a325f53867d0800000000009712b3130d84380000000000000036f1685cd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3010` pass. -/
theorem node3010_first : firstCheck 3010 node3010 = true := by
  cega

/-- The fields `13` to `24` of the node `3010` pass. -/
theorem node3010_second : fieldsCheck 13 12 3010 node3010 = true := by
  cega

/-- The stored value of the node `3011`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3011 : ℕ :=
  consChunk 288 0x800000000000767578cebfd6800000000000b6a91f1595a07fffffffffff952656fd29d7 <|
  consChunk 288 0x80000000000039c229e56e337fffffffffffbf12f5c0f23f7fffffffffffb31189d0d236 <|
  consChunk 288 0x7fffffffffffd67e73529fae80000000000012fa34a30ab87fffffffffffe226c7510d09 <|
  consChunk 288 0x80000000000008494c1ed15a7fffffffffffe09a19a908a28000000000000ca1f96f549d <|
  consChunk 288 0x7fffffffffffe7ebb3658ab07ffffffffffff73ec832b824800000000000015295aca44d <|
  consChunk 288 0x80000000000005a6422b0adb800000000000084c7e3327d57fffffffffffff792038fe2b <|
  consChunk 288 0x7ffffffffffffd338b10a0ae8000000000000ffe10146a5e7ffffffffffffbff16085b9f <|
  consChunk 288 0x7ffffffffffff7ed62e74d617ffffffffffffaa74b8920347ffffffffffffc28f0d86a20 <|
  consChunk 288 0x8000000188ff613a450c332180000000a7810b056fb06aa27ffffffffffffa1f6dff359f <|
  consChunk 288 0x8000000037a72ed93c34849f8000000038b04d177882d09380000000917c722b9cc3e607 <|
  consChunk 288 0x80000000020fb715dd1ab8b18000000012e52cb64fb0444280000000184920c6934b8ccc <|
  consChunk 288 0x80000000050dee64fa74c555800000000643708eaffae090800000000a8b12c2316a38fd <|
  consChunk 288 0x8000000000c33d6ddd1ff23d80000000027f644b9d6481b480000000002ed05d126fa163 <|
  consChunk 288 0x800000000107e7d2cc5e68b7800000000038fae1eafd30c5800000000234122c9d9fd6ee <|
  consChunk 288 0x80000000010807c8c8a68b5a80000000004a7fba399da8d280000000004696dc92a60df2 <|
  consChunk 288 0x8000000000116ba3d406d59480000000007a74f7946acbb3800000000058de8a1f7b81cc <|
  consChunk 288 0x800000000000127a746a1ecd8000000000105a33416507f280000000006d3e94bcc238ed <|
  0x800000000008d997a0921055800000000009b14011777379800000000000000386c3e597

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3011` pass. -/
theorem node3011_first : firstCheck 3011 node3011 = true := by
  cega

/-- The fields `13` to `24` of the node `3011` pass. -/
theorem node3011_second : fieldsCheck 13 12 3011 node3011 = true := by
  cega

/-- The stored value of the node `3012`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3012 : ℕ :=
  consChunk 288 0x8000000000007721334be02c800000000000b824c728ace27fffffffffff96c8174bd9cc <|
  consChunk 288 0x8000000000003b2512f783167fffffffffffbf5c2b8c7f347fffffffffffb1a138e6f7fc <|
  consChunk 288 0x7fffffffffffd59585604bdf80000000000013cb4d1b87af7fffffffffffe2d3f316e20d <|
  consChunk 288 0x8000000000000941c9c39b057fffffffffffe03031ee109d8000000000000c3f0dc5a39b <|
  consChunk 288 0x7fffffffffffe772671bd1307ffffffffffff6fe7f9cba22800000000000008a82ec08fc <|
  consChunk 288 0x80000000000006340303d4de80000000000008840238e2807ffffffffffffee2503828bb <|
  consChunk 288 0x7ffffffffffffdafcd1c989d800000000000102a3b376a5e7ffffffffffffbdb0302aa0c <|
  consChunk 288 0x7ffffffffffff7f76133b5cd7ffffffffffffa024813c3f77ffffffffffffc0aeab456c4 <|
  consChunk 288 0x800000019d2f82596c6d22d480000000b0c2955dcb0258707ffffffffffff998784d6f12 <|
  consChunk 288 0x800000003a5f210ed7697e3e800000003b63fb0786af2f7b80000000983243a74fa21857 <|
  consChunk 288 0x80000000022d3835b1ae45fa8000000013ce8ffb3403901a80000000196f52d79855907d <|
  consChunk 288 0x8000000005481f1322a6e2d4800000000691b1b443b3cf14800000000b0aa52b4256412e <|
  consChunk 288 0x8000000000cd1f8329f4d39f80000000029cedec2cbdaac8800000000031b9acdf9e2152 <|
  consChunk 288 0x800000000114f66b4af9944a80000000003b03e75b196f2580000000024f02b50eb5a440 <|
  consChunk 288 0x8000000001144956b53cf82580000000004e1e8544cd786d800000000049a7440356608d <|
  consChunk 288 0x8000000000123f074d7aaae18000000000801350ffb0718280000000005b8e40f99f806d <|
  consChunk 288 0x800000000000133fd02f4e358000000000112cdab2659059800000000072400b12b03f1d <|
  0x8000000000090fd14c15dc64800000000009f22a62ba5d2e80000000000000039f1cc06f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3012` pass. -/
theorem node3012_first : firstCheck 3012 node3012 = true := by
  cega

/-- The fields `13` to `24` of the node `3012` pass. -/
theorem node3012_second : fieldsCheck 13 12 3012 node3012 = true := by
  cega

/-- The stored value of the node `3013`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3013 : ℕ :=
  consChunk 288 0x80000000000077177631a09d800000000000b87091693c1a7fffffffffff99723b8f0186 <|
  consChunk 288 0x8000000000003c514181d3607fffffffffffc02543dd56ec7fffffffffffb08f3e525baa <|
  consChunk 288 0x7fffffffffffd4d376e3f21f800000000000149441a4901e7fffffffffffe3d24479e674 <|
  consChunk 288 0x8000000000000a492e66e7fd7fffffffffffdfe93d1eb81b8000000000000bb1890a243d <|
  consChunk 288 0x7fffffffffffe70e5590e8e17ffffffffffff6c6b477145c7fffffffffffffa032090fb2 <|
  consChunk 288 0x80000000000006ce0eeb4cdf80000000000008b17285f3597ffffffffffffe3942c8c068 <|
  consChunk 288 0x7ffffffffffffe3f63aaad468000000000001043ea6f5e497ffffffffffffbbb138eb14f <|
  consChunk 288 0x7ffffffffffff80f46bdb85e7ffffffffffff950e888a58e7ffffffffffffbf2759c524c <|
  consChunk 288 0x80000001b2b2904a270f598080000000babc0f83d40e12ab7ffffffffffff9086a5dec30 <|
  consChunk 288 0x800000003d425cf49238de6d800000003e3f9e14e436c0cd800000009f4649214aae67d3 <|
  consChunk 288 0x80000000024ca055a4d2011f8000000014c716938f8fef7c800000001aa548f684af9b4d <|
  consChunk 288 0x8000000005851ed13c01c9be8000000006e5244e7ace1c19800000000b90d5fd57e3182f <|
  consChunk 288 0x8000000000d79b93d1c6e2c88000000002bc94733e18fe7b800000000035073394b00c6a <|
  consChunk 288 0x800000000122d7e3ea560d5680000000003d4481413c575c80000000026b32afe190687c <|
  consChunk 288 0x800000000121181641a0b0cf800000000051f8e684eaa7ea80000000004cf4251c6d32b0 <|
  consChunk 288 0x80000000001335efea07215d8000000000860f5150ed580980000000005e6f71ddf697ca <|
  consChunk 288 0x800000000000140be25c90e68000000000121b2b135840b080000000007784fa1d7ebc5a <|
  0x800000000009458e964b901a80000000000a33c2a58579f48000000000000003b8224f0a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3013` pass. -/
theorem node3013_first : firstCheck 3013 node3013 = true := by
  cega

/-- The fields `13` to `24` of the node `3013` pass. -/
theorem node3013_second : fieldsCheck 13 12 3013 node3013 = true := by
  cega

/-- The stored value of the node `3014`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3014 : ℕ :=
  consChunk 288 0x80000000000076372e094310800000000000b752bf5b61a57fffffffffff9d4fa4a869ea <|
  consChunk 288 0x8000000000003d39d4a15f397fffffffffffc183f8ed595d7fffffffffffafefcbe465e1 <|
  consChunk 288 0x7fffffffffffd44113fd9981800000000000155192f889c47fffffffffffe52e743eb0d4 <|
  consChunk 288 0x8000000000000b5f606311f47fffffffffffdfcbe220322a8000000000000af2941e12b0 <|
  consChunk 288 0x7fffffffffffe6c3f21cabb37ffffffffffff6999e36375a7ffffffffffffe8f50405ac2 <|
  consChunk 288 0x800000000000077567ee193380000000000008d24ae58c4b7ffffffffffffd7c61869482 <|
  consChunk 288 0x7ffffffffffffee42f893b698000000000001047de09da917ffffffffffffba0848b37df <|
  consChunk 288 0x7ffffffffffff8372dd6cf737ffffffffffff892b8fbb3027ffffffffffffbe119f35ff9 <|
  consChunk 288 0x80000001c9aa618622b90b8880000000c5830e75933f28e47ffffffffffff86eea7ea8dc <|
  consChunk 288 0x8000000040554d3ce2360127800000004146a6a11895957e80000000a6c1085035619df0 <|
  consChunk 288 0x80000000026e125946e4d39b8000000015d063db214b1cc4800000001bec3300cf03746c <|
  consChunk 288 0x8000000005c52be1d76d9f2180000000073e52e6d3fd949c800000000c1e24a35e7f8cea <|
  consChunk 288 0x8000000000e2bdf503e559428000000002de97a33a2ac30d800000000038c181b7e4705f <|
  consChunk 288 0x8000000001319e4211e293f080000000003fc62569041a63800000000288b96a30792f13 <|
  consChunk 288 0x80000000012e80cd3b472aef80000000005613cd6851fcbb800000000050841d01ea3320 <|
  consChunk 288 0x800000000014548978e0e67580000000008c7157b574a7678000000000618c0f8ab0c341 <|
  consChunk 288 0x80000000000014de9d38ee2f80000000001327defbcf554880000000007d1506a266017a <|
  0x8000000000097a82d04d153d80000000000a75da9f296af08000000000000003d1d5605f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3014` pass. -/
theorem node3014_first : firstCheck 3014 node3014 = true := by
  cega

/-- The fields `13` to `24` of the node `3014` pass. -/
theorem node3014_second : fieldsCheck 13 12 3014 node3014 = true := by
  cega

/-- The stored value of the node `3015`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3015 : ℕ :=
  consChunk 288 0x800000000000745b2857b096800000000000b48a4664e5b07fffffffffffa290251b4862 <|
  consChunk 288 0x8000000000003dd026292ae37fffffffffffc390a0ede6707fffffffffffafd9c4a756b2 <|
  consChunk 288 0x7fffffffffffd3e8572af8d380000000000015ff32e96ed67fffffffffffe6f6b3254030 <|
  consChunk 288 0x8000000000000c8410bc15d47fffffffffffdfdf9655e26780000000000009fa86266b6c <|
  consChunk 288 0x7fffffffffffe6983d76a5be7ffffffffffff679c77932757ffffffffffffd53196806c1 <|
  consChunk 288 0x800000000000082b22bd558a80000000000008e3a80f009c7ffffffffffffcaa0148fc14 <|
  consChunk 288 0x7fffffffffffffa02dc20b0880000000000010327a0e8f767ffffffffffffb8cc55f8c96 <|
  consChunk 288 0x7ffffffffffff871681a21337ffffffffffff7c754451aa87ffffffffffffbd89ecd81d0 <|
  consChunk 288 0x80000001e23e883135ca2d3c80000000d130be49ed6afbd27ffffffffffff7cba5ba706f <|
  consChunk 288 0x80000000439d2682ca9a5aa280000000447d206473e53c4580000000aeaca32d58720621 <|
  consChunk 288 0x800000000291b5a738cc87938000000016ec64ff5279e0ce800000001d457817cd1cf7b3 <|
  consChunk 288 0x8000000006089288321879f780000000079ddf2702dda0ed800000000cb3294117f1e25a <|
  consChunk 288 0x8000000000ee94e47cd0a20f8000000003034198fbbbe91280000000003cf128e3bf348a <|
  consChunk 288 0x8000000001415e554b0f6006800000000042939f6b4aa5948000000002a7b3ace0bbf007 <|
  consChunk 288 0x80000000013c936ce531a79c80000000005a74dbef81637c8000000000545ea1d8cd31e9 <|
  consChunk 288 0x8000000000159f1a6813475380000000009342fd7c861ba0800000000064efbcd76be10c <|
  consChunk 288 0x80000000000015b7ea56cfc480000000001455c32e85e3a7800000000082f978b3cf599c <|
  0x800000000009b1bcb776dfa880000000000ab83cdc1b09b98000000000000003ec363101

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3015` pass. -/
theorem node3015_first : firstCheck 3015 node3015 = true := by
  cega

/-- The fields `13` to `24` of the node `3015` pass. -/
theorem node3015_second : fieldsCheck 13 12 3015 node3015 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
