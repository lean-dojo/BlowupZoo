/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0618
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5040` to `5047` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5040` to `5047`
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

* `node5040` to `node5047`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5040_first`, `_second` to `node5047_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5040`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5040 : ℕ :=
  consChunk 288 0x800000000000112b504479688000000000004a5f7275c5b97fffffffffffb8b4b85dc915 <|
  consChunk 288 0x800000000000091c6819e3827fffffffffffed9bffde33d07fffffffffffed34f82b02e9 <|
  consChunk 288 0x7ffffffffffffabc8054266780000000000004389ffa5bb07ffffffffffff45d9b341bdb <|
  consChunk 288 0x800000000000024344f16bc17ffffffffffffdb4c481556480000000000007d6a644df6d <|
  consChunk 288 0x7ffffffffffffe8a15cbd2857ffffffffffffd9d1bca836080000000000004d8e712ab59 <|
  consChunk 288 0x7ffffffffffffe306314772a800000000000030b44b743868000000000000094a3840a0f <|
  consChunk 288 0x7fffffffffffff7d2ad3df2c800000000000011c6bcfcda37ffffffffffffe60dcd0f267 <|
  consChunk 288 0x7ffffffffffffed2956f6dcf7ffffffffffffff65a40857b7ffffffffffffded305dd63c <|
  consChunk 288 0x80000000009b5d48a559cddb8000000006345dce281b599c800000000000001767cc83df <|
  consChunk 288 0x8000000000bf754745fe23258000000000112cc6188627cc8000000001ad175250bad8fe <|
  consChunk 288 0x80000000000fde42382c48bf8000000000726d1b0324eb378000000000098c95661edc38 <|
  consChunk 288 0x8000000000023adc75c592168000000000285a109aebcae8800000000002dbbcdbcd550f <|
  consChunk 288 0x8000000000010b24ad29653b800000000023f81e0396071180000000000a74e8d9c454ff <|
  consChunk 288 0x8000000000023ea999ee9fe2800000000006735add9e735e8000000000037cd1d1ccf019 <|
  consChunk 288 0x800000000001265c0a80a64b800000000000cf0b5cfe4c9a80000000000c439979413fde <|
  consChunk 288 0x8000000000064eaece69c1eb800000000001f19da550ca34800000000003892b8486db64 <|
  consChunk 288 0x80000000000008652ce0ae63800000000005bd5380a16d1b8000000000002bd7b8bfb933 <|
  0x800000000000c5a052132a9e800000000001e7cc36a0c2fb80000000000000022ca8a116

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5040` pass. -/
theorem node5040_first : firstCheck 5040 node5040 = true := by
  cega

/-- The fields `13` to `24` of the node `5040` pass. -/
theorem node5040_second : fieldsCheck 13 12 5040 node5040 = true := by
  cega

/-- The stored value of the node `5041`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5041 : ℕ :=
  consChunk 288 0x80000000000010a3e0c3b78d80000000000047abc271809c7fffffffffffbb2860a61194 <|
  consChunk 288 0x80000000000008ce19594d647fffffffffffee3d1d17ad0d7fffffffffffeddc01f4380c <|
  consChunk 288 0x7ffffffffffffae9da2a943f800000000000040fc49161667ffffffffffff4c2b5c8db5a <|
  consChunk 288 0x80000000000002306ef34aaf7ffffffffffffdcb1ab8e2a080000000000007931d0ae14f <|
  consChunk 288 0x7ffffffffffffe9ba8b798f57ffffffffffffdb185123f5b80000000000004b1b7dc87f7 <|
  consChunk 288 0x7ffffffffffffe3c93caee2c80000000000002f3a90c7eb4800000000000008f4ccd1b24 <|
  consChunk 288 0x7fffffffffffff83b1fccbc7800000000000010cff24a0a67ffffffffffffe6e4dd084c4 <|
  consChunk 288 0x7ffffffffffffee1862cc0f67ffffffffffffff76db90b2a7ffffffffffffdfa9ff5dae8 <|
  consChunk 288 0x80000000008302a2947863c08000000006298f720609b967800000000000001a3c8759f0 <|
  consChunk 288 0x8000000000a7150e3f3f5b9980000000000fddc7ca445fd38000000001758b8c469ca17a <|
  consChunk 288 0x80000000000f9588348de8898000000000664f5e7fc634618000000000096786229415f6 <|
  consChunk 288 0x800000000002766515b5fd0a800000000024776e8238508a800000000002d71ea1da633c <|
  consChunk 288 0x800000000000ed9e16cc3e4d8000000000211affbef9c6ad800000000009c9c5a6340c0f <|
  consChunk 288 0x8000000000020dbd299b6cdc800000000005e2f58ce631fc800000000003bf761d23c795 <|
  consChunk 288 0x80000000000149ccf9c78737800000000000babf6c106da880000000000b97f2997b28d7 <|
  consChunk 288 0x800000000005e3a151d8a615800000000001db208eb75bc6800000000003284c78d8d67c <|
  consChunk 288 0x800000000000080feff239a680000000000578ea9efe85cd80000000000024da9bdda798 <|
  0x800000000000c824d190c294800000000001e003bcb0236080000000000000021f63e1f0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5041` pass. -/
theorem node5041_first : firstCheck 5041 node5041 = true := by
  cega

/-- The fields `13` to `24` of the node `5041` pass. -/
theorem node5041_second : fieldsCheck 13 12 5041 node5041 = true := by
  cega

/-- The stored value of the node `5042`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5042 : ℕ :=
  consChunk 288 0x800000000000101cf1861d2e800000000000450c4c6748127fffffffffffbd88c53f644b <|
  consChunk 288 0x8000000000000880ce0937767fffffffffffeedaa2be5e627fffffffffffee7f7f677207 <|
  consChunk 288 0x7ffffffffffffb16bc14695b80000000000003e801d6aaf27ffffffffffff5256c5fdc54 <|
  consChunk 288 0x800000000000021e156a8c277ffffffffffffde14f7dfce7800000000000075145434948 <|
  consChunk 288 0x7ffffffffffffeace7e490087ffffffffffffdc580bace09800000000000048b65c27182 <|
  consChunk 288 0x7ffffffffffffe489b95cb5f80000000000002dc791ba77b800000000000008a091baa6b <|
  consChunk 288 0x7fffffffffffff8a13314b1e80000000000000fe0d1ad4187ffffffffffffe7b7a575143 <|
  consChunk 288 0x7ffffffffffffeeff23b2a177ffffffffffffff8617d4be97ffffffffffffe07fbd8177c <|
  consChunk 288 0x800000000071d475cac004d980000000062385d04cf61646800000000000001cbf5bcd2f <|
  consChunk 288 0x800000000092d399a4e6569e80000000000f01e84186be7880000000014780a71e571783 <|
  consChunk 288 0x80000000000f3f7f4ceebb9c80000000005c046b7e0fb169800000000009545809977b81 <|
  consChunk 288 0x800000000002b2f41971d0ed8000000000212700d776f258800000000002de7b429649f9 <|
  consChunk 288 0x800000000000d5c5f5b94f6680000000001e97530f75b72f8000000000092a99370f2709 <|
  consChunk 288 0x800000000001e64f9c62ecce8000000000056258e8279d00800000000003f996608dcb81 <|
  consChunk 288 0x8000000000016c82746c4634800000000000a9e76b76924780000000000afa96e3317d08 <|
  consChunk 288 0x800000000005805420824793800000000001c94935c311b4800000000002d432633d2fe1 <|
  consChunk 288 0x80000000000007be7f6d112b800000000005385c846a5c15800000000000229a445dd153 <|
  0x800000000000caa6c19f3972800000000001d873351e629d80000000000000021286c3f5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5042` pass. -/
theorem node5042_first : firstCheck 5042 node5042 = true := by
  cega

/-- The fields `13` to `24` of the node `5042` pass. -/
theorem node5042_second : fieldsCheck 13 12 5042 node5042 = true := by
  cega

/-- The stored value of the node `5043`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5043 : ℕ :=
  consChunk 288 0x8000000000000f973559329380000000000042819b8ae4737fffffffffffbfd5c00e52b4 <|
  consChunk 288 0x8000000000000834d5b2a96c7fffffffffffef7443dea0217fffffffffffef1f0d7c51ea <|
  consChunk 288 0x7ffffffffffffb42f18a866e80000000000003c16af352d57ffffffffffff585981f8ee5 <|
  consChunk 288 0x800000000000020c42286f357ffffffffffffdf74160845980000000000007113454f0e4 <|
  consChunk 288 0x7ffffffffffffebdc05bdfb57ffffffffffffdd90314d8b68000000000000465fde03769 <|
  consChunk 288 0x7ffffffffffffe547532257480000000000002c5c3e2d2558000000000000084da4ecfbc <|
  consChunk 288 0x7fffffffffffff904b96ab5a80000000000000ef9d97a6667ffffffffffffe885ad573b2 <|
  consChunk 288 0x7ffffffffffffefdd6be2d437ffffffffffffff936bd98bb7ffffffffffffe1536d8c5db <|
  consChunk 288 0x800000000065b5796f67154f8000000006209ce0521742c8800000000000001ef6098ef0 <|
  consChunk 288 0x800000000081e9effe2e46da80000000000e6b28175d805c800000000121278cb462fafe <|
  consChunk 288 0x80000000000edee8e39269118000000000533add3bd8446b8000000000094575bf3f1ef6 <|
  consChunk 288 0x800000000002ec5a3adc6cdf80000000001e4f544b483adf800000000002ea52895888ce <|
  consChunk 288 0x800000000000c25a20b063fc80000000001c5f89b24f41d380000000000896fadc7538a0 <|
  consChunk 288 0x800000000001c66fdccc3977800000000004ef90634699b08000000000042ab101837f99 <|
  consChunk 288 0x8000000000018d58dc4336358000000000009bd58c9d834080000000000a69df915cc60f <|
  consChunk 288 0x800000000005243be67f800f800000000001bb25bca3f6518000000000028aff7a998c39 <|
  consChunk 288 0x8000000000000770afafdeb9800000000004fb692dab06e680000000000023b9df5c33d6 <|
  0x800000000000cd25cfaa819c800000000001d1188c622b918000000000000002060dc5b6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5043` pass. -/
theorem node5043_first : firstCheck 5043 node5043 = true := by
  cega

/-- The fields `13` to `24` of the node `5043` pass. -/
theorem node5043_second : fieldsCheck 13 12 5043 node5043 = true := by
  cega

/-- The stored value of the node `5044`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5044 : ℕ :=
  consChunk 288 0x8000000000000f13413f98b2800000000000400c05f309a57fffffffffffc20f4ca84dc2 <|
  consChunk 288 0x80000000000007ea7042dbc47ffffffffffff009c5408ba97fffffffffffefba5f95ff41 <|
  consChunk 288 0x7ffffffffffffb6e502eea5a800000000000039c0d8aee3e7ffffffffffff5e31bcbd0da <|
  consChunk 288 0x80000000000001fafba5dcf57ffffffffffffe0cd509560b80000000000006d2f998b0ce <|
  consChunk 288 0x7ffffffffffffece2325a5d87ffffffffffffdec030e90ea80000000000004418a320545 <|
  consChunk 288 0x7ffffffffffffe601c57a8a380000000000002af9504f559800000000000007fc282fb89 <|
  consChunk 288 0x7fffffffffffff96587868cb80000000000000e1b657db137ffffffffffffe94e96484a8 <|
  consChunk 288 0x7fffffffffffff0b3206e8ea7ffffffffffffff9eee123ad7ffffffffffffe22463c4d6e <|
  consChunk 288 0x80000000005d2008f8494f8a80000000061fa10208c1b6a48000000000000020e635a275 <|
  consChunk 288 0x800000000073b84878826fa180000000000dfb25df9126258000000001010d19596e80e7 <|
  consChunk 288 0x80000000000e7654c8caed9a80000000004bb0593c841e2480000000000932f24408d8a4 <|
  consChunk 288 0x8000000000032010c7e817c480000000001bdbabfd97843a800000000002f5fcfaf2211f <|
  consChunk 288 0x800000000000b264a9b660bd80000000001a6851ef4c20878000000000080e621d43779e <|
  consChunk 288 0x800000000001ac9712a11c5d80000000000488e63857f9f080000000000452d530a00516 <|
  consChunk 288 0x800000000001ab9d46991c00800000000000900078a54a68800000000009e45f70c18d12 <|
  consChunk 288 0x800000000004ced31dc9a7cc800000000001aff335caf0408000000000024b1d6f0d0d7f <|
  consChunk 288 0x800000000000072656797832800000000004c1d435b792bd800000000000272fbdac78b8 <|
  0x800000000000cfa1ab3b03d6800000000001c9f1ba93ae968000000000000001f9f57c72

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5044` pass. -/
theorem node5044_first : firstCheck 5044 node5044 = true := by
  cega

/-- The fields `13` to `24` of the node `5044` pass. -/
theorem node5044_second : fieldsCheck 13 12 5044 node5044 = true := by
  cega

/-- The stored value of the node `5045`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5045 : ℕ :=
  consChunk 288 0x8000000000000e918f2654d48000000000003dabb2b983567fffffffffffc4358463b9b9 <|
  consChunk 288 0x80000000000007a1cfb6cf237ffffffffffff09afbbb75957ffffffffffff0513d178e7f <|
  consChunk 288 0x7ffffffffffffb98b6bb8a838000000000000377f26b719d7ffffffffffff63de2f24eff <|
  consChunk 288 0x80000000000001ea4587b9b47ffffffffffffe21f4aafba380000000000006969ee7a2db <|
  consChunk 288 0x7ffffffffffffede04ea2ae27ffffffffffffdfe79e4da11800000000000041e11cc174c <|
  consChunk 288 0x7ffffffffffffe6b8da99c6f8000000000000299f52c177c800000000000007ac3f54321 <|
  consChunk 288 0x7fffffffffffff9c3755f92180000000000000d45b1a65067ffffffffffffea1219461bc <|
  consChunk 288 0x7fffffffffffff18037be6a47ffffffffffffffa8b706a637ffffffffffffe2f2170489e <|
  consChunk 288 0x800000000056fe8d6bd1f89280000000061fb479f0750ca5800000000000002295648e32 <|
  consChunk 288 0x800000000067be5ea5f86fc580000000000d9e7de2f2acdb8000000000e607ddf7a09e90 <|
  consChunk 288 0x80000000000e080da2b51b038000000000452ed1474df3c780000000000918b0212bd82a <|
  consChunk 288 0x8000000000034cba87c1fd26800000000019bb28e73c8392800000000002fec9c44e0bc2 <|
  consChunk 288 0x800000000000a529580b80cf800000000018a83d04eaa9b280000000000790307dcb532c <|
  consChunk 288 0x800000000001979167f48af68000000000042cdba61d677a800000000004726d430cbb27 <|
  consChunk 288 0x800000000001c6ed89e1f94e80000000000085fb4486eb7e80000000000968dd3f3a48f0 <|
  consChunk 288 0x8000000000047f9b6f31c7e9800000000001a7148f8593df8000000000021332fa4fa6d2 <|
  consChunk 288 0x80000000000006df4afa67578000000000048b64ae5293778000000000002c33466d95ec <|
  0x800000000000d21a0f64771a800000000001c2fcd1e846b58000000000000001ee3a951d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5045` pass. -/
theorem node5045_first : firstCheck 5045 node5045 = true := by
  cega

/-- The fields `13` to `24` of the node `5045` pass. -/
theorem node5045_second : fieldsCheck 13 12 5045 node5045 = true := by
  cega

/-- The stored value of the node `5046`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5046 : ℕ :=
  consChunk 288 0x8000000000000e1280ee2e4c8000000000003b60a01646127fffffffffffc6489a1e2c79 <|
  consChunk 288 0x800000000000075b19e60e317ffffffffffff127ca4a9aed7ffffffffffff0e37ee0928e <|
  consChunk 288 0x7ffffffffffffbc20bcdb52580000000000003551e41c3527ffffffffffff695e0e63d7c <|
  consChunk 288 0x80000000000001da2129f17a7ffffffffffffe368f514619800000000000065c294912b0 <|
  consChunk 288 0x7ffffffffffffeed5d7cd2087ffffffffffffe1062d81bf180000000000003fb992aa7af <|
  consChunk 288 0x7ffffffffffffe76c69840038000000000000284ea742f278000000000000075e0e0cddf <|
  consChunk 288 0x7fffffffffffffa1e5f5bebc80000000000000c78dd9c3327ffffffffffffead003ab726 <|
  consChunk 288 0x7fffffffffffff244b7d5da47ffffffffffffffb0e0c23af7ffffffffffffe3bc1be1633 <|
  consChunk 288 0x8000000000528d5abea7321c8000000006203a847c3a9b62800000000000002408f2d14b <|
  consChunk 288 0x80000000005d9530abc77fbb80000000000d495ea9b105678000000000cf2957c1a25313 <|
  consChunk 288 0x80000000000d96103fdb59fe80000000003f8a39e5ddcbbd800000000008f50af5076937 <|
  consChunk 288 0x80000000000371c47a91be74800000000017e013561c51938000000000030358a5b0b0dc <|
  consChunk 288 0x8000000000009a178c0d3b26800000000017177045408df78000000000071bba65727532 <|
  consChunk 288 0x800000000001866bd54d865c800000000003da225e0b89478000000000048a17e9111c32 <|
  consChunk 288 0x800000000001df1fc99fc04d8000000000007d6f34c7498d800000000008f64d5853872c <|
  consChunk 288 0x800000000004361e4d37b09d800000000001a00b498c77e6800000000001e21b083546e0 <|
  consChunk 288 0x800000000000069b65e0ded680000000000457e50b4f0446800000000000322e6e184671 <|
  0x800000000000d48ec1395edd800000000001bc37fc9072018000000000000001e2d9d524

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5046` pass. -/
theorem node5046_first : firstCheck 5046 node5046 = true := by
  cega

/-- The fields `13` to `24` of the node `5046` pass. -/
theorem node5046_second : fieldsCheck 13 12 5046 node5046 = true := by
  cega

/-- The stored value of the node `5047`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5047 : ℕ :=
  consChunk 288 0x8000000000000d96639917db800000000000392aa9531ad77fffffffffffc848d5f49655 <|
  consChunk 288 0x80000000000007166a57704c7ffffffffffff1b02001be9a7ffffffffffff1710cc67dad <|
  consChunk 288 0x7ffffffffffffbea3ca1b3048000000000000333924d25237ffffffffffff6eb0f9d5d0c <|
  consChunk 288 0x80000000000001ca8e2a0a697ffffffffffffe4a981e379d800000000000062399b5712f <|
  consChunk 288 0x7ffffffffffffefc275968377ffffffffffffe21bae63c7480000000000003da22933644 <|
  consChunk 288 0x7ffffffffffffe81c537ae1b800000000000027078d8dd5980000000000000711b59b38a <|
  consChunk 288 0x7fffffffffffffa7627b100880000000000000bb4f1006857ffffffffffffeb883464c9b <|
  consChunk 288 0x7fffffffffffff300b4711197ffffffffffffffb786cca547ffffffffffffe4821fb8478 <|
  consChunk 288 0x80000000004f4404bdf790f6800000000620c700ec551bef8000000000000025460ae090 <|
  consChunk 288 0x800000000054e9e84a99b32280000000000cf50fef75ef9f8000000000bbb1fcf297e454 <|
  consChunk 288 0x80000000000d220b038e26fa80000000003a9ea24b742597800000000008c7e763e21e1c <|
  consChunk 288 0x8000000000038f20fda034ef8000000000163f409bbad8bd8000000000030323ca53292d <|
  consChunk 288 0x80000000000090bf91048a0e800000000015af5f70fb40c2800000000006b04eca88b388 <|
  consChunk 288 0x8000000000017865c9bf351f8000000000038f96ee4332aa8000000000049a8dae1f9cb2 <|
  consChunk 288 0x800000000001f4306010e9928000000000007616ec9dc9768000000000088bcacddc44cc <|
  consChunk 288 0x800000000003f1ecf7d5452f8000000000019a717fa9cd92800000000001b6dd2facd752 <|
  consChunk 288 0x800000000000065a815fd6a0800000000004272320332f2980000000000038b223c262c9 <|
  0x800000000000d6ff8d5e4e25800000000001b5a1796461fb8000000000000001d7d01aef

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5047` pass. -/
theorem node5047_first : firstCheck 5047 node5047 = true := by
  cega

/-- The fields `13` to `24` of the node `5047` pass. -/
theorem node5047_second : fieldsCheck 13 12 5047 node5047 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
