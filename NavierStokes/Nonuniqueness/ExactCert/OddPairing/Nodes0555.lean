/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0543
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4440` to `4447` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4440` to `4447`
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

* `node4440` to `node4447`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4440_first`, `_second` to `node4447_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4440`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4440 : ℕ :=
  consChunk 288 0x800000000000040e22df327c80000000000005312adf62297ffffffffffffa5b86263d20 <|
  consChunk 288 0x80000000000001f3351812b77ffffffffffffdaebff673f17ffffffffffffd16ed0a8167 <|
  consChunk 288 0x7ffffffffffffede4c4f07b0800000000000007cce727e307ffffffffffffe8796f8ef6a <|
  consChunk 288 0x8000000000000057e47ad0e07fffffffffffff5d6bf4171780000000000000d4006963ad <|
  consChunk 288 0x7fffffffffffff887e18918d7fffffffffffffa6613d65fb8000000000000086ab398386 <|
  consChunk 288 0x7fffffffffffffd92df5cac48000000000000064ae42b7c480000000000000082ac36bd6 <|
  consChunk 288 0x7fffffffffffffea146d9349800000000000003bb6d99c1f7fffffffffffffbbf06d02c4 <|
  consChunk 288 0x7fffffffffffffcb6442294e7ffffffffffffff663bfb15a7fffffffffffffbd12822eaa <|
  consChunk 288 0x80000005027f5861dd16af8480000005e854b38be0d009c3800000000000000091705a8a <|
  consChunk 288 0x80000000cb01c5285472552480000001716050e819d6720b8000000305f5d06ed752f421 <|
  consChunk 288 0x800000000926371ef56dee2a8000000050c85401aaced401800000008427f17f43a0a5e9 <|
  consChunk 288 0x8000000010a025334923352b8000000020ba852f6dd11df08000000038c751ad879425d6 <|
  consChunk 288 0x8000000005eaf9a91401762d800000000929c335bf054338800000000471dba64c836ee4 <|
  consChunk 288 0x8000000005674b501177e7ac80000000003527142296cf1d80000000077be2bce46a0acc <|
  consChunk 288 0x8000000002daf9b21199a28b800000000230df0a8c91b7988000000001526fd68d940853 <|
  consChunk 288 0x80000000003a903e91f9124880000000039bfc735d24405b800000000043030e68d7daed <|
  consChunk 288 0x800000000000000068288a638000000000259b415e6ff42d80000000020b60585af8516c <|
  0x800000000009cfbfb31926fb800000000009d02d1d704701800000000000000003a7c300

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4440` pass. -/
theorem node4440_first : firstCheck 4440 node4440 = true := by
  cega

/-- The fields `13` to `24` of the node `4440` pass. -/
theorem node4440_second : fieldsCheck 13 12 4440 node4440 = true := by
  cega

/-- The stored value of the node `4441`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4441 : ℕ :=
  consChunk 288 0x8000000000000408a4976cdd800000000000052cd1978ac17ffffffffffffa5ddcdd763d <|
  consChunk 288 0x80000000000001f1632ac87b7ffffffffffffdb179fd02d27ffffffffffffd1b430a0d81 <|
  consChunk 288 0x7ffffffffffffee01d8d93d1800000000000007c301bd39f7ffffffffffffe8951fe4307 <|
  consChunk 288 0x80000000000000579decd2cd7fffffffffffff5e002d11fb80000000000000d2ae23c71f <|
  consChunk 288 0x7fffffffffffff890cf8caa37fffffffffffffa6e877b61b8000000000000086656c89c8 <|
  consChunk 288 0x7fffffffffffffd9b73039d9800000000000006415652c8c80000000000000081b5c3d97 <|
  consChunk 288 0x7fffffffffffffea225ecaa3800000000000003b33bfed627fffffffffffffbc16d7ec60 <|
  consChunk 288 0x7fffffffffffffcb83c543157ffffffffffffff6b957c8e47fffffffffffffbd57dfe0fb <|
  consChunk 288 0x80000004fcb6cff5e3f843b180000005e2c121215e725d2a80000000000000003f8750fe <|
  consChunk 288 0x80000000c9e8bd7f7bb4ec51800000016f591c0e9013b7078000000301daeabad7422e2e <|
  consChunk 288 0x80000000091b986f380d465980000000506d8fc4915608588000000083837b8d41fad8ad <|
  consChunk 288 0x800000001084e3bac7a75c2a80000000208a9ebd8a070153800000003884078ad9dcf80b <|
  consChunk 288 0x8000000005e24401dff05e7680000000091e81d4e665382f80000000046abb98de25de77 <|
  consChunk 288 0x8000000005608e7d87dc8ae2800000000034c9d580d2919f800000000772c52d80c7081b <|
  consChunk 288 0x8000000002d882275aab69d280000000022f4b44a6e7a433800000000151bef01b276add <|
  consChunk 288 0x80000000003ad741db2506078000000003980ecf2e86a8b78000000000436c82ca55a560 <|
  consChunk 288 0x800000000000000069da353980000000002582ed0acd6fcc800000000206ab699c547244 <|
  0x800000000009d47a0d35ee83800000000009d4e236a4b9e5800000000000000003b3d7e8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4441` pass. -/
theorem node4441_first : firstCheck 4441 node4441 = true := by
  cega

/-- The fields `13` to `24` of the node `4441` pass. -/
theorem node4441_second : fieldsCheck 13 12 4441 node4441 = true := by
  cega

/-- The stored value of the node `4442`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4442 : ℕ :=
  consChunk 288 0x8000000000000402efd23cef800000000000052833f7b5fa7ffffffffffffa6077e115b9 <|
  consChunk 288 0x80000000000001ef7d5485c57ffffffffffffdb44a1b1c217ffffffffffffd1fbabbca24 <|
  consChunk 288 0x7ffffffffffffee1feac1ed1800000000000007b8b1c575a7ffffffffffffe8b20465393 <|
  consChunk 288 0x8000000000000057551cbc3b7fffffffffffff5e98a3cda780000000000000d1537ae945 <|
  consChunk 288 0x7fffffffffffff89a38e92517fffffffffffffa77411909f800000000000008619f3dc0e <|
  consChunk 288 0x7fffffffffffffda44603abe80000000000000637729dce980000000000000080dfe3307 <|
  consChunk 288 0x7fffffffffffffea3431b040800000000000003aaf3ea5e77fffffffffffffbc3ff78431 <|
  consChunk 288 0x7fffffffffffffcba55e68d57ffffffffffffff71262518d7fffffffffffffbd9e788101 <|
  consChunk 288 0x80000004f6eff38d1388a65a80000005dd2a8201e2b08da67fffffffffffffffee088f04 <|
  consChunk 288 0x80000000c8d1fb8cad63d2e5800000016d566549139755c480000002fdc5eb1b40d4846a <|
  consChunk 288 0x800000000911049d7fd12c8f8000000050133dcddb7ce8978000000082e00285184a5324 <|
  consChunk 288 0x800000001069e2553818051e80000000205af42e475b7ca780000000384107e089c1d75f <|
  consChunk 288 0x8000000005d99b885b0831828000000009135ba536f2ff31800000000463b3a7c34ac82a <|
  consChunk 288 0x800000000559e7a3c51047908000000000346de7c7e2d66b800000000769b6884979a899 <|
  consChunk 288 0x8000000002d601b88c253c0a80000000022dbc3aee8944fa800000000151151aa859f646 <|
  consChunk 288 0x80000000003b1eee321a18208000000003941492acf02061800000000043d425f184d592 <|
  consChunk 288 0x80000000000000006b9500a880000000002567dfc684d4c3800000000201ff0394712a48 <|
  0x800000000009d91c38823ca2800000000009d97f0d6c157a800000000000000003c003d2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4442` pass. -/
theorem node4442_first : firstCheck 4442 node4442 = true := by
  cega

/-- The fields `13` to `24` of the node `4442` pass. -/
theorem node4442_second : fieldsCheck 13 12 4442 node4442 = true := by
  cega

/-- The stored value of the node `4443`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4443 : ℕ :=
  consChunk 288 0x80000000000003fd04172254800000000000052351439af27ffffffffffffa6358063fd8 <|
  consChunk 288 0x80000000000001ed833229127ffffffffffffdb7309b084e7ffffffffffffd2454667beb <|
  consChunk 288 0x7ffffffffffffee3efd6dc8a800000000000007adf5901b97ffffffffffffe8d0228b32b <|
  consChunk 288 0x800000000000005709ec1f0c7fffffffffffff5f35773ea080000000000000cff05efad9 <|
  consChunk 288 0x7fffffffffffff8a420c52487fffffffffffffa8040b53fd8000000000000085c8903a88 <|
  consChunk 288 0x7fffffffffffffdad57d3d658000000000000062d382cf8d800000000000000802b813e9 <|
  consChunk 288 0x7fffffffffffffea49f87514800000000000003a296bb4697fffffffffffffbc6bdec000 <|
  consChunk 288 0x7fffffffffffffcbc934b8137ffffffffffffff76ec7b7727fffffffffffffbde6584a80 <|
  consChunk 288 0x80000004f12a580bc2881a8480000005d79067a8d3aa7bed7fffffffffffffff9d27a400 <|
  consChunk 288 0x80000000c7bd54b8893aa4a4800000016b57ee32215dc3d380000002f9b6789b97d17a43 <|
  consChunk 288 0x8000000009067976d0287128800000004fb94b91b48309b980000000823d692d69ae11d9 <|
  consChunk 288 0x80000000104f1af37c31223e80000000202b7ad40b6216418000000037fe4329b2422448 <|
  consChunk 288 0x8000000005d1004fdab3395c8000000009084c48b96aa74b80000000045cc1a43d818b43 <|
  consChunk 288 0x8000000005535586a2fd14a6800000000034139137d9dd93800000000760b4a1dbc5f389 <|
  consChunk 288 0x8000000002d376335c0f30e380000000022c31c75bc04f31800000000150711b078113c5 <|
  consChunk 288 0x80000000003b67986eb553af8000000003900d88c4a246088000000000443a3664132458 <|
  consChunk 288 0x80000000000000006d59179f80000000002549ee4238fe1f8000000001fd5af5863ff6ae <|
  0x800000000009dda61df5e0cb800000000009de038a8a3ac6800000000000000003cc46e1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4443` pass. -/
theorem node4443_first : firstCheck 4443 node4443 = true := by
  cega

/-- The fields `13` to `24` of the node `4443` pass. -/
theorem node4443_second : fieldsCheck 13 12 4443 node4443 = true := by
  cega

/-- The stored value of the node `4444`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4444 : ℕ :=
  consChunk 288 0x80000000000003f6e0f2668e800000000000051e28c2ffd27ffffffffffffa667e1efdf8 <|
  consChunk 288 0x80000000000001eb746492047ffffffffffffdba2dc3243d7ffffffffffffd29104c79d1 <|
  consChunk 288 0x7ffffffffffffee5f1349a3e800000000000007a2cb8a0db7ffffffffffffe8ef7f84172 <|
  consChunk 288 0x8000000000000056bc3e12177fffffffffffff5fd6c3ccf280000000000000ce84c46ca3 <|
  consChunk 288 0x7fffffffffffff8ae8a125757fffffffffffffa898664da980000000000000857104cfa8 <|
  consChunk 288 0x7fffffffffffffdb6a7ac1e580000000000000622a63deb28000000000000007f995f888 <|
  consChunk 288 0x7fffffffffffffea63c612748000000000000039a25ed3947fffffffffffffbc9aa1b845 <|
  consChunk 288 0x7fffffffffffffcbef708a0e7ffffffffffffff7ce70152f7fffffffffffffbe2f8ca0c1 <|
  consChunk 288 0x80000004eb65a7d92e98097480000005d1f27a9c25cbb9327fffffffffffffff4d176364 <|
  consChunk 288 0x80000000c6aaa2fca727323580000001695d7fcaa42db64d80000002f5ac48a5a4f83b23 <|
  consChunk 288 0x8000000008fbf52102f0a783800000004f5fa95ce43c9cc980000000819b95fac77f3ac9 <|
  consChunk 288 0x800000001034887d18935ab2800000001ffc29bdfd58c8ae8000000037bbac5a6cd21fe9 <|
  consChunk 288 0x8000000005c8725bbeb6fbaf8000000008fd4ffcb8283ab8800000000455e3a936c219f4 <|
  consChunk 288 0x80000000054cd703c6e9e559800000000033bb12472b7056800000000757bdc101ecf26f <|
  consChunk 288 0x8000000002d0dda0e135f6d680000000022aabbc918ef08080000000014fd1d2ae608f1c <|
  consChunk 288 0x80000000003bb183162005db80000000038bf9a1256ed6e78000000000449ef107558a3b <|
  consChunk 288 0x80000000000000006f26a5c980000000002528e4a63516468000000001f8bf0d1753ada7 <|
  0x800000000009e217a2281e1a800000000009e26f9261f27b800000000000000003d8a138

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4444` pass. -/
theorem node4444_first : firstCheck 4444 node4444 = true := by
  cega

/-- The fields `13` to `24` of the node `4444` pass. -/
theorem node4444_second : fieldsCheck 13 12 4444 node4444 = true := by
  cega

/-- The stored value of the node `4445`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4445 : ℕ :=
  consChunk 288 0x80000000000003f0860e5b228000000000000518b9dcc4f97ffffffffffffa69eae0635b <|
  consChunk 288 0x80000000000001e950a0f4de7ffffffffffffdbd41c36e167ffffffffffffd2dee965e9b <|
  consChunk 288 0x7ffffffffffffee802dafd0a800000000000007973287c857ffffffffffffe9101f5af9b <|
  consChunk 288 0x80000000000000566bfba4fa7fffffffffffff607c9be69880000000000000cd10ad9efc <|
  consChunk 288 0x7fffffffffffff8b977362f87fffffffffffffa931230bb88000000000000085131d501b <|
  consChunk 288 0x7fffffffffffffdc03455e8880000000000000617bc6e2e38000000000000007f2a07535 <|
  consChunk 288 0x7fffffffffffffea81ae985c80000000000000391a3539b77fffffffffffffbccc53af85 <|
  consChunk 288 0x7fffffffffffffcc1838b0097ffffffffffffff83143d5f87fffffffffffffbe7a20ab30 <|
  consChunk 288 0x80000004e5a1bcb89b07232e80000005cc5093280e25e6e47ffffffffffffffefe0943ff <|
  consChunk 288 0x80000000c599ccebbc4d6f58800000016766f735af86311b80000002f1a733f2af94363b <|
  consChunk 288 0x8000000008f1769459ff6f99800000004f064e46712aeddc8000000080fa78b23b7b897b <|
  consChunk 288 0x80000000101a27f9f9787787800000001fccfbf3491519048000000037793c2c8d5a4eeb <|
  consChunk 288 0x8000000005bff1a932046c858000000008f264373e1db19a80000000044f1874a26aebb8 <|
  consChunk 288 0x8000000005466b5c2073da4680000000003364a08252e99880000000074ed11c6073bd08 <|
  consChunk 288 0x8000000002ce368ede733c1d80000000022929ef08095f7a80000000014f36704223f8b6 <|
  consChunk 288 0x80000000003bfcd40d52d6ef800000000387d921b93be50c800000000045028c2750650f <|
  consChunk 288 0x800000000000000070fdd790800000000025047f5ff374488000000001f42b2c1d8b7536 <|
  0x800000000009e670a65cf08d800000000009e6c306023042800000000000000003e512fc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4445` pass. -/
theorem node4445_first : firstCheck 4445 node4445 = true := by
  cega

/-- The fields `13` to `24` of the node `4445` pass. -/
theorem node4445_second : fieldsCheck 13 12 4445 node4445 = true := by
  cega

/-- The stored value of the node `4446`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4446 : ℕ :=
  consChunk 288 0x80000000000003e9f34646158000000000000513042b58207ffffffffffffa6d9eceea75 <|
  consChunk 288 0x80000000000001e717bc9e7a7ffffffffffffdc06ca808ee7ffffffffffffd32ef433dcb <|
  consChunk 288 0x7ffffffffffffeea24c6574b8000000000000078b29f999e7ffffffffffffe932045f209 <|
  consChunk 288 0x80000000000000561916d1b37fffffffffffff61270304cb80000000000000cb94317adb <|
  consChunk 288 0x7fffffffffffff8c4e9cf1767fffffffffffffa9ce3fd1fc8000000000000084aeb20c48 <|
  consChunk 288 0x7fffffffffffffdc9fc0fff78000000000000060c7aebf868000000000000007eddc65fa <|
  consChunk 288 0x7fffffffffffffeaa3c6f8b9800000000000003891140d857fffffffffffffbd0105484e <|
  consChunk 288 0x7fffffffffffffcc43b032d17ffffffffffffff8972bcce97fffffffffffffbec61ac5cf <|
  consChunk 288 0x80000004dfdeaf19c170cff680000005c6aac781c026ec127ffffffffffffffeb02d3100 <|
  consChunk 288 0x80000000c48acae47e37be1a8000000165744de8ae581e8080000002eda74391d458b0b5 <|
  consChunk 288 0x8000000008e6fde69d9a6860800000004ead3aa271b7b32580000000805a0dfa8b4bc45f <|
  consChunk 288 0x800000000ffff93e9bf1ada3800000001f9df1c93f2aa69a800000003736f32352a13466 <|
  consChunk 288 0x8000000005b77e39e95b16a08000000008e788008b7dad0b8000000004485f9b46c8adb5 <|
  consChunk 288 0x800000000540126650835ae1800000000033106403efb152800000000745ef260fcc1539 <|
  consChunk 288 0x8000000002cb803e4f338f54800000000227ac3db4f45dea80000000014e9e8d334e345d <|
  consChunk 288 0x80000000003c498e7ae425c2800000000383acc53a6f58258000000000456534706bb9d7 <|
  consChunk 288 0x800000000000000072deda27800000000024dc678c50956d8000000001ef9f5728178920 <|
  0x800000000009eab10b9fa803800000000009eafdc640acb3800000000000000003f19c50

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4446` pass. -/
theorem node4446_first : firstCheck 4446 node4446 = true := by
  cega

/-- The fields `13` to `24` of the node `4446` pass. -/
theorem node4446_second : fieldsCheck 13 12 4446 node4446 = true := by
  cega

/-- The stored value of the node `4447`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4447 : ℕ :=
  consChunk 288 0x80000000000003e328aedff9800000000000050d07861dc37ffffffffffffa719a354e81 <|
  consChunk 288 0x80000000000001e4c9b19a907ffffffffffffdc3ae53a60e7ffffffffffffd381221cb3a <|
  consChunk 288 0x7ffffffffffffeec56d6db608000000000000077eb1fe8097ffffffffffffe9552eeb228 <|
  consChunk 288 0x8000000000000055c38b487d7fffffffffffff61d5ec3a6480000000000000ca0f7d83a9 <|
  consChunk 288 0x7fffffffffffff8d0e2a2c1c7fffffffffffffaa6fb788ec800000000000008443a9134f <|
  consChunk 288 0x7fffffffffffffdd3fc8c60f80000000000000600e28a7f58000000000000007eb4b649e <|
  consChunk 288 0x7fffffffffffffeaca24583980000000000000380729121e7fffffffffffffbd38c34d06 <|
  consChunk 288 0x7fffffffffffffcc71f50ea07ffffffffffffff90010bd287fffffffffffffbf137b565e <|
  consChunk 288 0x80000004da1cd7a034fe516280000005c1016c4f663f69cb7ffffffffffffffe63b1d101 <|
  consChunk 288 0x80000000c37da8576f49c8eb8000000163859b96f478334f80000002e9acb3425dd627ea <|
  consChunk 288 0x8000000008dc8c57a4de0247800000004e54786f87bc92ea800000007fba601a7d928097 <|
  consChunk 288 0x800000000fe5fef7507b5fe9800000001f6f110c80d271208000000036f4d9d7afe708cc <|
  consChunk 288 0x8000000005af181d8879c3c98000000008dcbbf63e13ce20800000000441b98c84dad003 <|
  consChunk 288 0x800000000539cc9f068333e1800000000032be77c77e63cc80000000073d1994dcf03d58 <|
  consChunk 288 0x8000000002c8baad381ca71e80000000022632985778844780000000014e0a31bfe3c2a1 <|
  consChunk 288 0x80000000003c9792472ae03c80000000037f75c0350075e0800000000045c70c9cbe23b4 <|
  consChunk 288 0x800000000000000074c9db8b800000000024b033f7cfab638000000001eb1bba007577ca <|
  0x800000000009eed8b3c94287800000000009ef1fb4c03df5800000000000000003fe3d5b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4447` pass. -/
theorem node4447_first : firstCheck 4447 node4447 = true := by
  cega

/-- The fields `13` to `24` of the node `4447` pass. -/
theorem node4447_second : fieldsCheck 13 12 4447 node4447 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
