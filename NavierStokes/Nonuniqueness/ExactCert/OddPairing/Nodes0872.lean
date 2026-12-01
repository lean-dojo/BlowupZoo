/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0860
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6976` to `6983` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6976` to `6983`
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

* `node6976` to `node6983`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6976_first`, `_second` to `node6983_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6976`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6976 : ℕ :=
  consChunk 288 0x8000000000000b2e1325fc1a80000000000008bc574030367ffffffffffff39e433f82c0 <|
  consChunk 288 0x80000000000001ec631f1e4e7ffffffffffff91d94ff072e7ffffffffffffdeee125a8bb <|
  consChunk 288 0x7ffffffffffffd8fbe6445657ffffffffffffefa8caee2407ffffffffffffc1d59dd5ea0 <|
  consChunk 288 0x7ffffffffffffda309444cdd7ffffffffffffcb822ddf9e880000000000000e10b53a6b1 <|
  consChunk 288 0x7ffffffffffffdf9c31bd63a800000000000000c4a0319d4800000000000012d4e5fee4c <|
  consChunk 288 0x7fffffffffffffc174f439fd7fffffffffffffdb87dd8d1e8000000000000184a0e5f233 <|
  consChunk 288 0x7ffffffffffffe67fa7f3c6680000000000001a2f67310a9800000000000003887b34ff5 <|
  consChunk 288 0x7fffffffffffff016ec4d1e580000000000000e0149582de800000000000003b1aed144c <|
  consChunk 288 0x80000000364ddeb1f3b0c873800000001082501d14d1b2ab800000000000005b1f2f6bbf <|
  consChunk 288 0x8000000007a82a134548f23b8000000008b206cb33cfad4a8000000014b487d7eebb7c2a <|
  consChunk 288 0x80000000004a12fad982481f8000000002d4a2cff0e35dcb8000000003840a6cd6c44200 <|
  consChunk 288 0x800000000099968fdf697675800000000103b4cf5994973e800000000166b4c08200b927 <|
  consChunk 288 0x80000000001e61d06522e1048000000000771085cfe5c3f680000000001a87e8a0fc0813 <|
  consChunk 288 0x80000000002d7dda9a1d7f6380000000000e5546924e4d0880000000003532aa6e112536 <|
  consChunk 288 0x8000000000158ddae99bd60680000000000e8f67d528b9f78000000000129ad73aec2273 <|
  consChunk 288 0x8000000000071c0d2abff10a80000000001a7f049353aa5f80000000000ff786c950b09c <|
  consChunk 288 0x80000000000002936c8cea508000000000069a1424742b2080000000000aa28a4bfbc15c <|
  0x800000000003055669a0b2b58000000000031a54767dbe3c800000000000000116035926

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6976` pass. -/
theorem node6976_first : firstCheck 6976 node6976 = true := by
  cega

/-- The fields `13` to `24` of the node `6976` pass. -/
theorem node6976_second : fieldsCheck 13 12 6976 node6976 = true := by
  cega

/-- The stored value of the node `6977`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6977 : ℕ :=
  consChunk 288 0x8000000000000becbcc9355d80000000000009ccf2fb10437ffffffffffff2ef310e21a1 <|
  consChunk 288 0x8000000000000235eb7346947ffffffffffff8ac040237c37ffffffffffffd883f2d194d <|
  consChunk 288 0x7ffffffffffffd57f36ac4897fffffffffffff0a3f69d47a7ffffffffffffbe07f8575d7 <|
  consChunk 288 0x7ffffffffffffd9c9056c3947ffffffffffffc86d921eefb80000000000000fa5d32a819 <|
  consChunk 288 0x7ffffffffffffdd71476aa0a8000000000000002f42586ff800000000000013c255bed40 <|
  consChunk 288 0x7fffffffffffffc1c26504ea7fffffffffffffe41928ccb0800000000000018fd148671b <|
  consChunk 288 0x7ffffffffffffe585dbf50f680000000000001bccef79d508000000000000035483aeab8 <|
  consChunk 288 0x7ffffffffffffef1f9f9d75280000000000000e42e13916f80000000000000381f5c74e9 <|
  consChunk 288 0x8000000037e27bd9c43484c38000000011210c411e66b872800000000000005b6576a23f <|
  consChunk 288 0x8000000007e8ddbb27a9eda98000000008ee22ce915c500d80000000156265069dd28435 <|
  consChunk 288 0x80000000004b9b4ff396e51d8000000002ebea08ab4b649280000000039d4fc17136bad1 <|
  consChunk 288 0x80000000009f26971c09acbd80000000010b79353d5ea870800000000171b81d507fb414 <|
  consChunk 288 0x80000000001f2d18724d655680000000007aa2404495711b80000000001ac3b4adfbf3fe <|
  consChunk 288 0x80000000002eabfa2a311c2580000000000ec6ebd3b67729800000000037554a73572fe3 <|
  consChunk 288 0x800000000016958fb5b1136d80000000000ee5352057ad0b8000000000131785f8c55ab8 <|
  consChunk 288 0x8000000000074bf75a1f7e9180000000001b21a92ded4fbe8000000000109e35bdbbb46f <|
  consChunk 288 0x80000000000002a9e8a2331d800000000006bf89c97623c780000000000b179a91dab693 <|
  0x80000000000312a7969eff8f800000000003296f3d8618d080000000000000011b7df5a1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6977` pass. -/
theorem node6977_first : firstCheck 6977 node6977 = true := by
  cega

/-- The fields `13` to `24` of the node `6977` pass. -/
theorem node6977_second : fieldsCheck 13 12 6977 node6977 = true := by
  cega

/-- The stored value of the node `6978`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6978 : ℕ :=
  consChunk 288 0x8000000000000cb49bc85a3c8000000000000aec961934197ffffffffffff237fd45281a <|
  consChunk 288 0x8000000000000283a9e950107ffffffffffff8350cd143457ffffffffffffd1baa4352e2 <|
  consChunk 288 0x7ffffffffffffd1d2f02bd427fffffffffffff1b3964feb57ffffffffffffba0dc8b173c <|
  consChunk 288 0x7ffffffffffffd96663ce0087ffffffffffffc534109dc6c8000000000000114ff97ef36 <|
  consChunk 288 0x7ffffffffffffdb2afc2fda87ffffffffffffff8feebc509800000000000014b8539d2a0 <|
  consChunk 288 0x7fffffffffffffc239a43f127fffffffffffffed46df0b17800000000000019b3c1a9fd4 <|
  consChunk 288 0x7ffffffffffffe48433cdf7680000000000001d7e110f16e8000000000000031c4605943 <|
  consChunk 288 0x7ffffffffffffee1d269c8ce80000000000000e833d2ef148000000000000034dfac9bd8 <|
  consChunk 288 0x8000000039881ea04680db938000000011c7112468b03c84800000000000005b7f65a7ed <|
  consChunk 288 0x80000000082c4a2f23f876f380000000092cad831a07326980000000161789643d6977b9 <|
  consChunk 288 0x80000000004d3561620e2c718000000003042179766ea6db8000000003b7a43cf8018b71 <|
  consChunk 288 0x8000000000a4f834de627a6e80000000011389ed2c6f030480000000017d3665d7814986 <|
  consChunk 288 0x8000000000200063fb49491f80000000007e54aae9e858a980000000001afd5742574c97 <|
  consChunk 288 0x80000000002fe49ee130989d80000000000f3bee50bc4b6380000000003994a316bc8a53 <|
  consChunk 288 0x800000000017abf5e103f91580000000000f3deffcce64dd80000000001397e559419e2a <|
  consChunk 288 0x8000000000077c9adf0fefe380000000001bc9073fceb7198000000000114b324c4c535f <|
  consChunk 288 0x80000000000002c14c663931800000000006e562825f530280000000000b92d0e96a1b91 <|
  0x800000000003204abf6207ea80000000000338ed9df83c138000000000000001211d5659

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6978` pass. -/
theorem node6978_first : firstCheck 6978 node6978 = true := by
  cega

/-- The fields `13` to `24` of the node `6978` pass. -/
theorem node6978_second : fieldsCheck 13 12 6978 node6978 = true := by
  cega

/-- The stored value of the node `6979`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6979 : ℕ :=
  consChunk 288 0x8000000000000d861879bd408000000000000c1bfa49ccf97ffffffffffff17850d0fdc6 <|
  consChunk 288 0x80000000000002d5d54d8bf07ffffffffffff7b873bc99257ffffffffffffca8d5e922d4 <|
  consChunk 288 0x7ffffffffffffcdf4baef63d7fffffffffffff2d8e5f38437ffffffffffffb5e54078a95 <|
  consChunk 288 0x7ffffffffffffd909575775c7ffffffffffffc1d405256948000000000000131013e4361 <|
  consChunk 288 0x7ffffffffffffd8c808ebd107fffffffffffffee618ee359800000000000015b70f4f372 <|
  consChunk 288 0x7fffffffffffffc2dee219e87ffffffffffffff71a0be0e780000000000001a6dfe3b14f <|
  consChunk 288 0x7ffffffffffffe37a93b477180000000000001f43a80aaf5800000000000002df7fa3a9d <|
  consChunk 288 0x7ffffffffffffed0f10ffa0880000000000000ec20df337c800000000000003157619072 <|
  consChunk 288 0x800000003b3fa987ac790fd5800000001274c3c83b4b5699800000000000005b67c8dc77 <|
  consChunk 288 0x8000000008729214b19ecaeb80000000096dc6c2afd447928000000016d4507ba4e58cba <|
  consChunk 288 0x80000000004ee25a555337b980000000031d54b323af7c098000000003d315fcc8765bc1 <|
  consChunk 288 0x8000000000ab0eb30319ffb880000000011bea9ad2cd542f8000000001893600170ab1f9 <|
  consChunk 288 0x800000000020dc1efa2128a1800000000082293497d90c9580000000001b34a32d7e1759 <|
  consChunk 288 0x8000000000312849fbf7335d80000000000fb463cf7a767580000000003bf245d9a813dc <|
  consChunk 288 0x800000000018d1d7e8bf8ac080000000000f99bc6f485be98000000000141c1bd09dbd6b <|
  consChunk 288 0x800000000007adf03d91f47f80000000001c754e8fc8cc6d800000000011feaddd9219d0 <|
  consChunk 288 0x80000000000002d9a2aa852e8000000000070b98325fa8b780000000000c147efb6cc696 <|
  0x8000000000032e41ff1c00d080000000000348d25e8f8d61800000000000000126e2b175

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6979` pass. -/
theorem node6979_first : firstCheck 6979 node6979 = true := by
  cega

/-- The fields `13` to `24` of the node `6979` pass. -/
theorem node6979_second : fieldsCheck 13 12 6979 node6979 = true := by
  cega

/-- The stored value of the node `6980`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6980 : ℕ :=
  consChunk 288 0x8000000000000e619defe6038000000000000d5bdfc893807ffffffffffff0afd3355417 <|
  consChunk 288 0x800000000000032ca621b3ef7ffffffffffff735fbfb2a187ffffffffffffc2f7327aed3 <|
  consChunk 288 0x7ffffffffffffc9e22f63c507fffffffffffff4152ebd19f7ffffffffffffb18c90a71dd <|
  consChunk 288 0x7ffffffffffffd8b2921fffc7ffffffffffffbe4bc3ba545800000000000014e70b96653 <|
  consChunk 288 0x7ffffffffffffd6471eb8b727fffffffffffffe312cf38cc800000000000016beaeb35e5 <|
  consChunk 288 0x7fffffffffffffc3b6f45b7a80000000000000019c036b1d80000000000001b2baee117e <|
  consChunk 288 0x7ffffffffffffe268e2106028000000000000211e946ded88000000000000029de9af4b0 <|
  consChunk 288 0x7ffffffffffffebf4ec8ffc180000000000000efef90e800800000000000002d81dcd0d8 <|
  consChunk 288 0x800000003d0a10243768f56b80000000132a909c65c47094800000000000005b19118570 <|
  consChunk 288 0x8000000008bbdb17975e5d688000000009b1918400c3efe88000000017991cfbfb85c5bc <|
  consChunk 288 0x800000000050a387ada432c780000000033790825c7f6aa08000000003efb496367af894 <|
  consChunk 288 0x8000000000b16da0973350ca8000000001249f666e474d60800000000195bdfec269647f <|
  consChunk 288 0x800000000021c0bba65b263180000000008621842139a07c80000000001b69757b772f1c <|
  consChunk 288 0x800000000032778f5da0cea380000000001030618701ffb680000000003e6fe471a4c8bb <|
  consChunk 288 0x80000000001a080e6d0609f080000000000ff8c05d9742e5800000000014a45b6b1f378d <|
  consChunk 288 0x800000000007dfeeb4465d4680000000001d26b746812cc9800000000012b8d9ba92d31f <|
  consChunk 288 0x80000000000002f2f6d31f3580000000000732236f6313f880000000000c9cfb8b21dff6 <|
  0x8000000000033c8f518f28fb80000000000359202fd09ed980000000000000012ccf495d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6980` pass. -/
theorem node6980_first : firstCheck 6980 node6980 = true := by
  cega

/-- The fields `13` to `24` of the node `6980` pass. -/
theorem node6980_second : fieldsCheck 13 12 6980 node6980 = true := by
  cega

/-- The stored value of the node `6981`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6981 : ℕ :=
  consChunk 288 0x8000000000000f4799eacbf98000000000000ead0d7815717fffffffffffefde2ac5169d <|
  consChunk 288 0x800000000000038856aea2597ffffffffffff6ad67bc5c167ffffffffffffbaf30788d99 <|
  consChunk 288 0x7ffffffffffffc598d5bde3d7fffffffffffff569c7718667ffffffffffffad01ea5d367 <|
  consChunk 288 0x7ffffffffffffd862d1965977ffffffffffffba9998de079800000000000016d5c72ac91 <|
  consChunk 288 0x7ffffffffffffd3a6e6cc2617fffffffffffffd708ef8c79800000000000017cf4d23836 <|
  consChunk 288 0x7fffffffffffffc4c75ea7e0800000000000000cd664745280000000000001becb3c4f55 <|
  consChunk 288 0x7ffffffffffffe14f083ab268000000000000230fba24e548000000000000025738bb0ec <|
  consChunk 288 0x7ffffffffffffeace4534bb880000000000000f3997f3c2680000000000000295a5cd0d5 <|
  consChunk 288 0x800000003ee857dd0cc18f108000000013e8ebd0e5fde08e800000000000005a8d4a6623 <|
  consChunk 288 0x8000000009084df14c95ab768000000009f833db248890d880000000186658d22a760666 <|
  consChunk 288 0x8000000000527a580a85a5a1800000000352e2ee09152fa980000000040d91106039446a <|
  consChunk 288 0x8000000000b818d02d15184980000000012dacf903aa8fb18000000001a2d61c8af8710b <|
  consChunk 288 0x800000000022aeb31f7255ad80000000008a3f7680cc6f8b80000000001b9bb42bc25522 <|
  consChunk 288 0x800000000033d314f424fc19800000000010affc670dbfa48000000000410f5079db1203 <|
  consChunk 288 0x80000000001b4f80476261678000000000105b23d79aca8480000000001530e0fa541e2e <|
  consChunk 288 0x800000000008128c345e53d680000000001ddd8185e8d21880000000001379e6ff663736 <|
  consChunk 288 0x800000000000030d54deed2b80000000000758fb7a4ba10980000000000d2ca29b5763a8 <|
  0x8000000000034b34b691dc6680000000000369d9cb26ef15800000000000000132e46d48

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6981` pass. -/
theorem node6981_first : firstCheck 6981 node6981 = true := by
  cega

/-- The fields `13` to `24` of the node `6981` pass. -/
theorem node6981_second : fieldsCheck 13 12 6981 node6981 = true := by
  cega

/-- The stored value of the node `6982`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6982 : ℕ :=
  consChunk 288 0x80000000000010387cf4bd0780000000000010105124ddb07fffffffffffef02fcb6e7af <|
  consChunk 288 0x80000000000003e9233dbed27ffffffffffff61e7813ddb57ffffffffffffb27b9826926 <|
  consChunk 288 0x7ffffffffffffc116236467f7fffffffffffff6d815923ee7ffffffffffffa8437d9ccf7 <|
  consChunk 288 0x7ffffffffffffd81ae0acaf27ffffffffffffb6bbc841e2f800000000000018dd2c12246 <|
  consChunk 288 0x7ffffffffffffd0e601369267fffffffffffffca39b1cd86800000000000018e8fbf02c3 <|
  consChunk 288 0x7fffffffffffffc6164e20058000000000000018d3247ddc80000000000001cb0e747a97 <|
  consChunk 288 0x7ffffffffffffe02cf3c19408000000000000251801be79e8000000000000020b1c8ef0c <|
  consChunk 288 0x7ffffffffffffe99aa4eb41e80000000000000f717789b528000000000000024dbf4fc36 <|
  consChunk 288 0x8000000040db98276b0d155f8000000014b05189ecac09d78000000000000059be05e61b <|
  consChunk 288 0x80000000095816450c2b20c7800000000a41d6c49e7537d880000000193c74f1fbd5bbe2 <|
  consChunk 288 0x8000000000546859dae64a8580000000036f5b1c5b09f89880000000042cbdc1dc4c0604 <|
  consChunk 288 0x8000000000bf1451c69cf1be800000000137186aa7ccbda28000000001b086a9c465eace <|
  consChunk 288 0x800000000023a6864f78731f80000000008e8516af59052280000000001bcb4ad615e037 <|
  consChunk 288 0x8000000000353b904acc2905800000000011334997c2a115800000000043d279551b3f39 <|
  consChunk 288 0x80000000001ca921e8216452800000000010c1117f8b7b79800000000015c1f1919e3a93 <|
  consChunk 288 0x80000000000845bd6e776a9a80000000001e99f4084c32b48000000000144206a7d78780 <|
  consChunk 288 0x8000000000000328c9708485800000000007801668c2e35f80000000000dc3d5625ad37a <|
  0x8000000000035a345474a8a28000000000037b0218f5236d8000000000000001392379c5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6982` pass. -/
theorem node6982_first : firstCheck 6982 node6982 = true := by
  cega

/-- The fields `13` to `24` of the node `6982` pass. -/
theorem node6982_second : fieldsCheck 13 12 6982 node6982 = true := by
  cega

/-- The stored value of the node `6983`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6983 : ℕ :=
  consChunk 288 0x8000000000001134baa070ad80000000000011867fe155227fffffffffffee1ded2019d0 <|
  consChunk 288 0x800000000000044f4a70fda17ffffffffffff588ecc8481b7ffffffffffffa98b6b60169 <|
  consChunk 288 0x7ffffffffffffbc5776aae5a7fffffffffffff8618f5c0d77ffffffffffffa34f7688978 <|
  consChunk 288 0x7ffffffffffffd7db9ad790d7ffffffffffffb2b08a34cbd80000000000001afe21635d5 <|
  consChunk 288 0x7ffffffffffffce0302be7f37fffffffffffffbc9a55523a80000000000001a0bc3b5302 <|
  consChunk 288 0x7fffffffffffffc7aa8b334280000000000000259ca41a4d80000000000001d781c3756e <|
  consChunk 288 0x7ffffffffffffdf02981d6438000000000000273859a85c6800000000000001b9400e27c <|
  consChunk 288 0x7ffffffffffffe85993c2fa080000000000000fa6180ccd28000000000000020017f0a38 <|
  consChunk 288 0x8000000042e4fa6ee233cdd7800000001581460cf6859e668000000000000058a4475dfa <|
  consChunk 288 0x8000000009ab6261e9cd9336800000000a8ea5cec8c6c2a6800000001a1be8f2c12095af <|
  consChunk 288 0x8000000000566f384a26b07580000000038d09277df8eeaa80000000044d4e1d541f96c9 <|
  consChunk 288 0x8000000000c6646a35f7cf0b800000000140e727b7d990478000000001bed871e3dd2bef <|
  consChunk 288 0x800000000024a8befc04ce33800000000092f4914ab8fda280000000001bf8260a7cf327 <|
  consChunk 288 0x800000000036b1c2ff87c498800000000011ba5f1eddfcc1800000000046bb68fa84c9fe <|
  consChunk 288 0x80000000001e15f43444d26c8000000000112ab70a7c69a780000000001657d6e6b82b62 <|
  consChunk 288 0x8000000000087975f1c1520e80000000001f5c5a25f1f7cd8000000000151169b031a815 <|
  consChunk 288 0x800000000000034561d77235800000000007a7697bf3335380000000000e62fa19555341 <|
  0x80000000000369d6ef6e772c8000000000038c9c034ffedd80000000000000013f8dd955

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6983` pass. -/
theorem node6983_first : firstCheck 6983 node6983 = true := by
  cega

/-- The fields `13` to `24` of the node `6983` pass. -/
theorem node6983_second : fieldsCheck 13 12 6983 node6983 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
