/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0469
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3848` to `3855` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3848` to `3855`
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

* `node3848` to `node3855`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3848_first`, `_second` to `node3855_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3848`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3848 : ℕ :=
  consChunk 288 0x7ffffffffffffcca623cf5fe7ffffffffffffc5a4c2f327380000000000003a329aceb8e <|
  consChunk 288 0x7ffffffffffffe645d35001380000000000001fcf517e91b800000000000027ec4931a3a <|
  consChunk 288 0x80000000000000f49d5a7fcf7fffffffffffff995efef86a8000000000000134e2bd4cfa <|
  consChunk 288 0x7fffffffffffffb93e33b7398000000000000082cf6530bf7fffffffffffff49057e97d7 <|
  consChunk 288 0x8000000000000059fae88595800000000000004f744fcc317fffffffffffff9f3107aeca <|
  consChunk 288 0x80000000000000188e4b57ec7fffffffffffffa74b5aa7707fffffffffffffe7061e34a7 <|
  consChunk 288 0x8000000000000013965f757b7fffffffffffffcda336335c800000000000004035d57389 <|
  consChunk 288 0x80000000000000260aa5440f800000000000000c34fca335800000000000003743013d8e <|
  consChunk 288 0x80000003ea0622b667d0e7df80000003cbf250d5a491b7e47ffffffffffffff85e9a3fce <|
  consChunk 288 0x800000016a5192509a1cc899800000021163f048c94ed3e180000003311130318bca7a58 <|
  consChunk 288 0x8000000011ab4b6bd0fa1b34800000009bc265dc847f9d4980000000ff8fb81d8c377115 <|
  consChunk 288 0x800000001fe90fcf350fa793800000003e18dc8b1af7f6818000000068a021ea00e02e45 <|
  consChunk 288 0x8000000005c1e091e29fc2b280000000113f673e74361e01800000000a3c748e86fffefc <|
  consChunk 288 0x800000000a0c83e5d6bc8cc48000000000d2636d9b63b2c7800000000d078d5766366749 <|
  consChunk 288 0x8000000003de0a2a254ec42b80000000053174c37ca60e228000000001c54f22afbd9540 <|
  consChunk 288 0x80000000006eb0f0d547926b800000000481be089c5b957f8000000000a1799abbc81e8e <|
  consChunk 288 0x800000000000000016c5e28580000000004eea64b4de072f800000000279c702d2d8f382 <|
  0x800000000006b81dd73f4789800000000006b765b24386f58000000000000000017d6daf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3848` pass. -/
theorem node3848_first : firstCheck 3848 node3848 = true := by
  cega

/-- The fields `13` to `24` of the node `3848` pass. -/
theorem node3848_second : fieldsCheck 13 12 3848 node3848 = true := by
  cega

/-- The stored value of the node `3849`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3849 : ℕ :=
  consChunk 288 0x7ffffffffffffccab5210d917ffffffffffffc5b3fd7d44380000000000003a1eb3c3038 <|
  consChunk 288 0x7ffffffffffffe63a4d1fc1780000000000001fd84b2c248800000000000027effefcc6b <|
  consChunk 288 0x80000000000000f54ba36f0d7fffffffffffff991cc4956a80000000000001359cb1c0ce <|
  consChunk 288 0x7fffffffffffffb8f4b157848000000000000083392df52b7fffffffffffff4871c40ac9 <|
  consChunk 288 0x800000000000005a3b3dca77800000000000004f3b65eb0d7fffffffffffff9ee08f5c0e <|
  consChunk 288 0x8000000000000018b7a9fac47fffffffffffffa71d68ba0f7fffffffffffffe725fbb738 <|
  consChunk 288 0x8000000000000013b34b83907fffffffffffffcd6d26ef158000000000000040686b5fee <|
  consChunk 288 0x80000000000000264a2c9433800000000000000c58cbddff80000000000000378f2d98e8 <|
  consChunk 288 0x80000003e5a07f5305dab78880000003c787b78038b6a0fb7ffffffffffffff8345bafc7 <|
  consChunk 288 0x800000016913044cf51a2a5c800000020f61d965f25b0b10800000032db3ab316e00717d <|
  consChunk 288 0x8000000011a246d5c7458e9c800000009b6580b5e1cbb57080000000fecca1b7fccef7f7 <|
  consChunk 288 0x800000001ff70bf7ea427307800000003e1ac4174147a2d580000000687d1e463f1e3f79 <|
  consChunk 288 0x8000000005b9b82f3d0d367a800000001151f5f1ded7a353800000000a450b01cf49f371 <|
  consChunk 288 0x800000000a0fc3048b627b9b8000000000d2b5f10b399718800000000d166da5cac3d093 <|
  consChunk 288 0x8000000003e5990153f3e5c780000000052e1574a9bdcd038000000001cd59adfab3d0ab <|
  consChunk 288 0x80000000006dfbf31f88674e8000000004841f97bdc1bf168000000000a09a8dcd882086 <|
  consChunk 288 0x8000000000000000169d6acc80000000004ea868ce8d54038000000002789501c1376129 <|
  0x800000000006af239fabdf13800000000006ae6be06215a58000000000000000017b73e4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3849` pass. -/
theorem node3849_first : firstCheck 3849 node3849 = true := by
  cega

/-- The fields `13` to `24` of the node `3849` pass. -/
theorem node3849_second : fieldsCheck 13 12 3849 node3849 = true := by
  cega

/-- The stored value of the node `3850`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3850 : ℕ :=
  consChunk 288 0x7ffffffffffffccb246539c17ffffffffffffc5c524f3b1180000000000003a08ee11ea7 <|
  consChunk 288 0x7ffffffffffffe62fb940d6280000000000001fe0190df8b800000000000027f244fb9a5 <|
  consChunk 288 0x80000000000000f5f1738ccc7fffffffffffff98de2ebfb080000000000001364b7d729d <|
  consChunk 288 0x7fffffffffffffb8ad69c97a80000000000000839ed9539f7fffffffffffff47e417e271 <|
  consChunk 288 0x800000000000005a78cf5e45800000000000004eff8ebf0e7fffffffffffff9e92f390ab <|
  consChunk 288 0x8000000000000018e12389f67fffffffffffffa6f2d3f9bb7fffffffffffffe7479326ef <|
  consChunk 288 0x8000000000000013ce2bfa697fffffffffffffcd3817dc0f800000000000004097a3e0bc <|
  consChunk 288 0x800000000000002689981b8c800000000000000c7aba6ada8000000000000037d9fc6629 <|
  consChunk 288 0x80000003e1335bff72a922df80000003c315dd4353c1c0417ffffffffffffff80ba28988 <|
  consChunk 288 0x8000000167d1437551dac1f0800000020d5ba52cbf6ae473800000032a500e0319a179b6 <|
  consChunk 288 0x800000001198f4957461eb25800000009b063ff52e14617280000000fe06b0d4f62bd646 <|
  consChunk 288 0x8000000020041994241d1128800000003e1b03af50c6ec27800000006857eac1166b93f9 <|
  consChunk 288 0x8000000005b17df5e72c9562800000001164164a7032adb0800000000a4d52b4b3348599 <|
  consChunk 288 0x800000000a12f1e873f42da88000000000d30f4b899fd91a800000000d25212eba31d394 <|
  consChunk 288 0x8000000003ed5a548b0d11e880000000052ab39ba13b40f68000000001d581a9c45b5b41 <|
  consChunk 288 0x80000000006d3dbcbb5de926800000000486c91f0520cede80000000009fbe0e2ad9c891 <|
  consChunk 288 0x80000000000000001674b96680000000004e56c839d241ee800000000277ad8cebc6e62b <|
  0x800000000006a62275b4668b800000000006a56b1f603984800000000000000001797823

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3850` pass. -/
theorem node3850_first : firstCheck 3850 node3850 = true := by
  cega

/-- The fields `13` to `24` of the node `3850` pass. -/
theorem node3850_second : fieldsCheck 13 12 3850 node3850 = true := by
  cega

/-- The stored value of the node `3851`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3851 : ℕ :=
  consChunk 288 0x7ffffffffffffccbafa1f6867ffffffffffffc5d831f1d93800000000000039f15125d14 <|
  consChunk 288 0x7ffffffffffffe626147bde280000000000001fe6bf152bd800000000000027f32028911 <|
  consChunk 288 0x80000000000000f68eedabc97fffffffffffff98a32fc5ff8000000000000136ef489d43 <|
  consChunk 288 0x7fffffffffffffb8684fa4518000000000000084007e7f447fffffffffffff475c5cc228 <|
  consChunk 288 0x800000000000005ab3acc745800000000000004ec0d446a37fffffffffffff9e48219880 <|
  consChunk 288 0x80000000000000190abdafa27fffffffffffffa6cb9219767fffffffffffffe76ae4abdd <|
  consChunk 288 0x8000000000000013e6fc7b097fffffffffffffcd0404ed918000000000000040c37fdc78 <|
  consChunk 288 0x8000000000000026c8e378d9800000000000000c9ac126938000000000000038236a834f <|
  consChunk 288 0x80000003dcbf1008c04d9d2280000003be9d133359a0534e7ffffffffffffff7e479abfc <|
  consChunk 288 0x80000001668c8568ff95424f800000020b51938ecc3ede2c8000000326e6aaad269d5c0d <|
  consChunk 288 0x80000000118f586374b35318800000009aa4c37f99fc735b80000000fd3e12f38255cdb1 <|
  consChunk 288 0x8000000020103af292e22670800000003e19a5c583fbcd308000000068309d30d1d4cea7 <|
  consChunk 288 0x8000000005a931968d9c69e1800000001175c619eb625cc4800000000a554b7211016949 <|
  consChunk 288 0x800000000a160f016f692a028000000000d36e2c3f3e570a800000000d33a52dac35bb2d <|
  consChunk 288 0x8000000003f54c1c79b27d308000000005274e5885226fac8000000001ddc511edee0806 <|
  consChunk 288 0x80000000006c76e738dd847f800000000489b875c8b7a53580000000009ee45bf057d003 <|
  consChunk 288 0x8000000000000000164bcf3480000000004df5bc550b62ad8000000002770fef7093a91b <|
  0x8000000000069d1b291621178000000000069c643ef5deb0800000000000000001777a73

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3851` pass. -/
theorem node3851_first : firstCheck 3851 node3851 = true := by
  cega

/-- The fields `13` to `24` of the node `3851` pass. -/
theorem node3851_second : fieldsCheck 13 12 3851 node3851 = true := by
  cega

/-- The stored value of the node `3852`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3852 : ℕ :=
  consChunk 288 0x7ffffffffffffccc5671a1d57ffffffffffffc5ed1d39e39800000000000039d7e440d51 <|
  consChunk 288 0x7ffffffffffffe61d5b9df9280000000000001fec4128172800000000000027f2956b107 <|
  consChunk 288 0x80000000000000f72434ebfc7fffffffffffff986bb9e5d68000000000000137883b86f8 <|
  consChunk 288 0x7fffffffffffffb825550dfa80000000000000845e35378b7fffffffffffff46da74cc0f <|
  consChunk 288 0x800000000000005aebe60647800000000000004e7f3fe7ed7fffffffffffff9e00061ec8 <|
  consChunk 288 0x8000000000000019347ead827fffffffffffffa6a798e4947fffffffffffffe78ff1217d <|
  consChunk 288 0x8000000000000013fdb82d637fffffffffffffccd0ea0a468000000000000040ebff9997 <|
  consChunk 288 0x80000000000000270808eb91800000000000000cb8d8c2b580000000000000386b74088d <|
  consChunk 288 0x80000003d844064c97aeb52a80000003ba1dbc76566472697ffffffffffffff7beebdcd9 <|
  consChunk 288 0x8000000165450a2830a019ae800000020943f190af28b517800000032377e4de8b3e3448 <|
  consChunk 288 0x80000000118576be71396feb800000009a4131848c054ade80000000fc72fe2f79ab43dd <|
  consChunk 288 0x80000000201b74901e5bdb14800000003e16b881df34f1838000000068075092202a4908 <|
  consChunk 288 0x8000000005a0d2c0526b75b380000000118704880fc3bb9a800000000a5cf5ce145a599e <|
  consChunk 288 0x800000000a19192694abe6de8000000000d3d1364ff8d436800000000d41f7c33738ac6b <|
  consChunk 288 0x8000000003fd6c8bf1ac4cf4800000000523e4c1b4980d2c8000000001e6220816fb615d <|
  consChunk 288 0x80000000006ba800255a1ff280000000048ceb888b8fa9a780000000009e0d9c0954070b <|
  consChunk 288 0x80000000000000001622ad1f80000000004d85802c0156ad800000000276bb61164732ec <|
  0x800000000006940eb494f2f3800000000006935839e19a2a800000000000000001757adc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3852` pass. -/
theorem node3852_first : firstCheck 3852 node3852 = true := by
  cega

/-- The fields `13` to `24` of the node `3852` pass. -/
theorem node3852_second : fieldsCheck 13 12 3852 node3852 = true := by
  cega

/-- The stored value of the node `3853`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3853 : ℕ :=
  consChunk 288 0x7ffffffffffffccd1885bd4c7ffffffffffffc603e119915800000000000039bcad25173 <|
  consChunk 288 0x7ffffffffffffe6158c6335780000000000001ff0a21ef80800000000000027f0a87357b <|
  consChunk 288 0x80000000000000f7b16199377fffffffffffff9837c39eed800000000000013816721991 <|
  consChunk 288 0x7fffffffffffffb7e47042ca8000000000000084b80e68587fffffffffffff465e4b12a6 <|
  consChunk 288 0x800000000000005b21863ad3800000000000004e3ad988a27fffffffffffff9dba935382 <|
  consChunk 288 0x80000000000000195e69f53e7fffffffffffffa686e1e5637fffffffffffffe7b6b89b53 <|
  consChunk 288 0x8000000000000014125ad6c87fffffffffffffcc9ec6be0780000000000000411121a844 <|
  consChunk 288 0x800000000000002746ff5e23800000000000000cd4fb03b88000000000000038b2117934 <|
  consChunk 288 0x80000003d3c29f2010fb4abd80000003b5983264826253b37ffffffffffffff79b02c404 <|
  consChunk 288 0x8000000163fb0c97ad5c4aa58000000207330528a28f1a718000000320041670a072a006 <|
  consChunk 288 0x80000000117b53fa01fb3c1d8000000099dbae6ed905ceb180000000fba5a52caf56db79 <|
  consChunk 288 0x800000002025cb3a35b1eb93800000003e124a2546c6b6e68000000067dc1f3911d3e236 <|
  consChunk 288 0x80000000059861286290ac15800000001197d119ec18c0b7800000000a6452899e93de8a <|
  consChunk 288 0x800000000a1c0f24a9acd1948000000000d437373dbe6c00800000000d50174095ca802c <|
  consChunk 288 0x800000000405b9e5759328a380000000052075ec292a29198000000001ee96de0ec5f42f <|
  consChunk 288 0x80000000006ad1b64b983a71800000000490602c4ab6818480000000009d3a0bea6d1dbd <|
  consChunk 288 0x800000000000000015f9541480000000004d066bf7a589ae800000000276aef734a4ce44 <|
  0x8000000000068afdff2f5dbb8000000000068a47f71c9649800000000000000001737966

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3853` pass. -/
theorem node3853_first : firstCheck 3853 node3853 = true := by
  cega

/-- The fields `13` to `24` of the node `3853` pass. -/
theorem node3853_second : fieldsCheck 13 12 3853 node3853 = true := by
  cega

/-- The stored value of the node `3854`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3854 : ℕ :=
  consChunk 288 0x7ffffffffffffccdf5b6c37a7ffffffffffffc61c7a7267e8000000000000399faf16ef8 <|
  consChunk 288 0x7ffffffffffffe60ea629a1380000000000001ff3e2ff91f800000000000027ed5adf384 <|
  consChunk 288 0x80000000000000f8367881fb7fffffffffffff98074b0cdd800000000000013899f25237 <|
  consChunk 288 0x7fffffffffffffb7a59f2f0b80000000000000850e0e571c7fffffffffffff45e7db02db <|
  consChunk 288 0x800000000000005b548f6785800000000000004df3a705457fffffffffffff9d77c5ce30 <|
  consChunk 288 0x8000000000000019887d5d877fffffffffffffa6696d28e07fffffffffffffe7df390f1c <|
  consChunk 288 0x800000000000001424e1e26d7fffffffffffffcc6da120e3800000000000004132e23e2f <|
  consChunk 288 0x800000000000002785b90a5b800000000000000cef23e2438000000000000038f735b466 <|
  consChunk 288 0x80000003cf3b14a92c6af82780000003b10caaf6be4566797ffffffffffffff778c5ffa2 <|
  consChunk 288 0x8000000162aeb41bea0fe01380000002051efaaa432c25ef800000031c8b7623833a6971 <|
  consChunk 288 0x800000001170f356c416930e80000000997455356559c5e480000000fad62bbc434ae073 <|
  consChunk 288 0x80000000202f42243eca968a800000003e0c656d86f0e0af8000000067af1d29c7f819e8 <|
  consChunk 288 0x80000000058fdc90385349eb8000000011a82aa56a279180800000000a6b61ed397fe448 <|
  consChunk 288 0x800000000a1eef4f46251b8f8000000000d49f50ac2b6bae800000000d5e01671ef13f79 <|
  consChunk 288 0x80000000040e3249673050dc80000000051d00f2d43227068000000001f7220ff63c15bb <|
  consChunk 288 0x800000000069f502f3e8aa6180000000049413f1cf92bbcf80000000009c6a2f042ddfe7 <|
  consChunk 288 0x800000000000000015cfc50a80000000004c790fdb3fa53f800000000276e9959562938f <|
  0x80000000000681e9a88bc5bb80000000000681341647ca47800000000000000001717619

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3854` pass. -/
theorem node3854_first : firstCheck 3854 node3854 = true := by
  cega

/-- The fields `13` to `24` of the node `3854` pass. -/
theorem node3854_second : fieldsCheck 13 12 3854 node3854 = true := by
  cega

/-- The stored value of the node `3855`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3855 : ℕ :=
  consChunk 288 0x7ffffffffffffcceee0b29247ffffffffffffc636e92c61880000000000003980ea6f92b <|
  consChunk 288 0x7ffffffffffffe608aa466e680000000000001ff602a20fb800000000000027e8abd6ceb <|
  consChunk 288 0x80000000000000f8b366a47f7fffffffffffff97da578e1f800000000000013912a79839 <|
  consChunk 288 0x7fffffffffffffb768e9539f800000000000008560299e777fffffffffffff4577342d56 <|
  consChunk 288 0x800000000000005b84f840bd800000000000004da9ac248a7fffffffffffff9d37a72003 <|
  consChunk 288 0x8000000000000019b2af8f397fffffffffffffa64f4286c67fffffffffffffe8096d6ef9 <|
  consChunk 288 0x8000000000000014354d21de7fffffffffffffcc3d8751b88000000000000041513b274d <|
  consChunk 288 0x8000000000000027c42303f3800000000000000d07524fe380000000000000393acd1882 <|
  consChunk 288 0x80000003caad67b307b7474780000003ac7b2716328c99827ffffffffffffff7583a8485 <|
  consChunk 288 0x8000000161600a728429770d800000020307d7cf742ff0e580000003190e061917283c13 <|
  consChunk 288 0x80000000116656569b568a5e80000000990b31bb3d8f376980000000fa049eb99b244f09 <|
  consChunk 288 0x800000002037d95c38022bfc800000003e050ec5b67a80df80000000678053d710d13e7d <|
  consChunk 288 0x80000000058744c93261c71a8000000011b80e6c258672fa800000000a72233ff9fae9a3 <|
  consChunk 288 0x800000000a21b72ce6b7fb6d8000000000d5090c47a00d3c800000000d6bb2c5c8a6fb64 <|
  consChunk 288 0x800000000416d386ff2279ce80000000051984fb641d4ee08000000001ffc22eb52f359c <|
  consChunk 288 0x80000000006913450acdc4208000000004980402d63aafaf80000000009b9eeb25c1741d <|
  consChunk 288 0x800000000000000015a6010080000000004bde47491dad5380000000027769e2c056dbd5 <|
  0x80000000000678d1e8c3c2cb800000000006781ccf7743358000000000000000016f70fc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3855` pass. -/
theorem node3855_first : firstCheck 3855 node3855 = true := by
  cega

/-- The fields `13` to `24` of the node `3855` pass. -/
theorem node3855_second : fieldsCheck 13 12 3855 node3855 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
