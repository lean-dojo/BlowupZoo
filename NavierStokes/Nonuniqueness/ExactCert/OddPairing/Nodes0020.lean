/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0008
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `160` to `167` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `160` to `167`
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

* `node0160` to `node0167`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0160_first`, `_second` to `node0167_first`, `_second`: the two tests of a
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

/-- The stored value of the node `160`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0160 : ℕ :=
  consChunk 288 0x8000000000000029ff7a60828000000000000035a3076de37fffffffffffffc9d5d5dd0a <|
  consChunk 288 0x8000000000000006062fac537fffffffffffffefd9f4b2307fffffffffffffe3e9cc59d1 <|
  consChunk 288 0x80000000000000088ff3abc57ffffffffffffffda97a17fa8000000000000002123cce63 <|
  consChunk 288 0x7ffffffffffffffa0f5789b0800000000000000b7192a8567ffffffffffffff475f31153 <|
  consChunk 288 0x80000000000000060c187031800000000000000372bcd4ea7ffffffffffffff549297b58 <|
  consChunk 288 0x80000000000000037fbfd4e07fffffffffffffff2e8e749080000000000000069a9325b3 <|
  consChunk 288 0x7ffffffffffffffe681b2558800000000000000006c287747ffffffffffffff938842f7e <|
  consChunk 288 0x7ffffffffffffff923fc54867fffffffffffffff9f5c897a7ffffffffffffffa68ad1a99 <|
  consChunk 288 0x80000000023fccbce5fbb84280000000024e8031ac4f250e7ffffffffffffffe5f48f75b <|
  consChunk 288 0x800000000038b7412854c0fa80000000009dc9c981e9c67b800000000165ddd16b09d4d5 <|
  consChunk 288 0x80000000000537f992be78c0800000000015e895040a401180000000001551727ea8a567 <|
  consChunk 288 0x80000000002bedcdc9bb5d788000000000346aed682fb83480000000002b21a73ec418ba <|
  consChunk 288 0x800000000019e4f29f120664800000000022c84486e5586680000000000a891c96a338e2 <|
  consChunk 288 0x8000000000088706ea81380e80000000000933c501cad14480000000000d9aa08301867c <|
  consChunk 288 0x800000000006273b9e34461180000000000ecfeb7b6770c38000000000046679315025eb <|
  consChunk 288 0x8000000000027db28a388fb4800000000015b09b9b0e35628000000000042c72bebafad3 <|
  consChunk 288 0x8000000000000000157c08fd80000000000355369fc1c5f480000000001b9cc818dfd847 <|
  0x8000000000003ca228ce97438000000000003d42a78c770f8000000000000000016d6a15

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `160` pass. -/
theorem node0160_first : firstCheck 160 node0160 = true := by
  cega

/-- The fields `13` to `24` of the node `160` pass. -/
theorem node0160_second : fieldsCheck 13 12 160 node0160 = true := by
  cega

/-- The stored value of the node `161`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0161 : ℕ :=
  consChunk 288 0x800000000000002a186358728000000000000035ee17cedc7fffffffffffffc977bf1825 <|
  consChunk 288 0x8000000000000005b289c53c7ffffffffffffff015b3876f7fffffffffffffe400b57ba6 <|
  consChunk 288 0x8000000000000008de4735df7ffffffffffffffd89cf767c800000000000000269720255 <|
  consChunk 288 0x7ffffffffffffffa0dc6c71a800000000000000b82e34bdf7ffffffffffffff441ee1584 <|
  consChunk 288 0x8000000000000005d7e755f480000000000000035192998d7ffffffffffffff55ed7d913 <|
  consChunk 288 0x8000000000000003469c0b907fffffffffffffff6b7ea81d8000000000000006940b75dc <|
  consChunk 288 0x7ffffffffffffffe953f4be980000000000000005975b5277ffffffffffffff92bf4d729 <|
  consChunk 288 0x7ffffffffffffff90cb34b3a7fffffffffffffffda6dc8e17ffffffffffffffa307b9fd3 <|
  consChunk 288 0x800000000242bd5d7f6e697180000000025323580005ee6c7ffffffffffffffe2ce32b24 <|
  consChunk 288 0x8000000000371041a3d25d2180000000009bcd0d9028e4cb80000000016558fe652f6055 <|
  consChunk 288 0x80000000000567add1dacd9f800000000016a08ca008b05e800000000014e6a7ad89798e <|
  consChunk 288 0x80000000002bcdca75499a2f8000000000352266d242e56780000000002c6236e7c24060 <|
  consChunk 288 0x80000000001a0b58558c0d76800000000021df91cbd82b1180000000000a5f93ff31f878 <|
  consChunk 288 0x80000000000858bc28a467d78000000000092178f52e6d5980000000000cd0cce7692da6 <|
  consChunk 288 0x8000000000066ab6c6f17cf680000000000f126fa4581c3e80000000000449c31258319d <|
  consChunk 288 0x8000000000029b5f30b776648000000000168c1f7dc1c52280000000000441054de433eb <|
  consChunk 288 0x800000000000000015a601008000000000038ec1c1cd188880000000001bf51bf3de9669 <|
  0x8000000000003cfcaa9e67268000000000003d9d9429350c8000000000000000016f70fc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `161` pass. -/
theorem node0161_first : firstCheck 161 node0161 = true := by
  cega

/-- The fields `13` to `24` of the node `161` pass. -/
theorem node0161_second : fieldsCheck 13 12 161 node0161 = true := by
  cega

/-- The stored value of the node `162`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0162 : ℕ :=
  consChunk 288 0x800000000000002a2f3981e880000000000000363761ec657fffffffffffffc91b147cf5 <|
  consChunk 288 0x80000000000000055da429ad7ffffffffffffff0533cb9db7fffffffffffffe419a95e0e <|
  consChunk 288 0x80000000000000092bed6ed67ffffffffffffffd6a2639428000000000000002c10cf569 <|
  consChunk 288 0x7ffffffffffffffa0db1fca2800000000000000b922137b47ffffffffffffff40f892b8b <|
  consChunk 288 0x8000000000000005a1baca26800000000000000330782ff57ffffffffffffff576e9a147 <|
  consChunk 288 0x80000000000000030c29427d7fffffffffffffffa90887a880000000000000068c3572f9 <|
  consChunk 288 0x7ffffffffffffffec2cec5aa8000000000000000ac370d107ffffffffffffff920625e1c <|
  consChunk 288 0x7ffffffffffffff8f82bb38c800000000000000014f5f1a47ffffffffffffff9fa0dc1fa <|
  consChunk 288 0x80000000024599acd811f05f800000000257ba34338137507ffffffffffffffdfbdd7df7 <|
  consChunk 288 0x8000000000356ebb33fb3b12800000000099c743153542d3800000000164beeb535e0752 <|
  consChunk 288 0x80000000000598d9e1b9f01280000000001766445f90d3a18000000000148b61e2050925 <|
  consChunk 288 0x80000000002ba2524485f337800000000035d1402f7bbcd480000000002da623aaffb128 <|
  consChunk 288 0x80000000001a334f7fd24962800000000020efe9ceff292180000000000a32fb09451b69 <|
  consChunk 288 0x800000000008332eab6e8db08000000000090d35a00ef75480000000000c0c9cdb4ba030 <|
  consChunk 288 0x800000000006bc7afdd13e1080000000000f53ad644d476880000000000435ac2a3f6d97 <|
  consChunk 288 0x800000000002bddb766714b380000000001764cebe733b5080000000000458d979c8e1b5 <|
  consChunk 288 0x800000000000000015cfc50a800000000003c942b96be41680000000001c3e93807afff5 <|
  0x8000000000003d55664bf09c8000000000003df6b7208bd2800000000000000001717619

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `162` pass. -/
theorem node0162_first : firstCheck 162 node0162 = true := by
  cega

/-- The fields `13` to `24` of the node `162` pass. -/
theorem node0162_second : fieldsCheck 13 12 162 node0162 = true := by
  cega

/-- The stored value of the node `163`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0163 : ℕ :=
  consChunk 288 0x800000000000002a43c44f4a80000000000000367ea783bf7fffffffffffffc8c013015a <|
  consChunk 288 0x80000000000000050765530b7ffffffffffffff092b2d9c37fffffffffffffe434d49273 <|
  consChunk 288 0x800000000000000978f155077ffffffffffffffd4a7948518000000000000003191e0580 <|
  consChunk 288 0x7ffffffffffffffa0f10ac72800000000000000b9f56f5e67ffffffffffffff3debb542e <|
  consChunk 288 0x800000000000000569aca3ad80000000000000030f7526b37ffffffffffffff5914d295e <|
  consChunk 288 0x8000000000000002d084628f7fffffffffffffffe711b2af80000000000000068318d14d <|
  consChunk 288 0x7ffffffffffffffef0b401978000000000000000fedc753a7ffffffffffffff915d34a3b <|
  consChunk 288 0x7ffffffffffffff8e67d243480000000000000004ed7d3957ffffffffffffff9c5875497 <|
  consChunk 288 0x80000000024860af4b9a1b1b80000000025c43b1704780ac7ffffffffffffffdcc5194d6 <|
  consChunk 288 0x800000000033d3b85aad41f7800000000097b8fa4a8d65958000000001640f57ad45fe2c <|
  consChunk 288 0x800000000005cb8f45f5bbe98000000000183a59bb1f0d8d80000000001440b4d29dde62 <|
  consChunk 288 0x80000000002b6bce627ce3a6800000000036779bfcb2e29a80000000002eeda26897704d <|
  consChunk 288 0x80000000001a5cba9ebc2d9380000000001ffa2ffcb6af9880000000000a038848a33fbe <|
  consChunk 288 0x80000000000816907c7188ef800000000008f713e813bc3180000000000b4ee3e87f5aa1 <|
  consChunk 288 0x8000000000071bd25161178380000000000f939c0d5de1de8000000000042a490e78c72d <|
  consChunk 288 0x800000000002e4b557609028800000000018395f48a2d72780000000000473cbbb26afb6 <|
  consChunk 288 0x800000000000000015f9541480000000000404351d6df23a80000000001c78929f9b5da2 <|
  0x8000000000003dac0909abd78000000000003e4dbed5779f800000000000000001737966

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `163` pass. -/
theorem node0163_first : firstCheck 163 node0163 = true := by
  cega

/-- The fields `13` to `24` of the node `163` pass. -/
theorem node0163_second : fieldsCheck 13 12 163 node0163 = true := by
  cega

/-- The stored value of the node `164`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0164 : ℕ :=
  consChunk 288 0x800000000000002a55f79bf28000000000000036c3d8cf827fffffffffffffc866cadd3d <|
  consChunk 288 0x8000000000000004afd27c9f7ffffffffffffff0d41672c07fffffffffffffe4523d70cd <|
  consChunk 288 0x8000000000000009c546c1907ffffffffffffffd2acc999e8000000000000003719b92b8 <|
  consChunk 288 0x7ffffffffffffffa11e3685b800000000000000baa802aa47ffffffffffffff3af8ef55f <|
  consChunk 288 0x80000000000000052fcc34978000000000000002ee8f2e337ffffffffffffff5adfcec82 <|
  consChunk 288 0x800000000000000293c3a13c80000000000000002587146e800000000000000678ba8146 <|
  consChunk 288 0x7fffffffffffffff1edbc8778000000000000001514388917ffffffffffffff90c4bbc9e <|
  consChunk 288 0x7ffffffffffffff8d7b9c272800000000000000087f96b487ffffffffffffff993059be8 <|
  consChunk 288 0x80000000024b1395a9f1b29b800000000260c0e2beb4cb9d7ffffffffffffffd9e55e961 <|
  consChunk 288 0x8000000000324025eb054f9e800000000095a3508e82baef8000000001634b7908a5c897 <|
  consChunk 288 0x800000000005ffbd853a313b8000000000191c9b0cb125ea80000000001407169a5e118a <|
  consChunk 288 0x80000000002b2a2de321712b80000000003714d9802afcd680000000003037f9fde2af69 <|
  consChunk 288 0x80000000001a877ee1d9b46080000000001efefb3d8402cc800000000009d1551254880c <|
  consChunk 288 0x8000000000080304c79e50da800000000008df2bc64b797980000000000a985517808826 <|
  consChunk 288 0x8000000000078811247bd17a80000000000fd23371c74dfd80000000000427b5d1a593dd <|
  consChunk 288 0x8000000000030f7eb44d399280000000001908a9282ee2e280000000000491bc8c9839c4 <|
  consChunk 288 0x80000000000000001622ad1f8000000000043f1f524f929f80000000001ca2a67298248b <|
  0x8000000000003e00b8047d988000000000003ea2cfda2e0f800000000000000001757adc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `164` pass. -/
theorem node0164_first : firstCheck 164 node0164 = true := by
  cega

/-- The fields `13` to `24` of the node `164` pass. -/
theorem node0164_second : fieldsCheck 13 12 164 node0164 = true := by
  cega

/-- The stored value of the node `165`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0165 : ℕ :=
  consChunk 288 0x800000000000002a65f6797980000000000000370717b4ac7fffffffffffffc80f1c6342 <|
  consChunk 288 0x80000000000000045710eb497ffffffffffffff117445f837fffffffffffffe471c1ef7f <|
  consChunk 288 0x800000000000000a10c9cfc47ffffffffffffffd0b2d77588000000000000003ca611edf <|
  consChunk 288 0x7ffffffffffffffa1633e247800000000000000bb38961f77ffffffffffffff382223402 <|
  consChunk 288 0x8000000000000004f41e22178000000000000002cdc99c597ffffffffffffff5ccffa446 <|
  consChunk 288 0x800000000000000255f6a3fc8000000000000000645d4ba380000000000000066d1d099f <|
  consChunk 288 0x7fffffffffffffff4d34dead8000000000000001a351c2997ffffffffffffff903cce569 <|
  consChunk 288 0x7ffffffffffffff8cbedc0238000000000000000c04397eb7ffffffffffffff9629ed271 <|
  consChunk 288 0x80000000024db57cb6f9768a80000000026534ca2e3caa137ffffffffffffffd71fe03ed <|
  consChunk 288 0x800000000030b4af4f06a85480000000009387c1851a510680000000016275be9024c408 <|
  consChunk 288 0x8000000000063531824336ec80000000001a0bfd8335948e800000000013de4763692164 <|
  consChunk 288 0x80000000002adcf439fae9a8800000000037a7a169c8affb80000000003183862f7891a1 <|
  consChunk 288 0x80000000001ab384861f9b7e80000000001dfea5e33b15b98000000000099c648d14617c <|
  consChunk 288 0x800000000007f8a40600f4c5800000000008c59812b7d6a2800000000009e98ff5053403 <|
  consChunk 288 0x800000000008009da9d0d6288000000000100f6c1c8cbc5a8000000000042e1ef2e79d48 <|
  consChunk 288 0x8000000000033dcfc66a7c05800000000019d1a8dad0325a800000000004b2931a061e08 <|
  consChunk 288 0x8000000000000000164bcf3480000000000479938681062680000000001cbc85718db290 <|
  0x8000000000003e5400b9d61f8000000000003ef677a739f2800000000000000001777a73

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `165` pass. -/
theorem node0165_first : firstCheck 165 node0165 = true := by
  cega

/-- The fields `13` to `24` of the node `165` pass. -/
theorem node0165_second : fieldsCheck 13 12 165 node0165 = true := by
  cega

/-- The stored value of the node `166`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0166 : ℕ :=
  consChunk 288 0x800000000000002a740bb25c800000000000003748b0198d7fffffffffffffc7b8bf4e49 <|
  consChunk 288 0x8000000000000003fd603aa87ffffffffffffff15bfbe2447fffffffffffffe4931e4647 <|
  consChunk 288 0x800000000000000a5b4380a37ffffffffffffffcebb0baca800000000000000423344c71 <|
  consChunk 288 0x7ffffffffffffffa1c12e34a800000000000000bba534c1e7ffffffffffffff356a2e3c1 <|
  consChunk 288 0x8000000000000004b69ebb3c8000000000000002ad256e1f7ffffffffffffff5ee658873 <|
  consChunk 288 0x8000000000000002172830138000000000000000a38f529d8000000000000006604181ae <|
  consChunk 288 0x7fffffffffffffff7baf34cb8000000000000001f4f2ef457ffffffffffffff8fc550f7b <|
  consChunk 288 0x7ffffffffffffff8c31fd94f8000000000000000f7a14a627ffffffffffffff934631068 <|
  consChunk 288 0x8000000002504ab91f8f3263800000000269a3ac0c634d577ffffffffffffffd475b243b <|
  consChunk 288 0x80000000002f31a62d51cad180000000009167df93cc9af58000000001619149898141ce <|
  consChunk 288 0x8000000000066b9c3afb272580000000001b06c0d14a825d800000000013c55e59e19c30 <|
  consChunk 288 0x80000000002a836090e006718000000000382e1b605dc3a3800000000032cded70e09266 <|
  consChunk 288 0x80000000001ae0b6775c6dfc80000000001cf96aefbe390680000000000964aff86de338 <|
  consChunk 288 0x800000000007f77fda7868a4800000000008aa799d127f42800000000009432f4a3ee020 <|
  consChunk 288 0x80000000000884ee0145a9d98000000000104b3f8cdc47278000000000043dc2f8a92341 <|
  consChunk 288 0x8000000000036f46d87d1ba080000000001a9379b85b195e800000000004d63cfb716f76 <|
  consChunk 288 0x80000000000000001674b966800000000004b32e8b3ed79a80000000001cc60b120dd0e3 <|
  0x8000000000003ea6b7ad769a8000000000003f498abb8dcf800000000000000001797823

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `166` pass. -/
theorem node0166_first : firstCheck 166 node0166 = true := by
  cega

/-- The fields `13` to `24` of the node `166` pass. -/
theorem node0166_second : fieldsCheck 13 12 166 node0166 = true := by
  cega

/-- The stored value of the node `167`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0167 : ℕ :=
  consChunk 288 0x800000000000002a8099918580000000000000378906fe987fffffffffffffc76352ff04 <|
  consChunk 288 0x8000000000000003a30ee1a37ffffffffffffff1a1eb3b137fffffffffffffe4b5faf96d <|
  consChunk 288 0x800000000000000aa472a0a07ffffffffffffffccc6f5b2380000000000000047bceb07d <|
  consChunk 288 0x7ffffffffffffffa23949796800000000000000bbeb8b9977ffffffffffffff32d46e80f <|
  consChunk 288 0x800000000000000477464e9680000000000000028ca1c8087ffffffffffffff612434b84 <|
  consChunk 288 0x8000000000000001d76108808000000000000000e31bb0fd80000000000000065228f520 <|
  consChunk 288 0x7fffffffffffffffaa3ad6228000000000000002461636e17ffffffffffffff8f5e042d1 <|
  consChunk 288 0x7ffffffffffffff8bd52b55480000000000000012dfe5e0a7ffffffffffffff9085e61d8 <|
  consChunk 288 0x800000000252d7da2198a8c680000000026e12163521b1847ffffffffffffffd1e7d3187 <|
  consChunk 288 0x80000000002db6fdb85394a480000000008f45068e0b76c0800000000160a13bf2ee0bae <|
  consChunk 288 0x800000000006a29fa57bb93180000000001c0aba753a3368800000000013bafba07939cb <|
  consChunk 288 0x80000000002a1ca4d9e3f834800000000038a640c377f8c7800000000034147ea4969f72 <|
  consChunk 288 0x80000000001b0f014ae34ee080000000001bef895561e1478000000000092a351b3a526e <|
  consChunk 288 0x800000000007ffa55d682aca8000000000088df8c37c0d5e800000000008a5d5483757ee <|
  consChunk 288 0x800000000009147d3aafdd8b80000000001085a86ab2c5a180000000000456ebe285b5c1 <|
  consChunk 288 0x800000000003a3859985914780000000001b4d4a0142d3ba800000000004fcab1818c335 <|
  consChunk 288 0x8000000000000000169d6acc800000000004eb951dd49f7280000000001cbf3035de04d8 <|
  0x8000000000003ef9c7b53d798000000000003f9cf3e8444b8000000000000000017b73e4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `167` pass. -/
theorem node0167_first : firstCheck 167 node0167 = true := by
  cega

/-- The fields `13` to `24` of the node `167` pass. -/
theorem node0167_second : fieldsCheck 13 12 167 node0167 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
