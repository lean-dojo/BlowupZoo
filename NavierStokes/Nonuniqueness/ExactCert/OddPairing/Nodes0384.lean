/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0372
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3072` to `3079` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3072` to `3079`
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

* `node3072` to `node3079`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3072_first`, `_second` to `node3079_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3072`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3072 : ℕ :=
  consChunk 288 0x7fffffffffe5327a431a887f7fffffffffd47f38c60311cb80000000001b511ce49d497d <|
  consChunk 288 0x7ffffffffff4c466c860d6d78000000000105fcb9d5ef47b800000000010cbfdc127d2ee <|
  consChunk 288 0x8000000000075861913f19817ffffffffffc5bdb3be37e6f80000000000936301a336c7f <|
  consChunk 288 0x7ffffffffffe4aa0d24c5bc5800000000004a566211a902f7ffffffffffaa024c47efe15 <|
  consChunk 288 0x80000000000307032432e1a08000000000022891f74bbd397ffffffffffcfed492bfa2ad <|
  consChunk 288 0x800000000000c2480c71090d7ffffffffffd70f945b035757fffffffffffa10a0c21b7e7 <|
  consChunk 288 0x8000000000007d95b82819cd7ffffffffffe2ca3a5f2326d80000000000166ae000f40e3 <|
  consChunk 288 0x8000000000013061eb5e9ca08000000000004b368d643adc800000000001cb683994acd3 <|
  consChunk 288 0x800000bcc924fde2fc8b71008000005391e4a5c29e8ee6707ffffffffffff159778f622a <|
  consChunk 288 0x800000195c3c9d1bda1bb55c8000001a41e253229d2c7c7c800000401ee03d40c15e4660 <|
  consChunk 288 0x8000000138ec65b75e405441800000082fc49453b64ea8ec8000000b5418b78262046d0e <|
  consChunk 288 0x80000001f9c8db9c5bc313f380000002c8cdb1af88b5dffe80000004d6078074bdcb42bf <|
  consChunk 288 0x800000006c79a33a69c378a880000000e5efe4886795b4d6800000004063a8eac5c40d58 <|
  consChunk 288 0x8000000096e2b34d0f3a981580000000062ed2e9f01386c480000000d8f3d89849f9b75c <|
  consChunk 288 0x80000000532bdb88beaae282800000002dbc2ed30b67ff2c800000000f4865893f33a36a <|
  consChunk 288 0x80000000020202ec2dfa72628000000048c11d09644ac8fa8000000008cc49b78beacdb6 <|
  consChunk 288 0x8000000000005b719a72be1080000000007fbd9d67a3b5dc8000000024a63d38681f5152 <|
  0x8000000000721df694b4a66d80000000006c4ae3103d8da68000000000000009f2adb9b2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3072` pass. -/
theorem node3072_first : firstCheck 3072 node3072 = true := by
  cega

/-- The fields `13` to `24` of the node `3072` pass. -/
theorem node3072_second : fieldsCheck 13 12 3072 node3072 = true := by
  cega

/-- The stored value of the node `3073`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3073 : ℕ :=
  consChunk 288 0x7fffffffffe51c36be0b8b467fffffffffd485a2a960b8b980000000001b1ada22f14e5d <|
  consChunk 288 0x7ffffffffff4b4f1373a51f78000000000106069d6e0b9be800000000010da7b50685768 <|
  consChunk 288 0x8000000000076098d9236a667ffffffffffc531109c4ce07800000000009325a3b35cede <|
  consChunk 288 0x7ffffffffffe3daae0461f1c800000000004a47d249ff5087ffffffffffa9f4f21558d27 <|
  consChunk 288 0x80000000000305ea93299e508000000000022c7c816b9c057ffffffffffd017ab258f7e5 <|
  consChunk 288 0x800000000000c1eeb593fbb87ffffffffffd6bffeedadead7fffffffffffa717080f4886 <|
  consChunk 288 0x80000000000077ca37faaa8f7ffffffffffe301c5ad1dee38000000000016a0bb59df139 <|
  consChunk 288 0x8000000000012ea742d348b38000000000004f38b8a23300800000000001cf9febc1eef0 <|
  consChunk 288 0x800000c368ccb0ad2270fee08000005607105f78d4b4d5f07ffffffffffff2b642868e72 <|
  consChunk 288 0x8000001a44e51664426879ac8000001b47dc1864124c6620800000429efa39770ed63570 <|
  consChunk 288 0x8000000146b717ee3c603d988000000877753e68915927928000000bcb518bc0fe661db6 <|
  consChunk 288 0x800000020b6680125e7118a980000002e2a0072361f390488000000507c31fa87f809e67 <|
  consChunk 288 0x800000007125a01dad39dca680000000ed66405dafad37fb8000000044b67a4d167889ce <|
  consChunk 288 0x800000009d77410d016eb66b800000000628ad24cd1c630780000000e048bedaffe5f30a <|
  consChunk 288 0x80000000557a790411ad2ade800000002fd97ef842a740d2800000000fcec85aa7c52f7c <|
  consChunk 288 0x800000000225aecde32b88ee800000004c11adb5e28482268000000008cd346d5290ce0e <|
  consChunk 288 0x8000000000005c80a1d3265b80000000007eaa46d2cb059a8000000025c159749c4795dc <|
  0x800000000072c487d7eecc9f80000000006cf0b98560e4208000000000000009f81d41a8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3073` pass. -/
theorem node3073_first : firstCheck 3073 node3073 = true := by
  cega

/-- The fields `13` to `24` of the node `3073` pass. -/
theorem node3073_second : fieldsCheck 13 12 3073 node3073 = true := by
  cega

/-- The stored value of the node `3074`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3074 : ℕ :=
  consChunk 288 0x7fffffffffe51bbed748154e7fffffffffd4b1b8fde7bb2780000000001acb64359646f9 <|
  consChunk 288 0x7ffffffffff4aeae0f1682d8800000000010534a2bb16410800000000010dafa247407f9 <|
  consChunk 288 0x80000000000762bc72a3eb517ffffffffffc4d435246cbbf80000000000926bfe0372084 <|
  consChunk 288 0x7ffffffffffe31fca455a8ab8000000000049f931d079c907ffffffffffaa2e84cc0bd4e <|
  consChunk 288 0x8000000000030225b438a6dd8000000000022ea415d8342b7ffffffffffd068bb4e569b7 <|
  consChunk 288 0x800000000000c114a1da22b37ffffffffffd6919cc976b6c7fffffffffffad762aed6b2e <|
  consChunk 288 0x8000000000007198f2d7dbc07ffffffffffe353795966b4f8000000000016c49b3d39443 <|
  consChunk 288 0x8000000000012bf3b5c573b880000000000052e40bb7c601800000000001d2619d3ebd77 <|
  consChunk 288 0x800000c9be5d1e129577f6e08000005856dc76b844e9ccf07ffffffffffff4066a3ba1f2 <|
  consChunk 288 0x8000001b2434ebc6c2ed55948000001c44e071c3d089cecc800000450a3f47a3920767e0 <|
  consChunk 288 0x80000001542625615745c32380000008bc056983b12b770a8000000c3f04eb8e6d6e4414 <|
  consChunk 288 0x800000021c3b9adba919abab80000002fb756a4642cf537c8000000537ecba4477ed8bf0 <|
  consChunk 288 0x8000000075b2885af9fb575c80000000f489d982fdad4da2800000004910bb5fbcc19703 <|
  consChunk 288 0x80000000a3e1a6620251c8c0800000000620dbd7ed6112c680000000e741698c83e90332 <|
  consChunk 288 0x8000000057a210ec5e0facd28000000031ec1f4ad4886d608000000010521424ad393aae <|
  consChunk 288 0x8000000002495c6b1942e8d9800000004f4f069ee14f02ec8000000008cb1b0a0e260220 <|
  consChunk 288 0x8000000000005d7e5da3131480000000007dab3ef243a1f58000000026ce6d3d92449831 <|
  0x8000000000733018a0d9ccdd80000000006d5c4525cd951f8000000000000009fc461d74

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3074` pass. -/
theorem node3074_first : firstCheck 3074 node3074 = true := by
  cega

/-- The fields `13` to `24` of the node `3074` pass. -/
theorem node3074_second : fieldsCheck 13 12 3074 node3074 = true := by
  cega

/-- The stored value of the node `3075`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3075 : ℕ :=
  consChunk 288 0x7fffffffffe53163091c12427fffffffffd503cc24cdd72280000000001a62c9e64740db <|
  consChunk 288 0x7ffffffffff4b1c7de777685800000000010384bbf63c07a800000000010cd459de5164e <|
  consChunk 288 0x8000000000075eb33647f4997ffffffffffc4a8686660f2980000000000913548d5b80b7 <|
  consChunk 288 0x7ffffffffffe27ad3ed0552980000000000496a12b977d747ffffffffffaaafc0d7604e4 <|
  consChunk 288 0x800000000002fbb11c4cf41a8000000000022efe9f32352c7ffffffffffd0e0934f7bb8b <|
  consChunk 288 0x800000000000bfb8c142822a7ffffffffffd6853d60f88fa7fffffffffffb41e6b80a092 <|
  consChunk 288 0x8000000000006b0aba3d653f7ffffffffffe3bf23d9d72d28000000000016d6016154d92 <|
  consChunk 288 0x800000000001284909d687888000000000005631b8bd5140800000000001d3a2572dd9d9 <|
  consChunk 288 0x800000cfc2e8fbaf0424e9808000005a7f3e67057e76e5f07ffffffffffff548b4d1b167 <|
  consChunk 288 0x8000001bf93cb9af4f6a4a888000001d37cb4dd0504a48a8800000475dfdefe6a212f4e0 <|
  consChunk 288 0x800000016127faff74e3f53b80000008fd2e9178e08f59d08000000caeab37bfd7e9f5fc <|
  consChunk 288 0x800000022c36bcff032f9ace800000031332cee6421d26f280000005664cef2ca81f81ba <|
  consChunk 288 0x800000007a1ad0bc7cad722380000000fb54029d314a319d800000004d6c512fbdcd8312 <|
  consChunk 288 0x80000000aa19efe47a27af3e800000000617ab38a4bed8fa80000000edd69da1f9533fe6 <|
  consChunk 288 0x8000000059a0ff36d4599bbf8000000033f18028a177f56e8000000010d1ddd9f8a47f3a <|
  consChunk 288 0x80000000026cb077aa417850800000005274f045fb85dc1b8000000008c652e3bbbd84ef <|
  consChunk 288 0x8000000000005e69b2b360be80000000007cc21e5c387f988000000027ccab1e10a23df8 <|
  0x8000000000736002e9657e6380000000006d8cdccd8c3f028000000000000009ff3e85fd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3075` pass. -/
theorem node3075_first : firstCheck 3075 node3075 = true := by
  cega

/-- The fields `13` to `24` of the node `3075` pass. -/
theorem node3075_second : fieldsCheck 13 12 3075 node3075 = true := by
  cega

/-- The stored value of the node `3076`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3076 : ℕ :=
  consChunk 288 0x7fffffffffe55d4fce6fdb317fffffffffd57bed8fab53b6800000000019e143e7cc1ad0 <|
  consChunk 288 0x7ffffffffff4be59d33043bb8000000000100f646bb60b35800000000010b14084f2fc90 <|
  consChunk 288 0x800000000007546e200f01b37ffffffffffc4aea0555c138800000000008f81895027fe0 <|
  consChunk 288 0x7ffffffffffe1ed18361df7280000000000489a71840d15d7ffffffffffab78ed6d23fc3 <|
  consChunk 288 0x800000000002f28de449ff968000000000022d84ff8f78b97ffffffffffd17f0f11edd36 <|
  consChunk 288 0x800000000000bddab1018afa7ffffffffffd69b78942cabc7fffffffffffbb066002fee3 <|
  consChunk 288 0x8000000000006428d29ae6237ffffffffffe44467d10f6f68000000000016d48e0ca100b <|
  consChunk 288 0x80000000000123aa90b5455a800000000000591bc5f9e2fe800000000001d35998049d7b <|
  consChunk 288 0x800000d5706ac64b23f74f408000005c7e9ed895b6d7ca107ffffffffffff67c30cab11a <|
  consChunk 288 0x8000001cc32a7ad31f5f78208000001e1f956962beb39a308000004997c8289d21a15c70 <|
  consChunk 288 0x800000016dac2e0173f338c9800000093ab3d5c9c9126f568000000d19c87648c913c0ba <|
  consChunk 288 0x800000023b48fee0a2b065528000000329c031bf6b2455858000000592b194c81df9e783 <|
  consChunk 288 0x800000007e5955adc824db148000000101befe1dbea71afa8000000051c30ebf55f000a8 <|
  consChunk 288 0x80000000b018b656d72a264b80000000060d65b7bcb194f480000000f40249d84c050305 <|
  consChunk 288 0x800000005b7615938b98e22d8000000035e73718a956c39b80000000114dc22b54705c78 <|
  consChunk 288 0x80000000028f5021588b437880000000557f74458fbdc76c8000000008bf326712ce76af <|
  consChunk 288 0x8000000000005f419aa048e680000000007bf04cfa4764bf8000000028bb6d331d1e9a3a <|
  0x80000000007353e37607f3f780000000006d821a15532c9a800000000000000a018b640e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3076` pass. -/
theorem node3076_first : firstCheck 3076 node3076 = true := by
  cega

/-- The fields `13` to `24` of the node `3076` pass. -/
theorem node3076_second : fieldsCheck 13 12 3076 node3076 = true := by
  cega

/-- The stored value of the node `3077`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3077 : ℕ :=
  consChunk 288 0x7fffffffffe59f8da7f42ba77fffffffffd619f050e69d898000000000194733dc9df8ee <|
  consChunk 288 0x7ffffffffff4d46faa53b2ec80000000000fd8a097576a8e80000000001086e5074d36c5 <|
  consChunk 288 0x80000000000743e85393c1b57ffffffffffc4e78073acb49800000000008d518f4350df3 <|
  consChunk 288 0x7ffffffffffe177bce33372d80000000000478ab3e4831837ffffffffffac89dd1b8f2ae <|
  consChunk 288 0x800000000002e6c1991796628000000000022a331826e35d7ffffffffffd243cdb8a0137 <|
  consChunk 288 0x800000000000bb7abb1a02f47ffffffffffd6d4ade1bb2fe7fffffffffffc22456be3bab <|
  consChunk 288 0x8000000000005cfcd9e279be7ffffffffffe4e2bd7d1fa988000000000016c0009df69a3 <|
  consChunk 288 0x8000000000011e1d198073dd8000000000005b9d19b47837800000000001d181621f9563 <|
  consChunk 288 0x800000dac1d31658c95840808000005e53dbf0c5a04bc9507ffffffffffff7a035ad0124 <|
  consChunk 288 0x8000001d814b7b36ed627ca88000001efb56fd5e2911b5688000004bb5798ec09bd9d240 <|
  consChunk 288 0x8000000179a3ad11daafecd48000000974627e844e73a69a8000000d7feda0b20d8b8eba <|
  consChunk 288 0x80000002496620c24912728b800000033f08d2108959571e80000005bcee3de311477f1b <|
  consChunk 288 0x80000000826969fdde049af48000000107c608b262e378d880000000560eca131543bc6e <|
  consChunk 288 0x80000000b5d73478113743ab80000000060252a413fda84e80000000f9bf93160a40e634 <|
  consChunk 288 0x800000005d209afc4b1d856b8000000037cb05fc6fc8492e8000000011c56643295ca678 <|
  consChunk 288 0x8000000002b0e2cd28f8a64b80000000586ae9d2a80beb008000000008b60f73c79e7378 <|
  consChunk 288 0x800000000000600525ac7ad880000000007b370de6c40cf180000000299a3565fc66168a <|
  0x8000000000730b996284eb6a80000000006d3bd8ce6f2cb6800000000000000a029f6808

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3077` pass. -/
theorem node3077_first : firstCheck 3077 node3077 = true := by
  cega

/-- The fields `13` to `24` of the node `3077` pass. -/
theorem node3077_second : fieldsCheck 13 12 3077 node3077 = true := by
  cega

/-- The stored value of the node `3078`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3078 : ℕ :=
  consChunk 288 0x7fffffffffe5f8017a20ccbc7fffffffffd6dd6a441c769d8000000000189522fd87e325 <|
  consChunk 288 0x7ffffffffff4f405c766572b80000000000f9422d57bb3a48000000000104e447b320cb0 <|
  consChunk 288 0x8000000000072d270676bc547ffffffffffc5535955ea656800000000008aa6f0ffc99e3 <|
  consChunk 288 0x7ffffffffffe11bbe0a7812080000000000463ba68cefe857ffffffffffade1ef7e72947 <|
  consChunk 288 0x800000000002d856209df7b18000000000022507c966f0687ffffffffffd32e332f3ba75 <|
  consChunk 288 0x800000000000b899d454a8027ffffffffffd731042aee7c57fffffffffffc96e6e5884e0 <|
  consChunk 288 0x8000000000005590ae721f337ffffffffffe599748c1676980000000000169837c3ee6d4 <|
  consChunk 288 0x80000000000117a6ded56f5f8000000000005db18312d869800000000001ce1643b461a9 <|
  consChunk 288 0x800000dfb312adeee95684608000005ffe49a0bd788d1ba07ffffffffffff8b463373d78 <|
  consChunk 288 0x8000001e330dbe373b62b9308000001fca49dc78e909a2288000004db53c4b938960b640 <|
  consChunk 288 0x800000018500eafab9e7c4c980000009aa125416bd76459a8000000de0b9b5f5baef4394 <|
  consChunk 288 0x8000000256849f1c02b7d3e18000000352fb5c9bc675653380000005e4dca3a85036fed6 <|
  consChunk 288 0x800000008646e37655357780800000010d655f8ca16bf212800000005a497104576d14d4 <|
  consChunk 288 0x80000000bb4f59d22ff472078000000005f6b4f76510dbdd80000000ff0adb3f5c71ddc1 <|
  consChunk 288 0x800000005ea0494b8fc73a0180000000399ae16d76d9f4be800000001238785e9d79112a <|
  consChunk 288 0x8000000002d113c04923af62800000005b3400c8f69461398000000008ab3dde5428a40d <|
  consChunk 288 0x80000000000060b37c540f5a80000000007a9788c5a87342800000002a68ad0ab045fdb6 <|
  0x800000000072874481d9bb9a80000000006cba352a98cd73800000000000000a027496a5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3078` pass. -/
theorem node3078_first : firstCheck 3078 node3078 = true := by
  cega

/-- The fields `13` to `24` of the node `3078` pass. -/
theorem node3078_second : fieldsCheck 13 12 3078 node3078 = true := by
  cega

/-- The stored value of the node `3079`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3079 : ℕ :=
  consChunk 288 0x7fffffffffe6666d3ff3d3577fffffffffd7c5b5c5d2bb36800000000017cbc067c74984 <|
  consChunk 288 0x7ffffffffff51d09716fd95980000000000f4223510e3fa98000000000100786ea389912 <|
  consChunk 288 0x800000000007103951f72f0c7ffffffffffc5f228f7566868000000000087840552f29eb <|
  consChunk 288 0x7ffffffffffe0d9ec5f278d38000000000044ae7a002d8067ffffffffffaf801410284c2 <|
  consChunk 288 0x800000000002c759943b2a038000000000021e04ebc3e2637ffffffffffd43d6a460e6c4 <|
  consChunk 288 0x800000000000b539988dc9ed7ffffffffffd7b06a06fc86d7fffffffffffd0daad73a703 <|
  consChunk 288 0x8000000000004dee56be65417ffffffffffe667b64ec262280000000000165d3165a26b2 <|
  consChunk 288 0x800000000001104f71e4bc4e8000000000005f55c00fdf30800000000001c917583163d8 <|
  consChunk 288 0x800000e441203a2b19d57240800000617db005f5dc712ff07ffffffffffff9b89f1b9a20 <|
  consChunk 288 0x8000001ed800d6bbb089c008800000208bcafcc2ccb40d288000004f958c9e234c3c7320 <|
  consChunk 288 0x800000018fb8026235b036b380000009dba5ca504f05e26a8000000e3bda8d2f45fc3bca <|
  consChunk 288 0x80000002629dbafa2fb83fd380000003658a07e8222e9667800000060a5cf3dac28aac07 <|
  consChunk 288 0x8000000089ee251dd8df08bb80000001129a4298922de9f3800000005e6d1d7348dd0d7a <|
  consChunk 288 0x80000000c07bda4a2d63df6a8000000005eaca4ff3955a6e8000000103e1c29a2773e438 <|
  consChunk 288 0x800000005ff549018fd0699e800000003b54f62d2d1a0f498000000012a6b0454a558162 <|
  consChunk 288 0x8000000002ef93aa2547df85800000005dd7cb1985fa2c1c80000000089f0e1c787d6993 <|
  consChunk 288 0x800000000000614be09714e680000000007a12d064617dac800000002b26a3ec5910b80d <|
  0x800000000071c742b66d0a1b80000000006bfd896c314eea800000000000000a010f715e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3079` pass. -/
theorem node3079_first : firstCheck 3079 node3079 = true := by
  cega

/-- The fields `13` to `24` of the node `3079` pass. -/
theorem node3079_second : fieldsCheck 13 12 3079 node3079 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
