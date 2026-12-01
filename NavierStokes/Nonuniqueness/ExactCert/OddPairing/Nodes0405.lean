/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0393
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3240` to `3247` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3240` to `3247`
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

* `node3240` to `node3247`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3240_first`, `_second` to `node3247_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3240`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3240 : ℕ :=
  consChunk 288 0x8000000000000b6ee9a7019480000000000004b7e5a222cd7ffffffffffff70d55e0ac1c <|
  consChunk 288 0x800000000000067e3c47c0b27ffffffffffffd8045cea9297ffffffffffffa995bd428f1 <|
  consChunk 288 0x7ffffffffffffd1fdaea7c84800000000000009e4cdb979c7fffffffffffff525af60492 <|
  consChunk 288 0x80000000000001880d6a7f1c80000000000000caf6b8d27780000000000002b58935f593 <|
  consChunk 288 0x7ffffffffffffebafbf607c87ffffffffffffed8363bbd8a80000000000001a272a33830 <|
  consChunk 288 0x8000000000000013b7a4009a7fffffffffffff12866f9e5b7fffffffffffffd397660553 <|
  consChunk 288 0x80000000000000c4a8453f678000000000000190e43a7e977ffffffffffffdf3593b03d0 <|
  consChunk 288 0x7ffffffffffffef68c0863ca80000000000000033a1b3e5280000000000000bdfec98805 <|
  consChunk 288 0x80000003a3bb7b830347830380000002c3fc0be61eaa9ad1800000000000015863c37374 <|
  consChunk 288 0x800000006a0405d934b3065d8000000098748f696a8e522180000001951ade5eb4be27da <|
  consChunk 288 0x8000000005ef4a9af9b94fea800000001f2f1da2b49a4d66800000005ccaef82662947d9 <|
  consChunk 288 0x80000000055ac12b3b2c06068000000015f233b2a7b3bd10800000001bba6fc694c4a25c <|
  consChunk 288 0x8000000002ca3ce65550ba59800000000784c3e7237227488000000001e35a9c314cf6c6 <|
  consChunk 288 0x8000000002e01bc52648a73780000000001f026da0fe85d08000000003ecb9f79e51cc52 <|
  consChunk 288 0x8000000001f2f44703093f2c800000000257bf86c533a7418000000000400e10ff840420 <|
  consChunk 288 0x800000000044cc3de14c0dd780000000010d90cc87d7075680000000003c237a7c8b6b07 <|
  consChunk 288 0x800000000000027b44657f2f8000000000529a55fe5fb2fc800000000163d2e3a462f3c0 <|
  0x80000000000c59f877e7f02280000000000c31fa7ab3770d800000000000000125e63bc0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3240` pass. -/
theorem node3240_first : firstCheck 3240 node3240 = true := by
  cega

/-- The fields `13` to `24` of the node `3240` pass. -/
theorem node3240_second : fieldsCheck 13 12 3240 node3240 = true := by
  cega

/-- The stored value of the node `3241`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3241 : ℕ :=
  consChunk 288 0x80000000000009e0ee23126780000000000003c35135bfa77ffffffffffff775b56cbc1f <|
  consChunk 288 0x80000000000005b5d1669fc37ffffffffffffdf76e9751b87ffffffffffffb79cbffdc8a <|
  consChunk 288 0x7ffffffffffffd75330d8708800000000000007cacc758e17fffffffffffff9e05d04f13 <|
  consChunk 288 0x800000000000016503c173dd80000000000000d7efc50665800000000000025921794a6f <|
  consChunk 288 0x7ffffffffffffed99117e66d7ffffffffffffef8a78a127c800000000000016e27e58c53 <|
  consChunk 288 0x8000000000000016c6869d037fffffffffffff00acf7c4c77fffffffffffffd77335afa3 <|
  consChunk 288 0x80000000000000b893f55abc8000000000000171074f91367ffffffffffffe16cb5a42fd <|
  consChunk 288 0x7fffffffffffff169d02c43d800000000000000e7285636080000000000000c145d1bf51 <|
  consChunk 288 0x800000038e262740e00fd20580000002bda10c9e9dedbb2f800000000000014b879a5597 <|
  consChunk 288 0x8000000066d441d2b1f7d7fa80000000938ba77f850119a18000000187038f7a8429622e <|
  consChunk 288 0x8000000005b6c5431bc84900800000001e4cc944756482098000000059a935118898378a <|
  consChunk 288 0x8000000005376fcb19ee42a880000000154d999f606f055e800000001ac62d6182808e9e <|
  consChunk 288 0x8000000002b28314ab570fa380000000073f68239c4985c08000000001cb9a9025fa07d8 <|
  consChunk 288 0x8000000002c89e58f847081580000000002023eb8904af2e8000000003d5cddc15d623ea <|
  consChunk 288 0x8000000001ded0085036d2a0800000000248c2688d15ecba80000000003eee852ba8e0b2 <|
  consChunk 288 0x8000000000429eafd08754248000000001083037a59997c680000000003c96706f15edb0 <|
  consChunk 288 0x8000000000000269ee7a43b8800000000053a88d8cd69415800000000155ddea3037a2b4 <|
  0x80000000000bfe86a20290e380000000000bd5730e8523be8000000000000001204c6124

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3241` pass. -/
theorem node3241_first : firstCheck 3241 node3241 = true := by
  cega

/-- The fields `13` to `24` of the node `3241` pass. -/
theorem node3241_second : fieldsCheck 13 12 3241 node3241 = true := by
  cega

/-- The stored value of the node `3242`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3242 : ℕ :=
  consChunk 288 0x8000000000000879397a225180000000000002fe949b0e747ffffffffffff7c4f7bccb87 <|
  consChunk 288 0x80000000000004ff894f45657ffffffffffffe5bb68cf2c17ffffffffffffc43c96c748f <|
  consChunk 288 0x7ffffffffffffdbfaaf8ce6f80000000000000602099bce17fffffffffffffe09448f446 <|
  consChunk 288 0x8000000000000145d4859cbe80000000000000e184ccde0e80000000000002047a712d34 <|
  consChunk 288 0x7ffffffffffffef5871fa1a77fffffffffffff15ece31f78800000000000013f887d54ae <|
  consChunk 288 0x8000000000000018a817a03c7ffffffffffffef1e0900aae7fffffffffffffdbd2f25d84 <|
  consChunk 288 0x80000000000000ac76b1c50c8000000000000154466ab5bc7ffffffffffffe37d902b94e <|
  consChunk 288 0x7fffffffffffff33f985407580000000000000185b3b26c380000000000000c340345b7f <|
  consChunk 288 0x800000037a245c3aec7a3a4980000002b7d0b7a566abc59a800000000000013e8c658528 <|
  consChunk 288 0x8000000063e08288ea4c0747800000008ef054dface164688000000179c2ddbf495fb724 <|
  consChunk 288 0x8000000005824cdae22e4135800000001d7a03635ad573e28000000056b41e399d9ff151 <|
  consChunk 288 0x800000000516eb0b1271236f8000000014b0d6993aacc2e98000000019e371235ea7b906 <|
  consChunk 288 0x80000000029c4c4753d236e38000000006fe45afa398374e8000000001b5cec3768b3973 <|
  consChunk 288 0x8000000002b2cf0bd5f80b2380000000002151e40bdcb6e88000000003bfdbcb1ed246fa <|
  consChunk 288 0x8000000001cbed81117d25b680000000023a881dc4d6501180000000003dfc71f4eb4fbf <|
  consChunk 288 0x8000000000409deef406dd558000000001033599c2aac37980000000003ce96546c65ec2 <|
  consChunk 288 0x80000000000002590d1a1af68000000000549761537cc913800000000148bd4c28f8b2a4 <|
  0x80000000000ba5f807e22a6c80000000000b7bdc566f6d5980000000000000011ac0bd5f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3242` pass. -/
theorem node3242_first : firstCheck 3242 node3242 = true := by
  cega

/-- The fields `13` to `24` of the node `3242` pass. -/
theorem node3242_second : fieldsCheck 13 12 3242 node3242 = true := by
  cega

/-- The stored value of the node `3243`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3243 : ℕ :=
  consChunk 288 0x800000000000073523be33b88000000000000265984335b97ffffffffffff7fd64dd3929 <|
  consChunk 288 0x800000000000045a36e8af667ffffffffffffeaea992a9b27ffffffffffffcf8f689c698 <|
  consChunk 288 0x7ffffffffffffe0012211ec280000000000000483de844ee800000000000001ac7d72eda <|
  consChunk 288 0x800000000000012a3244c2c180000000000000e8144ab90e80000000000001b71da8195e <|
  consChunk 288 0x7fffffffffffff0f05b5b6be7fffffffffffff304269a04a80000000000001163a918f3b <|
  consChunk 288 0x800000000000001983e5b0267ffffffffffffee5da03a48c7fffffffffffffe0aa7ef53f <|
  consChunk 288 0x80000000000000a0637f0825800000000000013a7686845d7ffffffffffffe56a857267a <|
  consChunk 288 0x7fffffffffffff4ed311c00d800000000000002100f5ba7b80000000000000c40cb5e7ca <|
  consChunk 288 0x80000003679b1d2d5a07531480000002b281d0823104214380000000000001317f84d2a7 <|
  consChunk 288 0x800000006124e0a079ef37b5800000008a9e3e7b3dba8d21800000016d4d571c36cc6b12 <|
  consChunk 288 0x8000000005519cbb190da9bb800000001cb5d124460695918000000053e9799a6c6ac707 <|
  consChunk 288 0x8000000004f8fbe1938e7cd880000000141b9016190a08da8000000019112d833ed11d97 <|
  consChunk 288 0x800000000287824f86380bae8000000006c12d342aaef53e8000000001a1d458893a10af <|
  consChunk 288 0x80000000029e9039b897599e8000000000228a97c96924698000000003aad65d2b22f3f3 <|
  consChunk 288 0x8000000001ba42221557897880000000022d0790cbed1d7c80000000003d314c80ae84a2 <|
  consChunk 288 0x80000000003ec9fd2c59747f8000000000fe985ee06fcea080000000003d1c3e19c8f834 <|
  consChunk 288 0x80000000000002489dce789180000000005565c4475686d380000000013c64c54d576cc1 <|
  0x80000000000b503c8b2d04a280000000000b252636cb82998000000000000001154dc988

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3243` pass. -/
theorem node3243_first : firstCheck 3243 node3243 = true := by
  cega

/-- The fields `13` to `24` of the node `3243` pass. -/
theorem node3243_second : fieldsCheck 13 12 3243 node3243 = true := by
  cega

/-- The stored value of the node `3244`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3244 : ℕ :=
  consChunk 288 0x800000000000061227df1f9a80000000000001f481c803b77ffffffffffff82121df5296 <|
  consChunk 288 0x80000000000003c4bad04a957ffffffffffffef1be5c34e07ffffffffffffd9ae00d7277 <|
  consChunk 288 0x7ffffffffffffe372eb228b580000000000000349fc50323800000000000004d5764aa77 <|
  consChunk 288 0x8000000000000111d2cd027880000000000000ebf7085db38000000000000170996e34c8 <|
  consChunk 288 0x7fffffffffffff2632b1c3377fffffffffffff47e0c2f3ad80000000000000f1e6c87776 <|
  consChunk 288 0x80000000000000197fa122bb7ffffffffffffedc5673abb27fffffffffffffe5ee5570aa <|
  consChunk 288 0x80000000000000946b93d82980000000000001236cd99bfe7ffffffffffffe735d60c8b7 <|
  consChunk 288 0x7fffffffffffff675915a95080000000000000287098334480000000000000c3c789831a <|
  consChunk 288 0x800000035670f8eee3b70c4780000002adabaf488600a3aa80000000000001246e5b236e <|
  consChunk 288 0x800000005e9dac283ab86d31800000008691450c495e7bea8000000161981778bfb29d55 <|
  consChunk 288 0x80000000052473e7741c800f800000001bff472a6f9d67db8000000051472f3afb616462 <|
  consChunk 288 0x8000000004dd6fabf4dcbf8a80000000138d701946f27a6780000000184e61a905abf40a <|
  consChunk 288 0x8000000002741021a787063e800000000687f052df0b588a80000000018f8a3f6d20c9be <|
  consChunk 288 0x80000000028bc646e202eee4800000000023cc405079dd9d800000000396b145b692dbe8 <|
  consChunk 288 0x8000000001a9c2fc5e19a12380000000022038165f4700e580000000003c87515b8a2634 <|
  consChunk 288 0x80000000003d228e8416be148000000000fa50aec95fc31d80000000003d2f271864f448 <|
  consChunk 288 0x80000000000002389e25863580000000005612de31925199800000000130c8a4ad328f28 <|
  0x80000000000afd45f52130dd80000000000ad1432f76b2a08000000000000001101a4e08

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3244` pass. -/
theorem node3244_first : firstCheck 3244 node3244 = true := by
  cega

/-- The fields `13` to `24` of the node `3244` pass. -/
theorem node3244_second : fieldsCheck 13 12 3244 node3244 = true := by
  cega

/-- The stored value of the node `3245`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3245 : ℕ :=
  consChunk 288 0x800000000000050de1f79f5680000000000001a7b0f50afa7ffffffffffff83232cf47e2 <|
  consChunk 288 0x800000000000033e029decd77fffffffffffff265789cd3a7ffffffffffffe2afe166619 <|
  consChunk 288 0x7ffffffffffffe65be0bdd628000000000000024e6741ef28000000000000078eff65bd7 <|
  consChunk 288 0x80000000000000fc6f04d04380000000000000ed80815c7b8000000000000130807ba839 <|
  consChunk 288 0x7fffffffffffff3b32569b7b7fffffffffffff5cfd3b94cc80000000000000d23825a46e <|
  consChunk 288 0x8000000000000018bf313ca17ffffffffffffed5171ab4117fffffffffffffeb9392dd2a <|
  consChunk 288 0x80000000000000889e5ae772800000000000010efed5792c7ffffffffffffe8e1a2565bd <|
  consChunk 288 0x7fffffffffffff7db8eb55cc800000000000002eb719f9e480000000000000c28a8c6052 <|
  consChunk 288 0x80000003468df606ca42af5180000002a946368cc0d37dc08000000000000117663bb878 <|
  consChunk 288 0x800000005c4769a0d6ea23888000000082c580791f884f46800000015698c2d8fe0eb141 <|
  consChunk 288 0x8000000004fa94e0fa20481d800000001b5588b3623918a8800000004ecb3f73a78e0b3b <|
  consChunk 288 0x8000000004c417d54fdb4eda80000000130624fb7208bd3c80000000179a18ca555271dc <|
  consChunk 288 0x800000000261e1ca8b389cef8000000006526197d0b80c7f80000000017ed12a1191d9fe <|
  consChunk 288 0x80000000027a577f1b6784ae80000000002515149fa12c18800000000383613fa5695907 <|
  consChunk 288 0x80000000019a64c462c9a0ec800000000214116928d7534c80000000003bf97a0366a5cd <|
  consChunk 288 0x80000000003ba70d3043890f8000000000f6575f4e806f4780000000003d229062f5767d <|
  consChunk 288 0x80000000000002290bb2748f8000000000569e0cb8bf2841800000000125ddce08c497cf <|
  0x80000000000aad0801bbc4b680000000000a8024ac804bcf80000000000000010af36c1d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3245` pass. -/
theorem node3245_first : firstCheck 3245 node3245 = true := by
  cega

/-- The fields `13` to `24` of the node `3245` pass. -/
theorem node3245_second : fieldsCheck 13 12 3245 node3245 = true := by
  cega

/-- The stored value of the node `3246`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3246 : ℕ :=
  consChunk 288 0x80000000000004260e5c21b7800000000000017bbd8f5e577ffffffffffff8327be1e138 <|
  consChunk 288 0x80000000000002c508b863337fffffffffffff4dc427589e7ffffffffffffeaab4ad70ab <|
  consChunk 288 0x7ffffffffffffe8c74c7f8d38000000000000018b750b382800000000000009e34d61f39 <|
  consChunk 288 0x80000000000000e9c2f9bfc980000000000000ecfef0d39880000000000000f669fbdec0 <|
  consChunk 288 0x7fffffffffffff4e274faf837fffffffffffff6fc9ec9dbb80000000000000b6dc2e7f5a <|
  consChunk 288 0x8000000000000017649cc2917ffffffffffffecfe133177a7ffffffffffffff18fe60e4b <|
  consChunk 288 0x800000000000007d098e7a8f80000000000000fd024e583b7ffffffffffffea6febe2cc3 <|
  consChunk 288 0x7fffffffffffff921dd24b968000000000000033e18a5ca080000000000000c06d6852c6 <|
  consChunk 288 0x8000000337db7f603051310680000002a549cab588ef141e800000000000010a74473af7 <|
  consChunk 288 0x800000005a1ecf2969134795800000007f373d188bc1d03a800000014c457f79fb4d781b <|
  consChunk 288 0x8000000004d3c57b173e5834800000001ab7c6ac49058796800000004c73c1cbe4965b8e <|
  consChunk 288 0x8000000004acc982277af0b78000000012856127250c670f8000000016f36991be0fcefd <|
  consChunk 288 0x800000000250e464e3762171800000000620546ca8b78b5c80000000016f8b7eb4051754 <|
  consChunk 288 0x80000000026a2bf5fedc95af800000000026634cf783e06e800000000370dbf74f8d6f4f <|
  consChunk 288 0x80000000018c1bd68ae098fc8000000002088ba57cbfb4b280000000003b837217d567de <|
  consChunk 288 0x80000000003a569d874326278000000000f2a5e6bbe3812580000000003cf72a704c80ee <|
  consChunk 288 0x8000000000000219e40dcc5b80000000005706e43efd79d280000000011b99ba3752e145 <|
  0x80000000000a5f722c51766c80000000000a31babbc82135800000000000000105d97f29

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3246` pass. -/
theorem node3246_first : firstCheck 3246 node3246 = true := by
  cega

/-- The fields `13` to `24` of the node `3246` pass. -/
theorem node3246_second : fieldsCheck 13 12 3246 node3246 = true := by
  cega

/-- The stored value of the node `3247`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3247 : ℕ :=
  consChunk 288 0x80000000000003588942f63a800000000000016d75b625aa7ffffffffffff823c2036810 <|
  consChunk 288 0x8000000000000258d49c25587fffffffffffff693fb030717fffffffffffff1b53c50b7a <|
  consChunk 288 0x7ffffffffffffeabfe617abd800000000000000fbcd7b09980000000000000bdbf585fd3 <|
  consChunk 288 0x80000000000000d98e1a62e380000000000000eabb1cf25b80000000000000c1f1eba2cd <|
  consChunk 288 0x7fffffffffffff5f327d1e167fffffffffffff8075e1f53c800000000000009f83462958 <|
  consChunk 288 0x80000000000000158fcf75dc7ffffffffffffecc7df885aa7ffffffffffffff7d9675881 <|
  consChunk 288 0x8000000000000071b96814f480000000000000ed4dc339af7ffffffffffffebe296f4310 <|
  consChunk 288 0x7fffffffffffffa4b0e06d088000000000000037fd2840fe80000000000000bd85a2a2ae <|
  consChunk 288 0x800000032a4452b653b59df280000002a1af4af95a8f322a80000000000000fda53cb984 <|
  consChunk 288 0x800000005820c1f5909f4394800000007be2f8f83d098e9d800000014294f017e516900f <|
  consChunk 288 0x8000000004afceb5c94a08ed800000001a253ecc261f894c800000004a3ee3dfd30e1c34 <|
  consChunk 288 0x8000000004975d44d887b11b80000000120adacf8b3264f4800000001659759dfc77a281 <|
  consChunk 288 0x800000000241060ed81b5d238000000005f19d121112537b8000000001619d49a841e7f7 <|
  consChunk 288 0x80000000025b2d696120dbf6800000000027b525b4ab8d5b80000000035f17f3be48ad2a <|
  consChunk 288 0x80000000017edc3e35de8a588000000001fd9f4554e97a6180000000003b218c87dd8eca <|
  consChunk 288 0x80000000003930218bb0ca2b8000000000ef364f0495c68980000000003cade1f8429ba2 <|
  consChunk 288 0x800000000000020b24d5bec28000000000574d30a7f707bd800000000111f276e710f9fe <|
  0x80000000000a147669dc521b800000000009e5f81b5d01b5800000000000000100cce1c2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3247` pass. -/
theorem node3247_first : firstCheck 3247 node3247 = true := by
  cega

/-- The fields `13` to `24` of the node `3247` pass. -/
theorem node3247_second : fieldsCheck 13 12 3247 node3247 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
