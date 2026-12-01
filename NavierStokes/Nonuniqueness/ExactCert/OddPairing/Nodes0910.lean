/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0898
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7280` to `7287` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7280` to `7287`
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

* `node7280` to `node7287`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7280_first`, `_second` to `node7287_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7280`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7280 : ℕ :=
  consChunk 288 0x7fffffffffffba71e1852b807fffffffffff43f4184ea3c980000000000095cef19c5734 <|
  consChunk 288 0x7fffffffffffdcefb70e2c0a8000000000003b2abd46f2218000000000002ac6ea8ff13c <|
  consChunk 288 0x8000000000001d976f420d517ffffffffffff125d701f9ed80000000000012c91fab0af7 <|
  consChunk 288 0x7ffffffffffffa6aa23e56d7800000000000095fa4f0faad7ffffffffffff136e4fcbe34 <|
  consChunk 288 0x80000000000006636038c0ef8000000000000607d96fd5f67ffffffffffff0732ff86626 <|
  consChunk 288 0x800000000000007190efb7227ffffffffffff81a893312607ffffffffffffd34df4c073e <|
  consChunk 288 0x7fffffffffffff1b0b2aa26c7ffffffffffff7acab83b6118000000000000373926360da <|
  consChunk 288 0x8000000000000486d338ff24800000000000046e47c27d3880000000000004730548809f <|
  consChunk 288 0x80000006311e2299493cca2b80000003db2168ed07cecc737ffffffffffffee09a41102a <|
  consChunk 288 0x80000000c43b2cd8d5a5ae0480000000cb7e42308ce315f880000001da08fe8815ab76ca <|
  consChunk 288 0x8000000009b1ce35c866958d8000000034a6d0f31defe988800000005ce768ada2d45aa8 <|
  consChunk 288 0x800000000bd5282ce5919f658000000012c2c0714e82f82f800000002ec7d60153b9308f <|
  consChunk 288 0x8000000003900882fbd28042800000000973d638717bd4668000000003fdf22c87dbf368 <|
  consChunk 288 0x800000000491212acf53917380000000005252a9395779e680000000044975a27eb73eff <|
  consChunk 288 0x8000000002d50f7336d8ee4b80000000019850e79fab56768000000000eeb2a0a2feb3de <|
  consChunk 288 0x80000000005b5dfbfe41cd2d800000000206a366ee922a8c8000000000633c1b296dd587 <|
  consChunk 288 0x800000000000014658262fc280000000002705c87862266c80000000012c71d20f9fcdb4 <|
  0x8000000000121ba08f4982838000000000122c26bea29d038000000000000000c552f0f3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7280` pass. -/
theorem node7280_first : firstCheck 7280 node7280 = true := by
  cega

/-- The fields `13` to `24` of the node `7280` pass. -/
theorem node7280_second : fieldsCheck 13 12 7280 node7280 = true := by
  cega

/-- The stored value of the node `7281`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7281 : ℕ :=
  consChunk 288 0x7fffffffffffbcc395f605f37fffffffffff49e2ca428bab80000000000091a9fca93bae <|
  consChunk 288 0x7fffffffffffdde4837a522f8000000000003923e8769ded8000000000002922ad39df1c <|
  consChunk 288 0x8000000000001c9abec503447ffffffffffff1b38297085080000000000011ec2644c882 <|
  consChunk 288 0x7ffffffffffffabfd18cf73b80000000000008dec7d5c2b07ffffffffffff184b5220748 <|
  consChunk 288 0x800000000000064d89d4c6a680000000000005ceff74e52f7ffffffffffff0e3bc09f91f <|
  consChunk 288 0x800000000000003ec0919a0b7ffffffffffff86ac8658d9d7ffffffffffffd5a2389b346 <|
  consChunk 288 0x7ffffffffffffef88e1d408e7ffffffffffff7f40b89a5c98000000000000360aa04cf10 <|
  consChunk 288 0x80000000000004526c060f998000000000000447a4247f7e800000000000045d2e635b2f <|
  consChunk 288 0x800000062a9eb57d3f031a6b80000003d80d2523dc35a6077ffffffffffffebd53628de8 <|
  consChunk 288 0x80000000c3db26f49327ff0480000000cba52fe6ff42cb4580000001db4ca9da6bd52558 <|
  consChunk 288 0x8000000009a2ed6c82eaf5d380000000348ccf11f31766c7800000005d411e2e51be66d0 <|
  consChunk 288 0x800000000bbecf911ed10a588000000012dbe547c6371c30800000002ecbac1f597815c3 <|
  consChunk 288 0x80000000038fde483149830880000000097cfa96648ac0798000000003fabe30c429e5f9 <|
  consChunk 288 0x80000000048b6188d156fd09800000000051edb8f4da2471800000000450de54a426d1b9 <|
  consChunk 288 0x8000000002d87143f145bf58800000000198cad365aacf188000000000eaf50840b0b61e <|
  consChunk 288 0x80000000005b0024218457888000000002097045e00eb573800000000061bb9388a6c62e <|
  consChunk 288 0x800000000000013d78c02d3b800000000026fdc674b69b748000000001286e04a73147bb <|
  0x80000000001219a9e537b1c28000000000122ad52ed21b298000000000000000c175aa39

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7281` pass. -/
theorem node7281_first : firstCheck 7281 node7281 = true := by
  cega

/-- The fields `13` to `24` of the node `7281` pass. -/
theorem node7281_second : fieldsCheck 13 12 7281 node7281 = true := by
  cega

/-- The stored value of the node `7282`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7282 : ℕ :=
  consChunk 288 0x7fffffffffffbf06c4a553c17fffffffffff4faa9fc244068000000000008da265ee8ec4 <|
  consChunk 288 0x7fffffffffffded4909a258a800000000000372a54d0e47a800000000000278a1b7cc206 <|
  consChunk 288 0x8000000000001ba332150f137ffffffffffff23db001f6a58000000000001117256f97ae <|
  consChunk 288 0x7ffffffffffffb128e68b3218000000000000863a1491a6a7ffffffffffff1d146fd399b <|
  consChunk 288 0x8000000000000637fc8b18848000000000000597c82fe1bc7ffffffffffff153aa27c629 <|
  consChunk 288 0x800000000000000efbbe840c7ffffffffffff8b7bf72d9427ffffffffffffd7f151d4027 <|
  consChunk 288 0x7ffffffffffffed87994ec637ffffffffffff83ba58da9b6800000000000034e31ffa6fa <|
  consChunk 288 0x80000000000004201a8efcf18000000000000420281f6666800000000000044831b10d11 <|
  consChunk 288 0x8000000623f148d84b1144b380000003d4ed784d463f169d7ffffffffffffe9bf57cd51d <|
  consChunk 288 0x80000000c3733e596f4d485880000000cbc5f5c309fdd86080000001dc81fce538be3945 <|
  consChunk 288 0x800000000993dd32fe94a11f8000000034719ed8bd661eb5800000005d98a45612f6ed8d <|
  consChunk 288 0x800000000ba884bcc5fbfd258000000012f52b9ed7e5e749800000002ecca68018bdda79 <|
  consChunk 288 0x80000000038f957f5a33f08e800000000985318684f36e5e8000000003f741356429fbb3 <|
  consChunk 288 0x800000000485b61247162cce80000000005179bff7805a268000000004587b9947860e91 <|
  consChunk 288 0x8000000002db531bdd0c1006800000000199427b9b7ccdc58000000000e73e862cdee8d9 <|
  consChunk 288 0x80000000005a85e7a68d882d80000000020c619681a68dc78000000000603e47b3f854b0 <|
  consChunk 288 0x8000000000000134da0aa0ae800000000027016d39ca47c38000000001247027b799bdcb <|
  0x80000000001216b11263c5038000000000122879655f32de8000000000000000bda4b9e7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7282` pass. -/
theorem node7282_first : firstCheck 7282 node7282 = true := by
  cega

/-- The fields `13` to `24` of the node `7282` pass. -/
theorem node7282_second : fieldsCheck 13 12 7282 node7282 = true := by
  cega

/-- The stored value of the node `7283`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7283 : ℕ :=
  consChunk 288 0x7fffffffffffc13b324532db7fffffffffff554b8fcd55ec80000000000089b7e5c1b9d4 <|
  consChunk 288 0x7fffffffffffdfbfb90bd9b8800000000000353e0e96585880000000000025fd4363445f <|
  consChunk 288 0x8000000000001ab0e72c531d7ffffffffffff2c45660fc9f800000000000104a05d6f984 <|
  consChunk 288 0x7ffffffffffffb62cddaec1b80000000000007ee13c2d4877ffffffffffff21c939261f1 <|
  consChunk 288 0x8000000000000622ad2c8bb4800000000000056236ed22f07ffffffffffff1c2d30b1c09 <|
  consChunk 288 0x7fffffffffffffe238e7821e7ffffffffffff9017dae44d17ffffffffffffda3a32718de <|
  consChunk 288 0x7ffffffffffffebac5a3be107ffffffffffff8834f736874800000000000033c2dd38e3f <|
  consChunk 288 0x80000000000003efe753a08480000000000003f7f93549e68000000000000433f70b0ebb <|
  consChunk 288 0x800000061d17dfea3bca4c2d80000003d1c363fc733d45b97ffffffffffffe7c87e56603 <|
  consChunk 288 0x80000000c303a216c4bd30b580000000cbe0a004bb0d639180000001dda8ba0f114cb40c <|
  consChunk 288 0x800000000984a067760fc3248000000034554c44a29eda99800000005dede46337f18004 <|
  consChunk 288 0x800000000b924d2e72a48c9080000000130e8c31d47ecc92800000002ecaca42bf41162f <|
  consChunk 288 0x80000000038f2ebe27f3198280000000098c7795d607d9028000000003f37d774de3894f <|
  consChunk 288 0x80000000048020cfd6566a2f800000000050f7892b9eff4a8000000004604b190d4811c5 <|
  consChunk 288 0x8000000002ddb375061c35a5800000000199b7ac5772ebeb8000000000e3907aad8afdf4 <|
  consChunk 288 0x800000000059f019a212001580000000020f764d2adcec0580000000005ec418586584d5 <|
  consChunk 288 0x800000000000012c7a44cd3580000000002710792ea25b828000000001207b451a17e9b0 <|
  0x80000000001212bfa04bd53c800000000012251d2af9762c8000000000000000b9e04a6d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7283` pass. -/
theorem node7283_first : firstCheck 7283 node7283 = true := by
  cega

/-- The fields `13` to `24` of the node `7283` pass. -/
theorem node7283_second : fieldsCheck 13 12 7283 node7283 = true := by
  cega

/-- The stored value of the node `7284`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7284 : ℕ :=
  consChunk 288 0x7fffffffffffc360afac39827fffffffffff5ac5a651d5af80000000000085ea2b2e17ab <|
  consChunk 288 0x7fffffffffffe0a5dbcef5fd800000000000335f1b1b3079800000000000247c2c51106d <|
  consChunk 288 0x80000000000019c3f860da807ffffffffffff3476f004ed88000000000000f84ae306cbf <|
  consChunk 288 0x7ffffffffffffbb086c3a8b1800000000000077e00f7542c7ffffffffffff2669419fe6e <|
  consChunk 288 0x800000000000060d92061152800000000000052e4d8a1a337ffffffffffff2311121aaa0 <|
  consChunk 288 0x7fffffffffffffb86d229f647ffffffffffff948137b9dec7ffffffffffffdc7be2819fb <|
  consChunk 288 0x7ffffffffffffe9f6891ee567ffffffffffff8cae0732e57800000000000032aa0447863 <|
  consChunk 288 0x80000000000003c1d823907c80000000000003cf3b783909800000000000042067c3dd8d <|
  consChunk 288 0x8000000616148e341c71418580000003ce8ff4e1b961b20c7ffffffffffffe5f10141c38 <|
  consChunk 288 0x80000000c28c87e17519b2ed80000000cbf54284071b3ccc80000001dec0b85bea5e230a <|
  consChunk 288 0x8000000009753a45bc75e873800000003437e534403fdaf1800000005e40cd562b77712b <|
  consChunk 288 0x800000000b7c2ebce438227e80000000132800ef7ed1b7ac800000002ec61fa585db5ea9 <|
  consChunk 288 0x80000000038eaaab45fa11d2800000000992ca922bd5b6448000000003ef757c933e22a0 <|
  consChunk 288 0x80000000047aa3db16b2916e80000000005067dbd16ca0428000000004684a967a10f8b9 <|
  consChunk 288 0x8000000002df9173883fb7a980000000019a2a40ecd50af38000000000dfec2ffdbd5469 <|
  consChunk 288 0x8000000000593fa52acdbf86800000000212ad50b00956af80000000005d4cd6fbd1d844 <|
  consChunk 288 0x800000000000012457b73b8d8000000000272a8677260da880000000011c92542f69248c <|
  0x8000000000120ddedaa764af80000000001220ca0912d6f68000000000000000b65d69d9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7284` pass. -/
theorem node7284_first : firstCheck 7284 node7284 = true := by
  cega

/-- The fields `13` to `24` of the node `7284` pass. -/
theorem node7284_second : fieldsCheck 13 12 7284 node7284 = true := by
  cega

/-- The stored value of the node `7285`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7285 : ℕ :=
  consChunk 288 0x7fffffffffffc57718213b407fffffffffff601901b29e3a8000000000008238ddbc1b31 <|
  consChunk 288 0x7fffffffffffe186db548297800000000000318d79fff6258000000000002306d8452628 <|
  consChunk 288 0x80000000000018dc7d23a51a7ffffffffffff3c6f4fd65618000000000000ec7040bd8c9 <|
  consChunk 288 0x7ffffffffffffbfbb17dca8980000000000007134a5fe9ae7ffffffffffff2af417d1925 <|
  consChunk 288 0x80000000000005f8a31ca37f80000000000004fc0c8ef64b7ffffffffffff29e403875a6 <|
  consChunk 288 0x7fffffffffffff918c803b877ffffffffffff98b92010ce77ffffffffffffdeb581bca31 <|
  consChunk 288 0x7ffffffffffffe8656e4d4b17ffffffffffff91230fc772980000000000003198b67de22 <|
  consChunk 288 0x8000000000000395f0539e4580000000000003a6115df9b1800000000000040d6ec819f1 <|
  consChunk 288 0x800000060ee975e2bd318eef80000003cb5441507eb436937ffffffffffffe4391c8cc01 <|
  consChunk 288 0x80000000c20e2bad4a5c9c6880000000cc03f7b7a349d11380000001dfc9e189ec512bea <|
  consChunk 288 0x800000000965ae63ffdf0b408000000034197908acd914e0800000005e915388af356ca8 <|
  consChunk 288 0x800000000b662f76f78d22a680000000134184ebacde5367800000002ebeb1e29b21ef67 <|
  consChunk 288 0x80000000038e09fbfc879f3c8000000009982989eff9bb6f8000000003eb2c0a850894bf <|
  consChunk 288 0x800000000475415a12c3197180000000004fcb793bac41e480000000047077eb8faca818 <|
  consChunk 288 0x8000000002e0ece262870e0580000000019a9a21e66cbb9e8000000000dc52d25089c9a4 <|
  consChunk 288 0x8000000000587587f56a901b8000000002160578609c775a80000000005bd84c4bddcfa0 <|
  consChunk 288 0x800000000000011c70b3bad78000000000274f0f9163df01800000000118b8364950113f <|
  0x8000000000120817cd53f23a8000000000121b8947d123c68000000000000000b2ee9add

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7285` pass. -/
theorem node7285_first : firstCheck 7285 node7285 = true := by
  cega

/-- The fields `13` to `24` of the node `7285` pass. -/
theorem node7285_second : fieldsCheck 13 12 7285 node7285 = true := by
  cega

/-- The stored value of the node `7286`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7286 : ℕ :=
  consChunk 288 0x7fffffffffffc77e5073448f7fffffffffff6545d1245ef88000000000007ea39e6d4ac3 <|
  consChunk 288 0x7fffffffffffe2629d2a6c148000000000002fc925c29def800000000000219d4468ba53 <|
  consChunk 288 0x80000000000017fa8a3fd92b7ffffffffffff442e51b72558000000000000e10ec19543a <|
  consChunk 288 0x7ffffffffffffc4447bd414f80000000000006add167ade57ffffffffffff2f694424bfb <|
  consChunk 288 0x80000000000005e3da26f3f580000000000004cb734955627ffffffffffff30a3d725669 <|
  consChunk 288 0x7fffffffffffff6d8a2e66c57ffffffffffff9cc0aff55be7ffffffffffffe0e64739a32 <|
  consChunk 288 0x7ffffffffffffe6f837fd5007ffffffffffff9591ac298068000000000000308f0b2bc15 <|
  consChunk 288 0x800000000000036c30e74d6a800000000000037c9bb0548b80000000000003faf8a47d0d <|
  consChunk 288 0x800000060798c12a6b41744b80000003c811644377dcb39a7ffffffffffffe2a0f1d2238 <|
  consChunk 288 0x80000000c188cdf59bbcbf4780000000cc0cde98662b00d980000001e0c42e283ecbb1dd <|
  consChunk 288 0x8000000009560096406825038000000033fa17e787229538800000005edf6f867859a008 <|
  consChunk 288 0x800000000b5055670afc6c2480000000135b1417217dae11800000002eb48e8fe25c7c72 <|
  consChunk 288 0x80000000038d4d713aaebce580000000099c94a3c06004298000000003e6a410c2357bab <|
  consChunk 288 0x80000000046ffb70b8efe6c880000000004f231d926d209c800000000478d0f9016a7df8 <|
  consChunk 288 0x8000000002e1c62354adf6fa80000000019b07420e7809db8000000000d8c567102e1874 <|
  consChunk 288 0x80000000005792d0c54fa5968000000002197d858ba37d0080000000005a663d91ed4521 <|
  consChunk 288 0x8000000000000114c3955e048000000000277d6cd931256a800000000114efb10ca1246a <|
  0x800000000012017342f13e428000000000121563ecaf52bd8000000000000000afb873dd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7286` pass. -/
theorem node7286_first : firstCheck 7286 node7286 = true := by
  cega

/-- The fields `13` to `24` of the node `7286` pass. -/
theorem node7286_second : fieldsCheck 13 12 7286 node7286 = true := by
  cega

/-- The stored value of the node `7287`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7287 : ℕ :=
  consChunk 288 0x7fffffffffffc97646d27ec57fffffffffff6a4c53d466d38000000000007b2a07f7b209 <|
  consChunk 288 0x7fffffffffffe3390a391ca68000000000002e1213b1c8a2800000000000203f68f55724 <|
  consChunk 288 0x800000000000171e31a1a6ea7ffffffffffff4bb3dc6bea38000000000000d6249eca6dd <|
  consChunk 288 0x7ffffffffffffc8a44a438b7800000000000064d774281a97ffffffffffff33c84e51cde <|
  consChunk 288 0x80000000000005cf32490280800000000000049c7fe7d0107ffffffffffff374e785a087 <|
  consChunk 288 0x7fffffffffffff4c586d051d7ffffffffffffa0990ce4a057ffffffffffffe30d7f4f60d <|
  consChunk 288 0x7ffffffffffffe5adfdd79c67ffffffffffff99f78f0fb4380000000000002f8d1083b9f <|
  consChunk 288 0x800000000000034498aea1468000000000000352f998805980000000000003e8f3727987 <|
  consChunk 288 0x800000060024980d138eb32480000003c4c8760d30ff79357ffffffffffffe1288842be3 <|
  consChunk 288 0x80000000c0fcb116e23dd9d580000000cc1017d83c3b8c2c80000001e1afa06e907f707c <|
  consChunk 288 0x80000000094634bf3faf14938000000033d9d1cb36347a60800000005f2b1c64295a3563 <|
  consChunk 288 0x800000000b3aa64971a3854d800000001374aaccea36c2d2800000002ea7c4a438f91d5a <|
  consChunk 288 0x80000000038c75d4690829c98000000009a00cd671bdb0008000000003e1e08df538bddf <|
  consChunk 288 0x80000000046ad42bea64551280000000004e6f830ad8b3d5800000000481538aa5539960 <|
  consChunk 288 0x8000000002e21e150c5e79ee80000000019b719affac4ff88000000000d544c6183e130a <|
  consChunk 288 0x80000000005698a15451ddd780000000021d1419de87011f800000000058f67043948628 <|
  consChunk 288 0x800000000000010d4ec0761f800000000027b4d59a2557b68000000001113b67be0647c4 <|
  0x800000000011f9f9c49f07038000000000120e62ba405d748000000000000000ac9c1768

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7287` pass. -/
theorem node7287_first : firstCheck 7287 node7287 = true := by
  cega

/-- The fields `13` to `24` of the node `7287` pass. -/
theorem node7287_second : fieldsCheck 13 12 7287 node7287 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
