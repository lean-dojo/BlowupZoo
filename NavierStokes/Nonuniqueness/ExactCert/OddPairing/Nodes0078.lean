/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0066
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `624` to `631` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `624` to `631`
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

* `node0624` to `node0631`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0624_first`, `_second` to `node0631_first`, `_second`: the two tests of a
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

/-- The stored value of the node `624`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0624 : ℕ :=
  consChunk 288 0x8000000000000192dbf90e628000000000000139f637decc800000000000025f12a0128a <|
  consChunk 288 0x80000000000000f3e3943008800000000000007a42352a7580000000000000e166407b06 <|
  consChunk 288 0x80000000000000b994e33b6f7fffffffffffffeecf2a681d7fffffffffffffa717408f3e <|
  consChunk 288 0x8000000000000058483bdd157fffffffffffff7bac2a6e65800000000000002843c09fcc <|
  consChunk 288 0x8000000000000050b6a74bd47ffffffffffffff1776a91697fffffffffffffb224121743 <|
  consChunk 288 0x7fffffffffffff9e8f4267f97ffffffffffffffec6f46e3f800000000000003a52900e8f <|
  consChunk 288 0x7fffffffffffffe111291d39800000000000004f7461d4a680000000000000107a42e7fb <|
  consChunk 288 0x800000000000002abb4c3f5d7fffffffffffffb19b552ec480000000000000248a088e48 <|
  consChunk 288 0x8000000000319be6a5e127138000000003d364077f76a3c87ffffffffffffff3cdc928a1 <|
  consChunk 288 0x80000000002f01ad296a252880000000008838e3c66d74f0800000000100eb0e749d0798 <|
  consChunk 288 0x800000000004d66d5b5ca03b80000000000bdc43bc3405a580000000005da56bb8681a82 <|
  consChunk 288 0x80000000001e0e2449919d62800000000006a2a206cce25580000000004ba3f1ec7d7a62 <|
  consChunk 288 0x800000000001c748be6276f58000000000165a21678c1edf80000000000e70f205fe366d <|
  consChunk 288 0x80000000000397da2240363f80000000000e55daac50ac0b80000000001111a2a0cdbff0 <|
  consChunk 288 0x80000000000d32c29790978c800000000005ec5b4ade917a80000000001b08d1b8c74b12 <|
  consChunk 288 0x80000000001283263e80dba8800000000003dfb82f9afd5e8000000000036607fb6d448a <|
  consChunk 288 0x80000000000000100f04ed99800000000002ce4867649b05800000000004b2fd805da3ab <|
  0x8000000000011aeadfbe4c358000000000008fab2748ef0c800000000000000038b52fcd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `624` pass. -/
theorem node0624_first : firstCheck 624 node0624 = true := by
  cega

/-- The fields `13` to `24` of the node `624` pass. -/
theorem node0624_second : fieldsCheck 13 12 624 node0624 = true := by
  cega

/-- The stored value of the node `625`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0625 : ℕ :=
  consChunk 288 0x80000000000001954f13d0048000000000000140d27cf09d80000000000002630ad28484 <|
  consChunk 288 0x80000000000000f8341889b58000000000000077e992f7bf80000000000000e587da2a54 <|
  consChunk 288 0x80000000000000bb575539677fffffffffffffed33e4c77c7fffffffffffffa9e8425e54 <|
  consChunk 288 0x8000000000000056e96737407fffffffffffff7afe038772800000000000002d36427430 <|
  consChunk 288 0x800000000000004fdad951a67ffffffffffffff110e83a567fffffffffffffadd2c8f130 <|
  consChunk 288 0x7fffffffffffff9afb16866680000000000000010f4fc2ae8000000000000038bbc681c3 <|
  consChunk 288 0x7fffffffffffffde28133aba800000000000004d6f0a5f8380000000000000103bc28d5e <|
  consChunk 288 0x8000000000000028584994927fffffffffffffb175eab51180000000000000271456809d <|
  consChunk 288 0x800000000032d2f88b5ee7538000000003d26a93be5a96c87ffffffffffffff0b42ffccc <|
  consChunk 288 0x80000000002d515a62014d9b80000000008a8d3436e4d0b58000000000feaafafeeed5f6 <|
  consChunk 288 0x80000000000509dc3fa1b42c80000000000af0a55626f71f80000000005ef9685b3e119a <|
  consChunk 288 0x80000000001dc4397dc74a0b8000000000072e1a006c65ff80000000004badc49a20490f <|
  consChunk 288 0x800000000001c43465a983c580000000001787b4881218fb80000000000db4465869f4db <|
  consChunk 288 0x800000000003abae1a104f4980000000000db5225dbbb34b800000000010bec6c2aa5b13 <|
  consChunk 288 0x80000000000c8d688d29f739800000000005ecb81c1d648080000000001bd9dfc2fed4f4 <|
  consChunk 288 0x8000000000122356bc42bc368000000000043fd657896225800000000003b49a1909efe6 <|
  consChunk 288 0x800000000000001061fb9080800000000002fed5e4eb2c858000000000044cd977d801c5 <|
  0x8000000000011afcff23d5868000000000008fa7e0ff820380000000000000003967df16

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `625` pass. -/
theorem node0625_first : firstCheck 625 node0625 = true := by
  cega

/-- The fields `13` to `24` of the node `625` pass. -/
theorem node0625_second : fieldsCheck 13 12 625 node0625 = true := by
  cega

/-- The stored value of the node `626`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0626 : ℕ :=
  consChunk 288 0x8000000000000197c3ebd2ae8000000000000147d046db34800000000000026701c662a5 <|
  consChunk 288 0x80000000000000fc874e14ca8000000000000075785dfad080000000000000e9ae5e9035 <|
  consChunk 288 0x80000000000000bd02fdf3c47fffffffffffffeb9461cb0d7fffffffffffffacccea1b4e <|
  consChunk 288 0x80000000000000557799a05b7fffffffffffff7a6b50631480000000000000323dcf4b75 <|
  consChunk 288 0x800000000000004ed7c4ef7b7ffffffffffffff0ac3216f77fffffffffffffa980af6adb <|
  consChunk 288 0x7fffffffffffff97741c647e80000000000000035e51649b80000000000000371271f98b <|
  consChunk 288 0x7fffffffffffffdb3914ca77800000000000004b3e2b2c8b800000000000000ff9e59b08 <|
  consChunk 288 0x8000000000000025da2a50267fffffffffffffb1753985ed80000000000000298bac1858 <|
  consChunk 288 0x8000000000340ecea7c11f8c8000000003d16dbc67d1e9be7fffffffffffffed8bdb9567 <|
  consChunk 288 0x80000000002ba5aec7dfc91180000000008cdf24788a7d778000000000fc6ad8969acbb2 <|
  consChunk 288 0x8000000000053f09d352d90580000000000a11b1d0b788bc8000000000604536508f514b <|
  consChunk 288 0x80000000001d6f7dd2cd3fd0800000000007ca40e8e9b91680000000004ba57cb9de1d4c <|
  consChunk 288 0x800000000001c12dce5e361c800000000018b92dd6ab90b880000000000cf9f1775df4b0 <|
  consChunk 288 0x800000000003c48b12b123dd80000000000d176bb621ec1880000000001066266e746f24 <|
  consChunk 288 0x80000000000be8aaab547d0d800000000005ed037d1fdd9680000000001ca445baa818b9 <|
  consChunk 288 0x800000000011b9d3ed3580078000000000049ffe2b8ff59880000000000408be147e1e9c <|
  consChunk 288 0x8000000000000010b6c6aea3800000000003380f4bcfc9af800000000003ebd0f11a7e59 <|
  0x8000000000011b0e924fd89a8000000000008fa3f2de24d080000000000000003a1c8304

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `626` pass. -/
theorem node0626_first : firstCheck 626 node0626 = true := by
  cega

/-- The fields `13` to `24` of the node `626` pass. -/
theorem node0626_second : fieldsCheck 13 12 626 node0626 = true := by
  cega

/-- The stored value of the node `627`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0627 : ℕ :=
  consChunk 288 0x800000000000019a3a2994ff800000000000014eefd729f7800000000000026af794bc69 <|
  consChunk 288 0x8000000000000100dca9330b8000000000000072ee7bea8980000000000000edd9f8eef5 <|
  consChunk 288 0x80000000000000be975309bd7fffffffffffffe9f0b463617fffffffffffffafc56bccb0 <|
  consChunk 288 0x8000000000000053f2d9737f7fffffffffffff79f4e2cc98800000000000003759c20b4f <|
  consChunk 288 0x800000000000004dacf534e87ffffffffffffff0496296067fffffffffffffa52ed83642 <|
  consChunk 288 0x7fffffffffffff93fbedcf1e8000000000000005b312c064800000000000003556d72cb8 <|
  consChunk 288 0x7fffffffffffffd8454558b58000000000000048e1dec2aa800000000000000fb49e1931 <|
  consChunk 288 0x80000000000000234209219c7fffffffffffffb19a0eef60800000000000002bee6bcdb5 <|
  consChunk 288 0x8000000000354faba641af138000000003d06cad313af45c7fffffffffffffea563850fb <|
  consChunk 288 0x800000000029fed6be2c219880000000008f2e23dcbbcaf08000000000fa2b36a4b4edaf <|
  consChunk 288 0x80000000000575e3fd8b39528000000000093fb897d50e3b80000000006188c1df0073df <|
  consChunk 288 0x80000000001d10579c0333c480000000000876d1196d5c2c80000000004b8af445618a1e <|
  consChunk 288 0x800000000001be31e75c43f1800000000019ed8119e1d9fb80000000000c4261414eae44 <|
  consChunk 288 0x800000000003e252fc00079a80000000000c7d0f93afda99800000000010086cbbfae3a0 <|
  consChunk 288 0x80000000000b45c8847e94a1800000000005ed3f6d3c095f80000000001d66ff9c6088de <|
  consChunk 288 0x800000000011472177fe58a1800000000004ff65bd38bece800000000004620144a79d5e <|
  consChunk 288 0x80000000000000110d71e3e480000000000379af389ddff48000000000039079d0a4e114 <|
  0x8000000000011b1f96ceb47b8000000000008f9f5a9e58c180000000000000003ad32085

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `627` pass. -/
theorem node0627_first : firstCheck 627 node0627 = true := by
  cega

/-- The fields `13` to `24` of the node `627` pass. -/
theorem node0627_second : fieldsCheck 13 12 627 node0627 = true := by
  cega

/-- The stored value of the node `628`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0628 : ℕ :=
  consChunk 288 0x800000000000019cb113a817800000000000015631107b9b800000000000026eecb3d801 <|
  consChunk 288 0x80000000000001053350a7a780000000000000704c226c3980000000000000f20b2a8741 <|
  consChunk 288 0x80000000000000c01408678d7fffffffffffffe848d9580a7fffffffffffffb2d23c17af <|
  consChunk 288 0x80000000000000525b161ca67fffffffffffff799bb57541800000000000003c89382162 <|
  consChunk 288 0x800000000000004c5a1f41937fffffffffffffefe89302ae7fffffffffffffa0de366b6e <|
  consChunk 288 0x7fffffffffffff90943e9ccd80000000000000080c9494b280000000000000338950d517 <|
  consChunk 288 0x7fffffffffffffd54db778ff80000000000000465a3deb33800000000000000f6bddc419 <|
  consChunk 288 0x8000000000000020911b0a207fffffffffffffb1e51cfc50800000000000002e3b06c8f7 <|
  consChunk 288 0x800000000036958a43ab12068000000003cf67d4631f9f4d7fffffffffffffe714cbd6a1 <|
  consChunk 288 0x8000000000285d3718848dfb8000000000917a0e89ed9cd38000000000f7ebfbb4044b49 <|
  consChunk 288 0x800000000005ae5a3f4bbd2e8000000000087aef45268924800000000062c3ab3a1d046c <|
  consChunk 288 0x80000000001ca71c9658aa4a800000000009337356d765a880000000004b5e47b0ead8bc <|
  consChunk 288 0x800000000001bb3dc3d530d680000000001b23ab950bfbb280000000000b8df6d213b62b <|
  consChunk 288 0x80000000000404e1f5a4a08680000000000be665e5a0166180000000000fa65ab92b2ecb <|
  consChunk 288 0x80000000000aa5f6710b4e32800000000005ed6dbad6496680000000001e2106e4165a15 <|
  consChunk 288 0x800000000010cbd70184d5678000000000055d4ca7babeea800000000004bfeaf0643918 <|
  consChunk 288 0x800000000000001166091ea4800000000003c35e527e7cc98000000000033b5cb3b52bdd <|
  0x8000000000011b3023219f698000000000008f9a3197843b80000000000000003b8bb119

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `628` pass. -/
theorem node0628_first : firstCheck 628 node0628 = true := by
  cega

/-- The fields `13` to `24` of the node `628` pass. -/
theorem node0628_second : fieldsCheck 13 12 628 node0628 = true := by
  cega

/-- The stored value of the node `629`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0629 : ℕ :=
  consChunk 288 0x800000000000019f27b34736800000000000015d939dc2688000000000000272e1d49317 <|
  consChunk 288 0x80000000000001098a397b28800000000000006d91b9784c80000000000000f642a94845 <|
  consChunk 288 0x80000000000000c178fa2f247fffffffffffffe69cbf9fa77fffffffffffffb5f3f7d202 <|
  consChunk 288 0x8000000000000050b031d0507fffffffffffff7960dc84e08000000000000041cb253b71 <|
  consChunk 288 0x800000000000004adf1762687fffffffffffffef89db1c4c7fffffffffffff9c8faab894 <|
  consChunk 288 0x7fffffffffffff8d3ed3fe4f800000000000000a69c5ba138000000000000031aa4b61ea <|
  consChunk 288 0x7fffffffffffffd2537c1c278000000000000043a767ec0f800000000000000f1f957adb <|
  consChunk 288 0x800000000000001dc8ac221b7fffffffffffffb256fdae1a80000000000000306ff92ad1 <|
  consChunk 288 0x800000000037e01c8654ebba8000000003ce60ca8d87d1617fffffffffffffe3c9315863 <|
  consChunk 288 0x800000000026c164f03ee72e800000000093c32ba00354488000000000f5ac7380a1ba36 <|
  consChunk 288 0x800000000005e85dff8edf8e800000000007c377fb1537b2800000000063f548b3f76b4b <|
  consChunk 288 0x80000000001c3413b71b906b800000000009ffbb4a3f466880000000004b1fd2911d5dcb <|
  consChunk 288 0x800000000001b84ec5b6e6a480000000001c5ab5f10abadc80000000000add08894aa7c8 <|
  consChunk 288 0x8000000000042c0d23f6e35180000000000b53c439a7b3c380000000000f40c51db1f484 <|
  consChunk 288 0x80000000000a0a5d17339224800000000005ed904b5cc2be80000000001ed1541d38b2fd <|
  consChunk 288 0x800000000010489e875a11a4800000000005b8fe0efe9a1480000000000521fd693e4209 <|
  consChunk 288 0x8000000000000011c098a24c80000000000414b353eb8e6b800000000002ecf38b4b8f79 <|
  0x8000000000011b406735dc2e8000000000008f94ad4a9c2380000000000000003c4621d6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `629` pass. -/
theorem node0629_first : firstCheck 629 node0629 = true := by
  cega

/-- The fields `13` to `24` of the node `629` pass. -/
theorem node0629_second : fieldsCheck 13 12 629 node0629 = true := by
  cega

/-- The stored value of the node `630`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0630 : ℕ :=
  consChunk 288 0x80000000000001a19d0638de8000000000000165172667568000000000000276d7b29bf2 <|
  consChunk 288 0x800000000000010de04d6799800000000000006abfb2a4de80000000000000fa8132c28b <|
  consChunk 288 0x80000000000000c2c60dc0e77fffffffffffffe4ec540e077fffffffffffffb92b423533 <|
  consChunk 288 0x800000000000004ef20f6c3f7fffffffffffff79456fe40780000000000000471e6edbc1 <|
  consChunk 288 0x80000000000000493bc195b37fffffffffffffef2d50ee327fffffffffffff984415f9d8 <|
  consChunk 288 0x7fffffffffffff89fd783975800000000000000cc98c6fb9800000000000002fba3e6377 <|
  consChunk 288 0x7fffffffffffffcf57a7de768000000000000040c98ddd16800000000000000ecfb4eb8f <|
  consChunk 288 0x800000000000001aea1b8cb97fffffffffffffb2f038340280000000000000328bc4b5c6 <|
  consChunk 288 0x8000000000392edb76a632fd8000000003cd59f917c445717fffffffffffffe075143ade <|
  consChunk 288 0x8000000000252c1316ec5d488000000000960a13a5e55f828000000000f36b7eed510f4f <|
  consChunk 288 0x80000000000623e23b0f76c0800000000007196aa67d02598000000000651cba126bb1d8 <|
  consChunk 288 0x80000000001bb77c6104c0e880000000000adb26db127c2480000000004ad0200f14cf92 <|
  consChunk 288 0x800000000001b562bfc2161a80000000001d91b2812ae7f580000000000a2fe59d906d87 <|
  consChunk 288 0x80000000000457a1ec6cb24d80000000000ac57bd7009f3680000000000ed88f3c88385c <|
  consChunk 288 0x800000000009741a4ee74442800000000005eda9618ef94280000000001f76e2d6f9c183 <|
  consChunk 288 0x80000000000fbe31d16949b980000000000611d1bfe6396780000000000587b6991a7ef7 <|
  consChunk 288 0x80000000000000121d2d09ee8000000000046d33983cf417800000000002a5a8340317ad <|
  0x8000000000011b509f2dbf688000000000008f8f10c9a8e080000000000000003d0258e9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `630` pass. -/
theorem node0630_first : firstCheck 630 node0630 = true := by
  cega

/-- The fields `13` to `24` of the node `630` pass. -/
theorem node0630_second : fieldsCheck 13 12 630 node0630 = true := by
  cega

/-- The stored value of the node `631`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0631 : ℕ :=
  consChunk 288 0x80000000000001a410339622800000000000016cbb847250800000000000027acee16bf4 <|
  consChunk 288 0x80000000000001123493cb118000000000000067d65dd0f280000000000000fec75cc17a <|
  consChunk 288 0x80000000000000c3fb105bbf7fffffffffffffe3378deb8e7fffffffffffffbc78a0bbcf <|
  consChunk 288 0x800000000000004d20a1a2e67fffffffffffff794a73b85b800000000000004c820a086b <|
  consChunk 288 0x80000000000000477000c3307fffffffffffffeed308edc67fffffffffffff93fc6d4d12 <|
  consChunk 288 0x7fffffffffffff86d1ed3d24800000000000000f2ad0495b800000000000002db9a50f3c <|
  consChunk 288 0x7fffffffffffffcc5b591f3f800000000000003dc0fec93b800000000000000e7c2a8f55 <|
  consChunk 288 0x8000000000000017f6d7615b7fffffffffffffb3b146e87780000000000000348ceb22db <|
  consChunk 288 0x80000000003a8123dda7c2558000000003cc5613985db1a27fffffffffffffdd1a2a22cd <|
  consChunk 288 0x8000000000239df99df79b298000000000984f8492afc33e8000000000f127da9b6f4c45 <|
  consChunk 288 0x80000000000660da9ccf882f8000000000067cde8dfbae838000000000663908bcddf46a <|
  consChunk 288 0x80000000001b31992c9d7d2b80000000000bc520ee368e7280000000004a6fd2a8b71cf8 <|
  consChunk 288 0x800000000001b27807ff4a8980000000001ec7b84e093b7680000000000986da3d48c2be <|
  consChunk 288 0x8000000000048765e3d139df80000000000a3bd7d0f7806d80000000000e6ea43ec5c09c <|
  consChunk 288 0x800000000008e442968967bf800000000005edbbd180a8c680000000002010b772191720 <|
  consChunk 288 0x80000000000f2d575ddd81dd800000000006672c75b49653800000000005f090018ec623 <|
  consChunk 288 0x80000000000000127bd34af6800000000004cc543ed3e40c80000000000265d339c2422c <|
  0x8000000000011b610d9a0c0d8000000000008f89a656609680000000000000003dc037de

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `631` pass. -/
theorem node0631_first : firstCheck 631 node0631 = true := by
  cega

/-- The fields `13` to `24` of the node `631` pass. -/
theorem node0631_second : fieldsCheck 13 12 631 node0631 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
