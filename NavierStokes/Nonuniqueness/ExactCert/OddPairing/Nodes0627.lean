/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0615
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5016` to `5023` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5016` to `5023`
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

* `node5016` to `node5023`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5016_first`, `_second` to `node5023_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5016`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5016 : ℕ :=
  consChunk 288 0x80000000000014281f506af88000000000009212ba61c3ab7fffffffffff6d6430cecb2e <|
  consChunk 288 0x8000000000000b04950521167fffffffffffdf0787ee329b7fffffffffffe25e42e82bfb <|
  consChunk 288 0x7ffffffffffff9f65cecec2980000000000006dd33991e857fffffffffffea2dfd84cf2b <|
  consChunk 288 0x80000000000002b39d265d357ffffffffffffd72dd8d80258000000000000e98b7d0885b <|
  consChunk 288 0x7ffffffffffffdb55b88c3337ffffffffffffc5028ff0a0180000000000008f8a3fd041e <|
  consChunk 288 0x7ffffffffffffd0c68181b3280000000000004591c3c22d280000000000001970823a855 <|
  consChunk 288 0x7ffffffffffffe6eeae350b380000000000002c62cc471427ffffffffffffd891a832914 <|
  consChunk 288 0x7ffffffffffffce0f91b69a280000000000000118f3ceb2f7ffffffffffffdbd93f91f2b <|
  consChunk 288 0x800000013cfc398cb0f0833880000000bdd719cd235fab6b7fffffffffffff5af21c3849 <|
  consChunk 288 0x800000003e3c97af819a15818000000026768ba07ccf84c780000000959d7ede14a921ad <|
  consChunk 288 0x80000000010b69fd39f749118000000016e74cdf3ff61182800000000f8ea6d8ab1fdf6e <|
  consChunk 288 0x80000000036eb790fba7d1a880000000074bdddadcee9a74800000000711bc6d06e76bd5 <|
  consChunk 288 0x8000000000a7711f29aa1a0d80000000033f4fb832d6f24e800000000027e4fd8f4dab8e <|
  consChunk 288 0x8000000000db71ca08c2141c8000000000585e745d356d1a80000000016a70a2d9bdd5a7 <|
  consChunk 288 0x8000000000c74718fdea40a180000000004a55e63dd5bf6480000000005c7d2c10373bab <|
  consChunk 288 0x800000000018cf28f32fb17180000000005ce1b96a296f2180000000005acaf6f4eb8c95 <|
  consChunk 288 0x8000000000001697aa55d662800000000012cb2a913f51e2800000000078ba32b08c4441 <|
  0x8000000000054f1d525827d58000000000057dfb39c67714800000000000000409908930

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5016` pass. -/
theorem node5016_first : firstCheck 5016 node5016 = true := by
  cega

/-- The fields `13` to `24` of the node `5016` pass. -/
theorem node5016_second : fieldsCheck 13 12 5016 node5016 = true := by
  cega

/-- The stored value of the node `5017`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5017 : ℕ :=
  consChunk 288 0x80000000000014241325c9598000000000008eb3abaa85007fffffffffff71a16d0d5fcc <|
  consChunk 288 0x8000000000000b3c1c16a70a7fffffffffffdfdb196406f57fffffffffffe28bd7a23783 <|
  consChunk 288 0x7ffffffffffff9d60b6488da80000000000006e0d0e44df87fffffffffffeacf0d9bf420 <|
  consChunk 288 0x80000000000002d93b767e797ffffffffffffd6f3ae053c38000000000000e3bf15e3f99 <|
  consChunk 288 0x7ffffffffffffdbf3dcc8f1e7ffffffffffffc546dda907680000000000008b6cb972070 <|
  consChunk 288 0x7ffffffffffffd1c5203c5b7800000000000045a8605fa5a80000000000001776ec27316 <|
  consChunk 288 0x7ffffffffffffe8d0b59d2e980000000000002a4ad785d2f7ffffffffffffd8b2b646887 <|
  consChunk 288 0x7ffffffffffffd0666d1ab6b8000000000000005fb0fd20a7ffffffffffffdad06738762 <|
  consChunk 288 0x80000000ff6e166f980d2547800000009bf770cadbd4da777fffffffffffff65298e6dbc <|
  consChunk 288 0x8000000033cb4ef1c6fff503800000001ea9c65b3d61f720800000007c26632aa221d09b <|
  consChunk 288 0x8000000000cbc66b7832ce098000000013421a1a21f263d1800000000c535d4532591aea <|
  consChunk 288 0x8000000002bf04fe4e013b488000000006206573483e032f80000000059f5520c95cdbce <|
  consChunk 288 0x8000000000872f0688fd29108000000002cafea97ea31f9a800000000023bf0357ad5c22 <|
  consChunk 288 0x8000000000b23028ae7ea69180000000004f8e90e0b25e6a80000000011e2ae111f55d2c <|
  consChunk 288 0x8000000000a048da0959e58280000000003c8af4113c839480000000005355471aac21c8 <|
  consChunk 288 0x800000000018428d9fb688ec80000000004bcab15035204080000000004fd915b661220f <|
  consChunk 288 0x80000000000015b7ea56cfc58000000000120e2e0d48d3ad80000000006374c7a669dc27 <|
  0x800000000004c3478d4abe338000000000050d9dcd211e6d8000000000000003ee83c6cd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5017` pass. -/
theorem node5017_first : firstCheck 5017 node5017 = true := by
  cega

/-- The fields `13` to `24` of the node `5017` pass. -/
theorem node5017_second : fieldsCheck 13 12 5017 node5017 = true := by
  cega

/-- The stored value of the node `5018`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5018 : ℕ :=
  consChunk 288 0x800000000000144c7ed14a518000000000008b9de85d37137fffffffffff758d07409955 <|
  consChunk 288 0x8000000000000b79ed2ab4557fffffffffffe08aa1c5fd1b7fffffffffffe2aaf19ec3af <|
  consChunk 288 0x7ffffffffffff9af8d90f56380000000000006e3c979a6107fffffffffffeb589092b97a <|
  consChunk 288 0x80000000000002f90d7bf3747ffffffffffffd6378fbd0a98000000000000dea6ecfe6c4 <|
  consChunk 288 0x7ffffffffffffdc3115b06a87ffffffffffffc57227e244f800000000000087d44c42779 <|
  consChunk 288 0x7ffffffffffffd2a7ef7bcf3800000000000045d02f5fec2800000000000015c9395c504 <|
  consChunk 288 0x7ffffffffffffea680c259be80000000000002896a904e687ffffffffffffd8c647c639d <|
  consChunk 288 0x7ffffffffffffd26ea18ae8e7ffffffffffffffc45ecc0f77ffffffffffffd9cf71bc6e8 <|
  consChunk 288 0x80000000cc98d2929041097d800000007f98e6a4819d069f7fffffffffffff6fb3926268 <|
  consChunk 288 0x800000002af8bc7fc66999a780000000184789a87958bdf28000000066b40df5393c5b33 <|
  consChunk 288 0x800000000099f683d9c71848800000001027ade2b1dd767f8000000009b19262f7f50805 <|
  consChunk 288 0x80000000022e2ce0e991c2f2800000000522286223b3784e800000000470819a2be426cc <|
  consChunk 288 0x80000000006ca70591eae494800000000266465648fb93a5800000000020c2910d30a1db <|
  consChunk 288 0x8000000000902bb73f48e39a800000000047741294a3b1938000000000dfd6a77be4fe1c <|
  consChunk 288 0x80000000007fe47ecae8f10380000000003126cf08fbcdd280000000004b1c6f4411c40d <|
  consChunk 288 0x80000000001798553eee5e5280000000003db428ae6854e28000000000460560e409f08f <|
  consChunk 288 0x80000000000014de9d38ee2e8000000000114e922d9ef50680000000005178bb5bc2660c <|
  0x80000000000442879ebdfcdb800000000004aa0027c27d2a8000000000000003d42334c6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5018` pass. -/
theorem node5018_first : firstCheck 5018 node5018 = true := by
  cega

/-- The fields `13` to `24` of the node `5018` pass. -/
theorem node5018_second : fieldsCheck 13 12 5018 node5018 = true := by
  cega

/-- The stored value of the node `5019`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5019 : ℕ :=
  consChunk 288 0x800000000000148fe1ffee0f80000000000088b6b4fb25c47fffffffffff793b9f6fbf85 <|
  consChunk 288 0x8000000000000bb7ea85e3c97fffffffffffe1215b8f23717fffffffffffe2c4f8b708f9 <|
  consChunk 288 0x7ffffffffffff987285d46a380000000000006e48d2e97e67fffffffffffebd11d327b2a <|
  consChunk 288 0x800000000000031300228b3a7ffffffffffffd52da2bb7e88000000000000da0b1f32619 <|
  consChunk 288 0x7ffffffffffffdc3100fe1f77ffffffffffffc59695c969b8000000000000849ea44c84e <|
  consChunk 288 0x7ffffffffffffd3764b87f4f800000000000045f597008248000000000000145c120d125 <|
  consChunk 288 0x7ffffffffffffebc158ef5778000000000000272c496986f7ffffffffffffd8d7ad38959 <|
  consChunk 288 0x7ffffffffffffd439e33ab017ffffffffffffff45435209c7ffffffffffffd8e1ecaba98 <|
  consChunk 288 0x80000000a2e615b42c0602d48000000067fe0ec5b3c01c8f7fffffffffffff7a72044db0 <|
  consChunk 288 0x80000000238d65a7a862ab0d800000001317a732c656f2d28000000054b9664dc4c8d06a <|
  consChunk 288 0x8000000000737a374287aa3e800000000d863e4bc7ded15e800000000790f59e32c4df73 <|
  consChunk 288 0x8000000001b7a98c847a7e0b80000000044b33f52771075780000000037ac193d558dcf8 <|
  consChunk 288 0x800000000056f5910ad85d9f80000000020f5beb6104e63f80000000001e98ffd5d47d00 <|
  consChunk 288 0x80000000007445837633b9b68000000000400a81d8e1e1478000000000ad5913ded73127 <|
  consChunk 288 0x80000000006531241e210386800000000027ca7de282511a800000000043be605506979f <|
  consChunk 288 0x800000000016d4fe6f89a45980000000003224f48141503e80000000003d3e6f89c5538d <|
  consChunk 288 0x800000000000140be25c90e78000000000108e66644587ef8000000000425bc2e6bd21fe <|
  0x800000000003cc6be0706ff1800000000004509d469103368000000000000003ba6f53c3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5019` pass. -/
theorem node5019_first : firstCheck 5019 node5019 = true := by
  cega

/-- The fields `13` to `24` of the node `5019` pass. -/
theorem node5019_second : fieldsCheck 13 12 5019 node5019 = true := by
  cega

/-- The stored value of the node `5020`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5020 : ℕ :=
  consChunk 288 0x80000000000014e059b03ebe80000000000085e960880b6d7fffffffffff7cbdaa787588 <|
  consChunk 288 0x8000000000000bf1752ae8097fffffffffffe1a83f32b28b7fffffffffffe2e112f3e8e6 <|
  consChunk 288 0x7ffffffffffff96021e9266180000000000006e202c3e67c7fffffffffffec3e031c049c <|
  consChunk 288 0x80000000000003272d59319d7ffffffffffffd3ff4803ce28000000000000d5bf4aa1a9f <|
  consChunk 288 0x7ffffffffffffdc0fe41a8cd7ffffffffffffc5c1d424023800000000000081afca6f3bd <|
  consChunk 288 0x7ffffffffffffd43648946b18000000000000460a00164d9800000000000013254f64f4c <|
  consChunk 288 0x7ffffffffffffece7ae0bbf0800000000000025f692631ef7ffffffffffffd8ef5c27f96 <|
  consChunk 288 0x7ffffffffffffd5d6c28d8c07fffffffffffffee02e85f457ffffffffffffd81022e87d1 <|
  consChunk 288 0x8000000080ebedcc74a3c3ae80000000547aaed615e1f9d17fffffffffffff8548123e4d <|
  consChunk 288 0x800000001d5736ef01af974a800000000ee88be6b0279bcc8000000045b7ccabce06c0b1 <|
  consChunk 288 0x8000000000562ab77d7489e8800000000b4da0f0d81cf06b8000000005dc2a728f0c9792 <|
  consChunk 288 0x8000000001577032623bd5c780000000039628a316efb4e08000000002b4d2862fa49a12 <|
  consChunk 288 0x80000000004552c2cd400e618000000001c4976f54d443e880000000001cff391512b072 <|
  consChunk 288 0x80000000005d81da45f9d5348000000000394b3fe71ca914800000000084d21d230ad026 <|
  consChunk 288 0x80000000004f5b86ee04d78e80000000002022be272a38d380000000003d279d64f0c823 <|
  consChunk 288 0x800000000015fd3f02b5d28f800000000028b3856efcf8bb800000000035715e139407fc <|
  consChunk 288 0x800000000000133fd02f4e3580000000000fcf76664bda89800000000035bc2ff9589a63 <|
  0x8000000000036077ac7a5a21800000000003fd96b4cca1b38000000000000003a16806d0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5020` pass. -/
theorem node5020_first : firstCheck 5020 node5020 = true := by
  cega

/-- The fields `13` to `24` of the node `5020` pass. -/
theorem node5020_second : fieldsCheck 13 12 5020 node5020 = true := by
  cega

/-- The stored value of the node `5021`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5021 : ℕ :=
  consChunk 288 0x800000000000153325f58d5a80000000000083266937b08a7fffffffffff801ffb8feb1e <|
  consChunk 288 0x8000000000000c2334b42f687fffffffffffe2264e2e11e57fffffffffffe30478df5089 <|
  consChunk 288 0x7ffffffffffff93ce5b57baf80000000000006db747e38a37fffffffffffeca3741190c3 <|
  consChunk 288 0x8000000000000335d1bea9117ffffffffffffd2cc8192acb8000000000000d1a107e3642 <|
  consChunk 288 0x7ffffffffffffdbe3a1aa2547ffffffffffffc5fdc21c39980000000000007ef161e6f53 <|
  consChunk 288 0x7ffffffffffffd4ecd419fbb8000000000000460313382da8000000000000121bf384a1a <|
  consChunk 288 0x7ffffffffffffede49f2ae56800000000000024e49b098f27ffffffffffffd9135fb2ac8 <|
  consChunk 288 0x7ffffffffffffd751090d1d77fffffffffffffe92a68c01c7ffffffffffffd75fa1497de <|
  consChunk 288 0x80000000656b759827fa5ee5800000004474015cda89b0fc7fffffffffffff901ade19ac <|
  consChunk 288 0x800000001829716dc0a3a77e800000000b8eef064dac9a9480000000393eb76827910b44 <|
  consChunk 288 0x800000000040337c8505ff5e80000000096f4ae54978bd1a8000000004809e9181985175 <|
  consChunk 288 0x800000000109edc883dfa1088000000002fe37ccd0212d8b8000000002169fb96fff569b <|
  consChunk 288 0x80000000003710bece0d7c62800000000184751a8341db2080000000001bc2850fb9be5a <|
  consChunk 288 0x80000000004b0610aa92bf2e8000000000332e0d22d845908000000000649adcb328ae5b <|
  consChunk 288 0x80000000003da6398d8097f7800000000019e7431431cadd800000000037459ae7a217a0 <|
  consChunk 288 0x80000000001515ca75fd3a3380000000002104bac020773b80000000002e8a7d501e1635 <|
  consChunk 288 0x800000000000127a746a1ecd80000000000f1349fb289f2680000000002b414a1f94eaa5 <|
  0x800000000002fe25facce2d7800000000003b0af9b0b64bd8000000000000003890c9bfa

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5021` pass. -/
theorem node5021_first : firstCheck 5021 node5021 = true := by
  cega

/-- The fields `13` to `24` of the node `5021` pass. -/
theorem node5021_second : fieldsCheck 13 12 5021 node5021 = true := by
  cega

/-- The stored value of the node `5022`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5022 : ℕ :=
  consChunk 288 0x800000000000158035f75c528000000000008062adbf375c7fffffffffff836c488d2079 <|
  consChunk 288 0x8000000000000c4ae2deae9e7fffffffffffe2a0da9adc577fffffffffffe332c46d61b4 <|
  consChunk 288 0x7ffffffffffff91f269e4d1180000000000006d07e4cd69a7fffffffffffed04ab8330ac <|
  consChunk 288 0x800000000000033f439762bd7ffffffffffffd1ad47002ca8000000000000cd967735698 <|
  consChunk 288 0x7ffffffffffffdbbca38ffea7ffffffffffffc65111dabb080000000000007c51ebf9b0e <|
  consChunk 288 0x7ffffffffffffd59dd6416db800000000000045da0403090800000000000011381bcb171 <|
  consChunk 288 0x7ffffffffffffeec05d62c38800000000000023e928a5ca27ffffffffffffd947c09bfc3 <|
  consChunk 288 0x7ffffffffffffd8b2146b3b47fffffffffffffe5a0c5b8437ffffffffffffd6d3b091d98 <|
  consChunk 288 0x800000004f4e9a22795e006d80000000376071ea70b584267fffffffffffff9ad1efb995 <|
  consChunk 288 0x8000000013dc78cf4dda30138000000008e5674704d8e657800000002eeb07faf39a512d <|
  consChunk 288 0x8000000000300a8ca92fd4058000000007de45f69a8f6dcb80000000036e55ebf648b762 <|
  consChunk 288 0x8000000000cc016b997b01dd80000000027f1e398ddafd8e8000000001992db7542587f8 <|
  consChunk 288 0x80000000002b99bfa04b549080000000014d957e386a293b80000000001abd9fbb858dc4 <|
  consChunk 288 0x80000000003c15e7427f43ff80000000002da983343a3f8b80000000004b42ac959f44d2 <|
  consChunk 288 0x80000000002f6938be24bfb2800000000014d9d4cd75105080000000003206d99733f5d4 <|
  consChunk 288 0x80000000001423243bb43dad80000000001aca95ddb1f03980000000002875e7319b14b7 <|
  consChunk 288 0x80000000000011bbd4701df080000000000e5b273a4c8f728000000000229b5a454c1741 <|
  0x800000000002a4ec24ce578b80000000000369a5670951558000000000000003715bf514

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5022` pass. -/
theorem node5022_first : firstCheck 5022 node5022 = true := by
  cega

/-- The fields `13` to `24` of the node `5022` pass. -/
theorem node5022_second : fieldsCheck 13 12 5022 node5022 = true := by
  cega

/-- The stored value of the node `5023`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5023 : ℕ :=
  consChunk 288 0x80000000000015c1bbdff9318000000000007d96ae8346bd7fffffffffff86a9a68619a6 <|
  consChunk 288 0x8000000000000c671b64b48b7fffffffffffe31bca1dfb907fffffffffffe36e3971f45e <|
  consChunk 288 0x7ffffffffffff907fe3a536c80000000000006c0fda600ee7fffffffffffed6413b2d8c0 <|
  consChunk 288 0x8000000000000343eafeea537ffffffffffffd0b2c4fc8b68000000000000c98ce736be9 <|
  consChunk 288 0x7ffffffffffffdba6b5e2d407ffffffffffffc6bfdb06a5d800000000000079c41559a23 <|
  consChunk 288 0x7ffffffffffffd64c52d34e98000000000000458aec2482280000000000001072ef6459e <|
  consChunk 288 0x7ffffffffffffef81d5e30d1800000000000022fa26c74307ffffffffffffd98ee3c8527 <|
  consChunk 288 0x7ffffffffffffda012d640167fffffffffffffe33b8fe2527ffffffffffffd66dc3f7a38 <|
  consChunk 288 0x800000003da5433d8795171c800000002cc6f241d53e35847fffffffffffffa5577b906e <|
  consChunk 288 0x80000000104d8a921b7bb0338000000006cbef4faa1cfa838000000026662e1eb8920dae <|
  consChunk 288 0x80000000002468748e39936680000000068f1e09d5a1a5d6800000000297b0a198fb5c02 <|
  consChunk 288 0x80000000009af4fe11d51ff58000000002151c429acfd10b80000000013682da9a080c72 <|
  consChunk 288 0x8000000000226ded92cc801e80000000011ebcc33d9497d3800000000019d61df3fecb20 <|
  consChunk 288 0x80000000003010b67ccf629d800000000028b3802e8812e28000000000378b772effdde5 <|
  consChunk 288 0x80000000002411086316e0da800000000010c55ddbced90180000000002d5af663f2a3c1 <|
  consChunk 288 0x800000000013297d6bff4063800000000015c2e0ee3f92e18000000000231ff878f8abdf <|
  consChunk 288 0x8000000000001103edc7c92b80000000000da81682414e3180000000001b8378bf21de92 <|
  0x800000000002543c10792cc1800000000003283047155e5d80000000000000035a546e63

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5023` pass. -/
theorem node5023_first : firstCheck 5023 node5023 = true := by
  cega

/-- The fields `13` to `24` of the node `5023` pass. -/
theorem node5023_second : fieldsCheck 13 12 5023 node5023 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
