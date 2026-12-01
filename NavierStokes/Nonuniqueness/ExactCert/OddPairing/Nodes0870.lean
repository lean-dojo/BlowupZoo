/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0858
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6960` to `6967` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6960` to `6967`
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

* `node6960` to `node6967`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6960_first`, `_second` to `node6967_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6960`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6960 : ℕ :=
  consChunk 288 0x80000000000003113050b2f27ffffffffffffdc71fd8ef207ffffffffffffb2bd8924544 <|
  consChunk 288 0x7fffffffffffff03054b6b407ffffffffffffdf94e3071de80000000000001f6c4f95305 <|
  consChunk 288 0x7fffffffffffffd943bbe7057ffffffffffffe7c45aaa49a7ffffffffffffec05083e34e <|
  consChunk 288 0x7ffffffffffffe1d4c304e7b7ffffffffffffed8ced3ae647fffffffffffffd659e706d3 <|
  consChunk 288 0x7fffffffffffff71944b171480000000000000633fa50e3e800000000000007da5fddc2e <|
  consChunk 288 0x7fffffffffffffc9d262c0c97fffffffffffff8ed32ca5dd80000000000000f187121f19 <|
  consChunk 288 0x7fffffffffffff269b69c72280000000000000871e3511ea8000000000000052854a9668 <|
  consChunk 288 0x7fffffffffffffad6537abb9800000000000009ddba1182e80000000000000517efb4354 <|
  consChunk 288 0x8000000023e32382f3de21e38000000009806b0615fa188b800000000000004a837e91fd <|
  consChunk 288 0x8000000004ba4816c2a536d08000000005edf91e8dc4d674800000000cd26f1fe3f9babe <|
  consChunk 288 0x8000000000384df3de68b1478000000001c3b90e9d70eae880000000025dd51272ab9e28 <|
  consChunk 288 0x80000000005b44159c523a898000000000a7618948ded03e8000000000e867b7c0c12de0 <|
  consChunk 288 0x800000000014e6829bcf20cb80000000004bed47e3cd30b1800000000016302000902866 <|
  consChunk 288 0x80000000001f077b141f9dbb800000000008c1e0a3ad0bae80000000001e6c07c6f87dd9 <|
  consChunk 288 0x80000000000ae29c52a1c29a80000000000a67a2b8d42b9180000000000c76f01b6b3230 <|
  consChunk 288 0x8000000000048c6a1ce42d96800000000012690941a8d6d580000000000852319ca6da6b <|
  consChunk 288 0x800000000000018b48f10dac800000000004843bfa68e0a7800000000005c602b71ce44b <|
  0x80000000000255dbbb75603180000000000255d5121b26e38000000000000000cea257d8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6960` pass. -/
theorem node6960_first : firstCheck 6960 node6960 = true := by
  cega

/-- The fields `13` to `24` of the node `6960` pass. -/
theorem node6960_second : fieldsCheck 13 12 6960 node6960 = true := by
  cega

/-- The stored value of the node `6961`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6961 : ℕ :=
  consChunk 288 0x8000000000000368a936821a7ffffffffffffe344157c4f07ffffffffffffad8f7dc5a07 <|
  consChunk 288 0x7fffffffffffff1f668374997ffffffffffffdc49d425c0180000000000001d00c94625d <|
  consChunk 288 0x7fffffffffffffc1c61205647ffffffffffffe7f25cda88c7ffffffffffffea3526137f0 <|
  consChunk 288 0x7ffffffffffffe15616f2a5e7ffffffffffffec16addeba77fffffffffffffe0fe773662 <|
  consChunk 288 0x7fffffffffffff61d598dc6e80000000000000605ffc234e8000000000000085b4d29661 <|
  consChunk 288 0x7fffffffffffffc8e89242557fffffffffffff912809e41380000000000000f90b4f18bd <|
  consChunk 288 0x7fffffffffffff1d860de2f780000000000000933282ab9c8000000000000051ed688216 <|
  consChunk 288 0x7fffffffffffffa5f9f008bc80000000000000a1b7b0ec088000000000000051189c7967 <|
  consChunk 288 0x8000000024bedd5b66c049038000000009d0fdff21c2c3fe800000000000004bdcdfcb33 <|
  consChunk 288 0x8000000004dce26a3e8d614280000000060f6832409c9346800000000d2fa37007daf0fe <|
  consChunk 288 0x80000000003925d81536a2208000000001d0792e6350841880000000026b8e47876b4758 <|
  consChunk 288 0x80000000005e0739e085c6d28000000000abc490533708a78000000000ee30c4a3070342 <|
  consChunk 288 0x8000000000155acd51a7adda80000000004e0188dcdb24178000000000167a2c17aad45a <|
  consChunk 288 0x80000000001fbd7d6aea21ae8000000000090864fb3c455c80000000001f5fff80afb062 <|
  consChunk 288 0x80000000000b4ffdd80810eb80000000000a9c7ac9c72ad680000000000cc627195ebae9 <|
  consChunk 288 0x800000000004af06bddb06fa800000000012d2324a9129b3800000000008abf4e990dc0b <|
  consChunk 288 0x80000000000001979d16ee82800000000004a187e1984768800000000005f98b3be3ca0f <|
  0x8000000000025f05955069898000000000025ff715ed0c598000000000000000d25559f2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6961` pass. -/
theorem node6961_first : firstCheck 6961 node6961 = true := by
  cega

/-- The fields `13` to `24` of the node `6961` pass. -/
theorem node6961_second : fieldsCheck 13 12 6961 node6961 = true := by
  cega

/-- The stored value of the node `6962`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6962 : ℕ :=
  consChunk 288 0x80000000000003c4a34376507ffffffffffffea847d229c57ffffffffffffa8207ba3b21 <|
  consChunk 288 0x7fffffffffffff3da8a3255d7ffffffffffffd8d403685dd80000000000001a6aaf872f4 <|
  consChunk 288 0x7fffffffffffffa8eac8c4a57ffffffffffffe8283212e497ffffffffffffe84e8dc7e3f <|
  consChunk 288 0x7ffffffffffffe0d6f6d12467ffffffffffffea8e40370177fffffffffffffec45cd2817 <|
  consChunk 288 0x7fffffffffffff51454e1a9d800000000000005d3e4b08c8800000000000008e180baccf <|
  consChunk 288 0x7fffffffffffffc805b3578d7fffffffffffff93bb41e8678000000000000100c527e16e <|
  consChunk 288 0x7fffffffffffff141ca39381800000000000009fe1791dc080000000000000513bca7ba6 <|
  consChunk 288 0x7fffffffffffff9e3282570c80000000000000a5a2725bff80000000000000509a0c7d5e <|
  consChunk 288 0x8000000025a285cb241677f2800000000a24dfbd9866c8bc800000000000004d334244a5 <|
  consChunk 288 0x800000000500cc316beb1771800000000631fe1f88753bb1800000000d905d163841a2fe <|
  consChunk 288 0x80000000003a048cf69efa0e8000000001ddb049cb90a877800000000279c5dd6b973258 <|
  consChunk 288 0x800000000060e8ea37ad67ed8000000000b04e1a627fbf7f8000000000f432c3b60f7118 <|
  consChunk 288 0x800000000015d2dbf2e831118000000000502748c06c81ca800000000016c41805ebbb70 <|
  consChunk 288 0x80000000002078ed7f37484c80000000000951170744317e800000000020604abd1c249a <|
  consChunk 288 0x80000000000bc39b22cc84ba80000000000ad2d0836feb3680000000000d178c9dc71496 <|
  consChunk 288 0x800000000004d278c1dacc678000000000133e2000565e5c800000000009095caf773564 <|
  consChunk 288 0x80000000000001a464ddd4ab800000000004bf62b92c62678000000000062fc74934edd6 <|
  0x80000000000268659a2bc7898000000000026a591ef6d9818000000000000000d61ed534

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6962` pass. -/
theorem node6962_first : firstCheck 6962 node6962 = true := by
  cega

/-- The fields `13` to `24` of the node `6962` pass. -/
theorem node6962_second : fieldsCheck 13 12 6962 node6962 = true := by
  cega

/-- The stored value of the node `6963`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6963 : ℕ :=
  consChunk 288 0x800000000000042555df48957fffffffffffff238f0f74017ffffffffffffa26d6fa7ad5 <|
  consChunk 288 0x7fffffffffffff5de653a2a27ffffffffffffd5316209ec6800000000000017a7abb6c92 <|
  consChunk 288 0x7fffffffffffff8e9f1704527ffffffffffffe86662254907ffffffffffffe6502973b5c <|
  consChunk 288 0x7ffffffffffffe057927212e7ffffffffffffe8f2c1b227e7ffffffffffffff838c4bf8d <|
  consChunk 288 0x7fffffffffffff3fd8d8a3a68000000000000059d6c8c3a88000000000000096d35ddda2 <|
  consChunk 288 0x7fffffffffffffc72a592cb27fffffffffffff9690f90d6d8000000000000108b55b2568 <|
  consChunk 288 0x7fffffffffffff0a5cc0be8280000000000000ad3297763c80000000000000506ecfa3d1 <|
  consChunk 288 0x7fffffffffffff960ad271f580000000000000a99b82f9118000000000000050015d5196 <|
  consChunk 288 0x80000000268e7589c3a1e346800000000a7c3768730c8881800000000000004e8558fff3 <|
  consChunk 288 0x80000000052612cf42dad6b5800000000655c62eccc5a6e9800000000df4c11e7500a3e4 <|
  consChunk 288 0x80000000003aea608d9f34768000000001eb62949216e7ae800000000288809a4b048354 <|
  consChunk 288 0x800000000063ea6f16949e3b8000000000b4ff4330426ba18000000000fa6fdc9edf3992 <|
  consChunk 288 0x8000000000164edb362eab058000000000525efa3567fd7a8000000000170dba5362cd69 <|
  consChunk 288 0x80000000002139ef9706c9b18000000000099c086514d71a8000000000216d8041d314d3 <|
  consChunk 288 0x80000000000c3dc6121d00ac80000000000b0ab3ca08871180000000000d6b23f3befca5 <|
  consChunk 288 0x800000000004f6c30db17ca6800000000013acdf5f16b5ca8000000000096a8c9561eb40 <|
  consChunk 288 0x80000000000001b1a52e4eb5800000000004ddcdba2886c280000000000668d9f69c3d14 <|
  0x80000000000271fd38166d4080000000000274fcf68a9a2c8000000000000000d9ff7525

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6963` pass. -/
theorem node6963_first : firstCheck 6963 node6963 = true := by
  cega

/-- The fields `13` to `24` of the node `6963` pass. -/
theorem node6963_second : fieldsCheck 13 12 6963 node6963 = true := by
  cega

/-- The stored value of the node `6964`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6964 : ℕ :=
  consChunk 288 0x800000000000048afab72ed87fffffffffffffa676fe4c5f7ffffffffffff9c7327e67a8 <|
  consChunk 288 0x7fffffffffffff803b609d597ffffffffffffd15fcd1433e800000000000014b54d73feb <|
  consChunk 288 0x7fffffffffffff72cf70caa27ffffffffffffe8ad7c400ba7ffffffffffffe438da91ce8 <|
  consChunk 288 0x7ffffffffffffdfd81cdf3127ffffffffffffe743471f4808000000000000004e075bd2a <|
  consChunk 288 0x7fffffffffffff2d853c7e27800000000000005625776781800000000000009fea7bdd4e <|
  consChunk 288 0x7fffffffffffffc6573b8c7a7fffffffffffff99ad8485658000000000000110dca4abc3 <|
  consChunk 288 0x7fffffffffffff0043ea514880000000000000bb2da210b2800000000000004f84bfd428 <|
  consChunk 288 0x7fffffffffffff8d7e9ff02e80000000000000ada25db4be800000000000004f4c889852 <|
  consChunk 288 0x8000000027830b577527c5b8800000000ad72ed465c8417d800000000000004fd1bdfeb2 <|
  consChunk 288 0x80000000054cc4c1551a0d3680000000067accc8a4863677800000000e5cf74f2956df48 <|
  consChunk 288 0x80000000003bd7ac71c802d68000000001f994b002890875800000000297c3d128217bc6 <|
  consChunk 288 0x8000000000670d2edf42a6438000000000b9d9530bbcc9ff800000000100ea79c8dd45aa <|
  consChunk 288 0x800000000016cef9f109c484800000000054a92243ad0ad180000000001756ec50533aed <|
  consChunk 288 0x80000000002200ae4ad5a974800000000009e94a9eaaeaa680000000002288447b9a5664 <|
  consChunk 288 0x80000000000cbed6c0056bba80000000000b4435191f267680000000000dc0f3faee64b1 <|
  consChunk 288 0x8000000000051be82afbdfd58000000000141e802c318d67800000000009cfa933e7b247 <|
  consChunk 288 0x80000000000001bf632ddffd800000000004fcc9d1e59386800000000006a4e896b3ccc0 <|
  0x8000000000027bcdfd77f03b8000000000027fe48a845f1e8000000000000000ddf7eb7c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6964` pass. -/
theorem node6964_first : firstCheck 6964 node6964 = true := by
  cega

/-- The fields `13` to `24` of the node `6964` pass. -/
theorem node6964_second : fieldsCheck 13 12 6964 node6964 = true := by
  cega

/-- The stored value of the node `6965`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6965 : ℕ :=
  consChunk 288 0x80000000000004f5cd7714c2800000000000003163848ce17ffffffffffff962e581e1ea <|
  consChunk 288 0x7fffffffffffffa4c47c6c497ffffffffffffcd5d11991f7800000000000011910e9e192 <|
  consChunk 288 0x7fffffffffffff5567bd14317ffffffffffffe8fe15ba3ca7ffffffffffffe2077dce538 <|
  consChunk 288 0x7ffffffffffffdf58cb0902f7ffffffffffffe57edf4c31b80000000000000124600d6d7 <|
  consChunk 288 0x7fffffffffffff1a3f30d7a88000000000000052261edfc880000000000000a960eff99d <|
  consChunk 288 0x7fffffffffffffc58d51c0327fffffffffffff9d155ad95a80000000000001193bc9c353 <|
  consChunk 288 0x7ffffffffffffef5cf89296180000000000000c9da8f7d73800000000000004e7bc75434 <|
  consChunk 288 0x7fffffffffffff848988a30280000000000000b1b64930a0800000000000004e797b7ea7 <|
  consChunk 288 0x800000002880ad67ce9313f1800000000b35f2f216b3b0a7800000000000005116f9d527 <|
  consChunk 288 0x800000000574f1fc83352d608000000006a11fe8ee52cd11800000000ec92ae26ed7fb1f <|
  consChunk 288 0x80000000003cccdaac4fb1f38000000002084bdbd754d6a08000000002a7959d892ca8aa <|
  consChunk 288 0x80000000006a52b7dbaaebb88000000000beddd860dcaec4800000000107a565225e3584 <|
  consChunk 288 0x8000000000175368fa4140a18000000000570663831ab0198000000000179f8e0a3ff402 <|
  consChunk 288 0x800000000022cd5e16b6ef9680000000000a38eee536acfc800000000023b14dcd02ac66 <|
  consChunk 288 0x80000000000d472d2c92ae8280000000000b7f65669ebfbd80000000000e1909edbcba0b <|
  consChunk 288 0x80000000000541ea09c827e38000000000149316cd0714a480000000000a38d7efddd139 <|
  consChunk 288 0x80000000000001cda44255148000000000051c574fe51b05800000000006e41b2816439a <|
  0x80000000000285d9977246a78000000000028b11e91923638000000000000000e208f061

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6965` pass. -/
theorem node6965_first : firstCheck 6965 node6965 = true := by
  cega

/-- The fields `13` to `24` of the node `6965` pass. -/
theorem node6965_second : fieldsCheck 13 12 6965 node6965 = true := by
  cega

/-- The stored value of the node `6966`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6966 : ℕ :=
  consChunk 288 0x80000000000005660b9d3c9c80000000000000c4bc6f80287ffffffffffff8f9b9cb6015 <|
  consChunk 288 0x7fffffffffffffcb9f1b27287ffffffffffffc926ef8898a80000000000000e38559cd45 <|
  consChunk 288 0x7fffffffffffff3653792c977ffffffffffffe958c9357527ffffffffffffdfbaed95365 <|
  consChunk 288 0x7ffffffffffffded9d2fab6d7ffffffffffffe3a494da8fb8000000000000020726d86c3 <|
  consChunk 288 0x7fffffffffffff05fb334a0a800000000000004dd447ffb180000000000000b33a012edd <|
  consChunk 288 0x7fffffffffffffc4cde64d4e7fffffffffffffa0cd0935238000000000000121d3a16655 <|
  consChunk 288 0x7ffffffffffffeeafce2fba680000000000000d9417c640c800000000000004d51f2816c <|
  consChunk 288 0x7fffffffffffff7b2708f4a480000000000000b5d6497c21800000000000004d861f98a3 <|
  consChunk 288 0x800000002987ca624544a8bc800000000b98b41676ebccde80000000000000525387645b <|
  consChunk 288 0x80000000059eac2731f1fe188000000006c8cf666f529973800000000f398af9f902c3e9 <|
  consChunk 288 0x80000000003dca68b62f67e88000000002178e14b1b53d4b8000000002b7fd074196dbf3 <|
  consChunk 288 0x80000000006dbcc608e7d7038000000000c40eb740b0fdd180000000010ea3d903bb19bc <|
  consChunk 288 0x800000000017dc5b29b1694c8000000000597784ea1b6718800000000017e78890139b10 <|
  consChunk 288 0x800000000023a03f78d9e8cc80000000000a8b05f17a88a5800000000024e967272e3fb8 <|
  consChunk 288 0x80000000000dd73252a7bd5c80000000000bbc5618286f5580000000000e737b042b846e <|
  consChunk 288 0x80000000000568c9d0bcf3138000000000150abd5bebc2d680000000000aa63ee2ca7fa9 <|
  consChunk 288 0x80000000000001dc6e154b828000000000053c75a35179b7800000000007269ca5cdba89 <|
  0x800000000002902184dd7e678000000000029686f88ca2618000000000000000e63342b7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6966` pass. -/
theorem node6966_first : firstCheck 6966 node6966 = true := by
  cega

/-- The fields `13` to `24` of the node `6966` pass. -/
theorem node6966_second : fieldsCheck 13 12 6966 node6966 = true := by
  cega

/-- The stored value of the node `6967`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6967 : ℕ :=
  consChunk 288 0x80000000000005dbf47774af8000000000000160ed938e0e7ffffffffffff88b77b5f0f0 <|
  consChunk 288 0x7ffffffffffffff4e97093167ffffffffffffc4bb1a554dc80000000000000aa8751eec7 <|
  consChunk 288 0x7fffffffffffff157dbf62b57ffffffffffffe9be365df8c7ffffffffffffdd5202bd500 <|
  consChunk 288 0x7ffffffffffffde5b6bd50097ffffffffffffe1b36ece68e800000000000002f6ea0ca8e <|
  consChunk 288 0x7ffffffffffffef0ad8bf3a980000000000000492b38456a80000000000000bd78a95820 <|
  consChunk 288 0x7fffffffffffffc41a9fcf4d7fffffffffffffa4d93081ab800000000000012aa515bf5a <|
  consChunk 288 0x7ffffffffffffedfc91930fb80000000000000e96aa9d2ec800000000000004c0529fdf4 <|
  consChunk 288 0x7fffffffffffff715279c55980000000000000ba0117869e800000000000004c705e622d <|
  consChunk 288 0x800000002a98d9d1ba053063800000000bffa61516294e03800000000000005385d222e7 <|
  consChunk 288 0x8000000005ca06a64f4549a28000000006f1ed017d402423800000000fae4ab9e83daec0 <|
  consChunk 288 0x80000000003ed0e805d2c19f800000000227621a048ad5108000000002c9020773ae92d7 <|
  consChunk 288 0x8000000000714d43a76d6a668000000000c96e2b9a42c1f9800000000115e981f6029049 <|
  consChunk 288 0x8000000000186a057f5014b780000000005bfd72bec72c9e8000000000182ecdfe5e0606 <|
  consChunk 288 0x800000000024799f2bc0e84f80000000000adfa011b621f880000000002631707b3bb6c6 <|
  consChunk 288 0x80000000000e6f587973b28880000000000bfb19104ec6a780000000000ed0649231d42d <|
  consChunk 288 0x8000000000059087c31a0b378000000000158593bf1315a780000000000b1804d62babfb <|
  consChunk 288 0x80000000000001ebc697f00b8000000000055d2335a898058000000000076c9b2b6e2b6a <|
  0x8000000000029aa75011e7bb800000000002a245ad6a95cc8000000000000000ea77a862

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6967` pass. -/
theorem node6967_first : firstCheck 6967 node6967 = true := by
  cega

/-- The fields `13` to `24` of the node `6967` pass. -/
theorem node6967_second : fieldsCheck 13 12 6967 node6967 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
