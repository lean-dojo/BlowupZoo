/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0442
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3632` to `3639` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3632` to `3639`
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

* `node3632` to `node3639`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3632_first`, `_second` to `node3639_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3632`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3632 : ℕ :=
  consChunk 288 0x80000000000003a30db71c04800000000000040efc7c46397ffffffffffffc030bde763d <|
  consChunk 288 0x80000000000001a2e891ae067ffffffffffffddc2d49c7427ffffffffffffd327340596b <|
  consChunk 288 0x7fffffffffffff04c1c789ac80000000000000659f3ee7cd7ffffffffffffecdcd9b7eee <|
  consChunk 288 0x80000000000000561b00de4d7fffffffffffff679876096b80000000000000ca9b58844c <|
  consChunk 288 0x7fffffffffffff9a085defe37fffffffffffffadcb79ad98800000000000007142e5a690 <|
  consChunk 288 0x7fffffffffffffe21809c2a0800000000000005ce3db70e88000000000000019ba2975b0 <|
  consChunk 288 0x7ffffffffffffff9c2190f198000000000000035643172f17fffffffffffffc7adf56eba <|
  consChunk 288 0x7fffffffffffffd105247bfa7fffffffffffffff6797605d7fffffffffffffc86eeeec40 <|
  consChunk 288 0x8000000648b2d2b8c294c120800000065a895268160dd1888000000000000001f75bd18a <|
  consChunk 288 0x8000000163de9857e94125b7800000028621cea911a60f8080000004a27a6de72cacc584 <|
  consChunk 288 0x800000000c3c35822f368bd2800000006f4bf5800e8f198480000000ccae7e39ab0d93a9 <|
  consChunk 288 0x800000001dffb8a65ef7f3ff80000000346b1f3bbf2bea41800000004e535d9388e03531 <|
  consChunk 288 0x80000000094f712df21e510d80000000100224c44922b38e80000000092be0fa27811be2 <|
  consChunk 288 0x8000000009729fb6a558e72e8000000000df8f340e396652800000000c2e2c9d2f3f1f15 <|
  consChunk 288 0x80000000035320ed2c1d5bb7800000000392bee38f982e11800000000112089394d00cf6 <|
  consChunk 288 0x80000000001cdd903b2306a0800000000462abd8d2171a5f8000000000317ab264bd1528 <|
  consChunk 288 0x80000000000000003b4a35e68000000000091ba29eab4c2d80000000033c48ec8c96f2ad <|
  0x80000000000c0bd031e172aa80000000000c0c94489b16a1800000000000000003397486

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3632` pass. -/
theorem node3632_first : firstCheck 3632 node3632 = true := by
  cega

/-- The fields `13` to `24` of the node `3632` pass. -/
theorem node3632_second : fieldsCheck 13 12 3632 node3632 = true := by
  cega

/-- The stored value of the node `3633`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3633 : ℕ :=
  consChunk 288 0x800000000000039760129b11800000000000040062b1dd4e7ffffffffffffc1239565f39 <|
  consChunk 288 0x800000000000019ef3d23a417ffffffffffffde18209d9037ffffffffffffd3a4ce18e7e <|
  consChunk 288 0x7fffffffffffff07c0be3b908000000000000064814379947ffffffffffffed0efc5d735 <|
  consChunk 288 0x80000000000000553f70f2477fffffffffffff696d0b6e9280000000000000c8106ba84e <|
  consChunk 288 0x7fffffffffffff9adbd657a67fffffffffffffaedef8bcfa80000000000000702551b492 <|
  consChunk 288 0x7fffffffffffffe26c9239f8800000000000005c37b603ed80000000000000198d931b29 <|
  consChunk 288 0x7ffffffffffffff9c238e8608000000000000034be46d1297fffffffffffffc80c6d1d0f <|
  consChunk 288 0x7fffffffffffffd1c8c8369c7fffffffffffffff6f02aa817fffffffffffffc94fec3499 <|
  consChunk 288 0x8000000647f47024df9b0fa68000000659221517d74689748000000000000001d7960209 <|
  consChunk 288 0x80000001650e00b2aed3c8b98000000287711868eccf494080000004a31d363dd295fec8 <|
  consChunk 288 0x800000000c3e4967d938a87c800000006f76b1eab82b3e6c80000000cd5ea0d3aa06aef0 <|
  consChunk 288 0x800000001e096a65555a255380000000345941321378b689800000004e3c8eb33dba32e6 <|
  consChunk 288 0x80000000094e09ddbf83e58180000000101b1018e97260fa8000000009352b5ddd53ae2b <|
  consChunk 288 0x80000000097f6f65f8ae9b2c8000000000df30e7798adb55800000000c43c3b18af65280 <|
  consChunk 288 0x80000000034e1ee20859127b8000000003991cdd1d3f0c8e800000000111e63b60fff599 <|
  consChunk 288 0x80000000001d2fc98406ab7380000000045a8f1d9dbb3ed78000000000319f34acd9beec <|
  consChunk 288 0x80000000000000003a9b8468800000000009625a50ec5be980000000033a2bf336442c26 <|
  0x80000000000c082dacdf02f580000000000c08ed01b11f2580000000000000000339244e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3633` pass. -/
theorem node3633_first : firstCheck 3633 node3633 = true := by
  cega

/-- The fields `13` to `24` of the node `3633` pass. -/
theorem node3633_second : fieldsCheck 13 12 3633 node3633 = true := by
  cega

/-- The stored value of the node `3634`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3634 : ℕ :=
  consChunk 288 0x800000000000038bb09d2eed80000000000003f1cc1b97df7ffffffffffffc2161588b92 <|
  consChunk 288 0x800000000000019afbb182057ffffffffffffde6dce344187ffffffffffffd422c0e58de <|
  consChunk 288 0x7fffffffffffff0abd1614db800000000000006363f7764d7ffffffffffffed4117438b9 <|
  consChunk 288 0x800000000000005461c26adf7fffffffffffff6b4337e81e80000000000000c58683b4ee <|
  consChunk 288 0x7fffffffffffff9bb1c356ca7fffffffffffffaff313a33f800000000000006f0488435a <|
  consChunk 288 0x7fffffffffffffe2bf9fd5f9800000000000005b8adec3f48000000000000019604302b8 <|
  consChunk 288 0x7ffffffffffffff9c2c2610580000000000000341b760f017fffffffffffffc86ab7e889 <|
  consChunk 288 0x7fffffffffffffd28d55a0667fffffffffffffff75f875937fffffffffffffca2e61f985 <|
  consChunk 288 0x80000006472de1ed5394b7958000000657b4029eefb879b28000000000000001b91807e0 <|
  consChunk 288 0x80000001663c178938285e218000000288bbdf22edc5eb2380000004a3b80bf480788587 <|
  consChunk 288 0x800000000c407579fe2e110a800000006fa247bd5f0101e380000000ce0f584796261569 <|
  consChunk 288 0x800000001e1226b26e95d9218000000034467b3573ea192f800000004e25ded66470c3bc <|
  consChunk 288 0x80000000094c8b85989cee7d800000001033b8f13918d05f80000000093e281bf58563eb <|
  consChunk 288 0x80000000098c82fd3c5894dd8000000000debf87d128d1e1800000000c599427aea86270 <|
  consChunk 288 0x8000000003495d845386a93780000000039f8ef6d2895d37800000000111ec0b37c69667 <|
  consChunk 288 0x80000000001d7f15260dbc7f80000000045262ef6d2601cf800000000031c8c7de54d63b <|
  consChunk 288 0x800000000000000039f0ece2800000000009af4a18dac345800000000337bf696ad589cb <|
  0x80000000000c0483454a5e4b80000000000c053de34973a980000000000000000338c742

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3634` pass. -/
theorem node3634_first : firstCheck 3634 node3634 = true := by
  cega

/-- The fields `13` to `24` of the node `3634` pass. -/
theorem node3634_second : fieldsCheck 13 12 3634 node3634 = true := by
  cega

/-- The stored value of the node `3635`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3635 : ℕ :=
  consChunk 288 0x800000000000037fff46e5ff80000000000003e338a3e8ef7ffffffffffffc3083f8aee5 <|
  consChunk 288 0x8000000000000197000ab7d37ffffffffffffdec3dea78e67ffffffffffffd4a10d317d3 <|
  consChunk 288 0x7fffffffffffff0db6ea3ba68000000000000062474c02ae7ffffffffffffed732d0a258 <|
  consChunk 288 0x800000000000005381fb8abf7fffffffffffff6d1aef642180000000000000c2fda15296 <|
  consChunk 288 0x7fffffffffffff9c8a4084627fffffffffffffb107c6f19a800000000000006de084c60c <|
  consChunk 288 0x7fffffffffffffe311577d51800000000000005add36e1f08000000000000019324b40d6 <|
  consChunk 288 0x7ffffffffffffff9c3b8f9a380000000000000337ba57f1a7fffffffffffffc8c8de849c <|
  consChunk 288 0x7fffffffffffffd352a5dd4e7fffffffffffffff7c8a55e97fffffffffffffcb0a41159b <|
  consChunk 288 0x80000006465ee5420495712c80000006563edbe837e4759280000000000000019bd268e2 <|
  consChunk 288 0x800000016768b9c8fb236bd9800000028a01f3f486eb5e4080000004a44ab262ed5f62cf <|
  consChunk 288 0x800000000c42b8bf6ffd21a7800000006fceacc6c6b3ab2680000000cec08e36fc5b573b <|
  consChunk 288 0x800000001e19e887abab9276800000003432cc5e5ce84bc4800000004e0f4b1c15949c74 <|
  consChunk 288 0x80000000094af6bd39f288db80000000104c1707755dbc87800000000946d3e5060f248a <|
  consChunk 288 0x800000000999d8d24ec0561d8000000000de3baa741d1024800000000c6f983ecfc0bee4 <|
  consChunk 288 0x800000000344de1b22263cde8000000003a614fbb15f7f3880000000011219844e6746cf <|
  consChunk 288 0x80000000001dcba65341f1de80000000044a2b139e1770e6800000000031f791d7933784 <|
  consChunk 288 0x8000000000000000394a5a5180000000000a01d1205223e88000000003350407e6cf62a6 <|
  0x80000000000c00d0af5e85e680000000000c0186a194798a800000000000000003385d84

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3635` pass. -/
theorem node3635_first : firstCheck 3635 node3635 = true := by
  cega

/-- The fields `13` to `24` of the node `3635` pass. -/
theorem node3635_second : fieldsCheck 13 12 3635 node3635 = true := by
  cega

/-- The stored value of the node `3636`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3636 : ℕ :=
  consChunk 288 0x80000000000003744bc45e1580000000000003d4a7f68b4d7ffffffffffffc3fa186810d <|
  consChunk 288 0x800000000000019300910c3f7ffffffffffffdf1a560974b7ffffffffffffd51fb6f0ce8 <|
  consChunk 288 0x7fffffffffffff10ae74921680000000000000612b26723d7ffffffffffffeda5426ea90 <|
  consChunk 288 0x8000000000000052a016c8d37fffffffffffff6ef439b8cf80000000000000c075aafa05 <|
  consChunk 288 0x7fffffffffffff9d6576a64d7fffffffffffffb21d123601800000000000006cb9333e57 <|
  consChunk 288 0x7fffffffffffffe361e6faa5800000000000005a2e95dce4800000000000001903c0f9c6 <|
  consChunk 288 0x7ffffffffffffff9c51cce1a8000000000000032deb0054b7fffffffffffffc926ed246e <|
  consChunk 288 0x7fffffffffffffd4189810f47fffffffffffffff82c616987fffffffffffffcbe384228a <|
  consChunk 288 0x80000006458765575a2dcc8d8000000654c28f25c8bd51e280000000000000017fb7d2e5 <|
  consChunk 288 0x800000016893d2830f20f989800000028b433e44588b2af380000004a4d511a50ace63d4 <|
  consChunk 288 0x800000000c4512fdf8aa614e800000006ffbdd30bbbb98a580000000cf7235ec217ca84c <|
  consChunk 288 0x800000001e20ad933b32f56580000000341e37ead290c8bc800000004df8d5f02b31f579 <|
  consChunk 288 0x8000000009494c1385f1bc0d800000001064239a997a3a5680000000094f2c52952c3f7d <|
  consChunk 288 0x8000000009a76f91c4485aaa8000000000dda5d65936a304800000000c85cb1f4634666d <|
  consChunk 288 0x800000000340a22c87cd6ea68000000003acaeadb83849798000000001126e65752a0748 <|
  consChunk 288 0x80000000001e15b1916072da800000000441eb90764d13858000000000322ba872a4e791 <|
  consChunk 288 0x800000000000000038a7b80780000000000a5951c392dacb800000000331fadc4208369e <|
  0x80000000000bfd15d20fd54180000000000bfdc7236d65f980000000000000000337e735

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3636` pass. -/
theorem node3636_first : firstCheck 3636 node3636 = true := by
  cega

/-- The fields `13` to `24` of the node `3636` pass. -/
theorem node3636_second : fieldsCheck 13 12 3636 node3636 = true := by
  cega

/-- The stored value of the node `3637`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3637 : ℕ :=
  consChunk 288 0x800000000000036895a7a8e780000000000003c6199ab5d07ffffffffffffc4eba74a93d <|
  consChunk 288 0x800000000000018efce0c48f7ffffffffffffdf713a082147ffffffffffffd59ec3efb45 <|
  consChunk 288 0x7fffffffffffff13a400c73f80000000000000600f654e5c7ffffffffffffedd75d64d5e <|
  consChunk 288 0x8000000000000051bc0804f67fffffffffffff70cf2a23bd80000000000000bdee77e523 <|
  consChunk 288 0x7fffffffffffff9e43957b5b7fffffffffffffb332f6e31f800000000000006b8e77506e <|
  consChunk 288 0x7fffffffffffffe3b181004980000000000000597ecdcce18000000000000018d4bab2a1 <|
  consChunk 288 0x7ffffffffffffff9c6ebd1148000000000000032446976b27fffffffffffffc984f2286e <|
  consChunk 288 0x7fffffffffffffd4df0f1edd7fffffffffffffff88b718287fffffffffffffccba2c2abb <|
  consChunk 288 0x8000000644a782218382f76380000006533f3e173b93d277800000000000000164bc0816 <|
  consChunk 288 0x8000000169bd5dce9bca445d800000028c7fbfd827f3b51780000004a5573c7c044c164c <|
  consChunk 288 0x800000000c4784e1dd78a278800000007029dccc7b8ca17f80000000d0244e6af17d5e47 <|
  consChunk 288 0x800000001e2676ac51af3862800000003408c5f4b888b90a800000004de28804d064dc4f <|
  consChunk 288 0x8000000009478c0bafe9acc080000000107bd9c123c70f4c8000000009573012ad44e6b4 <|
  consChunk 288 0x8000000009b5465b48b3ee358000000000dcfe7d287d12d3800000000c9c291773f219d9 <|
  consChunk 288 0x80000000033cab8e39a4c3e88000000003b35bc505bfa117800000000112eab566ebcaa7 <|
  consChunk 288 0x80000000001e5d6ac86dd33e800000000439a8b40a1257f8800000000032650e5398d8a8 <|
  consChunk 288 0x80000000000000003808f1a980000000000ab532ae5541f980000000032ea54c9df389b2 <|
  0x80000000000bf952be2fc21880000000000bf9ff799261d1800000000000000003376473

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3637` pass. -/
theorem node3637_first : firstCheck 3637 node3637 = true := by
  cega

/-- The fields `13` to `24` of the node `3637` pass. -/
theorem node3637_second : fieldsCheck 13 12 3637 node3637 = true := by
  cega

/-- The stored value of the node `3638`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3638 : ℕ :=
  consChunk 288 0x800000000000035cdc8093a180000000000003b78d1523837ffffffffffffc5dcf382d7e <|
  consChunk 288 0x800000000000018af49545a17ffffffffffffdfc890669647ffffffffffffd61e3a17931 <|
  consChunk 288 0x7fffffffffffff1697dbbbe9800000000000005ef3e6cd727ffffffffffffee0983ed509 <|
  consChunk 288 0x8000000000000050d5c32e9e7fffffffffffff72abd4667a80000000000000bb67de13cf <|
  consChunk 288 0x7fffffffffffff9f24cbca427fffffffffffffb44976d2b6800000000000006a60354ee3 <|
  consChunk 288 0x7fffffffffffffe4005821aa8000000000000058cdb0ed758000000000000018a54e40fd <|
  consChunk 288 0x7ffffffffffffff9c92347cf8000000000000031aca42f317fffffffffffffc9e2fc5283 <|
  consChunk 288 0x7fffffffffffffd5a5eeac677fffffffffffffff8e6801397fffffffffffffcd8e3c59b8 <|
  consChunk 288 0x8000000643bf8b76ef621d858000000651b538f7e0b1b06f80000000000000014ad28874 <|
  consChunk 288 0x800000016ae567eb2c97900e800000028db7932227d37f7580000004a5d16cd343c19323 <|
  consChunk 288 0x800000000c4a0ff21c8e217b800000007058b6ab8b95d9fd80000000d0d6e1e8634de5a8 <|
  consChunk 288 0x800000001e2b47a136e42a068000000033f2831c64f26b2d800000004dcc6fe70c12a783 <|
  consChunk 288 0x800000000945b71d520a497f8000000010933654c3a96f7180000000095ededa3f081c62 <|
  consChunk 288 0x8000000009c35cbfae7bf9888000000000dc45fa8736c7e1800000000cb2af90eae87b2c <|
  consChunk 288 0x800000000338fc5efc2523398000000003ba1bf043b14c6e8000000001138ebd32866d83 <|
  consChunk 288 0x80000000001ea30492e73a27800000000431670a6514d72c800000000032a3b2564720bb <|
  consChunk 288 0x8000000000000000376df32f80000000000b14e06d32b45080000000032b05133673ac9a <|
  0x80000000000bf587af94dfef80000000000bf62fdfc6ea5480000000000000000336d560

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3638` pass. -/
theorem node3638_first : firstCheck 3638 node3638 = true := by
  cega

/-- The fields `13` to `24` of the node `3638` pass. -/
theorem node3638_second : fieldsCheck 13 12 3638 node3638 = true := by
  cega

/-- The stored value of the node `3639`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3639 : ℕ :=
  consChunk 288 0x80000000000003511ffd521d80000000000003a9020a8e907ffffffffffffc6ce02775f6 <|
  consChunk 288 0x8000000000000186e75f4ce67ffffffffffffe0205d718ca7ffffffffffffd69e1daf3bc <|
  consChunk 288 0x7fffffffffffff198a42d2a2800000000000005dd88f541b7ffffffffffffee3bbaea3ca <|
  consChunk 288 0x800000000000004fed42ec227fffffffffffff748a41dccc80000000000000b8e1c05c05 <|
  consChunk 288 0x7fffffffffffffa0093f6d027fffffffffffffb56092b5d180000000000000692e5b47fe <|
  consChunk 288 0x7fffffffffffffe44e99d4e180000000000000581b1735ea8000000000000018758ec9f1 <|
  consChunk 288 0x7ffffffffffffff9cbc135af80000000000000311736aae77fffffffffffffca4118e536 <|
  consChunk 288 0x7fffffffffffffd66d18106d7fffffffffffffff93e462107fffffffffffffce5fb59b3d <|
  consChunk 288 0x8000000642cff19b2ca98374800000065024ef2396fdadff800000000000000131ed4659 <|
  consChunk 288 0x800000016c0c08c9d8fad70b800000028eeae417faa89bd380000004a643f79c7ccbcf37 <|
  consChunk 288 0x800000000c4cb653b8932dcd8000000070887b18d5889cc480000000d18a02bff5712bcb <|
  consChunk 288 0x800000001e2f2668815562c28000000033db7f3923118dca800000004db6a044bf312453 <|
  consChunk 288 0x800000000943cdb7695691558000000010aa377a790c50b08000000009663920dfd36aac <|
  consChunk 288 0x8000000009d1b2a09c41c7948000000000db7c99b04cbe73800000000cc95cbf1f9c9a5e <|
  consChunk 288 0x80000000033596ea9c3a3f918000000003c0eed643cea0448000000001145af3d855a19c <|
  consChunk 288 0x80000000001ee6b0df31d1f78000000004292b44c888cc96800000000032e771d618f7da <|
  consChunk 288 0x800000000000000036d6a8e480000000000b77cf42611b708000000003271c328dcb0fbe <|
  0x80000000000bf1b50231cc1f80000000000bf258b1eab712800000000000000003363a1c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3639` pass. -/
theorem node3639_first : firstCheck 3639 node3639 = true := by
  cega

/-- The fields `13` to `24` of the node `3639` pass. -/
theorem node3639_second : fieldsCheck 13 12 3639 node3639 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
