/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0368
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3040` to `3047` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3040` to `3047`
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

* `node3040` to `node3047`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3040_first`, `_second` to `node3047_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3040`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3040 : ℕ :=
  consChunk 288 0x7ffffffffffbc7fb54cb00557ffffffffff8b07fdc84b00d800000000005b6facb980385 <|
  consChunk 288 0x7ffffffffffe8507a5b5dafd800000000002dfadd676d2ac800000000002717626a15c6e <|
  consChunk 288 0x800000000000fe733fb2c1c77fffffffffffa51bfb812369800000000001c4d9206bd056 <|
  consChunk 288 0x80000000000013a405cb1349800000000000bf9d6089cb7f7fffffffffff0372e7758ff9 <|
  consChunk 288 0x8000000000007558d368657d80000000000044c1891c5a107fffffffffff4ba022e2e331 <|
  consChunk 288 0x8000000000003d9130c92f1a7fffffffffffac8db3d0cc097fffffffffffbb0fb89865ca <|
  consChunk 288 0x80000000000046c3cb27e00e7fffffffffffa7760411f12880000000000029bcffbf435f <|
  consChunk 288 0x800000000000407453d09f787fffffffffffdbf147bb022780000000000037b1809e33e6 <|
  consChunk 288 0x8000000e0b73d50312c428f680000007568af32a354c4ab07fffffffffffde031677d47d <|
  consChunk 288 0x80000001e25afd969abe910180000001bc4b37c9c338764880000004551a2101626bd789 <|
  consChunk 288 0x80000000117149bf5580646580000000a66b27004110a72880000000b27637241916b9c9 <|
  consChunk 288 0x8000000024e0bf770b0d1cec800000003679f07ab171fd2b800000004d97d59098b982fb <|
  consChunk 288 0x80000000063d42ed9d65287f8000000015704766d76d6f708000000001ba8456b2b6be92 <|
  consChunk 288 0x80000000089157fa0b3c44588000000001e00df87e1d592e800000000ff03185a5826216 <|
  consChunk 288 0x80000000078644948118ef7180000000025ef7cee7227ac98000000001e6c43f38cf3a8b <|
  consChunk 288 0x8000000000738b09e8fb251d8000000003d2bf85442c95ef80000000024ddf78b4e882c5 <|
  consChunk 288 0x80000000000030731bba99e080000000006a0327a1d7058d800000000364cbfcf1f1e982 <|
  0x80000000001debc1fb6f6947800000000019ac10978b9a0f800000000000000725a7c1c2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3040` pass. -/
theorem node3040_first : firstCheck 3040 node3040 = true := by
  cega

/-- The fields `13` to `24` of the node `3040` pass. -/
theorem node3040_second : fieldsCheck 13 12 3040 node3040 = true := by
  cega

/-- The stored value of the node `3041`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3041 : ℕ :=
  consChunk 288 0x7ffffffffffb3df6c348db3b7ffffffffff7c43b89bf5e288000000000065ca40a608a9c <|
  consChunk 288 0x7ffffffffffe4d97ab18e503800000000003383086009c52800000000002c70e92f354b5 <|
  consChunk 288 0x8000000000012382fc5bf5737fffffffffff94bf015c0414800000000001f80d812fdb43 <|
  consChunk 288 0x8000000000000f7f5c7782e2800000000000d97f527abea47ffffffffffee6d8132df856 <|
  consChunk 288 0x800000000000866a0396a5ba8000000000004ee858bc7a387fffffffffff3a60937546a7 <|
  consChunk 288 0x80000000000041d1a4dd591d7fffffffffffa0b6868f73dc7fffffffffffb68a122d6c3b <|
  consChunk 288 0x8000000000004c0a918867f97fffffffffff9bf2aeaa10dd8000000000002ff03d60102f <|
  consChunk 288 0x80000000000047dfce6683a67fffffffffffdbb13f5119ac8000000000003f93670cab44 <|
  consChunk 288 0x8000000fb5b0d9f1d7a8d6c88000000834cc0098d821db847fffffffffffdd147e0566ac <|
  consChunk 288 0x800000021b460e2ccc1eaa3780000001f112b8f433dd8df880000004d8295049832cf7d7 <|
  consChunk 288 0x800000001386ba74250a453780000000b9cd451552324e2580000000c7bbe0ef081837bf <|
  consChunk 288 0x80000000294029125e57a7b6800000003cc50266ec4b3e518000000056e2347175e14b05 <|
  consChunk 288 0x8000000006ff13c2c21ebc558000000017c953558c988c7c8000000001e9d64a218eb41b <|
  consChunk 288 0x80000000099ca18e9c4e53f7800000000209cc5b6bf24da28000000011d18daae158ad0b <|
  consChunk 288 0x8000000008627aee70e5d48e8000000002a9dfcaff915e618000000002129a01ae50beb5 <|
  consChunk 288 0x800000000076a452e506ccc480000000044b2c8ae9fd0e08800000000282550802e8be60 <|
  consChunk 288 0x80000000000031a49745508980000000006e82f7ae0c811a8000000003c763da64c1316c <|
  0x8000000000205d55a9f4e4ed80000000001bf9074b68bd68800000000000000748bab668

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3041` pass. -/
theorem node3041_first : firstCheck 3041 node3041 = true := by
  cega

/-- The fields `13` to `24` of the node `3041` pass. -/
theorem node3041_second : fieldsCheck 13 12 3041 node3041 = true := by
  cega

/-- The stored value of the node `3042`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3042 : ℕ :=
  consChunk 288 0x7ffffffffffaaa267c1401bc7ffffffffff6c791350bdd2c8000000000070c8196ed9333 <|
  consChunk 288 0x7ffffffffffe11e0ee73322780000000000396aa4c1b45aa8000000000032301e16a885e <|
  consChunk 288 0x8000000000014b6029f2f8ba7fffffffffff82f2a0265fec8000000000022e8da45bd745 <|
  consChunk 288 0x8000000000000a9c7f9e54a6800000000000f525e281b9ea7ffffffffffec85359b158d2 <|
  consChunk 288 0x80000000000098abdaea2f0280000000000059e15e487ebf7fffffffffff28255a391f11 <|
  consChunk 288 0x8000000000004640de31c9037fffffffffff93e991a2f9ec7fffffffffffb1f70398380a <|
  consChunk 288 0x800000000000516b2442c6e47fffffffffff8fbaf4ae118980000000000036ab1d37123d <|
  consChunk 288 0x8000000000004fb7a88110777fffffffffffdba9fe4381618000000000004820fbe15f51 <|
  consChunk 288 0x8000001193f28a3f68e1dfe0800000092c130424869274a87fffffffffffdc3962da4eac <|
  consChunk 288 0x800000025b217971a33dd056800000022cb03d5783229b56800000056bff61fea8ef79b6 <|
  consChunk 288 0x8000000015e582c74257c38d80000000cf7963778165c86f80000000dfdccd22e7f1b3df <|
  consChunk 288 0x800000002e2dd327ef960aba8000000043d033659590becd80000000616abcd35add05a3 <|
  consChunk 288 0x8000000007db35309223aa10800000001a6338bae0e29e56800000000221673f578348ee <|
  consChunk 288 0x800000000acc1d17c413945b800000000235cb17166bbe0e8000000013f0bb38afc7a3e9 <|
  consChunk 288 0x800000000958b34e804c88298000000002ff483fd2d736fe8000000002424bc8c462b672 <|
  consChunk 288 0x8000000000794b96d5427f278000000004d458c663ce00c58000000002ba1b08b5850b2b <|
  consChunk 288 0x80000000000032d8d918d77f800000000072d80d8551b08c800000000435138fdb627f88 <|
  0x800000000022eb84fa8438b280000000001e728f0b433d2680000000000000076b7d9030

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3042` pass. -/
theorem node3042_first : firstCheck 3042 node3042 = true := by
  cega

/-- The fields `13` to `24` of the node `3042` pass. -/
theorem node3042_second : fieldsCheck 13 12 3042 node3042 = true := by
  cega

/-- The stored value of the node `3043`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3043 : ℕ :=
  consChunk 288 0x7ffffffffffa0c8cfe4793627ffffffffff5ba9c9b43bd3c800000000007c65ae8a02932 <|
  consChunk 288 0x7ffffffffffdd1dde0151b34800000000003fb1028703a0b80000000000385520dbcbd97 <|
  consChunk 288 0x800000000001760cad1896b57fffffffffff6fb0f739f23f800000000002684fb35489e0 <|
  consChunk 288 0x80000000000004f0145306d8800000000001128cc0ee5cbf7ffffffffffea7e7b818d6d2 <|
  consChunk 288 0x800000000000ac1b6793488080000000000065aedb6844197fffffffffff14f3c1ade552 <|
  consChunk 288 0x8000000000004add2ca045e77fffffffffff8623ce9647f27fffffffffffad5d464468da <|
  consChunk 288 0x80000000000056de630c938a7fffffffffff82d391ddc81d8000000000003deffa8eb338 <|
  consChunk 288 0x80000000000057f8959a2b9d7fffffffffffdbe09bd1f771800000000000515d62e71262 <|
  consChunk 288 0x80000013aab083286cc725988000000a3e2ac7aa59f6e1927fffffffffffdb7415952025 <|
  consChunk 288 0x80000002a284f75ce33b655f800000026fcad150a2cc1bb880000006122bf01b7e9b24f5 <|
  consChunk 288 0x800000001895c2c38d9f22c980000000e79ebcb76e9e13eb80000000fb22e76562d263fb <|
  consChunk 288 0x8000000033b629c425cd4dcb800000004babbfbd71697e49800000006d50fad6732f587e <|
  consChunk 288 0x8000000008d46d3930dc1fd9800000001d4281e35c47ad33800000000262d84cf6e16522 <|
  consChunk 288 0x800000000c239e7c4bb22a05800000000263e620002dc6c7800000001653306f48ce7b6a <|
  consChunk 288 0x800000000a6ad1664ca5124e8000000003605eeb3cea82c58000000002760fd43377e9e4 <|
  consChunk 288 0x80000000007b7fb76e3b0fbb8000000005702222448894038000000002f512ed9eb4986c <|
  consChunk 288 0x800000000000341039770e1e800000000076f94d718f423e8000000004ae9bb1ec65b16a <|
  0x80000000002595376b5d36bc80000000002107e15f2f61de80000000000000078dd0d692

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3043` pass. -/
theorem node3043_first : firstCheck 3043 node3043 = true := by
  cega

/-- The fields `13` to `24` of the node `3043` pass. -/
theorem node3043_second : fieldsCheck 13 12 3043 node3043 = true := by
  cega

/-- The stored value of the node `3044`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3044 : ℕ :=
  consChunk 288 0x7ffffffffff96544ddda50667ffffffffff49da4a1f0769880000000000889d94e5a5a46 <|
  consChunk 288 0x7ffffffffffd8d9314ae607a8000000000046547991f507d800000000003edf174073388 <|
  consChunk 288 0x800000000001a383a41d213a7fffffffffff5af747416c75800000000002a540fce90aa1 <|
  consChunk 288 0x7ffffffffffffe6fc91561d580000000000131aaee56f0727ffffffffffe859d1b2474aa <|
  consChunk 288 0x800000000000c0b287d213d88000000000007251332b247a7fffffffffff00d3d7e3ea4b <|
  consChunk 288 0x8000000000004fa45c7e4fdc7fffffffffff77645dc8f7ef7fffffffffffa8c42682a5a6 <|
  consChunk 288 0x8000000000005c5c7b7b22437fffffffffff75435bedc88b80000000000045c00b7ba214 <|
  consChunk 288 0x800000000000609e07333f9e7fffffffffffdc59e7fead7b8000000000005b4a50985b20 <|
  consChunk 288 0x80000015fe58c771f3fb64b48000000b6cca83010db15e787fffffffffffdac6caed278e <|
  consChunk 288 0x80000002f207021ebb51f53280000002bb0b0bff3cf401a280000006cc40f26e95c18093 <|
  consChunk 288 0x800000001b9fe53c752cf68b80000001026bb694a76695048000000119d96e8c4e9a34e6 <|
  consChunk 288 0x8000000039e57342bd16432a800000005467c8e4f76ac8c7800000007ab4e7bca51eb3f7 <|
  consChunk 288 0x8000000009ed9564803591fc80000000206b8f5071d0da888000000002b0011de7eefac4 <|
  consChunk 288 0x800000000da717076ef786b6800000000293ef86ecd842398000000018fe5118cc5df0d0 <|
  consChunk 288 0x800000000b9a9f0d642964348000000003ce5d8815107af58000000002ae19bcebfa5e0c <|
  consChunk 288 0x80000000007d449b0a2dcf4a80000000062079c6558b1a6f8000000003331124e350c51d <|
  consChunk 288 0x800000000000354b1360d9fb80000000007ade3573b41519800000000534b1c5a6af3c6d <|
  0x800000000028590d44740a4e800000000023b7a8afa66cde8000000000000007afb08998

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3044` pass. -/
theorem node3044_first : firstCheck 3044 node3044 = true := by
  cega

/-- The fields `13` to `24` of the node `3044` pass. -/
theorem node3044_second : fieldsCheck 13 12 3044 node3044 = true := by
  cega

/-- The stored value of the node `3045`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3045 : ℕ :=
  consChunk 288 0x7ffffffffff8b4827e783da37ffffffffff3711e1a2765c7800000000009568683660214 <|
  consChunk 288 0x7ffffffffffd451014beafc2800000000004d5259dd6670a8000000000045cc1a70ec132 <|
  consChunk 288 0x800000000001d3b8e34ab20b7fffffffffff44c640ee8bd6800000000002e54570406914 <|
  consChunk 288 0x7ffffffffffff712919c24e9800000000001527274e5bcc57ffffffffffe6180b2ece050 <|
  consChunk 288 0x800000000000d667ba397a458000000000007fc6bed904d47ffffffffffeebd090f86982 <|
  consChunk 288 0x8000000000005493b20acb8a7fffffffffff67acba037eac7fffffffffffa433761ee8ca <|
  consChunk 288 0x80000000000061dcf69bd88a7fffffffffff6713579b1d108000000000004e1b4275697a <|
  consChunk 288 0x80000000000069a222199af17fffffffffffdd1a53beb9f680000000000065e7e313afbc <|
  consChunk 288 0x80000018933ae30c0e2f84448000000cb98bd85836816c0c7fffffffffffda3391b906ff <|
  consChunk 288 0x800000034a3a20cf170bb495800000030f1857f6ad1fedb9800000079bcc3e5f031bbaf2 <|
  consChunk 288 0x800000001f0c842d915f110680000001200cff71b113a267800000013c4bd34df7a62dd9 <|
  consChunk 288 0x8000000040c7949135d99abe800000005e140d1a475078998000000089b669e0e242d24b <|
  consChunk 288 0x800000000b2990c1718d8fbf8000000023e280e676d2503280000000030aefdbeee5b84c <|
  consChunk 288 0x800000000f5a8815762cf41b8000000002c5af89b79eafbe800000001bf753687fb009fd <|
  consChunk 288 0x800000000ce9c0efeaa2291080000000044a860cb25ed50c8000000002ea9989a51ba09b <|
  consChunk 288 0x80000000007ea3bfcc4ee2198000000006e75e36e6864c59800000000373dcde96680321 <|
  consChunk 288 0x8000000000003689c1244d0380000000007e7f0e93e169178000000005c7fbf62b5d9ef6 <|
  0x80000000002b355fd210214c8000000000268047d7c2c6f88000000000000007d11411f1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3045` pass. -/
theorem node3045_first : firstCheck 3045 node3045 = true := by
  cega

/-- The fields `13` to `24` of the node `3045` pass. -/
theorem node3045_second : fieldsCheck 13 12 3045 node3045 = true := by
  cega

/-- The stored value of the node `3046`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3046 : ℕ :=
  consChunk 288 0x7ffffffffff7fa95856ec3107ffffffffff235adf890201d80000000000a2bcbad28f74b <|
  consChunk 288 0x7ffffffffffcf8700ddefacd8000000000054a6dec1d19c6800000000004d1927655b96b <|
  consChunk 288 0x800000000002069885b867277fffffffffff2d224b5fa8a4800000000003283734b95398 <|
  consChunk 288 0x7fffffffffffeed0e1b60ec880000000000174d031079f347ffffffffffe3ba536e7f158 <|
  consChunk 288 0x800000000000ed2df88a61a58000000000008e0ba7f158707ffffffffffed5f7e0180000 <|
  consChunk 288 0x80000000000059a7e6ae79897fffffffffff5700e630a1dd7fffffffffff9fb37be60cd4 <|
  consChunk 288 0x8000000000006756ca196a467fffffffffff584ec60f350c800000000000570032e286a2 <|
  consChunk 288 0x80000000000072fdb8562a647fffffffffffde25d916dbf680000000000071347e9fd03c <|
  consChunk 288 0x8000001b6d71318b186988988000000e25e051d6ce00a1487fffffffffffd9bc49344fa6 <|
  consChunk 288 0x80000003aba9f51ed051180c800000036c95eba1ac2cc1c5800000088250533b73b700c8 <|
  consChunk 288 0x8000000022e448405717e5178000000140ac9a8661dc32388000000162c47145ed0ac93b <|
  consChunk 288 0x800000004867d0a05a839ef28000000068bf98452f1548f5800000009a74c5318f3dd3bd <|
  consChunk 288 0x800000000c8b406183be540d8000000027ab1dde01d71bf7800000000375e7946ef6b25c <|
  consChunk 288 0x800000001141f39c95401c758000000002f8e4e3b2f9737b800000001f4322afcced7f50 <|
  consChunk 288 0x800000000e59aad82f7d52d98000000004d61e3695c37c5780000000032bbabc13d3b13a <|
  consChunk 288 0x80000000007facada86322858000000007c6d452f7f0e6688000000003b730226bf545ac <|
  consChunk 288 0x80000000000037cc98bc43c6800000000081d519970e9ab78000000006690cafb3a738a8 <|
  0x80000000002e284170252f4d8000000000295fdb13bcf47f8000000000000007f1d75a6a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3046` pass. -/
theorem node3046_first : firstCheck 3046 node3046 = true := by
  cega

/-- The fields `13` to `24` of the node `3046` pass. -/
theorem node3046_second : fieldsCheck 13 12 3046 node3046 = true := by
  cega

/-- The stored value of the node `3047`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3047 : ℕ :=
  consChunk 288 0x7ffffffffff737e9f6a5859e7ffffffffff0ec2aee48995280000000000b08f0cd465657 <|
  consChunk 288 0x7ffffffffffca7da605efdf0800000000005c4d25c0cbcd98000000000054c212c2e7052 <|
  consChunk 288 0x8000000000023c06963451657fffffffffff1413c04a8d578000000000036de662baa59e <|
  consChunk 288 0x7fffffffffffe5a4e5fc3b6480000000000198abab92d5977ffffffffffe142317d2c9af <|
  consChunk 288 0x80000000000104f49e994eff8000000000009d19c86ffc1a7ffffffffffebf5ac5e5b29e <|
  consChunk 288 0x8000000000005edd283aa1db7fffffffffff456793f1c3537fffffffffff9b4ce04523d8 <|
  consChunk 288 0x8000000000006cc06cc0f3d67fffffffffff490329cbb964800000000000606bf958d690 <|
  consChunk 288 0x8000000000007ca848338a517fffffffffffdf7fe3abaeba8000000000007d2caeb0fc4e <|
  consChunk 288 0x8000001e90c8b9c5231699208000000fb306a04b89ed646c7fffffffffffd96297cd0dbc <|
  consChunk 288 0x8000000416d81aa95d54cb4e80000003d41f7ea688fe3bf480000009813c9326f3ff47f6 <|
  consChunk 288 0x80000000272fc3d1556ea9b9800000016470dfd778b58283800000018d8b277a409973dc <|
  consChunk 288 0x8000000050d0845e31df0cf68000000074786fa146b7789780000000ad0dfe982bb63f33 <|
  consChunk 288 0x800000000e1576752e8a6925800000002bc8bc020fa469178000000003f35cefb3899163 <|
  consChunk 288 0x8000000013614ac1e2ad87b580000000032d45609d4bec408000000022e64089f3d457a6 <|
  consChunk 288 0x800000000feb93e255b20f918000000005726a6e7d42287f800000000371a35bfdd52324 <|
  consChunk 288 0x800000000080753ea00979518000000008c0df408b2972bb8000000003fcb83a253b88a4 <|
  consChunk 288 0x8000000000003913e81a8d8e800000000084dab5556134108000000007185e3e227fac27 <|
  0x8000000000312f7fd9e9f01580000000002c54390988947c800000000000000811f2aa3f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3047` pass. -/
theorem node3047_first : firstCheck 3047 node3047 = true := by
  cega

/-- The fields `13` to `24` of the node `3047` pass. -/
theorem node3047_second : fieldsCheck 13 12 3047 node3047 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
