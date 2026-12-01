/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0380
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3136` to `3143` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3136` to `3143`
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

* `node3136` to `node3143`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3136_first`, `_second` to `node3143_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3136`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3136 : ℕ :=
  consChunk 288 0x80000000001433e7da2bf38f800000000022e37800adf5e07fffffffffe88766300e7bd7 <|
  consChunk 288 0x8000000000089f8da1b551097ffffffffff3529e5a9014b77ffffffffff304c3221e7603 <|
  consChunk 288 0x7ffffffffffa495508f25bbd800000000002e98adea951c07ffffffffff8f676ad6dcf55 <|
  consChunk 288 0x80000000000176d79361ae3a7ffffffffffc69dd902fbd168000000000041053fa46251b <|
  consChunk 288 0x7ffffffffffdc09de5d0df3c7ffffffffffe4df5bb80d8be80000000000240140110b6d0 <|
  consChunk 288 0x7fffffffffff5e97fc08b41a80000000000213df87509da380000000000033a013992245 <|
  consChunk 288 0x7fffffffffffad9bdb06e7708000000000014058bf1faf0a7ffffffffffee7b5a3d0abe5 <|
  consChunk 288 0x7fffffffffff2b875022b7127fffffffffffcdf3d43a512a7ffffffffffe7feec91ff007 <|
  consChunk 288 0x800000cc7c4cc90c8931d3a080000056edb10dbfb17b55f08000000000001c19b85d44f6 <|
  consChunk 288 0x8000001c6ed59702e65646608000001e787dfb12b4a872888000004d6ee8eb117d5598e0 <|
  consChunk 288 0x80000001842a27a704748bc380000008aaf6b56ff205c6508000000e109a1d8c015623ac <|
  consChunk 288 0x80000002378ead0c94e9d2f980000002ffef29c5023d5ee7800000060ed8916dfdd8c7fe <|
  consChunk 288 0x800000008a8eb5befe6fb0aa80000000f29f01a374fa14c780000000796c2725e54f8456 <|
  consChunk 288 0x80000000c90dc641329075408000000001e86434914e990e80000000db86d259bc1ba1e1 <|
  consChunk 288 0x8000000045157c73b71a7822800000003db651cd743e02a58000000016498923d2d66923 <|
  consChunk 288 0x80000000019e44bdeab35a1e80000000651864d716b98c608000000004816d79a5d08bc0 <|
  consChunk 288 0x80000000000025c68101e0708000000000c0d990dbdeae6c80000000247217bee85566c5 <|
  0x80000000007cd4de6eb5fa5080000000007eed32c5a0b75f8000000000000005d1c52188

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3136` pass. -/
theorem node3136_first : firstCheck 3136 node3136 = true := by
  cega

/-- The fields `13` to `24` of the node `3136` pass. -/
theorem node3136_second : fieldsCheck 13 12 3136 node3136 = true := by
  cega

/-- The stored value of the node `3137`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3137 : ℕ :=
  consChunk 288 0x80000000001406fd67f5524680000000002277da804c27657fffffffffe8e65896cabd59 <|
  consChunk 288 0x8000000000088e7b6c23efd17ffffffffff3766e5da71d507ffffffffff323fd8f10e566 <|
  consChunk 288 0x7ffffffffffa5586c3ee07eb800000000002e46a56b602cf7ffffffffff90c7e4966e466 <|
  consChunk 288 0x80000000000178118c7d9b257ffffffffffc754ae721e016800000000004056f3ae2cd12 <|
  consChunk 288 0x7ffffffffffdc8ff314c8d417ffffffffffe512459241d108000000000023a5adb71f32e <|
  consChunk 288 0x7fffffffffff5eb4149725bc8000000000021019c38e1f2e800000000000318e23289ff6 <|
  consChunk 288 0x7fffffffffffaf6d58557dee8000000000013b0edbec36127ffffffffffee964537eb5d6 <|
  consChunk 288 0x7fffffffffff2d3196fb6a917fffffffffffce91e6e6e6307ffffffffffe8323fc90ccb7 <|
  consChunk 288 0x800000c9f21df35fbada57c080000055c3b9304b9a858e708000000000001bfb2a3aeac8 <|
  consChunk 288 0x8000001c141d45b2af9d0e708000001e1e2416f2f5c74ad88000004c8ee76fac22de7790 <|
  consChunk 288 0x8000000180c1409275540ef0800000088bae9705850989108000000debb134a66b725c94 <|
  consChunk 288 0x800000022ffcc69d7007405580000002f5dd275cd3afcd9380000005ff36c8cb6753cacc <|
  consChunk 288 0x80000000892c8094cd6c563180000000efc26cabf8bae94b8000000078f87081a9291faf <|
  consChunk 288 0x80000000c755a25ddb7437e78000000001d1b4e7dec4eb1880000000d7d571d58c5fbf86 <|
  consChunk 288 0x8000000043bc56844069f107800000003d186ddb94bf349f80000000163c421c27b59005 <|
  consChunk 288 0x800000000195576694cc4755800000006426d67e92341d5780000000046902afd4373f68 <|
  consChunk 288 0x80000000000024acb2014ec48000000000bf39107c6086ff800000002410359313290a46 <|
  0x80000000007ae1fde416d7bd80000000007cf4ced88275af8000000000000005ba10afe8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3137` pass. -/
theorem node3137_first : firstCheck 3137 node3137 = true := by
  cega

/-- The fields `13` to `24` of the node `3137` pass. -/
theorem node3137_second : fieldsCheck 13 12 3137 node3137 = true := by
  cega

/-- The stored value of the node `3138`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3138 : ℕ :=
  consChunk 288 0x800000000013d2e06649d6f280000000002201327e2f1c0e7fffffffffe94b6f21385894 <|
  consChunk 288 0x8000000000087a41eccd930b7ffffffffff39e6c05691d617ffffffffff347c19c2764fc <|
  consChunk 288 0x7ffffffffffa63c4d3fcab55800000000002de279c6f50e17ffffffffff924c1694bc2d3 <|
  consChunk 288 0x800000000001788ad9dc6c817ffffffffffc81df4f5ff04b800000000003f9305fda28d6 <|
  consChunk 288 0x7ffffffffffdd20f786f05b67ffffffffffe54f6541f2cd980000000000233edf18ce291 <|
  consChunk 288 0x7fffffffffff5f0eacf240a28000000000020b870daa2d048000000000002f8869119bcc <|
  consChunk 288 0x7fffffffffffb14255264dc4800000000001357883d7652c7ffffffffffeeb809105eeff <|
  consChunk 288 0x7fffffffffff2f175f96c4677fffffffffffcf463daf8be87ffffffffffe86f2bf452711 <|
  consChunk 288 0x800000c7491ff83e266d8f40800000548b0e19169069f8008000000000001bce4012d39a <|
  consChunk 288 0x8000001bb537dd0ee49e668c8000001dbf9beda89b4ee0a88000004ba445261a43bd5da0 <|
  consChunk 288 0x800000017d20f54bf8fb557c800000086b2bd475bdc493208000000dc4e940bcc377b042 <|
  consChunk 288 0x80000002280b3e96ea12235380000002eb6d05eab3abbce780000005eeb52696ec2ca13c <|
  consChunk 288 0x8000000087b71c2442553dc080000000ecce3e13a09ffd3380000000787850c99bab2587 <|
  consChunk 288 0x80000000c57ddbac465e37708000000001bbe20f295e6fd980000000d401a21280e9382e <|
  consChunk 288 0x80000000425e4f589f567453800000003c72cb386f32986880000000162cf11927321940 <|
  consChunk 288 0x80000000018c582f0e17a8c0800000006320b3e8459bd83d800000000450e8d80ebe1e01 <|
  consChunk 288 0x800000000000239adb94374c8000000000bd4079c574f2988000000023ad55e6939e405f <|
  0x800000000078e6bcb6190c5b80000000007af3ea200058d48000000000000005a260c7a9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3138` pass. -/
theorem node3138_first : firstCheck 3138 node3138 = true := by
  cega

/-- The fields `13` to `24` of the node `3138` pass. -/
theorem node3138_second : fieldsCheck 13 12 3138 node3138 = true := by
  cega

/-- The stored value of the node `3139`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3139 : ℕ :=
  consChunk 288 0x800000000013980f68fa5b07800000000021805d7cdf6c397fffffffffe9b6159cbe1872 <|
  consChunk 288 0x80000000000863168f09f4737ffffffffff3ca46e8a090cf7ffffffffff36fbd6f6f474e <|
  consChunk 288 0x7ffffffffffa73ebfb45a13a800000000002d6d5092e01cb7ffffffffff93f12b18e8c08 <|
  consChunk 288 0x800000000001784bfb3a88cb7ffffffffffc8f836e0e0e29800000000003ebb13c187c63 <|
  consChunk 288 0x7ffffffffffddbbf100d59a77ffffffffffe59611d1f9fad8000000000022cda6ead1536 <|
  consChunk 288 0x7fffffffffff5fa545bb983f80000000000206342960c45a8000000000002d8fbbe695bf <|
  consChunk 288 0x7fffffffffffb319bdc2dbe88000000000012f9e2c3ad96f7ffffffffffeee0389e3a185 <|
  consChunk 288 0x7fffffffffff313487d98c657fffffffffffd00e74885a627ffffffffffe8b512f610747 <|
  consChunk 288 0x800000c48201052c0b6d664080000053444132f940f753b08000000000001b936d85214f <|
  consChunk 288 0x8000001b523de604932c7d348000001d5cf388e29750f8b08000004aaf2b47b75cc83ff0 <|
  consChunk 288 0x8000000179487ac928a3c531800000084978c883e28f8cb28000000d9c4513fd0068ecaa <|
  consChunk 288 0x800000021fbcf3a288404fb380000002e0a12814e57f9a6380000005dd555af758af6d61 <|
  consChunk 288 0x80000000862e8a3e3a2e25ef80000000e9c30220979d83a38000000077eaa0384365995f <|
  consChunk 288 0x80000000c386261929bb35118000000001a6eef84226c6a980000000d00d467c27364d4f <|
  consChunk 288 0x8000000040fc2542c192460a800000003bc5688a35e007ec80000000161b6849b8028cfe <|
  consChunk 288 0x8000000001834cdb7324644c800000006205eced82b4a1f180000000043921fa41663189 <|
  consChunk 288 0x8000000000002290f2ce39218000000000baefb8309016568000000023497fac9c0f0f44 <|
  0x800000000076e3eef19607c9800000000078eb5b24acabc580000000000000058ab8d235

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3139` pass. -/
theorem node3139_first : firstCheck 3139 node3139 = true := by
  cega

/-- The fields `13` to `24` of the node `3139` pass. -/
theorem node3139_second : fieldsCheck 13 12 3139 node3139 = true := by
  cega

/-- The stored value of the node `3140`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3140 : ℕ :=
  consChunk 288 0x8000000000135707f33377ae800000000020f635bb70461a7fffffffffea25bb4c3aeb68 <|
  consChunk 288 0x800000000008492e6a8899a67ffffffffff3f9afa86c13db7ffffffffff39b9ff1c53b58 <|
  consChunk 288 0x7ffffffffffa85d93b53d2c2800000000002ce84ec8055517ffffffffff95b457a9ae3a4 <|
  consChunk 288 0x800000000001775da98d66737ffffffffffc9e204162a505800000000003dd0b4e03fffc <|
  consChunk 288 0x7ffffffffffde5fe9f164bab7ffffffffffe5e5a2f8eeba4800000000002252d4ce811c5 <|
  consChunk 288 0x7fffffffffff60754dbe1923800000000002002dd8e1179b8000000000002ba4cf980bdc <|
  consChunk 288 0x7fffffffffffb4f295bac3eb8000000000012987feeb986f7ffffffffffef0e66e3a643d <|
  consChunk 288 0x7fffffffffff338506f009907fffffffffffd0e83a6a0dc97ffffffffffe903567158ac4 <|
  consChunk 288 0x800000c19d9f83373490292080000051eff715937b4eefb08000000000001b4b36bd7e07 <|
  consChunk 288 0x8000001aeb4e2d3b87d135248000001cf63fd907ca33e4f080000049afd342b1745baa70 <|
  consChunk 288 0x8000000175376fda84aef5698000000826a1a1569d9a382a8000000d71ca94fca02c1802 <|
  consChunk 288 0x8000000217154bdafe0288f080000002d57c8b002a87086580000005cb1a74907a0dedaf <|
  consChunk 288 0x800000008492ed308a03387e80000000e6a1683e5b53119580000000774e53de78374f48 <|
  consChunk 288 0x80000000c16e6c53934e4ba2800000000192dd8c0094459c80000000cbfa72653d0a630b <|
  consChunk 288 0x800000003f96999de634d85f800000003b1051f0f587704f8000000016077c4ca4593b28 <|
  consChunk 288 0x80000000017a3bbe8f8f7dd68000000060d697110f72ae64800000000421af44b68fa6c3 <|
  consChunk 288 0x800000000000218ee781b0558000000000b847613293c2d38000000022e4b9ee13e725f0 <|
  0x800000000074da64fb4c01f2800000000076dbf4b21810718000000000000005731c182c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3140` pass. -/
theorem node3140_first : firstCheck 3140 node3140 = true := by
  cega

/-- The fields `13` to `24` of the node `3140` pass. -/
theorem node3140_second : fieldsCheck 13 12 3140 node3140 = true := by
  cega

/-- The stored value of the node `3141`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3141 : ℕ :=
  consChunk 288 0x8000000000131045fa75623f80000000002063917295b6ae7fffffffffea99d354530f3f <|
  consChunk 288 0x8000000000082cbe0c2e78077ffffffffff42c58393ccdff7ffffffffff3cb191ea1fc2b <|
  consChunk 288 0x7ffffffffffa9969f8d5fd3d800000000002c54977ae27997ffffffffff9792df7d36220 <|
  consChunk 288 0x80000000000175c8c9487af97ffffffffffcad9f3548bb81800000000003cd57a811112c <|
  consChunk 288 0x7ffffffffffdf0bf2b3fe9b47ffffffffffe63d71ce3e9838000000000021cf34a1938eb <|
  consChunk 288 0x7fffffffffff617c253337a2800000000001f980ce58e4a880000000000029c83758e8e7 <|
  consChunk 288 0x7fffffffffffb6cbf69d5e92800000000001233dd5c107bd7ffffffffffef42278773426 <|
  consChunk 288 0x7fffffffffff3604ef5a0b5d7fffffffffffd1d153a269057ffffffffffe9595889fe1f8 <|
  consChunk 288 0x800000be9d06df1534722000800000508ee594a204a7f5308000000000001af62ecbfdfe <|
  consChunk 288 0x8000001a808d5a74ba0c02088000001c8b9c5d12986b57d880000048a685dd1d9c4f60f0 <|
  consChunk 288 0x8000000170eddb17087b4ad48000000802b43d4b57b190708000000d45829e3d5a935a8e <|
  consChunk 288 0x800000020e182a327284f9ba80000002ca02bd4bb8a41e0980000005b808d07c731cb2a8 <|
  consChunk 288 0x8000000082e486a74226ae0680000000e36a40faf7098cef8000000076a27f72a5209510 <|
  consChunk 288 0x80000000bf36ce8ac164562a80000000017fae641c57872480000000c7cb639590f653e5 <|
  consChunk 288 0x800000003e2e6f55363d1ba9800000003a53a0a479b1633e8000000015f10480f39cbfba <|
  consChunk 288 0x8000000001712b96cae864a4800000005f92ec58ef06ffb480000000040a9116540a142e <|
  consChunk 288 0x8000000000002094a4b12df48000000000b548b3ef18e2ec80000000227f0bd089b7fe6a <|
  0x800000000072cae97864944d800000000074c683c6c3707a80000000000000055b8dc20d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3141` pass. -/
theorem node3141_first : firstCheck 3141 node3141 = true := by
  cega

/-- The fields `13` to `24` of the node `3141` pass. -/
theorem node3141_second : fieldsCheck 13 12 3141 node3141 = true := by
  cega

/-- The stored value of the node `3142`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3142 : ℕ :=
  consChunk 288 0x800000000012c443750be47880000000001fc94223ab10327fffffffffeb11d51975638a <|
  consChunk 288 0x8000000000080df9437886037ffffffffff461f424bbe5227ffffffffff3fdda4d7df10c <|
  consChunk 288 0x7ffffffffffaae7c1c1db5d3800000000002bb34aafb9f897ffffffffff998a15aff123d <|
  consChunk 288 0x80000000000173965d6755817ffffffffffcbdea35b5087a800000000003bcaedb1cb340 <|
  consChunk 288 0x7ffffffffffdfbf2244afcd87ffffffffffe69cd970c51c18000000000021438dda8eb65 <|
  consChunk 288 0x7fffffffffff62b720f43f13800000000001f2399eb2cbd280000000000027fa677be2ff <|
  consChunk 288 0x7fffffffffffb8a50eb0ba088000000000011cc736b281f67ffffffffffef7b0f46cc8c7 <|
  consChunk 288 0x7fffffffffff38b070db5a737fffffffffffd2c79be61a497ffffffffffe9b67c93fb6b8 <|
  consChunk 288 0x800000bb816bf1a00de162c08000004f21d1cb7ea40e2c408000000000001a94f630037d <|
  consChunk 288 0x8000001a12257dd18ceeb9188000001c1d2ab75f2863788480000047939a3ef2c4d23460 <|
  consChunk 288 0x800000016c6c27e84c67de7e80000007ddc00337bc65b8908000000d1778d5d392c1510c <|
  consChunk 288 0x8000000204c9e367f47155a480000002be37d38f02d209be80000005a42607b6df34121c <|
  consChunk 288 0x800000008123b64c40b185ff80000000e01e7b3785437cb48000000075e6569f7f01b4ab <|
  consChunk 288 0x80000000bcdfa0c5e53909fd80000000016d60e1b2ca02f180000000c3827c8f6bb6846f <|
  consChunk 288 0x800000003cc4694a45ab354280000000398f7a6b50f0105c8000000015d7db3e2da88c94 <|
  consChunk 288 0x800000000168236b2f55b848800000005e3b49f51941d6538000000003f3c70bbcb3dffa <|
  consChunk 288 0x8000000000001fa210febb458000000000b1f59bb507de238000000022187c7e85542352 <|
  0x800000000070b642cd937f0c800000000072abd107b242e980000000000000054410d5ad

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3142` pass. -/
theorem node3142_first : firstCheck 3142 node3142 = true := by
  cega

/-- The fields `13` to `24` of the node `3142` pass. -/
theorem node3142_second : fieldsCheck 13 12 3142 node3142 = true := by
  cega

/-- The stored value of the node `3143`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3143 : ℕ :=
  consChunk 288 0x8000000000127377f39a078b80000000001f2813f9dbf2e67fffffffffeb8d3c909978b6 <|
  consChunk 288 0x800000000007ed12f46be1e97ffffffffff49a38c4d20a137ffffffffff433967495b866 <|
  consChunk 288 0x7ffffffffffac4ee2e75356a800000000002b05844988b247ffffffffff9b975f421f329 <|
  consChunk 288 0x80000000000170cf7b3dc3937ffffffffffcceebbed5e675800000000003ab28e2ae4637 <|
  consChunk 288 0x7ffffffffffe07896df02b667ffffffffffe703379effdb88000000000020b0a2f3fc559 <|
  consChunk 288 0x7fffffffffff64238d86bc8e800000000001ea64b57f92af800000000000263bb75234e6 <|
  consChunk 288 0x7fffffffffffba7d1fa1ff28800000000001162b508f9adb7ffffffffffefb8b45e24b43 <|
  consChunk 288 0x7fffffffffff3b83da40e0097fffffffffffd3c9082471767ffffffffffea1a27b3353f2 <|
  consChunk 288 0x800000b84c291ffc1a689a808000004da98e256c610340308000000000001a2839818e30 <|
  consChunk 288 0x80000019a045943c765fd22c8000001bab1233430174d6c8800000467774e4e37cb86510 <|
  consChunk 288 0x8000000167b322aece9a1a2b80000007b7d5b706455133128000000ce7bb7e64f5da1bd8 <|
  consChunk 288 0x80000001fb2f328767ba32f980000002b2205ad7ae0951fb800000058f78da3c1cf9112f <|
  consChunk 288 0x800000007f50f82db71ba53b80000000dcbf20bedc221f1e8000000075192dd47c6b7677 <|
  consChunk 288 0x80000000ba6968d986a87b7b80000000015bf34515a5f84180000000bf223e9600e93648 <|
  consChunk 288 0x800000003b5948a6d80c68598000000038c410f15c6982098000000015bbddfa4e09ab98 <|
  consChunk 288 0x80000000015f2a697756c1a9800000005cd02eb07f84fe878000000003dd5010087d4908 <|
  consChunk 288 0x8000000000001eb70f186b7d8000000000ae50b3c6cde2da8000000021b112f9c79449bd <|
  0x80000000006e9d323b63618c8000000000708c9fe4bfc39e80000000000000052ca83a80

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3143` pass. -/
theorem node3143_first : firstCheck 3143 node3143 = true := by
  cega

/-- The fields `13` to `24` of the node `3143` pass. -/
theorem node3143_second : fieldsCheck 13 12 3143 node3143 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
