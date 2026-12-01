/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0644
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5248` to `5255` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5248` to `5255`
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

* `node5248` to `node5255`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5248_first`, `_second` to `node5255_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5248`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5248 : ℕ :=
  consChunk 288 0x8000000000000012d49755f48000000000000057bc14886e7fffffffffffff6da33e7ab0 <|
  consChunk 288 0x800000000000000d8ba243b87fffffffffffffec01fc29b77fffffffffffffe6b07c7cf6 <|
  consChunk 288 0x7ffffffffffffff8466d7e6d8000000000000008c5f3fd9f7ffffffffffffff4ff2f2b08 <|
  consChunk 288 0x8000000000000003f9a4a8217ffffffffffffffc1900d710800000000000000801784119 <|
  consChunk 288 0x7ffffffffffffffceaddd6d07ffffffffffffffcff690fac8000000000000003e4efe201 <|
  consChunk 288 0x7fffffffffffffff0e2a348b800000000000000397b947c47fffffffffffffffff7a63a7 <|
  consChunk 288 0x7fffffffffffffff7fdeea0280000000000000021d6e3c6a7ffffffffffffffe3bb59b99 <|
  consChunk 288 0x7ffffffffffffffe771833fb7fffffffffffffff8bc3e9727ffffffffffffffdba55a84a <|
  consChunk 288 0x80000000000ed16da94740f68000000001d72e2237b1b2537fffffffffffffffe957f00c <|
  consChunk 288 0x8000000000000a1877c3094d8000000000009fc81e85945a80000000000041d134a2d0a2 <|
  consChunk 288 0x8000000000001f0283029bee80000000000008b697ae848780000000000028583cdc1242 <|
  consChunk 288 0x80000000000005536f56e334800000000000014ea52ee0ba8000000000001253751fce3c <|
  consChunk 288 0x800000000000009875d764ab800000000000009351a0d5f480000000000000330e3a6e8f <|
  consChunk 288 0x800000000000006cdad9e2cc800000000000000342fe9b218000000000000184ca6eb529 <|
  consChunk 288 0x8000000000000056870e919480000000000000ac5e53fded8000000000000012995a8461 <|
  consChunk 288 0x800000000000000d18bb0582800000000000003a5dc1a49f8000000000000011812a8a81 <|
  consChunk 288 0x800000000000000a22e8534e80000000000000060131b4db800000000000005bc827b130 <|
  0x800000000000c9f1fecdd44e8000000000005df747ac359f8000000000000000491d3c21

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5248` pass. -/
theorem node5248_first : firstCheck 5248 node5248 = true := by
  cega

/-- The fields `13` to `24` of the node `5248` pass. -/
theorem node5248_second : fieldsCheck 13 12 5248 node5248 = true := by
  cega

/-- The stored value of the node `5249`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5249 : ℕ :=
  consChunk 288 0x800000000000001284b1406380000000000000561e213e497fffffffffffff6fdb16de36 <|
  consChunk 288 0x800000000000000d4f3232ee7fffffffffffffec5a29c46d7fffffffffffffe723d2e0ba <|
  consChunk 288 0x7ffffffffffffff8688bd5d98000000000000008a0bbe1957ffffffffffffff5300ccfc5 <|
  consChunk 288 0x8000000000000003e83bf2967ffffffffffffffc29b127768000000000000007de87a8d7 <|
  consChunk 288 0x7ffffffffffffffcf7e73dc57ffffffffffffffd0d3c19388000000000000003d4145d80 <|
  consChunk 288 0x7fffffffffffffff11e13e9b800000000000000387ac47427fffffffffffffffff358c70 <|
  consChunk 288 0x7fffffffffffffff8246701a8000000000000002148dbc1a7ffffffffffffffe43f6e0a1 <|
  consChunk 288 0x7ffffffffffffffe7df01d2a7fffffffffffffff8e4f48427ffffffffffffffdc47b4ace <|
  consChunk 288 0x80000000000ead7b61d2d1248000000001d4016c6b41c4f37fffffffffffffffe95651dd <|
  consChunk 288 0x80000000000009e9a65c40d68000000000009d88ceaa59ea8000000000004176329108fc <|
  consChunk 288 0x8000000000001ee3526208dd8000000000000881141c54dd80000000000027ab101187a8 <|
  consChunk 288 0x800000000000053e0a3cd5378000000000000143ad508a39800000000000120abe889695 <|
  consChunk 288 0x800000000000009532e4eb83800000000000008e268b75358000000000000031095630be <|
  consChunk 288 0x8000000000000069876cdcb98000000000000003441ca89b800000000000017da3777219 <|
  consChunk 288 0x8000000000000054b1552cbf80000000000000a9a73024d08000000000000011ccdd012d <|
  consChunk 288 0x800000000000000d0dbddb4480000000000000387f88ab83800000000000001171e9f220 <|
  consChunk 288 0x8000000000000009f45af17a8000000000000005f74dd36e800000000000005a793378ce <|
  0x800000000000c990eb7d4c828000000000005d87250c14e1800000000000000048c014ae

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5249` pass. -/
theorem node5249_first : firstCheck 5249 node5249 = true := by
  cega

/-- The fields `13` to `24` of the node `5249` pass. -/
theorem node5249_second : fieldsCheck 13 12 5249 node5249 = true := by
  cega

/-- The stored value of the node `5250`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5250 : ℕ :=
  consChunk 288 0x8000000000000012357dafbc800000000000005487c06b587fffffffffffff720a08edde <|
  consChunk 288 0x800000000000000d13457b617fffffffffffffecb14e013a7fffffffffffffe7959ecd00 <|
  consChunk 288 0x7ffffffffffffff88a90ad8780000000000000087bfc6c957ffffffffffffff560839e9b <|
  consChunk 288 0x8000000000000003d6eae2ed7ffffffffffffffc3a7b00b48000000000000007bbcea46d <|
  consChunk 288 0x7ffffffffffffffd0501a8f07ffffffffffffffd1ac3f0a88000000000000003c33d7efd <|
  consChunk 288 0x7fffffffffffffff15ba72ba800000000000000377cb1bbc7fffffffffffffffff14d604 <|
  consChunk 288 0x7fffffffffffffff8485d8bf80000000000000020ba116fe7ffffffffffffffe4c08fe4a <|
  consChunk 288 0x7ffffffffffffffe84b4985f7fffffffffffffff90ada60b7ffffffffffffffdce858415 <|
  consChunk 288 0x80000000000e8a0cdc88dba68000000001d0da3e3221b42a7fffffffffffffffe971204b <|
  consChunk 288 0x80000000000009bcbb75d5de8000000000009b577dae5357800000000000411cfcff0bf8 <|
  consChunk 288 0x8000000000001ec3a51cba81800000000000084dd1ffb6a580000000000027030e1297a2 <|
  consChunk 288 0x80000000000005296630499b80000000000001394ee46a7880000000000011c4612e13c6 <|
  consChunk 288 0x800000000000009202130444800000000000008949b93346800000000000002f23779395 <|
  consChunk 288 0x80000000000000665bfa4c0a8000000000000003453d801f8000000000000176c483e30b <|
  consChunk 288 0x8000000000000052f05c2ade80000000000000a6fc2ea56480000000000000111196b6a3 <|
  consChunk 288 0x800000000000000d000024678000000000000036b9142e5e800000000000001164ff6613 <|
  consChunk 288 0x8000000000000009c6ba87a28000000000000005ec11c7c0800000000000005931054836 <|
  0x800000000000c92fff7383448000000000005d17b1719a8f80000000000000004863b3b6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5250` pass. -/
theorem node5250_first : firstCheck 5250 node5250 = true := by
  cega

/-- The fields `13` to `24` of the node `5250` pass. -/
theorem node5250_second : fieldsCheck 13 12 5250 node5250 = true := by
  cega

/-- The stored value of the node `5251`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5251 : ℕ :=
  consChunk 288 0x8000000000000011e69d0abb8000000000000052f862f7d07fffffffffffff74309707f8 <|
  consChunk 288 0x800000000000000cd78efb577fffffffffffffed07bc52d87fffffffffffffe8063e8c55 <|
  consChunk 288 0x7ffffffffffffff8acb9866e80000000000000085798b2d47ffffffffffffff590d65d37 <|
  consChunk 288 0x8000000000000003c596ae027ffffffffffffffc4b8a388080000000000000079915fd2b <|
  consChunk 288 0x7ffffffffffffffd124db22d7ffffffffffffffd280097bb8000000000000003b2462fd3 <|
  consChunk 288 0x7fffffffffffffff19ccbbaf80000000000000036803f97d7fffffffffffffffff250baa <|
  consChunk 288 0x7fffffffffffffff8692442080000000000000020291ce287ffffffffffffffe53eb71a3 <|
  consChunk 288 0x7ffffffffffffffe8b6bea9f7fffffffffffffff92d2e8e47ffffffffffffffdd8807656 <|
  consChunk 288 0x80000000000e672e5633c3f88000000001cdb8142dba87757fffffffffffffffe9b2b71b <|
  consChunk 288 0x800000000000099293a6639c8000000000009937a34063cc80000000000040c667a2245e <|
  consChunk 288 0x8000000000001ea31d80059f800000000000081dc39d94da8000000000002661ecd12113 <|
  consChunk 288 0x8000000000000515d5d4301a800000000000012fd45b7b5a80000000000011814407d39f <|
  consChunk 288 0x800000000000008ee268b2b18000000000000084dfc1823a800000000000002d6bc55b94 <|
  consChunk 288 0x800000000000006368c7f795800000000000000344869db280000000000001705109e40a <|
  consChunk 288 0x80000000000000515071cccc80000000000000a45b3daf2780000000000000106e8e3461 <|
  consChunk 288 0x800000000000000cebd916ba8000000000000035132902f280000000000000115a30236a <|
  consChunk 288 0x80000000000000099a01d3968000000000000005dde0927f8000000000000057f0b9dec2 <|
  0x800000000000c8cf50fc9ad58000000000005ca90c70aed080000000000000004807fd1f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5251` pass. -/
theorem node5251_first : firstCheck 5251 node5251 = true := by
  cega

/-- The fields `13` to `24` of the node `5251` pass. -/
theorem node5251_second : fieldsCheck 13 12 5251 node5251 = true := by
  cega

/-- The stored value of the node `5252`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5252 : ℕ :=
  consChunk 288 0x800000000000001197f54bdf80000000000000516fc2ef937fffffffffffff764f00fcf5 <|
  consChunk 288 0x800000000000000c9bf9ac467fffffffffffffed5d8ddd027fffffffffffffe875d0c8ca <|
  consChunk 288 0x7ffffffffffffff8cf14ed8c80000000000000083385fa717ffffffffffffff5c11759f0 <|
  consChunk 288 0x8000000000000003b43915d87ffffffffffffffc5ce893878000000000000007764e7725 <|
  consChunk 288 0x7ffffffffffffffd1fd2e1427ffffffffffffffd34f354be8000000000000003a1249f03 <|
  consChunk 288 0x7fffffffffffffff1e1d603980000000000000035851f0907fffffffffffffffff67e7a1 <|
  consChunk 288 0x7fffffffffffffff886a4c6f8000000000000001f95a801f7ffffffffffffffe5b9eee2f <|
  consChunk 288 0x7ffffffffffffffe9217f39a7fffffffffffffff94bcd5d07ffffffffffffffde26fb0cd <|
  consChunk 288 0x80000000000e44e1b2e635c78000000001ca9a9d234dd31b7fffffffffffffffea1d011c <|
  consChunk 288 0x800000000000096bc0c5931a800000000000972a969d96448000000000004073317c87c0 <|
  consChunk 288 0x8000000000001e81856ed24e80000000000007f16cd6ae3280000000000025c86b6539bb <|
  consChunk 288 0x8000000000000503796eed8580000000000001276bc2f4168000000000001141c9e89b58 <|
  consChunk 288 0x800000000000008bd3774c788000000000000080fdd319ec800000000000002bebbc56a8 <|
  consChunk 288 0x8000000000000060b7333bbb800000000000000340f30e98800000000000016a58e517b4 <|
  consChunk 288 0x800000000000004fd7e4c5c980000000000000a1c2b6e655800000000000000fe7b3f932 <|
  consChunk 288 0x800000000000000ccf55b92a800000000000003392c54f9280000000000000115120ef10 <|
  consChunk 288 0x80000000000000096e2bb4738000000000000005cc280bf08000000000000056b7d82b7c <|
  0x800000000000c86f2b62d0388000000000005c3b75f11978800000000000000047acbbb9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5252` pass. -/
theorem node5252_first : firstCheck 5252 node5252 = true := by
  cega

/-- The fields `13` to `24` of the node `5252` pass. -/
theorem node5252_second : fieldsCheck 13 12 5252 node5252 = true := by
  cega

/-- The stored value of the node `5253`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5253 : ℕ :=
  consChunk 288 0x800000000000001149b4ee68800000000000004fede718e37fffffffffffff7865415372 <|
  consChunk 288 0x800000000000000c60aadcee7fffffffffffffedb29edaa27fffffffffffffe8e431b08b <|
  consChunk 288 0x7ffffffffffffff8f180d87880000000000000080fccaf397ffffffffffffff5f1262dc4 <|
  consChunk 288 0x8000000000000003a2e110297ffffffffffffffc6e7c9f4880000000000000075392c827 <|
  consChunk 288 0x7ffffffffffffffd2d7ed70d7ffffffffffffffd419eb83b80000000000000038febb21a <|
  consChunk 288 0x7fffffffffffffff229f2763800000000000000348bd82047fffffffffffffffffd3d0c5 <|
  consChunk 288 0x7fffffffffffffff8a1655448000000000000001f00783677ffffffffffffffe63255e3c <|
  consChunk 288 0x7ffffffffffffffe98b60bce7fffffffffffffff967370857ffffffffffffffdec4db617 <|
  consChunk 288 0x80000000000e231d7ba8a4458000000001c781c4a39776847fffffffffffffffeaa93a73 <|
  consChunk 288 0x80000000000009486b2d0b27800000000000952f32c4bc858000000000004023d58cca1b <|
  consChunk 288 0x8000000000001e5ed7170e5c80000000000007c8ca40d4bf800000000000253622495361 <|
  consChunk 288 0x80000000000004f235b8cd2d80000000000001201f67c52e8000000000001105b9135f20 <|
  consChunk 288 0x8000000000000088d557d4b3800000000000007da6a39d6d800000000000002aa5e52057 <|
  consChunk 288 0x800000000000005e47f53d3280000000000000033ab8c0d08000000000000164d404a3ae <|
  consChunk 288 0x800000000000004e854fa8cd800000000000009f31845410800000000000000f7db2541b <|
  consChunk 288 0x800000000000000caac0ce3a8000000000000032382e5db680000000000000114993ffda <|
  consChunk 288 0x8000000000000009433329b68000000000000005b78e6a1b800000000000005583f58100 <|
  0x800000000000c80f590963a98000000000005bcebf596ca0800000000000000047521054

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5253` pass. -/
theorem node5253_first : firstCheck 5253 node5253 = true := by
  cega

/-- The fields `13` to `24` of the node `5253` pass. -/
theorem node5253_second : fieldsCheck 13 12 5253 node5253 = true := by
  cega

/-- The stored value of the node `5254`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5254 : ℕ :=
  consChunk 288 0x8000000000000010fc463826800000000000004e73165f447fffffffffffff7a73195fa5 <|
  consChunk 288 0x800000000000000c25f7f29e7fffffffffffffee069923787fffffffffffffe951064d1e <|
  consChunk 288 0x7ffffffffffffff913b369cd8000000000000007ec8552d97ffffffffffffff620b8773f <|
  consChunk 288 0x800000000000000391aeddf27ffffffffffffffc80100e88800000000000000731207ce9 <|
  consChunk 288 0x7ffffffffffffffd3b29f65a7ffffffffffffffd4e065b8a80000000000000037ec637b8 <|
  consChunk 288 0x7fffffffffffffff273582ed8000000000000003395a47bd800000000000000000560a63 <|
  consChunk 288 0x7fffffffffffffff8ba6b6438000000000000001e6b3c20c7ffffffffffffffe6a81a26f <|
  consChunk 288 0x7ffffffffffffffe9f3fd1ca7fffffffffffffff980728287ffffffffffffffdf60d7f9b <|
  consChunk 288 0x80000000000e01ce6a40d8058000000001c46db13edbd9fe7fffffffffffffffeb4989b6 <|
  consChunk 288 0x8000000000000928452904668000000000009342050760b18000000000003fd868965cc7 <|
  consChunk 288 0x8000000000001e3b3b23238680000000000007a3503ab1da80000000000024a99077b10f <|
  consChunk 288 0x80000000000004e1b59996338000000000000119d1c870bb80000000000010cc413bf2e5 <|
  consChunk 288 0x8000000000000085e897b6fc800000000000007ac8f679c0800000000000002994cda464 <|
  consChunk 288 0x800000000000005c12f40c23800000000000000332ed6d46800000000000015fa2260937 <|
  consChunk 288 0x800000000000004d4f01e5f3800000000000009ca7407041800000000000000f2d46b750 <|
  consChunk 288 0x800000000000000c804db30c8000000000000030feef1afe80000000000000114339237f <|
  consChunk 288 0x80000000000000091913524f8000000000000005a19a83e5800000000000005450f68d57 <|
  0x800000000000c7afc522021b8000000000005b62d63d0fde800000000000000046f80629

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5254` pass. -/
theorem node5254_first : firstCheck 5254 node5254 = true := by
  cega

/-- The fields `13` to `24` of the node `5254` pass. -/
theorem node5254_second : fieldsCheck 13 12 5254 node5254 = true := by
  cega

/-- The stored value of the node `5255`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5255 : ℕ :=
  consChunk 288 0x8000000000000010b035ce20800000000000004cffbdfa0b7fffffffffffff7c7829666b <|
  consChunk 288 0x800000000000000bec520d797fffffffffffffee590963a07fffffffffffffe9bbd3700d <|
  consChunk 288 0x7ffffffffffffff9354c1a108000000000000007c9d222cb7ffffffffffffff64f6b8b86 <|
  consChunk 288 0x800000000000000380cc79977ffffffffffffffc915c21e480000000000000070f4970f4 <|
  consChunk 288 0x7ffffffffffffffd48a077847ffffffffffffffd5a2e678480000000000000036decf7db <|
  consChunk 288 0x7fffffffffffffff2bbb048280000000000000032a4238a1800000000000000000d6d6a4 <|
  consChunk 288 0x7fffffffffffffff8d302bc78000000000000001dd828fab7ffffffffffffffe71b71f8f <|
  consChunk 288 0x7ffffffffffffffea5acb7c87fffffffffffffff998d3d337ffffffffffffffdff9da45a <|
  consChunk 288 0x80000000000de0db3724fec18000000001c15eb712474ca37fffffffffffffffebec11b0 <|
  consChunk 288 0x800000000000090a996cc9ef800000000000915e038f90be8000000000003f909440123a <|
  consChunk 288 0x8000000000001e16fda6657c80000000000007800652e706800000000000242068b9c89e <|
  consChunk 288 0x80000000000004d178f33f478000000000000114409bb3268000000000001094231da010 <|
  consChunk 288 0x80000000000000830e1b6b90800000000000007841718df78000000000000028ab3a6423 <|
  consChunk 288 0x800000000000005a08f3edbd80000000000000032abd5290800000000000015a8ffef0b1 <|
  consChunk 288 0x800000000000004c244714fd800000000000009a244ec6f5800000000000000eeee23e26 <|
  consChunk 288 0x800000000000000c532a808c800000000000002fdee7fcc280000000000000113d4b5374 <|
  consChunk 288 0x8000000000000008efc76bba80000000000000058c109d79800000000000005319f26d20 <|
  0x800000000000c7505e8a2be08000000000005af7aaa4019e8000000000000000469ea672

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5255` pass. -/
theorem node5255_first : firstCheck 5255 node5255 = true := by
  cega

/-- The fields `13` to `24` of the node `5255` pass. -/
theorem node5255_second : fieldsCheck 13 12 5255 node5255 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
