/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0500
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4096` to `4103` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4096` to `4103`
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

* `node4096` to `node4103`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4096_first`, `_second` to `node4103_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4096`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4096 : ℕ :=
  consChunk 288 0x7ffffffffffffe2a8209b0c47ffffffffffffe03c416717780000000000001eee7ff78fe <|
  consChunk 288 0x7ffffffffffffee4b9d47264800000000000014946bcc22e8000000000000183e97a72de <|
  consChunk 288 0x80000000000000bdfa35daf77fffffffffffffb30355fa8a80000000000000e26fa88275 <|
  consChunk 288 0x7fffffffffffffc078af008b800000000000006db34e38ad7fffffffffffff6a1b0b0a23 <|
  consChunk 288 0x8000000000000048477a6daf800000000000001eb31307f57fffffffffffffaca66516e7 <|
  consChunk 288 0x800000000000001fa874588c7fffffffffffffc5b0f185ec8000000000000001cbeb3826 <|
  consChunk 288 0x80000000000000058261e1a67fffffffffffffd51ed38d1980000000000000236374eef2 <|
  consChunk 288 0x800000000000002053a553af800000000000000363f762f3800000000000002ab3d06038 <|
  consChunk 288 0x8000000257670a4566d62427800000023795ae321d00f6867ffffffffffffffca3245c03 <|
  consChunk 288 0x80000000fe462f1daea397e3800000015f384b7ef6f9820d800000020070acfc480113b1 <|
  consChunk 288 0x800000000e26fc7b5dd19af68000000079f29275740f850e80000000bd542739b358c0a7 <|
  consChunk 288 0x800000001dc2b820038f16668000000036c4cff0ed18cf718000000056c49d17c0f375a3 <|
  consChunk 288 0x800000000228ca16437ba0b080000000119da5178da9e9ed800000000a24321801950fe5 <|
  consChunk 288 0x8000000008661232d06b280680000000002aa6ec2d43f047800000000d5746196302d91d <|
  consChunk 288 0x800000000510ec2fac89c3af8000000002e8ac9cd88555e38000000003036cc936cba835 <|
  consChunk 288 0x80000000003477892b6331c38000000004baf8092111ff02800000000033911f5c5acec4 <|
  consChunk 288 0x80000000000000000780b67280000000002c24e766ddcc568000000002c263ba7924efd7 <|
  0x80000000000364ce4ca8092c800000000003646e7eeb5f15800000000000000000caf90e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4096` pass. -/
theorem node4096_first : firstCheck 4096 node4096 = true := by
  cega

/-- The fields `13` to `24` of the node `4096` pass. -/
theorem node4096_second : fieldsCheck 13 12 4096 node4096 = true := by
  cega

/-- The stored value of the node `4097`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4097 : ℕ :=
  consChunk 288 0x7ffffffffffffe21cc9438827ffffffffffffdfa33e9e70580000000000001f84997cdaa <|
  consChunk 288 0x7ffffffffffffedfdc25c838800000000000014f1c31164d800000000000018af6049f96 <|
  consChunk 288 0x80000000000000c0f6b1e3db7fffffffffffffb1c33bfef780000000000000e62d1a0fe6 <|
  consChunk 288 0x7fffffffffffffbfa2af27dd800000000000006f3d24e3a07fffffffffffff67e2702ac7 <|
  consChunk 288 0x8000000000000049370ce3b0800000000000001f67d1daa37fffffffffffffab93115700 <|
  consChunk 288 0x800000000000001fe1b6f19d7fffffffffffffc4cb53a75e8000000000000001905572be <|
  consChunk 288 0x8000000000000005d108343e7fffffffffffffd4a0f8749f80000000000000241d20e703 <|
  consChunk 288 0x8000000000000020d43935948000000000000003a347c481800000000000002b55b3bcf9 <|
  consChunk 288 0x8000000263634e5fa726460480000002430fa3d27743c6a17ffffffffffffffc71cca046 <|
  consChunk 288 0x8000000102e9c630dc6e9c5f8000000165e176876e72bd8e800000020a77cfe51d427351 <|
  consChunk 288 0x800000000e60cd308593a705800000007bf1c77f1c2fc97680000000c09f5fa1aa086cb0 <|
  consChunk 288 0x800000001e237fe6f13d3881800000003786d03da22b55a88000000058157a61d686d9f7 <|
  consChunk 288 0x800000000238388606b85a068000000011d0139f7036dfd2800000000a421e0270824d36 <|
  consChunk 288 0x80000000088600131be6caf880000000002b529a517433d6800000000d7dd206259180c4 <|
  consChunk 288 0x80000000051d900e3d9d90028000000002fa4e3f460ae7ab8000000003075e10a2e8649e <|
  consChunk 288 0x8000000000365158a2ad37618000000004cc5d1258eb4a45800000000035fc13603fce76 <|
  consChunk 288 0x800000000000000007aa2b6a80000000002d9302ad477fb98000000002cd7c8acdc7f911 <|
  0x8000000000036ee804f92d518000000000036e8767db2c8a800000000000000000cdac69

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4097` pass. -/
theorem node4097_first : firstCheck 4097 node4097 = true := by
  cega

/-- The fields `13` to `24` of the node `4097` pass. -/
theorem node4097_second : fieldsCheck 13 12 4097 node4097 = true := by
  cega

/-- The stored value of the node `4098`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4098 : ℕ :=
  consChunk 288 0x7ffffffffffffe191c54ab3a7ffffffffffffdf0a78ea6f18000000000000201a8680e9e <|
  consChunk 288 0x7ffffffffffffedb069894988000000000000154ea6a6af48000000000000191fc50c0b0 <|
  consChunk 288 0x80000000000000c3ea7db60e7fffffffffffffb08633f90580000000000000e9e23ea1f0 <|
  consChunk 288 0x7fffffffffffffbed13b9de78000000000000070c014cc1f7fffffffffffff65b221e689 <|
  consChunk 288 0x800000000000004a21a3235a80000000000000201dbffe1a7fffffffffffffaa85c57339 <|
  consChunk 288 0x8000000000000020172a3a827fffffffffffffc3e826973c80000000000000015208cf1f <|
  consChunk 288 0x8000000000000006213d5ef17fffffffffffffd42643a0f28000000000000024d6f9e7ff <|
  consChunk 288 0x800000000000002153aa59e88000000000000003e3cb2c63800000000000002bf5cae6b6 <|
  consChunk 288 0x800000026f655732af58a682800000024e90d048c89a47ac7ffffffffffffffc3fcef355 <|
  consChunk 288 0x800000010789ed488e2ed035800000016c8926229f39c853800000021480e7ef4bedf9a0 <|
  consChunk 288 0x800000000e9a09ca542fa96d800000007dec95e5df5659a180000000c3e60c180a619b77 <|
  consChunk 288 0x800000001e8215deecc7c2668000000038455ae310b8e3ec8000000059620cafb08dec59 <|
  consChunk 288 0x800000000247e2d611a7d088800000001200fad7d60d9073800000000a5f2e6e4b17aa42 <|
  consChunk 288 0x8000000008a5892caed81fa980000000002c072f8c3db646800000000da33fc9e4c76fce <|
  consChunk 288 0x800000000529b758f42b3f5480000000030c13df44a5eb6f80000000030ae7f4fb88347d <|
  consChunk 288 0x80000000003833b0b30b42ab8000000004dd81dc6abab7df80000000003878f77fc1887d <|
  consChunk 288 0x800000000000000007d3df4c80000000002f04b7be3447f08000000002d87451cd0123e3 <|
  0x80000000000378f548cc673e8000000000037893df15a3de800000000000000000d06068

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4098` pass. -/
theorem node4098_first : firstCheck 4098 node4098 = true := by
  cega

/-- The fields `13` to `24` of the node `4098` pass. -/
theorem node4098_second : fieldsCheck 13 12 4098 node4098 = true := by
  cega

/-- The stored value of the node `4099`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4099 : ℕ :=
  consChunk 288 0x7ffffffffffffe1071e0fd527ffffffffffffde71fa26ebb800000000000020b03d98dae <|
  consChunk 288 0x7ffffffffffffed6398e8c4c800000000000015ab0f8f38f8000000000000198fbdeb84f <|
  consChunk 288 0x80000000000000c6d55ae0407fffffffffffffaf4c581ee880000000000000ed8ec861cc <|
  consChunk 288 0x7fffffffffffffbe046128eb80000000000000723c032d7e7fffffffffffff638a4ca759 <|
  consChunk 288 0x800000000000004b0737c9d78000000000000020d4d0eae57fffffffffffffa97e8d3087 <|
  consChunk 288 0x800000000000002048db418e7fffffffffffffc307727a0e800000000000000111121241 <|
  consChunk 288 0x800000000000000672e9e6087fffffffffffffd3aeaab9c6800000000000002590ecf7f9 <|
  consChunk 288 0x8000000000000021d1f63562800000000000000425678fe3800000000000002c94158001 <|
  consChunk 288 0x800000027b6c24e7b7bd6110800000025a184b192eb59c167ffffffffffffffc0d42d33d <|
  consChunk 288 0x800000010c261d488ab10db080000001732eacdcb8d08901800000021e8b0b39c99bf9cf <|
  consChunk 288 0x800000000ed2a9c1aa8a58db800000007fe2b54b0782613f80000000c727c18b48cdae7c <|
  consChunk 288 0x800000001ede68ec87d465bf8000000039004ee6bfff0e1e800000005aaa1f4c956e7965 <|
  consChunk 288 0x800000000257c87959e9bcd680000000123051b880038387800000000a7b5dd3743eb87e <|
  consChunk 288 0x8000000008c4a98ac3d8801380000000002cc52318dc5e05800000000dc789389b18c6a8 <|
  consChunk 288 0x800000000535608d0c3e14ff80000000031dfbea56775c8180000000030e09fdbe5b1d8e <|
  consChunk 288 0x80000000003a1ec0f1935ee18000000004ee6447df912a6180000000003b07ea60c11a88 <|
  consChunk 288 0x800000000000000007fdd05e8000000000307a32f6b97c948000000002e349738c209f15 <|
  0x80000000000382f527bfa36b8000000000038292f439316e800000000000000000d31507

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4099` pass. -/
theorem node4099_first : firstCheck 4099 node4099 = true := by
  cega

/-- The fields `13` to `24` of the node `4099` pass. -/
theorem node4099_second : fieldsCheck 13 12 4099 node4099 = true := by
  cega

/-- The stored value of the node `4100`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4100 : ℕ :=
  consChunk 288 0x7ffffffffffffe07cdddd27f7ffffffffffffddd9cd2b68e80000000000002145b46416e <|
  consChunk 288 0x7ffffffffffffed17572460480000000000001606f62819d800000000000019ff4223683 <|
  consChunk 288 0x80000000000000c9b7053cc17fffffffffffffae15c5050a80000000000000f13262790f <|
  consChunk 288 0x7fffffffffffffbd3c2e33588000000000000073b0d244b67fffffffffffff616b21261d <|
  consChunk 288 0x800000000000004be7c3a3ec80000000000000218cf6c1db7fffffffffffffa87d76700b <|
  consChunk 288 0x800000000000002076d69b417fffffffffffffc22941396d8000000000000000cd7e63fb <|
  consChunk 288 0x8000000000000006c5f5bfc57fffffffffffffd33a247f6280000000000000264ae5b504 <|
  consChunk 288 0x80000000000000224f18f1d0800000000000000468028fdd800000000000002d3091b670 <|
  consChunk 288 0x800000028776fa76a65c38d58000000265a568d3a95b36b97ffffffffffffffbda3fea62 <|
  consChunk 288 0x8000000110bdf322a053db0c8000000179d18a896d0530708000000228958ca10f687de1 <|
  consChunk 288 0x800000000f0aa737422a49288000000081d3f30eb69ae60080000000ca6432cbcc11fc72 <|
  consChunk 288 0x800000001f386fd7fca4e3df8000000039b7983757a38401800000005bed8f43ef04fd13 <|
  consChunk 288 0x800000000267e8ef1532e79680000000125e14a67df45ecf800000000a96a9a65b2b1b59 <|
  consChunk 288 0x8000000008e35f128e5fd52680000000002d8d2ab550cb39800000000deaac3cdb03ff84 <|
  consChunk 288 0x8000000005408bfdb5f5dac180000000033004e3c8b00198800000000310c53ffd6abcfb <|
  consChunk 288 0x80000000003c12bad4c28b4e8000000004ff034e145d489780000000003da90b23a0ba04 <|
  consChunk 288 0x80000000000000000827fced800000000031f397a6037c448000000002edfadcb5302bad <|
  0x8000000000038ce79fcb409d8000000000038c84a53eed4c800000000000000000d5ca40

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4100` pass. -/
theorem node4100_first : firstCheck 4100 node4100 = true := by
  cega

/-- The fields `13` to `24` of the node `4100` pass. -/
theorem node4100_second : fieldsCheck 13 12 4100 node4100 = true := by
  cega

/-- The stored value of the node `4101`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4101 : ℕ :=
  consChunk 288 0x7ffffffffffffdff31077f517ffffffffffffdd41fe60dc6800000000000021dadefd014 <|
  consChunk 288 0x7ffffffffffffeccbabdb2e48000000000000166251b766d80000000000001a6e47ae2bc <|
  consChunk 288 0x80000000000000cc8f2dde997ffffffffffffface29b913d80000000000000f4ccab8125 <|
  consChunk 288 0x7fffffffffffffbc78b4f49b80000000000000751e5dda4c7fffffffffffff5f54d8cab0 <|
  consChunk 288 0x800000000000004cc33b2172800000000000002246221e2c7fffffffffffffa782941de5 <|
  consChunk 288 0x8000000000000020a12699887fffffffffffffc14da01ddc8000000000000000875a6599 <|
  consChunk 288 0x80000000000000071a491c447fffffffffffffd2c8aa987c800000000000002704ce12e9 <|
  consChunk 288 0x8000000000000022cb0ca17b8000000000000004ab825078800000000000002dcb3b07ec <|
  consChunk 288 0x8000000293856434364d1340800000027137c11b280ce86e7ffffffffffffffba6dd5b70 <|
  consChunk 288 0x80000001155133165441a794800000018071707b408f3bd88000000232a0019321e9049d <|
  consChunk 288 0x800000000f41ff2b9ef9258f8000000083c0342030dd2ba580000000cd9b33252625b782 <|
  consChunk 288 0x800000001f9029d8528a3647800000003a6b30a1cb7c92dc800000005d2c4cc934440a02 <|
  consChunk 288 0x80000000027843cd6975f73f80000000128a45c71c07e8bb800000000ab1128879d39b81 <|
  consChunk 288 0x800000000901a9a8f55d7c7f80000000002e6039914e0ed0800000000e0cab1207b9d62d <|
  consChunk 288 0x80000000054b3be0358bc2188000000003422d713bf08af38000000003131c627bd6e7fa <|
  consChunk 288 0x80000000003e0fc33c50f6dd80000000050f5f14f1b9a1fd8000000000405c6fd6d6640c <|
  consChunk 288 0x80000000000000000852634580000000003370f29e4a54b38000000002f8880f61b7179c <|
  0x80000000000396cd8a691dfc8000000000039669cba1ab5a800000000000000000d8800e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4101` pass. -/
theorem node4101_first : firstCheck 4101 node4101 = true := by
  cega

/-- The fields `13` to `24` of the node `4101` pass. -/
theorem node4101_second : fieldsCheck 13 12 4101 node4101 = true := by
  cega

/-- The stored value of the node `4102`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4102 : ℕ :=
  consChunk 288 0x7ffffffffffffdf69c3584237ffffffffffffdcaa9bfa7d28000000000000226fafc36d9 <|
  consChunk 288 0x7ffffffffffffec809fcd409800000000000016bd183e32580000000000001adcc313f5f <|
  consChunk 288 0x80000000000000cf5d78d2ee7fffffffffffffabb301d36a80000000000000f85d331e4f <|
  consChunk 288 0x7fffffffffffffbbba0c76ac80000000000000768479a7bb7fffffffffffff5d47b7a86f <|
  consChunk 288 0x800000000000004d998d221f8000000000000023004229e87fffffffffffffa68dff9545 <|
  consChunk 288 0x8000000000000020c7d259f07fffffffffffffc074a077ff80000000000000003eb1a0a3 <|
  consChunk 288 0x80000000000000076fccef0c7fffffffffffffd25a3a71068000000000000027be8e68c0 <|
  consChunk 288 0x800000000000002345c8f9738000000000000004efce0787800000000000002e6409c498 <|
  consChunk 288 0x800000029f972ea81b83dcfe800000027ccf264a0e5440b97ffffffffffffffb733148f0 <|
  consChunk 288 0x8000000119dfc39f173fffaa80000001870e3b31aedc687b800000023caa39a8f947d327 <|
  consChunk 288 0x800000000f78b11e2ab1d8b78000000085a771e5a99adc0d80000000d0ccb224266e30fc <|
  consChunk 288 0x800000001fe59d6697bb862e800000003b1b1def4a33ad51800000005e6658ab53f3e097 <|
  consChunk 288 0x800000000288d8c4cf7f89fa8000000012b4ec2849a3d168800000000aca9bd3ad91b460 <|
  consChunk 288 0x80000000091f8af06c4fc26b80000000002f3f70d97b82fc800000000e2d8b9f37cf1980 <|
  consChunk 288 0x80000000055573f8123ae675800000000354745d70eaa2b2800000000315135036ea227d <|
  consChunk 288 0x80000000004015e6160b0e3880000000051f78c69421002a800000000043221c24cfe72c <|
  consChunk 288 0x8000000000000000087d01b9800000000034f231b399c80c800000000302f1125a4cf64f <|
  0x800000000003a0a8679c8f9a800000000003a043e765e333800000000000000000db366c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4102` pass. -/
theorem node4102_first : firstCheck 4102 node4102 = true := by
  cega

/-- The fields `13` to `24` of the node `4102` pass. -/
theorem node4102_second : fieldsCheck 13 12 4102 node4102 = true := by
  cega

/-- The stored value of the node `4103`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4103 : ℕ :=
  consChunk 288 0x7ffffffffffffdee105792737ffffffffffffdc13b5c246680000000000002304178f58e <|
  consChunk 288 0x7ffffffffffffec363cbf67c800000000000017173e999fc80000000000001b4aa791bd3 <|
  consChunk 288 0x80000000000000d2217e4bac7fffffffffffffaa87228b3880000000000000fbe37b6657 <|
  consChunk 288 0x7fffffffffffffbb005036568000000000000077e2f201037fffffffffffff5b440b94aa <|
  consChunk 288 0x800000000000004e6aa368518000000000000023bb44f2967fffffffffffffa59fd82048 <|
  consChunk 288 0x8000000000000020eadde4597fffffffffffffbf9e572daf7ffffffffffffffff38e6fa2 <|
  consChunk 288 0x8000000000000007c66b1c6b7fffffffffffffd1eed4f46a8000000000000028780dce3c <|
  consChunk 288 0x8000000000000023bf43a45e800000000000000534ce2320800000000000002efaf36c90 <|
  consChunk 288 0x80000002abac4f6865a367db80000002886b90496a5561677ffffffffffffffb3f50b1b3 <|
  consChunk 288 0x800000011e69a10ca8966db6800000018da7e2b5222921038000000246b4299fa0f3abd1 <|
  consChunk 288 0x800000000faebe26cf473947800000008789b2d8c6f7525080000000d3f8b15dc1997186 <|
  consChunk 288 0x800000002038d598592aa047800000003bc76d8f19e9da39800000005f9bbe574430a1c0 <|
  consChunk 288 0x800000000299a79b3de8191a8000000012de11ed3d6e3bdc800000000ae34a994fd02b59 <|
  consChunk 288 0x80000000093d05aceb14617b8000000000302c061ee2919b800000000e4d56170f84ec78 <|
  consChunk 288 0x80000000055f38f7247b05de800000000366d89095cf7b48800000000316aeac217dd1c3 <|
  consChunk 288 0x8000000000422510660e7b6180000000052f5235e45f86b0800000000045f9fb97fc1fa9 <|
  consChunk 288 0x800000000000000008a7d69b8000000000367723358d93f680000000030d3646793b2c0d <|
  0x800000000003aa7a03d8c16e800000000003aa14c4fffb8c800000000000000000dded55

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4103` pass. -/
theorem node4103_first : firstCheck 4103 node4103 = true := by
  cega

/-- The fields `13` to `24` of the node `4103` pass. -/
theorem node4103_second : fieldsCheck 13 12 4103 node4103 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
