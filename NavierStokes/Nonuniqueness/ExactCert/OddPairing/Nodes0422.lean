/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0410
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3376` to `3383` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3376` to `3383`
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

* `node3376` to `node3383`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3376_first`, `_second` to `node3383_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3376`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3376 : ℕ :=
  consChunk 288 0x80000000000007f0b4e42e5f800000000000117af6e708a97fffffffffffeebf1c0b39b5 <|
  consChunk 288 0x80000000000004c2e41e185e7ffffffffffffb9d8b0a5e367ffffffffffffd263878d789 <|
  consChunk 288 0x7ffffffffffffea32c8b3b0280000000000000e2e7c7413c7ffffffffffffe30238e58e5 <|
  consChunk 288 0x80000000000000417794a0187ffffffffffffe78bd510ca1800000000000024597cbafa6 <|
  consChunk 288 0x7fffffffffffff59745558917fffffffffffff6cd1339de58000000000000062916ba80b <|
  consChunk 288 0x7fffffffffffff686c3047b180000000000001262929419d80000000000000004ce003f3 <|
  consChunk 288 0x7fffffffffffffce5e7de8ec80000000000000503919f40b7fffffffffffff9d419357da <|
  consChunk 288 0x7fffffffffffff51d0670d2b7fffffffffffffcb284f94417fffffffffffffd121c26497 <|
  consChunk 288 0x8000000349c6c8d3d720e6ca80000003f1be94e1787ab5ac7fffffffffffffe7ef9620f4 <|
  consChunk 288 0x800000005e9313ceb107e36d8000000094a9bf8d248b262180000001757bcaf6e020e3b3 <|
  consChunk 288 0x8000000003e855fa245873eb80000000291f8a2cac080262800000004f6e7e9fc284386d <|
  consChunk 288 0x8000000009a46b318dedabbd800000001024bcd7f7f8c34a80000000160c9ed73b94e581 <|
  consChunk 288 0x8000000002f98c82ca0c692380000000044e8ac22008e12c80000000024797a153eee3a8 <|
  consChunk 288 0x8000000002fb107a3c803e7c80000000001ca2e0bb2b8b598000000002f9d0022ab209ff <|
  consChunk 288 0x80000000018fe9c77c7a1f668000000001e15a4b890ea2698000000000c4bf98f54a5281 <|
  consChunk 288 0x800000000008fe2b7f1e5b3b8000000001314fbeabacd866800000000036ba9eccd24062 <|
  consChunk 288 0x800000000000001635e678f580000000000d223c2671bc178000000000cab3270b24638b <|
  0x80000000000b484c1f2c86e080000000000b5abd55868b7a8000000000000000267cbcd8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3376` pass. -/
theorem node3376_first : firstCheck 3376 node3376 = true := by
  cega

/-- The fields `13` to `24` of the node `3376` pass. -/
theorem node3376_second : fieldsCheck 13 12 3376 node3376 = true := by
  cega

/-- The stored value of the node `3377`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3377 : ℕ :=
  consChunk 288 0x80000000000007f590c9364b80000000000011646b63cddd7fffffffffffeecdad92605d <|
  consChunk 288 0x80000000000004c1353009667ffffffffffffba45077105e7ffffffffffffd1f604496e5 <|
  consChunk 288 0x7ffffffffffffea59c7c9a7180000000000000e3246ff0f07ffffffffffffe28c2d13088 <|
  consChunk 288 0x8000000000000045299554c27ffffffffffffe753b6366298000000000000240dbbd93af <|
  consChunk 288 0x7fffffffffffff5debbd3c947fffffffffffff6c35149d4180000000000000645ca4bf78 <|
  consChunk 288 0x7fffffffffffff680aa42c7a80000000000001244907051d8000000000000001e05fb741 <|
  consChunk 288 0x7fffffffffffffcf6d4a559880000000000000550da86b9d7fffffffffffff9c43de45d4 <|
  consChunk 288 0x7fffffffffffff5495fccfe67fffffffffffffc9519063827fffffffffffffd2c4b2696d <|
  consChunk 288 0x800000034e032dcede17181380000003f6a387c9f95815b77fffffffffffffe999a493bd <|
  consChunk 288 0x800000005f2a70f89d0786bf8000000095f2f0ddda185b578000000178bba84a65911623 <|
  consChunk 288 0x8000000003f2205e18c2cc74800000002984dda80ff9cb45800000004ffcb1ac5a011db4 <|
  consChunk 288 0x8000000009bbf9e35ea3cdb18000000010340db630975f7e80000000163aed0dde6d40d5 <|
  consChunk 288 0x8000000002ffed7959c89e3880000000045a88228204ce2280000000024e0fc8d33a1a7a <|
  consChunk 288 0x8000000002fc705bf5952e4680000000001c0c2377dbf4958000000002fde92b2ad4b971 <|
  consChunk 288 0x8000000001961d2c325eb2f48000000001e321f1c9979f488000000000c61aca41b956b6 <|
  consChunk 288 0x800000000009148867c8b129800000000135e01ea933a96980000000003740ea6fe0b9fe <|
  consChunk 288 0x8000000000000015c218761a80000000000d2b9a651082838000000000c8e86a1cfd0c7c <|
  0x80000000000b4d273a6b8da380000000000b5f6be1f076228000000000000000260b092f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3377` pass. -/
theorem node3377_first : firstCheck 3377 node3377 = true := by
  cega

/-- The fields `13` to `24` of the node `3377` pass. -/
theorem node3377_second : fieldsCheck 13 12 3377 node3377 = true := by
  cega

/-- The stored value of the node `3378`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3378 : ℕ :=
  consChunk 288 0x80000000000007fa64499de4800000000000114e2c58349c7fffffffffffeedc22a1b1fb <|
  consChunk 288 0x80000000000004bf749610fe7ffffffffffffbaaeb76fe4a7ffffffffffffd187d899304 <|
  consChunk 288 0x7ffffffffffffea7db4adeba80000000000000e36c8c5ae57ffffffffffffe216dfe8716 <|
  consChunk 288 0x8000000000000048d893a0b57ffffffffffffe71dd192c96800000000000023c1687c114 <|
  consChunk 288 0x7fffffffffffff62409fd4207fffffffffffff6b9c1cc20a80000000000000664cf8195c <|
  consChunk 288 0x7fffffffffffff67d27206dd800000000000012253c1374080000000000000037735502d <|
  consChunk 288 0x7fffffffffffffd08e43f9148000000000000059d99d4b117fffffffffffff9b47aa6fde <|
  consChunk 288 0x7fffffffffffff57719879bb7fffffffffffffc79340d52a7fffffffffffffd436a61d98 <|
  consChunk 288 0x800000035248528c924dea9380000003fb8be9cda825fe6b7fffffffffffffeb56dc74b1 <|
  consChunk 288 0x800000005fc340de7101e53980000000973f44f7ac2fc04f800000017c01cbe49aaf1b9f <|
  consChunk 288 0x8000000003fc0db674a0807e8000000029eb2f19e3085c6080000000508b420459765a08 <|
  consChunk 288 0x8000000009d3895ffc8e75508000000010434ce6c3534d0a800000001669edcd6bd95edc <|
  consChunk 288 0x8000000003065609f10537af800000000466bcc323d86b79800000000254a0d25396b194 <|
  consChunk 288 0x8000000002fdb89bce8981df80000000001b769fd925af20800000000302332f124bb19c <|
  consChunk 288 0x80000000019c68391c3ecbc08000000001e4e7d94124c7858000000000c761e0f2d4b0e9 <|
  consChunk 288 0x8000000000093287b581a64280000000013a91265b741494800000000037bee60a937398 <|
  consChunk 288 0x800000000000001550e2bf7a80000000000d30bf19b131128000000000c71643eb095089 <|
  0x80000000000b51fecdaa17ef80000000000b64174708593d8000000000000000259a4831

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3378` pass. -/
theorem node3378_first : firstCheck 3378 node3378 = true := by
  cega

/-- The fields `13` to `24` of the node `3378` pass. -/
theorem node3378_second : fieldsCheck 13 12 3378 node3378 = true := by
  cega

/-- The stored value of the node `3379`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3379 : ℕ :=
  consChunk 288 0x80000000000007ff2f668bfe80000000000011383969d82b7fffffffffffeeea7b3ff06b <|
  consChunk 288 0x80000000000004bda2f909107ffffffffffffbb15c4b90937ffffffffffffd1190ce8be4 <|
  consChunk 288 0x7ffffffffffffea9e9870a7580000000000000e3bfb75bfe7ffffffffffffe1a25c04e38 <|
  consChunk 288 0x800000000000004c839b2be97ffffffffffffe6ea299db74800000000000023749843de3 <|
  consChunk 288 0x7fffffffffffff667220763d7fffffffffffff6b065612f680000000000000686111d8b0 <|
  consChunk 288 0x7fffffffffffff67c2def8be80000000000001204a8006078000000000000005107371c5 <|
  consChunk 288 0x7fffffffffffffd1c073c0ad800000000000005e9ae241097fffffffffffff9a4d08b842 <|
  consChunk 288 0x7fffffffffffff5a610a03647fffffffffffffc5ee3cdcbf7fffffffffffffd577f8ccdc <|
  consChunk 288 0x80000003569602682b1eebd98000000400778dbc482e24a97fffffffffffffed25becf77 <|
  consChunk 288 0x80000000605d7f59b4cc617780000000988eba0833633899800000017f4e2403fef2a78f <|
  consChunk 288 0x8000000004061dbae31734bd800000002a527c2dfcaa8e1280000000511a28e429c84b8d <|
  consChunk 288 0x8000000009eb160648fa10258000000010527bd9414f709f800000001699a056dc23801a <|
  consChunk 288 0x80000000030cc602a7a0fa67800000000473289fede9527180000000025b4abbe7e4efc0 <|
  consChunk 288 0x8000000002feea03fe1a681580000000001ae2bc0cfbb088800000000306ae8fa557c441 <|
  consChunk 288 0x8000000001a2ca063ed39c9b8000000001e6abfbe3ba3a158000000000c893d67360ee61 <|
  consChunk 288 0x80000000000957bf3cdad87680000000013f6286b595b20680000000003834997062ca28 <|
  consChunk 288 0x8000000000000014e234a82680000000000d31f6bea2c6b58000000000c53e91852c4330 <|
  0x80000000000b56d2ae7f86f580000000000b68bf5a0557688000000000000000252a7a18

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3379` pass. -/
theorem node3379_first : firstCheck 3379 node3379 = true := by
  cega

/-- The fields `13` to `24` of the node `3379` pass. -/
theorem node3379_second : fieldsCheck 13 12 3379 node3379 = true := by
  cega

/-- The stored value of the node `3380`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3380 : ℕ :=
  consChunk 288 0x8000000000000803f1a7d8a2800000000000112291b548bc7fffffffffffeef8b7eb6dce <|
  consChunk 288 0x80000000000004bbc0a3191d7ffffffffffffbb7a39ce4d67ffffffffffffd0a9b03fc74 <|
  consChunk 288 0x7ffffffffffffeabc812ecc680000000000000e41d6ed4477ffffffffffffe12eb0b88c9 <|
  consChunk 288 0x8000000000000050299dccba7ffffffffffffe6b8c356e68800000000000023275c3eb2e <|
  consChunk 288 0x7fffffffffffff6a7f99fd607fffffffffffff6a73c8ca1b800000000000006a976bb8a2 <|
  consChunk 288 0x7fffffffffffff67db3cf58c800000000000011e2e5775dd8000000000000006ab41d83a <|
  consChunk 288 0x7fffffffffffffd302ce268280000000000000634f573d137fffffffffffff995409c9a4 <|
  consChunk 288 0x7fffffffffffff5d622abeb67fffffffffffffc4633e1cf87fffffffffffffd6892bd49d <|
  consChunk 288 0x800000035aebfbdac46bb43880000004056639b7cea4192b7fffffffffffffef04d2da78 <|
  consChunk 288 0x8000000060f9256f2b507acb8000000099e14af2167b509c8000000182a097af7c292762 <|
  consChunk 288 0x8000000004104ff37cb62b6f800000002abac0edd8dc74898000000051a95ccbb43950c5 <|
  consChunk 288 0x800000000a029b9b432995b78000000010619b2e1b6a0dbb8000000016ca0300ddffc47b <|
  consChunk 288 0x8000000003133d3391ab63ff80000000047fcb796a2eb4658000000002620d5447fc7cbb <|
  consChunk 288 0x80000000030005517c36c83780000000001a50d92aebc88e80000000030b5b934d0018f5 <|
  consChunk 288 0x8000000001a94166b659666b8000000001e86e54be50d7508000000000c9afa582058ed2 <|
  consChunk 288 0x80000000000983bb9bf8b55f80000000014453f16be70044800000000038a21be26b5faa <|
  consChunk 288 0x800000000000001475fdfa7480000000000d2f97179155798000000000c3632ef709f449 <|
  0x80000000000b5ba29ba42d3280000000000b6d63d939a847800000000000000024bb9f06

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3380` pass. -/
theorem node3380_first : firstCheck 3380 node3380 = true := by
  cega

/-- The fields `13` to `24` of the node `3380` pass. -/
theorem node3380_second : fieldsCheck 13 12 3380 node3380 = true := by
  cega

/-- The stored value of the node `3381`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3381 : ℕ :=
  consChunk 288 0x8000000000000808aa329360800000000000110d33e530027fffffffffffef06d9838ddd <|
  consChunk 288 0x80000000000004b9cd91efe97ffffffffffffbbdc26689047ffffffffffffd039d6fc4ae <|
  consChunk 288 0x7ffffffffffffead7811627980000000000000e4851974b67ffffffffffffe0bbf1018ac <|
  consChunk 288 0x8000000000000053c97aceda7ffffffffffffe689a59be19800000000000022d9c1c1dc8 <|
  consChunk 288 0x7fffffffffffff6e6896bbbb7fffffffffffff69e47be919800000000000006cee574533 <|
  consChunk 288 0x7fffffffffffff681ae52232800000000000011c004b2bd8800000000000000846d9ab95 <|
  consChunk 288 0x7fffffffffffffd454376ede8000000000000067f4d87fbb7fffffffffffff985cbea72b <|
  consChunk 288 0x7fffffffffffff6072dd75c27fffffffffffffc2f2df5de67fffffffffffffd76ae315f7 <|
  consChunk 288 0x800000035f49f5b1362d0743800000040a57acc2f746e2627ffffffffffffff0f2a45510 <|
  consChunk 288 0x8000000061962a3e39999809800000009b36f032312870198000000185f90929ba0b1152 <|
  consChunk 288 0x80000000041aa3c920e7d8df800000002b23f8370deaadd9800000005238d275144b3ba0 <|
  consChunk 288 0x800000000a1a1580dd2e9d5d800000001070ab020fef46a28000000016fb1384503c9877 <|
  consChunk 288 0x800000000319bb6decf1efb080000000048ca4e88c37a07d800000000268e841ee67c03f <|
  consChunk 288 0x8000000003010b3f7e349a1e800000000019c154b54f7e5d8000000003103a52158c7431 <|
  consChunk 288 0x8000000001afccf0bd55e1b28000000001ea2edf3408fc9c8000000000cab453d195eed9 <|
  consChunk 288 0x800000000009b600a6571adc800000000149651b9003f6ba80000000003907922e5957bc <|
  consChunk 288 0x80000000000000140c2ef45780000000000d29fe3cd7fd458000000000c185f6e21f5107 <|
  0x80000000000b606e475a39b180000000000b7204767bda6b8000000000000000244db704

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3381` pass. -/
theorem node3381_first : firstCheck 3381 node3381 = true := by
  cega

/-- The fields `13` to `24` of the node `3381` pass. -/
theorem node3381_second : fieldsCheck 13 12 3381 node3381 = true := by
  cega

/-- The stored value of the node `3382`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3382 : ℕ :=
  consChunk 288 0x800000000000080d57f312be80000000000010f81e5dea307fffffffffffef14e11fd350 <|
  consChunk 288 0x80000000000004b7c997e9b27ffffffffffffbc3b9d4380e7ffffffffffffcfc99874191 <|
  consChunk 288 0x7ffffffffffffeaefaca981e80000000000000e4f61150007ffffffffffffe04a31b5c8d <|
  consChunk 288 0x8000000000000057620b86f17ffffffffffffe65cd7f81e08000000000000228bd3f06e4 <|
  consChunk 288 0x7fffffffffffff722cc235ae7fffffffffffff695875bd19800000000000006f640f5ee8 <|
  consChunk 288 0x7fffffffffffff68812dc0b98000000000000119c155ca578000000000000009e27f437b <|
  consChunk 288 0x7fffffffffffffd5b38a12b8800000000000006c8948f6fb7fffffffffffff9767391c51 <|
  consChunk 288 0x7fffffffffffff63910d0a5b7fffffffffffffc19da2457b7fffffffffffffd81ddef01d <|
  consChunk 288 0x8000000363afa5f6ebe27e9e800000040f4ba5e48527d8457ffffffffffffff2edc00520 <|
  consChunk 288 0x800000006234845e7eeb8e4c800000009c8fa14e119a97e28000000189575971900d189f <|
  consChunk 288 0x800000000425189d00075b11800000002b8e1c703c82d1e78000000052c87e34bbf620ef <|
  consChunk 288 0x800000000a317f031d16cefd80000000107fab5a8bc3fc2980000000172ccf6e1e586d9d <|
  consChunk 288 0x800000000320408310e10c5c800000000499b47dbbbc131e80000000026fdb10745687ae <|
  consChunk 288 0x800000000301fc96ff47f1e58000000000193489fd705c768000000003154ac8e89a571a <|
  consChunk 288 0x8000000001b66b0b13717cb18000000001ebed963a9fb22d8000000000cba0ff039e014a <|
  consChunk 288 0x800000000009ee0943317b0980000000014e95c171f8f961800000000039652c1f50d202 <|
  consChunk 288 0x8000000000000013a4b843db80000000000d2191853c92628000000000bfa8c2c80b58ec <|
  0x80000000000b653564e5089780000000000b76a0e49e779b800000000000000023e0c203

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3382` pass. -/
theorem node3382_first : firstCheck 3382 node3382 = true := by
  cega

/-- The fields `13` to `24` of the node `3382` pass. -/
theorem node3382_second : fieldsCheck 13 12 3382 node3382 = true := by
  cega

/-- The stored value of the node `3383`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3383 : ℕ :=
  consChunk 288 0x8000000000000811f9d1a92a80000000000010e34f7481797fffffffffffef22cfdd163f <|
  consChunk 288 0x80000000000004b5b48514227ffffffffffffbc98b1608a87ffffffffffffcf590bfdf1c <|
  consChunk 288 0x7ffffffffffffeb0518a260d80000000000000e56fb0f2ab7ffffffffffffdfd9873e66b <|
  consChunk 288 0x800000000000005af232868c7ffffffffffffe63261314a78000000000000223d9d9ac1f <|
  consChunk 288 0x7fffffffffffff75cbd7a9dd7fffffffffffff68cfbc34e18000000000000071f6cd6b47 <|
  consChunk 288 0x7fffffffffffff690d5dfa0880000000000001177272340c800000000000000b7d7ac327 <|
  consChunk 288 0x7fffffffffffffd71f9e1c5c80000000000000710a9ecf407fffffffffffff96738bf19c <|
  consChunk 288 0x7fffffffffffff66baaa25027fffffffffffffc063f614047fffffffffffffd8a2f4dd28 <|
  consChunk 288 0x80000003681cc9109c09a6f5800000041441eb4e053d3af67ffffffffffffff4f4af55da <|
  consChunk 288 0x8000000062d42b5ef565e8ae800000009deb567bfe64a326800000018cbb6c0b6e440085 <|
  consChunk 288 0x80000000042fade22ca73593800000002bf9285516b481db8000000053585575d6bb41eb <|
  consChunk 288 0x800000000a48d3aaf63bda7980000000108e9c9ad19187fd80000000175f349db7681d26 <|
  consChunk 288 0x800000000326cc435f7f38e48000000004a6f9e43af302e8800000000276e54141c84401 <|
  consChunk 288 0x800000000302da3eb6e1e2da800000000018aad2fbf2c52480000000031a8ceefb21f542 <|
  consChunk 288 0x8000000001bd19fcde6549178000000001edaa73bef4e01e8000000000cc74ea4371c726 <|
  consChunk 288 0x80000000000a2b470a16d20e800000000153e5ab21472ee0800000000039bb21bc16af15 <|
  consChunk 288 0x80000000000000133f8b03b780000000000d16bc3eda00c88000000000bdcd6b6a5b615a <|
  0x80000000000b69f7b385bd1e80000000000b7b38e26cee3780000000000000002374bfdf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3383` pass. -/
theorem node3383_first : firstCheck 3383 node3383 = true := by
  cega

/-- The fields `13` to `24` of the node `3383` pass. -/
theorem node3383_second : fieldsCheck 13 12 3383 node3383 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
