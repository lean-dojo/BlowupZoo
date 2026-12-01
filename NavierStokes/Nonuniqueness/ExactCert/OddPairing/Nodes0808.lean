/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0796
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6464` to `6471` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6464` to `6471`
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

* `node6464` to `node6471`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6464_first`, `_second` to `node6471_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6464`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6464 : ℕ :=
  consChunk 288 0x7ffffffffffffffd536de62d7ffffffffffffffb01df5d658000000000000000ce9e49cc <|
  consChunk 288 0x7ffffffffffffffe8ea6255280000000000000018b4a1e1880000000000000023fbb88a2 <|
  consChunk 288 0x8000000000000000de73335a7fffffffffffffff8bce33e28000000000000000e98433e9 <|
  consChunk 288 0x7fffffffffffffffc8e337b4800000000000000085c1d5277fffffffffffffff6c75fb00 <|
  consChunk 288 0x800000000000000059c4e06e80000000000000003ff931ed7fffffffffffffffae0f9350 <|
  consChunk 288 0x800000000000000019d6ec557fffffffffffffffbdfe36607ffffffffffffffff4ebbb29 <|
  consChunk 288 0x80000000000000000ccda26e7fffffffffffffffcbb4364c80000000000000002f344e69 <|
  consChunk 288 0x8000000000000000271a73bf800000000000000006de10c880000000000000002f18e25c <|
  consChunk 288 0x800000000009556ce86ee38e8000000000007e707e819c6f7ffffffffffffffffea01374 <|
  consChunk 288 0x800000000000d8f3fafbd6d9800000000001c574030a6b9e800000000002662cceb9622c <|
  consChunk 288 0x800000000000130fb2553e318000000000004bd7f24c2405800000000000b6d6fec44091 <|
  consChunk 288 0x800000000000178f865f1e508000000000001e8e549f02b5800000000000422d972f8372 <|
  consChunk 288 0x80000000000005a2606713298000000000000967c46082c7800000000000045d337c3312 <|
  consChunk 288 0x800000000000061ee10874c48000000000000027907bdfb48000000000000aa808fc4b21 <|
  consChunk 288 0x80000000000003a6a8eebda2800000000000030677fd027c80000000000000eedeeac590 <|
  consChunk 288 0x8000000000000011b9566171800000000000031769f37fe98000000000000036b5e0791d <|
  consChunk 288 0x80000000000000000d52db798000000000000000b8cad85d800000000000020d5f37d34c <|
  0x800000000000507f8502160f8000000000000b8fb2eafec68000000000000000284290e5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6464` pass. -/
theorem node6464_first : firstCheck 6464 node6464 = true := by
  cega

/-- The fields `13` to `24` of the node `6464` pass. -/
theorem node6464_second : fieldsCheck 13 12 6464 node6464 = true := by
  cega

/-- The stored value of the node `6465`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6465 : ℕ :=
  consChunk 288 0x7ffffffffffffffd4869a3767ffffffffffffffaed704a838000000000000000d272b2a4 <|
  consChunk 288 0x7ffffffffffffffe88a6aee0800000000000000191afe0628000000000000002490535c3 <|
  consChunk 288 0x8000000000000000e216914d7fffffffffffffff89e4fe5a8000000000000000ed516027 <|
  consChunk 288 0x7fffffffffffffffc7f59482800000000000000087f53c687fffffffffffffff6a08275b <|
  consChunk 288 0x80000000000000005b417417800000000000000040fc73267fffffffffffffffacb4c1b3 <|
  consChunk 288 0x80000000000000001a48dd377fffffffffffffffbceadef77ffffffffffffffff4c58f88 <|
  consChunk 288 0x80000000000000000cfcd9587fffffffffffffffcad48c7d80000000000000002ff2f6a3 <|
  consChunk 288 0x800000000000000027bc6f52800000000000000006f41a3780000000000000002fdc8441 <|
  consChunk 288 0x8000000000097b9f62df37f280000000000080e2b2ebba5b7ffffffffffffffffe9f8962 <|
  consChunk 288 0x800000000000dc85f3145093800000000001ccd5225a4ce6800000000002702f26712c57 <|
  consChunk 288 0x8000000000001361235339558000000000004d1bd31dacc2800000000000b9d9e5cfa2aa <|
  consChunk 288 0x80000000000017f563360f928000000000001f132128b2de800000000000434898c2f011 <|
  consChunk 288 0x80000000000005b9174894e3800000000000099143fc6e518000000000000470b3df5e50 <|
  consChunk 288 0x8000000000000638f6d004ab8000000000000028044e60038000000000000ad67703600a <|
  consChunk 288 0x80000000000003b6c848ba208000000000000312a2d0966080000000000000f358c45fc6 <|
  consChunk 288 0x8000000000000011e5f9321280000000000003248b74d5f38000000000000037684675c8 <|
  consChunk 288 0x80000000000000000d8a97818000000000000000b7d22a4e8000000000000215f1ce5d11 <|
  0x80000000000050d1ccee90f78000000000000ba761b1107f80000000000000002843ecd0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6465` pass. -/
theorem node6465_first : firstCheck 6465 node6465 = true := by
  cega

/-- The fields `13` to `24` of the node `6465` pass. -/
theorem node6465_second : fieldsCheck 13 12 6465 node6465 = true := by
  cega

/-- The stored value of the node `6466`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6466 : ℕ :=
  consChunk 288 0x7ffffffffffffffd3d247d4f7ffffffffffffffad89d1b078000000000000000d66e05de <|
  consChunk 288 0x7ffffffffffffffe827d960f80000000000000019841a8198000000000000002528741a4 <|
  consChunk 288 0x8000000000000000e5d7a0ea7fffffffffffffff87ee7ebd8000000000000000f13dc381 <|
  consChunk 288 0x7fffffffffffffffc6fd37fc80000000000000008a3c63da7fffffffffffffff67830b04 <|
  consChunk 288 0x80000000000000005ccc08aa80000000000000004202fef87fffffffffffffffab4b1008 <|
  consChunk 288 0x80000000000000001ac2d6977fffffffffffffffbbcef4bb7ffffffffffffffff4a2c3bd <|
  consChunk 288 0x80000000000000000d294ca97fffffffffffffffc9ebd245800000000000000030b3fc4d <|
  consChunk 288 0x800000000000000028623aac80000000000000000706f906800000000000000030a6104f <|
  consChunk 288 0x800000000009a2b51cc0d5e98000000000008370728d89e97ffffffffffffffffea1dd2d <|
  consChunk 288 0x800000000000e03ad36b9061800000000001d47334fc4bd58000000000027a8201a11df5 <|
  consChunk 288 0x80000000000013b5a8cdf7378000000000004e6f353ac096800000000000bcfac6d1667e <|
  consChunk 288 0x8000000000001860c09ff4c18000000000001f9f8bbdee1f80000000000044712849b320 <|
  consChunk 288 0x80000000000005d00feb2ae380000000000009bd8ecbc8ec8000000000000485912044bd <|
  consChunk 288 0x80000000000006543f2a7c9c80000000000000285db3efd18000000000000b078a2c3603 <|
  consChunk 288 0x80000000000003c7ed7eec2e800000000000031eefb1e5c380000000000000f85628f3f7 <|
  consChunk 288 0x800000000000001202b23f4580000000000003324273a362800000000000003800b4dad7 <|
  consChunk 288 0x80000000000000000dc32a738000000000000000b44e8e62800000000000021ecae02b22 <|
  0x800000000000512433d222e28000000000000bbf309749368000000000000000284566dc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6466` pass. -/
theorem node6466_first : firstCheck 6466 node6466 = true := by
  cega

/-- The fields `13` to `24` of the node `6466` pass. -/
theorem node6466_second : fieldsCheck 13 12 6466 node6466 = true := by
  cega

/-- The stored value of the node `6467`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6467 : ℕ :=
  consChunk 288 0x7ffffffffffffffd31ab8bdf7ffffffffffffffac372b3b78000000000000000da837847 <|
  consChunk 288 0x7ffffffffffffffe7c355b3480000000000000019ef4623e80000000000000025c35d8a8 <|
  consChunk 288 0x8000000000000000e9ad91757fffffffffffffff85edfa748000000000000000f53ffd0c <|
  consChunk 288 0x7fffffffffffffffc5fe191480000000000000008c90ffd97fffffffffffffff64ee72f0 <|
  consChunk 288 0x80000000000000005e6005078000000000000000430d17dc7fffffffffffffffa9d7e625 <|
  consChunk 288 0x80000000000000001b4156007fffffffffffffffbaacf90a7ffffffffffffffff481322c <|
  consChunk 288 0x80000000000000000d54e2187fffffffffffffffc8fd2f1c80000000000000003177950c <|
  consChunk 288 0x8000000000000000290b09e680000000000000000718959d80000000000000003173d632 <|
  consChunk 288 0x800000000009ca80ac5029fc800000000000860f28d4a1c27ffffffffffffffffea57fe3 <|
  consChunk 288 0x800000000000e4071d4b6ed5800000000001dc3c6801005e800000000002850e4f324932 <|
  consChunk 288 0x800000000000140c4130dc258000000000004fcc6153b0a1800000000000c02fa55aecf3 <|
  consChunk 288 0x80000000000018cf7d652f248000000000002030929fe49480000000000045a242b8266b <|
  consChunk 288 0x80000000000005e75447441880000000000009eb7df40cba800000000000049b38ba9751 <|
  consChunk 288 0x80000000000006704b0195418000000000000028ac48e66e8000000000000b3a3738c03b <|
  consChunk 288 0x80000000000003d9ada92bef800000000000032b64a16f7180000000000000fd9bd1fe04 <|
  consChunk 288 0x800000000000001218dc0732800000000000034059c4df7080000000000000388f221a4f <|
  consChunk 288 0x80000000000000000dfc97608000000000000000afe390f98000000000000227d5d29dfd <|
  0x8000000000005176b0da43548000000000000bd71d61d2ad8000000000000000284706e4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6467` pass. -/
theorem node6467_first : firstCheck 6467 node6467 = true := by
  cega

/-- The fields `13` to `24` of the node `6467` pass. -/
theorem node6467_second : fieldsCheck 13 12 6467 node6467 = true := by
  cega

/-- The stored value of the node `6468`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6468 : ℕ :=
  consChunk 288 0x7ffffffffffffffd260ead137ffffffffffffffaae00d2938000000000000000dea3a2b9 <|
  consChunk 288 0x7ffffffffffffffe75dab4a98000000000000001a5baa6be80000000000000026602a336 <|
  consChunk 288 0x8000000000000000ed8db9b87fffffffffffffff83e768328000000000000000f94cb44c <|
  consChunk 288 0x7fffffffffffffffc4fd00a080000000000000008eeb72cf7fffffffffffffff6253cdad <|
  consChunk 288 0x80000000000000005ff7d9b68000000000000000441b0d057fffffffffffffffa861cd1a <|
  consChunk 288 0x80000000000000001bc01e247fffffffffffffffb987f3967ffffffffffffffff45e4408 <|
  consChunk 288 0x80000000000000000d81e3e77fffffffffffffffc80c72e88000000000000000323e0140 <|
  consChunk 288 0x800000000000000029b5e7138000000000000000072b3d3b80000000000000003243cabf <|
  consChunk 288 0x800000000009f2ca463d756780000000000088b2783777917ffffffffffffffffea88f19 <|
  consChunk 288 0x800000000000e7dcbe149e43800000000001e41ae94580108000000000028fb7d843a228 <|
  consChunk 288 0x8000000000001463b230f29c800000000000512c5415abe0800000000000c36c48a6a308 <|
  consChunk 288 0x800000000000193efc76f34780000000000020c28473089a80000000000046d5c3ab8441 <|
  consChunk 288 0x80000000000005fef04b7bc98000000000000a19a6377a5f80000000000004b0f6d1cb0b <|
  consChunk 288 0x800000000000068c9235339f8000000000000029026c63c48000000000000b6d36572cd8 <|
  consChunk 288 0x80000000000003eb85957c04800000000000033808ce21838000000000000102dfcb68aa <|
  consChunk 288 0x800000000000001233554624800000000000034e903719e8800000000000003926664b18 <|
  consChunk 288 0x80000000000000000e36e16a8000000000000000ac3e47998000000000000230f98a8f55 <|
  0x80000000000051c94ac31f0a8000000000000bef29f7176080000000000000002848c679

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6468` pass. -/
theorem node6468_first : firstCheck 6468 node6468 = true := by
  cega

/-- The fields `13` to `24` of the node `6468` pass. -/
theorem node6468_second : fieldsCheck 13 12 6468 node6468 = true := by
  cega

/-- The stored value of the node `6469`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6469 : ℕ :=
  consChunk 288 0x7ffffffffffffffd1a5cf4ce7ffffffffffffffa98566c2a8000000000000000e2bfe775 <|
  consChunk 288 0x7ffffffffffffffe6f79bb8a8000000000000001ac87b30080000000000000026fdffc69 <|
  consChunk 288 0x8000000000000000f16df2b67fffffffffffffff81de8e128000000000000000fd591a14 <|
  consChunk 288 0x7fffffffffffffffc3fe7cb3800000000000000091447a9f7fffffffffffffff5fbc187c <|
  consChunk 288 0x8000000000000000618e3a318000000000000000452d2bef7fffffffffffffffa6ef004a <|
  consChunk 288 0x80000000000000001c3b23ab7fffffffffffffffb862c6fe7ffffffffffffffff43780f1 <|
  consChunk 288 0x80000000000000000db2821b7fffffffffffffffc71d3f93800000000000000033078003 <|
  consChunk 288 0x80000000000000002a61e96f80000000000000000741223280000000000000003313fb99 <|
  consChunk 288 0x80000000000a1b5c24d119998000000000008b4eddc38a1e7ffffffffffffffffea93db4 <|
  consChunk 288 0x800000000000ebae1a5bbca5800000000001ebf9a782dc7f8000000000029a63646bcadd <|
  consChunk 288 0x80000000000014bacd173e618000000000005288403fb435800000000000c6a4e0e2cad8 <|
  consChunk 288 0x80000000000019acb4e242ec8000000000002151caf66a168000000000004805b831581f <|
  consChunk 288 0x8000000000000616ef6df2d38000000000000a46a59fe34a80000000000004c61c968146 <|
  consChunk 288 0x80000000000006a890cdabea8000000000000029712da5358000000000000b9f498dc1f0 <|
  consChunk 288 0x80000000000003fcf5d84cf18000000000000344e30b320d8000000000000107d912e2c2 <|
  consChunk 288 0x80000000000000125c146353800000000000035ca67602248000000000000039d8170f35 <|
  consChunk 288 0x80000000000000000e720bc18000000000000000aaacdb32800000000000023a1dbec646 <|
  0x800000000000521c1138d9778000000000000c075b9f64a58000000000000000284a9433

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6469` pass. -/
theorem node6469_first : firstCheck 6469 node6469 = true := by
  cega

/-- The fields `13` to `24` of the node `6469` pass. -/
theorem node6469_second : fieldsCheck 13 12 6469 node6469 = true := by
  cega

/-- The stored value of the node `6470`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6470 : ℕ :=
  consChunk 288 0x7ffffffffffffffd0ea13aab7ffffffffffffffa827e25b58000000000000000e6cdb918 <|
  consChunk 288 0x7ffffffffffffffe691b2f668000000000000001b3524c69800000000000000279c40ee3 <|
  consChunk 288 0x8000000000000000f546df627fffffffffffffff7fd626c08000000000000001015d5587 <|
  consChunk 288 0x7fffffffffffffffc305dc8e80000000000000009396d0db7fffffffffffffff5d2ddcce <|
  consChunk 288 0x8000000000000000631f4c8080000000000000004643b2187fffffffffffffffa58409bb <|
  consChunk 288 0x80000000000000001caf72d67fffffffffffffffb73f8ae17ffffffffffffffff40b1a19 <|
  consChunk 288 0x80000000000000000de857757fffffffffffffffc632394f800000000000000033d4434c <|
  consChunk 288 0x80000000000000002b0e6a8f8000000000000000075be00e800000000000000033e2ff3d <|
  consChunk 288 0x80000000000a440ec9dfd6478000000000008ddc471450677ffffffffffffffffea639ab <|
  consChunk 288 0x800000000000ef711a3eb4d4800000000001f3c90d92c867800000000002a4fcd6afe8d6 <|
  consChunk 288 0x8000000000001510b2cdeb8580000000000053db14c0eb2a800000000000c9d0ad21c704 <|
  consChunk 288 0x8000000000001a16c3ab76a880000000000021dbb94f86f5800000000000492db46cd8a1 <|
  consChunk 288 0x800000000000062f5a5808c88000000000000a717342d34c80000000000004da27bad37d <|
  consChunk 288 0x80000000000006c3e47c713e800000000000002a04d256d28000000000000bcf844015c0 <|
  consChunk 288 0x800000000000040d9f7d13058000000000000351f8605d1e800000000000010c50608fce <|
  consChunk 288 0x80000000000000129a2f2122800000000000036a6d22b982800000000000003ab0e27dc8 <|
  consChunk 288 0x80000000000000000eae19a38000000000000000abfbdec480000000000002433057aaa5 <|
  0x800000000000526f3d383c3c8000000000000c1fc449b1ba8000000000000000284c350e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6470` pass. -/
theorem node6470_first : firstCheck 6470 node6470 = true := by
  cega

/-- The fields `13` to `24` of the node `6470` pass. -/
theorem node6470_second : fieldsCheck 13 12 6470 node6470 = true := by
  cega

/-- The stored value of the node `6471`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6471 : ℕ :=
  consChunk 288 0x7ffffffffffffffd02df88097ffffffffffffffa6c7bb2ff8000000000000000eac90a28 <|
  consChunk 288 0x7ffffffffffffffe62c26b478000000000000001ba16e7d2800000000000000283ab27e5 <|
  consChunk 288 0x8000000000000000f915a0ad7fffffffffffffff7dcf3df3800000000000000105565431 <|
  consChunk 288 0x7fffffffffffffffc2146e9c800000000000000095e061f67fffffffffffffff5aabafa7 <|
  consChunk 288 0x800000000000000064a98c2a8000000000000000475ec20a7fffffffffffffffa422b815 <|
  consChunk 288 0x80000000000000001d1bdb3d7fffffffffffffffb61f0fe07ffffffffffffffff3d85257 <|
  consChunk 288 0x80000000000000000e240d567fffffffffffffffc54c6b57800000000000000034a466c9 <|
  consChunk 288 0x80000000000000002bbb2dd88000000000000000077c1eef800000000000000034b048c3 <|
  consChunk 288 0x80000000000a6cd267cc56a380000000000090580849bb747ffffffffffffffffe9ef850 <|
  consChunk 288 0x800000000000f32188d651f1800000000001fb82ac394e38800000000002af7be934edbe <|
  consChunk 288 0x8000000000001565086220388000000000005522ae9939f7800000000000ccec0a105653 <|
  consChunk 288 0x8000000000001a7c5e0b3f57800000000000225f2e75bbd48000000000004a4bde79eebe <|
  consChunk 288 0x8000000000000648353848248000000000000a999e7b83e080000000000004ece1b22f15 <|
  consChunk 288 0x80000000000006de63cf5683800000000000002ac27e8dc98000000000000bfd834c7190 <|
  consChunk 288 0x800000000000041d5aad18d4800000000000035f4b11bb9380000000000001102ddf1dbd <|
  consChunk 288 0x8000000000000012f096353f8000000000000377d006cf48800000000000003bb60703b9 <|
  consChunk 288 0x80000000000000000eeb0e5d8000000000000000b081021e800000000000024c29bc71dc <|
  0x80000000000052c2cd9f5cbd8000000000000c38655c39118000000000000000284da65f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6471` pass. -/
theorem node6471_first : firstCheck 6471 node6471 = true := by
  cega

/-- The fields `13` to `24` of the node `6471` pass. -/
theorem node6471_second : fieldsCheck 13 12 6471 node6471 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
