/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0436
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3584` to `3591` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3584` to `3591`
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

* `node3584` to `node3591`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3584_first`, `_second` to `node3591_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3584`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3584 : ℕ :=
  consChunk 288 0x80000000000005b9a42de54580000000000006c9cdf9058e7ffffffffffff921f0f63638 <|
  consChunk 288 0x800000000000024e0e84feac7ffffffffffffd02746efbde7ffffffffffffbe29f31196e <|
  consChunk 288 0x7ffffffffffffe6f0c28bdad800000000000009dfed08a8d7ffffffffffffe35d710b3a3 <|
  consChunk 288 0x8000000000000070b55a75337fffffffffffff21ba98b1b0800000000000013cbf81584f <|
  consChunk 288 0x7fffffffffffff775ecda5907fffffffffffff7f1aa47430800000000000009761bf42c8 <|
  consChunk 288 0x7fffffffffffffc69fa86b27800000000000007f63a25e6b800000000000001a1ed7f0b7 <|
  consChunk 288 0x7ffffffffffffff631fea631800000000000005f625b64857fffffffffffffb3d23e1bf2 <|
  consChunk 288 0x7fffffffffffffbae46503417ffffffffffffff4c10d33ec7fffffffffffff9ee60e25f9 <|
  consChunk 288 0x800000064774a3c6028996b9800000067e781f5f93755239800000000000000f93a207e7 <|
  consChunk 288 0x800000012823abd5f682383b80000002365379aa4cc4ab2b8000000461d099a439720731 <|
  consChunk 288 0x800000000c23f32cea030515800000006aa8a94eeffd3b8a80000000af96eee8a4704d17 <|
  consChunk 288 0x8000000018c29f77b2c4d86680000000329b98c5fad5df188000000051500c25fbec6e66 <|
  consChunk 288 0x8000000009087ee54cc58839800000000ba4636b6e1039818000000006bdf91ed3965a41 <|
  consChunk 288 0x800000000834c48fdf29c0db80000000009c9c41ced3084b8000000009d96271d692ddc1 <|
  consChunk 288 0x80000000047dbc53618638848000000002c24584797e6e178000000001c12af3ba86c603 <|
  consChunk 288 0x8000000000194ec85834ed098000000004bbf9c20dc3709d800000000032d2cff9e2090b <|
  consChunk 288 0x800000000000000076bf0a898000000000349123123118f580000000029d842e3cd7e799 <|
  0x80000000000c9728872b9c2b80000000000c990a96e7c9f48000000000000000042eca1a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3584` pass. -/
theorem node3584_first : firstCheck 3584 node3584 = true := by
  cega

/-- The fields `13` to `24` of the node `3584` pass. -/
theorem node3584_second : fieldsCheck 13 12 3584 node3584 = true := by
  cega

/-- The stored value of the node `3585`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3585 : ℕ :=
  consChunk 288 0x80000000000005af41f46ae980000000000006bb7db1df197ffffffffffff93142647bdf <|
  consChunk 288 0x800000000000024ad562a2b77ffffffffffffd062148057e7ffffffffffffbe897d67b61 <|
  consChunk 288 0x7ffffffffffffe722b40296b800000000000009cc2c1b3e57ffffffffffffe391334b2f6 <|
  consChunk 288 0x800000000000007077d9fe687fffffffffffff22b0ff22f3800000000000013ac189e385 <|
  consChunk 288 0x7fffffffffffff782e76e9167fffffffffffff7fefd242d68000000000000096ca93ec6b <|
  consChunk 288 0x7fffffffffffffc772ecb8d7800000000000007e88b43302800000000000001a5c854586 <|
  consChunk 288 0x7ffffffffffffff679d82843800000000000005e79e9d1e77fffffffffffffb44df4ea09 <|
  consChunk 288 0x7fffffffffffffbaffbf8e977ffffffffffffff53f254ab97fffffffffffff9f7ee43843 <|
  consChunk 288 0x800000064840bc7229c9cf61800000067e658577805025a0800000000000000f3902b0d5 <|
  consChunk 288 0x8000000129662d6f9ec70ce280000002384667502586d5448000000463d48744e404f7a6 <|
  consChunk 288 0x800000000c23ffe2ed2f0774800000006ab5ed204bd8fa7180000000b01c6ca91d60ad68 <|
  consChunk 288 0x8000000018e9a102b7b1e4468000000032c20a32287ff5368000000051512ba288da73d7 <|
  consChunk 288 0x80000000090d0440132997e1800000000bb4df2efc41fdba8000000006cb304d3f656717 <|
  consChunk 288 0x80000000083717ca6a27b5bc80000000009f07e516fbcd218000000009dc072db244c20b <|
  consChunk 288 0x80000000047be41a73e599df8000000002c4c94cd03888b98000000001bb7515b108d5b0 <|
  consChunk 288 0x8000000000183a366eba53ee8000000004c19f4c43384bb9800000000032b7ec5ba59947 <|
  consChunk 288 0x800000000000000074c9db8b800000000032fdf7462bef148000000002a2412c01c11dfc <|
  0x80000000000c94fb5ae7b4b980000000000c96d62a22d9b78000000000000000042243f1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3585` pass. -/
theorem node3585_first : firstCheck 3585 node3585 = true := by
  cega

/-- The fields `13` to `24` of the node `3585` pass. -/
theorem node3585_second : fieldsCheck 13 12 3585 node3585 = true := by
  cega

/-- The stored value of the node `3586`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3586 : ℕ :=
  consChunk 288 0x80000000000005a4d3e5b67f80000000000006ad2773da557ffffffffffff9409796f62d <|
  consChunk 288 0x800000000000024798419f8d7ffffffffffffd09d938f4c27ffffffffffffbee9ec921c7 <|
  consChunk 288 0x7ffffffffffffe754cb167e7800000000000009b870dc1147ffffffffffffe3c4f0f57ad <|
  consChunk 288 0x80000000000000703705ccbe7fffffffffffff23adff6f3b8000000000000138bc4c0c1a <|
  consChunk 288 0x7fffffffffffff78fb688a867fffffffffffff80c7062e31800000000000009632c84e80 <|
  consChunk 288 0x7fffffffffffffc8449b1ec3800000000000007daf702f12800000000000001a96ecb0f8 <|
  consChunk 288 0x7ffffffffffffff6bdf01472800000000000005d8e7c819c7fffffffffffffb4c8c15d08 <|
  consChunk 288 0x7fffffffffffffbb1e0c6a8f7ffffffffffffff5ba5231d17fffffffffffffa01d27bbbd <|
  consChunk 288 0x800000064904039bdebdeb39800000067e4af8decb7b5cc3800000000000000edd153cf1 <|
  consChunk 288 0x800000012aa8d554e3e5d060800000023a36b3ad4d6dd1e88000000465d14aaaf88499d7 <|
  consChunk 288 0x800000000c240466b662036b800000006ac35cdb8c915b3f80000000b0a2c910f1b875b0 <|
  consChunk 288 0x800000001910780f2b0102a88000000032e74c130a62e863800000005151261ca0c7198e <|
  consChunk 288 0x800000000911697c8b7df32d800000000bc5c66f8f5be7cc8000000006d88182987bb6c3 <|
  consChunk 288 0x8000000008397d848c9d859e8000000000a1737a9e6d55ad8000000009df0de5e38b811e <|
  consChunk 288 0x800000000479a7a6e30971c78000000002c75e20830d1e498000000001b5bb3e1c57d27e <|
  consChunk 288 0x80000000001739715d62bc3f8000000004c705e26ea3bcd7800000000032a1694e759a4e <|
  consChunk 288 0x800000000000000072deda2780000000003161c3f58c70fa8000000002a716f30fe4aaad <|
  0x80000000000c92c5cc82d2ef80000000000c94996b002c5080000000000000000415d427

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3586` pass. -/
theorem node3586_first : firstCheck 3586 node3586 = true := by
  cega

/-- The fields `13` to `24` of the node `3586` pass. -/
theorem node3586_second : fieldsCheck 13 12 3586 node3586 = true := by
  cega

/-- The stored value of the node `3587`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3587 : ℕ :=
  consChunk 288 0x800000000000059a5a0c8306800000000000069ecb3f57de7ffffffffffff94ff08852ca <|
  consChunk 288 0x8000000000000244570282cc7ffffffffffffd0d9c4d95b87ffffffffffffbf4b3ffb0ca <|
  consChunk 288 0x7ffffffffffffe7870639861800000000000009a4bb291f17ffffffffffffe3f8ab00a88 <|
  consChunk 288 0x800000000000006ff2c8c79f7fffffffffffff24b1a0ac4e8000000000000136afe704d1 <|
  consChunk 288 0x7fffffffffffff79c5c5b0597fffffffffffff81a03b037380000000000000959a29c5fa <|
  consChunk 288 0x7fffffffffffffc914905f59800000000000007cd7d81fda800000000000001ace111045 <|
  consChunk 288 0x7ffffffffffffff6fe5841df800000000000005ca050b2dd7fffffffffffffb542a85c31 <|
  consChunk 288 0x7fffffffffffffbb3f7d18647ffffffffffffff6327ab3497fffffffffffffa0c0c5b3de <|
  consChunk 288 0x8000000649bed98bcbacf911800000067e28dc864be32ec8800000000000000e80101d66 <|
  consChunk 288 0x800000012bebb91cb2353d67800000023c247f53b67649be8000000467c72684fbdc3743 <|
  consChunk 288 0x800000000c240342bf963c4d800000006ad10be0477283dd80000000b12a18d0b6d666ae <|
  consChunk 288 0x80000000193723d40cbe9d9d80000000330b6368db7a7da48000000051500d18cf519873 <|
  consChunk 288 0x800000000915ae3ff8431e42800000000bd71abbc0a692868000000006e5ecb5bfd6057e <|
  consChunk 288 0x80000000083bf902fab5331c8000000000a3de1809a3ffe38000000009e27a016634289b <|
  consChunk 288 0x80000000047709fbf73f840d8000000002ca04391824d7868000000001b00098f34ed558 <|
  consChunk 288 0x8000000000164c8d23eed6c38000000004cc2ae6b704e1e38000000000328eaee67febaa <|
  consChunk 288 0x800000000000000070fdd79080000000002fbdf207b855ad8000000002ac03e2fb274a94 <|
  0x80000000000c908835d95d9580000000000c9254b33d6cf0800000000000000004097a9d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3587` pass. -/
theorem node3587_first : firstCheck 3587 node3587 = true := by
  cega

/-- The fields `13` to `24` of the node `3587` pass. -/
theorem node3587_second : fieldsCheck 13 12 3587 node3587 = true := by
  cega

/-- The stored value of the node `3588`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3588 : ℕ :=
  consChunk 288 0x800000000000058fd4c191c180000000000006906966f1ba7ffffffffffff95f4ce50bd4 <|
  consChunk 288 0x800000000000024111bc23147ffffffffffffd116a55ab797ffffffffffffbfad72d7c55 <|
  consChunk 288 0x7ffffffffffffe7b96158a89800000000000009910bdc76d7ffffffffffffe42c5f8ddb7 <|
  consChunk 288 0x800000000000006fab1f877f7fffffffffffff25bbcd555880000000000001349c9d4014 <|
  consChunk 288 0x7fffffffffffff7a8d9eb3eb7fffffffffffff827b68521b8000000000000095009d3415 <|
  consChunk 288 0x7fffffffffffffc9e29e8938800000000000007c01f9d8f8800000000000001b01f0b640 <|
  consChunk 288 0x7ffffffffffffff73b27e969800000000000005bafb110767fffffffffffffb5bbab16e3 <|
  consChunk 288 0x7fffffffffffffbb6439859e7ffffffffffffff6a78cd6e27fffffffffffffa1699e6b86 <|
  consChunk 288 0x800000064a71917a616bf16e800000067dff85bab349945b800000000000000e2224c362 <|
  consChunk 288 0x800000012d2eeba5a7d02205800000023e0fe633dd9478fe8000000469b65453c39bfc49 <|
  consChunk 288 0x800000000c23fed26f88fa11800000006adf0bfc0c62102080000000b1b26e9619078d31 <|
  consChunk 288 0x80000000195da3032b22a8eb80000000332e547b0e3f012680000000514df0d7bbd00a0f <|
  consChunk 288 0x800000000919d236b029caea800000000be8dd49ad04f9a18000000006f371afa5fa14b0 <|
  consChunk 288 0x80000000083e8d6ddea5dbc38000000000a646cc48f5bdc38000000009e64ea1be4a9919 <|
  consChunk 288 0x8000000004740e3268b593de8000000002ccbbd0c10427c88000000001aa482a1f36dae9 <|
  consChunk 288 0x800000000015738d045a3f788000000004d10bc5dbd6f7148000000000327f2d25323cd2 <|
  consChunk 288 0x80000000000000006f26a5c980000000002e13f2e773f94c8000000002b10638650a7a79 <|
  0x80000000000c8e42ea2206c880000000000c900855f2d6bb800000000000000003fd3734

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3588` pass. -/
theorem node3588_first : firstCheck 3588 node3588 = true := by
  cega

/-- The fields `13` to `24` of the node `3588` pass. -/
theorem node3588_second : fieldsCheck 13 12 3588 node3588 = true := by
  cega

/-- The stored value of the node `3589`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3589 : ℕ :=
  consChunk 288 0x800000000000058544a1241a800000000000068202849f807ffffffffffff96eac15ce2b <|
  consChunk 288 0x800000000000023dc8b3dd857ffffffffffffd1542ed54397ffffffffffffc0107cbc4d0 <|
  consChunk 288 0x7ffffffffffffe7ebd63f08a8000000000000097d64a63927ffffffffffffe4600a5477c <|
  consChunk 288 0x800000000000006f6015aa547fffffffffffff26cc579123800000000000013282cf02f9 <|
  consChunk 288 0x7fffffffffffff7b52f429d67fffffffffffff83588294568000000000000094661b6b4e <|
  consChunk 288 0x7fffffffffffffcaae8f2dc7800000000000007b2ded56a7800000000000001b3286947e <|
  consChunk 288 0x7ffffffffffffff7747a9391800000000000005abcf36e0e7fffffffffffffb633c73a5d <|
  consChunk 288 0x7fffffffffffffbb8c60c7c77ffffffffffffff7197cd5387fffffffffffffa21786e5ee <|
  consChunk 288 0x800000064b1c5fa0614f019f800000067dcf2a8656092245800000000000000dc3805c1b <|
  consChunk 288 0x800000012e72779cac0144f5800000023ff8f714170b9507800000046b9ef645c5e85f2a <|
  consChunk 288 0x800000000c23f8eb7e0a6646800000006aed6aa35d9a0d0c80000000b23bd71978621947 <|
  consChunk 288 0x800000001983f2d88a00b30480000000335021294630dee280000000514addf87ad63802 <|
  consChunk 288 0x80000000091dd5189af32129800000000bfb0e6fadb79e928000000007010fbfeb84b9c7 <|
  consChunk 288 0x8000000008413d9fee06a85a8000000000a8aca8bb7d2fcc8000000009ea8e408acf1e76 <|
  consChunk 288 0x800000000470b742e17f35a68000000002cf85243b8b71be8000000001a494aadd68b7c0 <|
  consChunk 288 0x800000000014ae674f4d433e8000000004d5a5db2860f1c2800000000032725f3c5f190c <|
  consChunk 288 0x80000000000000006d59179f80000000002c6542b919709f8000000002b61c0294017953 <|
  0x80000000000c8bf620a723f080000000000c8db48a4c882c800000000000000003f109cc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3589` pass. -/
theorem node3589_first : firstCheck 3589 node3589 = true := by
  cega

/-- The fields `13` to `24` of the node `3589` pass. -/
theorem node3589_second : fieldsCheck 13 12 3589 node3589 = true := by
  cega

/-- The stored value of the node `3590`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3590 : ℕ :=
  consChunk 288 0x800000000000057aaa71e52e8000000000000673975f7a627ffffffffffff97e0d5881ad <|
  consChunk 288 0x800000000000023a7c4bdcf37ffffffffffffd1925907a7b7ffffffffffffc07452f758f <|
  consChunk 288 0x7ffffffffffffe81e5d7110280000000000000969c7b7c977ffffffffffffe493a594352 <|
  consChunk 288 0x800000000000006f11c023e27fffffffffffff27e3026935800000000000013062eea070 <|
  consChunk 288 0x7fffffffffffff7c15bd826e7fffffffffffff84377c01d08000000000000093caa98002 <|
  consChunk 288 0x7fffffffffffffcb7827d683800000000000007a5bd0635c800000000000001b5fcc5218 <|
  consChunk 288 0x7ffffffffffffff7aa6e5b4e8000000000000059c87406ca7fffffffffffffb6aaf7f502 <|
  consChunk 288 0x7fffffffffffffbbb80b3ed27ffffffffffffff7884340087fffffffffffffa2ca4c43f3 <|
  consChunk 288 0x800000064bbf4e0540686069800000067d97d6df3226f8c4800000000000000d644d3371 <|
  consChunk 288 0x800000012fb65bbdfcbbea0c8000000241dfaddaafc21c02800000046d810e212a9d37a5 <|
  consChunk 288 0x800000000c23f2a43f9cd02b800000006afc2f1922d87a8d80000000b2c6566ddc59edb6 <|
  consChunk 288 0x8000000019aa0e777100211c800000003370c7cc1c20131b800000005146dbebc734c372 <|
  consChunk 288 0x800000000921b6ac09ea938b800000000c0dad46a9872eac80000000070ec58812068e2f <|
  consChunk 288 0x8000000008440c046b24c7af8000000000ab0ec97f1b06cb8000000009ef3a6c6c769359 <|
  consChunk 288 0x80000000046d07e2f5c5b96f8000000002d26073e88d75d180000000019ee875242e78ba <|
  consChunk 288 0x800000000013fd06d36de6cd8000000004d9f65f139a080780000000003267cd40fb94a9 <|
  consChunk 288 0x80000000000000006b9500a880000000002ab36863642e3f8000000002bb431c4dd70322 <|
  0x80000000000c89a1e7a6f54380000000000c8b595e6ac7eb800000000000000003e4f246

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3590` pass. -/
theorem node3590_first : firstCheck 3590 node3590 = true := by
  cega

/-- The fields `13` to `24` of the node `3590` pass. -/
theorem node3590_second : fieldsCheck 13 12 3590 node3590 = true := by
  cega

/-- The stored value of the node `3591`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3591 : ℕ :=
  consChunk 288 0x80000000000005700702bbb5800000000000066528c7d9e97ffffffffffff98d6fe27e70 <|
  consChunk 288 0x80000000000002372ceb49167ffffffffffffd1d11b515b17ffffffffffffc0d8ea6a6ac <|
  consChunk 288 0x7ffffffffffffe850ef4fc01800000000000009563752b717ffffffffffffe4c72b58ba1 <|
  consChunk 288 0x800000000000006ec035c7d57fffffffffffff28ff8defe6800000000000012e3d70ec5e <|
  consChunk 288 0x7fffffffffffff7cd5f1cc107fffffffffffff851845df9e80000000000000932e4eacc9 <|
  consChunk 288 0x7fffffffffffffcc3f2fc06e80000000000000798bc0b4ee800000000000001b89bcd96e <|
  consChunk 288 0x7ffffffffffffff7dd21e3048000000000000058d28f40b07fffffffffffffb721378eba <|
  consChunk 288 0x7fffffffffffffbbe74da31d7ffffffffffffff7f3dac5a57fffffffffffffa381b86553 <|
  consChunk 288 0x800000064c5a3a94312cc132800000067d596b13886f4764800000000000000d04b469f5 <|
  consChunk 288 0x8000000130fa89abc6d339068000000243c3f1f8e585c5e0800000046f5c7b4dbba32580 <|
  consChunk 288 0x800000000c23ec43c0c8475c800000006b0b59eeae32db4680000000b351e72f296a3674 <|
  consChunk 288 0x8000000019cfeebb0ac73ad180000000339042e7586133ba800000005141ec9127804b19 <|
  consChunk 288 0x80000000092576c648d19d5c800000000c20b78b639914d580000000071c90e98dd8f7a6 <|
  consChunk 288 0x800000000846fa8b7d39dc9d8000000000ad6c5b0ded9ac68000000009f453b457a89b47 <|
  consChunk 288 0x800000000469027bef5426358000000002d54e03d4e89c8180000000019945812b6d41d9 <|
  consChunk 288 0x8000000000135f49def679078000000004ddfa65257e59458000000000325f0c27dc0855 <|
  consChunk 288 0x800000000000000069da3539800000000028fff30027c2c68000000002c07929c3ccc018 <|
  0x80000000000c874622de3c4780000000000c88f6b5ec9bd7800000000000000003d8f083

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3591` pass. -/
theorem node3591_first : firstCheck 3591 node3591 = true := by
  cega

/-- The fields `13` to `24` of the node `3591` pass. -/
theorem node3591_second : fieldsCheck 13 12 3591 node3591 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
