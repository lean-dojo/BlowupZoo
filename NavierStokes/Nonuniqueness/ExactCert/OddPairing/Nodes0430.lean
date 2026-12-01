/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0418
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3440` to `3447` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3440` to `3447`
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

* `node3440` to `node3447`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3440_first`, `_second` to `node3447_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3440`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3440 : ℕ :=
  consChunk 288 0x80000000000008bb150607598000000000000d94d76468ac7ffffffffffff1c6a750a21f <|
  consChunk 288 0x80000000000004084be72e5c7ffffffffffffc5988c264b47ffffffffffffb7ffc54450f <|
  consChunk 288 0x7ffffffffffffe45c6038a9a800000000000010eaaeaf2117ffffffffffffd0280c6ef50 <|
  consChunk 288 0x80000000000000bcf633ca937ffffffffffffe867bff8f3380000000000001586c36510b <|
  consChunk 288 0x7fffffffffffff6b684b24417fffffffffffff5bbb478881800000000000012149c00a2f <|
  consChunk 288 0x7fffffffffffffe02994c0be80000000000000a28a9c7a588000000000000027c2c8adb1 <|
  consChunk 288 0x800000000000000b3c0c5c8c80000000000000a3bc7c28f57fffffffffffff739d42177a <|
  consChunk 288 0x7fffffffffffffbc90055af3800000000000000020336ff67fffffffffffff707653fa7c <|
  consChunk 288 0x800000047fb4dd9065e7879a800000052d88e8ec937ba17f8000000000000025c9015564 <|
  consChunk 288 0x800000008db26476128af87580000000fda7f9483782e556800000026abfa656f9706b89 <|
  consChunk 288 0x80000000073c02ca38ce267b8000000047b2ebd329eeb7b980000000727fea7c7f565d95 <|
  consChunk 288 0x800000000dd6aea7d3822cd48000000014b8e162484ab3a58000000026f34331bfcc260d <|
  consChunk 288 0x8000000004b3ef5c7c7abca18000000008cedd655ffea5cc80000000042a32b80a13b9be <|
  consChunk 288 0x8000000003670c12e3072f8c8000000000136de092f55e6380000000058a9cc10a2b442a <|
  consChunk 288 0x800000000283241f9413871b800000000241e4889d18535b8000000000b324068af1f1c4 <|
  consChunk 288 0x80000000001230101abe621980000000033b37f9ebaa0d4f8000000000411a8f374100c8 <|
  consChunk 288 0x80000000000000065d8a5db580000000000b3251083b3d6c8000000000e33c9bada348d8 <|
  0x80000000000c527bf005bb6a80000000000c5c6770aae783800000000000000012fa7bd9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3440` pass. -/
theorem node3440_first : firstCheck 3440 node3440 = true := by
  cega

/-- The fields `13` to `24` of the node `3440` pass. -/
theorem node3440_second : fieldsCheck 13 12 3440 node3440 = true := by
  cega

/-- The stored value of the node `3441`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3441 : ℕ :=
  consChunk 288 0x80000000000008bbf475b4a58000000000000d89b2ceb39b7ffffffffffff1d1737cd8a8 <|
  consChunk 288 0x8000000000000404eadd195e7ffffffffffffc59ead493f27ffffffffffffb7ace06e846 <|
  consChunk 288 0x7ffffffffffffe428a8c3094800000000000010f16cc97107ffffffffffffd00f94e7a16 <|
  consChunk 288 0x80000000000000bcba9ad7057ffffffffffffe88f81887dd80000000000001570f74c4d1 <|
  consChunk 288 0x7fffffffffffff68fa1b7f037fffffffffffff5bad72b9b88000000000000122cec8608b <|
  consChunk 288 0x7fffffffffffffe16023dd9b80000000000000a1f0d407068000000000000026fa2ccf39 <|
  consChunk 288 0x800000000000000a933a723080000000000000a1b3dae6b17fffffffffffff736f60107a <|
  consChunk 288 0x7fffffffffffffbba19e09748000000000000001af854c667fffffffffffff6f21f6c118 <|
  consChunk 288 0x8000000484b27c4b0abe9ced80000005321fa8194f19dcd88000000000000024964d6792 <|
  consChunk 288 0x800000008e8e347459f3813a80000000ff9e3d90d438a5b8800000026ef53e0556f9ad1f <|
  consChunk 288 0x80000000074bc1b59649dd33800000004833dfa77d35310a8000000072ff97478123b10b <|
  consChunk 288 0x800000000ddd7a82a7b023a78000000014d3f011fff16a7580000000274ca6ec4e99376c <|
  consChunk 288 0x8000000004bb2a98f6a76c8a8000000008e3493c9416920780000000042fa8904b061383 <|
  consChunk 288 0x80000000036c3cef5a02d4058000000000137bc878dca1d480000000059b72a49737b3d6 <|
  consChunk 288 0x8000000002807f6c6b671cca80000000024310284c7495938000000000b3aec10e90487f <|
  consChunk 288 0x80000000001299c8238b04f0800000000344944c86b925778000000000415fcfc67c0f0c <|
  consChunk 288 0x80000000000000063f41911c80000000000ad1e1aa277e518000000000e751ee750409dd <|
  0x80000000000c55b3cff53edd80000000000c5f865083a0ca800000000000000012c9189c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3441` pass. -/
theorem node3441_first : firstCheck 3441 node3441 = true := by
  cega

/-- The fields `13` to `24` of the node `3441` pass. -/
theorem node3441_second : fieldsCheck 13 12 3441 node3441 = true := by
  cega

/-- The stored value of the node `3442`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3442 : ℕ :=
  consChunk 288 0x80000000000008bcbd4d723c8000000000000d7e9c0346b67ffffffffffff1dc3fde8ab7 <|
  consChunk 288 0x800000000000040189e4b5457ffffffffffffc5a43f8b1567ffffffffffffb75b26ef241 <|
  consChunk 288 0x7ffffffffffffe3f51feb0a9800000000000010f7cf9c66e7ffffffffffffcff8a6804b6 <|
  consChunk 288 0x80000000000000bc71e7521c7ffffffffffffe8b776ba9558000000000000155c6d37187 <|
  consChunk 288 0x7fffffffffffff668a6734737fffffffffffff5ba014fa3b80000000000001243c73d674 <|
  consChunk 288 0x7fffffffffffffe281fc778080000000000000a165f7bf2580000000000000262ab50c8e <|
  consChunk 288 0x8000000000000009dcd8a6e9800000000000009fa3ac98a07fffffffffffff7345ae0d56 <|
  consChunk 288 0x7fffffffffffffbaa76f7987800000000000000330dce5fd7fffffffffffff6de28b029c <|
  consChunk 288 0x8000000489add6c47c04b8258000000536b1065ec3a936158000000000000023582cde7a <|
  consChunk 288 0x800000008f6ada2c50179979800000010196a1fe67eac88180000002732bf24640fdd96f <|
  consChunk 288 0x80000000075b86cfb39002818000000048b47d5e3347d44b80000000737eb23ef6151010 <|
  consChunk 288 0x800000000de40b7e47d61c428000000014ef6c76adcaeae28000000027a6b0f1bd6af167 <|
  consChunk 288 0x8000000004c26866a8d279418000000008f78b2659996e51800000000434f7b40a59370a <|
  consChunk 288 0x8000000003719a4cc1fdc9e28000000000138946bc12e1408000000005ac7e481160e082 <|
  consChunk 288 0x80000000027db703ec8dc4e5800000000244389245fc6bd88000000000b44d65199fd33f <|
  consChunk 288 0x8000000000130b1bd1eb6b3780000000034dc6e28de96241800000000041a74b08f64401 <|
  consChunk 288 0x8000000000000006218e8f9580000000000a6e941e4b484a8000000000eb8ba690a3412c <|
  0x80000000000c58e30a75393180000000000c629cc4b1dff1800000000000000012981e40

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3442` pass. -/
theorem node3442_first : firstCheck 3442 node3442 = true := by
  cega

/-- The fields `13` to `24` of the node `3442` pass. -/
theorem node3442_second : fieldsCheck 13 12 3442 node3442 = true := by
  cega

/-- The stored value of the node `3443`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3443 : ℕ :=
  consChunk 288 0x80000000000008bd703d22878000000000000d739319ac6d7ffffffffffff1e70c0ce000 <|
  consChunk 288 0x80000000000003fe29b4cb527ffffffffffffc5a93f0be7e7ffffffffffffb70a90915dd <|
  consChunk 288 0x7ffffffffffffe3c1c756f02800000000000010fdd94aad57ffffffffffffcfe335b10f3 <|
  consChunk 288 0x80000000000000bc1cb16fe67ffffffffffffe8df9076e0f80000000000001549285a8dc <|
  consChunk 288 0x7fffffffffffff6419d1fc557fffffffffffff5b9322e3aa80000000000001259306efa9 <|
  consChunk 288 0x7fffffffffffffe38ed6995e80000000000000a0e9eac053800000000000002554aefd1d <|
  consChunk 288 0x800000000000000919724ca0800000000000009d8d4097187fffffffffffff732026ea22 <|
  consChunk 288 0x7fffffffffffffb9a267da648000000000000004a3bd5b3c7fffffffffffff6cb81d879c <|
  consChunk 288 0x800000048ea6e3d3d052bf96800000053b3d0387fc2e76fe80000000000000220f6bd928 <|
  consChunk 288 0x8000000090485b70f17329508000000103912a383c2b2b7e800000027763be506258c554 <|
  consChunk 288 0x80000000076b51d2939269ff800000004934c29dcfaeab538000000073fd40f2b38d8907 <|
  consChunk 288 0x800000000dea65817453a41e80000000150b59aed552927580000000280162ace8d8cc78 <|
  consChunk 288 0x8000000004c9a8d7152b013080000000090ba041b8c03c5f80000000043a203d150768e2 <|
  consChunk 288 0x80000000037724aef57aa2a68000000000139678c2c1fd7c8000000005bdbf9e63847774 <|
  consChunk 288 0x80000000027ace3486fe9ac48000000002455dbfc7d88d838000000000b4ffdff8700d9e <|
  consChunk 288 0x80000000001383d61d886b5f800000000356cc99fbeacba0800000000041f125ab8b578a <|
  consChunk 288 0x8000000000000006046e33a180000000000a08fbadcb757b8000000000efea1741fddb1a <|
  0x80000000000c5c09b8e401b280000000000c65aae6023cc1800000000000000012678c2c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3443` pass. -/
theorem node3443_first : firstCheck 3443 node3443 = true := by
  cega

/-- The fields `13` to `24` of the node `3443` pass. -/
theorem node3443_second : fieldsCheck 13 12 3443 node3443 = true := by
  cega

/-- The stored value of the node `3444`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3444 : ℕ :=
  consChunk 288 0x80000000000008be0defd70c8000000000000d6898277bd27ffffffffffff1f1d7a5bab4 <|
  consChunk 288 0x80000000000003facafbf9197ffffffffffffc5ada84311f7ffffffffffffb6bb156be0a <|
  consChunk 288 0x7ffffffffffffe38ea0e6d61800000000000011038bd605c7ffffffffffffcfcf3743fdd <|
  consChunk 288 0x80000000000000bbbb8f876a7ffffffffffffe907c02e2a2800000000000015372b4e2b7 <|
  consChunk 288 0x7fffffffffffff61a8fed08e7fffffffffffff5b86904d888000000000000126d2c7b457 <|
  consChunk 288 0x7fffffffffffffe4867776b180000000000000a07c89fbb28000000000000024786c1636 <|
  consChunk 288 0x80000000000000084994b61d800000000000009b71e019be7fffffffffffff72fec44aeb <|
  consChunk 288 0x7fffffffffffffb89375e87b800000000000000607b18d2d7fffffffffffff6ba2af71d7 <|
  consChunk 288 0x80000004939d87155035f898800000053fc38b63ae692be38000000000000020bcdba3fd <|
  consChunk 288 0x800000009126ba33467aa88b80000001058dd4644dfa05ef800000027b9c9170de1be69d <|
  consChunk 288 0x80000000077b222255be4cdc8000000049b4aa5a1860850380000000747b451f0fbd9886 <|
  consChunk 288 0x800000000df08bb094950599800000001527b9cdb3e24f7680000000285cbbc57d8dd5ea <|
  consChunk 288 0x8000000004d0ec00809b5eae80000000091f85189b4d7f7f80000000043f22144a7dc842 <|
  consChunk 288 0x80000000037cdc71ec75b715800000000013a37fe714c9348000000005cf3635d10e1de5 <|
  consChunk 288 0x800000000277c82c48efbd688000000002467fad16241bd78000000000b5c60b2693bade <|
  consChunk 288 0x80000000001403b4e38b57c480000000035fa24723b071a78000000000423d8c2d9167bc <|
  consChunk 288 0x8000000000000005e7dd6ad4800000000009a1b58cf306d08000000000f46d80eef069de <|
  0x80000000000c5f27d8d3915e80000000000c68b0b17629908000000000000000123761c6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3444` pass. -/
theorem node3444_first : firstCheck 3444 node3444 = true := by
  cega

/-- The fields `13` to `24` of the node `3444` pass. -/
theorem node3444_second : fieldsCheck 13 12 3444 node3444 = true := by
  cega

/-- The stored value of the node `3445`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3445 : ℕ :=
  consChunk 288 0x80000000000008be96dfac3c8000000000000d5dab12404f7ffffffffffff1fca2785672 <|
  consChunk 288 0x80000000000003f76e4053b57ffffffffffffc5b17a30b007ffffffffffffb66cb04ec1c <|
  consChunk 288 0x7ffffffffffffe35bb04e9e380000000000001108e8811f37ffffffffffffcfbca2192e7 <|
  consChunk 288 0x80000000000000bb4f0ad6897ffffffffffffe92ff8f41358000000000000152676a6642 <|
  consChunk 288 0x7fffffffffffff5f389ca3cd7fffffffffffff5b7a511f6f8000000000000127fbee90fd <|
  consChunk 288 0x7fffffffffffffe568ba29da80000000000000a01da486518000000000000023964646d4 <|
  consChunk 288 0x80000000000000076dcb0dfb800000000000009952c4bb267fffffffffffff72e17f7cab <|
  consChunk 288 0x7fffffffffffffb77b8bd47480000000000000075c480f067fffffffffffff6aa23c26bb <|
  consChunk 288 0x8000000498918ea178419d8780000005444473b9a89f2453800000000000001f61557c5a <|
  consChunk 288 0x800000009205f3be886d7bf380000001078c98003c3981ef800000027fd64d32d4fa3598 <|
  consChunk 288 0x80000000078af6beb8b0e443800000004a342c5895917f1f8000000074f8bc056a4e568f <|
  consChunk 288 0x800000000df6804e352bc02b8000000015448da9555d8d9c8000000028b8b9cb1daaefd3 <|
  consChunk 288 0x8000000004d831fe52ea48c980000000093335870634b26b800000000443fce57cf43c80 <|
  consChunk 288 0x800000000382c1c3b2560dcd800000000013b08201c989708000000005e0e123ff64042d <|
  consChunk 288 0x800000000274a7f05e2744b58000000002479e597ce540a78000000000b69faaad301fad <|
  consChunk 288 0x8000000000148a692e3a6fc480000000036844b32683b2808000000000428cb3e5f94215 <|
  consChunk 288 0x8000000000000005cbd935508000000000093967613774248000000000f9160d61b05b2a <|
  0x80000000000c623d4a3e961380000000000c6bae067908e4800000000000000012079e73

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3445` pass. -/
theorem node3445_first : firstCheck 3445 node3445 = true := by
  cega

/-- The fields `13` to `24` of the node `3445` pass. -/
theorem node3445_second : fieldsCheck 13 12 3445 node3445 = true := by
  cega

/-- The stored value of the node `3446`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3446 : ℕ :=
  consChunk 288 0x80000000000008bf0b347d398000000000000d52cb6c7bc37ffffffffffff2076ca5253b <|
  consChunk 288 0x80000000000003f413c79bd77ffffffffffffc5b4b7fe1987ffffffffffffb61f6094f9f <|
  consChunk 288 0x7ffffffffffffe328fc3f1518000000000000110def5dfad7ffffffffffffcfab7071a64 <|
  consChunk 288 0x80000000000000bad797684b7ffffffffffffe9583048d5a8000000000000151707f3ff3 <|
  consChunk 288 0x7fffffffffffff5cc96f7d837fffffffffffff5b6e5a410e80000000000001290e9b92dd <|
  consChunk 288 0x7fffffffffffffe63595ae84800000000000009fccf5f4ce8000000000000022aea2e4e9 <|
  consChunk 288 0x8000000000000006869ba31f8000000000000097311184037fffffffffffff72c8525e86 <|
  consChunk 288 0x7fffffffffffffb65ba17bba8000000000000008a110803d7fffffffffffff69b6bde54a <|
  consChunk 288 0x800000049d82b59f2db587ee8000000548bf7f3847bc69a6800000000000001dfdbc1fa1 <|
  consChunk 288 0x8000000092e600fdf890c44e80000001098d663110cc72db800000028410c695cf61f2a1 <|
  consChunk 288 0x80000000079ace4a3c511948800000004ab33d6bad265d918000000075759ec832b15c6a <|
  consChunk 288 0x800000000dfc44d0f443b0b2800000001561d4ed7ca949aa8000000029155850ef318357 <|
  consChunk 288 0x8000000004df7af088da4665800000000946acca2ef4994f800000000448b024a80662b1 <|
  consChunk 288 0x800000000388d4a74fe9525e800000000013bda9cca6bdb08000000005f2bf06aec7301b <|
  consChunk 288 0x800000000271705fd6e5fbb4800000000248b9c6b4357cd48000000000b78c6f03febbaf <|
  consChunk 288 0x8000000000151797eb2a7570800000000370b0a13c106626800000000042dedb17a06228 <|
  consChunk 288 0x8000000000000005b05ea547800000000008d0bd2f58a3d38000000000fde3cd7ff9527d <|
  0x80000000000c6549d488076b80000000000c6ea2abdfc85d800000000000000011d84196

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3446` pass. -/
theorem node3446_first : firstCheck 3446 node3446 = true := by
  cega

/-- The fields `13` to `24` of the node `3446` pass. -/
theorem node3446_second : fieldsCheck 13 12 3446 node3446 = true := by
  cega

/-- The stored value of the node `3447`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3447 : ℕ :=
  consChunk 288 0x80000000000008bf6ab489968000000000000d47f86539547ffffffffffff21236ac1a78 <|
  consChunk 288 0x80000000000003f0bb8d14207ffffffffffffc5b769b49617ffffffffffffb5d32af6502 <|
  consChunk 288 0x7ffffffffffffe2f68edf2ca800000000000011129f211247ffffffffffffcf9ba07b027 <|
  consChunk 288 0x80000000000000ba5590cc057ffffffffffffe9805e6875b80000000000001508d95f142 <|
  consChunk 288 0x7fffffffffffff5a5c5402437fffffffffffff5b62a273e9800000000000012a0ad240cd <|
  consChunk 288 0x7fffffffffffffe6ed1eca97800000000000009f8a2400cf8000000000000021c1f34752 <|
  consChunk 288 0x800000000000000594872bd780000000000000950dcfdddd7fffffffffffff72b3381cdc <|
  consChunk 288 0x7fffffffffffffb534b556778000000000000009d59ae3217fffffffffffff68e03019e2 <|
  consChunk 288 0x80000004a270ab2dc0b7cefd800000054d3464c215d5b7ff800000000000001c92fbb2b4 <|
  consChunk 288 0x8000000093c6d7c09076ca2c800000010b902b7f5f52410d80000002884bca1abc4f28a0 <|
  consChunk 288 0x8000000007aaa725a87b796b800000004b31d05a713daa7b8000000075f1e3b8b8184dbf <|
  consChunk 288 0x800000000e01da2a0655657480000000157f8e701130a1558000000029729175d3b65fe6 <|
  consChunk 288 0x8000000004e6c6fa53ca9053800000000959e5b5397848b080000000044d3b238bda0961 <|
  consChunk 288 0x80000000038f15002f656968800000000013cb2704d5a884800000000604ce1975f6ad67 <|
  consChunk 288 0x80000000026e244063c9c8dc800000000249d1f7c1de467e8000000000b88bfa4da64fae <|
  consChunk 288 0x800000000015aadb20cfaef9800000000378e2da763c0a568000000000433447f05e6896 <|
  consChunk 288 0x8000000000000005956ade818000000000086866f03bb593800000000102d6b8a0a781b4 <|
  0x80000000000c684d29ea731d80000000000c718e535832a3800000000000000011a94a90

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3447` pass. -/
theorem node3447_first : firstCheck 3447 node3447 = true := by
  cega

/-- The fields `13` to `24` of the node `3447` pass. -/
theorem node3447_second : fieldsCheck 13 12 3447 node3447 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
