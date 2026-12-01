/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0613
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5000` to `5007` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5000` to `5007`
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

* `node5000` to `node5007`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5000_first`, `_second` to `node5007_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5000`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5000 : ℕ :=
  consChunk 288 0x800000000000b28d9c97c06a800000000001cb1e26e9abbf7ffffffffffe65846e3649d7 <|
  consChunk 288 0x8000000000004118c253b0e17fffffffffff6a90fe210aea7fffffffffff85fbba971187 <|
  consChunk 288 0x7fffffffffffd46a7d647cb180000000000016ddf073409f7fffffffffffa3cf8e8957c5 <|
  consChunk 288 0x800000000000034f794b7f8f7fffffffffffe096326bf4d38000000000003516a8e84287 <|
  consChunk 288 0x7fffffffffffe8ef9bd0bbb67ffffffffffff0fa9c7e1136800000000000205dae8bc94e <|
  consChunk 288 0x7ffffffffffff82737d7c453800000000000103bf89c626b80000000000008fb7f35148f <|
  consChunk 288 0x7ffffffffffff65b2abdf2a08000000000001360c4fabfc67ffffffffffff6656ddb0b41 <|
  consChunk 288 0x7ffffffffffff0951336c27080000000000000c094f513497ffffffffffff7a876719cfd <|
  consChunk 288 0x800000114d9b390d7b2796b4800000085f3dbe734105f8547fffffffffffff1225e1cc39 <|
  consChunk 288 0x8000000297a2a7a42d76a569800000025bae05c6fce619a2800000068ca313e38042648a <|
  consChunk 288 0x80000000191d9e744eda406880000000dc54dd65486f302780000001039fdddd05a39fe5 <|
  consChunk 288 0x800000003102d5c109c2f6ae8000000048f875c04f4f5e648000000070d6cd55e21ff127 <|
  consChunk 288 0x8000000009d1ee4d0fded7018000000018a88415ded7079a8000000003e7bd80f8206c97 <|
  consChunk 288 0x800000000c86c68fd9a20a068000000001160d6ae42c233680000000163154ef4eaff701 <|
  consChunk 288 0x8000000009f6b634a57773478000000004306f716d2fa5b880000000019eaba9d2e6e622 <|
  consChunk 288 0x80000000001c02d9170b586f80000000055d1b5eb924c8a480000000018f8b85112bb36a <|
  consChunk 288 0x800000000000272dac2deaac80000000001549fceb8445b78000000004ea1eda5afcafdb <|
  0x800000000013f80e39eacb568000000000121d3adfe7b1bd800000000000000609442fd5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5000` pass. -/
theorem node5000_first : firstCheck 5000 node5000 = true := by
  cega

/-- The fields `13` to `24` of the node `5000` pass. -/
theorem node5000_second : fieldsCheck 13 12 5000 node5000 = true := by
  cega

/-- The stored value of the node `5001`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5001 : ℕ :=
  consChunk 288 0x8000000000009597affc3b8880000000000198020ec0935a7ffffffffffe8c28cd86bb79 <|
  consChunk 288 0x800000000000362469ee85d97fffffffffff7de70c86eef97fffffffffff974677b37acd <|
  consChunk 288 0x7fffffffffffdbd86b77ed0e800000000000138b24b8de687fffffffffffaf17503e5b7c <|
  consChunk 288 0x80000000000002711be3158c7fffffffffffe5e07e3273a58000000000002ed7225fdc5b <|
  consChunk 288 0x7fffffffffffeca1db4039f47ffffffffffff32334d928c78000000000001cc3a7a63262 <|
  consChunk 288 0x7ffffffffffff8e1e8259ce18000000000000de2534cd88580000000000008192e39181a <|
  consChunk 288 0x7ffffffffffff764a30083b780000000000010bc25147c607ffffffffffff7c677ba37b0 <|
  consChunk 288 0x7ffffffffffff26ab6ef976880000000000000dc9b98da4e7ffffffffffff910a021772f <|
  consChunk 288 0x8000000f5b6ff4157b5416dc8000000783c6da44e00671747fffffffffffff14b91c1e59 <|
  consChunk 288 0x8000000251f0814b923cd4fe8000000214aa8c0c1b1de81680000005d75fe0a88fbca8c4 <|
  consChunk 288 0x8000000015cff4cbfb94d8f280000000c60c12f2f6bb5d7080000000e46bd5fd29a91d56 <|
  consChunk 288 0x800000002b86480aad5b95fe8000000041668cd7e24ee8b980000000637d64cc66347734 <|
  consChunk 288 0x8000000008a64e8ceb49293f8000000016626d6375badaec8000000003413526ad17af29 <|
  consChunk 288 0x800000000b0850223bb5132880000000010d249a1d2e1eb18000000013a925f17a7f1466 <|
  consChunk 288 0x8000000008ea9c3f62591d128000000003aff2366e566528800000000180bd3a68deed12 <|
  consChunk 288 0x800000000019b0a1f5dfcf058000000004b5757d198c0df180000000017ac8a9daca583d <|
  consChunk 288 0x800000000000260c465ff922800000000015ebfa819b0a1280000000046dd6ad80260dbc <|
  0x800000000012cff7b4c2bc508000000000110848f9a5ae3a8000000000000005e616feed

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5001` pass. -/
theorem node5001_first : firstCheck 5001 node5001 = true := by
  cega

/-- The fields `13` to `24` of the node `5001` pass. -/
theorem node5001_second : fieldsCheck 13 12 5001 node5001 = true := by
  cega

/-- The stored value of the node `5002`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5002 : ℕ :=
  consChunk 288 0x8000000000007cb29698c5538000000000016ba9e7e972b67ffffffffffeae3ee4a4c525 <|
  consChunk 288 0x8000000000002cdf0ea81b487fffffffffff8eb51b09f8557fffffffffffa608924c1bc1 <|
  consChunk 288 0x7fffffffffffe22868ff7d3780000000000010c1e36a518e7fffffffffffb8f1e6684e04 <|
  consChunk 288 0x80000000000001ce76a6e9307fffffffffffea6dc1736f07800000000000296709d670f6 <|
  consChunk 288 0x7fffffffffffefd26e06ef637ffffffffffff4f914e068d980000000000019991d892064 <|
  consChunk 288 0x7ffffffffffff986e3f5ae798000000000000be553a3ea248000000000000746ca69a5bc <|
  consChunk 288 0x7ffffffffffff857ca256e938000000000000e6ac33ccf257ffffffffffff8f1c7e2050b <|
  consChunk 288 0x7ffffffffffff40a0c4f4ec980000000000000eba50c28487ffffffffffffa3bc8339fe6 <|
  consChunk 288 0x8000000d8be401e4f5dfbc2280000006b44c6023427cf6457fffffffffffff16683a5541 <|
  consChunk 288 0x8000000210b35988a3b640ff80000001d318ea8a293c4ea4800000052e9ebbbedc2a2337 <|
  consChunk 288 0x8000000012cf928a8d0c045880000000b11664f1cb3a4bd780000000c7b7693a150958d5 <|
  consChunk 288 0x800000002669b48f2950bdde800000003a4ff43efd710c6c80000000572d9ac51f851f41 <|
  consChunk 288 0x800000000792f92ea5ae38788000000014393caea9457b5e8000000002b10e73834fb1e3 <|
  consChunk 288 0x8000000009a92d82dc561716800000000102e1254ae792ab80000000114e3004ca52d5d3 <|
  consChunk 288 0x8000000007edd61d7c4f7c3480000000033a3264ed8e675a800000000163bbbf855068e2 <|
  consChunk 288 0x8000000000182e2ebf528bb680000000041c5dc81504b09c800000000164f00d60fd277d <|
  consChunk 288 0x80000000000024ecb20e4c888000000000167254781cbbb38000000003f7e9dfa4e61c5f <|
  0x800000000011aabb312eb3d680000000000ff964a93fd7b58000000000000005c3254ecd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5002` pass. -/
theorem node5002_first : firstCheck 5002 node5002 = true := by
  cega

/-- The fields `13` to `24` of the node `5002` pass. -/
theorem node5002_second : fieldsCheck 13 12 5002 node5002 = true := by
  cega

/-- The stored value of the node `5003`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5003 : ℕ :=
  consChunk 288 0x80000000000067831daeb733800000000001457cb5eda0407ffffffffffecc213cb2c951 <|
  consChunk 288 0x800000000000251efab417717fffffffffff9d31638cee4d7fffffffffffb27f32fa9e7a <|
  consChunk 288 0x7fffffffffffe775627615658000000000000e739484fa507fffffffffffc17cb71c6b29 <|
  consChunk 288 0x800000000000015eb80e7bb47fffffffffffee4e0d99dafb80000000000024b4c4180a59 <|
  consChunk 288 0x7ffffffffffff28c47eae8317ffffffffffff6845a1041c680000000000016d59f20f22f <|
  consChunk 288 0x7ffffffffffffa17ba45375a8000000000000a3bab9051c18000000000000684bcf8f51b <|
  consChunk 288 0x7ffffffffffff934d8383b7c8000000000000c667c15065a7ffffffffffff9ecc97dfe40 <|
  consChunk 288 0x7ffffffffffff576dbf297d780000000000000f004f401c57ffffffffffffb307b794ce4 <|
  consChunk 288 0x8000000be04da10a7c3c9d0280000005f1fb2a5ec5e0f6c87fffffffffffff179ed6a07f <|
  consChunk 288 0x80000001d42130dc4597118c800000019710902c3a7c2ca88000000492bd3de124ddd716 <|
  consChunk 288 0x80000000101b723941ad0b65800000009d88de1f0f07729980000000ad877027cbdc62f5 <|
  consChunk 288 0x8000000021b10f2323e5000e8000000033ba5d883638a5e1800000004beaf24be4483005 <|
  consChunk 288 0x800000000697fd59b9e5c41880000000122fc5b88aceabb380000000023586089215ffd5 <|
  consChunk 288 0x8000000008695c974c4e0d5b8000000000f78041aa890631800000000f2239df0f111722 <|
  consChunk 288 0x800000000701b294f121805a8000000002cf20088432424c800000000147d4c9555e67e4 <|
  consChunk 288 0x800000000017538423100c31800000000391a5b1af4cbec380000000014e619f349b53d2 <|
  consChunk 288 0x80000000000023cf259fd63e800000000016db299336226e8000000003890342f65c9958 <|
  0x8000000000108a0c5dae88d580000000000ef14ff59468d68000000000000005a07e0ee7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5003` pass. -/
theorem node5003_first : firstCheck 5003 node5003 = true := by
  cega

/-- The fields `13` to `24` of the node `5003` pass. -/
theorem node5003_second : fieldsCheck 13 12 5003 node5003 = true := by
  cega

/-- The stored value of the node `5004`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5004 : ℕ :=
  consChunk 288 0x80000000000055ad247fa32f80000000000124df8c05749d7ffffffffffee62de053e2ba <|
  consChunk 288 0x8000000000001eba9c4742c57fffffffffffa99328bc3dc47fffffffffffbce797b24c69 <|
  consChunk 288 0x7fffffffffffebda49b0f42f8000000000000c91e06cc6757fffffffffffc8d5ed86276a <|
  consChunk 288 0x800000000000011998e2e09d7ffffffffffff191c2b657fa80000000000020ae6be2af8f <|
  consChunk 288 0x7ffffffffffff4da952843ec7ffffffffffff7cd120fba09800000000000147067e6a905 <|
  consChunk 288 0x7ffffffffffffa960c80665580000000000008dc26c4b04380000000000005d31c2dbdf4 <|
  consChunk 288 0x7ffffffffffff9fc588482b78000000000000aa8e1a989d37ffffffffffffabcd4ff3a85 <|
  consChunk 288 0x7ffffffffffff6b525c6528880000000000000ebdf12d6d87ffffffffffffbf523d8ab88 <|
  consChunk 288 0x8000000a5933a8256a8f1404800000053d9d9744de158de77fffffffffffff18bb1c5a03 <|
  consChunk 288 0x800000019c55121596da81b880000001608d230e602ea99c8000000403d678ffa9e664d6 <|
  consChunk 288 0x800000000db158e352a22625800000008b6fddb2c21995688000000095d4fc846705cc08 <|
  consChunk 288 0x800000001d5e0e2b9c685dcb800000002da89b08b9b8c0528000000041b3d35a3b1489f3 <|
  consChunk 288 0x8000000005b4fd591952d0b5800000001048010686f4b0a08000000001ccbcdb13c355e8 <|
  consChunk 288 0x8000000007485257e3ecf4f58000000000eb3f611d1b7c3d800000000d25fc9623c50bfd <|
  consChunk 288 0x8000000006270c7694f918f680000000026e7f1fe13e29ba80000000012d2d0bfd5c68b8 <|
  consChunk 288 0x800000000016faf183a869f8800000000314e62ba44da2fb80000000013777cd5a839385 <|
  consChunk 288 0x80000000000022b3e2c39617800000000017255554fe3c858000000003219af545c24297 <|
  0x80000000000f6f738a54edd180000000000df38968d9f6ad80000000000000057e2aba27

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5004` pass. -/
theorem node5004_first : firstCheck 5004 node5004 = true := by
  cega

/-- The fields `13` to `24` of the node `5004` pass. -/
theorem node5004_second : fieldsCheck 13 12 5004 node5004 = true := by
  cega

/-- The stored value of the node `5005`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5005 : ℕ :=
  consChunk 288 0x80000000000046d5738553958000000000010938d528d51c7ffffffffffefcc4041d116b <|
  consChunk 288 0x80000000000019894b3c81df7fffffffffffb41186e274a47fffffffffffc57de3dc750d <|
  consChunk 288 0x7fffffffffffef71923757e48000000000000b0eee113ee27fffffffffffcf1bcd19be51 <|
  consChunk 288 0x80000000000000f77254e9867ffffffffffff4493562aefc8000000000001d4232f99c5a <|
  consChunk 288 0x7ffffffffffff6c87c4dc4ef7ffffffffffff8db15ab571a800000000000126095762432 <|
  consChunk 288 0x7ffffffffffffb0384962ad480000000000007bdd426747b8000000000000531b5ce10a9 <|
  consChunk 288 0x7ffffffffffffaaf1c0df442800000000000092b650e95a87ffffffffffffb6718d2b3d2 <|
  consChunk 288 0x7ffffffffffff7c9063b28c280000000000000e1229765b17ffffffffffffc8fedd4fc9c <|
  consChunk 288 0x80000008f665841d744bbab28000000497a355f982cf0c7b7fffffffffffff1a0cc1fdf3 <|
  consChunk 288 0x800000016951f24d6918f383800000012f7246a01dc5b0988000000381cb04216ed2cac0 <|
  consChunk 288 0x800000000b8e0d4af0aa8b28800000007acfed58b6a3d05c80000000808f123e44903dfa <|
  consChunk 288 0x8000000019706a4adfbba8cc80000000281aef5702c0d4b680000000388240ef0f420846 <|
  consChunk 288 0x8000000004e93f63397d7494800000000e831c6181255711800000000174c80aadb1b0cd <|
  consChunk 288 0x80000000064510aa973a5af88000000000de5a87e872db4d800000000b5941ff1f8f0b74 <|
  consChunk 288 0x80000000055e53e0011f1487800000000217eef9f28ca75d800000000113e0b92747d1c8 <|
  consChunk 288 0x80000000001701e9b3def77c8000000002a589f1f8dee02a80000000012085c3bd8a2ee0 <|
  consChunk 288 0x800000000000219b349bb4ad800000000017506ca512efe08000000002c1f9b95869a40a <|
  0x80000000000e5c4c2594bcea80000000000cfdeb596c2a9f80000000000000055c3a2784

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5005` pass. -/
theorem node5005_first : firstCheck 5005 node5005 = true := by
  cega

/-- The fields `13` to `24` of the node `5005` pass. -/
theorem node5005_second : fieldsCheck 13 12 5005 node5005 = true := by
  cega

/-- The stored value of the node `5006`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5006 : ℕ :=
  consChunk 288 0x8000000000003aa35061a034800000000000f1f323cf17e47fffffffffff1041f7a2877b <|
  consChunk 288 0x8000000000001563ef1e65087fffffffffffbce26db78a567fffffffffffcc7c1f81ebf2 <|
  consChunk 288 0x7ffffffffffff254c1e84fa480000000000009dd95dbb4ac7fffffffffffd46c1b2d12ef <|
  consChunk 288 0x80000000000000f14d4e334d7ffffffffffff68460bbcd6c8000000000001a5eb5b1bf78 <|
  consChunk 288 0x7ffffffffffff860e86b88ec7ffffffffffff9b5e9f68ed7800000000000109d56b15cdd <|
  consChunk 288 0x7ffffffffffffb61cc25790880000000000006d82822def480000000000004a019eec007 <|
  consChunk 288 0x7ffffffffffffb4e2c0d74be80000000000007e77b4478297ffffffffffffbf0862d6180 <|
  consChunk 288 0x7ffffffffffff8b69e4ccd9a80000000000000d1876f9b2b7ffffffffffffd06b311e3f9 <|
  consChunk 288 0x80000007b7154d8dc339761280000004002ad3233867464d7fffffffffffff1bd4ad86a4 <|
  consChunk 288 0x800000013b05d9e567f4079880000001038f8d521d442b91800000030c498edc2e5664c0 <|
  consChunk 288 0x8000000009ad8ebb06dd5a99800000006ba6b1e40ca4ccdd800000006d9c6cae025d8264 <|
  consChunk 288 0x8000000015e623e407fcb62980000000230f63e5198d8cc280000000304c95d6a6120be0 <|
  consChunk 288 0x800000000433beb2dd8df498800000000ce18e855840643880000000012bbe9e932978f0 <|
  consChunk 288 0x80000000055e3c627a9124498000000000d10ae3d878c83b8000000009bb05c9675128aa <|
  consChunk 288 0x8000000004a799553113541f8000000001caf1956481f70b8000000000fc03fa31663512 <|
  consChunk 288 0x800000000017499ee26691bc800000000242d7a272bc01d5800000000109d61d77e0b0e2 <|
  consChunk 288 0x80000000000020856dc27e218000000000175cb40824a50a80000000026a3d3c43172584 <|
  0x80000000000d51c442f0614d80000000000c16fe2d37381280000000000000053ab40cf4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5006` pass. -/
theorem node5006_first : firstCheck 5006 node5006 = true := by
  cega

/-- The fields `13` to `24` of the node `5006` pass. -/
theorem node5006_second : fieldsCheck 13 12 5006 node5006 = true := by
  cega

/-- The stored value of the node `5007`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5007 : ℕ :=
  consChunk 288 0x80000000000030c1cbfb8d19800000000000de7f84ba34927fffffffffff210364ee9a9f <|
  consChunk 288 0x80000000000012258509010d7fffffffffffc439c52cee5d7fffffffffffd219668fa67e <|
  consChunk 288 0x7ffffffffffff49c166fa2e880000000000008f189688e6a7fffffffffffd8e3a0357b13 <|
  consChunk 288 0x8000000000000100eb6e487c7ffffffffffff852a514ea9180000000000017f34070b11e <|
  consChunk 288 0x7ffffffffffff9ae5c0226b17ffffffffffffa64a7a520788000000000000f1e13ffc2f1 <|
  consChunk 288 0x7ffffffffffffbb284dbb44a800000000000062317e069a1800000000000041da5cd0339 <|
  consChunk 288 0x7ffffffffffffbdabcd8554a80000000000006d6bcf9293b7ffffffffffffc5dc1ef00c1 <|
  consChunk 288 0x7ffffffffffff981feabddd180000000000000be8d6a852b7ffffffffffffd5ee9c55a5d <|
  consChunk 288 0x8000000699f2c4d9a83a783580000003770bb89a82b4ff807fffffffffffff1e452889ba <|
  consChunk 288 0x80000001114d31a7886026c380000000dca46da092dcef7180000002a2d7a1476feea7d9 <|
  consChunk 288 0x80000000080b49a8943c7134800000005debeb2bf7431af0800000005cdd3f2c476da41f <|
  consChunk 288 0x8000000012bbcb5d30488761800000001e8222eb684cc4dc80000000290640f33a76cb08 <|
  consChunk 288 0x8000000003933c4f800d398f800000000b632cf40b03608e8000000000efc503d2e4419f <|
  consChunk 288 0x80000000049232a3aceb23f08000000000c385aa75d8e2cd80000000084997dc39d6bbc8 <|
  consChunk 288 0x8000000004029a1457c37662800000000186f2c1effb40a68000000000e5a383c9417268 <|
  consChunk 288 0x800000000017b7631fea3a918000000001ebfb52d67791c58000000000f3aa06b57eae4e <|
  consChunk 288 0x8000000000001f72e63b27938000000000174b10c29e4f7980000000021a5d03417c3076 <|
  0x80000000000c50dcdd2588ba80000000000b37e98832eb33800000000000000519a4c829

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5007` pass. -/
theorem node5007_first : firstCheck 5007 node5007 = true := by
  cega

/-- The fields `13` to `24` of the node `5007` pass. -/
theorem node5007_second : fieldsCheck 13 12 5007 node5007 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
