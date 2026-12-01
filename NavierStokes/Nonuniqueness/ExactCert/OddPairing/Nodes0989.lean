/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0977
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7912` to `7919` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7912` to `7919`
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

* `node7912` to `node7919`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7912_first`, `_second` to `node7919_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7912`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7912 : ℕ :=
  consChunk 288 0x7fffffffffffffa132b633ed7fffffffffffffa183ee636e800000000000005a01fb3a16 <|
  consChunk 288 0x7fffffffffffffbe16342d62800000000000004a69180d1d800000000000005353dfa33d <|
  consChunk 288 0x800000000000002c0c89d4907fffffffffffffed75a2bed78000000000000034f9f07568 <|
  consChunk 288 0x7ffffffffffffff3a88eac6f80000000000000184a359a877fffffffffffffde45878947 <|
  consChunk 288 0x800000000000000e80287393800000000000000c70e8b41d7fffffffffffffedaf80070d <|
  consChunk 288 0x8000000000000005d73fc7dc7ffffffffffffff358ebba8a8000000000000000f778c5a6 <|
  consChunk 288 0x80000000000000005d77f0287ffffffffffffff63c9774858000000000000004cfe97d27 <|
  consChunk 288 0x800000000000000699cbf1f97ffffffffffffffdd31ec03f8000000000000008c63cc0e2 <|
  consChunk 288 0x800000006a56900134bed0028000000062245c4074a747b7800000000000000274cc9e7a <|
  consChunk 288 0x80000000374f9efb3457bfeb800000004732714cd51b70618000000060ec274798ca3222 <|
  consChunk 288 0x8000000003a3d442ebbde643800000001e3e6c1dce1c92a1800000002c0555a71e60399a <|
  consChunk 288 0x8000000008aa6322bb50e4e4800000000f54bf98c45531b78000000016f0ed229ff31a56 <|
  consChunk 288 0x80000000007edbfce3813f7c80000000055878ae6f00869a800000000301b6d80b1c4c71 <|
  consChunk 288 0x8000000001c2a47a97039d5c80000000004b7d7bd29bc7598000000003a62df31f02d6c7 <|
  consChunk 288 0x80000000014b350e4dd9622280000000005a0c7441c912a280000000011f54c97179490a <|
  consChunk 288 0x800000000013dabe32be28778000000000da6329ce9100588000000000184f1075891d36 <|
  consChunk 288 0x80000000000000000e7a7ee880000000000a88eb5bd24f9b800000000073534058980c7b <|
  0x80000000000201a3386959fd8000000000020119bea1642380000000000000000138300b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7912` pass. -/
theorem node7912_first : firstCheck 7912 node7912 = true := by
  cega

/-- The fields `13` to `24` of the node `7912` pass. -/
theorem node7912_second : fieldsCheck 13 12 7912 node7912 = true := by
  cega

/-- The stored value of the node `7913`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7913 : ℕ :=
  consChunk 288 0x7fffffffffffffa2cc655a617fffffffffffffa324bd463680000000000000587237e29b <|
  consChunk 288 0x7fffffffffffffbefeda03208000000000000049480c31a48000000000000051fa0ec4ae <|
  consChunk 288 0x800000000000002b9baf2ce57fffffffffffffedaabea730800000000000003455c279aa <|
  consChunk 288 0x7ffffffffffffff3b818ac5f800000000000001824b8d3587fffffffffffffde89535204 <|
  consChunk 288 0x800000000000000e7211b951800000000000000c61d8ab587fffffffffffffedc30206a7 <|
  consChunk 288 0x8000000000000005d26193117ffffffffffffff36911c69a8000000000000000fa56ec17 <|
  consChunk 288 0x8000000000000000581298a67ffffffffffffff64c13910a8000000000000004c139b8e9 <|
  consChunk 288 0x8000000000000006808f9aab7ffffffffffffffdcfd75e6b8000000000000008ada41c06 <|
  consChunk 288 0x80000000670bf57043e17571800000005f164f11593e87a1800000000000000279889688 <|
  consChunk 288 0x8000000035b32c9cbedf2e81800000004510d938946ec725800000005df63c80bfa6636e <|
  consChunk 288 0x80000000038b6c9d39e78b20800000001d6e66fdb6a40b6c800000002ac87d2e705955e8 <|
  consChunk 288 0x80000000087bc7affe7a6cbd800000000ef99db82fad6f6280000000165ced11ac809148 <|
  consChunk 288 0x80000000007c414a999363ed8000000005408c6329ef79798000000002f2a6905f464015 <|
  consChunk 288 0x8000000001ba89aa6abe9fdc80000000004b5d17a8ef5a8e80000000039783f92676e0a3 <|
  consChunk 288 0x8000000001485c1340201922800000000056f93ec6b60cf480000000011dc6547fcdb183 <|
  consChunk 288 0x80000000001488c534038cf28000000000d64270cc75d424800000000018cfed995142eb <|
  consChunk 288 0x80000000000000000e4c38d680000000000ac84cdfc46349800000000070882186a11d2b <|
  0x800000000001fc4481de44a9800000000001f8072c376487800000000000000001357278

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7913` pass. -/
theorem node7913_first : firstCheck 7913 node7913 = true := by
  cega

/-- The fields `13` to `24` of the node `7913` pass. -/
theorem node7913_second : fieldsCheck 13 12 7913 node7913 = true := by
  cega

/-- The stored value of the node `7914`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7914 : ℕ :=
  consChunk 288 0x7fffffffffffffa468621a1f7fffffffffffffa4c778d9f98000000000000056e0dd6387 <|
  consChunk 288 0x7fffffffffffffbfeb83ce538000000000000048239c849580000000000000509d78bb91 <|
  consChunk 288 0x800000000000002b2687a7567fffffffffffffede16fa2b98000000000000033ad6916e3 <|
  consChunk 288 0x7ffffffffffffff3c95457e48000000000000017fc41f9fc7fffffffffffffded0fd0d99 <|
  consChunk 288 0x800000000000000e62660dbb800000000000000c524401e47fffffffffffffedd8c4181a <|
  consChunk 288 0x8000000000000005ccbcdb6b7ffffffffffffff37a02fd628000000000000000fca3ece7 <|
  consChunk 288 0x80000000000000005310f39e7ffffffffffffff65c2b3bb28000000000000004b2b83bba <|
  consChunk 288 0x8000000000000006672eb2217ffffffffffffffdcd1de422800000000000000894e2e9c6 <|
  consChunk 288 0x8000000063d14dde102d983c800000005c17555694411db280000000000000027d9c0e37 <|
  consChunk 288 0x80000000341d2fedebab63c08000000042f8933eb4dc881d800000005b0e1ae5d4cfe26a <|
  consChunk 288 0x800000000373459761671a99800000001ca0c8285e4471a7800000002990090036eb33df <|
  consChunk 288 0x80000000084d22d76c298492800000000e9edbbbe15a1ba78000000015ca274a7a351135 <|
  consChunk 288 0x800000000079b4e6e3132d11800000000528655c8c86945d8000000002e3839debb8246e <|
  consChunk 288 0x8000000001b2748b5b6d297880000000004b2c5a6b9102c2800000000388ab63fb38456f <|
  consChunk 288 0x8000000001457254e3cc6fd6800000000053fdb41480c63b80000000011c10f37acff065 <|
  consChunk 288 0x8000000000153e13cf387e8f8000000000d2356a25fc37488000000000195308235f7b8a <|
  consChunk 288 0x80000000000000000e1df46980000000000b12a56d50e3bb80000000006dd1991b7db574 <|
  0x800000000001f7b3de03efaa800000000001ef020744944d80000000000000000132b4c4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7914` pass. -/
theorem node7914_first : firstCheck 7914 node7914 = true := by
  cega

/-- The fields `13` to `24` of the node `7914` pass. -/
theorem node7914_second : fieldsCheck 13 12 7914 node7914 = true := by
  cega

/-- The stored value of the node `7915`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7915 : ℕ :=
  consChunk 288 0x7fffffffffffffa606aefb497fffffffffffffa66c2819d880000000000000554de2b0d1 <|
  consChunk 288 0x7fffffffffffffc0dc2e412d8000000000000046fbccced7800000000000004f3e1f3e64 <|
  consChunk 288 0x800000000000002aad0d73a97fffffffffffffee19b62a2c800000000000003300e44df5 <|
  consChunk 288 0x7ffffffffffffff3dc4e2ad38000000000000017d0c152e47fffffffffffffdf1c90df12 <|
  consChunk 288 0x800000000000000e510ff6ab800000000000000c422a45617fffffffffffffedf0da7d21 <|
  consChunk 288 0x8000000000000005c63fb1c97ffffffffffffff38bce26e18000000000000000fe56ef4c <|
  consChunk 288 0x80000000000000004e7c49f97ffffffffffffff66cf067de8000000000000004a46422d5 <|
  consChunk 288 0x80000000000000064da70dc37ffffffffffffffdcafc059f80000000000000087bf00301 <|
  consChunk 288 0x8000000060a6d4855b82d179800000005927a30791cc4c86800000000000000280ff031f <|
  consChunk 288 0x80000000328dd45c8307c26b8000000040e9cfc29aa1bfe5800000005833fcb13da45126 <|
  consChunk 288 0x80000000035b63653439f80a800000001bd5b06a08276e3d80000000285c219e2c3ebe07 <|
  consChunk 288 0x80000000081e8231d855f98b800000000e449007ddad3cd2800000001538b91ee40dfb02 <|
  consChunk 288 0x80000000007736f6f471588f8000000005100beb3a0792ca8000000002d452dcc254a11e <|
  consChunk 288 0x8000000001aa66cf37a2e2f480000000004aeb666360a4ab800000000379a9069e6dc6a2 <|
  consChunk 288 0x80000000014277c2160c686e80000000005119c0a683002780000000011a34fb197b31ea <|
  consChunk 288 0x800000000015f96fab0467658000000000ce3c1ef60f6d32800000000019d75531ff8e24 <|
  consChunk 288 0x80000000000000000defb32580000000000b6728bca1fb8b80000000006b2f97712d3335 <|
  0x800000000001f31f8d2ee219800000000001e60a90e50ce28000000000000000012ff6f3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7915` pass. -/
theorem node7915_first : firstCheck 7915 node7915 = true := by
  cega

/-- The fields `13` to `24` of the node `7915` pass. -/
theorem node7915_second : fieldsCheck 13 12 7915 node7915 = true := by
  cega

/-- The stored value of the node `7916`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7916 : ℕ :=
  consChunk 288 0x7fffffffffffffa7a72a42917fffffffffffffa812ac1fc58000000000000053b9631f9b <|
  consChunk 288 0x7fffffffffffffc1d0bc389f8000000000000045d0bd080f800000000000004ddc2368a7 <|
  consChunk 288 0x800000000000002a2f4f16117fffffffffffffee538ae6848000000000000032504a5e3b <|
  consChunk 288 0x7ffffffffffffff3f10a15ca8000000000000017a234f7497fffffffffffffdf6c0960a6 <|
  consChunk 288 0x800000000000000e3e03eefc800000000000000c318c4ffb7fffffffffffffee0b4de2b7 <|
  consChunk 288 0x8000000000000005bede92fd7ffffffffffffff39e7b9d278000000000000000ff6a35be <|
  consChunk 288 0x80000000000000004a5b9c987ffffffffffffff67e6e7b848000000000000004963e028b <|
  consChunk 288 0x800000000000000633f979e27ffffffffffffffdc9790173800000000000000862c6c96d <|
  consChunk 288 0x800000005d8c9faac7f8ea0080000000564749be6d04408a800000000000000283ab7895 <|
  consChunk 288 0x80000000310532fde3c021e1800000003ee4a78a79ae0d39800000005567fb6e533e835c <|
  consChunk 288 0x800000000343c8ecb4e9be80800000001b0d35e17360d91b80000000272ce09bf10b02be <|
  consChunk 288 0x8000000007efefd2aa5e22ae800000000deacafbf4feeba08000000014a8b7541033caa7 <|
  consChunk 288 0x800000000074c774641a7f388000000004f78629ed39940d8000000002c517ebf6c64a07 <|
  consChunk 288 0x8000000001a2614b80b22db180000000004a9a5251aa125c80000000036a8027bd168000 <|
  consChunk 288 0x80000000013f6bc5ae1f72fc80000000004e4d1a5b63cd06800000000118326bac0c8785 <|
  consChunk 288 0x800000000016b9ac9bc339558000000000ca56213903c8fe80000000001a5bd9195e7729 <|
  consChunk 288 0x80000000000000000dc1768d80000000000bc513fb52d383800000000068a1c609f1d66c <|
  0x800000000001ee878d3f4665800000000001dd20f77d3cbe8000000000000000012d390a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7916` pass. -/
theorem node7916_first : firstCheck 7916 node7916 = true := by
  cega

/-- The fields `13` to `24` of the node `7916` pass. -/
theorem node7916_second : fieldsCheck 13 12 7916 node7916 = true := by
  cega

/-- The stored value of the node `7917`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7917 : ℕ :=
  consChunk 288 0x7fffffffffffffa9498a73de7fffffffffffffa9babc60e2800000000000005223a21a73 <|
  consChunk 288 0x7fffffffffffffc2c8f4a4a28000000000000044a2abc667800000000000004c77c899f2 <|
  consChunk 288 0x8000000000000029ad70d3597fffffffffffffee8ede1d9d80000000000000319bc9732c <|
  consChunk 288 0x7ffffffffffffff40782fa9e800000000000001770a9b2b47fffffffffffffdfbf4e7dce <|
  consChunk 288 0x800000000000000e29410cf7800000000000000c206c99457fffffffffffffee281aad16 <|
  consChunk 288 0x8000000000000005b694b7037ffffffffffffff3b20cb7da8000000000000000ffdb1ee5 <|
  consChunk 288 0x800000000000000046b3b0d37ffffffffffffff690a9d4b18000000000000004884843ce <|
  consChunk 288 0x80000000000000061a2a28c27ffffffffffffffdc899a07a80000000000000084967ab32 <|
  consChunk 288 0x800000005a829a5363505ecc80000000537632c7067c34948000000000000002859d781a <|
  consChunk 288 0x800000002f834faeb2fc8a80800000003ce917f8583c9d3e8000000052aa0a91c2a4cb5d <|
  consChunk 288 0x80000000032c778e49a4d50f800000001a47624612a6e6698000000026024e4692be0a8b <|
  consChunk 288 0x8000000007c17182586b5f0c800000000d9195cb665c790b80000000141a2ca61d33907e <|
  consChunk 288 0x800000000072662431da84e98000000004ded76657eab6ea8000000002b5d4e422777ca4 <|
  consChunk 288 0x80000000019a63b9d98464c880000000004a391f52fc0ddb80000000035b320b480ee4d5 <|
  consChunk 288 0x80000000013c4d10baa94c8f80000000004b97339c7bb8ed80000000011608c695b03e07 <|
  consChunk 288 0x8000000000177da9361a0ee48000000000c6826a39b491a780000000001adfa3bb3c23f9 <|
  consChunk 288 0x80000000000000000d93402580000000000c2bade9c5666d80000000006627762ee641ff <|
  0x800000000001e9ebd6444b3c800000000001d4455e9fa9338000000000000000012a7b10

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7917` pass. -/
theorem node7917_first : firstCheck 7917 node7917 = true := by
  cega

/-- The fields `13` to `24` of the node `7917` pass. -/
theorem node7917_second : fieldsCheck 13 12 7917 node7917 = true := by
  cega

/-- The stored value of the node `7918`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7918 : ℕ :=
  consChunk 288 0x7fffffffffffffaaed6391d37fffffffffffffab63ec14b480000000000000508d06011d <|
  consChunk 288 0x7fffffffffffffc3c486760b800000000000004371f204a4800000000000004b116fd426 <|
  consChunk 288 0x800000000000002927a98a6d7fffffffffffffeecb98e62d8000000000000030e3a438c9 <|
  consChunk 288 0x7ffffffffffffff41fac053d80000000000000173c38d90e7fffffffffffffe016382e94 <|
  consChunk 288 0x800000000000000e12cf74d8800000000000000c0ecf28ea7fffffffffffffee4732c9f0 <|
  consChunk 288 0x8000000000000005ad62f8ac7ffffffffffffff3c67cb7e18000000000000000ffa989ec <|
  consChunk 288 0x8000000000000000438790f27ffffffffffffff6a3a0d57f80000000000000047a870fad <|
  consChunk 288 0x8000000000000006004051cc7ffffffffffffffdc860ba0080000000000000082fd77cf9 <|
  consChunk 288 0x80000000578887268a77671a8000000050b421bdc132f710800000000000000286d2a606 <|
  consChunk 288 0x800000002e081aaa87859d95800000003af70508a20112fd800000004ff9fa1e41abd0aa <|
  consChunk 288 0x8000000003156f3fe515b12680000000198433cfeca3d8b08000000024dc62f1645b132f <|
  consChunk 288 0x80000000079308ecfdd0989b800000000d38f2e44f0243fb80000000138d1a728105541d <|
  consChunk 288 0x800000000070129953b8403d8000000004c6002eb21315168000000002a68a65fb921151 <|
  consChunk 288 0x8000000001926cb8ccec91d3800000000049c7b5dc8f522b80000000034bbdf40fb3e636 <|
  consChunk 288 0x800000000139198f1c22043d800000000048f73dbc3016ec800000000113b7043f57b2f8 <|
  consChunk 288 0x800000000018444661fb655f8000000000c2bf593d0179de80000000001b61ca4c7ac0e8 <|
  consChunk 288 0x80000000000000000d65116d80000000000c9a40c50cbe0b800000000063bfa18d01fa0f <|
  0x800000000001e54c617e1bd8800000000001cb77ecdc807f80000000000000000127bd0a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7918` pass. -/
theorem node7918_first : firstCheck 7918 node7918 = true := by
  cega

/-- The fields `13` to `24` of the node `7918` pass. -/
theorem node7918_second : fieldsCheck 13 12 7918 node7918 = true := by
  cega

/-- The stored value of the node `7919`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7919 : ℕ :=
  consChunk 288 0x7fffffffffffffac9233d34b7fffffffffffffad0db775c0800000000000004ef60b7493 <|
  consChunk 288 0x7fffffffffffffc4c3119f8380000000000000423ef943f58000000000000049a98cb844 <|
  consChunk 288 0x80000000000000289e3bbce97fffffffffffffef099fd9098000000000000030282a2967 <|
  consChunk 288 0x7ffffffffffffff439738da9800000000000001705039ae87fffffffffffffe070946bda <|
  consChunk 288 0x800000000000000dfabcf8a0800000000000000bfcb92f727fffffffffffffee688197d9 <|
  consChunk 288 0x8000000000000005a34d9a847ffffffffffffff3dbc2f8638000000000000000fed6c395 <|
  consChunk 288 0x800000000000000040d9613b7ffffffffffffff6b74e339580000000000000046cffcee2 <|
  consChunk 288 0x8000000000000005e64519ee7ffffffffffffffdc8d01b798000000000000008161dd49b <|
  consChunk 288 0x80000000549e0bc6faf165ca800000004e00bf1a19d8694180000000000000028749850c <|
  consChunk 288 0x800000002c9376375019b80080000000390e40993e1b2fde800000004d5780b04487d998 <|
  consChunk 288 0x8000000002feaef4703335948000000018c3a08801144dea8000000023bb0b960bf6e593 <|
  consChunk 288 0x800000000764b4baf160d26f800000000ce0dfce7d87a4e68000000013017b5f8e05c29a <|
  consChunk 288 0x80000000006dcc42168e7eb08000000004acff02a42bfbc780000000029737fe43131fe8 <|
  consChunk 288 0x80000000018a7a0da297a94880000000004945eb2a343b8980000000033c219f46587438 <|
  consChunk 288 0x800000000135ce8bce17fff88000000000466c39ebcaf04d8000000001113baf45d953d8 <|
  consChunk 288 0x8000000000190c5d401684288000000000bf0ad3cf1d1c5480000000001be1611855ce1e <|
  consChunk 288 0x80000000000000000d36ebe780000000000d10105ab5634780000000006168fd1663f6d4 <|
  0x800000000001e0a928ba83ad800000000001c2b8ca7469b480000000000000000124fefe

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7919` pass. -/
theorem node7919_first : firstCheck 7919 node7919 = true := by
  cega

/-- The fields `13` to `24` of the node `7919` pass. -/
theorem node7919_second : fieldsCheck 13 12 7919 node7919 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
