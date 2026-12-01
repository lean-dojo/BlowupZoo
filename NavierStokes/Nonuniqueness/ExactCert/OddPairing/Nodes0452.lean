/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0440
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3616` to `3623` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3616` to `3623`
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

* `node3616` to `node3623`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3616_first`, `_second` to `node3623_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3616`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3616 : ℕ :=
  consChunk 288 0x800000000000045bc5f8171d80000000000004f922b93e357ffffffffffffb0e6efbdeb8 <|
  consChunk 288 0x80000000000001dff261273f7ffffffffffffd8ae50e9e807ffffffffffffcb8d0687518 <|
  consChunk 288 0x7ffffffffffffed3d6cc877c8000000000000077c3eaa8fb7ffffffffffffe9bae62b14e <|
  consChunk 288 0x80000000000000625afb2fc07fffffffffffff4bc6bb577680000000000000f32d1c261c <|
  consChunk 288 0x7fffffffffffff8e0d2765fb7fffffffffffff9d015b88ca800000000000008121c74436 <|
  consChunk 288 0x7fffffffffffffdbcc90aa228000000000000067722c7180800000000000001bf9775dd9 <|
  consChunk 288 0x7ffffffffffffff9ccd518ca80000000000000416441a5827fffffffffffffc1a5563442 <|
  consChunk 288 0x7fffffffffffffc5e07d1e117ffffffffffffffe5cc3cad77fffffffffffffb97ed31f13 <|
  consChunk 288 0x800000065089458d5b8f4177800000066d9da800ad93699f8000000000000004daf51a43 <|
  consChunk 288 0x80000001506cc59fd6d54052800000026f0e141f3fe1c15380000004945ff6f3f6439662 <|
  consChunk 288 0x800000000c27aed25e841c1e800000006d195c33d7be79bb80000000c21994075f6578b3 <|
  consChunk 288 0x800000001cec2e2b1e54e7f980000000350421fd8536ee89800000004fc5391aabc177d7 <|
  consChunk 288 0x800000000958005ff08f4714800000000e6436983bbb2cf380000000087627df870eb136 <|
  consChunk 288 0x8000000008cba7625a7b4d178000000000da6a4d564bf575800000000aff383e8079512f <|
  consChunk 288 0x8000000003be721d84b9b2548000000003380ef6b38e9cec80000000012a223cd2a7849b <|
  consChunk 288 0x8000000000162a7049a76e6b8000000004cfdcfed5bb742980000000003141a5f559943c <|
  consChunk 288 0x800000000000000048ab8e8a80000000000a1e882adcc622800000000334612448cf509a <|
  0x80000000000c420b17653b3380000000000c432173255e78800000000000000003373cac

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3616` pass. -/
theorem node3616_first : firstCheck 3616 node3616 = true := by
  cega

/-- The fields `13` to `24` of the node `3616` pass. -/
theorem node3616_second : fieldsCheck 13 12 3616 node3616 = true := by
  cega

/-- The stored value of the node `3617`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3617 : ℕ :=
  consChunk 288 0x80000000000004505c38b58b80000000000004ea7bb0caa77ffffffffffffb1dcebe64fb <|
  consChunk 288 0x80000000000001dc3fbc37617ffffffffffffd8fbfa439687ffffffffffffcc02f3e08ab <|
  consChunk 288 0x7ffffffffffffed6f370ae9f80000000000000769cd983577ffffffffffffe9ed31239c4 <|
  consChunk 288 0x8000000000000061ad9496387fffffffffffff4d6b15b98080000000000000f0a982835d <|
  consChunk 288 0x7fffffffffffff8ebfb215ba7fffffffffffff9e07180bbc80000000000000803f5abe00 <|
  consChunk 288 0x7fffffffffffffdc43bafa1d8000000000000066c81809a5800000000000001bdff262ae <|
  consChunk 288 0x7ffffffffffffff9cdb9a44880000000000000408ccd2b637fffffffffffffc208c287c3 <|
  consChunk 288 0x7fffffffffffffc67d6953807ffffffffffffffe797cda397fffffffffffffba74d0d2a5 <|
  consChunk 288 0x800000065048b4d770d919d5800000066c9fc4d83de7705780000000000000049e3e155f <|
  consChunk 288 0x8000000151aa1a07c99f97d280000002709d1aaec4ac60e780000004957ae7d5fc862663 <|
  consChunk 288 0x800000000c2864bd2bcbf033800000006d3696d1cc8ae6b480000000c2bcec77b6b1e6e6 <|
  consChunk 288 0x800000001d03ce14a1b87beb800000003502de68c3fc54f4800000004faf3d2e3c2a5537 <|
  consChunk 288 0x800000000958500043132a66800000000e7e32a5542fc58c8000000008830866131e7368 <|
  consChunk 288 0x8000000008d4052cdecb328c8000000000db5ab881707e2f800000000b0f77ceead4f5fd <|
  consChunk 288 0x8000000003b6b8da1f0d639380000000033d178ac28786048000000001276f58c10a1c21 <|
  consChunk 288 0x800000000016a2f557cd856e8000000004cac6e736882e088000000000313198a02ed22d <|
  consChunk 288 0x800000000000000047aee619800000000009a7ea7089894380000000033706fe934c1b6c <|
  0x80000000000c3ee15a55193c80000000000c3ff2379943be80000000000000000337cb2e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3617` pass. -/
theorem node3617_first : firstCheck 3617 node3617 = true := by
  cega

/-- The fields `13` to `24` of the node `3617` pass. -/
theorem node3617_second : fieldsCheck 13 12 3617 node3617 = true := by
  cega

/-- The stored value of the node `3618`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3618 : ℕ :=
  consChunk 288 0x8000000000000444ed89b2bf80000000000004dbd4ed8d6f7ffffffffffffb2d2befd5f6 <|
  consChunk 288 0x80000000000001d8895884547ffffffffffffd94a2146e0e7ffffffffffffcc79661f9f6 <|
  consChunk 288 0x7ffffffffffffeda0e3f2df480000000000000757687f60a7ffffffffffffea1f70bd392 <|
  consChunk 288 0x8000000000000060fcff35b17fffffffffffff4f132fc7d080000000000000ee24af9bde <|
  consChunk 288 0x7fffffffffffff8f736a496c7fffffffffffff9f0ddaf68f800000000000007f5967bea3 <|
  consChunk 288 0x7fffffffffffffdcb7fd5c7980000000000000661ea574aa800000000000001bc4ae8886 <|
  consChunk 288 0x7ffffffffffffff9ce17a322800000000000003fb864a5517fffffffffffffc26baf6b5a <|
  consChunk 288 0x7fffffffffffffc71dd443e67ffffffffffffffe94264d927fffffffffffffbb6a98adcd <|
  consChunk 288 0x8000000650008ea10d787496800000066b9b7f3ecb595b9f80000000000000046393f3fc <|
  consChunk 288 0x8000000152e6f8cad67455b1800000027228a5feef952d2480000004968ec24bbe5e387c <|
  consChunk 288 0x800000000c292e7ba1011f3e800000006d54a8f5614d7fdb80000000c361438aa813b718 <|
  consChunk 288 0x800000001d1aab40496f51108000000035007c392d7e19de800000004f990ea5a80342ea <|
  consChunk 288 0x8000000009587ff9a07e2f40800000000e984761c029ff7f80000000088fc355203684e0 <|
  consChunk 288 0x8000000008dca9e1f7e272268000000000dc35e70679b631800000000b2020ae613e2f5c <|
  consChunk 288 0x8000000003af1412b16f2e5080000000034235f57a8c5295800000000124e58bfc31a4e7 <|
  consChunk 288 0x8000000000171b83ca51df528000000004c566cfcf24e2a180000000003122b07756a71a <|
  consChunk 288 0x800000000000000046b7db87800000000009417187c5a2c88000000003396bbe43776755 <|
  0x80000000000c3bb0738c2aca80000000000c3cbbdec185ac800000000000000003384afc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3618` pass. -/
theorem node3618_first : firstCheck 3618 node3618 = true := by
  cega

/-- The fields `13` to `24` of the node `3618` pass. -/
theorem node3618_second : fieldsCheck 13 12 3618 node3618 = true := by
  cega

/-- The stored value of the node `3619`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3619 : ℕ :=
  consChunk 288 0x80000000000004397a8b38d480000000000004cd2f121fb27ffffffffffffb3c85f3499c <|
  consChunk 288 0x80000000000001d4cf847c5e7ffffffffffffd998bf163f17ffffffffffffccf0549b2e4 <|
  consChunk 288 0x7ffffffffffffedd26ee1d1d8000000000000074510b7e667ffffffffffffea51a13a45b <|
  consChunk 288 0x8000000000000060495ed0c57fffffffffffff50bec3a94f80000000000000eb9efb9a5f <|
  consChunk 288 0x7fffffffffffff90285113247fffffffffffffa01598333f800000000000007e7008c543 <|
  consChunk 288 0x7fffffffffffffdd29584fd0800000000000006575d25615800000000000001ba7b708b0 <|
  consChunk 288 0x7ffffffffffffff9ce098039800000000000003ee72a8fd37fffffffffffffc2ce1b5eb0 <|
  consChunk 288 0x7fffffffffffffc7c1918edd7ffffffffffffffeace03e467fffffffffffffbc5fed2403 <|
  consChunk 288 0x800000064fb07c8c625ad922800000066a9084957f08aff380000000000000042aee97d0 <|
  consChunk 288 0x8000000154233de5f51690d58000000273b08127ffa73d3c80000004979b3b52a8fa10c5 <|
  consChunk 288 0x800000000c2a0b2344ee627f800000006d738887c24472f280000000c40683a179b56e2e <|
  consChunk 288 0x800000001d30bd20800925ec8000000034fcf6abb203a8fb800000004f82a99816594704 <|
  consChunk 288 0x80000000095890edaf86c5d7800000000eb26d4f829adda180000000089c549ac350709c <|
  consChunk 288 0x8000000008e5953d9860b9ed8000000000dcfbd3d4dc1398800000000b312f415e4ddc5b <|
  consChunk 288 0x8000000003a786af18d71a1f8000000003476a3d49c92d8180000000012284896ee4b9bf <|
  consChunk 288 0x8000000000179395b4b839288000000004bfbf14937eeb5e800000000031154943a30cf9 <|
  consChunk 288 0x800000000000000045c6537e800000000008eabf5e00b88580000000033b8cdf5757b2cc <|
  0x80000000000c3878140551a680000000000c397e1982223080000000000000000338bc1c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3619` pass. -/
theorem node3619_first : firstCheck 3619 node3619 = true := by
  cega

/-- The fields `13` to `24` of the node `3619` pass. -/
theorem node3619_second : fieldsCheck 13 12 3619 node3619 = true := by
  cega

/-- The stored value of the node `3620`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3620 : ℕ :=
  consChunk 288 0x800000000000042e03a19cf780000000000004be8a8251d97ffffffffffffb4bdc67e6ff <|
  consChunk 288 0x80000000000001d1126586417ffffffffffffd9e7cfab9877ffffffffffffcd67b9e18b3 <|
  consChunk 288 0x7ffffffffffffee03d53b83f80000000000000732c6d4cc87ffffffffffffea83c10efad <|
  consChunk 288 0x800000000000005f92cafa0c7fffffffffffff526d9ffb0d80000000000000e918a365e4 <|
  consChunk 288 0x7fffffffffffff90de75d1be7fffffffffffffa11e462cf5800000000000007d83483a9a <|
  consChunk 288 0x7fffffffffffffdd97d713c38000000000000064cd91d02f800000000000001b891b444d <|
  consChunk 288 0x7ffffffffffffff9cda5b13d800000000000003e1934c0347fffffffffffffc33007f1a4 <|
  consChunk 288 0x7fffffffffffffc86878de447ffffffffffffffec3c76bc07fffffffffffffbd5499997b <|
  consChunk 288 0x800000064f581cc74e139eac80000006697e77955b39d2768000000000000003f447503d <|
  consChunk 288 0x80000001555ec052224bd2608000000275347046664c8d7a80000004989ffdedf7a3767e <|
  consChunk 288 0x800000000c2af980b886f304800000006d932915e69b89ea80000000c4ac93724917be97 <|
  consChunk 288 0x800000001d45fa807bea6bfc8000000034f847df49479d94800000004f6c085535092d6c <|
  consChunk 288 0x800000000958838929289b94800000000ecc9c51ff9282a08000000008a8b7ddfe3f83db <|
  consChunk 288 0x8000000008eec6ba20cd532b8000000000ddac9175cbce96800000000b429f6aa9706841 <|
  consChunk 288 0x8000000003a0136058ef9b0780000000034cb46718c9533a8000000001204be9b4a9cf6e <|
  consChunk 288 0x8000000000180ab12c2114e38000000004b9d226c8c9135d80000000003109c306c3b47e <|
  consChunk 288 0x800000000000000044da3318800000000008a366e90056ed80000000033d67fc63352d70 <|
  0x80000000000c3537df541e4480000000000c36388b57fbea800000000000000003391ea0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3620` pass. -/
theorem node3620_first : firstCheck 3620 node3620 = true := by
  cega

/-- The fields `13` to `24` of the node `3620` pass. -/
theorem node3620_second : fieldsCheck 13 12 3620 node3620 = true := by
  cega

/-- The stored value of the node `3621`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3621 : ℕ :=
  consChunk 288 0x800000000000042288e84a9380000000000004afe755444a7ffffffffffffb5b2f362432 <|
  consChunk 288 0x80000000000001cd51ef4e977ffffffffffffda37527453f7ffffffffffffcddf946b089 <|
  consChunk 288 0x7ffffffffffffee3516cc329800000000000007208a7c35e7ffffffffffffeab5d15546e <|
  consChunk 288 0x800000000000005ed94c906e7fffffffffffff541fabf97080000000000000e691c346c6 <|
  consChunk 288 0x7fffffffffffff9195f9278d7fffffffffffffa227de8ab0800000000000007c931d0900 <|
  consChunk 288 0x7fffffffffffffde03915d2a800000000000006425ca5d74800000000000001b68ef5715 <|
  consChunk 288 0x7ffffffffffffff9ccfe503e800000000000003d4e8a52227fffffffffffffc3917aa792 <|
  consChunk 288 0x7fffffffffffffc91267581f7ffffffffffffffed8f4a6d37fffffffffffffbe48743ea0 <|
  consChunk 288 0x800000064ef7195b1f258ae4800000066865072c528dd2018000000000000003bf9953d6 <|
  consChunk 288 0x800000015699594f4b12f4a58000000276b43bd27f49a77680000004999cbdc3994e5162 <|
  consChunk 288 0x800000000c2bf880284fb4d8800000006db37f4162d3c4dd80000000c5535b23428f80e0 <|
  consChunk 288 0x800000001d5a5aceef1a7b8a8000000034f26af8ff396817800000004f5526475a8baa1d <|
  consChunk 288 0x800000000958587a9909bc51800000000ee6cc6fbb84c58c8000000008b4e8ed2be681f4 <|
  consChunk 288 0x8000000008f83dca049dff6b8000000000de483db28d0792800000000b546d1025eaca33 <|
  consChunk 288 0x800000000398bcd4f51c55a280000000035214739dca42bd80000000011e3b4dc5da60fb <|
  consChunk 288 0x80000000001880669ee25ad68000000004b3a2b026d35412800000000031007d4fe0a88c <|
  consChunk 288 0x800000000000000043f35fdb8000000000086aeb5969138b80000000033efae0d52fb7ea <|
  0x80000000000c31ef84e6948680000000000c32eae39aa4d78000000000000000033972a0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3621` pass. -/
theorem node3621_first : firstCheck 3621 node3621 = true := by
  cega

/-- The fields `13` to `24` of the node `3621` pass. -/
theorem node3621_second : fieldsCheck 13 12 3621 node3621 = true := by
  cega

/-- The stored value of the node `3622`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3622 : ℕ :=
  consChunk 288 0x80000000000004170a34797b80000000000004a1455823707ffffffffffffb6a7e8d214a <|
  consChunk 288 0x80000000000001c98de5ea3c7ffffffffffffda874a2d5ab7ffffffffffffce57e673369 <|
  consChunk 288 0x7ffffffffffffee6635abe9a8000000000000070e5a723d97ffffffffffffeae7d5ae4cd <|
  consChunk 288 0x800000000000005e1cde89187fffffffffffff55d4e6447d80000000000000e40a58789d <|
  consChunk 288 0x7fffffffffffff924f0c04bf7fffffffffffffa3325e3754800000000000007b9f6bb1de <|
  consChunk 288 0x7fffffffffffffde6caa90ba80000000000000637e565dae800000000000001b474b9fb8 <|
  consChunk 288 0x7ffffffffffffff9cc2177db800000000000003c872450057fffffffffffffc3f27d00f4 <|
  consChunk 288 0x7fffffffffffffc9bf3f916c7ffffffffffffffeec7d1f1f7fffffffffffffbf3b5dce6a <|
  consChunk 288 0x800000064e8d3d0cb14a2a2880000006674402cf86e18e7c80000000000000038ce181ec <|
  consChunk 288 0x8000000157d2eb40eb9b7a6180000002782fbb24283a8911800000049a9148014f7ce7ca <|
  consChunk 288 0x800000000c2d078ec4f71a19800000006dd483f5aa32cbe280000000c5fac91c0bd8fb24 <|
  consChunk 288 0x800000001d6dd7511e124c378000000034eb5e1c47aec3e5800000004f3e02997ecf99bb <|
  consChunk 288 0x8000000009581069a057c6ae800000000f00f68aa7f5c72c8000000008c0e42657ae5126 <|
  consChunk 288 0x800000000901fa0fbf5530288000000000decef4cf3f546c800000000b66949a1622dca5 <|
  consChunk 288 0x80000000039185e7cc54052a8000000003578a5ceb03219380000000011c527d7c857309 <|
  consChunk 288 0x800000000018f44fa1ab9cdf8000000004ad33b19faf07bf800000000030f9d2815039ed <|
  consChunk 288 0x80000000000000004311bfb480000000000840c03d25ec758000000003404399cb800827 <|
  0x80000000000c2e9ecd2db5c580000000000c2f94eaa4ec8a80000000000000000339b83a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3622` pass. -/
theorem node3622_first : firstCheck 3622 node3622 = true := by
  cega

/-- The fields `13` to `24` of the node `3622` pass. -/
theorem node3622_second : fieldsCheck 13 12 3622 node3622 = true := by
  cega

/-- The stored value of the node `3623`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3623 : ℕ :=
  consChunk 288 0x800000000000040b87270bea8000000000000492a420e2797ffffffffffffb79cad0bcb3 <|
  consChunk 288 0x80000000000001c5c5ea4cf27ffffffffffffdad7bc078ad7ffffffffffffced0b5023a4 <|
  consChunk 288 0x7ffffffffffffee9735a5b52800000000000006fc34d43417ffffffffffffeb19d398b48 <|
  consChunk 288 0x800000000000005d5d71d60c7fffffffffffff578d5e8b9a80000000000000e182494930 <|
  consChunk 288 0x7fffffffffffff9309eafd437fffffffffffffa43dc4b4b3800000000000007aa80b9e5a <|
  consChunk 288 0x7fffffffffffffded34eaef88000000000000062d7073850800000000000001b244b5855 <|
  consChunk 288 0x7ffffffffffffff9cb1a4a97800000000000003bc2f0efa57fffffffffffffc4531ba8e7 <|
  consChunk 288 0x7fffffffffffffca6ee80b4d7ffffffffffffffefe737b307fffffffffffffc02d3f436c <|
  consChunk 288 0x800000064e1a8126f3e00c6180000006661b67bbfb23e7e080000000000000035c1d7f1e <|
  consChunk 288 0x80000001590b6694a6e613388000000279a6dbc9d70a20ce800000049b7d8ec62f26fb68 <|
  consChunk 288 0x800000000c2e26dfa291d300800000006df636abc1200e6c80000000c6a2d57af7fbdd74 <|
  consChunk 288 0x800000001d806bf9f57878a38000000034e323c746f2828d800000004f26a20aba68c56b <|
  consChunk 288 0x800000000957abf049bf61b2800000000f1b14e5de4e61838000000008cca6c2558808ff <|
  consChunk 288 0x80000000090bfb8793b714b18000000000df40c737ce9d09800000000b79135051d75343 <|
  consChunk 288 0x80000000038a71bf06300bdd80000000035d1614bd7ddfe080000000011a917b85f0e98f <|
  consChunk 288 0x800000000019660e726564a58000000004a68896737286ed800000000030f613e653eca5 <|
  consChunk 288 0x8000000000000000423538f9800000000008244ac3cf555780000000034140822d1399f9 <|
  0x80000000000c2b45ab83131f80000000000c2c3693ba742680000000000000000339ef8d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3623` pass. -/
theorem node3623_first : firstCheck 3623 node3623 = true := by
  cega

/-- The fields `13` to `24` of the node `3623` pass. -/
theorem node3623_second : fieldsCheck 13 12 3623 node3623 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
