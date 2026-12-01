/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0910
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7376` to `7383` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7376` to `7383`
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

* `node7376` to `node7383`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7376_first`, `_second` to `node7383_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7376`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7376 : ℕ :=
  consChunk 288 0x7ffffffffffff3fd7d2eddc27fffffffffffea263bb18c7b8000000000001af11a1c3e2a <|
  consChunk 288 0x7ffffffffffff987a8d1b0e78000000000000584858baaa980000000000005d62cb4776b <|
  consChunk 288 0x80000000000001ff0d5aaeb97ffffffffffffeef48dc209880000000000003a24a5bdabe <|
  consChunk 288 0x7fffffffffffff790059123d800000000000026703358c7f7ffffffffffffd13a55e94ae <|
  consChunk 288 0x80000000000000c51b6705f3800000000000011f7cc999bd7fffffffffffff4038291a62 <|
  consChunk 288 0x80000000000000eaf150e07b7ffffffffffffebbab3c940f800000000000006301141d2e <|
  consChunk 288 0x800000000000004ebe7958057fffffffffffff676c9bdb12800000000000013c9fdfcbf8 <|
  consChunk 288 0x80000000000000d7500996097fffffffffffffdb7ce6383f8000000000000000da90465f <|
  consChunk 288 0x800000038f3983dd67d6818c8000000343a0790bc069e4c4800000000000002a150648aa <|
  consChunk 288 0x80000000789a9eac45fc8fc080000000afde7a62b52e52a980000001c27dd1608de5636f <|
  consChunk 288 0x80000000050d5640d1bb357a800000002cac90d75b3f92d8800000005f1caf4ee2285096 <|
  consChunk 288 0x8000000009dfe70a1db481c88000000015e1e7d6e0c21d01800000001b94f6bcb35bb5ea <|
  consChunk 288 0x8000000003187ffe3fcf6c628000000004ce6217b886c374800000000261a86e42171cce <|
  consChunk 288 0x80000000044e30c939586c78800000000021cb9be41fffe9800000000486d368f3c432f2 <|
  consChunk 288 0x800000000142c2873965471e8000000001bb0a0ac221a9ed8000000000c7a4da7a0a290f <|
  consChunk 288 0x800000000010c12f762a1b718000000001aacab8bc1f96d580000000002bc2f10f8419e1 <|
  consChunk 288 0x800000000000001f10df20ee80000000000aa1164d9a4f1f800000000159e7afec03bb51 <|
  0x80000000000b09feb17a03c180000000000b1b3c1943e0fd80000000000000002ffe62f4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7376` pass. -/
theorem node7376_first : firstCheck 7376 node7376 = true := by
  cega

/-- The fields `13` to `24` of the node `7376` pass. -/
theorem node7376_second : fieldsCheck 13 12 7376 node7376 = true := by
  cega

/-- The stored value of the node `7377`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7377 : ℕ :=
  consChunk 288 0x7ffffffffffff3fce7041a7d7fffffffffffea4ec76218e98000000000001ab2b3c5bc0d <|
  consChunk 288 0x7ffffffffffff98fd5583e2b800000000000057fc7e14ed080000000000005ddb636823c <|
  consChunk 288 0x80000000000002002aab95537ffffffffffffeed91820c4b80000000000003a802527930 <|
  consChunk 288 0x7fffffffffffff73611426f98000000000000267cc884f687ffffffffffffd1bdd26432d <|
  consChunk 288 0x80000000000000c19e758970800000000000011f844430d87fffffffffffff3d1919a1a6 <|
  consChunk 288 0x80000000000000ead6a2c4347ffffffffffffebfe9b6d849800000000000005e98de882d <|
  consChunk 288 0x800000000000004f09623a357fffffffffffff617b0b0cb7800000000000013aadcfdf53 <|
  consChunk 288 0x80000000000000d0ca01bd877fffffffffffffdfc056d577800000000000000247698b69 <|
  consChunk 288 0x800000038c12ae8210635489800000034524da941662fe71800000000000002a09a7600b <|
  consChunk 288 0x80000000781ec696a957da3380000000afd5df96077015c780000001c27053d6ec99a489 <|
  consChunk 288 0x80000000050a04d96ca5503a800000002cc4598e90587b78800000005f0ac58d1c0a7373 <|
  consChunk 288 0x8000000009ed3dcce3bb34198000000015cfca6bc69363ac800000001b74122f918b9bd5 <|
  consChunk 288 0x8000000003194f2b97ebfb1a8000000004c8bf3fca1fba58800000000263e838019fe410 <|
  consChunk 288 0x80000000044c4daf24badaa0800000000021609cc3cb3bcb80000000047c63ea8daabd18 <|
  consChunk 288 0x8000000001454cb955da242a8000000001bb9b087aae20e98000000000ca828b53981bff <|
  consChunk 288 0x800000000010557670a08c878000000001a5d2e271cc1b1f80000000002cb2fbe11a85c3 <|
  consChunk 288 0x800000000000001e68f46c8480000000000af255fae217eb800000000158c91640aaf64b <|
  0x80000000000af5493927664a80000000000b065b9a04b41f80000000000000002f7194fb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7377` pass. -/
theorem node7377_first : firstCheck 7377 node7377 = true := by
  cega

/-- The fields `13` to `24` of the node `7377` pass. -/
theorem node7377_second : fieldsCheck 13 12 7377 node7377 = true := by
  cega

/-- The stored value of the node `7378`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7378 : ℕ :=
  consChunk 288 0x7ffffffffffff3fc58c6793c7fffffffffffea765cb1efc38000000000001a752fda3b81 <|
  consChunk 288 0x7ffffffffffff997e31222bb800000000000057b434cc52f80000000000005e52c5a0a4f <|
  consChunk 288 0x80000000000002016c4faa9f7ffffffffffffeebd62d012480000000000003ad8bb2b175 <|
  consChunk 288 0x7fffffffffffff6de7f9333b800000000000026867b5b7e87ffffffffffffd23ebf14654 <|
  consChunk 288 0x80000000000000be55d1dbc3800000000000011f85d2af377fffffffffffff39e2595a30 <|
  consChunk 288 0x80000000000000ea891a37367ffffffffffffec421f0d274800000000000005a3f59f705 <|
  consChunk 288 0x800000000000004f33354bc17fffffffffffff5bb06df64f8000000000000138bb918eed <|
  consChunk 288 0x80000000000000ca51618ed07fffffffffffffe3e281dfe38000000000000003e6753984 <|
  consChunk 288 0x80000003890750e4b81032228000000346b9e3c46ba771838000000000000029d6ceeb9b <|
  consChunk 288 0x8000000077a652577064bcb380000000afd129ef28bf888080000001c26a7e4c3639c859 <|
  consChunk 288 0x800000000506f2174bdce7b9800000002cdd582a518b6d34800000005ef96d0ec6f18b6b <|
  consChunk 288 0x8000000009fab252a3f6d9d18000000015bd53a8309793e0800000001b547a8c1ac49779 <|
  consChunk 288 0x80000000031a2d0d648947a58000000004c392b116b976ae80000000026655eec65da761 <|
  consChunk 288 0x80000000044a3a19ee9a4676800000000020f4e7abbbe55780000000047208d7f611093c <|
  consChunk 288 0x800000000148115e97b7a1158000000001bc2d0a517abe5f8000000000cd5288fd6b12fc <|
  consChunk 288 0x80000000000ff12fba7dac718000000001a1061f97964b7780000000002d9d122e801b0e <|
  consChunk 288 0x800000000000001dc4fa020f80000000000b41f4a063b5418000000001577a0e35ecce27 <|
  0x80000000000ae0a7b8848dc980000000000af18f4318793580000000000000002ee5d43b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7378` pass. -/
theorem node7378_first : firstCheck 7378 node7378 = true := by
  cega

/-- The fields `13` to `24` of the node `7378` pass. -/
theorem node7378_second : fieldsCheck 13 12 7378 node7378 = true := by
  cega

/-- The stored value of the node `7379`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7379 : ℕ :=
  consChunk 288 0x7ffffffffffff3fbd68f89227fffffffffffea9d0934e7d88000000000001a3886b23fbc <|
  consChunk 288 0x7ffffffffffff99fd3dd21568000000000000576f3b014fb80000000000005ec8ca889c8 <|
  consChunk 288 0x8000000000000202cfa9578b7ffffffffffffeea180f59be80000000000003b2e689cffe <|
  consChunk 288 0x7fffffffffffff6894f20e098000000000000268d5edf9ea7ffffffffffffd2bd2481b15 <|
  consChunk 288 0x80000000000000bb4087ae6f800000000000011f813100b57fffffffffffff36964e0f69 <|
  consChunk 288 0x80000000000000ea0afd2e387ffffffffffffec85343a00c8000000000000055f566e22d <|
  consChunk 288 0x800000000000004f3d8d6a0d7fffffffffffff560df5beed8000000000000136c917ea0a <|
  consChunk 288 0x80000000000000c3e825467a7fffffffffffffe7e2a8e8eb8000000000000005b579f593 <|
  consChunk 288 0x800000038617832b995d59ae80000003485fa36719b79d9680000000000000297f10ec95 <|
  consChunk 288 0x80000000773150e7f3b1238380000000afd074267d00540a80000001c26c85d57ac787ad <|
  consChunk 288 0x8000000005041e945a481d98800000002cf7915a7bd62b8f800000005ee8b49a0fe7f869 <|
  consChunk 288 0x800000000a084296f35d7b258000000015aa8bc971346d47800000001b363621827eb507 <|
  consChunk 288 0x80000000031b1990852256f08000000004bedd6212df2d1b800000000268f17c98d6c0d0 <|
  consChunk 288 0x800000000447f69a85ce0deb80000000002088cfc98b0d8b800000000467c6d39f2a4a86 <|
  consChunk 288 0x80000000014b101e10d71c458000000001bcc0199fecbae08000000000d0131daad41704 <|
  consChunk 288 0x80000000000f94caa8e6c5ae80000000019c66513ef59ddc80000000002e806cf1761787 <|
  consChunk 288 0x800000000000001d24d5577580000000000b8f50c72b7ef3800000000155fb9a246a293c <|
  0x80000000000acc1a58d0532380000000000adcd74014ef4280000000000000002e5b2276

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7379` pass. -/
theorem node7379_first : firstCheck 7379 node7379 = true := by
  cega

/-- The fields `13` to `24` of the node `7379` pass. -/
theorem node7379_second : fieldsCheck 13 12 7379 node7379 = true := by
  cega

/-- The stored value of the node `7380`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7380 : ℕ :=
  consChunk 288 0x7ffffffffffff3fb63bf69bd7fffffffffffeac2d960156480000000000019fcb16c5382 <|
  consChunk 288 0x7ffffffffffff9a7a921e56b8000000000000572d586840f80000000000005f3d5410427 <|
  consChunk 288 0x80000000000002045287e2f47ffffffffffffee8582b52e380000000000003b813454e57 <|
  consChunk 288 0x7fffffffffffff6367b9d9ba80000000000002691898e1067ffffffffffffd33906ea258 <|
  consChunk 288 0x80000000000000b85dc56ca5800000000000011f76202c5f7fffffffffffff3337146861 <|
  consChunk 288 0x80000000000000e95ea87dbd7ffffffffffffecc7cf6eb0d8000000000000051bbe8cf4a <|
  consChunk 288 0x800000000000004f29ee05727fffffffffffff5094989e338000000000000134d65640f1 <|
  consChunk 288 0x80000000000000bd903a86037fffffffffffffebc0190c328000000000000007b24f29da <|
  consChunk 288 0x8000000383435dd946c2742e800000034a162b0933ced39c800000000000002905007154 <|
  consChunk 288 0x8000000076bfd0ac75454a1280000000afd3d75f10706a8c80000001c2769e4cd170b740 <|
  consChunk 288 0x8000000005018acafdfeff83800000002d130973c0d4a0c3800000005ed8ab20b47c8b84 <|
  consChunk 288 0x800000000a15ec9c2bcf428e8000000015977b40198c6030800000001b194a9d70a83b5a <|
  consChunk 288 0x80000000031c14a3d6f5920c8000000004baa0107b21a37a80000000026bbab78b07e413 <|
  consChunk 288 0x80000000044583e3055c0fa68000000000201cb0357951a980000000045da2558e4c01d0 <|
  consChunk 288 0x80000000014e48840b12ad0b8000000001bd5440dd06d8268000000000d2c2a8e7ebe046 <|
  consChunk 288 0x80000000000f40ac8f5f17dc800000000197f533b35f982680000000002f5c5006be329b <|
  consChunk 288 0x800000000000001c886ca92980000000000bd9d771a570fa8000000001544ee5f5b6e891 <|
  0x80000000000ab7a13d63686580000000000ac833b68b10dd80000000000000002dd18140

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7380` pass. -/
theorem node7380_first : firstCheck 7380 node7380 = true := by
  cega

/-- The fields `13` to `24` of the node `7380` pass. -/
theorem node7380_second : fieldsCheck 13 12 7380 node7380 = true := by
  cega

/-- The stored value of the node `7381`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7381 : ℕ :=
  consChunk 288 0x7ffffffffffff3fb0351ab117fffffffffffeae7d8e2482080000000000019c1a999c832 <|
  consChunk 288 0x7ffffffffffff9af641603e0800000000000056ee59dd25580000000000005fb048cebed <|
  consChunk 288 0x8000000000000205f2ef8bbd7ffffffffffffee6976825ab80000000000003bd127833b7 <|
  consChunk 288 0x7fffffffffffff5e5ff6a0018000000000000269312e4d447ffffffffffffd3b2693fd84 <|
  consChunk 288 0x80000000000000b5acc08f8d800000000000011f646798f97fffffffffffff2fc6a1e8c9 <|
  consChunk 288 0x80000000000000e886796f687ffffffffffffed09e508111800000000000004d93b94d1f <|
  consChunk 288 0x800000000000004ef9cebec27fffffffffffff4b45265a6c8000000000000132e341703f <|
  consChunk 288 0x80000000000000b74b7b77e67fffffffffffffef7a35add08000000000000009dad39caa <|
  consChunk 288 0x80000003808aefa4ee66edcd800000034bdd85ddfd5d0e7b80000000000000286b25442f <|
  consChunk 288 0x800000007651dcd99a2feeb280000000afdb67dad281236c80000001c288f3faec0b3d0c <|
  consChunk 288 0x8000000004ff36f4271c2090800000002d2fc33c5e2060ca800000005ec95d83481d1028 <|
  consChunk 288 0x800000000a23ae0b7f0d325880000000158429ef72cccd93800000001afdbc3d83abfa28 <|
  consChunk 288 0x80000000031d1e344b9b0b838000000004b6db136b043e8880000000026eb14cb8c41d43 <|
  consChunk 288 0x800000000442e2a93a4ae34d80000000001fb0e838211fb88000000004539f7efdac87ac <|
  consChunk 288 0x800000000151b9f30fc3c5e88000000001bde987c3c089748000000000d55f92333b7b55 <|
  consChunk 288 0x80000000000ef52f1af992eb800000000193b455465e3ead800000000030300d0ec45a9a <|
  consChunk 288 0x800000000000001befa6f3d380000000000c2104483b5af0800000000152753dd45ac3b6 <|
  0x80000000000aa33c83ad6c3780000000000ab3a4c60532ad80000000000000002d48f203

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7381` pass. -/
theorem node7381_first : firstCheck 7381 node7381 = true := by
  cega

/-- The fields `13` to `24` of the node `7381` pass. -/
theorem node7381_second : fieldsCheck 13 12 7381 node7381 = true := by
  cega

/-- The stored value of the node `7382`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7382 : ℕ :=
  consChunk 288 0x7ffffffffffff3fab8343a4f7fffffffffffeb0c12fee6e9800000000000198768e95e15 <|
  consChunk 288 0x7ffffffffffff9b705ffcbf2800000000000056b20cdab5d800000000000060218f2d2f4 <|
  consChunk 288 0x8000000000000207aee050b67ffffffffffffee4d6a7cc2680000000000003c1e49ed081 <|
  consChunk 288 0x7fffffffffffff597d539ada8000000000000269210de16d7ffffffffffffd429503f9bc <|
  consChunk 288 0x80000000000000b32c9933e3800000000000011f4bd64fe07fffffffffffff2c46e800b2 <|
  consChunk 288 0x80000000000000e784b6cb687ffffffffffffed4b6a4483e80000000000000497d9aa034 <|
  consChunk 288 0x800000000000004eaea750877fffffffffffff46205d5d1a8000000000000130efd1272c <|
  consChunk 288 0x80000000000000b11ba9c2737ffffffffffffff3108387db800000000000000c2ce3c7ba <|
  consChunk 288 0x800000037dee352d57ba01ea800000034db5b0e33fef39168000000000000027b3f17299 <|
  consChunk 288 0x8000000075e77b7e954957b080000000afe732a969c4065880000001c2a3a6ae578f7cf4 <|
  consChunk 288 0x8000000004fd22f26298d055800000002d4dbf06823235d6800000005ebad4bde053a6a4 <|
  consChunk 288 0x800000000a3183e6b7aa7c038000000015709e8fc5716857800000001ae38d4951b00994 <|
  consChunk 288 0x80000000031e3629716205488000000004b38e41027ac552800000000271d4b135fc6d62 <|
  consChunk 288 0x800000000440138e589b4d9080000000001f45d718780839800000000449c1fcac16af9f <|
  consChunk 288 0x8000000001556398804148ce8000000001be7ff00bc989608000000000d7e83bcf24cdd0 <|
  consChunk 288 0x80000000000eb29e9e22650180000000018fa5121d339b30800000000030fb05db601c22 <|
  consChunk 288 0x800000000000001b5a6bee3880000000000c64614023e80d8000000001507005ea4c0892 <|
  0x80000000000a9288e835e65480000000000aa310956fd98c80000000000000002cc175ff

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7382` pass. -/
theorem node7382_first : firstCheck 7382 node7382 = true := by
  cega

/-- The fields `13` to `24` of the node `7382` pass. -/
theorem node7382_second : fieldsCheck 13 12 7382 node7382 = true := by
  cega

/-- The stored value of the node `7383`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7383 : ℕ :=
  consChunk 288 0x7ffffffffffff3fa858e23b27fffffffffffeb2f92d8f09f800000000000194de8e1972b <|
  consChunk 288 0x7ffffffffffff9be906d54ce800000000000056783bc9746800000000000060910974925 <|
  consChunk 288 0x800000000000020984279e037ffffffffffffee316d8dc4080000000000003c689edc35f <|
  consChunk 288 0x7fffffffffffff54bf9695858000000000000268e95e8dc47ffffffffffffd49dc4f35b1 <|
  consChunk 288 0x80000000000000b0dc43445a800000000000011f2c43e0817fffffffffffff28b9f0a6a6 <|
  consChunk 288 0x80000000000000e65b7e42647ffffffffffffed8c561219e80000000000000457a2d2b18 <|
  consChunk 288 0x800000000000004e49f913177fffffffffffff4126fc0694800000000000012efc00da48 <|
  consChunk 288 0x80000000000000ab026a5cb07ffffffffffffff682b151b5800000000000000ea6523667 <|
  consChunk 288 0x800000037b6d1459e3eca1aa800000034f9e95fe83dcfbd18000000000000026e1b8d649 <|
  consChunk 288 0x800000007580aca2e4cd30bb80000000aff73cd4e3f0c2ca80000001c2c6c755c53ca234 <|
  consChunk 288 0x8000000004fb4e4e84674f01800000002d6cfa4ad5403112800000005ead14e50a5789e7 <|
  consChunk 288 0x800000000a3f6a5d2294f0a280000000155cde561bf13981800000001acabdf2a4056344 <|
  consChunk 288 0x80000000031f5c63369b8c2f8000000004b0b8ed55e8ad6b800000000275241c26a54a97 <|
  consChunk 288 0x80000000043d17113fd3049d80000000001edbd85300b6e58000000004400cfe34a38dc6 <|
  consChunk 288 0x8000000001594466e1c021808000000001bf17736c05a7a18000000000da5af932419bd1 <|
  consChunk 288 0x80000000000e79388a48806180000000018bc8960b844b53800000000031bcadf9799b29 <|
  consChunk 288 0x800000000000001ac8a4035480000000000ca38600bae49980000000014e40b4bc53ad57 <|
  0x80000000000a82f4c2a16e0180000000000a9353087200a780000000000000002c3b0e4e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7383` pass. -/
theorem node7383_first : firstCheck 7383 node7383 = true := by
  cega

/-- The fields `13` to `24` of the node `7383` pass. -/
theorem node7383_second : fieldsCheck 13 12 7383 node7383 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
