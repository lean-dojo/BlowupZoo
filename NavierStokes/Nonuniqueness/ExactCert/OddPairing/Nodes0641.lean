/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0629
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5128` to `5135` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5128` to `5135`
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

* `node5128` to `node5135`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5128_first`, `_second` to `node5135_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5128`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5128 : ℕ :=
  consChunk 288 0x8000000000000115110804d8800000000000045fcd1419a07ffffffffffffa7d6699d77e <|
  consChunk 288 0x800000000000008abef367807ffffffffffffedd4690aed87ffffffffffffeddbb950fc1 <|
  consChunk 288 0x7fffffffffffffb48b513aeb80000000000000403187f8de7fffffffffffff44923d0147 <|
  consChunk 288 0x80000000000000367cfd04f17ffffffffffffff245ca223d80000000000000867b13b3f3 <|
  consChunk 288 0x800000000000000142e121c17fffffffffffffd5b5f9a97280000000000000565e748bb7 <|
  consChunk 288 0x7fffffffffffffdb82e4d5d0800000000000004176fdc1ba7ffffffffffffffea0c76576 <|
  consChunk 288 0x80000000000000073e02ae867ffffffffffffffa6c47553f7fffffffffffffe38128fde0 <|
  consChunk 288 0x7fffffffffffffffa403a0757ffffffffffffff9a94c62167fffffffffffffcc98328fd6 <|
  consChunk 288 0x80000000002bf5ac841896aa800000000418b40453cc74f6800000000000000a617f15fe <|
  consChunk 288 0x80000000000275c2e5bb788a800000000002de964bf2dcbc80000000000529d085ef9454 <|
  consChunk 288 0x800000000000fe7b4b85222c8000000000024272f949bc5e800000000000f5bd90aaa59e <|
  consChunk 288 0x8000000000007b513fff9760800000000001074571f792638000000000006052c66649ef <|
  consChunk 288 0x80000000000010f15ec114c9800000000000f95993d7b5318000000000003e703b7624c2 <|
  consChunk 288 0x800000000000522194f3f3458000000000000a2503f76995800000000000b02e93767d56 <|
  consChunk 288 0x800000000000854ab8f2bf478000000000000d9f919aec178000000000006e961ad4a607 <|
  consChunk 288 0x8000000000000930ab0114218000000000005d99aa5ad95780000000000016af68ed89e6 <|
  consChunk 288 0x8000000000000081678a12688000000000002a66ad18c3d08000000000003062862d1d1c <|
  0x800000000001049ba4c79941800000000000bf559ab21f74800000000000000091ee734a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5128` pass. -/
theorem node5128_first : firstCheck 5128 node5128 = true := by
  cega

/-- The fields `13` to `24` of the node `5128` pass. -/
theorem node5128_second : fieldsCheck 13 12 5128 node5128 = true := by
  cega

/-- The stored value of the node `5129`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5129 : ℕ :=
  consChunk 288 0x800000000000010dedbf054b80000000000004433d08f7557ffffffffffffa9d6ad06a61 <|
  consChunk 288 0x800000000000008756e734b57ffffffffffffee4bf303e857ffffffffffffee4f99cc19a <|
  consChunk 288 0x7fffffffffffffb667cda139800000000000003ec2600c367fffffffffffff4976168ce1 <|
  consChunk 288 0x80000000000000354238fa837ffffffffffffff2a02f8502800000000000008307e94026 <|
  consChunk 288 0x80000000000000013753309d7fffffffffffffd6c1d0a251800000000000005415240c4b <|
  consChunk 288 0x7fffffffffffffdc86fb1529800000000000003fddc810027ffffffffffffffe8da34bc7 <|
  consChunk 288 0x800000000000000720d934677ffffffffffffffa92a6c2f17fffffffffffffe43c7c9d1c <|
  consChunk 288 0x7fffffffffffffffaac4dd0e7ffffffffffffff9c0cfe25a7fffffffffffffcde0dd29e8 <|
  consChunk 288 0x80000000002b9b979642a03e80000000041224057beb1a6c800000000000000a1de50804 <|
  consChunk 288 0x8000000000025ebd281c4cf0800000000002d5bad2bf2790800000000004f93992b78134 <|
  consChunk 288 0x800000000000f7d19691a37a8000000000022eb87738affc800000000000f1b62f171dec <|
  consChunk 288 0x800000000000779dd6d04b35800000000000fdce9d4ce5488000000000005ecbeb1464ae <|
  consChunk 288 0x800000000000107ca9a9ab53800000000000f07854090b628000000000003bdd1be5fb2e <|
  consChunk 288 0x8000000000004fcecb44581f80000000000009a4ce7ced2f800000000000aad34e685880 <|
  consChunk 288 0x80000000000081522225354c8000000000000d49ef0c37728000000000006a79cb556cab <|
  consChunk 288 0x80000000000008aab9481f018000000000005ad5df7da5f0800000000000162f8466c535 <|
  consChunk 288 0x800000000000007e24c3569180000000000028be733140908000000000002f01b2472cb2 <|
  0x800000000001040ce646d931800000000000bdecdbd7fa27800000000000000090e7a3cf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5129` pass. -/
theorem node5129_first : firstCheck 5129 node5129 = true := by
  cega

/-- The fields `13` to `24` of the node `5129` pass. -/
theorem node5129_second : fieldsCheck 13 12 5129 node5129 = true := by
  cega

/-- The stored value of the node `5130`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5130 : ℕ :=
  consChunk 288 0x8000000000000106fc62969b800000000000042783e066647ffffffffffffabc97a96d4b <|
  consChunk 288 0x80000000000000840752ef297ffffffffffffeec02cba96c7ffffffffffffeec02a09a83 <|
  consChunk 288 0x7fffffffffffffb8370ffd12800000000000003d5d896bea7fffffffffffff4e37ee3b2c <|
  consChunk 288 0x80000000000000340df417227ffffffffffffff2f6dfe96f800000000000007fabe0f777 <|
  consChunk 288 0x80000000000000012aceddb07fffffffffffffd7c643e1078000000000000051db207af3 <|
  consChunk 288 0x7fffffffffffffdd848489db800000000000003e4e628ce57ffffffffffffffe7c98f8d3 <|
  consChunk 288 0x800000000000000702dff7e17ffffffffffffffab92125517fffffffffffffe4f2779220 <|
  consChunk 288 0x7fffffffffffffffb01525fe7ffffffffffffff9d7ecbe737fffffffffffffcf21ba0b27 <|
  consChunk 288 0x80000000002b421a1c20c6ee80000000040b9ac95fb2655c8000000000000009dbedceb7 <|
  consChunk 288 0x80000000000248a3169d96fd800000000002cd00b8370220800000000004ca9965e53027 <|
  consChunk 288 0x800000000000f154961c4c3d8000000000021bbaa0cd5aaa800000000000edc2a6f2489b <|
  consChunk 288 0x80000000000073fca01279a4800000000000f4b3d290de118000000000005d4b7f992475 <|
  consChunk 288 0x800000000000100ab3edfa9d800000000000e7e8e1333bb480000000000039638a1fcce7 <|
  consChunk 288 0x8000000000004d8a36a654b4800000000000092af05a66d7800000000000a59386648bb0 <|
  consChunk 288 0x8000000000007d6cbee5e56f8000000000000cf6368e333280000000000066834101bb8e <|
  consChunk 288 0x800000000000082c3502e2c5800000000000582326c7d61780000000000015b1991fd6ce <|
  consChunk 288 0x800000000000007afa2e316e80000000000027257578fb408000000000002da71a9c56a5 <|
  0x800000000001037e2da003a2800000000000bc88843e3fc280000000000000008fe3b484

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5130` pass. -/
theorem node5130_first : firstCheck 5130 node5130 = true := by
  cega

/-- The fields `13` to `24` of the node `5130` pass. -/
theorem node5130_second : fieldsCheck 13 12 5130 node5130 = true := by
  cega

/-- The stored value of the node `5131`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5131 : ℕ :=
  consChunk 288 0x80000000000001003ae41e27800000000000040c99d834887ffffffffffffadaf4383587 <|
  consChunk 288 0x8000000000000080cf0584217ffffffffffffef31380c4167ffffffffffffef2d8d82911 <|
  consChunk 288 0x7fffffffffffffb9f9d7496f800000000000003c028419797fffffffffffff52d92ff5a3 <|
  consChunk 288 0x8000000000000032dfe635237ffffffffffffff34a416e82800000000000007c65fa930e <|
  consChunk 288 0x80000000000000011d980d397fffffffffffffd8c38cc022800000000000004fafc1b969 <|
  consChunk 288 0x7fffffffffffffde7bccdffc800000000000003cc87195317ffffffffffffffe6d9febdc <|
  consChunk 288 0x8000000000000006e41b11dc7ffffffffffffffadf85a61c7fffffffffffffe5a341e2de <|
  consChunk 288 0x7fffffffffffffffb416d43a7ffffffffffffff9ee94b8b17fffffffffffffd05b0a61cc <|
  consChunk 288 0x80000000002ae9597d8460b180000000040517e9b0e83dba80000000000000099b9f5883 <|
  consChunk 288 0x80000000000233783d9cd367800000000002c47042d5c41c8000000000049df3210a1c8c <|
  consChunk 288 0x800000000000eb021d35ab30800000000002097bd1cab151800000000000e9e59dbc95b1 <|
  consChunk 288 0x800000000000706bcb26a871800000000000ebf747712e838000000000005bd2612d922b <|
  consChunk 288 0x8000000000000f9b6008895c800000000000dfab5f34972e8000000000003703c6ec4d9f <|
  consChunk 288 0x8000000000004b548b2366a180000000000008b738ec3180800000000000a06d8004b24c <|
  consChunk 288 0x8000000000007999b1aaaa018000000000000ca455cff27e80000000000062b23f494b1d <|
  consChunk 288 0x80000000000007b4a63e90ff8000000000005581cd667dd28000000000001535e4569ff8 <|
  consChunk 288 0x8000000000000077e6fe39e5800000000000259af196dec48000000000002c52ad08b9a3 <|
  0x80000000000102ef8f7bff25800000000000bb288611b3ea80000000000000008ee295fe

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5131` pass. -/
theorem node5131_first : firstCheck 5131 node5131 = true := by
  cega

/-- The fields `13` to `24` of the node `5131` pass. -/
theorem node5131_second : fieldsCheck 13 12 5131 node5131 = true := by
  cega

/-- The stored value of the node `5132`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5132 : ℕ :=
  consChunk 288 0x80000000000000f9a7ecee6980000000000003f2781382f77ffffffffffffaf886ae2e38 <|
  consChunk 288 0x800000000000007dad56d8197ffffffffffffef9f2d193827ffffffffffffef97dda4548 <|
  consChunk 288 0x7fffffffffffffbbb070405c800000000000003ab0fcf2787fffffffffffff575acb2fbb <|
  consChunk 288 0x8000000000000031b7f8e0397ffffffffffffff39a68606e8000000000000079359943fe <|
  consChunk 288 0x80000000000000010fb83b3e7fffffffffffffd9b9e53dee800000000000004d92a39964 <|
  consChunk 288 0x7fffffffffffffdf6cf4521d800000000000003b4bbbac637ffffffffffffffe60960851 <|
  consChunk 288 0x8000000000000006c4a4f29a7ffffffffffffffb05c9eb397fffffffffffffe64f04d2c5 <|
  consChunk 288 0x7fffffffffffffffb6e2d0327ffffffffffffffa04d0d6107fffffffffffffd18cf77a5f <|
  consChunk 288 0x80000000002a916587e7c1348000000003fe9b600ad9397f80000000000000095cee1228 <|
  consChunk 288 0x8000000000021f3672fb6154800000000002bc0e26ed41c280000000000473393a86ed4d <|
  consChunk 288 0x800000000000e4d922d6cd52800000000001f7f6d88873dd800000000000e6215a8d2b29 <|
  consChunk 288 0x8000000000006ceb8c02d1c1800000000000e396be06b2038000000000005a61b889c5c3 <|
  consChunk 288 0x8000000000000f2e97bccdef800000000000d7bd73cdbd6880000000000034bd3a662d67 <|
  consChunk 288 0x800000000000492daff7c27680000000000008496349a6ee8000000000009b611d59c811 <|
  consChunk 288 0x80000000000075d8f9e816648000000000000c543fcad1868000000000005f05afb6ef2c <|
  consChunk 288 0x8000000000000743a573f53480000000000052f19f5e9e9680000000000014bc6beaa8c1 <|
  consChunk 288 0x8000000000000074ea6e9f28800000000000241e56c936988000000000002b04764bb40d <|
  0x80000000000102614a163767800000000000b9cd1637572780000000000000008de4066a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5132` pass. -/
theorem node5132_first : firstCheck 5132 node5132 = true := by
  cega

/-- The fields `13` to `24` of the node `5132` pass. -/
theorem node5132_second : fieldsCheck 13 12 5132 node5132 = true := by
  cega

/-- The stored value of the node `5133`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5133 : ℕ :=
  consChunk 288 0x80000000000000f342c90f0a80000000000003d9188c7b6e7ffffffffffffb155473fd4a <|
  consChunk 288 0x800000000000007aa219ac097fffffffffffff00a1b441ba7ffffffffffffefff2aad399 <|
  consChunk 288 0x7fffffffffffffbd5ac284a8800000000000003968ca7a6e7fffffffffffff5bbd3edce8 <|
  consChunk 288 0x800000000000003096410b107ffffffffffffff3e7205f9680000000000000761a7ac645 <|
  consChunk 288 0x80000000000000010104547d7fffffffffffffdaa987ec1d800000000000004b839fafc9 <|
  consChunk 288 0x7fffffffffffffe057f48cda8000000000000039d825997f7ffffffffffffffe55432302 <|
  consChunk 288 0x8000000000000006a4ab57477ffffffffffffffb2c070c807fffffffffffffe6f5eaec95 <|
  consChunk 288 0x7fffffffffffffffb888f0bc7ffffffffffffffa1abe75327fffffffffffffd2b795b9db <|
  consChunk 288 0x80000000002a3a35c703022f8000000003f8258834688b1c80000000000000091fbe3ba4 <|
  consChunk 288 0x8000000000020bce13133190800000000002b3da5a029fa08000000000044a4dc06878e9 <|
  consChunk 288 0x800000000000ded9a0c0f27d800000000001e71f3c81a7bc800000000000e2770ade7896 <|
  consChunk 288 0x800000000000697dd0d0a1d4800000000000db8bb042e41d80000000000058fa969ba255 <|
  consChunk 288 0x8000000000000ec44d43526a800000000000d01a654332c0800000000000328e77536638 <|
  consChunk 288 0x8000000000004714c6cba71080000000000007e1162f6dd4800000000000966fadbfc95a <|
  consChunk 288 0x800000000000722b5bdafd4b8000000000000c05ecf5fc1d8000000000005b7bac598ea0 <|
  consChunk 288 0x80000000000006d8dc7104268000000000005071ee1da2a98000000000001444ffb03b81 <|
  consChunk 288 0x800000000000007203c1d83680000000000022af4252e67280000000000029bc9d7d473c <|
  0x80000000000101d3563cc4ba800000000000b875fb4625aa80000000000000008ce818ac

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5133` pass. -/
theorem node5133_first : firstCheck 5133 node5133 = true := by
  cega

/-- The fields `13` to `24` of the node `5133` pass. -/
theorem node5133_second : fieldsCheck 13 12 5133 node5133 = true := by
  cega

/-- The stored value of the node `5134`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5134 : ℕ :=
  consChunk 288 0x80000000000000ed0b331ffb80000000000003c075e6aa5e7ffffffffffffb3162600463 <|
  consChunk 288 0x8000000000000077ad755a337fffffffffffff0720bd19987fffffffffffff0637e40b76 <|
  consChunk 288 0x7fffffffffffffbef8720b7f800000000000003829e1a5697fffffffffffff6000bb0c04 <|
  consChunk 288 0x800000000000002f7aeffd197ffffffffffffff4300453058000000000000073149cacfa <|
  consChunk 288 0x8000000000000000f12d50b57fffffffffffffdb92af4c06800000000000004982baf0ff <|
  consChunk 288 0x7fffffffffffffe13cad5b4e80000000000000386da8a6437ffffffffffffffe4b616010 <|
  consChunk 288 0x80000000000000068467f4207ffffffffffffffb526f49297fffffffffffffe7981f7863 <|
  consChunk 288 0x7fffffffffffffffb911f9f77ffffffffffffffa308832607fffffffffffffd3daebadeb <|
  consChunk 288 0x800000000029e3ac2629c69f8000000003f1b70d0d3d5c108000000000000008e3e8c0df <|
  consChunk 288 0x800000000001f9284b6d264c800000000002abcff631c4048000000000042306385b237e <|
  consChunk 288 0x800000000000d9043e53742a800000000001d6e315afa062800000000000dee648fc354d <|
  consChunk 288 0x800000000000662599e0fd2f800000000000d3cc63ea7fca800000000000579d96b77b57 <|
  consChunk 288 0x8000000000000e5c7ac6e908800000000000c8bbbb854e7b80000000000030756c7c3f61 <|
  consChunk 288 0x80000000000045085cca80d6800000000000077de8bc8e1a800000000000919b7073df91 <|
  consChunk 288 0x8000000000006e921e1788fc8000000000000bb95a7a28b08000000000005811b7041c31 <|
  consChunk 288 0x8000000000000674042e41028000000000004e01b0be6d3980000000000013cf45d24fc6 <|
  consChunk 288 0x800000000000006f32415700800000000000214d73607e7a800000000000287b5994db3d <|
  0x8000000000010145a173f142800000000000b72315357e9480000000000000008beeccd1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5134` pass. -/
theorem node5134_first : firstCheck 5134 node5134 = true := by
  cega

/-- The fields `13` to `24` of the node `5134` pass. -/
theorem node5134_second : fieldsCheck 13 12 5134 node5134 = true := by
  cega

/-- The stored value of the node `5135`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5135 : ℕ :=
  consChunk 288 0x80000000000000e7010cbbf680000000000003a88b2b89357ffffffffffffb4cb4febd5d <|
  consChunk 288 0x8000000000000074cfafd00d7fffffffffffff0d70595f4a7fffffffffffff0c4df2401a <|
  consChunk 288 0x7fffffffffffffc0890d6d2d8000000000000036f4451a3b7fffffffffffff642550c894 <|
  consChunk 288 0x800000000000002e663ec9337ffffffffffffff4749fdddd80000000000000702415c7d2 <|
  consChunk 288 0x8000000000000000dfd7e25b7fffffffffffffdc7594c1518000000000000047900b225b <|
  consChunk 288 0x7fffffffffffffe21af6531780000000000000370c45247f7ffffffffffffffe42a8851e <|
  consChunk 288 0x8000000000000006641677307ffffffffffffffb793ec4787fffffffffffffe835cd80c5 <|
  consChunk 288 0x7fffffffffffffffb882ce797ffffffffffffffa465c27b57fffffffffffffd4f6fba5eb <|
  consChunk 288 0x8000000000298d9c485e52618000000003eb50c4651490128000000000000008a9428039 <|
  consChunk 288 0x800000000001e72ae3d31551800000000002a3e639ab377b800000000003fd32233ad6f0 <|
  consChunk 288 0x800000000000d359dbb56029800000000001c72e03d125d4800000000000db6d06b1c4e5 <|
  consChunk 288 0x80000000000062e61ff11574800000000000cc4da5718bcc800000000000564aa1de6ab4 <|
  consChunk 288 0x8000000000000df720529b37800000000000c19a3d9256a98000000000002e6fb86bb5c9 <|
  consChunk 288 0x8000000000004306b9c20201800000000000071f6b28778c8000000000008ce6e9cb4188 <|
  consChunk 288 0x8000000000006b0ead8ca0c58000000000000b6e888a07b380000000000054c51061f902 <|
  consChunk 288 0x8000000000000614e03f2f988000000000004b9fb634b7f8800000000000135acf8f9c47 <|
  consChunk 288 0x800000000000006c753d3f0d8000000000001ff8b96b7e008000000000002740e3813894 <|
  0x80000000000100b8218405e1800000000000b5d44c6230a780000000000000008af81d03

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5135` pass. -/
theorem node5135_first : firstCheck 5135 node5135 = true := by
  cega

/-- The fields `13` to `24` of the node `5135` pass. -/
theorem node5135_second : fieldsCheck 13 12 5135 node5135 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
