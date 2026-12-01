/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0813
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6600` to `6607` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6600` to `6607`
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

* `node6600` to `node6607`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6600_first`, `_second` to `node6607_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6600`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6600 : ℕ :=
  consChunk 288 0x7fffffffffffffeceb8e89327fffffffffffffdc0d822208800000000000000713d196d5 <|
  consChunk 288 0x7ffffffffffffff5910b2a48800000000000000b00ed50478000000000000010380554a3 <|
  consChunk 288 0x80000000000000064430b1e37ffffffffffffffc94a69485800000000000000671110814 <|
  consChunk 288 0x7ffffffffffffffe677f19058000000000000003c6e6bfc47ffffffffffffffbe580613e <|
  consChunk 288 0x8000000000000002920b4eb18000000000000001ca907f267ffffffffffffffdc429ff5f <|
  consChunk 288 0x8000000000000000af0d429d7ffffffffffffffe2961c6137fffffffffffffffb4e6d77a <|
  consChunk 288 0x80000000000000006042d7bb7ffffffffffffffe7cf8459380000000000000014e93f77f <|
  consChunk 288 0x80000000000000011d2b3b5c8000000000000000300d650880000000000000014bfd04b0 <|
  consChunk 288 0x800000000041941dcf6d4cd48000000000049216dd3f69d77ffffffffffffffff9980ca5 <|
  consChunk 288 0x800000000005fb557388b18080000000000c7fdcde40ae00800000000010f314887ce808 <|
  consChunk 288 0x8000000000008c63ef6aa2718000000000021536225e426f8000000000050d935a23f32b <|
  consChunk 288 0x800000000000a6dd53c43c24800000000000d7d107246312800000000001d3acf00c8e3d <|
  consChunk 288 0x80000000000027a8bf17414580000000000042474615e8438000000000001f8a910bdfda <|
  consChunk 288 0x8000000000002b29824f6ce080000000000001162eb445488000000000004c2229e437c4 <|
  consChunk 288 0x8000000000001a4b6b00a140800000000000152f8f1c5c5880000000000006a98ac0e9db <|
  consChunk 288 0x800000000000007921a3cbfb80000000000015be87206dc8800000000000018e533154b9 <|
  consChunk 288 0x80000000000000006b3e113880000000000000085ed37cdc8000000000000e94ecbc54c9 <|
  0x8000000000008466b11781e48000000000001f453073857d80000000000000002a5c9890

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6600` pass. -/
theorem node6600_first : firstCheck 6600 node6600 = true := by
  cega

/-- The fields `13` to `24` of the node `6600` pass. -/
theorem node6600_second : fieldsCheck 13 12 6600 node6600 = true := by
  cega

/-- The stored value of the node `6601`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6601 : ℕ :=
  consChunk 288 0x7fffffffffffffeca89e779c7fffffffffffffdb8e8c51ea80000000000000072f53094d <|
  consChunk 288 0x7ffffffffffffff56bc3aef2800000000000000b27b1850c8000000000000010719f1afb <|
  consChunk 288 0x80000000000000065aa95c377ffffffffffffffc880e53af800000000000000687bf0d50 <|
  consChunk 288 0x7ffffffffffffffe618b6dbd8000000000000003d48556b07ffffffffffffffbd6db4909 <|
  consChunk 288 0x80000000000000029b7133408000000000000001d0ce5b937ffffffffffffffdbc4702d2 <|
  consChunk 288 0x8000000000000000b17eab927ffffffffffffffe22dd18e27fffffffffffffffb40cef17 <|
  consChunk 288 0x8000000000000000618607d97ffffffffffffffe775fba3180000000000000015315d5b1 <|
  consChunk 288 0x80000000000000012129827f80000000000000003098ed10800000000000000150888964 <|
  consChunk 288 0x80000000004278129f38f7d9800000000004a469488454be7ffffffffffffffff9a2d411 <|
  consChunk 288 0x80000000000610824566cc3f80000000000cabd64c8387028000000000112e8668311a44 <|
  consChunk 288 0x8000000000008e63cab22df98000000000021caa6d6e2f2b8000000000051f87e88aa344 <|
  consChunk 288 0x800000000000a93aacb88758800000000000dae18e183b39800000000001da3d8a1f2e78 <|
  consChunk 288 0x80000000000028303023f107800000000000433b6d9ac9d9800000000000200156a7163c <|
  consChunk 288 0x8000000000002bc3e2cd91cd80000000000001191dc515b58000000000004d393d569142 <|
  consChunk 288 0x8000000000001aad3bd6a50580000000000015779983290180000000000006c4293395ec <|
  consChunk 288 0x800000000000007a3e76a589800000000000160c081e6f3c8000000000000192f63f8310 <|
  consChunk 288 0x80000000000000006cda8146800000000000000879bcbd7d8000000000000ec8789669f5 <|
  0x80000000000084daab49d09b8000000000001f7c1661155c80000000000000002a640c15

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6601` pass. -/
theorem node6601_first : firstCheck 6601 node6601 = true := by
  cega

/-- The fields `13` to `24` of the node `6601` pass. -/
theorem node6601_second : fieldsCheck 13 12 6601 node6601 = true := by
  cega

/-- The stored value of the node `6602`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6602 : ℕ :=
  consChunk 288 0x7fffffffffffffec64fe4a257fffffffffffffdb0e19140580000000000000074b0ca712 <|
  consChunk 288 0x7ffffffffffffff546211407800000000000000b4ed0ca588000000000000010abd2ef8e <|
  consChunk 288 0x80000000000000067150e4017ffffffffffffffc7b5441b180000000000000069e9869ae <|
  consChunk 288 0x7ffffffffffffffe5b8f9cdb8000000000000003e23d7eaa7ffffffffffffffbc81f0a91 <|
  consChunk 288 0x8000000000000002a4e895bf8000000000000001d7217c547ffffffffffffffdb45c2b8e <|
  consChunk 288 0x8000000000000000b3ec62d27ffffffffffffffe1c4b0da07fffffffffffffffb329efc2 <|
  consChunk 288 0x800000000000000062d37fca7ffffffffffffffe71bdd34d800000000000000157a6d6f3 <|
  consChunk 288 0x80000000000000012532b18e8000000000000000312c299e8000000000000001551d4319 <|
  consChunk 288 0x8000000000435e5a8a0eba56800000000004b6d3940074077ffffffffffffffff9a93616 <|
  consChunk 288 0x80000000000625cf9a81f50f80000000000cd82661e80e488000000000116a6f04ba2773 <|
  consChunk 288 0x8000000000009067383611eb800000000002242513d037fb8000000000053197962cba94 <|
  consChunk 288 0x800000000000ab9919ab6db4800000000000ddf2b06f4bae800000000001e0d3dffdf738 <|
  consChunk 288 0x80000000000028b96e5d5713800000000000442f1f482d1d8000000000002077e03c9204 <|
  consChunk 288 0x8000000000002c5ede28f82b800000000000011c4443c9588000000000004e50a570fcfe <|
  consChunk 288 0x8000000000001b0f036330de80000000000015c09a1b026080000000000006de69714520 <|
  consChunk 288 0x800000000000007b79e2149f8000000000001659defee53a8000000000000197d89e5cb0 <|
  consChunk 288 0x80000000000000006e7d25a68000000000000008998ff4c58000000000000efc6b19ebb9 <|
  0x800000000000854eebf68e318000000000001fb34cbf06b780000000000000002a6b9965

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6602` pass. -/
theorem node6602_first : firstCheck 6602 node6602 = true := by
  cega

/-- The fields `13` to `24` of the node `6602` pass. -/
theorem node6602_second : fieldsCheck 13 12 6602 node6602 = true := by
  cega

/-- The stored value of the node `6603`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6603 : ℕ :=
  consChunk 288 0x7fffffffffffffec20ce1f6b7fffffffffffffda8c46bd13800000000000000766dec8af <|
  consChunk 288 0x7ffffffffffffff5203d7dc6800000000000000b762f756d8000000000000010e683b6fb <|
  consChunk 288 0x8000000000000006881114b47ffffffffffffffc6e8065dc8000000000000006b5855f53 <|
  consChunk 288 0x7ffffffffffffffe5595a14d8000000000000003efff3bdd7ffffffffffffffbb95f7302 <|
  consChunk 288 0x8000000000000002ae65d15f8000000000000001dd8abfcc7ffffffffffffffdac774eab <|
  consChunk 288 0x8000000000000000b64d5b2c7ffffffffffffffe15b1f25f7fffffffffffffffb2384d9f <|
  consChunk 288 0x8000000000000000643035d67ffffffffffffffe6c1a8c4680000000000000015c47aca9 <|
  consChunk 288 0x80000000000000012944e592800000000000000031cc0ec5800000000000000159b6eca4 <|
  consChunk 288 0x800000000044467f651d7c1e800000000004c93a5a08ffd97ffffffffffffffff9a72276 <|
  consChunk 288 0x8000000000063b1e9f2240d680000000000d049dc0f9b803800000000011a690f6bb6344 <|
  consChunk 288 0x800000000000926b937bba738000000000022b969a90b84f80000000000543a7b662d894 <|
  consChunk 288 0x800000000000adf2d7aea932800000000000e0fc446921b0800000000001e76274c73027 <|
  consChunk 288 0x800000000000294496e4924b800000000000451f324ed53a80000000000020eca400641f <|
  consChunk 288 0x8000000000002cf948abb802800000000000011fca12cb118000000000004f659164993c <|
  consChunk 288 0x8000000000001b6fa15cefc1800000000000160aa1e14eae80000000000006f7a40009af <|
  consChunk 288 0x800000000000007ceb016eb780000000000016a77b5855db800000000000019d22bec7ba <|
  consChunk 288 0x8000000000000000702617578000000000000008c1a1ab568000000000000f308df59591 <|
  0x80000000000085c3824e75db8000000000001feadd47ad6280000000000000002a733432

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6603` pass. -/
theorem node6603_first : firstCheck 6603 node6603 = true := by
  cega

/-- The fields `13` to `24` of the node `6603` pass. -/
theorem node6603_second : fieldsCheck 13 12 6603 node6603 = true := by
  cega

/-- The stored value of the node `6604`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6604 : ℕ :=
  consChunk 288 0x7fffffffffffffebdc1e20e87fffffffffffffda09234da4800000000000000782b90aee <|
  consChunk 288 0x7ffffffffffffff4fa266919800000000000000b9dbf2be4800000000000001121a2be08 <|
  consChunk 288 0x80000000000000069ede429f7ffffffffffffffc6196d85f8000000000000006cc795d24 <|
  consChunk 288 0x7ffffffffffffffe4fa2c6fd8000000000000003fdc212e37ffffffffffffffbaaa710ba <|
  consChunk 288 0x8000000000000002b7e2baab8000000000000001e40ac6917ffffffffffffffda49fdecd <|
  consChunk 288 0x8000000000000000b89ca5fd7ffffffffffffffe0f1518727fffffffffffffffb134fb15 <|
  consChunk 288 0x8000000000000000659eede47ffffffffffffffe667a2168800000000000000160f8d5c3 <|
  consChunk 288 0x80000000000000012d5f35ac8000000000000000327b57a780000000000000015e534505 <|
  consChunk 288 0x8000000000453041f918bbb4800000000004db90bd66ea3b7ffffffffffffffff99a5b68 <|
  consChunk 288 0x800000000006505e3447a85780000000000d312255e82ecf800000000011e2ca8062c5e7 <|
  consChunk 288 0x800000000000946f6cd30bd980000000000232f652e0918e80000000000555a982406ba0 <|
  consChunk 288 0x800000000000b044ad7abdb2800000000000e3f9b5234d97800000000001ede1c22b46e1 <|
  consChunk 288 0x80000000000029d1bc5f35318000000000004609ddc63cd9800000000000215ec6ce6a58 <|
  consChunk 288 0x8000000000002d927a96212e8000000000000123c5b9f53b80000000000050766f1bf076 <|
  consChunk 288 0x8000000000001bce7525fe1b8000000000001655bb63d7cc800000000000070f792e5753 <|
  consChunk 288 0x800000000000007e9ec0788080000000000016f48bdf0a1380000000000001a2eb237c75 <|
  consChunk 288 0x800000000000000071d56fc98000000000000008f3d6f0d78000000000000f64c3742c97 <|
  0x8000000000008638844b20298000000000002022d2e4f62080000000000000002a7aceff

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6604` pass. -/
theorem node6604_first : firstCheck 6604 node6604 = true := by
  cega

/-- The fields `13` to `24` of the node `6604` pass. -/
theorem node6604_second : fieldsCheck 13 12 6604 node6604 = true := by
  cega

/-- The stored value of the node `6605`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6605 : ℕ :=
  consChunk 288 0x7fffffffffffffeb96ea29377fffffffffffffd984a7f27e80000000000000079e9e62f8 <|
  consChunk 288 0x7ffffffffffffff4d3d93090800000000000000bc5828e3e80000000000000115d33af8f <|
  consChunk 288 0x8000000000000006b5ba33c57ffffffffffffffc5496ac738000000000000006e3761766 <|
  consChunk 288 0x7ffffffffffffffe49b661d280000000000000040b871f2e7ffffffffffffffb9bf4a299 <|
  consChunk 288 0x8000000000000002c160246a8000000000000001eaa1de447ffffffffffffffd9cd524af <|
  consChunk 288 0x8000000000000000bada99e27ffffffffffffffe087401487fffffffffffffffb0201b2b <|
  consChunk 288 0x8000000000000000671f9a817ffffffffffffffe60dc06b7800000000000000165ba8c7e <|
  consChunk 288 0x80000000000000013181f3aa80000000000000003339e719800000000000000162f29e77 <|
  consChunk 288 0x8000000000461baaad120c6a800000000004eddbbb30903e7ffffffffffffffff982fa2d <|
  consChunk 288 0x800000000006658f1bcee05d80000000000d5db5c8f62cfe8000000000121f1de8f8b2d2 <|
  consChunk 288 0x8000000000009672e41b61aa8000000000023a4472145c1e800000000005679db270da1c <|
  consChunk 288 0x800000000000b28eb2111506800000000000e6eb1ca043a1800000000001f452096d82af <|
  consChunk 288 0x8000000000002a60e3ee66c580000000000046ef2664d14f80000000000021ce511a3cfd <|
  consChunk 288 0x8000000000002e2a78b21b3d8000000000000128379cfcf980000000000051834c212010 <|
  consChunk 288 0x8000000000001c2b848f00ac80000000000016a1e902e9598000000000000725e85295ca <|
  consChunk 288 0x8000000000000080952c7b418000000000001741121b744c80000000000001a931856c4e <|
  consChunk 288 0x8000000000000000738b48d98000000000000009306745cd8000000000000f990dee848b <|
  0x80000000000086adeac1e33c800000000000205b2a7ff28880000000000000002a826f10

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6605` pass. -/
theorem node6605_first : firstCheck 6605 node6605 = true := by
  cega

/-- The fields `13` to `24` of the node `6605` pass. -/
theorem node6605_second : fieldsCheck 13 12 6605 node6605 = true := by
  cega

/-- The stored value of the node `6606`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6606 : ℕ :=
  consChunk 288 0x7fffffffffffffeb5119cca67fffffffffffffd8feb901a48000000000000007baa50428 <|
  consChunk 288 0x7ffffffffffffff4ad430d2f800000000000000bed8d37ca8000000000000011994c93b7 <|
  consChunk 288 0x8000000000000006ccb421737ffffffffffffffc4779efcd8000000000000006fa8b8b2e <|
  consChunk 288 0x7ffffffffffffffe43c9ceda8000000000000004195917557ffffffffffffffb8d3b1488 <|
  consChunk 288 0x8000000000000002cae5e1da8000000000000001f14ffe737ffffffffffffffd950e3b36 <|
  consChunk 288 0x8000000000000000bd0cd5cd7ffffffffffffffe01ca5e0a7fffffffffffffffaefd0373 <|
  consChunk 288 0x800000000000000068af59cf7ffffffffffffffe5b3ae71d80000000000000016a8cc2fe <|
  consChunk 288 0x800000000000000135aea89980000000000000003404c5af80000000000000016797df27 <|
  consChunk 288 0x800000000047090abd02ab0d80000000000500319c6052227ffffffffffffffff9637244 <|
  consChunk 288 0x8000000000067ac443e6934280000000000d8a75f0094c4d8000000000125bb20e2475a2 <|
  consChunk 288 0x8000000000009877acb2e037800000000002418a39e58b178000000000057994bb9fb67b <|
  consChunk 288 0x800000000000b4d459cd382c800000000000e9d5576b02c4800000000001fabb72298e0f <|
  consChunk 288 0x8000000000002af2051f04b580000000000047d0e6babd68800000000000223c31bc75c8 <|
  consChunk 288 0x8000000000002ec1f769a306800000000000012d099b2d54800000000000528ddb7993ba <|
  consChunk 288 0x8000000000001c877e0f83d980000000000016ef25087f10800000000000073b51a777f7 <|
  consChunk 288 0x8000000000000082c141747e800000000000178d6434b19d80000000000001afde990c01 <|
  consChunk 288 0x80000000000000007547bcd3800000000000000975c804378000000000000fcd90626525 <|
  0x8000000000008723992204778000000000002093d5e5f6d680000000000000002a8a280f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6606` pass. -/
theorem node6606_first : firstCheck 6606 node6606 = true := by
  cega

/-- The fields `13` to `24` of the node `6606` pass. -/
theorem node6606_second : fieldsCheck 13 12 6606 node6606 = true := by
  cega

/-- The stored value of the node `6607`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6607 : ℕ :=
  consChunk 288 0x7fffffffffffffeb0a84d16e7fffffffffffffd8772a842f8000000000000007d6f20ee3 <|
  consChunk 288 0x7ffffffffffffff486449eec800000000000000c160007108000000000000011d611caba <|
  consChunk 288 0x8000000000000006e3e5c8037ffffffffffffffc3a36c33b800000000000000711d4e133 <|
  consChunk 288 0x7ffffffffffffffe3dd1c3c68000000000000004274a36f47ffffffffffffffb7e6412d2 <|
  consChunk 288 0x8000000000000002d481408b8000000000000001f814d87e7ffffffffffffffd8d3bd623 <|
  consChunk 288 0x8000000000000000bf3d1bd77ffffffffffffffdfb10e4f47fffffffffffffffadd18a8d <|
  consChunk 288 0x80000000000000006a4911357ffffffffffffffe558dafea80000000000000016f6f2fd2 <|
  consChunk 288 0x800000000000000139e7cd37800000000000000034d6bfc980000000000000016c47f165 <|
  consChunk 288 0x800000000047f8ed70b9315d80000000000512b587eda4c07ffffffffffffffff94010b4 <|
  consChunk 288 0x800000000006901f0bcff4b880000000000db79706e22dd380000000001298cae0a51447 <|
  consChunk 288 0x8000000000009a80b809a78380000000000248d81d4d162d8000000000058bab8e5a728d <|
  consChunk 288 0x800000000000b71bc3563697800000000000ecc107f16caf800000000002012c672abfab <|
  consChunk 288 0x8000000000002b850cd0535580000000000048b26dfe25ea80000000000022aa0ce99ad9 <|
  consChunk 288 0x8000000000002f5a36c9bb0b80000000000001321341ed1380000000000053991d55d4f2 <|
  consChunk 288 0x8000000000001ce3952c1d11800000000000173d637ec79d800000000000075061ec4d7b <|
  consChunk 288 0x80000000000000850b4c4b6b80000000000017da1be3cbf080000000000001b6c898319f <|
  consChunk 288 0x8000000000000000770ae66a8000000000000009c0c9c948800000000000100287c83d7e <|
  0x800000000000879986d90f9b80000000000020ccd1baf85180000000000000002a91ff14

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6607` pass. -/
theorem node6607_first : firstCheck 6607 node6607 = true := by
  cega

/-- The fields `13` to `24` of the node `6607` pass. -/
theorem node6607_second : fieldsCheck 13 12 6607 node6607 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
