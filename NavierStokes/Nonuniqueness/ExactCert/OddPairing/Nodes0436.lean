/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0424
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3488` to `3495` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3488` to `3495`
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

* `node3488` to `node3495`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3488_first`, `_second` to `node3495_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3488`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3488 : ℕ :=
  consChunk 288 0x800000000000087eb2ab84098000000000000b944487b01d7ffffffffffff3e17200babc <|
  consChunk 288 0x800000000000036cc86215b57ffffffffffffc5a98a4ea107ffffffffffffae14d9c20a7 <|
  consChunk 288 0x7ffffffffffffdd45edb509d80000000000001093fb122287ffffffffffffd1401891f8e <|
  consChunk 288 0x800000000000009309d86d207ffffffffffffeec79eef0d3800000000000015a5983391c <|
  consChunk 288 0x7fffffffffffff1b06860a867fffffffffffff5a502512ff8000000000000112109071c6 <|
  consChunk 288 0x7fffffffffffffcdcab4a1fe80000000000000ae3d3d07227ffffffffffffffd97a2742e <|
  consChunk 288 0x7fffffffffffffd57c4b2d05800000000000005ad6f5b0e87fffffffffffff7bb28673a2 <|
  consChunk 288 0x7fffffffffffff94360bdb358000000000000004116590217fffffffffffff7b5868b4a1 <|
  consChunk 288 0x800000055bcea9617030c5d780000005eb07866c3ee29a587fffffffffffffeff4a10fbe <|
  consChunk 288 0x80000000ba41b92e896fdb46800000016337bb2b9318e8138000000333239a2393068ba0 <|
  consChunk 288 0x800000000a0bbf0860551d74800000005ca526b16d8b28728000000087ca46ec9f81bd23 <|
  consChunk 288 0x800000000ed551ee66728d1d800000001becf89cff2932418000000039c1a027ac196eba <|
  consChunk 288 0x800000000621ec51dd8efc92800000000b19569c07a0018480000000049976b5b7248f86 <|
  consChunk 288 0x80000000052422fbcb21804e800000000021103ec2d2264080000000091c5193d951d354 <|
  consChunk 288 0x80000000021d4196c5efd67080000000026b7f5d982d49ac80000000011ddfddc4da60b9 <|
  consChunk 288 0x80000000002f888e9dee1cf78000000003d097ae3b1e705180000000006504d6fcf6064f <|
  consChunk 288 0x80000000000000029d17c81580000000000b58a9dca55782800000000211915866310f89 <|
  0x80000000000cc2a41b4c3fd680000000000cc8bb74571d9b80000000000000000b5b208f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3488` pass. -/
theorem node3488_first : firstCheck 3488 node3488 = true := by
  cega

/-- The fields `13` to `24` of the node `3488` pass. -/
theorem node3488_second : fieldsCheck 13 12 3488 node3488 = true := by
  cega

/-- The stored value of the node `3489`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3489 : ℕ :=
  consChunk 288 0x800000000000087b258ea9c18000000000000b89565a55fd7ffffffffffff3ed8283c609 <|
  consChunk 288 0x8000000000000369b9adf5847ffffffffffffc5ab6efd0537ffffffffffffae01b2cffe2 <|
  consChunk 288 0x7ffffffffffffdd364ae56cb80000000000001089b201de17ffffffffffffd15f59d79da <|
  consChunk 288 0x800000000000009208be651a7ffffffffffffeedcd35d4a7800000000000015b3a526ae7 <|
  consChunk 288 0x7fffffffffffff1ab82aab2b7fffffffffffff5a537b8f71800000000000011065ef083d <|
  consChunk 288 0x7fffffffffffffcc73ced0e780000000000000aeb7b7d2dc7ffffffffffffffd17d66213 <|
  consChunk 288 0x7fffffffffffffd4b1891747800000000000005a94c71caf7fffffffffffff7c2ae668ae <|
  consChunk 288 0x7fffffffffffff94477b4c2a8000000000000002f9949b097fffffffffffff7c67d5b6e1 <|
  consChunk 288 0x800000055fcf8d0fb5bd340280000005ee348198d2e161cf7fffffffffffffefca04d0f2 <|
  consChunk 288 0x80000000bb41c55e93f7d039800000016573e5bfa12fc2b580000003372683aed7c53a9e <|
  consChunk 288 0x800000000a18a02483c9eefe800000005cfb4625cce7aaa980000000882f04cf11ba426b <|
  consChunk 288 0x800000000edd856ceb10f895800000001c206fe0350c4275800000003a2ac6004a98b8d0 <|
  consChunk 288 0x80000000062a1ae8a73a9d4d800000000b1ac4984c0d5b62800000000499dc3f5713d488 <|
  consChunk 288 0x80000000053115a3601ab869800000000021c851afc9832680000000092d00c04231483e <|
  consChunk 288 0x80000000021e95b3db065d1480000000026c0fc4bf0ba0638000000001221828f0ab2df3 <|
  consChunk 288 0x8000000000302a5e362c7ee48000000003cdbc91044641ec8000000000663553a391f229 <|
  consChunk 288 0x800000000000000290e0ec6280000000000bcec5cda812068000000002174440de9a1f95 <|
  0x80000000000cc402f92a349580000000000cca09fb2dd6b980000000000000000b3a9796

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3489` pass. -/
theorem node3489_first : firstCheck 3489 node3489 = true := by
  cega

/-- The fields `13` to `24` of the node `3489` pass. -/
theorem node3489_second : fieldsCheck 13 12 3489 node3489 = true := by
  cega

/-- The stored value of the node `3490`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3490 : ℕ :=
  consChunk 288 0x8000000000000877803a4de58000000000000b7e5fa659da7ffffffffffff3f99ece1b26 <|
  consChunk 288 0x8000000000000366ac9b690c7ffffffffffffc5adaa37eea7ffffffffffffadeffccf505 <|
  consChunk 288 0x7ffffffffffffdd27c0255068000000000000107f1ba8b357ffffffffffffd17f61bc407 <|
  consChunk 288 0x80000000000000910acd48bd7ffffffffffffeef168dd605800000000000015c1c85a79f <|
  consChunk 288 0x7fffffffffffff1a79e197737fffffffffffff5a57c03809800000000000010eb4cf7e66 <|
  consChunk 288 0x7fffffffffffffcb1ca814be80000000000000af2e32c6807ffffffffffffffc9f60ed6b <|
  consChunk 288 0x7fffffffffffffd3f0ae233d800000000000005a60bfa48a7fffffffffffff7ca58d36e1 <|
  consChunk 288 0x7fffffffffffff9464c479138000000000000001ddf47fa97fffffffffffff7d75f5339c <|
  consChunk 288 0x8000000563c8895bfbb6994180000005f1582ec6a4573ca87fffffffffffffefad210499 <|
  consChunk 288 0x80000000bc427aa8431453fb8000000167b0acc2941e1193800000033b2620f30918520d <|
  consChunk 288 0x800000000a255bd6e9afbe2d800000005d500effbd90bc778000000088934b59b4beef6b <|
  consChunk 288 0x800000000ee5fe021dac8d5f800000001c546d45279978ac800000003a93b24f0e5c3811 <|
  consChunk 288 0x800000000632502d718f4eac800000000b1bc67b76c3dc6980000000049a40d2b5859844 <|
  consChunk 288 0x80000000053e1da4764fa517800000000022844956c487d180000000093d57d9672676c2 <|
  consChunk 288 0x8000000002201d42057ca2db80000000026c9daf138e5cdb80000000012669cad191ac89 <|
  consChunk 288 0x800000000030d13e924414cc8000000003cac7d1bfea6bfb80000000006762dba33050a7 <|
  consChunk 288 0x800000000000000284e3755280000000000c43f2208507b080000000021cc86f500f0a2e <|
  0x80000000000cc556f45178e080000000000ccb4dc3492ebc80000000000000000b1a58e7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3490` pass. -/
theorem node3490_first : firstCheck 3490 node3490 = true := by
  cega

/-- The fields `13` to `24` of the node `3490` pass. -/
theorem node3490_second : fieldsCheck 13 12 3490 node3490 = true := by
  cega

/-- The stored value of the node `3491`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3491 : ℕ :=
  consChunk 288 0x8000000000000873c1fd6ec88000000000000b735f714a367ffffffffffff405c7ac75bf <|
  consChunk 288 0x8000000000000363a09c29a37ffffffffffffc5b0485b2197ffffffffffffaddfc205eea <|
  consChunk 288 0x7ffffffffffffdd1a549ef2d8000000000000107436897af7ffffffffffffd1a0335f372 <|
  consChunk 288 0x8000000000000090100596247ffffffffffffef0564e8036800000000000015cff58215b <|
  consChunk 288 0x7fffffffffffff1a4bb66c637fffffffffffff5a5d033709800000000000010cfd703670 <|
  consChunk 288 0x7fffffffffffffc9c5f5333980000000000000afa04529097ffffffffffffffc2e633e58 <|
  consChunk 288 0x7fffffffffffffd339d81c62800000000000005a3a6a28847fffffffffffff7d2271c471 <|
  consChunk 288 0x7fffffffffffff948db642178000000000000000bf16e8587fffffffffffff7e825db635 <|
  consChunk 288 0x8000000567b99636562ced8480000005f472901ca577b5007fffffffffffffef9dd50d30 <|
  consChunk 288 0x80000000bd43d9a9305a9f568000000169ee09071e1b204c800000033f2263a48976983c <|
  consChunk 288 0x800000000a31f18d8894754d800000005da380362c6510368000000088f71e4352b62dc1 <|
  consChunk 288 0x800000000eeebddba6227f5e800000001c88f062e682d4af800000003afc5e727a442d11 <|
  consChunk 288 0x80000000063a8c130b18598f800000000b1c5ef711d189e480000000049aa5ca72f00114 <|
  consChunk 288 0x80000000054b395113a7eebb80000000002343f59d08e32d80000000094d538f7c908c6f <|
  consChunk 288 0x800000000221d8960136dab980000000026d292dbb9abf8080000000012ad4c550e9e391 <|
  consChunk 288 0x8000000000317db4776c90978000000003c7bcc91863ecca8000000000688c7ff9127cce <|
  consChunk 288 0x8000000000000002791e505880000000000cb7e049a8b5478000000002221c1ba7f9ac7c <|
  0x80000000000cc6a000ef983180000000000ccc86c07f0bfd80000000000000000afa63eb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3491` pass. -/
theorem node3491_first : firstCheck 3491 node3491 = true := by
  cega

/-- The fields `13` to `24` of the node `3491` pass. -/
theorem node3491_second : fieldsCheck 13 12 3491 node3491 = true := by
  cega

/-- The stored value of the node `3492`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3492 : ℕ :=
  consChunk 288 0x800000000000086fea58597c8000000000000b6854f4c7e27ffffffffffff411fdba5b57 <|
  consChunk 288 0x8000000000000360954666997ffffffffffffc5b3533afa07ffffffffffffadd109fbbd6 <|
  consChunk 288 0x7ffffffffffffdd0e0d7a0e78000000000000106901e36c17ffffffffffffd1c1cfe08b1 <|
  consChunk 288 0x800000000000008f187296f57ffffffffffffef18cbd6795800000000000015de2207e0b <|
  consChunk 288 0x7fffffffffffff1a2da18fe47fffffffffffff5a6354a6e8800000000000010b40203f72 <|
  consChunk 288 0x7fffffffffffffc8705d3adb80000000000000b00d9222127ffffffffffffffbc4f55a4e <|
  consChunk 288 0x7fffffffffffffd28d250da9800000000000005a21567d797fffffffffffff7da18a76bd <|
  consChunk 288 0x7fffffffffffff94c21612a57fffffffffffffff9d91b9ec7fffffffffffff7f8ca495cb <|
  consChunk 288 0x800000056ba2c6d33bdc17f480000005f783c333e82f24f17fffffffffffffef9bf4d218 <|
  consChunk 288 0x80000000be45e972dbb2e3b7800000016c2bfd4afe1dbc5680000003431b506e00f40fcb <|
  consChunk 288 0x800000000a3e61408aa8683d800000005df59d3b64919cac80000000895a86f20385af58 <|
  consChunk 288 0x800000000ef7c82486168d3a800000001cbdfa7c7c5ba0ef800000003b64c6dd11e8c3f0 <|
  consChunk 288 0x800000000642ce8410e68a8d800000000b1c91bcc29c7dd880000000049b0cd676a92370 <|
  consChunk 288 0x800000000558672ed086774f8000000000240729c4dc9afa80000000095cf1571d20ab15 <|
  consChunk 288 0x800000000223c82f3293561180000000026db24f533be33880000000012f592ec003fb00 <|
  consChunk 288 0x8000000000323039289a24288000000003c49ef0b44bba60800000000069b13de4424ec9 <|
  consChunk 288 0x80000000000000026d90708f80000000000d2a5232a249d28000000002273db34c100f0e <|
  0x80000000000cc7de4fd3cc6280000000000ccdb5234814e180000000000000000adab808

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3492` pass. -/
theorem node3492_first : firstCheck 3492 node3492 = true := by
  cega

/-- The fields `13` to `24` of the node `3492` pass. -/
theorem node3492_second : fieldsCheck 13 12 3492 node3492 = true := by
  cega

/-- The stored value of the node `3493`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3493 : ℕ :=
  consChunk 288 0x800000000000086bf91b12598000000000000b5d3fbe8e337ffffffffffff41e4144257f <|
  consChunk 288 0x800000000000035d8a6a17b67ffffffffffffc5b6d0ad1197ffffffffffffadc3d7d4ea8 <|
  consChunk 288 0x7ffffffffffffdd02ecd760d8000000000000105d7e1818a7ffffffffffffd1e4353ec8a <|
  consChunk 288 0x800000000000008e243111557ffffffffffffef2ba032af2800000000000015ec45ee0f5 <|
  consChunk 288 0x7fffffffffffff1a1f805ba37fffffffffffff5a6ac374fc80000000000001097d485f92 <|
  consChunk 288 0x7fffffffffffffc71c74293d80000000000000b075ce095c7ffffffffffffffb6323ce4d <|
  consChunk 288 0x7fffffffffffffd1eab519e0800000000000005a151f40897fffffffffffff7e22cbdc0c <|
  consChunk 288 0x7fffffffffffff95019d70537ffffffffffffffe7a00ccfc7fffffffffffff80945a1a9f <|
  consChunk 288 0x800000056f844299e6432ee080000005fa8bf9a10c4d26b37fffffffffffffefa747515f <|
  consChunk 288 0x80000000bf48b6388ada5e59800000016e6a942a4c810177800000034710fa732cccd187 <|
  consChunk 288 0x800000000a4aab54376629cf800000005e466d0311d2e5138000000089bd9339da260584 <|
  consChunk 288 0x800000000f0120c8505c96d5800000001cf38e262cb01e85800000003bccea6952be265c <|
  consChunk 288 0x80000000064b17646c13378c800000000b1c63472b08db4e80000000049b77e860a48bec <|
  consChunk 288 0x800000000565a5ea50bb79ed800000000024cdba19f6e10080000000096c2f482b3bc890 <|
  consChunk 288 0x800000000225ecae9160926e80000000026e3920d1eefc39800000000133f72afe1c37f6 <|
  consChunk 288 0x800000000032e938623b47388000000003c171d806758d3680000000006ad0037edd210e <|
  consChunk 288 0x80000000000000026238ce9a80000000000d9b19c3cb62be80000000022c2bd7ef0ad03e <|
  0x80000000000cc9121fce0fbf80000000000cced92a1eafda80000000000000000abcfd2c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3493` pass. -/
theorem node3493_first : firstCheck 3493 node3493 = true := by
  cega

/-- The fields `13` to `24` of the node `3493` pass. -/
theorem node3493_second : fieldsCheck 13 12 3493 node3493 = true := by
  cega

/-- The stored value of the node `3494`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3494 : ℕ :=
  consChunk 288 0x8000000000000867ee72a76f8000000000000b521fbec1387ffffffffffff42a9239d511 <|
  consChunk 288 0x800000000000035a8019b4fd7ffffffffffffc5bac1eb0357ffffffffffffadb8299cd22 <|
  consChunk 288 0x7ffffffffffffdcf8f16c4b280000000000001051acd33067ffffffffffffd2075de3d93 <|
  consChunk 288 0x800000000000008d3371acd07ffffffffffffef3de275402800000000000015fa5c23707 <|
  consChunk 288 0x7fffffffffffff1a21124e077fffffffffffff5a735c896f8000000000000107b56e412d <|
  consChunk 288 0x7fffffffffffffc5cab91ae180000000000000b0d8c0a5897ffffffffffffffb08ef3ea7 <|
  consChunk 288 0x7fffffffffffffd152aac2d8800000000000005a156c31e67fffffffffffff7ea627b600 <|
  consChunk 288 0x7fffffffffffff954bf8e4767ffffffffffffffd550605b77fffffffffffff819907d347 <|
  consChunk 288 0x80000005735e399a6be8069780000005fd8b6d0f3b579d497fffffffffffffefbf868d86 <|
  consChunk 288 0x80000000c04c4ed4212e37108000000170a9dc47173c181b800000034b037b94dc6c500e <|
  consChunk 288 0x800000000a56d0637af30293800000005e95f847548736c9800000008a20532033e6a0dd <|
  consChunk 288 0x800000000f0acc089af814d3800000001d29ae989924a468800000003c34c91e22759457 <|
  consChunk 288 0x8000000006536693bff5cf19800000000b1bd87d27ae398680000000049be910bd6b0b40 <|
  consChunk 288 0x800000000572f43ead810b098000000000259778e9ca5f8d80000000097b0bde653b2e9a <|
  consChunk 288 0x80000000022846c54ae777f780000000026ebdaef8d056cf800000000138aedccb8d8faf <|
  consChunk 288 0x800000000033a90f903941fc8000000003be391351f35fe180000000006be7b76c09d71a <|
  consChunk 288 0x80000000000000025716688580000000000e0a17b590dca4800000000230e55b7cefc66f <|
  0x80000000000cca3bb43c8ae580000000000ccff317cc32e280000000000000000a9fe5dd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3494` pass. -/
theorem node3494_first : firstCheck 3494 node3494 = true := by
  cega

/-- The fields `13` to `24` of the node `3494` pass. -/
theorem node3494_second : fieldsCheck 13 12 3494 node3494 = true := by
  cega

/-- The stored value of the node `3495`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3495 : ℕ :=
  consChunk 288 0x8000000000000863cae29a428000000000000b46f54177587ffffffffffff436f0357b9e <|
  consChunk 288 0x800000000000035776a480827ffffffffffffc5bf23f066d7ffffffffffffadadf8a7b57 <|
  consChunk 288 0x7ffffffffffffdcf016d38be8000000000000104590ebbd37ffffffffffffd22b40f8fed <|
  consChunk 288 0x800000000000008c46768d787ffffffffffffef4f913ece480000000000001608623b0d0 <|
  consChunk 288 0x7fffffffffffff1a31fbdd3c7fffffffffffff5a7d2a64038000000000000105e9311600 <|
  consChunk 288 0x7fffffffffffffc47b98592680000000000000b13643e2e67ffffffffffffffab64df1d0 <|
  consChunk 288 0x7fffffffffffffd0c52995e3800000000000005a21f0a95a7fffffffffffff7f2b8c9c08 <|
  consChunk 288 0x7fffffffffffff95a0c88e187ffffffffffffffc2f47b8b87fffffffffffff829a317d6e <|
  consChunk 288 0x800000057730d70ead726dd180000006008251841e7d31b27fffffffffffffefe460e5b9 <|
  consChunk 288 0x80000000c150c1aabeac40128000000172e9e37929008b5e800000034ef2eb232f093860 <|
  consChunk 288 0x800000000a62d0fea9c86d55800000005ee4476d2fc6204b800000008a82d62009c7ddbb <|
  consChunk 288 0x800000000f14cdfbc4a97d81800000001d605ed68a9cce9e800000003c9c62a7e16f8f6e <|
  consChunk 288 0x80000000065bbbf03f57dee9800000000b1af6437eb887ce80000000049c62548641c018 <|
  consChunk 288 0x80000000058050d628f87331800000000026643385aed07680000000098985a9d74323a8 <|
  consChunk 288 0x80000000022ad71ed660f37e80000000026f4007f98ada3b80000000013d805209cb57df <|
  consChunk 288 0x800000000034700e363e15168000000003baf8282e5df80580000000006cf7422dfd3a06 <|
  consChunk 288 0x80000000000000024c2841a680000000000e773a1a867ca6800000000235693a4fd2693a <|
  0x80000000000ccb5ba3b4ab1680000000000cd1037ca2223580000000000000000a830e58

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3495` pass. -/
theorem node3495_first : firstCheck 3495 node3495 = true := by
  cega

/-- The fields `13` to `24` of the node `3495` pass. -/
theorem node3495_second : fieldsCheck 13 12 3495 node3495 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
