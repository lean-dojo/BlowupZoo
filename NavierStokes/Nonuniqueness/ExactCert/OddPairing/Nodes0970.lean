/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0958
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7760` to `7767` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7760` to `7767`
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

* `node7760` to `node7767`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7760_first`, `_second` to `node7767_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7760`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7760 : ℕ :=
  consChunk 288 0x80000000000000285eddee368000000000000022a7ec9ec37fffffffffffffe80129934f <|
  consChunk 288 0x8000000000000039b31cf1b17fffffffffffffc5f0ff75ad7fffffffffffffccedbe8989 <|
  consChunk 288 0x7fffffffffffffe04bdde980800000000000000ff55f963e7fffffffffffffd2683493e9 <|
  consChunk 288 0x8000000000000003d43e7a557ffffffffffffff624a2db2f800000000000001217116f7a <|
  consChunk 288 0x7ffffffffffffff6f9ea345b7ffffffffffffff47120eda5800000000000000795675d72 <|
  consChunk 288 0x7ffffffffffffffa9a5eda01800000000000000b5dd863228000000000000001ce1cdae4 <|
  consChunk 288 0x7fffffffffffffffa838aa88800000000000000a62cec5e97ffffffffffffff8fb31174e <|
  consChunk 288 0x7ffffffffffffffc39addeba8000000000000000b05ab33f7ffffffffffffff6e6b7ca58 <|
  consChunk 288 0x800000043740fba412e3f994800000041b0049b3b999dfd47fffffffffffffffb6bac206 <|
  consChunk 288 0x80000001715ca632a82ea8028000000235ecacd09d32a15280000003794f5724d68024c9 <|
  consChunk 288 0x800000000e253bd6a58cca268000000082803c58f373ad0780000000ef807686f90f1056 <|
  consChunk 288 0x80000000164e4c8482bad841800000002b1803a016fc1f6d800000004e2a16e547716db3 <|
  consChunk 288 0x80000000050f48e58680fb75800000000d2fcbd56436cf0b80000000072152281813217c <|
  consChunk 288 0x800000000b49b80b618fb1cb8000000000600ebd36d9b025800000000bd00d65f4faa3db <|
  consChunk 288 0x8000000004f4e7f5d7c1510680000000063f1ae386d0fe9080000000018cac2298990959 <|
  consChunk 288 0x80000000003569fa96dca76a800000000599efe48de0386e800000000088db6a1dadf650 <|
  consChunk 288 0x800000000000000021734f568000000000153726f11abdb980000000029347443035c837 <|
  0x800000000007e804493b6e24800000000007e77318d1cbe18000000000000000028a36ed

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7760` pass. -/
theorem node7760_first : firstCheck 7760 node7760 = true := by
  cega

/-- The fields `13` to `24` of the node `7760` pass. -/
theorem node7760_second : fieldsCheck 13 12 7760 node7760 = true := by
  cega

/-- The stored value of the node `7761`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7761 : ℕ :=
  consChunk 288 0x8000000000000024ecec800c800000000000001f0438f9567fffffffffffffeb831dae20 <|
  consChunk 288 0x80000000000000380ba715617fffffffffffffc82c8a0a817fffffffffffffcfbeeac98a <|
  consChunk 288 0x7fffffffffffffe0febb3418800000000000000f9e8c45157fffffffffffffd374fd294f <|
  consChunk 288 0x80000000000000038db1c2207ffffffffffffff69ac7ff9f800000000000001192ed8fb0 <|
  consChunk 288 0x7ffffffffffffff7742b52907ffffffffffffff4ba5c32eb800000000000000719027cef <|
  consChunk 288 0x7ffffffffffffffacdb0b50d800000000000000af4e53d508000000000000001d4945945 <|
  consChunk 288 0x7fffffffffffffffbab16ece800000000000000a29fd461d7ffffffffffffff92ee45590 <|
  consChunk 288 0x7ffffffffffffffc3eb5d81f8000000000000000c486b4137ffffffffffffff7040768dd <|
  consChunk 288 0x80000004305cb6426063d81e8000000413c371a2a6520f497fffffffffffffffa52986bc <|
  consChunk 288 0x80000001703bf6012b33cc05800000023372714c10b196af800000037462bbcf5dafbd2f <|
  consChunk 288 0x800000000e242ea77e9250b580000000826b1c892796911f80000000ef1825d5b1dc6582 <|
  consChunk 288 0x80000000163bb07007520644800000002b0736fd2abcc9ec800000004e1efebd7da88f48 <|
  consChunk 288 0x800000000504516ff6677b15800000000d1d91a9f7e7d3e180000000071a20d0fdb1d058 <|
  consChunk 288 0x800000000b37cafd81958a6180000000005ebd5718b91326800000000bbc18bad2fa6ea9 <|
  consChunk 288 0x8000000004f3bbde2dacb67f800000000639a2c23c9c19a680000000018b18bfe141e306 <|
  consChunk 288 0x800000000036528826a158f580000000059f6653b90f58778000000000898c9338e52629 <|
  consChunk 288 0x80000000000000002163ce14800000000015b253311ea956800000000297dbe448881232 <|
  0x800000000007dfe9fa3dcbd0800000000007df58703d65378000000000000000028926fd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7761` pass. -/
theorem node7761_first : firstCheck 7761 node7761 = true := by
  cega

/-- The fields `13` to `24` of the node `7761` pass. -/
theorem node7761_second : fieldsCheck 13 12 7761 node7761 = true := by
  cega

/-- The stored value of the node `7762`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7762 : ℕ :=
  consChunk 288 0x80000000000000217c7e608a800000000000001b63b8abd87fffffffffffffef00da28ee <|
  consChunk 288 0x800000000000003660ea73fa7fffffffffffffca6a9c9f267fffffffffffffd290e9a781 <|
  consChunk 288 0x7fffffffffffffe1b2cf9d3f800000000000000f46dc0e187fffffffffffffd484700877 <|
  consChunk 288 0x800000000000000347cfec847ffffffffffffff710059e0c80000000000000110f0f59a4 <|
  consChunk 288 0x7ffffffffffffff7ee9387a47ffffffffffffff503d1d5ae80000000000000069d38d623 <|
  consChunk 288 0x7ffffffffffffffb02125b82800000000000000a8b2ae0788000000000000001db461fc2 <|
  consChunk 288 0x7fffffffffffffffcccba8408000000000000009ef6f7ee57ffffffffffffff962fbb0e9 <|
  consChunk 288 0x7ffffffffffffffc43adf0ae8000000000000000d889a8167ffffffffffffff72295d0f9 <|
  consChunk 288 0x80000004296faff2473b0881800000040c807e20416c1df87fffffffffffffff9344cb70 <|
  consChunk 288 0x800000016f1499aacfb62f248000000230efa944494baaf4800000036f6c000d33407381 <|
  consChunk 288 0x800000000e22f22e40145499800000008253fd8552d58fa580000000eeab5a31e0697374 <|
  consChunk 288 0x8000000016292f079c607279800000002af66d35f68812f1800000004e135474afcf9133 <|
  consChunk 288 0x8000000004f95787e5e99120800000000d0b6513c60c1d75800000000712fafc666ae385 <|
  consChunk 288 0x800000000b25895f97d9d82280000000005d6eddd2c33e64800000000ba805ac7f15f3cc <|
  consChunk 288 0x8000000004f23d9373b56321800000000633e8c5254f75278000000001896b736c555100 <|
  consChunk 288 0x8000000000373c5ec4d0218e8000000005a4a68d5ef6edd280000000008a361a033f12d3 <|
  consChunk 288 0x800000000000000021544819800000000016331f67399f6280000000029c7c9ba2b70fbe <|
  0x800000000007d7c1ba1a9bf8800000000007d72fd6b91584800000000000000002881015

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7762` pass. -/
theorem node7762_first : firstCheck 7762 node7762 = true := by
  cega

/-- The fields `13` to `24` of the node `7762` pass. -/
theorem node7762_second : fieldsCheck 13 12 7762 node7762 = true := by
  cega

/-- The stored value of the node `7763`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7763 : ℕ :=
  consChunk 288 0x800000000000001e0da74c0f8000000000000017c67a331c7ffffffffffffff27a56f52b <|
  consChunk 288 0x8000000000000034b2e6c80f7fffffffffffffccab2ad05b7fffffffffffffd563a7d09c <|
  consChunk 288 0x7fffffffffffffe26830e152800000000000000eee48eb447fffffffffffffd5969a9d56 <|
  consChunk 288 0x8000000000000003029778e27ffffffffffffff78463580580000000000000108b642e0b <|
  consChunk 288 0x7ffffffffffffff869190feb7ffffffffffffff54d805abb8000000000000006220f8b03 <|
  consChunk 288 0x7ffffffffffffffb37801de3800000000000000a20b08d3f8000000000000001e22f3a9d <|
  consChunk 288 0x7fffffffffffffffde7fa31b8000000000000009b3213a077ffffffffffffff99774472a <|
  consChunk 288 0x7ffffffffffffffc48a98ae88000000000000000ec56fd7f7ffffffffffffff74271ee5d <|
  consChunk 288 0x80000004227a04ea441bd57f8000000405378a8bd39de31e7fffffffffffffff8116bf6a <|
  consChunk 288 0x800000016de68e83e1022cc0800000022e645b0c5cfc5158800000036a6b3736eeff7cb0 <|
  consChunk 288 0x800000000e218583b7fb9d1580000000823ad7ddbd6daadc80000000ee3a0b7ba1556452 <|
  consChunk 288 0x800000001616c9246eb6ba9e800000002ae5a6444ed1d1f0800000004e0714738ffc6336 <|
  consChunk 288 0x8000000004ee5b5701fd1a55800000000cf947dd2bf5380d80000000070be140e787e44e <|
  consChunk 288 0x800000000b12f558021313f980000000005c23689c71c051800000000b93d72c6af2ba2b <|
  consChunk 288 0x8000000004f06bd09f81309380000000062ded26e29d7277800000000187a4ee0c7f939a <|
  consChunk 288 0x80000000003826ebeb9f2eea8000000005a9ad41e6bcb6e180000000008ad79ba8da5fdd <|
  consChunk 288 0x80000000000000002144bab0800000000016b97aaf53152a8000000002a1286b780f325f <|
  0x800000000007cf8ba2c5eb9b800000000007cef96641905d80000000000000000286f24b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7763` pass. -/
theorem node7763_first : firstCheck 7763 node7763 = true := by
  cega

/-- The fields `13` to `24` of the node `7763` pass. -/
theorem node7763_second : fieldsCheck 13 12 7763 node7763 = true := by
  cega

/-- The stored value of the node `7764`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7764 : ℕ :=
  consChunk 288 0x800000000000001aa0bd1f9880000000000000142cd192287ffffffffffffff5ef492a08 <|
  consChunk 288 0x800000000000003301c98eb87fffffffffffffceedf5abe17fffffffffffffd836d917df <|
  consChunk 288 0x7fffffffffffffe31ed28c9c800000000000000e94da3e207fffffffffffffd6ab63bb61 <|
  consChunk 288 0x8000000000000002be1443cd7ffffffffffffff7f7d2e6fd800000000000001007f5e5b3 <|
  consChunk 288 0x7ffffffffffffff8e3a1e4c57ffffffffffffff5976337ea8000000000000005a79dfa60 <|
  consChunk 288 0x7ffffffffffffffb6deb93ce8000000000000009b58914b48000000000000001e9485edc <|
  consChunk 288 0x7fffffffffffffffefc900da8000000000000009751a67bd7ffffffffffffff9cc4777d4 <|
  consChunk 288 0x7ffffffffffffffc4db5d0788000000000000000ffe5cb297ffffffffffffff763a13bea <|
  consChunk 288 0x800000041b7bff7cb6173ad080000003fde8dc6f66795c697fffffffffffffff6ea6f0ce <|
  consChunk 288 0x800000016cb1e7e72ee0ee95800000022bd0aaff1817a8d68000000365609e56f153e7c3 <|
  consChunk 288 0x800000000e1fe8c08883a40980000000821fad15b9c1d33980000000edc44141e229a92c <|
  consChunk 288 0x800000001604813d895c4748800000002ad4e4fc8c75a70b800000004dfa40688f663428 <|
  consChunk 288 0x8000000004e35d3a93508c0e800000000ce73d16b376fede800000000704d4ba300c60ef <|
  consChunk 288 0x800000000b001211409f37d180000000005adb0e55c5b139800000000b7f917408559059 <|
  consChunk 288 0x8000000004ee463448dc51fe800000000627b0610298fb96800000000185c6637beaffb4 <|
  consChunk 288 0x80000000003911a90e16ae818000000005ae778d99fae67d80000000008b70c68b0024d4 <|
  consChunk 288 0x80000000000000002135233a800000000017455216d7eef88000000002a5de682d2b2363 <|
  0x800000000007c747d5b90abe800000000007c6b54058b51580000000000000000285cdb3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7764` pass. -/
theorem node7764_first : firstCheck 7764 node7764 = true := by
  cega

/-- The fields `13` to `24` of the node `7764` pass. -/
theorem node7764_second : fieldsCheck 13 12 7764 node7764 = true := by
  cega

/-- The stored value of the node `7765`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7765 : ℕ :=
  consChunk 288 0x800000000000001736523a328000000000000010975268e97ffffffffffffff95f28ac24 <|
  consChunk 288 0x80000000000000314dea2db87fffffffffffffd1328ff5e87fffffffffffffdb09fd498b <|
  consChunk 288 0x7fffffffffffffe3d688e05b800000000000000e3aa3b1827fffffffffffffd7c28edbbc <|
  consChunk 288 0x80000000000000027a5e59427ffffffffffffff86a320728800000000000000f84e8603e <|
  consChunk 288 0x7ffffffffffffff95e0527d37ffffffffffffff5e173110f80000000000000052e0c23db <|
  consChunk 288 0x7ffffffffffffffba53c8173800000000000000949d1df758000000000000001f0864d38 <|
  consChunk 288 0x800000000000000000a676928000000000000009356e28fd7ffffffffffffffa016b317a <|
  consChunk 288 0x7ffffffffffffffc52da2cb98000000000000001133089397ffffffffffffff786207ab8 <|
  consChunk 288 0x80000004147611a89e7ce1f680000003f694dda59749fdab7fffffffffffffff5bfa85d5 <|
  consChunk 288 0x800000016b76cc196a20ecec800000022934d74d4d5ebf1a80000003604c9658833706b6 <|
  consChunk 288 0x800000000e1e1ccf2d1269bb800000008202861652fd811b80000000ed4a1069a622657e <|
  consChunk 288 0x8000000015f25ae2bac9ec7e800000002ac42e34bd400236800000004decde18f617af0e <|
  consChunk 288 0x8000000004d85dc1a3dc9792800000000cd548bc7774764e8000000006fdd6d4a80a511e <|
  consChunk 288 0x800000000aece39779f2210b80000000005995e7dcdf9df7800000000b6b39bd79b47ea3 <|
  consChunk 288 0x8000000004ebcd308b3a11ff8000000006213329b5020716800000000183d17a36cbb6f1 <|
  consChunk 288 0x800000000039fc2525d027e38000000005b302ee6a21742080000000008c0161392d2a57 <|
  consChunk 288 0x800000000000000021257f2d800000000017d69710025d658000000002aa9db1d119d7ef <|
  0x800000000007bef6788fb0a2800000000007be638aa2b2f480000000000000000284a262

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7765` pass. -/
theorem node7765_first : firstCheck 7765 node7765 = true := by
  cega

/-- The fields `13` to `24` of the node `7765` pass. -/
theorem node7765_second : fieldsCheck 13 12 7765 node7765 = true := by
  cega

/-- The stored value of the node `7766`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7766 : ℕ :=
  consChunk 288 0x8000000000000013cf2279b4800000000000000d06bbf1de7ffffffffffffffcc94364da <|
  consChunk 288 0x800000000000002f97bcf7a77fffffffffffffd3786c93407fffffffffffffdddc707700 <|
  consChunk 288 0x7fffffffffffffe48f129757800000000000000ddfc16d437fffffffffffffd8dbc70e0f <|
  consChunk 288 0x80000000000000023796027f7ffffffffffffff8db50e783800000000000000f0271446c <|
  consChunk 288 0x7ffffffffffffff9d80fd80f7ffffffffffffff62ba692fe8000000000000004b58d49bc <|
  consChunk 288 0x7ffffffffffffffbdd53ccdd8000000000000008ddafac678000000000000001f7db0faf <|
  consChunk 288 0x80000000000000001118ed888000000000000008f43790987ffffffffffffffa36d2fc93 <|
  consChunk 288 0x7ffffffffffffffc581a0db78000000000000001263410fe7ffffffffffffff7a9e6335c <|
  consChunk 288 0x800000040d68c613739b82e480000003ef3c0e9e7ae8db797fffffffffffffff49150ce4 <|
  consChunk 288 0x800000016a356d1a5dd982348000000226912e3bde540504800000035b2f96787f3fff9d <|
  consChunk 288 0x800000000e1c230fc82281db8000000081e37002e701f71380000000eccb95f3e5ae2fba <|
  consChunk 288 0x8000000015e059f8795d4c5d800000002ab38778cc35685b800000004ddef5486a6dff35 <|
  consChunk 288 0x8000000004cd5da02c0903f9800000000cc36f23c52802138000000006f6e9064f322f58 <|
  consChunk 288 0x800000000ad96e8727b6478080000000005854117a25e0ab800000000b56d5c11592a16e <|
  consChunk 288 0x8000000004e901d477ef257d80000000061a76662932723d800000000181c8249e0451b6 <|
  consChunk 288 0x80000000003ae60820188f288000000005b74d246cde4d3380000000008c894c54435f2f <|
  consChunk 288 0x80000000000000002115cc128000000000186d43312c6e4a8000000002af65641d9df6aa <|
  0x800000000007b697b286b30f800000000007b6046c64c08c80000000000000000283706d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7766` pass. -/
theorem node7766_first : firstCheck 7766 node7766 = true := by
  cega

/-- The fields `13` to `24` of the node `7766` pass. -/
theorem node7766_second : fieldsCheck 13 12 7766 node7766 = true := by
  cega

/-- The stored value of the node `7767`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7767 : ℕ :=
  consChunk 288 0x80000000000000106bf703d780000000000000097bdb505c80000000000000002cd9cc77 <|
  consChunk 288 0x800000000000002ddfbfeaf47fffffffffffffd5bef3eadf7fffffffffffffe0ad83237c <|
  consChunk 288 0x7fffffffffffffe548276194800000000000000d8452728f7fffffffffffffd9f6af31ee <|
  consChunk 288 0x8000000000000001f5ddee0a7ffffffffffffff94afbb33c800000000000000e80cbc4a2 <|
  consChunk 288 0x7ffffffffffffffa518bc8647ffffffffffffff675f3bbef80000000000000043e57fefe <|
  consChunk 288 0x7ffffffffffffffc160fdd3480000000000000087149bdf78000000000000001ff37cc8c <|
  consChunk 288 0x8000000000000000212237dd8000000000000008b194d2687ffffffffffffffa6c7188ed <|
  consChunk 288 0x7ffffffffffffffc5d778620800000000000000138ee1e057ffffffffffffff7cee67278 <|
  consChunk 288 0x800000040654abb010aaf07980000003e7def3bf1ea347a77fffffffffffffff35f9b401 <|
  consChunk 288 0x8000000168edfef20c06f6098000000223e600f055fd9a0f80000003560a19eabdc9b6e9 <|
  consChunk 288 0x800000000e19fce165a5efc28000000081c2781d0bfa632780000000ec48f001d85ec471 <|
  consChunk 288 0x8000000015ce81e0ca4914b8800000002aa2f593cd07c00a800000004dd08d298b93bc46 <|
  consChunk 288 0x8000000004c25d9a054f954e800000000cb1b452c3fbe9268000000006f00c8532cc9f9b <|
  consChunk 288 0x800000000ac5b79e8c39c08c80000000005715ab670b2ecb800000000b426b15575fa70e <|
  consChunk 288 0x8000000004e5e57addafb04d8000000006137b1477b80c9f80000000017fac6c33a3361e <|
  consChunk 288 0x80000000003bcf0f33a2302f8000000005bb5403e4bf329b80000000008d087ef290e18d <|
  consChunk 288 0x80000000000000002106078580000000001909580b2942da8000000002b43481155f2f85 <|
  0x800000000007ae2bae332b56800000000007ad98103c40bc8000000000000000028237e8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7767` pass. -/
theorem node7767_first : firstCheck 7767 node7767 = true := by
  cega

/-- The fields `13` to `24` of the node `7767` pass. -/
theorem node7767_second : fieldsCheck 13 12 7767 node7767 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
