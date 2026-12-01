/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0651
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5304` to `5311` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5304` to `5311`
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

* `node5304` to `node5311`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5304_first`, `_second` to `node5311_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5304`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5304 : ℕ :=
  consChunk 288 0x80000000000000078d5bc658800000000000002049f0ddad7fffffffffffffbfae36a3e1 <|
  consChunk 288 0x80000000000000052543a0057ffffffffffffff83b2755cc7ffffffffffffff676e0beab <|
  consChunk 288 0x7ffffffffffffffd137c2e13800000000000000384a989f27ffffffffffffffbc9a77ba4 <|
  consChunk 288 0x800000000000000187a2d10f7ffffffffffffffe83cf8700800000000000000318da53fa <|
  consChunk 288 0x7ffffffffffffffed116de227ffffffffffffffeda36903d800000000000000180b9dbe0 <|
  consChunk 288 0x7fffffffffffffffa20893e98000000000000001612ff29f800000000000000000bc617e <|
  consChunk 288 0x7fffffffffffffffcce38acd8000000000000000d0d346517fffffffffffffff54d16883 <|
  consChunk 288 0x7fffffffffffffff6a46fe3b7fffffffffffffffd550f8727fffffffffffffff207216d2 <|
  consChunk 288 0x800000000008f61946555d1b8000000001447fc994e4bc147ffffffffffffffff5fe0ba7 <|
  consChunk 288 0x80000000000005d7ad130a848000000000004cf40bc22ea7800000000000364dd5d57abc <|
  consChunk 288 0x80000000000017b090c779b580000000000002d1fc1fe45f80000000000010d2744ebabb <|
  consChunk 288 0x800000000000023b0bff3e16800000000000006b9d8649658000000000000831192db053 <|
  consChunk 288 0x800000000000002f9ce2aaf08000000000000022c4d8cde8800000000000000c2186af0a <|
  consChunk 288 0x800000000000001b30745c5780000000000000028bda3664800000000000008952268ab6 <|
  consChunk 288 0x800000000000001928b7ce118000000000000048bcf75068800000000000000478eec77f <|
  consChunk 288 0x8000000000000007a06cbb0f800000000000000e91d4f41a800000000000000ea2c5f6d0 <|
  consChunk 288 0x8000000000000003dc5ee0ee8000000000000003d1b9ada780000000000000246158ddd5 <|
  0x800000000000b601893e10b6800000000000494baaaa6be58000000000000000385267b8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5304` pass. -/
theorem node5304_first : firstCheck 5304 node5304 = true := by
  cega

/-- The fields `13` to `24` of the node `5304` pass. -/
theorem node5304_second : fieldsCheck 13 12 5304 node5304 = true := by
  cega

/-- The stored value of the node `5305`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5305 : ℕ :=
  consChunk 288 0x80000000000000076f58bdcc800000000000001fbdfbc9517fffffffffffffc095d3734b <|
  consChunk 288 0x80000000000000050f97eec17ffffffffffffff85b0e45bb7ffffffffffffff69f4996e4 <|
  consChunk 288 0x7ffffffffffffffd1fe28a96800000000000000376aeb3bf7ffffffffffffffbdb40b71d <|
  consChunk 288 0x8000000000000001814248fa7ffffffffffffffe8a19526a80000000000000030c0a4384 <|
  consChunk 288 0x7ffffffffffffffed60dad257ffffffffffffffedefb7c8380000000000000017a7aedf8 <|
  consChunk 288 0x7fffffffffffffffa393508280000000000000015b72aaf9800000000000000000c56080 <|
  consChunk 288 0x7fffffffffffffffcda8ef908000000000000000cd6c057c7fffffffffffffff579f4710 <|
  consChunk 288 0x7fffffffffffffff6cb9ddac7fffffffffffffffd60301dc7fffffffffffffff24133677 <|
  consChunk 288 0x800000000008e2c0575994b4800000000142642d944a9ea67ffffffffffffffff627d856 <|
  consChunk 288 0x80000000000005cf4f97b7b18000000000004c03d51741c08000000000003627789a316a <|
  consChunk 288 0x80000000000017921b5e921680000000000002c33a434bc28000000000001092007d0637 <|
  consChunk 288 0x80000000000002324eaf10ef8000000000000069d100758b80000000000008143395ecdd <|
  consChunk 288 0x800000000000002ea76ec7d38000000000000021c45ce524800000000000000bcdbcaca7 <|
  consChunk 288 0x800000000000001a7929148e80000000000000028a6d67d38000000000000086afa54cc2 <|
  consChunk 288 0x80000000000000188a3992708000000000000047b2de89688000000000000004551e7777 <|
  consChunk 288 0x80000000000000079068bf63800000000000000e30fac2f0800000000000000e94cf3883 <|
  consChunk 288 0x8000000000000003cc3adbb48000000000000003cb3ead808000000000000023c99f2cb6 <|
  0x800000000000b5abc9bf51f880000000000048fbda3c4009800000000000000038141fbb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5305` pass. -/
theorem node5305_first : firstCheck 5305 node5305 = true := by
  cega

/-- The fields `13` to `24` of the node `5305` pass. -/
theorem node5305_second : fieldsCheck 13 12 5305 node5305 = true := by
  cega

/-- The stored value of the node `5306`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5306 : ℕ :=
  consChunk 288 0x800000000000000750f356c1800000000000001f33ac2e487fffffffffffffc17ace43bf <|
  consChunk 288 0x8000000000000004f99a8f187ffffffffffffff87b2635e17ffffffffffffff6c7c6c3fb <|
  consChunk 288 0x7ffffffffffffffd2ca69991800000000000000368b75aa87ffffffffffffffbed2ab955 <|
  consChunk 288 0x80000000000000017abbfc907ffffffffffffffe90b230ea8000000000000002feef11f9 <|
  consChunk 288 0x7ffffffffffffffedb3c7f617ffffffffffffffee3a7193b800000000000000173fc7e22 <|
  consChunk 288 0x7fffffffffffffffa5520476800000000000000155a439ed800000000000000000f1c1b5 <|
  consChunk 288 0x7fffffffffffffffce4b7ad38000000000000000c9de84b77fffffffffffffff5a5d0b75 <|
  consChunk 288 0x7fffffffffffffff6f2f01bc7fffffffffffffffd692192c7fffffffffffffff27c141ed <|
  consChunk 288 0x800000000008cfbdd557d63f8000000001404bc859ec6db27ffffffffffffffff66b3d97 <|
  consChunk 288 0x80000000000005c76dc3902e8000000000004b1dc04cb38a80000000000035ffd8c4f7f2 <|
  consChunk 288 0x800000000000177329f82cd980000000000002b5e9f6ac6980000000000010558d7c8750 <|
  consChunk 288 0x800000000000022a59da5922800000000000006844c08d1880000000000007f964018eca <|
  consChunk 288 0x800000000000002db556f0bf8000000000000020eded38a7800000000000000b88066ef2 <|
  consChunk 288 0x8000000000000019d642336f800000000000000288841ca2800000000000008458213828 <|
  consChunk 288 0x8000000000000018023388df8000000000000046abd19f8f800000000000000439dc5db0 <|
  consChunk 288 0x80000000000000077ba6214a800000000000000ddab2f9c1800000000000000e89899daa <|
  consChunk 288 0x8000000000000003bc5fe8888000000000000003c20490e680000000000000233a5d2dc3 <|
  0x800000000000b5566053104580000000000048ac94abcc2f800000000000000037d62b58

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5306` pass. -/
theorem node5306_first : firstCheck 5306 node5306 = true := by
  cega

/-- The fields `13` to `24` of the node `5306` pass. -/
theorem node5306_second : fieldsCheck 13 12 5306 node5306 = true := by
  cega

/-- The stored value of the node `5307`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5307 : ℕ :=
  consChunk 288 0x8000000000000007326633b6800000000000001eab31bb1d7fffffffffffffc25cfbdcd4 <|
  consChunk 288 0x8000000000000004e379d8b37ffffffffffffff89b3edf3c7ffffffffffffff6f025a68e <|
  consChunk 288 0x7ffffffffffffffd39a0bb0380000000000000035ad13fbf7ffffffffffffffbff3c5360 <|
  consChunk 288 0x8000000000000001742194a77ffffffffffffffe977d7a568000000000000002f1aad6e4 <|
  consChunk 288 0x7ffffffffffffffee08e925e7ffffffffffffffee83af25c80000000000000016d564a0b <|
  consChunk 288 0x7fffffffffffffffa734f04280000000000000014fcfa252800000000000000001379279 <|
  consChunk 288 0x7fffffffffffffffced400ba8000000000000000c638c3767fffffffffffffff5d0bf7bc <|
  consChunk 288 0x7fffffffffffffff71a339da7fffffffffffffffd70702b87fffffffffffffff2b74bebc <|
  consChunk 288 0x800000000008bd0abe5a517b80000000013e36ada30d38997ffffffffffffffff6c111bb <|
  consChunk 288 0x80000000000005c02d482b8d8000000000004a40cb44d07580000000000035d7a0720b88 <|
  consChunk 288 0x8000000000001753d8d6d51280000000000002a9f162647a800000000000101cbc305693 <|
  consChunk 288 0x80000000000002231b48cec58000000000000067000dedd380000000000007e0773fd5af <|
  consChunk 288 0x800000000000002cc689a436800000000000002042687547800000000000000b51fe3abe <|
  consChunk 288 0x800000000000001946d116aa800000000000000286bbbaf9800000000000008246493eb0 <|
  consChunk 288 0x80000000000000178fdc66fc8000000000000045a78e069f80000000000000042823766d <|
  consChunk 288 0x80000000000000076340da34800000000000000d8e571119800000000000000e80f57cb8 <|
  consChunk 288 0x8000000000000003accc9b0c8000000000000003b6d09e678000000000000022b2c1f8a7 <|
  0x800000000000b5012bc3f9c6800000000000485dc26718da800000000000000037989aee

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5307` pass. -/
theorem node5307_first : firstCheck 5307 node5307 = true := by
  cega

/-- The fields `13` to `24` of the node `5307` pass. -/
theorem node5307_second : fieldsCheck 13 12 5307 node5307 = true := by
  cega

/-- The stored value of the node `5308`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5308 : ℕ :=
  consChunk 288 0x8000000000000007140eef76800000000000001e24e0affa7fffffffffffffc33c0f7375 <|
  consChunk 288 0x8000000000000004cd7fdec17ffffffffffffff8bb0a96a87ffffffffffffff71813c8cb <|
  consChunk 288 0x7ffffffffffffffd469250bf80000000000000034d12f2567ffffffffffffffc1133a5f2 <|
  consChunk 288 0x80000000000000016d8ed4bf7ffffffffffffffe9e4e12208000000000000002e474179e <|
  consChunk 288 0x7ffffffffffffffee5e322ac7ffffffffffffffeecb91f41800000000000000166ae3023 <|
  consChunk 288 0x7fffffffffffffffa9234fc080000000000000014a0682f98000000000000000018781f6 <|
  consChunk 288 0x7fffffffffffffffcf5018588000000000000000c290fef97fffffffffffffff5fadc7bb <|
  consChunk 288 0x7fffffffffffffff74113af97fffffffffffffffd76f546e7fffffffffffffff2f21b16b <|
  consChunk 288 0x800000000008aa99f394b19080000000013c250f6db67df57ffffffffffffffff71e2b57 <|
  consChunk 288 0x80000000000005b9932aa9b1800000000000496ab3f82a7980000000000035af91885409 <|
  consChunk 288 0x80000000000017345e90ce24800000000000029ef803ee038000000000000fe69a9357b7 <|
  consChunk 288 0x800000000000021c607076408000000000000065faf14f9d80000000000007c8e83812ab <|
  consChunk 288 0x800000000000002bdb3d69e5800000000000001fb9c9e220800000000000000b29c6231a <|
  consChunk 288 0x8000000000000018c625c433800000000000000285a68b41800000000000008067e4c8cc <|
  consChunk 288 0x80000000000000172e207fd38000000000000044a60dbacb80000000000000041ed16890 <|
  consChunk 288 0x80000000000000074924eb51800000000000000d49436013800000000000000e7a7fa39b <|
  consChunk 288 0x80000000000000039d7f8eb58000000000000003aad5b4f9800000000000002230b8e257 <|
  0x800000000000b4ac162f6977800000000000480f5430832e8000000000000000375b7874

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5308` pass. -/
theorem node5308_first : firstCheck 5308 node5308 = true := by
  cega

/-- The fields `13` to `24` of the node `5308` pass. -/
theorem node5308_second : fieldsCheck 13 12 5308 node5308 = true := by
  cega

/-- The stored value of the node `5309`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5309 : ℕ :=
  consChunk 288 0x8000000000000006f659009f800000000000001da11c7ea77fffffffffffffc417aec959 <|
  consChunk 288 0x8000000000000004b801ba3f7ffffffffffffff8da2ff9a47ffffffffffffff73f31cd31 <|
  consChunk 288 0x7ffffffffffffffd5333c0ac80000000000000033f969ac37ffffffffffffffc22c4f4f9 <|
  consChunk 288 0x80000000000000016723624f7ffffffffffffffea4f071c08000000000000002d7898b2e <|
  consChunk 288 0x7ffffffffffffffeeb14b8647ffffffffffffffef123e4358000000000000001602fbc68 <|
  consChunk 288 0x7fffffffffffffffab00d3eb8000000000000001445d1aab800000000000000001d03ee2 <|
  consChunk 288 0x7fffffffffffffffcfcf22868000000000000000bf00bd8f7fffffffffffffff62445d67 <|
  consChunk 288 0x7fffffffffffffff7672d5d47fffffffffffffffd7da7ced7fffffffffffffff32ba51f1 <|
  consChunk 288 0x800000000008985b05d9ec1980000000013a17311ee3d4157ffffffffffffffff775d623 <|
  consChunk 288 0x80000000000005b381fe212b8000000000004898773034a980000000000035885fc09005 <|
  consChunk 288 0x8000000000001714ffa807b480000000000002947787bf108000000000000fb1d6ab3693 <|
  consChunk 288 0x8000000000000215df85623b80000000000000651d26ada980000000000007b1fa1d934e <|
  consChunk 288 0x800000000000002af3f0fa9b800000000000001f434c2733800000000000000b09941197 <|
  consChunk 288 0x80000000000000184ccb242f8000000000000002853a0358800000000000007ea0b9fc0b <|
  consChunk 288 0x8000000000000016d43da5238000000000000043a79f29b1800000000000000419fda446 <|
  consChunk 288 0x80000000000000072f464f5e800000000000000d07867713800000000000000e74c5c380 <|
  consChunk 288 0x80000000000000038e77669880000000000000039f32823f8000000000000021b188b6fe <|
  0x800000000000b4571ba9738980000000000047c147d0ab758000000000000000371ec3ee

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5309` pass. -/
theorem node5309_first : firstCheck 5309 node5309 = true := by
  cega

/-- The fields `13` to `24` of the node `5309` pass. -/
theorem node5309_second : fieldsCheck 13 12 5309 node5309 = true := by
  cega

/-- The stored value of the node `5310`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5310 : ℕ :=
  consChunk 288 0x8000000000000006d9a5e91f800000000000001d203f79c37fffffffffffffc4ef88e028 <|
  consChunk 288 0x8000000000000004a34cad527ffffffffffffff8f85de3f87ffffffffffffff76528e2e4 <|
  consChunk 288 0x7ffffffffffffffd5f4437098000000000000003327410ff7ffffffffffffffc33ab68c0 <|
  consChunk 288 0x800000000000000160fbcaf57ffffffffffffffeab35f2ef8000000000000002cb244366 <|
  consChunk 288 0x7ffffffffffffffef0015e877ffffffffffffffef57d4b1580000000000000015a02980c <|
  consChunk 288 0x7fffffffffffffffacb3ce0f80000000000000013ee5c91780000000000000000202387e <|
  consChunk 288 0x7fffffffffffffffd05ef7c88000000000000000bb9f35437fffffffffffffff64d165d0 <|
  consChunk 288 0x7fffffffffffffff78c25a2f7fffffffffffffffd8566e6d7fffffffffffffff36321a1a <|
  consChunk 288 0x800000000008863dba05dc7a8000000001380d5725d835d57ffffffffffffffff7bc94c9 <|
  consChunk 288 0x80000000000005adc89af55980000000000047c70125a62180000000000035629a67c9b3 <|
  consChunk 288 0x80000000000016f6001cabe18000000000000289dce352ec8000000000000f7d0d92b9ba <|
  consChunk 288 0x800000000000020f487580468000000000000064453890f6800000000000079ae421d38e <|
  consChunk 288 0x800000000000002a115c5af9800000000000001ec9ac22d5800000000000000ae94be99f <|
  consChunk 288 0x8000000000000017d28fe958800000000000000284beb8f4800000000000007cd130b166 <|
  consChunk 288 0x800000000000001677eae6f48000000000000042ace9eb0d800000000000000413e0f996 <|
  consChunk 288 0x800000000000000717237746800000000000000cc50ae718800000000000000e6dd1e603 <|
  consChunk 288 0x80000000000000037fb2cd32800000000000000394a8aa948000000000000021329d3fee <|
  0x800000000000b40240c7b3cb80000000000047739e7b031b800000000000000036e27ab7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5310` pass. -/
theorem node5310_first : firstCheck 5310 node5310 = true := by
  cega

/-- The fields `13` to `24` of the node `5310` pass. -/
theorem node5310_second : fieldsCheck 13 12 5310 node5310 = true := by
  cega

/-- The stored value of the node `5311`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5311 : ℕ :=
  consChunk 288 0x8000000000000006be37db1a800000000000001ca284d9517fffffffffffffc5c36a553a <|
  consChunk 288 0x80000000000000048f95368c7ffffffffffffff9155d5a947ffffffffffffff789be1898 <|
  consChunk 288 0x7ffffffffffffffd6a97be6c800000000000000325bb87427ffffffffffffffc43b81aad <|
  consChunk 288 0x80000000000000015b2b4c697ffffffffffffffeb0fee75c8000000000000002bf6b3b73 <|
  consChunk 288 0x7ffffffffffffffef491fd5f7ffffffffffffffef9c6c96e80000000000000015441ef12 <|
  consChunk 288 0x7fffffffffffffffae2ab60b800000000000000139ad063b80000000000000000212f2b8 <|
  consChunk 288 0x7fffffffffffffffd108f57d8000000000000000b87c44b27fffffffffffffff67560a89 <|
  consChunk 288 0x7fffffffffffffff7afbda227fffffffffffffffd8eca64d7fffffffffffffff3980841f <|
  consChunk 288 0x8000000000087435728a570080000000013607b69da3c9757ffffffffffffffff7ea96b7 <|
  consChunk 288 0x80000000000005a8378cbda780000000000046f3e0a85160800000000000353e9d939222 <|
  consChunk 288 0x80000000000016d795bfa7d6800000000000027eaf54ee088000000000000f47208c1aa1 <|
  consChunk 288 0x80000000000002085959e360800000000000006354cf2120800000000000078302e6e769 <|
  consChunk 288 0x800000000000002934466c19800000000000001e3a264373800000000000000ac18b2237 <|
  consChunk 288 0x800000000000001750d587b980000000000000028353aaa1800000000000007adedb258f <|
  consChunk 288 0x8000000000000016106235298000000000000041b6c9249d800000000000000407120071 <|
  consChunk 288 0x800000000000000701ba77eb800000000000000c7ebb01b0800000000000000e63cdda1a <|
  consChunk 288 0x80000000000000037130744180000000000000038ba4fc668000000000000020b2256941 <|
  0x800000000000b3ad983aca5e8000000000004726631ff610800000000000000036a69304

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5311` pass. -/
theorem node5311_first : firstCheck 5311 node5311 = true := by
  cega

/-- The fields `13` to `24` of the node `5311` pass. -/
theorem node5311_second : fieldsCheck 13 12 5311 node5311 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
