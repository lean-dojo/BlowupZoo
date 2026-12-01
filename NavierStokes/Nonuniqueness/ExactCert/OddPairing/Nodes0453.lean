/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0441
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3624` to `3631` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3624` to `3631`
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

* `node3624` to `node3631`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3624_first`, `_second` to `node3631_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3624`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3624 : ℕ :=
  consChunk 288 0x80000000000003ffff49ab958000000000000484032cdb9f7ffffffffffffb89147c4bbd <|
  consChunk 288 0x80000000000001c1f98e599d7ffffffffffffdb28ae44af27ffffffffffffcf4a065c3a2 <|
  consChunk 288 0x7ffffffffffffeec81b441f3800000000000006ea17774977ffffffffffffeb4bd160ee8 <|
  consChunk 288 0x800000000000005c9af38d237fffffffffffff59492b85dd80000000000000def971fbef <|
  consChunk 288 0x7fffffffffffff93c6d6ee4a7fffffffffffffa54a12debe8000000000000079accf8018 <|
  consChunk 288 0x7fffffffffffffdf37ad9ac980000000000000622faa66eb800000000000001b000a8c9c <|
  consChunk 288 0x7ffffffffffffff9c9f269e0800000000000003b01d8aeed7fffffffffffffc4b364f417 <|
  consChunk 288 0x7fffffffffffffcb2148950f7fffffffffffffff0ee9791b7fffffffffffffc11e0607e8 <|
  consChunk 288 0x800000064d9f111426fbf53e8000000664eb6429176c963e80000000000000032d4a6306 <|
  consChunk 288 0x800000015a42cb9670284579800000027b19a40973168edc800000049c61ac7c678db884 <|
  consChunk 288 0x800000000c2f578499224041800000006e189e3abd63a20280000000c74b83663e5dcc10 <|
  consChunk 288 0x800000001d9217b494d11c468000000034d9c344d7f0aa3e800000004f0f0f87121c634e <|
  consChunk 288 0x8000000009572b9792424cf9800000000f35235a56ff7b378000000008d82ef1a8514481 <|
  consChunk 288 0x80000000091642999079ddf28000000000df9db3f6a824d0800000000b8be7800dd8c00e <|
  consChunk 288 0x80000000038383d444d72018800000000362b783e89f3b12800000000118f88aab434545 <|
  consChunk 288 0x800000000019d54e4b6f3c2a80000000049fa536d32a40fb800000000030f58758908fdf <|
  consChunk 288 0x8000000000000000415db26980000000000814e4150fece6800000000341f047b474610b <|
  0x80000000000c27e43c5cf3a980000000000c28cffb3bd2ea8000000000000000033a18b8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3624` pass. -/
theorem node3624_first : firstCheck 3624 node3624 = true := by
  cega

/-- The fields `13` to `24` of the node `3624` pass. -/
theorem node3624_second : fieldsCheck 13 12 3624 node3624 = true := by
  cega

/-- The stored value of the node `3625`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3625 : ℕ :=
  consChunk 288 0x80000000000003f47230d22980000000000004756204add77ffffffffffffb985c005421 <|
  consChunk 288 0x80000000000001be286c30577ffffffffffffdb7a269a1f67ffffffffffffcfc3e02dec6 <|
  consChunk 288 0x7ffffffffffffeef8eab7d46800000000000006d8005618f7ffffffffffffeb7dd4e6666 <|
  consChunk 288 0x800000000000005bd553f8677fffffffffffff5b085f661080000000000000dc6fb3a4d8 <|
  consChunk 288 0x7fffffffffffff94860c8a4b7fffffffffffffa6574963d48000000000000078ad8eefb8 <|
  consChunk 288 0x7fffffffffffffdf99f5bd748000000000000061880f5207800000000000001adaa3dd0d <|
  consChunk 288 0x7ffffffffffffff9c8b38a83800000000000003a43c436577fffffffffffffc5136704d1 <|
  consChunk 288 0x7fffffffffffffcbd6472ada7fffffffffffffff1df1b9147fffffffffffffc20d9f78a3 <|
  consChunk 288 0x800000064d1b42e6edb400a88000000663b44fa5e9c0e77980000000000000030063444a <|
  consChunk 288 0x800000015b7928c175a59379800000027c882feffdd1be48800000049d3dde538c198ab0 <|
  consChunk 288 0x800000000c309b556889437a800000006e3bc804b0fd9bd880000000c7f4dfe8fcfbb4ac <|
  consChunk 288 0x800000001da2dc109f9be40e8000000034cf4819b0bdb444800000004ef75b628e4a86aa <|
  consChunk 288 0x8000000009568fd7a410cfda800000000f4f1f2dcfa607af8000000008e37bc45bb1edb5 <|
  consChunk 288 0x800000000920d00f7890e8ea8000000000dfe5a93d9ccfe1800000000b9f1060d0606474 <|
  consChunk 288 0x80000000037cbfe46476922a8000000003686e8afc23dd3480000000011788238f039f09 <|
  consChunk 288 0x80000000001a41c47980d50f8000000004988dc8fcfb19be800000000030f866ea35175e <|
  consChunk 288 0x8000000000000000408b132b80000000000811dc6f56a15f80000000034251e823cdc9a8 <|
  0x80000000000c247ac409402880000000000c256165617d748000000000000000033a33df

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3625` pass. -/
theorem node3625_first : firstCheck 3625 node3625 = true := by
  cega

/-- The fields `13` to `24` of the node `3625` pass. -/
theorem node3625_second : fieldsCheck 13 12 3625 node3625 = true := by
  cega

/-- The stored value of the node `3626`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3626 : ℕ :=
  consChunk 288 0x80000000000003e8df9b5f078000000000000466c05d935d7ffffffffffffba7a1a2b28c <|
  consChunk 288 0x80000000000001ba523bb03a7ffffffffffffdbcc28b27b07ffffffffffffd03e45db72d <|
  consChunk 288 0x7ffffffffffffef29a6d52f5800000000000006c5edf56e17ffffffffffffebafe279a76 <|
  consChunk 288 0x800000000000005b0c8d08437fffffffffffff5ccafd4a8b80000000000000d9e501c4b6 <|
  consChunk 288 0x7fffffffffffff9547bc9d447fffffffffffffa7656747c88000000000000077aa2f348f <|
  consChunk 288 0x7fffffffffffffdffa4f2c298000000000000060e00cbdee800000000000001ab42e88a3 <|
  consChunk 288 0x7ffffffffffffff9c768cf32800000000000003988a1bd847fffffffffffffc5732dfc0d <|
  consChunk 288 0x7fffffffffffffcc8dc504f77fffffffffffffff2ba14b827fffffffffffffc2fbf4b6e3 <|
  consChunk 288 0x800000064c8f8665bb66789a8000000662769a3e9eceb8148000000000000002d55ff6ed <|
  consChunk 288 0x800000015cae95e33f483d64800000027df2a9889fe3b5c8800000049e12770133734af6 <|
  consChunk 288 0x800000000c31f4aa541e45e5800000006e5fc5abdc1437e880000000c89efe960fa0ba32 <|
  consChunk 288 0x800000001db2bc61a99d98eb8000000034c3c08ba6b45c0b800000004edf9960a4b4ef6a <|
  consChunk 288 0x800000000955d91b812a20be800000000f690693cf778fe48000000008ee8ce1b2692bf7 <|
  consChunk 288 0x80000000092ba4f053c30bca8000000000e0188aeb944133800000000bb28dbd6a7e74f4 <|
  consChunk 288 0x80000000037629ca716e863480000000036e3b03fcb44ed280000000011640dd56b882c3 <|
  consChunk 288 0x80000000001aab31ffd2e1a980000000049146c399d4153b800000000030fee29fb8c744 <|
  consChunk 288 0x80000000000000003fbd42d18000000000081a7e9f38400780000000034264a78ef35485 <|
  0x80000000000c2109a0c5347480000000000c21eb3053708f8000000000000000033a4122

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3626` pass. -/
theorem node3626_first : firstCheck 3626 node3626 = true := by
  cega

/-- The fields `13` to `24` of the node `3626` pass. -/
theorem node3626_second : fieldsCheck 13 12 3626 node3626 = true := by
  cega

/-- The stored value of the node `3627`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3627 : ℕ :=
  consChunk 288 0x80000000000003dd4788e9a080000000000004581e30febc7ffffffffffffbb6e5680e82 <|
  consChunk 288 0x80000000000001b676e18afc7ffffffffffffdc1eb520e427ffffffffffffd0b9374eecc <|
  consChunk 288 0x7ffffffffffffef5a5060398800000000000006b3dfaa96f7ffffffffffffebe1fc11ce2 <|
  consChunk 288 0x800000000000005a40a6c4027fffffffffffff5e90f1ef9a80000000000000d7596bb92c <|
  consChunk 288 0x7fffffffffffff960c06b11d7fffffffffffffa87468c51f8000000000000076a2a951ed <|
  consChunk 288 0x7fffffffffffffe058d8556d800000000000006037849e8c800000000000001a8cbd2610 <|
  consChunk 288 0x7ffffffffffffff9c61f9f368000000000000038d068cb5e7fffffffffffffc5d2c29c5b <|
  consChunk 288 0x7fffffffffffffcd479c80e27fffffffffffffff3810aa3c7fffffffffffffc3e8e7b3d7 <|
  consChunk 288 0x800000064bfc4e474e77aa43800000066132b614430e03e48000000000000002ac344536 <|
  consChunk 288 0x800000015de32d1bc63e02e3800000027f593de8387ef2d1800000049edfcca604fd349c <|
  consChunk 288 0x800000000c3365f93fd23b55800000006e84a9cf0559b99d80000000c949f4a961f1a681 <|
  consChunk 288 0x800000001dc1bc827db0ed818000000034b73b9501255164800000004ec7ddf5dd7471a9 <|
  consChunk 288 0x80000000095507c72c1cdaba800000000f82d7f3fac54f698000000008f9621f51708aed <|
  consChunk 288 0x800000000936c24940981c9f8000000000e0363d9bc746f6800000000bc65f732faf9357 <|
  consChunk 288 0x80000000036fc54dfe0532d08000000003741cc4c9f9f7ca800000000115234e7ff1b936 <|
  consChunk 288 0x80000000001b11657694cff9800000000489d4b75fa8c7c18000000000310923d00d1737 <|
  consChunk 288 0x80000000000000003ef429598000000000082e13541aa3f980000000034228022bc38282 <|
  0x80000000000c1d9137511b8680000000000c1e6dc0bce5e38000000000000000033a40a4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3627` pass. -/
theorem node3627_first : firstCheck 3627 node3627 = true := by
  cega

/-- The fields `13` to `24` of the node `3627` pass. -/
theorem node3627_second : fieldsCheck 13 12 3627 node3627 = true := by
  cega

/-- The stored value of the node `3628`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3628 : ℕ :=
  consChunk 288 0x80000000000003d1aa42058b80000000000004497bc56b547ffffffffffffbc6270b7472 <|
  consChunk 288 0x80000000000001b29674b02f7ffffffffffffdc71c8ff5447ffffffffffffd134b088444 <|
  consChunk 288 0x7ffffffffffffef8ae5cd8a7800000000000006a1d5b44257ffffffffffffec1421048d0 <|
  consChunk 288 0x800000000000005971b8c5727fffffffffffff605a1134c880000000000000d4cd1ffc84 <|
  consChunk 288 0x7fffffffffffff96d2f735307fffffffffffffa98446cbb98000000000000075970c0ef5 <|
  consChunk 288 0x7fffffffffffffe0b5a4e729800000000000005f8e65829b800000000000001a645d4f50 <|
  consChunk 288 0x7ffffffffffffff9c4e7cc9680000000000000381b1b87347fffffffffffffc63229aafd <|
  consChunk 288 0x7fffffffffffffce03a05dbb7fffffffffffffff435be5437fffffffffffffc4d4521aff <|
  consChunk 288 0x800000064b61f89e5fc61b0a800000065fe900516ea8070d800000000000000284cfd0b2 <|
  consChunk 288 0x800000015f17034191cadafa8000000280bc1172d0a8c8f3800000049fa625cec52cda69 <|
  consChunk 288 0x800000000c34f16aeb78a010800000006eaa8483717755a580000000c9f5d3b777d99e54 <|
  consChunk 288 0x800000001dcfdf81dbc62e5e8000000034a9c6b6d103d82d800000004eb03b5d801f0972 <|
  consChunk 288 0x8000000009541c3ee328893a800000000f9c911e67631ff2800000000903fb0efe79b559 <|
  consChunk 288 0x80000000094228ef5d56b0408000000000e03eb3be00a9ed800000000bda84e33689c9ae <|
  consChunk 288 0x80000000036995efac8c50a780000000037a13a1a66686e98000000001142fecc3c1bf42 <|
  consChunk 288 0x80000000001b743cbd0c7ff38000000004823c27de155a8480000000003117515e87a63b <|
  consChunk 288 0x80000000000000003e2faf2c8000000000084be3e5f5a4f28000000003419b9d1360af3d <|
  0x80000000000c1a11dabaaa8580000000000c1ae96996a8598000000000000000033a3286

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3628` pass. -/
theorem node3628_first : firstCheck 3628 node3628 = true := by
  cega

/-- The fields `13` to `24` of the node `3628` pass. -/
theorem node3628_second : fieldsCheck 13 12 3628 node3628 = true := by
  cega

/-- The stored value of the node `3629`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3629 : ℕ :=
  consChunk 288 0x80000000000003c60850bb43800000000000043ad9a685e67ffffffffffffbd56605dbbb <|
  consChunk 288 0x80000000000001aeb138eeac7ffffffffffffdcc55e4c7f37ffffffffffffd1b0aa05c0b <|
  consChunk 288 0x7ffffffffffffefbb63851048000000000000068fd120c067ffffffffffffec464e4fb3e <|
  consChunk 288 0x80000000000000589fe870987fffffffffffff622618f97480000000000000d240688900 <|
  consChunk 288 0x7fffffffffffff979c89891b7fffffffffffffaa94f739c6800000000000007487798d17 <|
  consChunk 288 0x7fffffffffffffe110bf22d7800000000000005ee4a94c34800000000000001a3b184dfb <|
  consChunk 288 0x7ffffffffffffff9c3d30321800000000000003768c5579d7fffffffffffffc6916431eb <|
  consChunk 288 0x7fffffffffffffcec19c7bef7fffffffffffffff4da1f7b57fffffffffffffc5be0658fc <|
  consChunk 288 0x800000064ac0bbaa314393eb800000065e99ae933ad860e880000000000000025f1ea4b0 <|
  consChunk 288 0x80000001604a215826745ca880000002821b35f2cd9203c780000004a065a9c45003b18f <|
  consChunk 288 0x800000000c36987fc6efdd69800000006ed16052dd97b3bc80000000caa2a51702c2bb11 <|
  consChunk 288 0x800000001ddd2683eff17c1080000000349b6c251cb2ea6f800000004e98bf275fe76350 <|
  consChunk 288 0x80000000095316edd6b84efe800000000fb62e9b563fb00280000000090e569c6fffa70b <|
  consChunk 288 0x80000000094dd94851bf49fc8000000000e031f9baa2ad50800000000beefc75097306f4 <|
  consChunk 288 0x8000000003639ebf11a06ff58000000003801f6f4d70e6bd80000000011366f3188dca35 <|
  consChunk 288 0x80000000001bd3a61828e2a080000000047a816b7f5c430d8000000000312993c7aac43a <|
  consChunk 288 0x80000000000000003d6fbd1e800000000008733c45517af0800000000340bf39969584a7 <|
  0x80000000000c168bbd206a9c80000000000c175e5cea798d8000000000000000033a16ec

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3629` pass. -/
theorem node3629_first : firstCheck 3629 node3629 = true := by
  cega

/-- The fields `13` to `24` of the node `3629` pass. -/
theorem node3629_second : fieldsCheck 13 12 3629 node3629 = true := by
  cega

/-- The stored value of the node `3630`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3630 : ℕ :=
  consChunk 288 0x80000000000003ba626ae348800000000000042c388e6c6e7ffffffffffffbe4a1a3ec4d <|
  consChunk 288 0x80000000000001aac78fff9e7ffffffffffffdd196cf44b27ffffffffffffd22d19ee072 <|
  consChunk 288 0x7ffffffffffffefebc497c1b8000000000000067dd3877017ffffffffffffec787f63bb5 <|
  consChunk 288 0x8000000000000057cb644ca87fffffffffffff63f4b8ae3080000000000000cfb3a12e6b <|
  consChunk 288 0x7fffffffffffff9868ad745a7fffffffffffffaba66dc34880000000000000737420f68b <|
  consChunk 288 0x7fffffffffffffe16a2b4f68800000000000005e3a518226800000000000001a10f49ff9 <|
  consChunk 288 0x7ffffffffffffff9c2f3a0e88000000000000036b97720ff7fffffffffffffc6f0709451 <|
  consChunk 288 0x7fffffffffffffcf8157fbce7fffffffffffffff570367d37fffffffffffffc6a5d286d8 <|
  consChunk 288 0x800000064a189b52f054ce24800000065d44c4eb09cb4afd80000000000000023b0a5d9d <|
  consChunk 288 0x80000001617c808f9844a1dd800000028376a4b9caf955f680000004a11e57ab9ed63c41 <|
  consChunk 288 0x800000000c385bd893e1a02a800000006ef94068598dbc0980000000cb50670aa29be9ca <|
  consChunk 288 0x800000001de99018cf9c3fe880000000348c31b482c879fe800000004e8170c82d945397 <|
  consChunk 288 0x800000000951f84aefccffaf800000000fcfab3e6b9cfc8380000000091872d174f2566a <|
  consChunk 288 0x800000000959d325c4e847b18000000000e0103e57274628800000000c03c346ed24df2c <|
  consChunk 288 0x80000000035de242facd394f80000000038640041e4f7ba9800000000112c85391b45920 <|
  consChunk 288 0x80000000001c2fa069cabe6a800000000472a899275f1b688000000000314017f9ad0a79 <|
  consChunk 288 0x80000000000000003cb43c6a800000000008a36c0090e62080000000033f92ae2ee0ad6c <|
  0x80000000000c12fee452068f80000000000c13cca0735da080000000000000000339edf7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3630` pass. -/
theorem node3630_first : firstCheck 3630 node3630 = true := by
  cega

/-- The fields `13` to `24` of the node `3630` pass. -/
theorem node3630_second : fieldsCheck 13 12 3630 node3630 = true := by
  cega

/-- The stored value of the node `3631`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3631 : ℕ :=
  consChunk 288 0x80000000000003aeb9531cbc800000000000041d9944fc127ffffffffffffbf3d925449a <|
  consChunk 288 0x80000000000001a6d9e43ed47ffffffffffffdd6dec492977ffffffffffffd2a9f5ba7fa <|
  consChunk 288 0x7fffffffffffff01c03c086c8000000000000066bdea4c107ffffffffffffecaaaf43158 <|
  consChunk 288 0x8000000000000056f45d81087fffffffffffff65c59bf5b280000000000000cd2729f593 <|
  consChunk 288 0x7fffffffffffff99374ed8297fffffffffffffacb89d562980000000000000725d35a47f <|
  consChunk 288 0x7fffffffffffffe1c1ec849b800000000000005d8f6209df8000000000000019e5f7fe67 <|
  consChunk 288 0x7ffffffffffffff9c25b388180000000000000360d41f8497fffffffffffffc74f4c392b <|
  consChunk 288 0x7fffffffffffffd042984add7fffffffffffffff5fa07b6c7fffffffffffffc78b849918 <|
  consChunk 288 0x80000006496969b617e0d32b800000065bea16be8db52a7c8000000000000002187ba941 <|
  consChunk 288 0x8000000162ae09b8bc6ef8178000000284ce3e2408a2f3ad80000004a1d0067ccd99c138 <|
  consChunk 288 0x800000000c3a3b2f4b78bcc5800000006f2220557a59d89b80000000cbff0c50cdaf1af0 <|
  consChunk 288 0x800000001df5182ef425c68f80000000347c18c6c9eb0236800000004e6a517e707ce335 <|
  consChunk 288 0x800000000950c0dab2917451800000000fe900172fbf8ef28000000009224cce80717f49 <|
  consChunk 288 0x80000000096615bc113427b78000000000dfd9d565464e8e800000000c18d51e54169381 <|
  consChunk 288 0x80000000035862791f8f3fa480000000038c753815264db580000000011253b8538f594c <|
  consChunk 288 0x80000000001c883a51fd16f080000000046ab586d26725038000000000315b102ddbb8e2 <|
  consChunk 288 0x80000000000000003bfd16ae800000000008dbc67bbb792980000000033e15e6cc1152b9 <|
  0x80000000000c0f6b24ed3a0b80000000000c103408ba8c6680000000000000000339b7ca

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3631` pass. -/
theorem node3631_first : firstCheck 3631 node3631 = true := by
  cega

/-- The fields `13` to `24` of the node `3631` pass. -/
theorem node3631_second : fieldsCheck 13 12 3631 node3631 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
