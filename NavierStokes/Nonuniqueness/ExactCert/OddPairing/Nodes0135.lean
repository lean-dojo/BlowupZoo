/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0123
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1080` to `1087` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1080` to `1087`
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

* `node1080` to `node1087`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1080_first`, `_second` to `node1087_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1080`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1080 : ℕ :=
  consChunk 288 0x80000000000002c5bb5d04848000000000000abe0c5857d47ffffffffffff43f8e30e692 <|
  consChunk 288 0x800000000000014c6a3ad5a07ffffffffffffd2659b2b2d67ffffffffffffd41c06d30c8 <|
  consChunk 288 0x7fffffffffffff4a0ce37b11800000000000008ca2bbf5417ffffffffffffe2299ce5443 <|
  consChunk 288 0x8000000000000078660159b27fffffffffffffdc0966507e800000000000015080535219 <|
  consChunk 288 0x8000000000000000b6ea5a9d7fffffffffffff9a60319c1180000000000000dd154b9cc8 <|
  consChunk 288 0x7fffffffffffff9f0689fa0e8000000000000099f3bc351480000000000000073f10abde <|
  consChunk 288 0x800000000000000879e7c4ed7ffffffffffffff609f8bfce7fffffffffffffb9c7cc61ac <|
  consChunk 288 0x7ffffffffffffffa2052f3d37ffffffffffffff82e0089df7fffffffffffff86361fe570 <|
  consChunk 288 0x800000000007da660b3ea33d80000000000d91b03f1f2f6e8000000000000017ec60ff89 <|
  consChunk 288 0x800000000001d699274c1d1e8000000000023e827442bae5800000000003390880f99877 <|
  consChunk 288 0x800000000001b6cf1e3fcfd380000000000219b9f074cb7f80000000000192850658f82d <|
  consChunk 288 0x8000000000011c76bd21410a800000000001043afb0a508e800000000000b5f45276e8ae <|
  consChunk 288 0x8000000000000534070930e6800000000001ab92cada096c800000000000a099deb6f5cf <|
  consChunk 288 0x8000000000003712e586a91c80000000000033025664e70280000000000166266526d6d1 <|
  consChunk 288 0x8000000000010400b7165b1e80000000000009d5d66dafdc800000000000fd7d90f6c100 <|
  consChunk 288 0x8000000000003aeafddcff5c8000000000006f9d31dea5cd800000000000226fbb0ebb6f <|
  consChunk 288 0x8000000000000136e2db08738000000000008d6aee0514b480000000000059e408f7e7d3 <|
  0x80000000000014ef9842feaa80000000000072e65efc504d8000000000000000b3055ea6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1080` pass. -/
theorem node1080_first : firstCheck 1080 node1080 = true := by
  cega

/-- The fields `13` to `24` of the node `1080` pass. -/
theorem node1080_second : fieldsCheck 13 12 1080 node1080 = true := by
  cega

/-- The stored value of the node `1081`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1081 : ℕ :=
  consChunk 288 0x80000000000002b0fc8e76388000000000000a6ea020c74a7ffffffffffff49681e3b34b <|
  consChunk 288 0x8000000000000142da086a327ffffffffffffd3b9729e8017ffffffffffffd55dff0750c <|
  consChunk 288 0x7fffffffffffff4f667471558000000000000088876023aa7ffffffffffffe3064060edb <|
  consChunk 288 0x800000000000007591af2f207fffffffffffffdd9f9facfb8000000000000146fd938d17 <|
  consChunk 288 0x80000000000000014002cd457fffffffffffff9d27dc5bf380000000000000d6cc3d4f16 <|
  consChunk 288 0x7fffffffffffffa1ccb805f980000000000000960106307d80000000000000069f1907f2 <|
  consChunk 288 0x8000000000000008b682ca547ffffffffffffff5cfde911c7fffffffffffffbbbdbff1b8 <|
  consChunk 288 0x7ffffffffffffffab9ed176d7ffffffffffffff8203b72b37fffffffffffff8946d85fc3 <|
  consChunk 288 0x8000000000079a8b34ebc70880000000000d28451fef722a800000000000001765554130 <|
  consChunk 288 0x800000000001c731df7422fd8000000000022b53b531d5e18000000000031dbae0aa1f0c <|
  consChunk 288 0x800000000001a9902192326c80000000000209786321abe180000000000185cc5c312083 <|
  consChunk 288 0x80000000000116d3d0a11b15800000000000fd8b8e64ce24800000000000b0c058e636ab <|
  consChunk 288 0x8000000000000504b148abcc8000000000019ebbe9e9a32d80000000000099b13d73ec9b <|
  consChunk 288 0x80000000000036bada183698800000000000306b1cb487c08000000000015efd96a27ecb <|
  consChunk 288 0x800000000000ff2a1973862380000000000009a09fe370b7800000000000f584567619db <|
  consChunk 288 0x800000000000379e90778c148000000000006dfc8ef6789080000000000021a9cc9ef324 <|
  consChunk 288 0x800000000000012de436feb880000000000087e8f76e8ebe80000000000058a18dc30b63 <|
  0x8000000000001493cd48f88980000000000070f44e85f0a08000000000000000b004bf5d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1081` pass. -/
theorem node1081_first : firstCheck 1081 node1081 = true := by
  cega

/-- The fields `13` to `24` of the node `1081` pass. -/
theorem node1081_second : fieldsCheck 13 12 1081 node1081 = true := by
  cega

/-- The stored value of the node `1082`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1082 : ℕ :=
  consChunk 288 0x800000000000029cf2217b918000000000000a21e593d6017ffffffffffff4ea8f473c17 <|
  consChunk 288 0x8000000000000139a09084a07ffffffffffffd501c72f36f7ffffffffffffd694eb7ee64 <|
  consChunk 288 0x7fffffffffffff548d26ee20800000000000008492d8fd997ffffffffffffe3db8778b61 <|
  consChunk 288 0x8000000000000072d0ab914e7fffffffffffffdf1eefbccd800000000000013dca1e38a3 <|
  consChunk 288 0x8000000000000001bb765a9c7fffffffffffff9fd95088b680000000000000d0b6c2e8c4 <|
  consChunk 288 0x7fffffffffffffa47cf9cd7480000000000000922b5838da8000000000000006072314ad <|
  consChunk 288 0x8000000000000008ecb11fca7ffffffffffffff59fcf2dc87fffffffffffffbda408742d <|
  consChunk 288 0x7ffffffffffffffb488a7f207ffffffffffffff8157396287fffffffffffff8c42b12662 <|
  consChunk 288 0x8000000000075ce3aa5c150e80000000000cc1c127b5419c8000000000000016e025259c <|
  consChunk 288 0x800000000001b83f351649a480000000000218e3b127c9b18000000000030340260d1e72 <|
  consChunk 288 0x8000000000019cb6da408ff7800000000001f9a49a169640800000000001798b4b757b2d <|
  consChunk 288 0x8000000000011144a606146c800000000000f6f882d536f6800000000000abb851c154ec <|
  consChunk 288 0x80000000000004d7a9049e9a800000000001923ba0594aa98000000000009316e346275c <|
  consChunk 288 0x8000000000003659e43303e68000000000002df627f21d8480000000000157eb0df5159f <|
  consChunk 288 0x800000000000fa5849955c1a800000000000096c2179d7a5800000000000edc1bb6564fa <|
  consChunk 288 0x800000000000347fc538fe908000000000006c549c8fe9b980000000000020ed7ccbca53 <|
  consChunk 288 0x800000000000012532d3b5f0800000000000829c6d6e4f5080000000000057588f85c057 <|
  0x8000000000001439bd87b3ea8000000000006f0d0a8fc5a38000000000000000ad14fe7a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1082` pass. -/
theorem node1082_first : firstCheck 1082 node1082 = true := by
  cega

/-- The fields `13` to `24` of the node `1082` pass. -/
theorem node1082_second : fieldsCheck 13 12 1082 node1082 = true := by
  cega

/-- The stored value of the node `1083`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1083 : ℕ :=
  consChunk 288 0x8000000000000289944b516b80000000000009d7c190ff437ffffffffffff53bd3a55485 <|
  consChunk 288 0x8000000000000130b9d61b1a7ffffffffffffd63f1461e147ffffffffffffd7c14279189 <|
  consChunk 288 0x7fffffffffffff5983931d6a8000000000000080c363108c7ffffffffffffe4a9c0f99c9 <|
  consChunk 288 0x80000000000000702220046c7fffffffffffffe088dde2cd8000000000000134e2aa8914 <|
  consChunk 288 0x80000000000000022a56f3fc7fffffffffffffa2755ac16080000000000000cad2c7ec8e <|
  consChunk 288 0x7fffffffffffffa7182e97f7800000000000008e7197639d800000000000000576f6c6bd <|
  consChunk 288 0x80000000000000091cb16d0b7ffffffffffffff578f92a877fffffffffffffbf7b3391cf <|
  consChunk 288 0x7ffffffffffffffbccd21cf77ffffffffffffff80d6a43927fffffffffffff8f2a608b6b <|
  consChunk 288 0x800000000007214da1548ca280000000000c5e15c467161c80000000000000165ceca34a <|
  consChunk 288 0x800000000001a9c0b90067718000000000020725583b308b800000000002e9966ceb43d3 <|
  consChunk 288 0x800000000001903f0d9c4374800000000001ea3ea1bb64228000000000016db9da845125 <|
  consChunk 288 0x8000000000010bc7b8df35b3800000000000f083877dfeb7800000000000a6d911208b3a <|
  consChunk 288 0x80000000000004accba6a02280000000000186112ec4dfbd8000000000008cc710a26340 <|
  consChunk 288 0x80000000000035f0bca61ef98000000000002ba1b77c082580000000000150ee11b5b79b <|
  consChunk 288 0x800000000000f58bb89e31b280000000000009385207f79f800000000000e6353888bf73 <|
  consChunk 288 0x800000000000318c4c50733e8000000000006aa65b1f23108000000000002039f5fe95ae <|
  consChunk 288 0x800000000000011ccbb9fec98000000000007d83693f9fe28000000000005609a6d517e1 <|
  0x80000000000013e14b46937a8000000000006d30358ec6b98000000000000000aa35a66d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1083` pass. -/
theorem node1083_first : firstCheck 1083 node1083 = true := by
  cega

/-- The fields `13` to `24` of the node `1083` pass. -/
theorem node1083_second : fieldsCheck 13 12 1083 node1083 = true := by
  cega

/-- The stored value of the node `1084`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1084 : ℕ :=
  consChunk 288 0x8000000000000276db03242880000000000009901992c3197ffffffffffff58a6b923d48 <|
  consChunk 288 0x800000000000012821978ece7ffffffffffffd771d8334f97ffffffffffffd8e37d1e076 <|
  consChunk 288 0x7fffffffffffff5e4c92e23b800000000000007d172826da7ffffffffffffe5713ec4b18 <|
  consChunk 288 0x800000000000006d8514e3d27fffffffffffffe1df24a109800000000000012c43be6965 <|
  consChunk 288 0x80000000000000028ddae88c7fffffffffffffa4fcbc466b80000000000000c51e136057 <|
  consChunk 288 0x7fffffffffffffa99f52d676800000000000008ad297867f8000000000000004ee75776d <|
  consChunk 288 0x800000000000000946aa8bd57ffffffffffffff55a74e67e7fffffffffffffc143c63622 <|
  consChunk 288 0x7ffffffffffffffc4768e0027ffffffffffffff807ceeb507fffffffffffff91feaad63d <|
  consChunk 288 0x800000000006e7a21651d8f080000000000bfd3c571235778000000000000015dbd4ff4f <|
  consChunk 288 0x8000000000019bb87efba30a800000000001f608fec8789c800000000002d0bfbf730eb8 <|
  consChunk 288 0x80000000000184240bebbf11800000000001db48e1bc9467800000000001624e17826ad9 <|
  consChunk 288 0x800000000001065a54378a99800000000000ea2fa902b843800000000000a21e438a5a38 <|
  consChunk 288 0x8000000000000483f703c78d8000000000017a3ce379e52480000000000086be57093adf <|
  consChunk 288 0x800000000000358051d5fa1a800000000000296c29a9d7f38000000000014a04ef7d9d9a <|
  consChunk 288 0x800000000000f0c445d37a2c8000000000000905273a8a7c800000000000dedeac94ff93 <|
  consChunk 288 0x8000000000002ec1ec61c28180000000000068f2e801e36d8000000000001f8e969669f8 <|
  consChunk 288 0x8000000000000114ac1391f7800000000000789c00d055a780000000000054b552bdc6f6 <|
  0x800000000000138a4a5616c68000000000006b5d61153bbc8000000000000000a7664576

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1084` pass. -/
theorem node1084_first : firstCheck 1084 node1084 = true := by
  cega

/-- The fields `13` to `24` of the node `1084` pass. -/
theorem node1084_second : fieldsCheck 13 12 1084 node1084 = true := by
  cega

/-- The stored value of the node `1085`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1085 : ℕ :=
  consChunk 288 0x8000000000000264be559f6c800000000000094ad3e404d47ffffffffffff5d672a0cfe9 <|
  consChunk 288 0x800000000000011fd38b40047ffffffffffffd89a8f042d67ffffffffffffd9fc139f4e8 <|
  consChunk 288 0x7fffffffffffff62eb0bdf1880000000000000798c5154cf7ffffffffffffe632528f60f <|
  consChunk 288 0x800000000000006af88a43d07fffffffffffffe3238aa80a8000000000000123e9d80007 <|
  consChunk 288 0x8000000000000002e7422c1f7fffffffffffffa7702c759280000000000000bf96645dde <|
  consChunk 288 0x7fffffffffffffac136bce6780000000000000874d2afda280000000000000046d8b93dd <|
  consChunk 288 0x80000000000000096ab8123b7ffffffffffffff543549a9d7fffffffffffffc2fe3dbed0 <|
  consChunk 288 0x7ffffffffffffffcb8ef34707ffffffffffffff8044add8f7fffffffffffff94c0568318 <|
  consChunk 288 0x800000000006afb980c423d880000000000b9f31e486331980000000000000155d0d7f1e <|
  consChunk 288 0x8000000000018e297f26148b800000000001e57e6cbdbd1c800000000002b8bf9f71bd57 <|
  consChunk 288 0x800000000001786119506685800000000001ccc69db39217800000000001573d7935c6c1 <|
  consChunk 288 0x80000000000100f94631609e800000000000e40070ed89398000000000009d8326c4258a <|
  consChunk 288 0x800000000000045d096a1f7b8000000000016ebf76eb8c1480000000000080f9862a14c4 <|
  consChunk 288 0x8000000000003509a667bf848000000000002753f6929a15800000000001432d881c974c <|
  consChunk 288 0x800000000000ec018ae6f8df80000000000008d297341cff800000000000d7be1fb755d5 <|
  consChunk 288 0x8000000000002c1e824a3fb4800000000000673b66b7561d8000000000001eeadf882aa9 <|
  consChunk 288 0x800000000000010cd12978df80000000000073e45025be74800000000000535c03fbe52a <|
  0x8000000000001334c85fe33f80000000000069945dba15cf8000000000000000a4a66d85

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1085` pass. -/
theorem node1085_first : firstCheck 1085 node1085 = true := by
  cega

/-- The fields `13` to `24` of the node `1085` pass. -/
theorem node1085_second : fieldsCheck 13 12 1085 node1085 = true := by
  cega

/-- The stored value of the node `1086`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1086 : ℕ :=
  consChunk 288 0x800000000000025336c1b7358000000000000907d7e4de3d7ffffffffffff620030f7abc <|
  consChunk 288 0x8000000000000117cba472687ffffffffffffd9b9aef16d47ffffffffffffdb0b78a64f3 <|
  consChunk 288 0x7fffffffffffff6761b3509a8000000000000076211cb4047ffffffffffffe6ed4a1df99 <|
  consChunk 288 0x80000000000000687b9325c17fffffffffffffe457b70bb1800000000000011bd19e79ce <|
  consChunk 288 0x800000000000000337b799857fffffffffffffa9d05a989280000000000000ba39938f5a <|
  consChunk 288 0x7fffffffffffffae7570c8928000000000000083e03447408000000000000003f4210bb4 <|
  consChunk 288 0x800000000000000988f81d587ffffffffffffff532b7a35a7fffffffffffffc4ab1194d3 <|
  consChunk 288 0x7ffffffffffffffd21fda7117ffffffffffffff8028e253a7fffffffffffff97701f61fc <|
  consChunk 288 0x8000000000067970a61958eb80000000000b43f26299cde18000000000000014e0c2722b <|
  consChunk 288 0x8000000000018115e7202c59800000000001d5770a9d3c49800000000002a1987386fccf <|
  consChunk 288 0x8000000000016cf1da89aa05800000000001beba612000158000000000014c7e5f0f5d98 <|
  consChunk 288 0x800000000000fba1a873408f800000000000ddf8f44c083880000000000099035836a881 <|
  consChunk 288 0x8000000000000437e20cf3f980000000000163995a4d8de08000000000007b7596bc71eb <|
  consChunk 288 0x800000000000348dac0c8a778000000000002557a9d7323c8000000000013c65eb4f41ec <|
  consChunk 288 0x800000000000e74331095c5080000000000008a09a2f393e800000000000d0d37f7d5394 <|
  consChunk 288 0x80000000000029a001b3ddbf8000000000006580e793a2c38000000000001e4e600213de <|
  consChunk 288 0x800000000000010538628c0a8000000000006f5a845f95d980000000000051fe29d7088b <|
  0x80000000000012e0bf4daca780000000000067d4f4f4a6688000000000000000a1f5b413

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1086` pass. -/
theorem node1086_first : firstCheck 1086 node1086 = true := by
  cega

/-- The fields `13` to `24` of the node `1086` pass. -/
theorem node1086_second : fieldsCheck 13 12 1086 node1086 = true := by
  cega

/-- The stored value of the node `1087`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1087 : ℕ :=
  consChunk 288 0x80000000000002423d8a3d0080000000000008c70e4d1f3c7ffffffffffff66735829dfc <|
  consChunk 288 0x8000000000000110065177247ffffffffffffdacfa3a3b917ffffffffffffdc1215164a0 <|
  consChunk 288 0x7fffffffffffff6bb2d8bbb58000000000000072d3f1f1de7ffffffffffffe7a26bce5aa <|
  consChunk 288 0x80000000000000660d6d2ed67fffffffffffffe57d0a183e8000000000000113f80f5d18 <|
  consChunk 288 0x80000000000000038034e5117fffffffffffffac1defb80780000000000000b505b244bb <|
  consChunk 288 0x7fffffffffffffb0c636a48d80000000000000808ab5a2558000000000000003820bc47e <|
  consChunk 288 0x8000000000000009a19778d47ffffffffffffff527dcc0947fffffffffffffc64ab4e301 <|
  consChunk 288 0x7ffffffffffffffd832180717ffffffffffffff8025ac8707fffffffffffff9a0eab5687 <|
  consChunk 288 0x80000000000644ac79b1809480000000000aeb749dc670f68000000000000014671487fe <|
  consChunk 288 0x800000000001747db6f5f3df800000000001c5e7b1dba2588000000000028b49605cc32d <|
  consChunk 288 0x80000000000161d2ae3c4b18800000000001b124af3f4f7a80000000000142095e44f347 <|
  consChunk 288 0x800000000000f6519380f5f5800000000000d81b08148894800000000000949b8e6f1daa <|
  consChunk 288 0x8000000000000414619c1a1980000000000158ca202908ae800000000000762f97ed3536 <|
  consChunk 288 0x800000000000340d228c3ff88000000000002375dd07a30f80000000000135ace233fff3 <|
  consChunk 288 0x800000000000e2893cbd13f0800000000000086f2ba69dfa800000000000ca1e62d9f616 <|
  consChunk 288 0x8000000000002744766135a680000000000063c4516203cd8000000000001db8a2a97814 <|
  consChunk 288 0x80000000000000fddf4206008000000000006afce5e3a1ec800000000000509c3d980fe2 <|
  0x800000000000128e1a13dd09800000000000661eda7c100a80000000000000009f53b202

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1087` pass. -/
theorem node1087_first : firstCheck 1087 node1087 = true := by
  cega

/-- The fields `13` to `24` of the node `1087` pass. -/
theorem node1087_second : fieldsCheck 13 12 1087 node1087 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
