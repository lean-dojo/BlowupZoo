/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0129
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1128` to `1135` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1128` to `1135`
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

* `node1128` to `node1135`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1128_first`, `_second` to `node1135_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1128`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1128 : ℕ :=
  consChunk 288 0x80000000000000beb5d98df9800000000000030cfd0216617ffffffffffffcc25c5c2a67 <|
  consChunk 288 0x8000000000000061b33459327fffffffffffff395074ed307fffffffffffff34b21a7594 <|
  consChunk 288 0x7fffffffffffffcadab97779800000000000002a48f941d77fffffffffffff7ec654e202 <|
  consChunk 288 0x80000000000000275953e4257ffffffffffffff6fa31dbc1800000000000005cb40455e7 <|
  consChunk 288 0x80000000000000015c8d30467fffffffffffffe256488422800000000000003b27ac7cdd <|
  consChunk 288 0x7fffffffffffffe76d89b678800000000000002e2c1abbbe7ffffffffffffffdc4ec3b9a <|
  consChunk 288 0x8000000000000006015ab79f7ffffffffffffffbbdc33ed87fffffffffffffec2a06bfaf <|
  consChunk 288 0x800000000000000024f900fc7ffffffffffffffad314c1077fffffffffffffdbf8b03fe9 <|
  consChunk 288 0x8000000000018010c5d26f86800000000002ad744f0d8840800000000000000758b47dce <|
  consChunk 288 0x800000000000594cd2ac4e5e8000000000006a5b0f479b668000000000009830c1b845f6 <|
  consChunk 288 0x8000000000005a9b36dc198780000000000070aa6bd291ba800000000000500bd4fc3a3d <|
  consChunk 288 0x80000000000051aa35eab9588000000000003e5d6f1fdc4c8000000000002763b0029602 <|
  consChunk 288 0x80000000000001289611fd9d80000000000058ac251430d880000000000011e8ae72f669 <|
  consChunk 288 0x8000000000001808476b7db7800000000000044d5f463ce980000000000068b6816a7f7d <|
  consChunk 288 0x8000000000004c753244302580000000000002a7246765eb8000000000002f496437763a <|
  consChunk 288 0x8000000000000325a6ef0771800000000000248e016de0c98000000000000d09eb106367 <|
  consChunk 288 0x8000000000000057044382708000000000001436be05c4f48000000000001d43b863675e <|
  0x8000000000004395d4fe8b39800000000000367629f903e780000000000000019770079e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1128` pass. -/
theorem node1128_first : firstCheck 1128 node1128 = true := by
  cega

/-- The fields `13` to `24` of the node `1128` pass. -/
theorem node1128_second : fieldsCheck 13 12 1128 node1128 = true := by
  cega

/-- The stored value of the node `1129`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1129 : ℕ :=
  consChunk 288 0x80000000000000b9df4ef6b880000000000002fae8c8eeef7ffffffffffffcd6afa01958 <|
  consChunk 288 0x800000000000005f91c9a3297fffffffffffff3e41eb8cc87fffffffffffff3948beb783 <|
  consChunk 288 0x7fffffffffffffcbfdefb33c80000000000000296b0833087fffffffffffff820f8d0145 <|
  consChunk 288 0x80000000000000266fe9601c7ffffffffffffff70e91ba4c800000000000005a59baff37 <|
  consChunk 288 0x800000000000000132f48b477fffffffffffffe30ac79fcb8000000000000039972e6761 <|
  consChunk 288 0x7fffffffffffffe820d22ab6800000000000002d09777c5d7ffffffffffffffdc80736a5 <|
  consChunk 288 0x8000000000000005dd4fd0057ffffffffffffffbefe154a47fffffffffffffeca56e4531 <|
  consChunk 288 0x8000000000000000167cea097ffffffffffffffae89259d17fffffffffffffdce314d8ce <|
  consChunk 288 0x800000000001711a75bfc4d580000000000292f3cbb0216d8000000000000007259fcf8c <|
  consChunk 288 0x80000000000055f3143fbf18800000000000663bc905925d800000000000925b1e0d17a3 <|
  consChunk 288 0x8000000000005756dbf2d0798000000000006ca340b98f4c8000000000004d0bb87adaa8 <|
  consChunk 288 0x8000000000004ef14de70efd8000000000003c347da0c69580000000000025eea12302f5 <|
  consChunk 288 0x800000000000011ef518b2df8000000000005579bedb78fc8000000000001100ce2351bd <|
  consChunk 288 0x800000000000175f80d7835a80000000000004142d441915800000000000655d178e439c <|
  consChunk 288 0x80000000000049fe5538f01d80000000000002905c8fa08f8000000000002d74d053dba3 <|
  consChunk 288 0x80000000000002f2619bbb53800000000000236d38acc5a38000000000000cb6ce913f3e <|
  consChunk 288 0x8000000000000054f35f3698800000000000135e2b1df60a8000000000001c58b20c8ce0 <|
  0x80000000000042efcccf6bbe80000000000035b024f2a401800000000000000197c2e770

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1129` pass. -/
theorem node1129_first : firstCheck 1129 node1129 = true := by
  cega

/-- The fields `13` to `24` of the node `1129` pass. -/
theorem node1129_second : fieldsCheck 13 12 1129 node1129 = true := by
  cega

/-- The stored value of the node `1130`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1130 : ℕ :=
  consChunk 288 0x80000000000000b528495b9080000000000002e950d7b3cd7ffffffffffffcea7877bd0b <|
  consChunk 288 0x800000000000005d7ddccd697fffffffffffff4312d8a2857fffffffffffff3dc125fa9e <|
  consChunk 288 0x7fffffffffffffcd1a337fd5800000000000002892d3f92b7fffffffffffff8543ad9431 <|
  consChunk 288 0x80000000000000258b14d57e7ffffffffffffff72233a7d480000000000000580e0f8a88 <|
  consChunk 288 0x80000000000000010a18bbbc7fffffffffffffe3baa4265780000000000000381077225d <|
  consChunk 288 0x7fffffffffffffe8cfbb5f72800000000000002bed60256a7ffffffffffffffdcc2bd90f <|
  consChunk 288 0x8000000000000005b92068557ffffffffffffffc2101e9277fffffffffffffed1d89f9a0 <|
  consChunk 288 0x800000000000000007de8dfa7ffffffffffffffafdbcd60b7fffffffffffffddc8183ae3 <|
  consChunk 288 0x800000000001628eb3b7fb988000000000027949cd16dba78000000000000006f3df7f45 <|
  consChunk 288 0x80000000000052b7850e9345800000000000623855a616818000000000008cba39b25ede <|
  consChunk 288 0x800000000000542a88df394d80000000000068bd57bb75828000000000004a1e7ba6b144 <|
  consChunk 288 0x8000000000004c44fbf232d08000000000003a1c38dad3f48000000000002481a3da83ba <|
  consChunk 288 0x80000000000001158698294080000000000052616b722e718000000000001022ee3ca460 <|
  consChunk 288 0x80000000000016b91a39ad5c80000000000003ddd5dff6da800000000000621452cdc6d9 <|
  consChunk 288 0x800000000000479486b9142d800000000000027a22de4a5a8000000000002bb065f8d781 <|
  consChunk 288 0x80000000000002c2356a3473800000000000225280a4442c8000000000000c64c7a1230b <|
  consChunk 288 0x8000000000000052f0dc8eb9800000000000128d95d9e1928000000000001b7240dc370c <|
  0x800000000000424a8852b8aa80000000000034ed5b7e3c12800000000000000198186238

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1130` pass. -/
theorem node1130_first : firstCheck 1130 node1130 = true := by
  cega

/-- The fields `13` to `24` of the node `1130` pass. -/
theorem node1130_second : fieldsCheck 13 12 1130 node1130 = true := by
  cega

/-- The stored value of the node `1131`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1131 : ℕ :=
  consChunk 288 0x80000000000000b090d129e280000000000002d8322ed1e77ffffffffffffcfdba194626 <|
  consChunk 288 0x800000000000005b77bd6b417fffffffffffff47c36b668d7fffffffffffff421b724dcd <|
  consChunk 288 0x7fffffffffffffce2f1cadb78000000000000027c06601707fffffffffffff8862af856d <|
  consChunk 288 0x8000000000000024ab0622da7ffffffffffffff734b46cab8000000000000055d11ddfa4 <|
  consChunk 288 0x8000000000000000e1ad2de47fffffffffffffe4660414e48000000000000036939cec5c <|
  consChunk 288 0x7fffffffffffffe97a24d3a4800000000000002ad7d9c19a7ffffffffffffffdd123cea7 <|
  consChunk 288 0x800000000000000594f79e977ffffffffffffffc5157bc217fffffffffffffed92767809 <|
  consChunk 288 0x7ffffffffffffffff91b6ef17ffffffffffffffb12b76dc77fffffffffffffdea7bb0194 <|
  consChunk 288 0x80000000000154730452397280000000000260689652f2488000000000000006c3539c79 <|
  consChunk 288 0x8000000000004f968a6dfc578000000000005e537c32ae10800000000000874844b8fdd2 <|
  consChunk 288 0x8000000000005116442196e180000000000064f556906d4d8000000000004746261ee1cd <|
  consChunk 288 0x80000000000049a6b3c361aa8000000000003812b41b866f800000000000231e031e8148 <|
  consChunk 288 0x800000000000010c48f67cc48000000000004f6165623d548000000000000f4e751b6527 <|
  consChunk 288 0x8000000000001614d1a4eca680000000000003aa2a3df77a8000000000005edd3660f880 <|
  consChunk 288 0x80000000000045384e7f44aa80000000000002647737340480000000000029fb51005bea <|
  consChunk 288 0x8000000000000294f9b80064800000000000213d9770e4448000000000000c13b6eb0326 <|
  consChunk 288 0x8000000000000050fc49d16580000000000011c4d55c5c908000000000001a907d87db3b <|
  0x80000000000041a6e5da1d96800000000000342df22b2c528000000000000001986eda1e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1131` pass. -/
theorem node1131_first : firstCheck 1131 node1131 = true := by
  cega

/-- The fields `13` to `24` of the node `1131` pass. -/
theorem node1131_second : fieldsCheck 13 12 1131 node1131 = true := by
  cega

/-- The stored value of the node `1132`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1132 : ℕ :=
  consChunk 288 0x80000000000000ac1924d6a780000000000002c78a2929b77ffffffffffffd10776e05d7 <|
  consChunk 288 0x80000000000000597fe4e7617fffffffffffff4c53a20b3b7fffffffffffff46578f8c73 <|
  consChunk 288 0x7fffffffffffffcf3c229c828000000000000026f3d7d32b7fffffffffffff8b6c63dc27 <|
  consChunk 288 0x8000000000000023cffa70777ffffffffffffff7459965f18000000000000053a3229d99 <|
  consChunk 288 0x8000000000000000b95379727fffffffffffffe50d0d45fe800000000000003520cc269b <|
  consChunk 288 0x7fffffffffffffea1fe191318000000000000029c8f3442e7ffffffffffffffdd6b29c71 <|
  consChunk 288 0x800000000000000571062dd57ffffffffffffffc8122a5a17fffffffffffffee0450a7d9 <|
  consChunk 288 0x7fffffffffffffffea2d165c7ffffffffffffffb27ab521b7fffffffffffffdf81f733d3 <|
  consChunk 288 0x80000000000146ccc02bb41e80000000000248423f8085d3800000000000000693d62a10 <|
  consChunk 288 0x8000000000004c8c73fa7b8c8000000000005a9008c19f2e80000000000081ff58c9ac7c <|
  consChunk 288 0x8000000000004e1a165610db8000000000006147c413ba878000000000004484d3c57b8f <|
  consChunk 288 0x8000000000004717fa54e8048000000000003615e67ac99780000000000021c519e73a36 <|
  consChunk 288 0x80000000000001033bc784ed8000000000004c77d11c953f8000000000000e82c8e341cf <|
  consChunk 288 0x80000000000015725f9a481e8000000000000378fa87174d8000000000005bb8d20eb677 <|
  consChunk 288 0x80000000000042ea3992a109800000000000024f595eea5e8000000000002854af63fb23 <|
  consChunk 288 0x800000000000026a88b614af800000000000202e3762aa728000000000000bc37712cea5 <|
  consChunk 288 0x800000000000004f153937fd8000000000001103c487852980000000000019b37fabdd27 <|
  0x80000000000041042aeecf9f8000000000003371f00db788800000000000000198c585ab

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1132` pass. -/
theorem node1132_first : firstCheck 1132 node1132 = true := by
  cega

/-- The fields `13` to `24` of the node `1132` pass. -/
theorem node1132_second : fieldsCheck 13 12 1132 node1132 = true := by
  cega

/-- The stored value of the node `1133`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1133 : ℕ :=
  consChunk 288 0x80000000000000a7c17537b780000000000002b7563a4db67ffffffffffffd22b35576a7 <|
  consChunk 288 0x800000000000005796c2a0bf7fffffffffffff50c381dcba7fffffffffffff4a756d8195 <|
  consChunk 288 0x7fffffffffffffd040c8384b80000000000000262d42a8107fffffffffffff8e60a1f126 <|
  consChunk 288 0x8000000000000022fa28c46e7ffffffffffffff7547049b7800000000000005184557350 <|
  consChunk 288 0x800000000000000090b220817fffffffffffffe5afe459f18000000000000033b82d5e63 <|
  consChunk 288 0x7fffffffffffffeac0c92bab8000000000000028c0b8c4a37ffffffffffffffddca04477 <|
  consChunk 288 0x80000000000000054d78fb707ffffffffffffffcb0a093e97fffffffffffffee7334ba3f <|
  consChunk 288 0x7fffffffffffffffdb0c68e37ffffffffffffffb3cbe68e97fffffffffffffe056c93abe <|
  consChunk 288 0x800000000001399f5a2d4d6180000000000230cabcdaf1108000000000000006654252ac <|
  consChunk 288 0x8000000000004996218e9bd680000000000056f00627c88a8000000000007cda7f9f8d8f <|
  consChunk 288 0x8000000000004b35e3b793338000000000005db19e707ec780000000000041dc20b7c0d4 <|
  consChunk 288 0x800000000000449a09d56aec80000000000034240b50fc698000000000002077fa64ef97 <|
  consChunk 288 0x80000000000000fa5fad429280000000000049a3009e74878000000000000dbf5d17d916 <|
  consChunk 288 0x80000000000014d18a27e537800000000000034a18d70c6880000000000058a7fc4c33c0 <|
  consChunk 288 0x80000000000040aab363f6da800000000000023ac8b6fc8980000000000026bbab1122aa <|
  consChunk 288 0x8000000000000242bda0b5a58000000000001f24244098de8000000000000b73e4e7773f <|
  consChunk 288 0x800000000000004d3b40c792800000000000104a3a8fc5b480000000000018db5757b59e <|
  0x8000000000004060179435a080000000000032b8f684f3f18000000000000001991ec74c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1133` pass. -/
theorem node1133_first : firstCheck 1133 node1133 = true := by
  cega

/-- The fields `13` to `24` of the node `1133` pass. -/
theorem node1133_second : fieldsCheck 13 12 1133 node1133 = true := by
  cega

/-- The stored value of the node `1134`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1134 : ℕ :=
  consChunk 288 0x80000000000000a389a7910580000000000002a793af80017ffffffffffffd3470e1a319 <|
  consChunk 288 0x8000000000000055bc8bb9287fffffffffffff55134b328c7fffffffffffff4e7536a89d <|
  consChunk 288 0x7fffffffffffffd13cc466dc80000000000000256cafb0e67fffffffffffff913f727a61 <|
  consChunk 288 0x800000000000002229b056e87ffffffffffffff760ec78a8800000000000004f74c5cdf7 <|
  consChunk 288 0x80000000000000006789cc2f7fffffffffffffe64eaba9a0800000000000003259ccfd2a <|
  consChunk 288 0x7fffffffffffffeb5cc75ec98000000000000027bf27cb067ffffffffffffffde2c2e3cf <|
  consChunk 288 0x80000000000000052a708ae57ffffffffffffffcdfff42647fffffffffffffeedf3d25f3 <|
  consChunk 288 0x7fffffffffffffffcbb4f3d27ffffffffffffffb520ad8e57fffffffffffffe126380253 <|
  consChunk 288 0x8000000000012ceb2783b58580000000000219f96fe831588000000000000006377b4482 <|
  consChunk 288 0x80000000000046b18911d21280000000000053742f7803af80000000000077d67f3655fc <|
  consChunk 288 0x800000000000486950c3842f8000000000005a30d78b2ead8000000000003f4cbd789b20 <|
  consChunk 288 0x800000000000422d8c339a8f800000000000323bf4a7ac598000000000001f372de68d93 <|
  consChunk 288 0x80000000000000f1b5f24d1c80000000000046e1ad8d45a38000000000000d03bee838ac <|
  consChunk 288 0x800000000000143234722e83800000000000031d5c82c7bd80000000000055ab1cc6d389 <|
  consChunk 288 0x8000000000003e79e80d73318000000000000226c3f8d740800000000000252f918a63fe <|
  consChunk 288 0x800000000000021d73aab7a18000000000001e1f35d582fe8000000000000b24e749ef67 <|
  consChunk 288 0x800000000000004b6dfa2b7d8000000000000f9805682b2080000000000018080834c1a0 <|
  0x8000000000003fbc2dd0b4aa8000000000003203181c3dfa800000000000000199798ba3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1134` pass. -/
theorem node1134_first : firstCheck 1134 node1134 = true := by
  cega

/-- The fields `13` to `24` of the node `1134` pass. -/
theorem node1134_second : fieldsCheck 13 12 1134 node1134 = true := by
  cega

/-- The stored value of the node `1135`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1135 : ℕ :=
  consChunk 288 0x800000000000009f712a60c180000000000002983f809d647ffffffffffffd45b3807848 <|
  consChunk 288 0x8000000000000053f118c8297fffffffffffff59439e3fa27fffffffffffff525777f513 <|
  consChunk 288 0x7fffffffffffffd2301e593c8000000000000024b20c5cde7fffffffffffff94092e5144 <|
  consChunk 288 0x80000000000000215e8c61e97ffffffffffffff76afba8ad800000000000004d74415b3b <|
  consChunk 288 0x80000000000000003dc4862f7fffffffffffffe6e9827ff480000000000000310589c880 <|
  consChunk 288 0x7fffffffffffffebf3e6fdba8000000000000026c42725437ffffffffffffffde9054170 <|
  consChunk 288 0x800000000000000507fb28857ffffffffffffffd0f51b3837fffffffffffffef4881db30 <|
  consChunk 288 0x7fffffffffffffffbc2781187ffffffffffffffb67992fd87fffffffffffffe1f05a8d0f <|
  consChunk 288 0x80000000000120acdd58710480000000000203c9e8b886b180000000000000060a713d31 <|
  consChunk 288 0x80000000000043ddfb96722b800000000000501baf07b38080000000000072f239f9520b <|
  consChunk 288 0x80000000000045b3b6f7b05680000000000056c49acc55d68000000000003cd63c5230a4 <|
  consChunk 288 0x8000000000003fd278fb17c3800000000000305d3c7b43258000000000001e0297675eb1 <|
  consChunk 288 0x80000000000000e93ff1b73e80000000000044331cd4f2b28000000000000c4f9cfcd2f6 <|
  consChunk 288 0x8000000000001394672bcf3780000000000002f2a4dbebf580000000000052c21184a08f <|
  consChunk 288 0x8000000000003c57b5738087800000000000021348f7165180000000000023afe40c066a <|
  consChunk 288 0x80000000000001fa85b6a50a8000000000001d1f5d7adfe88000000000000ad6750943a1 <|
  consChunk 288 0x8000000000000049ad0291908000000000000eece70c9e708000000000001739873e604d <|
  0x8000000000003f1766533064800000000000314ff05d64e7800000000000000199d88ec9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1135` pass. -/
theorem node1135_first : firstCheck 1135 node1135 = true := by
  cega

/-- The fields `13` to `24` of the node `1135` pass. -/
theorem node1135_second : fieldsCheck 13 12 1135 node1135 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
