/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0146
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1264` to `1271` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1264` to `1271`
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

* `node1264` to `node1271`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1264_first`, `_second` to `node1271_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1264`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1264 : ℕ :=
  consChunk 288 0x800000000000000a298f9f388000000000000037d233c2037fffffffffffffce4800c5df <|
  consChunk 288 0x800000000000000845e5440a7ffffffffffffff4b4c9c10c7ffffffffffffff06e811e26 <|
  consChunk 288 0x7ffffffffffffffb36fac37c800000000000000478030ee87ffffffffffffff981aa7bc6 <|
  consChunk 288 0x8000000000000002479c194e7ffffffffffffffd9227393680000000000000049372a54e <|
  consChunk 288 0x7ffffffffffffffe23c232ba7ffffffffffffffe3ba0f602800000000000000241f7fa3c <|
  consChunk 288 0x7fffffffffffffff71eca8d7800000000000000215ab9aae7ffffffffffffffffe323b03 <|
  consChunk 288 0x7fffffffffffffffbcbb664180000000000000013fe26cf07ffffffffffffffeec3f8c02 <|
  consChunk 288 0x7fffffffffffffff12e476ce7fffffffffffffffb8b76f0b7ffffffffffffffead61eaf9 <|
  consChunk 288 0x800000000000000049c23d5e800000000000000043538ef77ffffffffffffffff6899289 <|
  consChunk 288 0x8000000000000000279d1e5f8000000000000000318236ea80000000000000004245349f <|
  consChunk 288 0x800000000000000002d4c52c800000000000000018b82052800000000000000020ef4dc3 <|
  consChunk 288 0x800000000000000008fba3af80000000000000000ddd8413800000000000000012a6dba4 <|
  consChunk 288 0x800000000000000000330ebc800000000000000006404512800000000000000003398c6c <|
  consChunk 288 0x800000000000000001fe9d1f800000000000000000878d36800000000000000004c460a7 <|
  consChunk 288 0x80000000000000000262dff2800000000000000000458cc48000000000000000020a9407 <|
  consChunk 288 0x8000000000000000007874f480000000000000000131d30280000000000000000061f8c7 <|
  consChunk 288 0x8000000000000005c6428f9880000000000000000044ed49800000000000000000a0239e <|
  0x80000000000000027a10b5dd8000000000000bf590b7a608800000000000000013cac441

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1264` pass. -/
theorem node1264_first : firstCheck 1264 node1264 = true := by
  cega

/-- The fields `13` to `24` of the node `1264` pass. -/
theorem node1264_second : fieldsCheck 13 12 1264 node1264 = true := by
  cega

/-- The stored value of the node `1265`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1265 : ℕ :=
  consChunk 288 0x8000000000000009fb3b09ca8000000000000036ddf067d37fffffffffffffcf21b16560 <|
  consChunk 288 0x8000000000000008203c8ace7ffffffffffffff4e7a611387ffffffffffffff0b40716ce <|
  consChunk 288 0x7ffffffffffffffb4d3ab1ba8000000000000004641391c87ffffffffffffff99f68c084 <|
  consChunk 288 0x80000000000000023d0eb7d57ffffffffffffffd9dc2bc3c80000000000000047e4b1abc <|
  consChunk 288 0x7ffffffffffffffe2c9b70987ffffffffffffffe433fd5af80000000000000023745c4c6 <|
  consChunk 288 0x7fffffffffffffff74eb2dc080000000000000020c3442ec7ffffffffffffffffe96a625 <|
  consChunk 288 0x7fffffffffffffffbd8d6280800000000000000139ef2fa97ffffffffffffffef0e1e07e <|
  consChunk 288 0x7fffffffffffffff1709ece37fffffffffffffffb99ab4057ffffffffffffffeb36874f0 <|
  consChunk 288 0x80000000000000006ab017a9800000000000000063932fb97ffffffffffffffff6f62060 <|
  consChunk 288 0x8000000000000000341b153b8000000000000000439b9c4880000000000000005e624d30 <|
  consChunk 288 0x80000000000000000360ce9580000000000000001d66d3668000000000000000293939f3 <|
  consChunk 288 0x8000000000000000094ca95180000000000000000f1717808000000000000000155eb2ad <|
  consChunk 288 0x8000000000000000005f76c58000000000000000064326bf800000000000000003428bec <|
  consChunk 288 0x800000000000000002a32df48000000000000000002efb8a800000000000000004e5f00a <|
  consChunk 288 0x8000000000000000027825388000000000000000008426e88000000000000000019d7e2f <|
  consChunk 288 0x8000000000000000002dbc24800000000000000001c2aae6800000000000000000158aed <|
  consChunk 288 0x8000000000000005ad3b05d080000000000000000014151a8000000000000000010c322a <|
  0x800000000000000276fdbe4b8000000000000bda3c85cc4a8000000000000000139d736b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1265` pass. -/
theorem node1265_first : firstCheck 1265 node1265 = true := by
  cega

/-- The fields `13` to `24` of the node `1265` pass. -/
theorem node1265_second : fieldsCheck 13 12 1265 node1265 = true := by
  cega

/-- The stored value of the node `1266`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1266 : ℕ :=
  consChunk 288 0x8000000000000009cdcc99b38000000000000035ee396fbb7fffffffffffffcff74e3671 <|
  consChunk 288 0x8000000000000007fb4ea6137ffffffffffffff519891d477ffffffffffffff0f83c1311 <|
  consChunk 288 0x7ffffffffffffffb6308f07b8000000000000004508469f87ffffffffffffff9bc93986b <|
  consChunk 288 0x800000000000000232b77e517ffffffffffffffda92134178000000000000004698ccdce <|
  consChunk 288 0x7ffffffffffffffe354684257ffffffffffffffe4abb05ad80000000000000022cc97c94 <|
  consChunk 288 0x7fffffffffffffff77d8b74c800000000000000202eba1497ffffffffffffffffef68a53 <|
  consChunk 288 0x7fffffffffffffffbe5da21b8000000000000001341a915a7ffffffffffffffef56eab68 <|
  consChunk 288 0x7fffffffffffffff1b1b74357fffffffffffffffba7bbc457ffffffffffffffeb9515441 <|
  consChunk 288 0x800000000000000090d549cc800000000000000085c27c897ffffffffffffffff75f1614 <|
  consChunk 288 0x80000000000000004adb47c480000000000000005f27bcbc800000000000000081d1b575 <|
  consChunk 288 0x8000000000000000053df75d80000000000000002c46b76e80000000000000003ce10c15 <|
  consChunk 288 0x80000000000000000f883765800000000000000018bebcdb800000000000000022314d8b <|
  consChunk 288 0x8000000000000000006d69f980000000000000000ab4dc4f800000000000000005a6b8ca <|
  consChunk 288 0x800000000000000003c9ec0e800000000000000000c4b146800000000000000008336891 <|
  consChunk 288 0x800000000000000004051d7280000000000000000096968d80000000000000000358b68c <|
  consChunk 288 0x800000000000000000a2542a8000000000000000025cf878800000000000000000880d58 <|
  consChunk 288 0x800000000000000594aa3707800000000000000000657c998000000000000000014445a5 <|
  0x8000000000000002738b25dc8000000000000bbf2a842e7280000000000000001370a1b9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1266` pass. -/
theorem node1266_first : firstCheck 1266 node1266 = true := by
  cega

/-- The fields `13` to `24` of the node `1266` pass. -/
theorem node1266_second : fieldsCheck 13 12 1266 node1266 = true := by
  cega

/-- The stored value of the node `1267`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1267 : ℕ :=
  consChunk 288 0x8000000000000009a1baa5638000000000000035037469107fffffffffffffd0c87734b1 <|
  consChunk 288 0x8000000000000007d778e5ea7ffffffffffffff54a10e0057ffffffffffffff13ab8554f <|
  consChunk 288 0x7ffffffffffffffb7816cb7a80000000000000043d7245d67ffffffffffffff9d8d78259 <|
  consChunk 288 0x800000000000000228b945987ffffffffffffffdb409e32c8000000000000004557d1d34 <|
  consChunk 288 0x7ffffffffffffffe3d9a22a47ffffffffffffffe52154c13800000000000000222b36ed2 <|
  consChunk 288 0x7fffffffffffffff7a95d7eb8000000000000001f9e802967fffffffffffffffff3eb448 <|
  consChunk 288 0x7fffffffffffffffbf3d3c2580000000000000012e80cb2c7ffffffffffffffef9e82ffd <|
  consChunk 288 0x7fffffffffffffff1f1248b67fffffffffffffffbb6bb5d27ffffffffffffffebf0d5239 <|
  consChunk 288 0x80000000000000009cbc827e80000000000000008dc3c46b7ffffffffffffffff7b661fa <|
  consChunk 288 0x80000000000000005916607c80000000000000006d6a27c380000000000000008f6697b6 <|
  consChunk 288 0x800000000000000006e31b6880000000000000003907deaf80000000000000004ba4ea27 <|
  consChunk 288 0x800000000000000016831eff800000000000000022dacb2b80000000000000002e874eab <|
  consChunk 288 0x800000000000000000518bd980000000000000000fe7e0108000000000000000086c5a29 <|
  consChunk 288 0x8000000000000000047fcf4e800000000000000001ccc36780000000000000000bef5b08 <|
  consChunk 288 0x800000000000000005bfea518000000000000000006dd5e2800000000000000005cd9886 <|
  consChunk 288 0x8000000000000000017564c580000000000000000281cbd88000000000000000015ab62b <|
  consChunk 288 0x80000000000000057c8db300800000000000000000f5b1598000000000000000011a0a76 <|
  0x80000000000000029df3169b8000000000000ba45890e5e1800000000000000013444d6c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1267` pass. -/
theorem node1267_first : firstCheck 1267 node1267 = true := by
  cega

/-- The fields `13` to `24` of the node `1267` pass. -/
theorem node1267_second : fieldsCheck 13 12 1267 node1267 = true := by
  cega

/-- The stored value of the node `1268`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1268 : ℕ :=
  consChunk 288 0x8000000000000009775b13c680000000000000341de756ee7fffffffffffffd194eb39e9 <|
  consChunk 288 0x8000000000000007b4ff064e7ffffffffffffff578f656f87ffffffffffffff17b30be81 <|
  consChunk 288 0x7ffffffffffffffb8c2b323380000000000000042af1f3377ffffffffffffff9f3f7992c <|
  consChunk 288 0x80000000000000021f2d303a7ffffffffffffffdbe5392b38000000000000004424ec8be <|
  consChunk 288 0x7ffffffffffffffe4578467e7ffffffffffffffe5950d0c8800000000000000219271449 <|
  consChunk 288 0x7fffffffffffffff7d0b8b9f8000000000000001f13999c67fffffffffffffffff6143a2 <|
  consChunk 288 0x7fffffffffffffffc0389d47800000000000000129367d197ffffffffffffffefe502325 <|
  consChunk 288 0x7fffffffffffffff22e975267fffffffffffffffbc772aa17ffffffffffffffec4915732 <|
  consChunk 288 0x8000000000000000847dfa29800000000000000074ef68e07ffffffffffffffff7f1c3ed <|
  consChunk 288 0x8000000000000000531575dd8000000000000000629a77cd80000000000000007be59ecd <|
  consChunk 288 0x800000000000000006f51b5d8000000000000000392ee3748000000000000000495c54d1 <|
  consChunk 288 0x8000000000000000187fbe408000000000000000251bc7d980000000000000003037ba80 <|
  consChunk 288 0x80000000000000000022903f800000000000000011968e4a8000000000000000094c1dc5 <|
  consChunk 288 0x8000000000000000042f078c8000000000000000026e37bb80000000000000000d072ab4 <|
  consChunk 288 0x8000000000000000063c3b838000000000000000002b27a7800000000000000006f76b75 <|
  consChunk 288 0x800000000000000001f97ac68000000000000000021282a4800000000000000001e06195 <|
  consChunk 288 0x800000000000000564e317a18000000000000000014e1e0d800000000000000000afc216 <|
  0x8000000000000002f2751c988000000000000b89cdc6c9b98000000000000000131874ce

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1268` pass. -/
theorem node1268_first : firstCheck 1268 node1268 = true := by
  cega

/-- The fields `13` to `24` of the node `1268` pass. -/
theorem node1268_second : fieldsCheck 13 12 1268 node1268 = true := by
  cega

/-- The stored value of the node `1269`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1269 : ℕ :=
  consChunk 288 0x80000000000000094ed0666b80000000000000333da50cd37fffffffffffffd25c9a030d <|
  consChunk 288 0x800000000000000793fc33e07ffffffffffffff5a61d70f67ffffffffffffff1b987fde7 <|
  consChunk 288 0x7ffffffffffffffb9f2f24028000000000000004190b99107ffffffffffffffa0ddaf770 <|
  consChunk 288 0x8000000000000002161d2f547ffffffffffffffdc7ed748780000000000000043016da51 <|
  consChunk 288 0x7ffffffffffffffe4cd4a9cf7ffffffffffffffe606ed0f080000000000000021033652d <|
  consChunk 288 0x7fffffffffffffff7f301d5a8000000000000001e8e6e8c27fffffffffffffffff5894fc <|
  consChunk 288 0x7fffffffffffffffc154f0f2800000000000000124443a877fffffffffffffff02a76812 <|
  consChunk 288 0x7fffffffffffffff269ef3767fffffffffffffffbda3637a7ffffffffffffffec9d8ddf7 <|
  consChunk 288 0x80000000000000005bf2a24580000000000000004f98db077ffffffffffffffff80cf5fb <|
  consChunk 288 0x80000000000000003dd627a18000000000000000479aeb818000000000000000574b690f <|
  consChunk 288 0x800000000000000005643eb480000000000000002cb241a5800000000000000037f864d3 <|
  consChunk 288 0x800000000000000013e5234b80000000000000001db04763800000000000000025e2253f <|
  consChunk 288 0x80000000000000000006af0380000000000000000e6549a5800000000000000007903faf <|
  consChunk 288 0x8000000000000000031a4bb78000000000000000022519b380000000000000000a993869 <|
  consChunk 288 0x80000000000000000516935780000000000000000004e4f5800000000000000005e39498 <|
  consChunk 288 0x800000000000000001c2e4298000000000000000016a2ca2800000000000000001aba886 <|
  consChunk 288 0x80000000000000054da8109c800000000000000001265aaf8000000000000000005c5a1e <|
  0x8000000000000002afc2cb498000000000000b6f9e9393bd800000000000000012ed1630

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1269` pass. -/
theorem node1269_first : firstCheck 1269 node1269 = true := by
  cega

/-- The fields `13` to `24` of the node `1269` pass. -/
theorem node1269_second : fieldsCheck 13 12 1269 node1269 = true := by
  cega

/-- The stored value of the node `1270`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1270 : ℕ :=
  consChunk 288 0x80000000000000092802140780000000000000326284e9db7fffffffffffffd31fab5d8c <|
  consChunk 288 0x8000000000000007745cfde47ffffffffffffff5d19b86a87ffffffffffffff1f5d5a755 <|
  consChunk 288 0x7ffffffffffffffbb1329edb800000000000000407b8bb687ffffffffffffffa26922dd5 <|
  consChunk 288 0x80000000000000020d81de807ffffffffffffffdd0e2a79780000000000000041ec81968 <|
  consChunk 288 0x7ffffffffffffffe53b75a467ffffffffffffffe676f84e8800000000000000207cfb038 <|
  consChunk 288 0x7fffffffffffffff81091f658000000000000001e0eb4bbe7fffffffffffffffff285d2c <|
  consChunk 288 0x7fffffffffffffffc28f225380000000000000011fa4bd027fffffffffffffff06edfa4d <|
  consChunk 288 0x7fffffffffffffff2a3427c97fffffffffffffffbeed62797ffffffffffffffecee6f465 <|
  consChunk 288 0x800000000000000044875a9280000000000000003c80ab1e7ffffffffffffffff80a851d <|
  consChunk 288 0x80000000000000002afb4006800000000000000032bcc37680000000000000003fc964a7 <|
  consChunk 288 0x80000000000000000379c72980000000000000001e02d9e8800000000000000025ef7de9 <|
  consChunk 288 0x80000000000000000c8cda6c800000000000000012c377a280000000000000001811ea85 <|
  consChunk 288 0x800000000000000000147cbb800000000000000008ff1f72800000000000000004a9b508 <|
  consChunk 288 0x80000000000000000226b1198000000000000000012e72cb800000000000000006ad19cf <|
  consChunk 288 0x80000000000000000345591e8000000000000000001a2920800000000000000003782d9d <|
  consChunk 288 0x800000000000000000ffb95b8000000000000000011366fd800000000000000000e8682b <|
  consChunk 288 0x800000000000000536da571a8000000000000000009f5deb800000000000000000647550 <|
  0x8000000000000002810e1c098000000000000b55c5873476800000000000000012c22fea

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1270` pass. -/
theorem node1270_first : firstCheck 1270 node1270 = true := by
  cega

/-- The fields `13` to `24` of the node `1270` pass. -/
theorem node1270_second : fieldsCheck 13 12 1270 node1270 = true := by
  cega

/-- The stored value of the node `1271`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1271 : ℕ :=
  consChunk 288 0x800000000000000902a1b37980000000000000318c2795917fffffffffffffd3de7a1651 <|
  consChunk 288 0x800000000000000755e366647ffffffffffffff5fbb317727ffffffffffffff23061ca12 <|
  consChunk 288 0x7ffffffffffffffbc26919178000000000000003f6e56dfd7ffffffffffffffa3e53b948 <|
  consChunk 288 0x8000000000000002054421dc7ffffffffffffffdd957ae8680000000000000040e35ee91 <|
  consChunk 288 0x7ffffffffffffffe5a3ae4f47ffffffffffffffe6e523dd28000000000000001ffdd94b1 <|
  consChunk 288 0x7fffffffffffffff82aa13858000000000000001d937f03b7ffffffffffffffffedcbea0 <|
  consChunk 288 0x7fffffffffffffffc3dca6af80000000000000011b4617dd7fffffffffffffff0b23094f <|
  consChunk 288 0x7fffffffffffffff2dad9d8c7fffffffffffffffc04aa85c7ffffffffffffffed3c596e0 <|
  consChunk 288 0x800000000000000051d5cee780000000000000004ba679417ffffffffffffffff7f32f97 <|
  consChunk 288 0x80000000000000002a500b128000000000000000356ef4a3800000000000000049075728 <|
  consChunk 288 0x800000000000000002c9cb07800000000000000019724eb7800000000000000022572c52 <|
  consChunk 288 0x80000000000000000895144180000000000000000d69643c800000000000000012378c96 <|
  consChunk 288 0x800000000000000000408ebb800000000000000005e27b498000000000000000030060d7 <|
  consChunk 288 0x8000000000000000021faae280000000000000000055ba788000000000000000048683b9 <|
  consChunk 288 0x8000000000000000024d1ddf8000000000000000005981fa800000000000000001b60ea3 <|
  consChunk 288 0x8000000000000000005184f780000000000000000156e188800000000000000000376ab9 <|
  consChunk 288 0x80000000000000052077b16f800000000000000000282700800000000000000000c2412d <|
  0x800000000000000284706ae48000000000000b3c3090eda280000000000000001297c05c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1271` pass. -/
theorem node1271_first : firstCheck 1271 node1271 = true := by
  cega

/-- The fields `13` to `24` of the node `1271` pass. -/
theorem node1271_second : fieldsCheck 13 12 1271 node1271 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
