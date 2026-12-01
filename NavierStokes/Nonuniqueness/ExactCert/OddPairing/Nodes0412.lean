/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0400
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3296` to `3303` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3296` to `3303`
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

* `node3296` to `node3303`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3296_first`, `_second` to `node3303_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3296`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3296 : ℕ :=
  consChunk 288 0x8000000000000461165af6a58000000000001729b57345d97fffffffffffeb6c83fb7416 <|
  consChunk 288 0x80000000000002d218e0a9057ffffffffffff9352c936e707ffffffffffffef3b111aaee <|
  consChunk 288 0x7ffffffffffffc8df4547648800000000000015a86d56d6980000000000000107514141b <|
  consChunk 288 0x800000000000004b2734d4608000000000000000238e6894800000000000013ad2c45e38 <|
  consChunk 288 0x7ffffffffffffeba664945a57fffffffffffffa5bf396aaf800000000000018304de1c64 <|
  consChunk 288 0x800000000000005d17b9dc46800000000000001098343c75800000000000008c7c92a65f <|
  consChunk 288 0x800000000000001affca1c7b80000000000000ba97c406d37fffffffffffffdaf5f29d88 <|
  consChunk 288 0x8000000000000055b8d79f3c7fffffffffffffcd83b86b717fffffffffffff10dfe4aa37 <|
  consChunk 288 0x800000028ea213cd79a8a85580000002b9de735cff7ce43a800000000000004bd1aefd11 <|
  consChunk 288 0x8000000043bce63e5b547cbe80000000555879467a2a893180000000ce5af521e577de97 <|
  consChunk 288 0x8000000002c1811ceb39974f800000001566003c6eb6fc1f800000002e6eefabe629ccd4 <|
  consChunk 288 0x800000000461625c39288251800000000ac6da7982ff1243800000000ff7c80876bab53a <|
  consChunk 288 0x800000000199619d79be5017800000000391f3a25e32322d8000000000f8005e5dc2c688 <|
  consChunk 288 0x8000000001d9c0fb8e127e6780000000002fda7ffab23c65800000000245d1a5a600c1b1 <|
  consChunk 288 0x8000000000c36838fdf45ad08000000001614227291d6a7e80000000006d043f295c139c <|
  consChunk 288 0x8000000000270fc05098f0358000000000d9348688bdb8d68000000000195a506eed04ea <|
  consChunk 288 0x800000000000008abdadff5b8000000000265dd0c7a6592f80000000009d9afa17073ca7 <|
  0x8000000000098e1cc28cfb52800000000009b212cc315074800000000000000066714d36

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3296` pass. -/
theorem node3296_first : firstCheck 3296 node3296 = true := by
  cega

/-- The fields `13` to `24` of the node `3296` pass. -/
theorem node3296_second : fieldsCheck 13 12 3296 node3296 = true := by
  cega

/-- The stored value of the node `3297`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3297 : ℕ :=
  consChunk 288 0x800000000000048018dc821a800000000000174c3bed83737fffffffffffeb5aebb5421e <|
  consChunk 288 0x80000000000002e69ff25d327ffffffffffff92c418489e57ffffffffffffee856f93dfb <|
  consChunk 288 0x7ffffffffffffc8cd6816679800000000000015b326fce99800000000000000c877a7b50 <|
  consChunk 288 0x800000000000004667e488507ffffffffffffffec09833f38000000000000149f8774ce6 <|
  consChunk 288 0x7ffffffffffffeb2fa48454f7fffffffffffffa4bf805ca18000000000000182e832aa97 <|
  consChunk 288 0x800000000000005f47b1109b80000000000000179b9df96080000000000000891af897fb <|
  consChunk 288 0x800000000000001ca965ae6d80000000000000b4e79434b57fffffffffffffdb157dedec <|
  consChunk 288 0x8000000000000052d7a35d787fffffffffffffcf98927dfa7fffffffffffff0a403b1e33 <|
  consChunk 288 0x800000028ed309050872b7a480000002bc4e37fff4f0a50b800000000000004ce325198e <|
  consChunk 288 0x8000000043cf6fde6786b75280000000559b2422cc73277480000000cf0b6b862885aeb0 <|
  consChunk 288 0x8000000002bf14e351cbab928000000015813e1baee9f267800000002e9615857e01ef36 <|
  consChunk 288 0x80000000046a5ac95ece5f7d800000000acd27550d1f8995800000000ff6d0709c0eec6a <|
  consChunk 288 0x80000000019b249855c1599c80000000038d4b4d571437ff8000000000f9ff9369b3787d <|
  consChunk 288 0x8000000001dc34bbedc6820980000000002f1b52bf6cdb158000000002482f19dacf5c76 <|
  consChunk 288 0x8000000000c11c4a8510f689800000000161ce0969a75bb380000000006ed7685696d957 <|
  consChunk 288 0x8000000000260dc73808add38000000000da7772eff24a2e8000000000194316bec74e13 <|
  consChunk 288 0x80000000000000873adeeebb800000000025af7a6dc4376980000000009e6d5abd7e9e07 <|
  0x800000000009951658463fc3800000000009b8d6782a5f37800000000000000064aeb38a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3297` pass. -/
theorem node3297_first : firstCheck 3297 node3297 = true := by
  cega

/-- The fields `13` to `24` of the node `3297` pass. -/
theorem node3297_second : fieldsCheck 13 12 3297 node3297 = true := by
  cega

/-- The stored value of the node `3298`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3298 : ℕ :=
  consChunk 288 0x800000000000049e1d76af1a800000000000176b1c6084117fffffffffffeb4b40be477b <|
  consChunk 288 0x80000000000002faab0b6b8b7ffffffffffff92495150b287ffffffffffffedd7b2fefa5 <|
  consChunk 288 0x7ffffffffffffc8c6eff2b3b800000000000015b952ee8b88000000000000008adabd193 <|
  consChunk 288 0x8000000000000041a21bcc6f7ffffffffffffffd4443c21b8000000000000158e4d8caac <|
  consChunk 288 0x7ffffffffffffeabcb9ea9497fffffffffffffa3cb7bef688000000000000182517a6405 <|
  consChunk 288 0x800000000000006135e1c654800000000000001e9dd68ae1800000000000008591804a69 <|
  consChunk 288 0x800000000000001e2f3a0baa80000000000000aefa9f4d7b7fffffffffffffdb274cb98f <|
  consChunk 288 0x800000000000004fb4b848da7fffffffffffffd1db4f45787fffffffffffff03f6945637 <|
  consChunk 288 0x800000028f12377a2a41770c80000002becaf49258fd2fcb800000000000004dd4de905f <|
  consChunk 288 0x8000000043e3aab000a1941d8000000055e255204e0e1bb080000000cfc8c4be5b2539ac <|
  consChunk 288 0x8000000002bcc9d7c33937ec80000000159d86072e136b65800000002ec03dd558ddf7fc <|
  consChunk 288 0x8000000004738cb01499d2c9800000000ad451961a0df702800000000ff61b6ab290a6bb <|
  consChunk 288 0x80000000019cff569072f2d98000000003889d3e854c96a68000000000fc18c2ca2f2409 <|
  consChunk 288 0x8000000001dec04669acc70d80000000002e608078c7353f80000000024ab46ecde914c1 <|
  consChunk 288 0x8000000000bee5d51b462e1d8000000001626aa94f4467e98000000000709caf8b6e5540 <|
  consChunk 288 0x80000000002510f79cd81d298000000000dbba2646b1feec8000000000192cabc376cbce <|
  consChunk 288 0x8000000000000083d152e2e3800000000025012d37f6c02480000000009f46c6e4b9938c <|
  0x8000000000099bf7e9833715800000000009bf8153b4e910800000000000000062f12cfd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3298` pass. -/
theorem node3298_first : firstCheck 3298 node3298 = true := by
  cega

/-- The fields `13` to `24` of the node `3298` pass. -/
theorem node3298_second : fieldsCheck 13 12 3298 node3298 = true := by
  cega

/-- The stored value of the node `3299`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3299 : ℕ :=
  consChunk 288 0x80000000000004bb25fcf50b80000000000017867650f4be7fffffffffffeb3d71cfe11d <|
  consChunk 288 0x800000000000030e37ab5cf07ffffffffffff91e1d0192187ffffffffffffed31a9ecc6c <|
  consChunk 288 0x7ffffffffffffc8cb894b469800000000000015bb2528c1b8000000000000004e5039f66 <|
  consChunk 288 0x800000000000003cd8f97ba87ffffffffffffffbac597c6a800000000000016793494835 <|
  consChunk 288 0x7ffffffffffffea4ddf1dd957fffffffffffffa2e27598ad800000000000018143f0e016 <|
  consChunk 288 0x8000000000000062e09b959680000000000000259e744e778000000000000081e3a9899d <|
  consChunk 288 0x800000000000001f8f4ad8b580000000000000a8d5fbc5d47fffffffffffffdb2c0985d6 <|
  consChunk 288 0x800000000000004c50e45a337fffffffffffffd447a54f347ffffffffffffefe056b720f <|
  consChunk 288 0x800000028f5f9c059dfae0b880000002c1548384e06be79a800000000000004ea4388074 <|
  consChunk 288 0x8000000043f99561c91b5d4880000000562df1f9f3eeebd080000000d092a99ce2048919 <|
  consChunk 288 0x8000000002baa083c226307e8000000015bad3d9d756141d800000002eed4f8212f76c11 <|
  consChunk 288 0x80000000047cf6ba52bd479b800000000adc51123f148db1800000000ff5aaf01f5c3e31 <|
  consChunk 288 0x80000000019ef15322ce4dd8800000000383eb969ebf1be88000000000fe4ba4459beba7 <|
  consChunk 288 0x8000000001e16328373b8ede80000000002daaca3e11493380000000024d5e693a3a2042 <|
  consChunk 288 0x8000000000bcc7a0a1d3dce88000000001631762a3ff1bbe80000000007252d22be7f2fc <|
  consChunk 288 0x8000000000241a744a0c09008000000000dcfaf43a7600cd8000000000191685a11784f0 <|
  consChunk 288 0x80000000000000808047f7f9800000000024521ea528cc778000000000a0269b5b47db59 <|
  0x800000000009a2c2b4b42ec3800000000009c614aad7aa518000000000000000613e305d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3299` pass. -/
theorem node3299_first : firstCheck 3299 node3299 = true := by
  cega

/-- The fields `13` to `24` of the node `3299` pass. -/
theorem node3299_second : fieldsCheck 13 12 3299 node3299 = true := by
  cega

/-- The stored value of the node `3300`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3300 : ℕ :=
  consChunk 288 0x80000000000004d7340480bf800000000000179e6872cc947fffffffffffeb316e9e46ba <|
  consChunk 288 0x8000000000000321430cd8957ffffffffffff918cfaf1ed77ffffffffffffec932bfa2bd <|
  consChunk 288 0x7ffffffffffffc8dae745de6800000000000015b8cdf206080000000000000012b93793d <|
  consChunk 288 0x80000000000000380f4585347ffffffffffffff9f747d1b48000000000000175feecbe41 <|
  consChunk 288 0x7ffffffffffffe9e34f868fe7fffffffffffffa203b05043800000000000017fc2ae8f73 <|
  consChunk 288 0x800000000000006446b70f7f800000000000002c9cc7bdaa800000000000007e15168ed1 <|
  consChunk 288 0x8000000000000020c7bed3fd80000000000000a27ea7cc8a7fffffffffffffdb244ff7d7 <|
  consChunk 288 0x8000000000000048ad41bc447fffffffffffffd6d918e9a07ffffffffffffef86f1d3f95 <|
  consChunk 288 0x800000028fbb2de978e3c17d80000002c3eab6c31ad60808800000000000004f4ef7a806 <|
  consChunk 288 0x8000000044112d4cb43cf2cd80000000567de0f277f0f97080000000d168c58d820030db <|
  consChunk 288 0x8000000002b89954fcdea7c28000000015d9233f56af37f9800000002f1d315d93f2dde1 <|
  consChunk 288 0x8000000004869774ae5724f0800000000ae51d48d9459784800000000ff58091d8fe3693 <|
  consChunk 288 0x8000000001a0fa121ce122b980000000037f3870da78e08980000000010097e1b393e43a <|
  consChunk 288 0x8000000001e41ce57fd9513180000000002cfae1c8ee42f480000000025029a4f18ad6a5 <|
  consChunk 288 0x8000000000bac4510bc2ae04800000000163d396f3e17cdc800000000073f8b0de872554 <|
  consChunk 288 0x8000000000232b47e4aa2ede8000000000de382c449cb35f80000000001900273f6f499a <|
  consChunk 288 0x800000000000007d47020cb3800000000023a198401fd9518000000000a10c4a85d865e7 <|
  0x800000000009a977cc0af3d1800000000009cc919cdd458e80000000000000005fc2ccd5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3300` pass. -/
theorem node3300_first : firstCheck 3300 node3300 = true := by
  cega

/-- The fields `13` to `24` of the node `3300` pass. -/
theorem node3300_second : fieldsCheck 13 12 3300 node3300 = true := by
  cega

/-- The stored value of the node `3301`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3301 : ℕ :=
  consChunk 288 0x80000000000004f2495e672580000000000017b3111986237fffffffffffeb2727577c2f <|
  consChunk 288 0x8000000000000333ca8b41797ffffffffffff914a3c01e077ffffffffffffebfc12a3e70 <|
  consChunk 288 0x7ffffffffffffc8f4be704a3800000000000015b27bd82d57ffffffffffffffd7fc3c5de <|
  consChunk 288 0x80000000000000334798810a7ffffffffffffff823e16333800000000000018422f8eaa2 <|
  consChunk 288 0x7ffffffffffffe97d44a9e2d7fffffffffffffa12e6bab87800000000000017dd0da2237 <|
  consChunk 288 0x80000000000000656770450c800000000000003397f709ff800000000000007a29734ecb <|
  consChunk 288 0x8000000000000021d6f1c78f800000000000009bf9a260d37fffffffffffffdb10aef92d <|
  consChunk 288 0x8000000000000044cb2d279e7fffffffffffffd98b158e667ffffffffffffef335d4b9a1 <|
  consChunk 288 0x800000029024e0274d6571dc80000002c68d5a24a2eb45ee800000000000004fd339278c <|
  consChunk 288 0x80000000442a6ea41b8796848000000056d208a904a2662b80000000d24ac688465a70f4 <|
  consChunk 288 0x8000000002b6b4a0c5ebc9908000000015f86fac824f966f800000002f4fca3d857dacbd <|
  consChunk 288 0x8000000004906d53bfc401a8800000000aeead6d00c83760800000000ff59d8ac1fbb437 <|
  consChunk 288 0x8000000001a3191fddb6a5a480000000037a85e65b4ae86c800000000102fd1375c0d556 <|
  consChunk 288 0x8000000001e6ecfa7380a75980000000002c516946593fbe800000000253129c505fc95c <|
  consChunk 288 0x8000000000b8de6313a7435a8000000001649eacf1883cc18000000000758d4e5eeaa0e5 <|
  consChunk 288 0x8000000000224462eb546bff8000000000df701e3d2533fd800000000018e922a8b0a5fe <|
  consChunk 288 0x800000000000007a24ca9d17800000000022eef87a668ab18000000000a1f75bf0eeaf63 <|
  0x800000000009b018253ca9a7800000000009d2f92c19d39980000000000000005e4a8c0f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3301` pass. -/
theorem node3301_first : firstCheck 3301 node3301 = true := by
  cega

/-- The fields `13` to `24` of the node `3301` pass. -/
theorem node3301_second : fieldsCheck 13 12 3301 node3301 = true := by
  cega

/-- The stored value of the node `3302`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3302 : ℕ :=
  consChunk 288 0x800000000000050c68a0514380000000000017c48eb8fc8e7fffffffffffeb1e8c15d96a <|
  consChunk 288 0x8000000000000345cc13bb2c7ffffffffffff9118f9d61887ffffffffffffeb6c31466e3 <|
  consChunk 288 0x7ffffffffffffc918beddd47800000000000015a85df0d807ffffffffffffff9dfea7cb1 <|
  consChunk 288 0x800000000000002e8487bd017ffffffffffffff63114f2a78000000000000191fb0c317b <|
  consChunk 288 0x7ffffffffffffe91bf2ec4927fffffffffffffa061e71394800000000000017b71e0151c <|
  consChunk 288 0x8000000000000066423d6608800000000000003a8f1c40848000000000000076245abbe2 <|
  consChunk 288 0x8000000000000022bb882b6b80000000000000954c082c977fffffffffffffdaf1ab11e7 <|
  consChunk 288 0x8000000000000040ac3add057fffffffffffffdc5909129f7ffffffffffffeee5b7675db <|
  consChunk 288 0x80000002909ca4ada9249ade80000002c93c3757dca9d91e80000000000000502f6147bd <|
  consChunk 288 0x8000000044455514b916963280000000572a50474ac73ac380000000d3385dc15d6ff2c6 <|
  consChunk 288 0x8000000002b4f2ae8c1eb0fe800000001618b476fd6ebb4f800000002f85016382a099a5 <|
  consChunk 288 0x80000000049a76c4c82caf04800000000af8f88c585b6752800000000ff602f9887313b1 <|
  consChunk 288 0x8000000001a54e103198dc56800000000375d61d664b89a78000000001057abe45d1413e <|
  consChunk 288 0x8000000001e9d2e01d27285280000000002baef3951b57ad80000000025615b7ec7aed0f <|
  consChunk 288 0x8000000000b7182b8b69376c800000000165781000b155458000000000770fce091f442b <|
  consChunk 288 0x800000000021669a3edb3d388000000000e0a120c2b05383800000000018d11b7bf168ac <|
  consChunk 288 0x800000000000007718f09d9a80000000002239b2845492a28000000000a2e76c535c8a8b <|
  0x800000000009b6a4bad52b17800000000009d94d0cfa584b80000000000000005cd5842e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3302` pass. -/
theorem node3302_first : firstCheck 3302 node3302 = true := by
  cega

/-- The fields `13` to `24` of the node `3302` pass. -/
theorem node3302_second : fieldsCheck 13 12 3302 node3302 = true := by
  cega

/-- The stored value of the node `3303`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3303 : ℕ :=
  consChunk 288 0x8000000000000525959a0ecd80000000000017d300557d847fffffffffffeb178c67025c <|
  consChunk 288 0x800000000000035746874c557ffffffffffff90f890ed2767ffffffffffffeae34e26786 <|
  consChunk 288 0x7ffffffffffffc9468f0dd168000000000000159aa5d63e17ffffffffffffff649ef0d1d <|
  consChunk 288 0x8000000000000029c8cbc0567ffffffffffffff41dae62b3800000000000019f8379d116 <|
  consChunk 288 0x7ffffffffffffe8bf86be7647fffffffffffff9f9d64b80f8000000000000178a9a319ca <|
  consChunk 288 0x8000000000000066d6aa16678000000000000041815fafb38000000000000072093f35f5 <|
  consChunk 288 0x8000000000000023747ff3cf800000000000008e7b2c76877fffffffffffffdac7c0abf4 <|
  consChunk 288 0x800000000000003c522c61227fffffffffffffdf3e7bf55e7ffffffffffffee9e18f2872 <|
  consChunk 288 0x8000000291227082e049a0b180000002cbf71a64ec3b95b38000000000000050620be18f <|
  consChunk 288 0x800000004461dca9450380138000000057869ff7c5adc11d80000000d43140d9e6b5e24f <|
  consChunk 288 0x8000000002b353c6887c80aa800000001639ed06380bbc7d800000002fbcbf19dca13b3d <|
  consChunk 288 0x8000000004a4b2462f920704800000000b03f5ca03db9239800000000ff6b232887570b3 <|
  consChunk 288 0x8000000001a7987d65e1afd78000000003712b5f69e8c1be8000000001081052e19a3e7f <|
  consChunk 288 0x8000000001ecce13b419a92380000000002b1404cd9225068000000002592f63a141741f <|
  consChunk 288 0x8000000000b573d8577e08fd8000000001665f2feff868cb8000000000787f72df4df4cf <|
  consChunk 288 0x80000000002092a632ed6a9c8000000000e1c998af957575800000000018b7c9079e5114 <|
  consChunk 288 0x800000000000007422c856ac800000000021814d99422db88000000000a3dc2ddebb3256 <|
  0x800000000009bd22014044e5800000000009df906df2488880000000000000005b63c9f6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3303` pass. -/
theorem node3303_first : firstCheck 3303 node3303 = true := by
  cega

/-- The fields `13` to `24` of the node `3303` pass. -/
theorem node3303_second : fieldsCheck 13 12 3303 node3303 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
