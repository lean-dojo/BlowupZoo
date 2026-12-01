/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0316
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2624` to `2631` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2624` to `2631`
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

* `node2624` to `node2631`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2624_first`, `_second` to `node2631_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2624`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2624 : ℕ :=
  consChunk 288 0x7fffffffffffffdf5d85c69b7fffffffffffffc39472dcbe80000000000000140b14b223 <|
  consChunk 288 0x7fffffffffffffee318f1bf18000000000000012c159544e800000000000001b964e4882 <|
  consChunk 288 0x800000000000000aaa2bc90f7ffffffffffffff9e3db5509800000000000000adcf8316f <|
  consChunk 288 0x7ffffffffffffffd397294478000000000000006707dcf9f7ffffffffffffff905d95550 <|
  consChunk 288 0x80000000000000046ce8ab7780000000000000030d815c2e7ffffffffffffffc4199135e <|
  consChunk 288 0x80000000000000011efb0cce7ffffffffffffffce08d96bb7fffffffffffffff836e3150 <|
  consChunk 288 0x8000000000000000aa67c7617ffffffffffffffd61448cec800000000000000234fd6020 <|
  consChunk 288 0x8000000000000001e9c5a35e80000000000000005104c95780000000000000022fee344d <|
  consChunk 288 0x80000000006b6b767d4e007a8000000000ba1d43ab18b6097ffffffffffffffff93a7595 <|
  consChunk 288 0x80000000000a45f834cb431d800000000014b5dc7b3292ab80000000001d9669d6724741 <|
  consChunk 288 0x80000000000113e269a6a04d8000000000037da09070ea238000000000086e07a8fd5cc9 <|
  consChunk 288 0x800000000001162a408cf5c18000000000016fcc7bdd4fcb80000000000309115faddb31 <|
  consChunk 288 0x80000000000042ae4564b8f2800000000000701de3c839c6800000000000362e3beeac1f <|
  consChunk 288 0x80000000000048e2961ecd6480000000000001ec2b569958800000000000803b827e826a <|
  consChunk 288 0x8000000000002cb14cbac0b680000000000023342f3635358000000000000b5524fa2496 <|
  consChunk 288 0x80000000000000c7576a5e4580000000000024ae7dea35be80000000000002d6d6b5e526 <|
  consChunk 288 0x8000000000000000c307baf680000000000000154846d23c8000000000001875cd911771 <|
  0x800000000000a825444d81d58000000000003409aa1cfa44800000000000000022499d3f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2624` pass. -/
theorem node2624_first : firstCheck 2624 node2624 = true := by
  cega

/-- The fields `13` to `24` of the node `2624` pass. -/
theorem node2624_second : fieldsCheck 13 12 2624 node2624 = true := by
  cega

/-- The stored value of the node `2625`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2625 : ℕ :=
  consChunk 288 0x7fffffffffffffdeee99160b7fffffffffffffc2c3a64444800000000000001451bfffb1 <|
  consChunk 288 0x7fffffffffffffedf3871fb98000000000000013014d0968800000000000001bf5e5cdae <|
  consChunk 288 0x800000000000000acf5f3e497ffffffffffffff9cdc2dbbe800000000000000b01d61a1c <|
  consChunk 288 0x7ffffffffffffffd2f50451c8000000000000006870f56fc7ffffffffffffff8edd2291c <|
  consChunk 288 0x80000000000000047cb504d3800000000000000317e39cbd7ffffffffffffffc34fbf0b3 <|
  consChunk 288 0x800000000000000122b506297ffffffffffffffcd5d652f37fffffffffffffff82126f7a <|
  consChunk 288 0x8000000000000000aca7797c7ffffffffffffffd57c7732780000000000000023c639c74 <|
  consChunk 288 0x8000000000000001f07e0139800000000000000051f5c6d68000000000000002374f18eb <|
  consChunk 288 0x80000000006ccf8170f639608000000000bb6b507bc5cc927ffffffffffffffff95cdd97 <|
  consChunk 288 0x80000000000a68dec728b513800000000014fc0a5ee6582a80000000001df9d2c6598f53 <|
  consChunk 288 0x8000000000011790e10bb533800000000003899bf70ca70e8000000000088ada89ec4f6f <|
  consChunk 288 0x80000000000119f13343d48380000000000174ca68fde9a480000000000313887bc73da9 <|
  consChunk 288 0x800000000000438acdd799aa80000000000071a87e3bbde780000000000036f22e00db10 <|
  consChunk 288 0x80000000000049dcc313db8f80000000000001f1a6384b2280000000000081fea3b02d39 <|
  consChunk 288 0x8000000000002d50efa11bd580000000000023a7f40852cb8000000000000b8042c88a75 <|
  consChunk 288 0x80000000000000c94686ec8a800000000000252c0d097fc480000000000002df62871855 <|
  consChunk 288 0x8000000000000000c5fbeeb68000000000000015b1e3995e80000000000018c94d8637ef <|
  0x800000000000a88342460c0880000000000034422d571cf0800000000000000022675704

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2625` pass. -/
theorem node2625_first : firstCheck 2625 node2625 = true := by
  cega

/-- The fields `13` to `24` of the node `2625` pass. -/
theorem node2625_second : fieldsCheck 13 12 2625 node2625 = true := by
  cega

/-- The stored value of the node `2626`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2626 : ℕ :=
  consChunk 288 0x7fffffffffffffde7e7c63967fffffffffffffc1f0567ec0800000000000001499215d87 <|
  consChunk 288 0x7fffffffffffffedb4d99d89800000000000001341e27f3d800000000000001c568c1a74 <|
  consChunk 288 0x800000000000000af4eba72f7ffffffffffffff9b768f293800000000000000b2703d0c6 <|
  consChunk 288 0x7ffffffffffffffd2519aa6c80000000000000069dd3719c7ffffffffffffff8d59c080c <|
  consChunk 288 0x80000000000000048ca597fb80000000000000032268a4a37ffffffffffffffc284d4792 <|
  consChunk 288 0x8000000000000001266bd1257ffffffffffffffccb06413e7fffffffffffffff80ab166d <|
  consChunk 288 0x8000000000000000aef636cc7ffffffffffffffd4e35818f800000000000000243e21052 <|
  consChunk 288 0x8000000000000001f749f66e800000000000000052f1215a80000000000000023ec078b8 <|
  consChunk 288 0x80000000006e374af1bfcda98000000000bcbbcc35cf7e947ffffffffffffffff97a980a <|
  consChunk 288 0x80000000000a8c087e753a2f80000000001542d4578f606c80000000001e5e1c861d2eec <|
  consChunk 288 0x8000000000011b479c2998d180000000000395a805a3b96e800000000008a7e3cbd7dfcc <|
  consChunk 288 0x8000000000011dbc4618974d80000000000179ccf81732e48000000000031e0e3910f713 <|
  consChunk 288 0x800000000000446a2adba1648000000000007333c0f96c0280000000000037b6840de08c <|
  consChunk 288 0x8000000000004ad86b57303f80000000000001f76b0fc6d480000000000083c39129eae0 <|
  consChunk 288 0x8000000000002df10cf3aab2800000000000241d3547d0d28000000000000bab15eeee11 <|
  consChunk 288 0x80000000000000cb5c28136680000000000025aa650e422380000000000002e8443755c8 <|
  consChunk 288 0x8000000000000000c8fbe47a8000000000000016236cbf26800000000000191d8a2cf4eb <|
  0x800000000000a8e17a75e223800000000000347af28d7082800000000000000022853152

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2626` pass. -/
theorem node2626_first : firstCheck 2626 node2626 = true := by
  cega

/-- The fields `13` to `24` of the node `2626` pass. -/
theorem node2626_second : fieldsCheck 13 12 2626 node2626 = true := by
  cega

/-- The stored value of the node `2627`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2627 : ℕ :=
  consChunk 288 0x7fffffffffffffde0d5a10b07fffffffffffffc11aaa8f0c8000000000000014e10f5bbf <|
  consChunk 288 0x7fffffffffffffed75a9297c800000000000001382f4f92e800000000000001cb81ae41a <|
  consChunk 288 0x800000000000000b1ab37d457ffffffffffffff9a0d817af800000000000000b4c61a425 <|
  consChunk 288 0x7ffffffffffffffd1adc071b8000000000000006b4b4d2e77ffffffffffffff8bd516318 <|
  consChunk 288 0x80000000000000049caae87c80000000000000032d11b6ef7ffffffffffffffc1b9fa4de <|
  consChunk 288 0x80000000000000012a133ffa7ffffffffffffffcc025c5ed7fffffffffffffff7f30b63f <|
  consChunk 288 0x8000000000000000b15ab1017ffffffffffffffd4499563580000000000000024b79b89f <|
  consChunk 288 0x8000000000000001fe270cf5800000000000000053fd85e78000000000000002463ca038 <|
  consChunk 288 0x80000000006fa23b70f5cf3f8000000000be0e6ccdd101527ffffffffffffffff98e3289 <|
  consChunk 288 0x80000000000aaf4b91e28bc880000000001589fba26ec7d380000000001ec2f36492dc14 <|
  consChunk 288 0x8000000000011f02e304d7f7800000000003a1aff41bce1e800000000008c4ffdb2194f3 <|
  consChunk 288 0x8000000000012183c76fa89e8000000000017ec91bffa84380000000000328909e9a2237 <|
  consChunk 288 0x800000000000454c85252f0880000000000074bb67ed6de680000000000038792b58000e <|
  consChunk 288 0x8000000000004bd3fba4392680000000000001fdb0ead01c8000000000008586856915c4 <|
  consChunk 288 0x8000000000002e90216674dd80000000000024940a7dfac38000000000000bd4bc8a3fa2 <|
  consChunk 288 0x80000000000000cdb71de8cb8000000000002628c3d17c5580000000000002f1b3ccf51c <|
  consChunk 288 0x8000000000000000cc07ce378000000000000016a13a213780000000000019723afac4e6 <|
  0x800000000000a93ffaa2c27580000000000034b4037c5452800000000000000022a3265b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2627` pass. -/
theorem node2627_first : firstCheck 2627 node2627 = true := by
  cega

/-- The fields `13` to `24` of the node `2627` pass. -/
theorem node2627_second : fieldsCheck 13 12 2627 node2627 = true := by
  cega

/-- The stored value of the node `2628`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2628 : ℕ :=
  consChunk 288 0x7fffffffffffffdd9b4833987fffffffffffffc042b4ab7f80000000000000152973e609 <|
  consChunk 288 0x7fffffffffffffed36083e278000000000000013c470a5b3800000000000001d1a7e3564 <|
  consChunk 288 0x800000000000000b40a69fb07ffffffffffffff98a15c8b4800000000000000b71de14a8 <|
  consChunk 288 0x7ffffffffffffffd109ea9758000000000000006cba7b77d7ffffffffffffff8a500ed12 <|
  consChunk 288 0x8000000000000004acbc7028800000000000000337dfc9177ffffffffffffffc0efd7a73 <|
  consChunk 288 0x80000000000000012da45fce7ffffffffffffffcb5397a557fffffffffffffff7d9f0977 <|
  consChunk 288 0x8000000000000000b3d8d0907ffffffffffffffd3af8cad58000000000000002532b5384 <|
  consChunk 288 0x800000000000000205140f308000000000000000551ece7f80000000000000024dc06ad6 <|
  consChunk 288 0x8000000000710fff79c4d4d58000000000bf6301a45ba3717ffffffffffffffff9948add <|
  consChunk 288 0x80000000000ad28fa37af120800000000015d15c3804e11b80000000001f2826fa199975 <|
  consChunk 288 0x80000000000122c08efe0706800000000003ada78f8ad320800000000008e21a1e5e12d6 <|
  consChunk 288 0x80000000000125433682566e80000000000183b8527c7f748000000000033305323b2be2 <|
  consChunk 288 0x8000000000004631f838c33c800000000000763cec95b2b58000000000003938ee600de0 <|
  consChunk 288 0x8000000000004cce879adbac8000000000000204989e46d280000000000087454c887354 <|
  consChunk 288 0x8000000000002f2d4ae317d0800000000000250c833099f98000000000000bfcaf877867 <|
  consChunk 288 0x80000000000000d0696bd45a80000000000026a6b6fe41ea80000000000002fbd246333f <|
  consChunk 288 0x8000000000000000cf1fdec880000000000000172ddfc6bb80000000000019c73698c195 <|
  0x800000000000a99ed5fd678b80000000000034ed6c24929c800000000000000022c12ec7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2628` pass. -/
theorem node2628_first : firstCheck 2628 node2628 = true := by
  cega

/-- The fields `13` to `24` of the node `2628` pass. -/
theorem node2628_second : fieldsCheck 13 12 2628 node2628 = true := by
  cega

/-- The stored value of the node `2629`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2629 : ℕ :=
  consChunk 288 0x7fffffffffffffdd284289a57fffffffffffffbf686bfa3c80000000000000157251f924 <|
  consChunk 288 0x7fffffffffffffecf5f463a980000000000000140657b8fd800000000000001d7db9f2e2 <|
  consChunk 288 0x800000000000000b66c660ce7ffffffffffffff97320ff89800000000000000b977a2432 <|
  consChunk 288 0x7ffffffffffffffd066121c28000000000000006e2acce5b7ffffffffffffff88caa082a <|
  consChunk 288 0x8000000000000004bcdabd19800000000000000342d364d87ffffffffffffffc0266a474 <|
  consChunk 288 0x8000000000000001311f13737ffffffffffffffcaa4106ea7fffffffffffffff7bf5ed65 <|
  consChunk 288 0x8000000000000000b670d72a7ffffffffffffffd3153832f80000000000000025af74661 <|
  consChunk 288 0x80000000000000020c1161778000000000000000565523be8000000000000002554c0a41 <|
  consChunk 288 0x800000000072809df6b942298000000000c0b97ff1c3d5987ffffffffffffffff98d8809 <|
  consChunk 288 0x80000000000af5d3a681fe7b80000000001618f5ae5eb4db80000000001f8db61a17ec59 <|
  consChunk 288 0x800000000001268092620883800000000003b98e24a33f3a800000000008ff31f3e7b375 <|
  consChunk 288 0x80000000000128fa563627fe800000000001889a309731e48000000000033d6b7aa9313b <|
  consChunk 288 0x800000000000471a8e140e9680000000000077b81f7ade9f80000000000039f5bed1f0fd <|
  consChunk 288 0x8000000000004dc802670e46800000000000020c25c39c5280000000000088ffcad4a91d <|
  consChunk 288 0x8000000000002fc87e8292aa8000000000002586a45c58ba8000000000000c22e2f17017 <|
  consChunk 288 0x80000000000000d37480e1e080000000000027243786f95a8000000000000306a278bbb5 <|
  consChunk 288 0x8000000000000000d24449f88000000000000017c9d26f4d8000000000001a1c7d2f1e13 <|
  0x800000000000a9fe0320f7598000000000003527259c76fc800000000000000022df4fbe

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2629` pass. -/
theorem node2629_first : firstCheck 2629 node2629 = true := by
  cega

/-- The fields `13` to `24` of the node `2629` pass. -/
theorem node2629_second : fieldsCheck 13 12 2629 node2629 = true := by
  cega

/-- The stored value of the node `2630`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2630 : ℕ :=
  consChunk 288 0x7fffffffffffffdcb42a161a7fffffffffffffbe8bac1d398000000000000015bbc5f147 <|
  consChunk 288 0x7fffffffffffffecb555d990800000000000001448c2c8fe800000000000001de1ea3d1a <|
  consChunk 288 0x800000000000000b8d25d14e7ffffffffffffff95bf215f3800000000000000bbd49a8c9 <|
  consChunk 288 0x7ffffffffffffffcfc1b241b8000000000000006f9d1737a7ffffffffffffff8743c808f <|
  consChunk 288 0x8000000000000004cd0f9af680000000000000034deca1997ffffffffffffffbf5d036d8 <|
  consChunk 288 0x8000000000000001348a34ce7ffffffffffffffc9f370dde7fffffffffffffff7a397621 <|
  consChunk 288 0x8000000000000000b91f4be37ffffffffffffffd27a2d1fb800000000000000262dd96f8 <|
  consChunk 288 0x80000000000000021321034f8000000000000000579cea5180000000000000025ce315a0 <|
  consChunk 288 0x800000000073f47b0739d14f8000000000c212070e10bfa17ffffffffffffffff97c2bc6 <|
  consChunk 288 0x80000000000b192ebd1cbbec80000000001660ec6db5a00180000000001ff3d097d9d11a <|
  consChunk 288 0x8000000000012a450be11a33800000000003c56eec8b82118000000000091c5b5eb535ca <|
  consChunk 288 0x8000000000012cad52a0e39c8000000000018d749beef20080000000000347cd5644531a <|
  consChunk 288 0x80000000000048063eb04c38800000000000792f3ef59e558000000000003ab0bef0c1b2 <|
  consChunk 288 0x8000000000004ec1471860c780000000000002143da4d1dc8000000000008ab80eb2c601 <|
  consChunk 288 0x80000000000030628fa0628b8000000000002602684a43928000000000000c47cae4c762 <|
  consChunk 288 0x80000000000000d6c8b7877a80000000000027a1ae02d6e18000000000000312082639a0 <|
  consChunk 288 0x8000000000000000d57544798000000000000018734e60108000000000001a7239d8e4ec <|
  0x800000000000aa5d6b5595808000000000003561211b383d800000000000000022fd9386

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2630` pass. -/
theorem node2630_first : firstCheck 2630 node2630 = true := by
  cega

/-- The fields `13` to `24` of the node `2630` pass. -/
theorem node2630_second : fieldsCheck 13 12 2630 node2630 = true := by
  cega

/-- The stored value of the node `2631`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2631 : ℕ :=
  consChunk 288 0x7fffffffffffffdc3eca95d47fffffffffffffbdac3abb00800000000000001606004e23 <|
  consChunk 288 0x7fffffffffffffec7403e5b780000000000000148bdc46c0800000000000001e473e89b6 <|
  consChunk 288 0x800000000000000bb3e62ba07ffffffffffffff9447c1aed800000000000000be36f8296 <|
  consChunk 288 0x7ffffffffffffffcf1be21a78000000000000007112d25f77ffffffffffffff85b9bae76 <|
  consChunk 288 0x8000000000000004dd6c37c68000000000000003592b36f77ffffffffffffffbe926a5fd <|
  consChunk 288 0x800000000000000137f230897ffffffffffffffc94122e997fffffffffffffff787116c8 <|
  consChunk 288 0x8000000000000000bbddb8057ffffffffffffffd1ddafef780000000000000026addf99d <|
  consChunk 288 0x80000000000000021a4636e4800000000000000058ef832f8000000000000002648bdafa <|
  consChunk 288 0x8000000000756c4671e141dc8000000000c36cdb79cc6c3e7ffffffffffffffff965f673 <|
  consChunk 288 0x80000000000b3ccbc301bd19800000000016a982ce52dad88000000000205ace491ff1d1 <|
  consChunk 288 0x8000000000012e11df9847b6800000000003d15ed734b71b80000000000939bb273779f8 <|
  consChunk 288 0x8000000000013063ec6ec11780000000000192529d8fc57a800000000003523d08b8ee83 <|
  consChunk 288 0x80000000000048f4f3766a878000000000007aa68393934e8000000000003b6c0715b819 <|
  consChunk 288 0x8000000000004fbbedc1e6ba800000000000021cac63a9ba8000000000008c71e7a26e8e <|
  consChunk 288 0x80000000000030fd057ed0a5800000000000267fc0bafd6f8000000000000c6c437ad665 <|
  consChunk 288 0x80000000000000da484232bf800000000000281fde645010800000000000031dcd8df7d4 <|
  consChunk 288 0x8000000000000000d8b303eb800000000000001926858ba98000000000001ac8baa319d5 <|
  0x800000000000aabd01a24d56800000000000359b56bb1f048000000000000000231bffdf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2631` pass. -/
theorem node2631_first : firstCheck 2631 node2631 = true := by
  cega

/-- The fields `13` to `24` of the node `2631` pass. -/
theorem node2631_second : fieldsCheck 13 12 2631 node2631 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
