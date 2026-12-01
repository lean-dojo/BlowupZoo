/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0821
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6664` to `6671` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6664` to `6671`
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

* `node6664` to `node6671`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6664_first`, `_second` to `node6671_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6664`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6664 : ℕ :=
  consChunk 288 0x7fffffffffffffd3adf2c58c7fffffffffffffab42e0a37a8000000000000011a96024de <|
  consChunk 288 0x7fffffffffffffe7626c78f18000000000000019882d3af0800000000000002633ee70f9 <|
  consChunk 288 0x800000000000000ebc83178f7ffffffffffffff7a66410ea800000000000000ed064fe65 <|
  consChunk 288 0x7ffffffffffffffc249cb3b48000000000000008e48708387ffffffffffffff67e93bb5c <|
  consChunk 288 0x8000000000000006235614528000000000000004328edd497ffffffffffffffaf1a82a3b <|
  consChunk 288 0x80000000000000017c8b24177ffffffffffffffbbae987117fffffffffffffff5ac57b75 <|
  consChunk 288 0x8000000000000000ec2dea9c7ffffffffffffffc5b508c848000000000000003074736c8 <|
  consChunk 288 0x8000000000000002a77ef3e280000000000000007141e7068000000000000002f93da721 <|
  consChunk 288 0x8000000000970f6b3a2d35ba80000000000ba5292154eade7ffffffffffffffff95a9c8f <|
  consChunk 288 0x80000000000db7b86f9952db80000000001cbeb33c227fe8800000000026dc88357d727a <|
  consChunk 288 0x8000000000014cbd19a72226800000000004c36e7717fbfa80000000000ba0345c8f8025 <|
  consChunk 288 0x8000000000017f76883ed1db800000000001ee5d67629505800000000004321f253850b0 <|
  consChunk 288 0x8000000000005b16c57a40ef80000000000097c257b28a6f80000000000049d577824b85 <|
  consChunk 288 0x80000000000062ed81deaac58000000000000298f9037e8a800000000000b035d927a654 <|
  consChunk 288 0x8000000000003d442d405870800000000000307a636d5a168000000000000f7a9d1c3214 <|
  consChunk 288 0x800000000000011a1c2982e580000000000031c9b9e870a480000000000003b733d8acd7 <|
  consChunk 288 0x8000000000000001184ce5ae80000000000000268d99cfbd80000000000021b5d0d59c45 <|
  0x800000000000a418390a00d280000000000030113315a41c80000000000000002cd9485c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6664` pass. -/
theorem node6664_first : firstCheck 6664 node6664 = true := by
  cega

/-- The fields `13` to `24` of the node `6664` pass. -/
theorem node6664_second : fieldsCheck 13 12 6664 node6664 = true := by
  cega

/-- The stored value of the node `6665`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6665 : ℕ :=
  consChunk 288 0x7fffffffffffffd319cf22be7fffffffffffffaa2159f04a8000000000000011e97dacd7 <|
  consChunk 288 0x7fffffffffffffe70dea7a368000000000000019dd89fcd08000000000000026b69388c8 <|
  consChunk 288 0x800000000000000eeef99bbf7ffffffffffffff7884dcfd7800000000000000f0160f136 <|
  consChunk 288 0x7ffffffffffffffc16c0e869800000000000000903116b3f7ffffffffffffff65eb2cd93 <|
  consChunk 288 0x800000000000000638e381d8800000000000000440ba067b7ffffffffffffffae1495781 <|
  consChunk 288 0x8000000000000001811a71d17ffffffffffffffbac93d8197fffffffffffffff58ef4092 <|
  consChunk 288 0x8000000000000000ef6918e87ffffffffffffffc4e534003800000000000000311523a67 <|
  consChunk 288 0x8000000000000002b0bd01bf800000000000000072b0ab3b800000000000000303023e29 <|
  consChunk 288 0x8000000000990389e4ddf14980000000000bd0c81bb4788e7ffffffffffffffff98782b4 <|
  consChunk 288 0x80000000000de51e4e8926ff80000000001d1df25427c6ec8000000000275c972a10ef0f <|
  consChunk 288 0x800000000001513e1d8500a5800000000004d339489a42fa80000000000bc6df87a0d645 <|
  consChunk 288 0x8000000000018479ecd0f92d800000000001f4cfcd5d4ee5800000000004401bd82c3fb2 <|
  consChunk 288 0x8000000000005c40d3f99e3c80000000000099c0b04742bf8000000000004ad5c9733e76 <|
  consChunk 288 0x800000000000643604bcef6580000000000002a17dfdaf19800000000000b28a964424d1 <|
  consChunk 288 0x8000000000003e16739abefb8000000000003118265168888000000000000fb1a05e246f <|
  consChunk 288 0x800000000000011d6e0e80dd800000000000326edfe72aeb80000000000003c359f8c041 <|
  consChunk 288 0x80000000000000011c99051480000000000000278318d05d800000000000222662f6062f <|
  0x800000000000a4a33ab4169f80000000000030630faac4a780000000000000002ce641cc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6665` pass. -/
theorem node6665_first : firstCheck 6665 node6665 = true := by
  cega

/-- The fields `13` to `24` of the node `6665` pass. -/
theorem node6665_second : fieldsCheck 13 12 6665 node6665 = true := by
  cega

/-- The stored value of the node `6666`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6666 : ℕ :=
  consChunk 288 0x7fffffffffffffd28367320a7fffffffffffffa8fb9e3d4b80000000000000122adb4fab <|
  consChunk 288 0x7fffffffffffffe6b7f84d08800000000000001a3450c18d80000000000000273b4d62e0 <|
  consChunk 288 0x800000000000000f225f09147ffffffffffffff769b09672800000000000000f33412e65 <|
  consChunk 288 0x7ffffffffffffffc0894146e8000000000000009223489e57ffffffffffffff63e2db857 <|
  consChunk 288 0x80000000000000064ee08f8e80000000000000044f11cc5f7ffffffffffffffad08ecd2b <|
  consChunk 288 0x800000000000000185d139ce7ffffffffffffffb9dfc04567fffffffffffffff5725a846 <|
  consChunk 288 0x8000000000000000f2a0baa17ffffffffffffffc410eaf1e80000000000000031b7b90cc <|
  consChunk 288 0x8000000000000002ba2122a8800000000000000074152cd580000000000000030cf286d7 <|
  consChunk 288 0x80000000009aff688ba1aa9380000000000bfd5a20794b2f7ffffffffffffffff9c2ef86 <|
  consChunk 288 0x80000000000e137494e1717480000000001d7ef5e8e22a66800000000027defbb6b99152 <|
  consChunk 288 0x80000000000155d6ac347ba5800000000004e3665f621d9d80000000000bee59794a43c3 <|
  consChunk 288 0x800000000001899f3d8a76dc800000000001fb700546420a8000000000044e6f174ee345 <|
  consChunk 288 0x8000000000005d6e3d371df28000000000009bcf4171fec98000000000004bde35c615dd <|
  consChunk 288 0x80000000000065864013e97e80000000000002a9a4b76712800000000000b4efa0b3cef2 <|
  consChunk 288 0x8000000000003eeeec6bcff580000000000031b7a74861998000000000000feb676cbffa <|
  consChunk 288 0x800000000000012081af67a98000000000003317d6f4d2ff80000000000003cf2afb7333 <|
  consChunk 288 0x800000000000000120f6b51b80000000000000287426e5d780000000000022990a2b78de <|
  0x800000000000a52ea598c98180000000000030b5716312d880000000000000002cf357eb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6666` pass. -/
theorem node6666_first : firstCheck 6666 node6666 = true := by
  cega

/-- The fields `13` to `24` of the node `6666` pass. -/
theorem node6666_second : fieldsCheck 13 12 6666 node6666 = true := by
  cega

/-- The stored value of the node `6667`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6667 : ℕ :=
  consChunk 288 0x7fffffffffffffd1eaeb90557fffffffffffffa7d1d886b380000000000000126d47d439 <|
  consChunk 288 0x7fffffffffffffe660bd6f13800000000000001a8c576eab8000000000000027c1f0837c <|
  consChunk 288 0x800000000000000f56918d3f7ffffffffffffff74a982cf4800000000000000f65e1574f <|
  consChunk 288 0x7ffffffffffffffbfa257089800000000000000941d80c047ffffffffffffff61d22ca46 <|
  consChunk 288 0x8000000000000006653b8b5280000000000000045d97a0b77ffffffffffffffabf8dd74b <|
  consChunk 288 0x80000000000000018aa17b2f7ffffffffffffffb8f2ba94e7fffffffffffffff55602ee8 <|
  consChunk 288 0x8000000000000000f5dc78907ffffffffffffffc338f01de800000000000000325c44c35 <|
  consChunk 288 0x8000000000000002c3a86f7980000000000000007577176d80000000000000031707f7b6 <|
  consChunk 288 0x80000000009d025e4a215e7a80000000000c2aadffd93aa77ffffffffffffffffa06b498 <|
  consChunk 288 0x80000000000e428dcf1032ec80000000001de17866a1d553800000000028635b617ab539 <|
  consChunk 288 0x8000000000015a82d8c2e229800000000004f3deef5f1a2f80000000000c167ac55c7482 <|
  consChunk 288 0x8000000000018eddf3f354b280000000000202320004a7c78000000000045d04ee0092cd <|
  consChunk 288 0x8000000000005e9f3095d6a28000000000009de965a672658000000000004cec73b0a42d <|
  consChunk 288 0x80000000000066dc7a4dc78c80000000000002b1aacf92c7800000000000b760caa01e7f <|
  consChunk 288 0x8000000000003fcbeab5b294800000000000325901f3e5908000000000001026ff1276ef <|
  consChunk 288 0x80000000000001237b36a2ad80000000000033c3cb6ad93480000000000003dae5babbcd <|
  consChunk 288 0x800000000000000125664314800000000000002966ba1654800000000000230d75561b4a <|
  0x800000000000a5ba6fee7852800000000000310853a6bac180000000000000002d009015

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6667` pass. -/
theorem node6667_first : firstCheck 6667 node6667 = true := by
  cega

/-- The fields `13` to `24` of the node `6667` pass. -/
theorem node6667_second : fieldsCheck 13 12 6667 node6667 = true := by
  cega

/-- The stored value of the node `6668`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6668 : ℕ :=
  consChunk 288 0x7fffffffffffffd1509976a57fffffffffffffa6a440cf748000000000000012b0863b25 <|
  consChunk 288 0x7fffffffffffffe6086b8024800000000000001ae56939fb80000000000000284a45eaaa <|
  consChunk 288 0x800000000000000f8b66d5817ffffffffffffff72b137fc3800000000000000f9913fe8f <|
  consChunk 288 0x7ffffffffffffffbeb87efe9800000000000000961dd786a7ffffffffffffff5fbb7d17f <|
  consChunk 288 0x80000000000000067bde50a780000000000000046c4d3a077ffffffffffffffaae60fa24 <|
  consChunk 288 0x80000000000000018f79d2b97ffffffffffffffb802ecd587fffffffffffffff539445e7 <|
  consChunk 288 0x8000000000000000f925d0cf7ffffffffffffffc25e366618000000000000003302dbad3 <|
  consChunk 288 0x8000000000000002cd4f4bf9800000000000000076dfebcc8000000000000003213a633c <|
  consChunk 288 0x80000000009f0b9170c2c6e380000000000c58897f69df987ffffffffffffffffa4b1b62 <|
  consChunk 288 0x80000000000e72306c3f6b0680000000001e45217538019a800000000028e943611e6868 <|
  consChunk 288 0x8000000000015f3db0c079f480000000000504861b8f1e0880000000000c3f118c964eed <|
  consChunk 288 0x800000000001942b4a87ccb78000000000020906817607348000000000046bc42558920e <|
  consChunk 288 0x8000000000005fd3e6f67613800000000000a0093b6336578000000000004dfda423f26d <|
  consChunk 288 0x800000000000683684b606e380000000000002b9dd2033bb800000000000b9d8cef40387 <|
  consChunk 288 0x80000000000040ab52a6243c80000000000032fc5797b75c8000000000001063324a9742 <|
  consChunk 288 0x8000000000000126877ef72a8000000000003471b0e7c45280000000000003e6d811e2b9 <|
  consChunk 288 0x800000000000000129e7fdcd800000000000002a620e8bb280000000000023833e71b26b <|
  0x800000000000a6469b316f3a800000000000315bb6a31d6180000000000000002d0deb1a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6668` pass. -/
theorem node6668_first : firstCheck 6668 node6668 = true := by
  cega

/-- The fields `13` to `24` of the node `6668` pass. -/
theorem node6668_second : fieldsCheck 13 12 6668 node6668 = true := by
  cega

/-- The stored value of the node `6669`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6669 : ℕ :=
  consChunk 288 0x7fffffffffffffd0b4ac3c6e7fffffffffffffa5730d3db68000000000000012f45b8b54 <|
  consChunk 288 0x7fffffffffffffe5af32b764800000000000001b3f52c9f08000000000000028d41837f8 <|
  consChunk 288 0x800000000000000fc0b5ae2f7ffffffffffffff70b310c07800000000000000fccacdb12 <|
  consChunk 288 0x7ffffffffffffffbdccdfe898000000000000009822714567ffffffffffffff5da11ac2c <|
  consChunk 288 0x800000000000000692b34b6980000000000000047b3456ba7ffffffffffffffa9d221c89 <|
  consChunk 288 0x800000000000000194493f8f7ffffffffffffffb711127127fffffffffffffff51b79af3 <|
  consChunk 288 0x8000000000000000fc8613497ffffffffffffffc181aa3fa80000000000000033ab934ab <|
  consChunk 288 0x8000000000000002d71247cd80000000000000007858f68b80000000000000032b81ceb3 <|
  consChunk 288 0x8000000000a11a2ab8f936f980000000000c86b65e08f3737ffffffffffffffffa889302 <|
  consChunk 288 0x80000000000ea22380cf569480000000001ea999c8b7d9d080000000002970425f9f9cbf <|
  consChunk 288 0x80000000000164025849b540800000000005153f4baea66a80000000000c67ec8ac74d9f <|
  consChunk 288 0x800000000001997c983c09898000000000020fde7409a8cc8000000000047a93cdf964f0 <|
  consChunk 288 0x800000000000610c98d5b441800000000000a228ece24e898000000000004f0ef20ce442 <|
  consChunk 288 0x80000000000069923637300680000000000002c2871c68db800000000000bc52787fb3f2 <|
  consChunk 288 0x800000000000418b0f6fbc8d80000000000033a1c91d14d4800000000000109eccf545e8 <|
  consChunk 288 0x8000000000000129d24da07e80000000000035207d46ac1780000000000003f34e0d6125 <|
  consChunk 288 0x80000000000000012e7c359d800000000000002b6d0edd2680000000000023fa016a842b <|
  0x800000000000a6d32d3e43d080000000000031af9daf436880000000000000002d1b66fb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6669` pass. -/
theorem node6669_first : firstCheck 6669 node6669 = true := by
  cega

/-- The fields `13` to `24` of the node `6669` pass. -/
theorem node6669_second : fieldsCheck 13 12 6669 node6669 = true := by
  cega

/-- The stored value of the node `6670`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6670 : ℕ :=
  consChunk 288 0x7fffffffffffffd0174f0ea67fffffffffffffa43e6363278000000000000013389c5cfa <|
  consChunk 288 0x7fffffffffffffe555367d6b800000000000001b99ee304580000000000000295f40a441 <|
  consChunk 288 0x800000000000000ff65f85b47ffffffffffffff6eafb572b8000000000000010008ade94 <|
  consChunk 288 0x7ffffffffffffffbce054e368000000000000009a29eb1b27ffffffffffffff5b84bf061 <|
  consChunk 288 0x8000000000000006a9aa6cd880000000000000048a4e7e1f7ffffffffffffffa8be4c0de <|
  consChunk 288 0x80000000000000019902df0c7ffffffffffffffb61db6cc47fffffffffffffff4fc259a3 <|
  consChunk 288 0x8000000000000001000461bc7ffffffffffffffc0a3fb8a180000000000000034567e6f1 <|
  consChunk 288 0x8000000000000002e0eef927800000000000000079e94b59800000000000000335d8445e <|
  consChunk 288 0x8000000000a32d88bae3a3d780000000000cb50eb2ce4c957ffffffffffffffffab95b97 <|
  consChunk 288 0x80000000000ed23b9a7b774880000000001f0e9f07c6ce18800000000029f8025252715e <|
  consChunk 288 0x80000000000168cd25e5185180000000000525f48fe2672380000000000c90e63241da9c <|
  consChunk 288 0x8000000000019ec9b1514a7180000000000216ae447431ec8000000000048960d3d53263 <|
  consChunk 288 0x800000000000624974613b92800000000000a443fc23dbf0800000000000501e33dacda3 <|
  consChunk 288 0x8000000000006aede6fd962f80000000000002cbe2b0f92d800000000000bec9cb6a2e63 <|
  consChunk 288 0x80000000000042698a05caec80000000000034497111c26980000000000010d8e057ad98 <|
  consChunk 288 0x800000000000012d7cfdc3d080000000000035cf64148dab8000000000000400819d8119 <|
  consChunk 288 0x800000000000000133233c69800000000000002c8d0351c9800000000000247172d6e95e <|
  0x800000000000a760354188dd80000000000032041384a3c080000000000000002d28fb13

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6670` pass. -/
theorem node6670_first : firstCheck 6670 node6670 = true := by
  cega

/-- The fields `13` to `24` of the node `6670` pass. -/
theorem node6670_second : fieldsCheck 13 12 6670 node6670 = true := by
  cega

/-- The stored value of the node `6671`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6671 : ℕ :=
  consChunk 288 0x7fffffffffffffcf7891fc2b7fffffffffffffa3064ce99f80000000000000137d372c2f <|
  consChunk 288 0x7fffffffffffffe4fa84a9eb800000000000001bf52c1fd78000000000000029ebb0fa8b <|
  consChunk 288 0x80000000000000102c57be247ffffffffffffff6ca7637378000000000000010349ffa81 <|
  consChunk 288 0x7ffffffffffffffbbf339d928000000000000009c33aeed67ffffffffffffff596727ecd <|
  consChunk 288 0x8000000000000006c0bcfd378000000000000004999ccd0c7ffffffffffffffa7ab19053 <|
  consChunk 288 0x80000000000000019da0ce8a7ffffffffffffffb529142637fffffffffffffff4db0e939 <|
  consChunk 288 0x800000000000000103a423387ffffffffffffffbfc573e4f8000000000000003503aa833 <|
  consChunk 288 0x8000000000000002eae4a14780000000000000007b9435ea8000000000000003403b3ae2 <|
  consChunk 288 0x8000000000a545686d1e1fef80000000000ce385f8953bb07ffffffffffffffffadad1b0 <|
  consChunk 288 0x80000000000f0264da8d3b5a80000000001f741371cce24880000000002a805cc855bfd2 <|
  consChunk 288 0x8000000000016d9c801f252c800000000005369bacf3e90080000000000cb9ed68001b80 <|
  consChunk 288 0x800000000001a40ec7c83e638000000000021d7088e176bd8000000000049822634e66e8 <|
  consChunk 288 0x800000000000638a95bf6556800000000000a6584a36ce36800000000000512a6ab61931 <|
  consChunk 288 0x8000000000006c48d2186c4080000000000002d60bf88a21800000000000c13cef943500 <|
  consChunk 288 0x800000000000434606a0f96080000000000034f35f0b11028000000000001110fa0de6d8 <|
  consChunk 288 0x8000000000000131977bfe5d800000000000367e05ad6f3c800000000000040e8e2fdaaf <|
  consChunk 288 0x800000000000000137dd65a3800000000000002dc4b4077580000000000024e971c3b33d <|
  0x800000000000a7edbb7efdef80000000000032592073e03c80000000000000002d36a123

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6671` pass. -/
theorem node6671_first : firstCheck 6671 node6671 = true := by
  cega

/-- The fields `13` to `24` of the node `6671` pass. -/
theorem node6671_second : fieldsCheck 13 12 6671 node6671 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
