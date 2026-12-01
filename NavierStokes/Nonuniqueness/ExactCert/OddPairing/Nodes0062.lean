/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0050
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `496` to `503` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `496` to `503`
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

* `node0496` to `node0503`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0496_first`, `_second` to `node0503_first`, `_second`: the two tests of a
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

/-- The stored value of the node `496`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0496 : ℕ :=
  consChunk 288 0x800000000000007613af1f6c7fffffffffffffe737616b4180000000000000c9caf4d2bc <|
  consChunk 288 0x7fffffffffffffcb52b0da3f8000000000000036e2927f387fffffffffffffd4555f577a <|
  consChunk 288 0x7fffffffffffffcd0d8afb5f80000000000000113a267c5b7fffffffffffffe6d4c49e4e <|
  consChunk 288 0x7fffffffffffffee349303b78000000000000026df308caa7fffffffffffffff0a6c249d <|
  consChunk 288 0x7fffffffffffffe4da564d878000000000000006e6aee0217ffffffffffffff2f035c4ae <|
  consChunk 288 0x7fffffffffffffecdbe8888880000000000000192f23abd27ffffffffffffffbb0454fc2 <|
  consChunk 288 0x7ffffffffffffff79141182b7ffffffffffffff2b5cd857580000000000000071b98baab <|
  consChunk 288 0x7ffffffffffffff70c9b790b7fffffffffffffefe48385078000000000000017f364738a <|
  consChunk 288 0x80000000002978f31933a24680000000045db47c4662783880000000000000002db3cbde <|
  consChunk 288 0x80000000005a6ba2e2cd402080000000002bdb5471039baa8000000001528aa2f54f20bd <|
  consChunk 288 0x800000000008138a6579074e800000000012eb9a2c5a621080000000004f04b87dc2aa12 <|
  consChunk 288 0x80000000002a8b3311b7dcff800000000003d884a1863767800000000041cf84047a411a <|
  consChunk 288 0x800000000008e55c579241348000000000051fc431f314dd80000000000b32e2901bdb38 <|
  consChunk 288 0x80000000001989bb8c4adc27800000000006855c484d8f5a800000000015fa81fb1282f9 <|
  consChunk 288 0x800000000009ddabe68878a78000000000031bbea99a964380000000000888f810de9fd4 <|
  consChunk 288 0x80000000000770dea465d64980000000001831e033c81c208000000000075318f0e61932 <|
  consChunk 288 0x80000000000000017365433e80000000000126451987228080000000000848b72c8d98ce <|
  0x8000000000008f17a4e4ac638000000000008b2c184b00688000000000000000081f0d66

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `496` pass. -/
theorem node0496_first : firstCheck 496 node0496 = true := by
  cega

/-- The fields `13` to `24` of the node `496` pass. -/
theorem node0496_second : fieldsCheck 13 12 496 node0496 = true := by
  cega

/-- The stored value of the node `497`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0497 : ℕ :=
  consChunk 288 0x8000000000000077cdef21ff7fffffffffffffe7ac57985780000000000000cc1aa63597 <|
  consChunk 288 0x7fffffffffffffcb5a78add480000000000000382dbd9b6a7fffffffffffffd4a40f761e <|
  consChunk 288 0x7fffffffffffffccc521e12a8000000000000011ae47c96a7fffffffffffffe584d711b1 <|
  consChunk 288 0x7fffffffffffffee5778c83e80000000000000279d24bead7ffffffffffffffde0896dba <|
  consChunk 288 0x7fffffffffffffe3c5dd9e088000000000000007055ce2887ffffffffffffff3d18ad41e <|
  consChunk 288 0x7fffffffffffffed51415a99800000000000001925924a0c7ffffffffffffffb87a5f7b8 <|
  consChunk 288 0x7ffffffffffffff726d464677ffffffffffffff17c7900f980000000000000074433c087 <|
  consChunk 288 0x7ffffffffffffff607c0ca367ffffffffffffff02613cca28000000000000017e21465e7 <|
  consChunk 288 0x8000000000283322afb7dfe480000000045cc9c339c0ed077fffffffffffffff6afd48ba <|
  consChunk 288 0x80000000005c45680116c0dd80000000002a2fbf318d97ab80000000015411fcaccf7ab5 <|
  consChunk 288 0x8000000000084691d591df3b80000000001425cd49710ba280000000004d344a0f7f0f46 <|
  consChunk 288 0x80000000002b0d4ba3d3fbbc8000000000041050d58d5919800000000040ed711d39bc5c <|
  consChunk 288 0x800000000008e06fabf17bb68000000000047f1a29ff7cc880000000000ae05d41197103 <|
  consChunk 288 0x80000000001906e96ca766b7800000000006a7a385bd399b800000000016f32ffa9ff3ec <|
  consChunk 288 0x80000000000aa540d0f5ef268000000000031000bcb15a14800000000007f7f85f4c8661 <|
  consChunk 288 0x800000000007209d2de4b9d88000000000178e270899297a8000000000078e8b1238b906 <|
  consChunk 288 0x80000000000000017a4697e0800000000001373f67678256800000000008cb9983eecfa4 <|
  0x8000000000008f3a96c3fc9f8000000000008b447b165eb5800000000000000008327940

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `497` pass. -/
theorem node0497_first : firstCheck 497 node0497 = true := by
  cega

/-- The fields `13` to `24` of the node `497` pass. -/
theorem node0497_second : fieldsCheck 13 12 497 node0497 = true := by
  cega

/-- The stored value of the node `498`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0498 : ℕ :=
  consChunk 288 0x8000000000000079898fc3d07fffffffffffffe8243604c680000000000000ce6f0db7c4 <|
  consChunk 288 0x7fffffffffffffcb679b24e580000000000000397ca4e79d7fffffffffffffd4f96562e8 <|
  consChunk 288 0x7fffffffffffffcc84a81475800000000000001222668cef7fffffffffffffe4312e951b <|
  consChunk 288 0x7fffffffffffffee80b3b702800000000000002856fea68d7ffffffffffffffcaf66490e <|
  consChunk 288 0x7fffffffffffffe2b3602b168000000000000007245759227ffffffffffffff4bad1a93a <|
  consChunk 288 0x7fffffffffffffedd10c16d080000000000000191477352f7ffffffffffffffb63394f51 <|
  consChunk 288 0x7ffffffffffffff6c0656f3c7ffffffffffffff040ed438080000000000000076cba8c4d <|
  consChunk 288 0x7ffffffffffffff4ffccb1457ffffffffffffff070c05ff28000000000000017c58a2063 <|
  consChunk 288 0x800000000026f338c333431f80000000045bdcd026c504247ffffffffffffffea63507b2 <|
  consChunk 288 0x80000000005e1c271f92cbf18000000000288bd4431a8d4d80000000015590f1e01c7997 <|
  consChunk 288 0x80000000000878d8e2f1e08980000000001569bd09a78ea680000000004b604b7ca3d25b <|
  consChunk 288 0x80000000002b814779ced4d9800000000004591d5607c95480000000003ffdd94afe6a7f <|
  consChunk 288 0x800000000008db455a29c734800000000003eb527bce2f7a80000000000a8b5d39dfe82e <|
  consChunk 288 0x8000000000187d5289c8fcd1800000000006c95a3331e107800000000017e8cf13558c22 <|
  consChunk 288 0x80000000000b7695204ca3d580000000000304e0b826740680000000000768f9f8663019 <|
  consChunk 288 0x800000000006ce9e0f3a83e1800000000016df11f8b9602c800000000007c875b16c5a2d <|
  consChunk 288 0x80000000000000018148f7708000000000014f7df3635bc28000000000095886605f2c53 <|
  0x8000000000008f5d6c6c11ed8000000000008b5cafd0e5888000000000000000084605cf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `498` pass. -/
theorem node0498_first : firstCheck 498 node0498 = true := by
  cega

/-- The fields `13` to `24` of the node `498` pass. -/
theorem node0498_second : fieldsCheck 13 12 498 node0498 = true := by
  cega

/-- The stored value of the node `499`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0499 : ℕ :=
  consChunk 288 0x800000000000007b46b5cca77fffffffffffffe89f3903c280000000000000d0c8048f4a <|
  consChunk 288 0x7fffffffffffffcb7a51f508800000000000003acf17c3cc7fffffffffffffd5554e55e9 <|
  consChunk 288 0x7fffffffffffffcc4c3dfa9180000000000000129679cbc57fffffffffffffe2d9cdf989 <|
  consChunk 288 0x7fffffffffffffeeb06bf65780000000000000290c696d2f7ffffffffffffffb7731b2c7 <|
  consChunk 288 0x7fffffffffffffe1a337e7ec800000000000000743922ccc7ffffffffffffff5abf8f131 <|
  consChunk 288 0x7fffffffffffffee5b473e8d8000000000000018fbb4ad7f7ffffffffffffffb4330e0ae <|
  consChunk 288 0x7ffffffffffffff65e4177b37fffffffffffffef03b016eb800000000000000795280387 <|
  consChunk 288 0x7ffffffffffffff3f5353a607ffffffffffffff0c487c4ee80000000000000179d7dec08 <|
  consChunk 288 0x800000000025b9d3bbe3f6a580000000045af197685d44ab7ffffffffffffffddfcca993 <|
  consChunk 288 0x80000000005ff09410cd78db800000000026ef1d6eca74a0800000000157051131a6ed8f <|
  consChunk 288 0x800000000008aa33f70c4261800000000016b6977f50c6ce8000000000498a14d7e41cbe <|
  consChunk 288 0x80000000002be72b38cf0433800000000004b2c2a2154a0380000000003f008cdf97b3de <|
  consChunk 288 0x800000000008d5d96104845780000000000364f7be6fce8080000000000a345e0b150649 <|
  consChunk 288 0x800000000017ed586a9f0de9800000000006ea6be6a974d2800000000018da2caa093309 <|
  consChunk 288 0x80000000000c50832d69f0dd800000000002fa5e66034957800000000006dcc9548d2d3a <|
  consChunk 288 0x8000000000067b96474eeb798000000000162590120f7cf18000000000080096b63f851f <|
  consChunk 288 0x8000000000000001886cfbe38000000000016ea471beca62800000000009eeb018b8a1a6 <|
  0x8000000000008f8077a9135e8000000000008b750834753680000000000000000859b346

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `499` pass. -/
theorem node0499_first : firstCheck 499 node0499 = true := by
  cega

/-- The fields `13` to `24` of the node `499` pass. -/
theorem node0499_second : fieldsCheck 13 12 499 node0499 = true := by
  cega

/-- The stored value of the node `500`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0500 : ℕ :=
  consChunk 288 0x800000000000007d05d5c21b7fffffffffffffe91df031e880000000000000d32515178a <|
  consChunk 288 0x7fffffffffffffcb931081f3800000000000003c24a644507fffffffffffffd5b771a038 <|
  consChunk 288 0x7fffffffffffffcc1bd62dd780000000000000130a89b0d17fffffffffffffe17e87432f <|
  consChunk 288 0x7fffffffffffffeee6dbbd628000000000000029bcf13b957ffffffffffffffa3843ff8c <|
  consChunk 288 0x7fffffffffffffe095a98f2e800000000000000762ff1a817ffffffffffffff6a5064d0a <|
  consChunk 288 0x7fffffffffffffeeefdd7ff68000000000000018db3d0f157ffffffffffffffb27b5c5eb <|
  consChunk 288 0x7ffffffffffffff600bb5d567fffffffffffffedc55a62c78000000000000007bd74baac <|
  consChunk 288 0x7ffffffffffffff2e86e7e557ffffffffffffff12169e0cb800000000000001769a21051 <|
  consChunk 288 0x800000000024875e3cf80ef680000000045a0b2ab2b1304c7ffffffffffffffd183386a1 <|
  consChunk 288 0x800000000061c333d64c997180000000002559552697fe698000000001586c65c221daf9 <|
  consChunk 288 0x800000000008da7ba3b9cb398000000000180b90fe0de18c800000000047b2c63e3f69ac <|
  consChunk 288 0x80000000002c3ef24f1fa1698000000000051d161e2011dd80000000003df58c02e11c72 <|
  consChunk 288 0x800000000008d0282005ba82800000000002ec7a9227dbe2800000000009dbd609256a79 <|
  consChunk 288 0x80000000001757690da8a7758000000000070ac874cc0a1d800000000019c6218506e39d <|
  consChunk 288 0x80000000000d31d6c60fc510800000000002f0796d4f7843800000000006543726c5dd60 <|
  consChunk 288 0x8000000000062837c87e31f6800000000015629d0d891ad780000000000836b0fc641dba <|
  consChunk 288 0x80000000000000018fb3422b800000000001944882580a6a80000000000a8d354fdb6359 <|
  0x8000000000008fa3e439bc908000000000008b8dafeda8148000000000000000086d81d5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `500` pass. -/
theorem node0500_first : firstCheck 500 node0500 = true := by
  cega

/-- The fields `13` to `24` of the node `500` pass. -/
theorem node0500_second : fieldsCheck 13 12 500 node0500 = true := by
  cega

/-- The stored value of the node `501`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0501 : ℕ :=
  consChunk 288 0x800000000000007ec79a05587fffffffffffffe9a122e79280000000000000d585948844 <|
  consChunk 288 0x7fffffffffffffcbb2720073800000000000003d7cb4e8e27fffffffffffffd61f470ff2 <|
  consChunk 288 0x7fffffffffffffcbf342eae780000000000000137eaa54a47fffffffffffffe01f0abd9a <|
  consChunk 288 0x7fffffffffffffef2449dce8800000000000002a680c336c7ffffffffffffff8f3136e1d <|
  consChunk 288 0x7fffffffffffffdf8aeb01ce8000000000000007828ed79e7ffffffffffffff7a60edb8e <|
  consChunk 288 0x7fffffffffffffef8ea9b7c08000000000000018b30e7b197ffffffffffffffb10ea47f2 <|
  consChunk 288 0x7ffffffffffffff5a82a34067fffffffffffffec86937c258000000000000007e598539f <|
  consChunk 288 0x7ffffffffffffff1d9ece72f7ffffffffffffff1876666c2800000000000001729a68207 <|
  consChunk 288 0x8000000000235bf9b0e0a0a68000000004592b0e91e212fc7ffffffffffffffc4fd7a975 <|
  consChunk 288 0x800000000063942ac0363f40800000000023ca7cfdf58a92800000000159c5e19d749807 <|
  consChunk 288 0x80000000000909914f05c50b80000000001967f86aaa2a01800000000045db250e746c9d <|
  consChunk 288 0x80000000002c887e61e7704080000000000597e369d01d6e80000000003cdd21e4b9b47e <|
  consChunk 288 0x800000000008ca2e607622698000000000028230e01b6f088000000000098230fd7a42c0 <|
  consChunk 288 0x800000000016bc02038a0d9c8000000000072a6609f9c32080000000001aab9b40d3249d <|
  consChunk 288 0x80000000000e194aff7414cc800000000002e73164d829c0800000000005d0190726da1e <|
  consChunk 288 0x800000000005d52ed19991b3800000000014973df4faddc28000000000086a8a70c6f4c7 <|
  consChunk 288 0x8000000000000001971c6a44800000000001bff3d413510c80000000000b332311a67cba <|
  0x8000000000008fc7b43bd58d8000000000008ba6a90848378000000000000000088171ad

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `501` pass. -/
theorem node0501_first : firstCheck 501 node0501 = true := by
  cega

/-- The fields `13` to `24` of the node `501` pass. -/
theorem node0501_second : fieldsCheck 13 12 501 node0501 = true := by
  cega

/-- The stored value of the node `502`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0502 : ℕ :=
  consChunk 288 0x80000000000000808cbd2baa7fffffffffffffea29a88a2880000000000000d7e8c842ad <|
  consChunk 288 0x7fffffffffffffcbd91ed9c0800000000000003ed699bf0d7fffffffffffffd68c37b1fb <|
  consChunk 288 0x7fffffffffffffcbd24a7afb8000000000000013f2f3d7e47fffffffffffffdebafda958 <|
  consChunk 288 0x7fffffffffffffef690140ce800000000000002b0d2836737ffffffffffffff7a822a030 <|
  consChunk 288 0x7fffffffffffffde832d27e08000000000000007a2325da47ffffffffffffff8af2ba8ad <|
  consChunk 288 0x7ffffffffffffff0377d74538000000000000018832c62d67ffffffffffffffafeecdb40 <|
  consChunk 288 0x7ffffffffffffff554e6b20f7fffffffffffffeb480a060580000000000000080d8b1536 <|
  consChunk 288 0x7ffffffffffffff0ca2859cb7ffffffffffffff1f67a19648000000000000016dd3e12d2 <|
  consChunk 288 0x800000000022377a40472f0180000000045850e89b96e5ac7ffffffffffffffb8727be64 <|
  consChunk 288 0x800000000065632000fa630780000000002242e360d6696980000000015b11957ed00391 <|
  consChunk 288 0x80000000000937620c5ea6bb80000000001acb45e0f8a014800000000044038e8b2d1ba9 <|
  consChunk 288 0x80000000002cc38f0407009a80000000000622e4d852209f80000000003bb7f03a810997 <|
  consChunk 288 0x800000000008c3e9489eaefe80000000000226589eb6606c80000000000927cdfe17293a <|
  consChunk 288 0x8000000000161bb11773185480000000000749429591769080000000001b89a27a44bdf9 <|
  consChunk 288 0x80000000000f0588eaeb7e94800000000002de85e462d37e8000000000055147957c8f4d <|
  consChunk 288 0x8000000000058320804e3aca800000000013c47f3c325f9b8000000000089beade4b72a7 <|
  consChunk 288 0x80000000000000019ea91745800000000001f1267aa545e980000000000bdf76fe1d043a <|
  0x8000000000008febd4ad06918000000000008bbfe0701ffa800000000000000008958300

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `502` pass. -/
theorem node0502_first : firstCheck 502 node0502 = true := by
  cega

/-- The fields `13` to `24` of the node `502` pass. -/
theorem node0502_second : fieldsCheck 13 12 502 node0502 = true := by
  cega

/-- The stored value of the node `503`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0503 : ℕ :=
  consChunk 288 0x800000000000008255e0ae7e7fffffffffffffeab83d4ab980000000000000da4e0eab02 <|
  consChunk 288 0x7fffffffffffffcc07af07ce800000000000004031bcaacd7fffffffffffffd6fdc1e365 <|
  consChunk 288 0x7fffffffffffffcbb8be364d8000000000000014677983057fffffffffffffdd5213a307 <|
  consChunk 288 0x7fffffffffffffefb5473975800000000000002babba8b9b7ffffffffffffff657ecbe68 <|
  consChunk 288 0x7fffffffffffffdd7ea72dfb8000000000000007c1dc150a7ffffffffffffff9c06c7c89 <|
  consChunk 288 0x7ffffffffffffff0ea28910880000000000000184b985d427ffffffffffffffaf1dbd392 <|
  consChunk 288 0x7ffffffffffffff50747fa397fffffffffffffea0a6be008800000000000000835476293 <|
  consChunk 288 0x7fffffffffffffefb99f89c87ffffffffffffff26e9b6f71800000000000001684240f6f <|
  consChunk 288 0x800000000021197460e0953f8000000004577a97d6efa2d27ffffffffffffffabe9580f8 <|
  consChunk 288 0x8000000000672f3d4ec6df47800000000020c31810d3699380000000015c50a9a7804340 <|
  consChunk 288 0x80000000000963e6f643d34480000000001c351fc5e905448000000000422c021d35048f <|
  consChunk 288 0x80000000002cefc3a6ee5a1f800000000006bdbd61b5ba0a80000000003a86e8b0517920 <|
  consChunk 288 0x800000000008bd563cafed81800000000001d91cf7923f87800000000008cd00b0b70361 <|
  consChunk 288 0x800000000015771251aa6070800000000007676435ac4ab580000000001c5f5c4614a21b <|
  consChunk 288 0x80000000000ff52821b70c3c800000000002d676907bd1f9800000000004d89a68945271 <|
  consChunk 288 0x80000000000532aa90429fae800000000012eb745ba1e9be800000000008ca9bca572b6e <|
  consChunk 288 0x8000000000000001a659ef6d8000000000022759192a65c580000000000c91214ff43029 <|
  0x800000000000901017a0d0528000000000008bd92826f663800000000000000008a9b600

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `503` pass. -/
theorem node0503_first : firstCheck 503 node0503 = true := by
  cega

/-- The fields `13` to `24` of the node `503` pass. -/
theorem node0503_second : fieldsCheck 13 12 503 node0503 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
