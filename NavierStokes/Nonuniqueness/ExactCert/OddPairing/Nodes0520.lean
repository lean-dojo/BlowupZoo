/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0508
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4160` to `4167` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4160` to `4167`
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

* `node4160` to `node4167`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4160_first`, `_second` to `node4167_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4160`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4160 : ℕ :=
  consChunk 288 0x7ffffffffffffc9449987e217ffffffffffffc334f1445e980000000000003c01cbf2348 <|
  consChunk 288 0x7ffffffffffffe2e7408965f8000000000000237f864df6a80000000000002ba00dfd979 <|
  consChunk 288 0x8000000000000114d8967f6c7fffffffffffff8b2cab050e800000000000015f8bc488ca <|
  consChunk 288 0x7fffffffffffffb2365cf364800000000000008f26a463337fffffffffffff3375106dcc <|
  consChunk 288 0x800000000000005e621fc8d78000000000000049d41abd147fffffffffffff9862d4eed7 <|
  consChunk 288 0x800000000000001c4bc125867fffffffffffffa3e8e858787fffffffffffffea11943ee4 <|
  consChunk 288 0x80000000000000155d0492107fffffffffffffc6cbb55e488000000000000044fcc82d39 <|
  consChunk 288 0x80000000000000333fdb3ca0800000000000000d203586b08000000000000043057d49d5 <|
  consChunk 288 0x80000005353c2e72627cd06a8000000507466c4d121370c47ffffffffffffff77741596a <|
  consChunk 288 0x80000001e72f4fa9277fb22680000002cafca019aa27c850800000044a8be97f522caf25 <|
  consChunk 288 0x800000001691c9e995c5e93f80000000c8f99cd9cceb96638000000152733dcc5f1d52d8 <|
  consChunk 288 0x8000000025e2e738ebdf002b800000004adf91c62b016fbf8000000082817f55636776d0 <|
  consChunk 288 0x80000000074fb0f50deaf31c80000000149a30989232ff25800000000bdfac650ec4436f <|
  consChunk 288 0x800000000d9de1702927eac88000000000e000f0ac76a25a800000001059ec5031f01c05 <|
  consChunk 288 0x8000000005fc5b163257d74180000000075ebe23f386fa2b8000000002696ef31f0b523c <|
  consChunk 288 0x8000000000ba6314d2025b69800000000764f47833732923800000000113d59eaef5790a <|
  consChunk 288 0x800000000000000012c45da8800000000075e541568770ec800000000460edb66df8e711 <|
  0x8000000000059989241e4eff800000000005990bc02b11b18000000000000000017990be

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4160` pass. -/
theorem node4160_first : firstCheck 4160 node4160 = true := by
  cega

/-- The fields `13` to `24` of the node `4160` pass. -/
theorem node4160_second : fieldsCheck 13 12 4160 node4160 = true := by
  cega

/-- The stored value of the node `4161`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4161 : ℕ :=
  consChunk 288 0x7ffffffffffffc91d3d383567ffffffffffffc3004e0bb1e80000000000003c3a72fde5d <|
  consChunk 288 0x7ffffffffffffe2e639d5b3380000000000002389b41f39c80000000000002bb6a0ff7de <|
  consChunk 288 0x80000000000001144ad27c697fffffffffffff8b55464b2d800000000000015f364162c1 <|
  consChunk 288 0x7fffffffffffffb284e2e680800000000000008eb54100397fffffffffffff340ce9952c <|
  consChunk 288 0x800000000000005e482f6a68800000000000004a43e297f67fffffffffffff98ac4a023f <|
  consChunk 288 0x800000000000001c3629c3917fffffffffffffa3c71fb4e57fffffffffffffe9d03cabe3 <|
  consChunk 288 0x8000000000000015542da7387fffffffffffffc6b79f6716800000000000004517f34eea <|
  consChunk 288 0x80000000000000333c9cca31800000000000000d028740588000000000000043172f94f2 <|
  consChunk 288 0x800000053f201e380f90572c800000051152de536b183d9c7ffffffffffffff7995df959 <|
  consChunk 288 0x80000001e9654b109256490180000002cf0d485cf7192aa58000000451e57b513a7ddbaa <|
  consChunk 288 0x8000000016996f01c9ad594580000000c95a16baffa189ca80000001538f56fd5de5296e <|
  consChunk 288 0x8000000025d3d872d83e63a9800000004ace8aca09a723bb800000008290381656d7b48c <|
  consChunk 288 0x80000000076604fc9efbac948000000014900c70ca78feb9800000000bd7a717898e9de2 <|
  consChunk 288 0x800000000dab1201b32a64808000000000e48553b12471c38000000010589d1d760ed8d1 <|
  consChunk 288 0x8000000005fdab9c6279c79180000000076bd53a45eb1d588000000002668d2d5f9d8f41 <|
  consChunk 288 0x8000000000ba7633da187e2b80000000076a52655b42f41c800000000115c8d3524cdcbf <|
  consChunk 288 0x800000000000000012f1008a80000000007510fc45b2f4ff8000000004629c534af0d424 <|
  0x800000000005a10349cc09e1800000000005a085cbf5f8f98000000000000000017c4340

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4161` pass. -/
theorem node4161_first : firstCheck 4161 node4161 = true := by
  cega

/-- The fields `13` to `24` of the node `4161` pass. -/
theorem node4161_second : fieldsCheck 13 12 4161 node4161 = true := by
  cega

/-- The stored value of the node `4162`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4162 : ℕ :=
  consChunk 288 0x7ffffffffffffc8f85b270e17ffffffffffffc2ce4327bab80000000000003c70a10ae9c <|
  consChunk 288 0x7ffffffffffffe2e6c1b8428800000000000023920f47b0a80000000000002bcb174dcf2 <|
  consChunk 288 0x8000000000000113ae7525b37fffffffffffff8b84393214800000000000015ecd9781d8 <|
  consChunk 288 0x7fffffffffffffb2d61bb95f800000000000008e3e26c96f7fffffffffffff34ae932ff4 <|
  consChunk 288 0x800000000000005e2c1bacea800000000000004ab035a8697fffffffffffff98f87f84bb <|
  consChunk 288 0x800000000000001c21b03bb97fffffffffffffa3a8aeb4b27fffffffffffffe9919d779d <|
  consChunk 288 0x80000000000000154870390d7fffffffffffffc6a48fc8ed80000000000000452e8c5dc2 <|
  consChunk 288 0x800000000000003335e93010800000000000000ce2c3af35800000000000004325799d3c <|
  consChunk 288 0x8000000548f2382df02e0970800000051b50c6caa32695487ffffffffffffff7bca5f6f4 <|
  consChunk 288 0x80000001eb8ee945c7c12b3980000002d30ea7a7387d9bc980000004592c5f87dfee44b0 <|
  consChunk 288 0x8000000016a067a10408fd5480000000c9b493a5b08f6acc8000000154a1d77fff6ca50d <|
  consChunk 288 0x8000000025c43075c2515348800000004abbc007e6896b3f80000000829b3e2a1ab5fb81 <|
  consChunk 288 0x80000000077c43930b8e525c800000001485db919d81a796800000000bcf8440e09181c1 <|
  consChunk 288 0x800000000db827c5dc9208e28000000000e9041e895d97b18000000010575829d70657e0 <|
  consChunk 288 0x8000000005ff09f35904479a800000000778a217e44013b1800000000263c0bb2e0d8498 <|
  consChunk 288 0x8000000000ba62b4bbcf7ac880000000076f8cabed500d69800000000117937c138e067e <|
  consChunk 288 0x8000000000000000131d817f8000000000742132019e1fb4800000000464263c6e7a7a3f <|
  0x800000000005a872c501a866800000000005a7f5301fe40d8000000000000000017ef4fd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4162` pass. -/
theorem node4162_first : firstCheck 4162 node4162 = true := by
  cega

/-- The fields `13` to `24` of the node `4162` pass. -/
theorem node4162_second : fieldsCheck 13 12 4162 node4162 = true := by
  cega

/-- The stored value of the node `4163`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4163 : ℕ :=
  consChunk 288 0x7ffffffffffffc8d5f1d57757ffffffffffffc29ecfc6e1880000000000003ca45691107 <|
  consChunk 288 0x7ffffffffffffe2e8d472c4c800000000000023989abbc1780000000000002bdd7319aa1 <|
  consChunk 288 0x800000000000011303c8f52b7fffffffffffff8bb96a3dcd800000000000015e5209d970 <|
  consChunk 288 0x7fffffffffffffb329e2b6fa800000000000008dc19003697fffffffffffff3559c4eabc <|
  consChunk 288 0x800000000000005e0e0218b1800000000000004b190965bf7fffffffffffff9947489848 <|
  consChunk 288 0x800000000000001c0e617f1b7fffffffffffffa38d8d80477fffffffffffffe955c73ea2 <|
  consChunk 288 0x800000000000001539d204237fffffffffffffc692863cbf800000000000004540923208 <|
  consChunk 288 0x80000000000000332bbe5d4b800000000000000cc0f8e52580000000000000433056b6ab <|
  consChunk 288 0x8000000552b176555564bc2180000005253f323f122e1afc7ffffffffffffff7e108c205 <|
  consChunk 288 0x80000001edabbe8efb33d85180000002d70022fa5ef8864880000004605fb2a06b7092a8 <|
  consChunk 288 0x8000000016a6af30700a10f880000000ca08e9bda4236b488000000155aa7567aae29d64 <|
  consChunk 288 0x8000000025b3e99c6bfc9cc0800000004aa724dffb8918cf8000000082a278c4c36d7310 <|
  consChunk 288 0x8000000007926abe2b1b082980000000147b9b38e41b30aa800000000bc742296a8504e2 <|
  consChunk 288 0x800000000dc51fca85766ee18000000000ed7d00130c5c638000000010561af4cdd68135 <|
  consChunk 288 0x800000000600749b9dab02e9800000000785231531f6474380000000026109511a03ce6f <|
  consChunk 288 0x8000000000ba29bd07b42124800000000774a11bc166bbc680000000011936186a5443ef <|
  consChunk 288 0x80000000000000001349df46800000000073175250ab5fce8000000004658a8446111900 <|
  0x800000000005afd67ec55217800000000005af58d5ae4aeb80000000000000000181a5ed

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4163` pass. -/
theorem node4163_first : firstCheck 4163 node4163 = true := by
  cega

/-- The fields `13` to `24` of the node `4163` pass. -/
theorem node4163_second : fieldsCheck 13 12 4163 node4163 = true := by
  cega

/-- The stored value of the node `4164`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4164 : ℕ :=
  consChunk 288 0x7ffffffffffffc8b5fe3f1a17ffffffffffffc271f184fdf80000000000003cd59587469 <|
  consChunk 288 0x7ffffffffffffe2ec6d2caaf8000000000000239d5aa3fe580000000000002bedb7e94ae <|
  consChunk 288 0x80000000000001124b25bd6d7fffffffffffff8bf4bab996800000000000015dc3ea6143 <|
  consChunk 288 0x7fffffffffffffb3800e3aec800000000000008d3fbf33fb7fffffffffffff360e2b6aec <|
  consChunk 288 0x800000000000005dee0577d7800000000000004b7e5412ef7fffffffffffff999871fd55 <|
  consChunk 288 0x800000000000001bfc4d8eb27fffffffffffffa375b0c6c77fffffffffffffe91ccbf255 <|
  consChunk 288 0x80000000000000152857ede77fffffffffffffc6817f1b4880000000000000454e04e4ec <|
  consChunk 288 0x80000000000000331e1c9f37800000000000000c9d33ccb2800000000000004337c51adb <|
  consChunk 288 0x800000055c5cd51cf73aa8d4800000052f1d2f63592c0c257ffffffffffffff80676fe05 <|
  consChunk 288 0x80000001efbb610c16b03fd380000002dae1217018522ccd80000004677e938c2c3cb39e <|
  consChunk 288 0x8000000016ac4140d5b2eaec80000000ca56f068a5ab70c18000000156a8e86f8aa2e37e <|
  consChunk 288 0x8000000025a2fec20ebd92a7800000004a90ad7cb32a23fd8000000082a5d028e920ca15 <|
  consChunk 288 0x8000000007a87870772bf6b880000000147149004e4a4775800000000bbedf4bee764bf2 <|
  consChunk 288 0x800000000dd1f71ebe2061708000000000f1efb275b5efa1800000001054e33cc02249ef <|
  consChunk 288 0x800000000601ea31cda4f469800000000791567d83408f1380000000025e66cfa4691ed1 <|
  consChunk 288 0x8000000000b9cc88aad3e9388000000007798d80bbabfd2880000000011ab139368567f4 <|
  consChunk 288 0x8000000000000000137618a1800000000071f4dca9085d80800000000466c8356576a760 <|
  0x800000000005b72d85eb567b800000000005b6afcb74cba780000000000000000184560b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4164` pass. -/
theorem node4164_first : firstCheck 4164 node4164 = true := by
  cega

/-- The fields `13` to `24` of the node `4164` pass. -/
theorem node4164_second : fieldsCheck 13 12 4164 node4164 = true := by
  cega

/-- The stored value of the node `4165`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4165 : ℕ :=
  consChunk 288 0x7ffffffffffffc8987d3dcdd7ffffffffffffc247a5e0d0980000000000003d045ffbc34 <|
  consChunk 288 0x7ffffffffffffe2f186e72f5800000000000023a0534ec2c80000000000002bfbe96715e <|
  consChunk 288 0x800000000000011184e51caf7fffffffffffff8c360b3684800000000000015d238d3022 <|
  consChunk 288 0x7fffffffffffffb3d8745fc7800000000000008cb8f781397fffffffffffff36cb7217da <|
  consChunk 288 0x800000000000005dcc484f4d800000000000004be00bc6e77fffffffffffff99ebc86a34 <|
  consChunk 288 0x800000000000001beb8402517fffffffffffffa3610d87147fffffffffffffe8e6bd5c2a <|
  consChunk 288 0x8000000000000015140711cd7fffffffffffffc67177262a800000000000004556e4a2d7 <|
  consChunk 288 0x80000000000000330d049588800000000000000c77815be180000000000000433bc2ff9e <|
  consChunk 288 0x8000000565f382ab8bde99718000000538e9fa88e875d65f7ffffffffffffff82ce18b42 <|
  consChunk 288 0x80000001f1bd8065f3dc81ae80000002deb12b0b5868b46a800000046e884e133b32a43e <|
  consChunk 288 0x8000000016b11b0a1b055f5a80000000ca9e8cfa7b724a7180000001579cfca683c56002 <|
  consChunk 288 0x8000000025916e6a444512d3800000004a7854cdc97c39878000000082a5370416f5b0e5 <|
  consChunk 288 0x8000000007be6aa0452acb7f800000001466e48a81651c32800000000bb65b607a100495 <|
  consChunk 288 0x800000000ddeab97f79e121b8000000000f65bc2eb6df4e9800000001053b028787205be <|
  consChunk 288 0x80000000060369adf6f389e880000000079d3aab16eb978c80000000025bd93513709fb2 <|
  consChunk 288 0x8000000000b94c1b3198949580000000077e50067e31a28780000000011c0534073a521a <|
  consChunk 288 0x800000000000000013a22c56800000000070bb2a37e56ccd800000000467de8906936e53 <|
  0x800000000005be773117dc1e800000000005bdf96816eabf80000000000000000187054f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4165` pass. -/
theorem node4165_first : firstCheck 4165 node4165 = true := by
  cega

/-- The fields `13` to `24` of the node `4165` pass. -/
theorem node4165_second : fieldsCheck 13 12 4165 node4165 = true := by
  cega

/-- The stored value of the node `4166`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4166 : ℕ :=
  consChunk 288 0x7ffffffffffffc87d6cef9027ffffffffffffc21febb322080000000000003d30b6ab52b <|
  consChunk 288 0x7ffffffffffffe2f81d75bf7800000000000023a1881e0b680000000000002c080a2d7e8 <|
  consChunk 288 0x8000000000000110b156a0eb7fffffffffffff8c7d4024ff800000000000015c713b4d81 <|
  consChunk 288 0x7fffffffffffffb432efda38800000000000008c2d74ce017fffffffffffff37914d30e6 <|
  consChunk 288 0x800000000000005da8e72654800000000000004c3e258ff97fffffffffffff9a411f1f41 <|
  consChunk 288 0x800000000000001bdc105bc17fffffffffffffa34f9ce5ab7fffffffffffffe8b3ab75ea <|
  consChunk 288 0x8000000000000014fce5f9be7fffffffffffffc6626f73ce80000000000000455b30990c <|
  consChunk 288 0x8000000000000032f8752e6f800000000000000c4feff00b80000000000000433c4ba9c0 <|
  consChunk 288 0x800000056f7503ca755c54998000000542a51f91cfe1d71a7ffffffffffffff854386dbb <|
  consChunk 288 0x80000001f3b1f8285bb8300a80000002e27000aea6c9bc8c80000004757c7bded740171a <|
  consChunk 288 0x8000000016b53c8f8d9617f180000000cadfbc665358c586800000015886a0d3c7511ee2 <|
  consChunk 288 0x80000000257f3d0b0d244db2800000004a5e20f8b6aa10908000000082a0b181912191d2 <|
  consChunk 288 0x8000000007d43f5f13eec87e80000000145c70ac574b7c43800000000badb819465b387f <|
  consChunk 288 0x800000000deb3c6749557e9d8000000000fac06189c6ba7280000000105283137c7b10b6 <|
  consChunk 288 0x800000000604f28a804bc9738000000007a8ce224c19a9388000000002596082aa908452 <|
  consChunk 288 0x8000000000b8a90411e66517800000000782e7868f64582480000000011d31e7710a81ec <|
  consChunk 288 0x800000000000000013ce193180000000006f6b46e9f556cb800000000468cd13f81040cc <|
  0x800000000005c5b341855d0e800000000005c5356cce9bba80000000000000000189b3b1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4166` pass. -/
theorem node4166_first : firstCheck 4166 node4166 = true := by
  cega

/-- The fields `13` to `24` of the node `4166` pass. -/
theorem node4166_second : fieldsCheck 13 12 4166 node4166 = true := by
  cega

/-- The stored value of the node `4167`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4167 : ℕ :=
  consChunk 288 0x7ffffffffffffc864cdcfd467ffffffffffffc1fac454ac780000000000003d5a97e76b3 <|
  consChunk 288 0x7ffffffffffffe3002e43fcf800000000000023a0faae09f80000000000002c121ad3d0a <|
  consChunk 288 0x800000000000010fd0b639b57fffffffffffff8cca4585a1800000000000015bad28216f <|
  consChunk 288 0x7fffffffffffffb48f63efc2800000000000008b9d654ffe7fffffffffffff385f81f8b0 <|
  consChunk 288 0x800000000000005d83f3df31800000000000004c9894e3617fffffffffffff9a98554534 <|
  consChunk 288 0x800000000000001bcdf6f6987fffffffffffffa3415f36187fffffffffffffe883a2f44e <|
  consChunk 288 0x8000000000000014e2fdbb2d7fffffffffffffc654709e5280000000000000455ae63b49 <|
  consChunk 288 0x8000000000000032e06a1ebd800000000000000c269083088000000000000043395523ea <|
  consChunk 288 0x8000000578e1463a2979f986800000054c4e8ace2321bda97ffffffffffffff87c69d2c1 <|
  consChunk 288 0x80000001f598d8b4e5bdb5f780000002e61da7e4d5d02903800000047c5b14d3116d0850 <|
  consChunk 288 0x8000000016b8a9288c08c8d380000000cb1a97d2056e5c3c800000015965ed6473577d13 <|
  consChunk 288 0x80000000256c75fa4a3fb0c8800000004a4225467ddb0cc98000000082985885ac10bf9f <|
  consChunk 288 0x8000000007e9f4ebe045df80800000001451f3d34b947a63800000000ba4f96947c40cf6 <|
  consChunk 288 0x800000000df7aa5e4a231f6d8000000000ff1c448c31860d8000000010515fd22e2d041c <|
  consChunk 288 0x80000000060684cb2e4776df8000000007b40fa629b3959e800000000256fc9cd7ffa5e0 <|
  consChunk 288 0x8000000000b7e3435ee70f7e80000000078753afff2bda6680000000011e369e1b7b2742 <|
  consChunk 288 0x800000000000000013f9de0580000000006e05e1d437a05e80000000046993e01777bd46 <|
  0x800000000005cce201efd108800000000005cc642457713a8000000000000000018c612b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4167` pass. -/
theorem node4167_first : firstCheck 4167 node4167 = true := by
  cega

/-- The fields `13` to `24` of the node `4167` pass. -/
theorem node4167_second : fieldsCheck 13 12 4167 node4167 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
