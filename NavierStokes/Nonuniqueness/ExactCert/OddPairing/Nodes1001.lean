/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0989
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `8008` to `8015` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `8008` to `8015`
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

* `node8008` to `node8015`: the stored value of a node, `54` signed slots of
  width `96`.
* `node8008_first`, `_second` to `node8015_first`, `_second`: the two tests of a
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

/-- The stored value of the node `8008`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node8008 : ℕ :=
  consChunk 288 0x800000000000000149754e86800000000000000154a020487ffffffffffffffed183cbca <|
  consChunk 288 0x8000000000000001329d4fcc7ffffffffffffffecec9b5e37ffffffffffffffec6223b3f <|
  consChunk 288 0x7ffffffffffffffec8c4d75e800000000000000064302e1c7ffffffffffffffed3178dd7 <|
  consChunk 288 0x8000000000000000e2ea833f7ffffffffffffffeeed4ca4480000000000000013aac371a <|
  consChunk 288 0x7fffffffffffffff0d63858680000000000000016233904e80000000000000010b5ece54 <|
  consChunk 288 0x7ffffffffffffffe91840fe680000000000000000388a1d17ffffffffffffffed9a7f6ee <|
  consChunk 288 0x80000000000000016436ca098000000000000000fc3f51e78000000000000000bb8c4491 <|
  consChunk 288 0x7fffffffffffffff9a3fccbb800000000000000156f5c3d47fffffffffffffff9a76472f <|
  consChunk 288 0x80000000000f9a15f3ffbc8180000000000d386c012bc5b17ffffffffffffffec318d797 <|
  consChunk 288 0x80000000000af0c7cc399d3980000000000c4ba7f0c48f8c80000000000ebc93b2d01c2d <|
  consChunk 288 0x8000000000010c3eeacaa8d1800000000009411cf31b69f780000000000a5ef38f425a87 <|
  consChunk 288 0x800000000006a109afa0a87f800000000009036bbeb491ff80000000000956dd02a51120 <|
  consChunk 288 0x800000000009c45da145a4f5800000000006296820f466088000000000044f5813e8dac2 <|
  consChunk 288 0x8000000000003e3ce8a53805800000000006c7733b54752c8000000000050e400c825c2b <|
  consChunk 288 0x80000000000540a920f3d57d800000000002c2580bb07ec180000000000aaa374bf1359f <|
  consChunk 288 0x8000000000093aed72d8d211800000000001007eacd6f23d800000000009e8d3b06aa249 <|
  consChunk 288 0x800000000000000000c9a1d5800000000007e262877b347c800000000000efcf9980ef7d <|
  0x8000000000004231ad5b8a0d80000000000008b0cbca17f8800000000000000006aab6d6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `8008` pass. -/
theorem node8008_first : firstCheck 8008 node8008 = true := by
  cega

/-- The fields `13` to `24` of the node `8008` pass. -/
theorem node8008_second : fieldsCheck 13 12 8008 node8008 = true := by
  cega

/-- The stored value of the node `8009`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node8009 : ℕ :=
  consChunk 288 0x800000000000000140bc283f80000000000000014b0ae2e97ffffffffffffffed925ed6a <|
  consChunk 288 0x800000000000000128bd67667ffffffffffffffed8040dca7ffffffffffffffecf2ac301 <|
  consChunk 288 0x7ffffffffffffffed4c62839800000000000000060ef50ca7ffffffffffffffeddda2864 <|
  consChunk 288 0x8000000000000000d75193d07ffffffffffffffefabd515d80000000000000012d5c4525 <|
  consChunk 288 0x7fffffffffffffff1895a0958000000000000001473b1bdc8000000000000000ff2c722d <|
  consChunk 288 0x7ffffffffffffffea72b39e780000000000000000787423b7ffffffffffffffeec6fa4cd <|
  consChunk 288 0x80000000000000014d5c85b58000000000000000ef5ede018000000000000000adf909ac <|
  consChunk 288 0x7fffffffffffffff9f212058800000000000000141f1167b7fffffffffffffff9e3f841c <|
  consChunk 288 0x80000000000e3a03245b200880000000000bf6b7e726a6097ffffffffffffffed64f6994 <|
  consChunk 288 0x80000000000a3ad1fddb558180000000000b645ba3c1ed5a80000000000d8307ff38d715 <|
  consChunk 288 0x800000000000ff62c4d6286e800000000008cea92423b96c800000000009c877805b80f1 <|
  consChunk 288 0x80000000000665de9f4a721d800000000008ad0ce432c47c800000000008f2a9231682a2 <|
  consChunk 288 0x8000000000090e94e229b274800000000005f5c6ebc7e4c4800000000004263a0c731797 <|
  consChunk 288 0x80000000000030900daf5a9c800000000006727488b43c43800000000004e36ef1d204b8 <|
  consChunk 288 0x800000000005128cde33bffe800000000002936bc7395f4280000000000a3695de460a81 <|
  consChunk 288 0x800000000008d21b0d5dcd08800000000000f5ddcd21d9b28000000000096bc55309f02e <|
  consChunk 288 0x800000000000000000b97b4e8000000000078b5987986526800000000000e4e7f0281cea <|
  0x800000000000419a2259b72780000000000008886cbe3dcd80000000000000000680a922

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `8009` pass. -/
theorem node8009_first : firstCheck 8009 node8009 = true := by
  cega

/-- The fields `13` to `24` of the node `8009` pass. -/
theorem node8009_second : fieldsCheck 13 12 8009 node8009 = true := by
  cega

/-- The stored value of the node `8010`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node8010 : ℕ :=
  consChunk 288 0x800000000000000135b1fe3680000000000000013f2d78ae7ffffffffffffffee2f88ce5 <|
  consChunk 288 0x80000000000000011d08fa5d7ffffffffffffffee32de07a7ffffffffffffffeda46512c <|
  consChunk 288 0x7ffffffffffffffee241a34c80000000000000005d16c9d47ffffffffffffffeea3439d0 <|
  consChunk 288 0x8000000000000000cb307cc77fffffffffffffff07adac2180000000000000011ec7e4ca <|
  consChunk 288 0x7fffffffffffffff249241d980000000000000012d1a309b8000000000000000f212f7cc <|
  consChunk 288 0x7ffffffffffffffebd20215580000000000000000abbd4ee7ffffffffffffffeff33d370 <|
  consChunk 288 0x8000000000000001368ce18c8000000000000000e1e8415e8000000000000000a0b45803 <|
  consChunk 288 0x7fffffffffffffffa44d172580000000000000012cc739fc7fffffffffffffffa2871074 <|
  consChunk 288 0x80000000000d22d906209ecf80000000000afb114d7ea12e7ffffffffffffffee9b289b5 <|
  consChunk 288 0x800000000009a3cb151f7b8980000000000aa84bfa5c385680000000000c8928aee5cdb2 <|
  consChunk 288 0x800000000000f4269beceb0e80000000000868b8636a393c80000000000948272c284f34 <|
  consChunk 288 0x8000000000062a67ca8e360c8000000000085880eee426d3800000000008956db7774bf2 <|
  consChunk 288 0x8000000000085d46294d3acd800000000005c03353c6f1b6800000000003fb4159eeca96 <|
  consChunk 288 0x800000000000271dc374ffed80000000000619dc225f1123800000000004b717dfd86545 <|
  consChunk 288 0x800000000004e144deef02a68000000000026519c8d6e4b1800000000009bbf18a25777c <|
  consChunk 288 0x80000000000862ddfa47947f800000000000ec3dd9b42e67800000000008e97587b63cfc <|
  consChunk 288 0x800000000000000000a9f8678000000000072e6f68d96333800000000000da6011bc0dc3 <|
  0x80000000000040c453f9111180000000000008509d900b9480000000000000000660ebe9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `8010` pass. -/
theorem node8010_first : firstCheck 8010 node8010 = true := by
  cega

/-- The fields `13` to `24` of the node `8010` pass. -/
theorem node8010_second : fieldsCheck 13 12 8010 node8010 = true := by
  cega

/-- The stored value of the node `8011`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node8011 : ℕ :=
  consChunk 288 0x80000000000000012898b51f8000000000000001314968317ffffffffffffffeeebeaefb <|
  consChunk 288 0x80000000000000010fb7f1dc7ffffffffffffffef00d78fb7ffffffffffffffee73837ea <|
  consChunk 288 0x7ffffffffffffffef105e053800000000000000058b8c0087ffffffffffffffef7f2c7cb <|
  consChunk 288 0x8000000000000000bea0c14d7fffffffffffffff157fc7ec80000000000000010f1c9d91 <|
  consChunk 288 0x7fffffffffffffff313a4671800000000000000113d9fddf8000000000000000e43581ee <|
  consChunk 288 0x7ffffffffffffffed343d0a480000000000000000d34af4f7fffffffffffffff11e01b39 <|
  consChunk 288 0x80000000000000011fe028238000000000000000d3f78796800000000000000093c62423 <|
  consChunk 288 0x7fffffffffffffffa9b781bd80000000000000011793164c7fffffffffffffffa73d3cb2 <|
  consChunk 288 0x80000000000c3f7e88eff9a480000000000a31cd03b6088c7ffffffffffffffefd287ecb <|
  consChunk 288 0x80000000000920d3c9ff7e0a80000000000a09936e8f361480000000000bbbe63bf1366e <|
  consChunk 288 0x800000000000e9bf7f157b9f80000000000809091f470da5800000000008d529ec6dac22 <|
  consChunk 288 0x800000000005ec6c03537d91800000000008023a205c598f8000000000083a250c03c422 <|
  consChunk 288 0x800000000007b0c2389ec55980000000000587137fed7056800000000003cdc5077e31ec <|
  consChunk 288 0x80000000000020e5300aa26c800000000005be102ae511e780000000000487ee62e7622d <|
  consChunk 288 0x800000000004ac319703c9838000000000023778484982288000000000093a6af7296049 <|
  consChunk 288 0x800000000007edbf1caae5d2800000000000e305fdab24d9800000000008628a335a2434 <|
  consChunk 288 0x8000000000000000009b1a9a800000000006cc1da62a34a5800000000000cfec5d8edb60 <|
  0x8000000000003fa5bdb0fffb80000000000008075caa12558000000000000000064d3098

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `8011` pass. -/
theorem node8011_first : firstCheck 8011 node8011 = true := by
  cega

/-- The fields `13` to `24` of the node `8011` pass. -/
theorem node8011_second : fieldsCheck 13 12 8011 node8011 = true := by
  cega

/-- The stored value of the node `8012`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node8012 : ℕ :=
  consChunk 288 0x800000000000000119b2f702800000000000000121a1008c7ffffffffffffffefc3aa267 <|
  consChunk 288 0x80000000000000010102fa047ffffffffffffffefe6869067ffffffffffffffef5c30f93 <|
  consChunk 288 0x7fffffffffffffff00e0a5b1800000000000000053e7a3667fffffffffffffff06e215b6 <|
  consChunk 288 0x8000000000000000b1bc61317fffffffffffffff240cd3688000000000000000fe88c961 <|
  consChunk 288 0x7fffffffffffffff3e6dda278000000000000000fb839d748000000000000000d5b7f07e <|
  consChunk 288 0x7ffffffffffffffee976c31880000000000000000f009ce57fffffffffffffff245fc9b5 <|
  consChunk 288 0x8000000000000001096ef83d8000000000000000c5a95576800000000000000087366380 <|
  consChunk 288 0x7fffffffffffffffaf53fd088000000000000001026ff9287fffffffffffffffac51fa20 <|
  consChunk 288 0x80000000000b7cc034f0159480000000000988e9a79027db7fffffffffffffff109733e6 <|
  consChunk 288 0x800000000008a8653b4140ad8000000000097bd7e79998cb80000000000b0a125712dee8 <|
  consChunk 288 0x800000000000df807f8875b6800000000007aa4b46b5127b80000000000867dba46eb679 <|
  consChunk 288 0x800000000005aa1988da9cff800000000007a74d559b799a800000000007dc9b831a6339 <|
  consChunk 288 0x800000000007095a09f7450480000000000549197ab391af8000000000039d473575a383 <|
  consChunk 288 0x8000000000001cee9b43c9178000000000055f89850f282680000000000454dba656ebe3 <|
  consChunk 288 0x80000000000472d1fe7810248000000000020a9e2efa3e45800000000008b24d67dee6e8 <|
  consChunk 288 0x80000000000773601b6298e8800000000000d9a3b98cab55800000000007d7be92c3819f <|
  consChunk 288 0x8000000000000000008ce35380000000000664f332355fb4800000000000c5442f68a2e8 <|
  0x8000000000003e3da66ec0ec80000000000007ad718a692c80000000000000000645a402

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `8012` pass. -/
theorem node8012_first : firstCheck 8012 node8012 = true := by
  cega

/-- The fields `13` to `24` of the node `8012` pass. -/
theorem node8012_second : fieldsCheck 13 12 8012 node8012 = true := by
  cega

/-- The stored value of the node `8013`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node8013 : ℕ :=
  consChunk 288 0x8000000000000001094595e680000000000000011078d02f7fffffffffffffff0b2c90ef <|
  consChunk 288 0x8000000000000000f12467247fffffffffffffff0e0284937fffffffffffffff05a78bca <|
  consChunk 288 0x7fffffffffffffff119e467d80000000000000004eb66df57fffffffffffffff16cce88f <|
  consChunk 288 0x8000000000000000a49e12007fffffffffffffff332cdd6c8000000000000000ed3c175c <|
  consChunk 288 0x7fffffffffffffff4c0c38178000000000000000e41ffa258000000000000000c6bf2b41 <|
  consChunk 288 0x7ffffffffffffffeff98ca718000000000000000102f115f7fffffffffffffff369dddd7 <|
  consChunk 288 0x8000000000000000f3523b208000000000000000b71b0acd80000000000000007b0cee20 <|
  consChunk 288 0x7fffffffffffffffb515dbc98000000000000000ed798ac57fffffffffffffffb1b4b9cd <|
  consChunk 288 0x80000000000aca8f907ad979800000000008f13f8a61e3527fffffffffffffff23e446c6 <|
  consChunk 288 0x80000000000832da29dd5fdb800000000008f503e8540dfe80000000000a656eeb6b18a6 <|
  consChunk 288 0x800000000000d4e4c88ee7a880000000000748705aef3f35800000000007fa3a20393f04 <|
  consChunk 288 0x800000000005623269eb1db080000000000745addfd8d51380000000000779b6c10160ac <|
  consChunk 288 0x800000000006675fc1c28290800000000005056c03e73f2180000000000369874bb1519a <|
  consChunk 288 0x8000000000001a605f3a3ee6800000000004fed76e0055218000000000041d243c3d4b99 <|
  consChunk 288 0x80000000000434e134eab32d800000000001dea4ff4614978000000000082423dd8ce254 <|
  consChunk 288 0x800000000006f4838f00f225800000000000cf9d392fc93080000000000749e864bf81af <|
  consChunk 288 0x8000000000000000007f53f7800000000005f99b17080de7800000000000ba2c11c0fba0 <|
  0x8000000000003c9619578ae1800000000000074672bb925a80000000000000000648ba6f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `8013` pass. -/
theorem node8013_first : firstCheck 8013 node8013 = true := by
  cega

/-- The fields `13` to `24` of the node `8013` pass. -/
theorem node8013_second : fieldsCheck 13 12 8013 node8013 = true := by
  cega

/-- The stored value of the node `8014`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node8014 : ℕ :=
  consChunk 288 0x8000000000000000f79817de8000000000000000fe183ea17fffffffffffffff1b51e299 <|
  consChunk 288 0x8000000000000000e0587ac67fffffffffffffff1e9d89cc7fffffffffffffff16a40db6 <|
  consChunk 288 0x7fffffffffffffff2309815e80000000000000004938b36d7fffffffffffffff277c5668 <|
  consChunk 288 0x8000000000000000976140187fffffffffffffff42b6cd358000000000000000db679e80 <|
  consChunk 288 0x7fffffffffffffff59f3acda8000000000000000cdb7b8508000000000000000b771205d <|
  consChunk 288 0x7fffffffffffffff158923ae800000000000000010d033687fffffffffffffff48851e22 <|
  consChunk 288 0x8000000000000000dda304c58000000000000000a86ab6c280000000000000006f516394 <|
  consChunk 288 0x7fffffffffffffffbaf020e18000000000000000d8cbab657fffffffffffffffb75467e2 <|
  consChunk 288 0x80000000000a1bffdf0fda648000000000085e89ee270f847fffffffffffffff36f5293d <|
  consChunk 288 0x800000000007ba41461de4978000000000086d1f1a56ba8d800000000009c294804eb11f <|
  consChunk 288 0x800000000000c98b0bd312f3800000000006e0856b58bf0880000000000787b6634c308a <|
  consChunk 288 0x800000000005140589405d70800000000006dc1a9cf6c9028000000000070f574850a5f9 <|
  consChunk 288 0x800000000005cb26d3381bf9800000000004bba83f66eba3800000000003327f81ec93a6 <|
  consChunk 288 0x8000000000001888466de96d8000000000049c9d8ad3a44f800000000003e06f95e3ca75 <|
  consChunk 288 0x800000000003f2632185cd57800000000001b3a9b2b4c55480000000000790bcddbf04c9 <|
  consChunk 288 0x800000000006720f63340482800000000000c49bf9fdbf16800000000006b9f7f13ad13d <|
  consChunk 288 0x800000000000000000726dde8000000000058aded391ec22800000000000ae7c56f8f256 <|
  0x8000000000003c17f7b6f2f880000000000007279ca8d33e8000000000000000060ccdd6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `8014` pass. -/
theorem node8014_first : firstCheck 8014 node8014 = true := by
  cega

/-- The fields `13` to `24` of the node `8014` pass. -/
theorem node8014_second : fieldsCheck 13 12 8014 node8014 = true := by
  cega

/-- The stored value of the node `8015`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node8015 : ℕ :=
  consChunk 288 0x8000000000000000e4f44d3b8000000000000000eac9275e7fffffffffffffff2c659553 <|
  consChunk 288 0x8000000000000000cedcf7117fffffffffffffff2ff98a677fffffffffffffff28750c7e <|
  consChunk 288 0x7fffffffffffffff34ebeb29800000000000000043827b1e7fffffffffffffff38b82ef2 <|
  consChunk 288 0x80000000000000008a21d45c7fffffffffffffff5280ba058000000000000000c93d77a1 <|
  consChunk 288 0x7fffffffffffffff6801de808000000000000000b85324188000000000000000a7f47245 <|
  consChunk 288 0x7fffffffffffffff2b26bbf4800000000000000010f4bb9e7fffffffffffffff5a00477f <|
  consChunk 288 0x8000000000000000c87a5fa1800000000000000099b6dba08000000000000000640b172d <|
  consChunk 288 0x7fffffffffffffffc0d58e5b8000000000000000c4823b1f7fffffffffffffffbd1f87c2 <|
  consChunk 288 0x80000000000967420e9fed82800000000007c76dbd49bf387fffffffffffffff49af5471 <|
  consChunk 288 0x8000000000073a31fa6435ed800000000007de2a2b2be5e980000000000918dad5143045 <|
  consChunk 288 0x800000000000bd3062bea7c0800000000006708a372ff50f8000000000070d062449cb0f <|
  consChunk 288 0x800000000004bf5e26ec68138000000000066a016ab3a3bd8000000000069c334bf67304 <|
  consChunk 288 0x8000000000053503fdd7020e8000000000046bd875dbf838800000000002f85dbfe69e51 <|
  consChunk 288 0x80000000000016e043f950c0800000000004398f9088f5828000000000039ec4e5064676 <|
  consChunk 288 0x800000000003aba74c2d99ae80000000000189cd5cb62628800000000006f925be026b37 <|
  consChunk 288 0x800000000005ed0abc8cfc4a800000000000b87286269eff80000000000628f4b46c2134 <|
  consChunk 288 0x80000000000000000066325680000000000519a50c20c273800000000000a2250c3aa844 <|
  0x8000000000003bcc89817a00800000000000071481f81c2c800000000000000005c55707

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `8015` pass. -/
theorem node8015_first : firstCheck 8015 node8015 = true := by
  cega

/-- The fields `13` to `24` of the node `8015` pass. -/
theorem node8015_second : fieldsCheck 13 12 8015 node8015 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
