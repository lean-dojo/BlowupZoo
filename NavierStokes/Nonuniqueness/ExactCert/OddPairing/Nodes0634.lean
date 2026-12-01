/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0622
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5072` to `5079` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5072` to `5079`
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

* `node5072` to `node5079`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5072_first`, `_second` to `node5079_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5072`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5072 : ℕ :=
  consChunk 288 0x800000000000059d5822c0b88000000000001702c2710b567fffffffffffe7c3fb7a2774 <|
  consChunk 288 0x80000000000002d4d092bc017ffffffffffffa1f9df945677ffffffffffffa1ed31a5da0 <|
  consChunk 288 0x7ffffffffffffe67656ebafb800000000000013b9334c5537ffffffffffffc37d26487d0 <|
  consChunk 288 0x80000000000000d5fe71e7227fffffffffffff7b9126c032800000000000029c83762c0c <|
  consChunk 288 0x7fffffffffffffcb27ec90777fffffffffffff351a09321e80000000000001b1ab59eee3 <|
  consChunk 288 0x7fffffffffffff488beebafe800000000000011f1eed989b800000000000002205740bd4 <|
  consChunk 288 0x7ffffffffffffff64080b85c80000000000000191b9a78907fffffffffffff72c5dd5aec <|
  consChunk 288 0x7fffffffffffffd14ac290e97ffffffffffffff989b064097fffffffffffff24f7373a90 <|
  consChunk 288 0x80000000003d9b9fe246a29b8000000005acb358359c9feb8000000000000023ca02e7f7 <|
  consChunk 288 0x8000000000142cae252a030e8000000000060d33add2a7fa80000000002c01450f6a91f7 <|
  consChunk 288 0x8000000000052a002e4b065f8000000000104bc2354cf6df8000000000034a8d08e22f2f <|
  consChunk 288 0x8000000000026e83ac6439c6800000000007362a541a7b09800000000001509957315506 <|
  consChunk 288 0x80000000000044db961468918000000000070ed34a0e095c8000000000020e39026eacf4 <|
  consChunk 288 0x80000000000110c633d447a3800000000000b9d8540d86628000000000031fe150fe0e31 <|
  consChunk 288 0x800000000001f20f7c5197a680000000000034d073a25c6c80000000000336715891bdd7 <|
  consChunk 288 0x800000000000e53c528e46268000000000014d260e95234d800000000000551df302cd79 <|
  consChunk 288 0x80000000000002936c8cea508000000000017d26e3d7fa5e800000000000860b4a84aa24 <|
  0x8000000000010e4adc75fbe88000000000013cdcebb2b9ab800000000000000116035926

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5072` pass. -/
theorem node5072_first : firstCheck 5072 node5072 = true := by
  cega

/-- The fields `13` to `24` of the node `5072` pass. -/
theorem node5072_second : fieldsCheck 13 12 5072 node5072 = true := by
  cega

/-- The stored value of the node `5073`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5073 : ℕ :=
  consChunk 288 0x800000000000056dfd826598800000000000163db1cebaf57fffffffffffe87fddc1c575 <|
  consChunk 288 0x80000000000002bc48251e647ffffffffffffa51177589327ffffffffffffa5114f50271 <|
  consChunk 288 0x7ffffffffffffe75962fc65a8000000000000130c1455bf67ffffffffffffc57416e4b84 <|
  consChunk 288 0x80000000000000d03715459e7fffffffffffff81b29caeb980000000000002876143169a <|
  consChunk 288 0x7fffffffffffffcec6fa90607fffffffffffff3b7ab9790a80000000000001a43fb1cb1c <|
  consChunk 288 0x7fffffffffffff4ddcbf2f268000000000000116e2f619dd800000000000002037040610 <|
  consChunk 288 0x7ffffffffffffff7ac785d16800000000000001682e35ba37fffffffffffff77317297b2 <|
  consChunk 288 0x7fffffffffffffd42e327fea7ffffffffffffff961dfb6937fffffffffffff2ad1326279 <|
  consChunk 288 0x80000000003d63cc3fffe8ea8000000005a576c06c0457b680000000000000233bd39d11 <|
  consChunk 288 0x8000000000135904cd0d5dc1800000000005ee2357a8509380000000002a2f2168011bf5 <|
  consChunk 288 0x800000000004fdaad73697a880000000000faa98ebbcfab48000000000032e673d1f9433 <|
  consChunk 288 0x8000000000025dc42c1d491d800000000006f4711c78d870800000000001457c4f462b90 <|
  consChunk 288 0x8000000000004355ee02a9fd800000000006cc4d356a0c71800000000001fa05ae95c618 <|
  consChunk 288 0x8000000000010d2c1a7a3da2800000000000afbf4fbe63538000000000030d5a45fd48b1 <|
  consChunk 288 0x800000000001ea9c22dc2371800000000000338953d8e17880000000000319a5fd8d3034 <|
  consChunk 288 0x800000000000d8b1f9001435800000000001488836be14fe800000000000517b958af1e8 <|
  consChunk 288 0x800000000000027dcddf678c8000000000016eae66f19be780000000000085cd06d92bef <|
  0x8000000000011043774955de8000000000013954fd2e4d5b800000000000000110ac5679

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5073` pass. -/
theorem node5073_first : firstCheck 5073 node5073 = true := by
  cega

/-- The fields `13` to `24` of the node `5073` pass. -/
theorem node5073_second : fieldsCheck 13 12 5073 node5073 = true := by
  cega

/-- The stored value of the node `5074`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5074 : ℕ :=
  consChunk 288 0x800000000000054071b982bf800000000000158045c2da947fffffffffffe934eceb018c <|
  consChunk 288 0x80000000000002a4b7e709a47ffffffffffffa80adbe18457ffffffffffffa81626154b3 <|
  consChunk 288 0x7ffffffffffffe8334405e3f800000000000012662d711877ffffffffffffc75835796b9 <|
  consChunk 288 0x80000000000000caa1614a2a7fffffffffffff87876be55a800000000000027304f39f9d <|
  consChunk 288 0x7fffffffffffffd22ee0846c7fffffffffffff419eedb97f80000000000001974b2d1f9b <|
  consChunk 288 0x7fffffffffffff53056fde14800000000000010eeda6f0d6800000000000001e7c96b3f2 <|
  consChunk 288 0x7ffffffffffffff9026b0d27800000000000001416b1f11a7fffffffffffff7b748ad010 <|
  consChunk 288 0x7fffffffffffffd6e7ce8d2f7ffffffffffffff93b71badf7fffffffffffff307f7eb6fd <|
  consChunk 288 0x80000000003d2bca3c393fe880000000059e2f14d76f501e8000000000000022ab930896 <|
  consChunk 288 0x8000000000128f791584685a800000000005d0d8e8722e9a800000000028734c97fcc6af <|
  consChunk 288 0x800000000004d33598d1639a80000000000f10affab653c680000000000313e30355e0e1 <|
  consChunk 288 0x8000000000024d77f9146320800000000006b53a71d7a80a8000000000013afb960b8d8d <|
  consChunk 288 0x80000000000041d76d400daf8000000000068c804ad9c463800000000001e6b4b4fd83af <|
  consChunk 288 0x800000000001097d69ee5a8b800000000000a63d97c5f663800000000002fb2cd217f8cd <|
  consChunk 288 0x800000000001e310c2ce49f6800000000000324b2efeef5a800000000002fde375242012 <|
  consChunk 288 0x800000000000ccd87589ef4a80000000000143d163da38c48000000000004e1d11e883da <|
  consChunk 288 0x800000000000026902d5c34480000000000160c9128f094c800000000000856b2c0105c5 <|
  0x8000000000011237377e194680000000000135dfc7138f0d80000000000000010b77ce6d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5074` pass. -/
theorem node5074_first : firstCheck 5074 node5074 = true := by
  cega

/-- The fields `13` to `24` of the node `5074` pass. -/
theorem node5074_second : fieldsCheck 13 12 5074 node5074 = true := by
  cega

/-- The stored value of the node `5075`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5075 : ℕ :=
  consChunk 288 0x80000000000005149ee8f3e480000000000014ca270aaef07fffffffffffe9e37491cbe9 <|
  consChunk 288 0x800000000000028e135a01d17ffffffffffffaae774dd27f7ffffffffffffaafd2e04c32 <|
  consChunk 288 0x7ffffffffffffe90478bd08e800000000000011c71f1f08a7ffffffffffffc92a6286990 <|
  consChunk 288 0x80000000000000c53a8d2a8a7fffffffffffff8d145711c1800000000000025f653f8808 <|
  consChunk 288 0x7fffffffffffffd5635712fb7fffffffffffff478936d6ab800000000000018ac880ab39 <|
  consChunk 288 0x7fffffffffffff5807ad562880000000000001073bc991f6800000000000001cd5c56016 <|
  consChunk 288 0x7ffffffffffffffa432581e98000000000000011d40aec827fffffffffffff7f90c3a6e6 <|
  consChunk 288 0x7fffffffffffffd979e6aa087ffffffffffffff916360b517fffffffffffff3603d76f77 <|
  consChunk 288 0x80000000003cf3457e6f60f5800000000596dd1b4d5a290a800000000000002219ce0586 <|
  consChunk 288 0x800000000011cfa26d8e54c4800000000005b51a6f36f4ae800000000026ccc42c325343 <|
  consChunk 288 0x800000000004aa7fd2ba750b80000000000e7dc8749324d5800000000002fad0ef0e4917 <|
  consChunk 288 0x8000000000023d8f6ff9897880000000000678822fbc035280000000000131022f6abac2 <|
  consChunk 288 0x800000000000405fb8061b648000000000064f57cd076507800000000001d43b3d87a179 <|
  consChunk 288 0x80000000000105bf819e207b8000000000009d48b9fb50b7800000000002e94eeb74ca68 <|
  consChunk 288 0x800000000001db6cde94bc88800000000000311589e3e1a6800000000002e323cd8ab990 <|
  consChunk 288 0x800000000000c1a59575a6678000000000013f06b0011fde8000000000004afd487ce505 <|
  consChunk 288 0x800000000000025502280c23800000000001536f28b5401080000000000084e779f9efef <|
  0x80000000000114263a95b9f4800000000001327cb6f9d5f680000000000000010664ac93

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5075` pass. -/
theorem node5075_first : firstCheck 5075 node5075 = true := by
  cega

/-- The fields `13` to `24` of the node `5075` pass. -/
theorem node5075_second : fieldsCheck 13 12 5075 node5075 = true := by
  cega

/-- The stored value of the node `5076`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5076 : ℕ :=
  consChunk 288 0x80000000000004ea70a94853800000000000141b02afbe027fffffffffffea8bbc3fbafd <|
  consChunk 288 0x80000000000002784ee7b9407ffffffffffffada893d99917ffffffffffffadc7c933496 <|
  consChunk 288 0x7ffffffffffffe9cd74d9a908000000000000112e90077f17ffffffffffffcaeb708179e <|
  consChunk 288 0x80000000000000c0001db1707fffffffffffff925dae3dd2800000000000024c7977e2da <|
  consChunk 288 0x7fffffffffffffd867c3bbd77fffffffffffff4d3c077c50800000000000017eb2b91732 <|
  consChunk 288 0x7fffffffffffff5ce4f9341180000000000000ffca6459e4800000000000001b4213b5a4 <|
  consChunk 288 0x7ffffffffffffffb6f7d90ed800000000000000fb82adfd77fffffffffffff8387a85fcc <|
  consChunk 288 0x7fffffffffffffdbe6ab06957ffffffffffffff8f20f01bb7fffffffffffff3b5fd4008b <|
  consChunk 288 0x80000000003cba059d4b0c7180000000058f817672cabe5580000000000000218702df35 <|
  consChunk 288 0x8000000000111923e9e0741b8000000000059ab8ad55d6b78000000000253aa3376d23bc <|
  consChunk 288 0x800000000004836ba108969480000000000df1a8e4a970ca800000000002e30829d9cf34 <|
  consChunk 288 0x8000000000022dfbedee7cff8000000000063e44c79cf0f7800000000001277dcbc41341 <|
  consChunk 288 0x8000000000003eee7cde3c3280000000000614c05ef34d07800000000001c28ff044076f <|
  consChunk 288 0x80000000000101f7a014c46480000000000094d73f9b1f49800000000002d7b74ab90d45 <|
  consChunk 288 0x800000000001d3b00be9fa1f8000000000002fe7f3cef188800000000002c9615cb13d3f <|
  consChunk 288 0x800000000000b70fd4e3eff78000000000013a2cf53c1d7f8000000000004817a0afebcd <|
  consChunk 288 0x8000000000000241c303916f80000000000146996866a5cb800000000000844394ce6efc <|
  0x800000000001161080652eb88000000000012f2b489c4a2b80000000000000010171e6cb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5076` pass. -/
theorem node5076_first : firstCheck 5076 node5076 = true := by
  cega

/-- The fields `13` to `24` of the node `5076` pass. -/
theorem node5076_second : fieldsCheck 13 12 5076 node5076 = true := by
  cega

/-- The stored value of the node `5077`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5077 : ℕ :=
  consChunk 288 0x80000000000004c1d453054680000000000013728a2b13a57fffffffffffeb2e074700e5 <|
  consChunk 288 0x80000000000002636017e5817ffffffffffffb04f70a4f347ffffffffffffb077402220d <|
  consChunk 288 0x7ffffffffffffea8e9e30b518000000000000109c2e17b687ffffffffffffcc9c20b1cbd <|
  consChunk 288 0x80000000000000baeff87f9f7fffffffffffff97672b2ab3800000000000023a39b09167 <|
  consChunk 288 0x7fffffffffffffdb3f1ee14c7fffffffffffff52b9b6e51880000000000001730557c275 <|
  consChunk 288 0x7fffffffffffff619e97df7480000000000000f896c8078e8000000000000019c0e3b99c <|
  consChunk 288 0x7ffffffffffffffc885dbac9800000000000000dc0974edd7fffffffffffff875ab452a9 <|
  consChunk 288 0x7fffffffffffffde3029cc2e7ffffffffffffff8cefb8bd97fffffffffffff4094de00c6 <|
  consChunk 288 0x80000000003c7fe7766e51d38000000005881cd855d9030c8000000000000020f3993d63 <|
  consChunk 288 0x8000000000106b9b8608e32e800000000005819036c80516800000000023bc02fc4912d3 <|
  consChunk 288 0x8000000000045ddf0d9d862680000000000d6c1184d9e4de800000000002cc68efa610c8 <|
  consChunk 288 0x8000000000021eb2f9b23f618000000000060678ac265a1f8000000000011e60bdbb4c99 <|
  consChunk 288 0x8000000000003d8379f004d8800000000005dca4309f4357800000000001b1aa02500f1e <|
  consChunk 288 0x800000000000fe2a0f52ed5b8000000000008ce09bde2bdf800000000002c65f8aeb3590 <|
  consChunk 288 0x800000000001cbdafb682e2b8000000000002ec20afe0e63800000000002b095655c2cf2 <|
  consChunk 288 0x800000000000ad0e3c14763980000000000135484a3fc6538000000000004567d8bcc602 <|
  consChunk 288 0x800000000000022f3d048cca8000000000013a412b19f81d800000000000838128ee2bb2 <|
  0x80000000000117f613ab06248000000000012beaf198c78c8000000000000000fc9e7cd4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5077` pass. -/
theorem node5077_first : firstCheck 5077 node5077 = true := by
  cega

/-- The fields `13` to `24` of the node `5077` pass. -/
theorem node5077_second : fieldsCheck 13 12 5077 node5077 = true := by
  cega

/-- The stored value of the node `5078`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5078 : ℕ :=
  consChunk 288 0x800000000000049ab9123b3a80000000000012d073671d217fffffffffffebca94d50405 <|
  consChunk 288 0x800000000000024f3da2fba77ffffffffffffb2dd282d7fd7ffffffffffffb30cc057704 <|
  consChunk 288 0x7ffffffffffffeb484bccead8000000000000100faef5acb7ffffffffffffce3d21f07c2 <|
  consChunk 288 0x80000000000000b608689b497fffffffffffff9c33e4cd6080000000000002289ed2a7ce <|
  consChunk 288 0x7fffffffffffffddebe959a57fffffffffffff580483378c8000000000000167bc5ff9b3 <|
  consChunk 288 0x7fffffffffffff663589a59580000000000000f19e93b9ce8000000000000018517237dc <|
  consChunk 288 0x7ffffffffffffffd8ec980fe800000000000000beb26fcff7fffffffffffff8b0b5502fd <|
  consChunk 288 0x7fffffffffffffe0584e11e67ffffffffffffff8ad1a38497fffffffffffff45a42e4705 <|
  consChunk 288 0x80000000003c44d44b867505800000000580b028588476a380000000000000205fdd6b3b <|
  consChunk 288 0x80000000000fc696da10a4f18000000000056988705962668000000000224fe55f237218 <|
  consChunk 288 0x80000000000439c4a90c844380000000000cecb477ebd0f8800000000002b6dd40223142 <|
  consChunk 288 0x8000000000020fb044ce0e05800000000005d109ece76fac80000000000115a2e266304e <|
  consChunk 288 0x8000000000003c1e81a7b9ad800000000005a6e87f52001b800000000001a1806721e854 <|
  consChunk 288 0x800000000000fa598c96b813800000000000855d12dfe86b800000000002b54581f28268 <|
  consChunk 288 0x800000000001c3f0255411168000000000002da37fad6d8b80000000000298b735e13570 <|
  consChunk 288 0x800000000000a3984a0aa5a2800000000001305ba79fc4c580000000000042e9ddbf543e <|
  consChunk 288 0x800000000000021d683026c98000000000012e60773557a780000000000082a20579b5dc <|
  0x80000000000119d6ebc1ace480000000000128bb2dfe1c3f8000000000000000f7e977df

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5078` pass. -/
theorem node5078_first : firstCheck 5078 node5078 = true := by
  cega

/-- The fields `13` to `24` of the node `5078` pass. -/
theorem node5078_second : fieldsCheck 13 12 5078 node5078 = true := by
  cega

/-- The stored value of the node `5079`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5079 : ℕ :=
  consChunk 288 0x80000000000004750fc1753c80000000000012347896fd787fffffffffffec61a03e6ec1 <|
  consChunk 288 0x800000000000023bdf5d7de87ffffffffffffb552be2e5997ffffffffffffb5895d8e5e6 <|
  consChunk 288 0x7ffffffffffffebfac7360b780000000000000f88cfa91ee7ffffffffffffcfcf119533f <|
  consChunk 288 0x80000000000000b14813506b7fffffffffffffa0c65c6c218000000000000217a29363df <|
  consChunk 288 0x7fffffffffffffe07033cb417fffffffffffff5d1e933285800000000000015cd451abb6 <|
  consChunk 288 0x7fffffffffffff6aaa907ed480000000000000eadfae8c968000000000000016f2dc389a <|
  consChunk 288 0x7ffffffffffffffe83d9ceec800000000000000a35ff7a4b7fffffffffffff8e9aeb87f9 <|
  consChunk 288 0x7fffffffffffffe260e08d8e7ffffffffffffff88ca50e087fffffffffffff4a8ed1c22c <|
  consChunk 288 0x80000000003c08b8b750c0278000000005793c955ed3a15f800000000000001fcc002d56 <|
  consChunk 288 0x80000000000f298ee284ea808000000000055290d0d94500800000000020f52c19033cf1 <|
  consChunk 288 0x800000000004170b6e2a0f8c80000000000c733334ecd0ce800000000002a257be8d8b2d <|
  consChunk 288 0x80000000000200f627a3d4a88000000000059dd8c06730d78000000000010d415aae5893 <|
  consChunk 288 0x8000000000003abf7d18bbd4800000000005736ccda4418980000000000192094d6456c6 <|
  consChunk 288 0x800000000000f68709fe8fbd8000000000007e459ad6c31a800000000002a46b92317610 <|
  consChunk 288 0x800000000001bbf3fb0e90ca8000000000002c8c14c95d1580000000000281bbe55f1486 <|
  consChunk 288 0x8000000000009aa5ebb311278000000000012b68c7e622678000000000004099b1fb249b <|
  consChunk 288 0x800000000000020c3ceed1d580000000000122f201ff0a2080000000000081a8279465e0 <|
  0x8000000000011bb31c1afd2b800000000001259b954669a78000000000000000f351ea27

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5079` pass. -/
theorem node5079_first : firstCheck 5079 node5079 = true := by
  cega

/-- The fields `13` to `24` of the node `5079` pass. -/
theorem node5079_second : fieldsCheck 13 12 5079 node5079 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
