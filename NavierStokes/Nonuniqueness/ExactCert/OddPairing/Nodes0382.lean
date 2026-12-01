/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0370
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3056` to `3063` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3056` to `3063`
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

* `node3056` to `node3063`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3056_first`, `_second` to `node3063_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3056`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3056 : ℕ :=
  consChunk 288 0x7fffffffffef53bcd341d0ce7fffffffffe3c73bfbfe1cff8000000000137e20a5d0ab9b <|
  consChunk 288 0x7ffffffffff952246149981180000000000aa388950e2f5d80000000000a4e0588b2c02a <|
  consChunk 288 0x8000000000046df3d7bf62d37ffffffffffe0068b6a627878000000000062a604c82a5a9 <|
  consChunk 288 0x7fffffffffff6a6244441f49800000000003049a64f6ac4e7ffffffffffc8117ed8f8c4e <|
  consChunk 288 0x800000000001f66f1cb0d6eb8000000000013f48c54746517ffffffffffde1e8d5245eea <|
  consChunk 288 0x800000000000901b6eb6f5757ffffffffffe871a198726987fffffffffff7dfc984e3cbf <|
  consChunk 288 0x800000000000940a3d3a360a7ffffffffffeb45c35aefdf7800000000000c7fb9897612a <|
  consChunk 288 0x800000000000d9b752e967bf7ffffffffffffa361121994a80000000000100ef678e9c3a <|
  consChunk 288 0x800000490c8a58ff2ea616d080000023a7d46f16b1b06a187fffffffffffdbeeb0c253d6 <|
  consChunk 288 0x80000009c228a154e8bce51a80000009804507eae5cc324280000017605dbf27d7e40c48 <|
  consChunk 288 0x8000000066acf7481451cc978000000340756155d619180f80000003f2057ba31888d721 <|
  consChunk 288 0x80000000c35a64d88d393a668000000112aa85d1a93a294180000001b588dd79ac916825 <|
  consChunk 288 0x80000000247b8adf71a01c9e80000000609b30389b3743f5800000000d6c1517e5545fe1 <|
  consChunk 288 0x800000003253f7509838deac8000000004fde9f5f684e4d880000000547dc59b73c4f150 <|
  consChunk 288 0x80000000242660d90d39b22f800000000e904f496d8e93328000000006c770dac9510c94 <|
  consChunk 288 0x8000000000956c4ce5adebb080000000174e8f6eee199dc9800000000689ca39e0c09020 <|
  consChunk 288 0x80000000000045704e223b86800000000090ccdb4e46f4a6800000000fd12dcd15e20214 <|
  0x80000000004e4dcf17c1c4c5800000000048ec0d38d0fb6180000000000000090e47dad2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3056` pass. -/
theorem node3056_first : firstCheck 3056 node3056 = true := by
  cega

/-- The fields `13` to `24` of the node `3056` pass. -/
theorem node3056_second : fieldsCheck 13 12 3056 node3056 = true := by
  cega

/-- The stored value of the node `3057`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3057 : ℕ :=
  consChunk 288 0x7fffffffffee6922330658df7fffffffffe2488b540220fb8000000000146872c3978f58 <|
  consChunk 288 0x7ffffffffff8ed15fec8de4980000000000b3152975c430c80000000000ae3bb870d193d <|
  consChunk 288 0x800000000004aff7742e1dce7ffffffffffdde9bee74abf180000000000678eabf14db6a <|
  consChunk 288 0x7fffffffffff58c03552d8978000000000032dbed17ce87c7ffffffffffc53221651e219 <|
  consChunk 288 0x80000000000211b1c627549880000000000152cc99f287397ffffffffffdc9b267d6f3e8 <|
  consChunk 288 0x800000000000955e9db37cd57ffffffffffe7019d529355d7fffffffffff7c7d426ec0fc <|
  consChunk 288 0x80000000000096a551a9a7a87ffffffffffea467a1e1684f800000000000d4b0b20473f4 <|
  consChunk 288 0x800000000000e3a71b140eb67ffffffffffffeafc49c185c8000000000011121f3be7e50 <|
  consChunk 288 0x8000004f575087acb1564f20800000267bcb10e1794be7e87fffffffffffdcd53cc43beb <|
  consChunk 288 0x8000000a99622ca3396a24c48000000a5d9b53a39b20b7a2800000197b426b5aefcc51fc <|
  consChunk 288 0x8000000070c6589bc745f5c9800000038614ac23fba86fd08000000450e129335eb3ca14 <|
  consChunk 288 0x80000000d455b0ae25a67365800000012a1e810a7d2ec72880000001de3d1199791d942c <|
  consChunk 288 0x80000000280021dd505dacf9800000006822fb71c145d01c800000000f3d15fd16094e5c <|
  consChunk 288 0x8000000037341dbadab6074a800000000529cec492de4186800000005bd505b7459b545b <|
  consChunk 288 0x800000002700344a2ba1e2d8800000001006cd008e555e6680000000073e4b358f598b40 <|
  consChunk 288 0x80000000009ced4052c39f078000000019a3b1591aa719c88000000006cc52ed8dd4937d <|
  consChunk 288 0x80000000000046e5050b24dd80000000009094c266fc9ad680000000110aee3ae342e6e5 <|
  0x80000000005180d63beebf7380000000004c1262c072659e8000000000000009255e571e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3057` pass. -/
theorem node3057_first : firstCheck 3057 node3057 = true := by
  cega

/-- The fields `13` to `24` of the node `3057` pass. -/
theorem node3057_second : fieldsCheck 13 12 3057 node3057 = true := by
  cega

/-- The stored value of the node `3058`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3058 : ℕ :=
  consChunk 288 0x7fffffffffed815f819c8d457fffffffffe0d0b689fa23a58000000000154b8eec772d90 <|
  consChunk 288 0x7ffffffffff888d56279757480000000000bbca531d1f67080000000000b77c244bb122a <|
  consChunk 288 0x800000000004f155eb11fae87ffffffffffdbcd08f6228d1800000000006c5d24b66b18d <|
  consChunk 288 0x7fffffffffff468efd16f500800000000003561977f078607ffffffffffc25ef73f3debe <|
  consChunk 288 0x8000000000022c699401cd39800000000001663b28d0816e7ffffffffffdb21e6b50b81e <|
  consChunk 288 0x8000000000009a7b989949307ffffffffffe592be821e4697fffffffffff7b72bbf2c48f <|
  consChunk 288 0x80000000000098c6561850d37ffffffffffe94f7b3be5819800000000000e166749ef105 <|
  consChunk 288 0x800000000000ed4442b088218000000000000366b23241028000000000012157206be5d6 <|
  consChunk 288 0x80000055e7ee92cd7a5290f08000002967a92960117ebaf07fffffffffffddd6e00a82f1 <|
  consChunk 288 0x8000000b7a118ffda2d1558c8000000b4602a44ce6a052ae8000001bb0b6072e052a6ba4 <|
  consChunk 288 0x800000007b7aa5a6919011ca80000003ce8cce2630bb99a380000004b4d2f1de61f1d1ad <|
  consChunk 288 0x80000000e60baa4ae900f48180000001429ccbdf19cba7d680000002090f3d37d5af1859 <|
  consChunk 288 0x800000002bb8247c6add35c4800000006ff07cdea82c587a80000000113df6ce92d2d828 <|
  consChunk 288 0x800000003c5cac80f203ae7e800000000552e1c75b4d121f80000000637b40b7d724f7df <|
  consChunk 288 0x8000000029f04d21c8c357298000000011949bf956e192ee8000000007b94c7509fec73f <|
  consChunk 288 0x8000000000a6391498a417a7800000001c1dd890351e0a1580000000070bdfc62baecdec <|
  consChunk 288 0x800000000000485c1de2958f80000000009020679762822c80000000124e9675334b0a96 <|
  0x800000000054a340dd24729280000000004f28d3abf863c080000000000000093b43f0fc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3058` pass. -/
theorem node3058_first : firstCheck 3058 node3058 = true := by
  cega

/-- The fields `13` to `24` of the node `3058` pass. -/
theorem node3058_second : fieldsCheck 13 12 3058 node3058 = true := by
  cega

/-- The stored value of the node `3059`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3059 : ℕ :=
  consChunk 288 0x7fffffffffec9df56505970d7fffffffffdf62591db0451580000000001625b94d3b7b67 <|
  consChunk 288 0x7ffffffffff8260688c141c580000000000c448e8f721caa80000000000c0920dba5ae7b <|
  consChunk 288 0x80000000000531a2e8c955bd7ffffffffffd9b3bde26a3c6800000000007108eac7beb3f <|
  consChunk 288 0x7fffffffffff33e5e96616588000000000037d63068c632b7ffffffffffbf9cdbe86b2a5 <|
  consChunk 288 0x800000000002466670aa65f080000000000179752f54d6707ffffffffffd9b569f61389f <|
  consChunk 288 0x8000000000009f6a6aaee0b87ffffffffffe4274d86831827fffffffffff7ae231cc40aa <|
  consChunk 288 0x8000000000009a66b39e4c697ffffffffffe862a13a94ca7800000000000ee08f88e0ce3 <|
  consChunk 288 0x800000000000f67d4863d0b18000000000000853c90f355b8000000000013175801d4921 <|
  consChunk 288 0x8000005cb892aaeca4cd9d108000002c68392c358b85e9487fffffffffffdef1728784b3 <|
  consChunk 288 0x8000000c63782a7dc007d3b08000000c38cf92cf56483a368000001dff1cb53ad0057358 <|
  consChunk 288 0x8000000086c469c0dcb0bd5b80000004199c6052623ea147800000051d99474a33af0d0b <|
  consChunk 288 0x80000000f86bd9c3ad9ee155800000015c118d4865801a108000000235e14e186be4f14f <|
  consChunk 288 0x800000002fa17b9db04c7b658000000077fc9c7956c9045c80000000137032cb6f06f12f <|
  consChunk 288 0x8000000041caea358e911cf1800000000578e078b9a710b0800000006b68e5809a6d3283 <|
  consChunk 288 0x800000002cf31be782d55e4680000000133915bbb0e3cddb80000000083827ad07862288 <|
  consChunk 288 0x8000000000b17b667cd1eb48800000001ebbf155d2782ab980000000074808c6c0b3f40d <|
  consChunk 288 0x80000000000049d4c122148080000000008f76e7a5b39e5780000000139ad0829a0e4fb1 <|
  0x800000000057b136b9295c0a8000000000522b8aff86da3a80000000000000095032e146

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3059` pass. -/
theorem node3059_first : firstCheck 3059 node3059 = true := by
  cega

/-- The fields `13` to `24` of the node `3059` pass. -/
theorem node3059_second : fieldsCheck 13 12 3059 node3059 = true := by
  cega

/-- The stored value of the node `3060`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3060 : ℕ :=
  consChunk 288 0x7fffffffffebc06a826012e67fffffffffde00145708647e800000000016f538414dd2b6 <|
  consChunk 288 0x7ffffffffff7c550d0414b0280000000000cc81a98035d4780000000000c96da468fc07f <|
  consChunk 288 0x800000000005707024ba5c8e7ffffffffffd7a14db1066b58000000000075896df641540 <|
  consChunk 288 0x7fffffffffff20de613135e9800000000003a353c2b06d627ffffffffffbcf0b87ef6b33 <|
  consChunk 288 0x8000000000025f780ff336288000000000018c5a9331684e7ffffffffffd8584b8b5a31c <|
  consChunk 288 0x800000000000a42324373b0f7ffffffffffe2c1a412717767fffffffffff7acfe580805d <|
  consChunk 288 0x8000000000009b80c8e81e1d7ffffffffffe781c0f87765d800000000000fa83a68cbbf5 <|
  consChunk 288 0x800000000000ff40eed602d48000000000000d6f320e042b8000000000014162b350d5b7 <|
  consChunk 288 0x80000063c27fba5b02b019208000002f79eef99a9192fe107fffffffffffe0228ee34458 <|
  consChunk 288 0x8000000d54b882cd1162ead28000000d35335aec61238908800000206487b727225a4488 <|
  consChunk 288 0x80000000929c4e523409cced8000000466f89634ac9ed466800000058ae2c7e212c12cf0 <|
  consChunk 288 0x800000010b635449754808fe8000000176659546553b5bc380000002648e885752fd95cd <|
  consChunk 288 0x8000000033b9727a2f5e8f9580000000803f65dc335ef0768000000015d4d07908fce601 <|
  consChunk 288 0x80000000477b40d87b9833f680000000059b93861d0d12de8000000073954fc155bc6df7 <|
  consChunk 288 0x800000003004bfe1a41ef7be8000000014f34f24f4eb53e18000000008ba86248170e94b <|
  consChunk 288 0x8000000000bed8be20660b3280000000217c777d90a77a4580000000078071e4a5dcb974 <|
  consChunk 288 0x8000000000004b4dfc9ae4c880000000008e9f922316a4398000000014ee279731b0a982 <|
  0x80000000005aa6ed47b5046880000000005516c0ecb1416b80000000000000096406b639

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3060` pass. -/
theorem node3060_first : firstCheck 3060 node3060 = true := by
  cega

/-- The fields `13` to `24` of the node `3060` pass. -/
theorem node3060_second : fieldsCheck 13 12 3060 node3060 = true := by
  cega

/-- The stored value of the node `3061`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3061 : ℕ :=
  consChunk 288 0x7fffffffffeaea47a69870837fffffffffdcac887322f321800000000017b858f5cfceef <|
  consChunk 288 0x7ffffffffff7675d54d31e2480000000000d4655623b33f080000000000d1fefe4857151 <|
  consChunk 288 0x800000000005ad4e78780ee37ffffffffffd5993bb2aa4fe8000000000079d628661ad9b <|
  consChunk 288 0x7fffffffffff0d93ac6ac9c1800000000003c7a443e589cb7ffffffffffba5f772997973 <|
  consChunk 288 0x800000000002776e6f15a2c78000000000019ecab1cd899f7ffffffffffd70d1f4feb06b <|
  consChunk 288 0x800000000000a89deca52f597ffffffffffe1642768d3aa57fffffffffff7b3f1ed67b1d <|
  consChunk 288 0x8000000000009c0ffb367acb7ffffffffffe6aea49cbb40580000000000106c16a46f254 <|
  consChunk 288 0x800000000001077e6b2d057280000000000012b0649cad408000000000015103a7cedfed <|
  consChunk 288 0x8000006afe1e43a6a6c16eb08000003298f2e060e02d66c87fffffffffffe1679c7ba8a7 <|
  consChunk 288 0x8000000e4cd86669d3ab61c48000000e3a3d80bc7ed7386480000022deb978948333c980 <|
  consChunk 288 0x800000009ef91f77790fdf3d80000004b64e0192e2ac19d780000005fc4ecd3ac5cbd0d3 <|
  consChunk 288 0x800000011edcf01ee062d69680000001917e921634c6662d8000000294ebcf002d06d042 <|
  consChunk 288 0x8000000037fcb9df275420a38000000088b01d9fef2bc55880000000186c553bf5cd22de <|
  consChunk 288 0x800000004d69411a355588508000000005bacfbb1baabca0800000007bf6e0d1ab950ee1 <|
  consChunk 288 0x800000003321147283a94d858000000016c2189d8936ac2580000000094008025a6bce1d <|
  consChunk 288 0x8000000000ce6d38ff9c45a780000000245d766fb71af2508000000007b4cc7e227de95c <|
  consChunk 288 0x8000000000004cc6c58713f080000000008da1bdfb3f49f28000000016470cd6cac22469 <|
  0x80000000005d80af51e003fd800000000057e6c26f30171d800000000000000976949948

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3061` pass. -/
theorem node3061_first : firstCheck 3061 node3061 = true := by
  cega

/-- The fields `13` to `24` of the node `3061` pass. -/
theorem node3061_second : fieldsCheck 13 12 3061 node3061 = true := by
  cega

/-- The stored value of the node `3062`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3062 : ℕ :=
  consChunk 288 0x7fffffffffea1d13df44a11b7fffffffffdb6a4dc5ed73638000000000186d73feb705c8 <|
  consChunk 288 0x7ffffffffff70cd540bcfa6180000000000dbe4daaf3013f80000000000da36407be4d2b <|
  consChunk 288 0x800000000005e7cefc67e86a7ffffffffffd39f15c108de9800000000007de6b4d6bb14e <|
  consChunk 288 0x7ffffffffffefa22b4aba3fc800000000003ea0e2f6a0aea7ffffffffffb7edf65b75374 <|
  consChunk 288 0x8000000000028e1a54e0b95e800000000001b0a4b243085d7ffffffffffd5d66af82326b <|
  consChunk 288 0x800000000000acd314c64e3a7ffffffffffe0114262708d37fffffffffff7c32210a6e44 <|
  consChunk 288 0x8000000000009c10c37ff42b7ffffffffffe5eb06a2e8f8280000000000112ace6e8d40b <|
  consChunk 288 0x8000000000010f2592234ffc800000000000180e3e6b182a800000000001603cdb30c249 <|
  consChunk 288 0x800000726311cf8665aae18080000035c12e520689eed5b87fffffffffffe2bdda63425a <|
  consChunk 288 0x8000000f4ac39f39fa37288c8000000f46de2358cf50b970800000256b2b2a7461530de0 <|
  consChunk 288 0x80000000abcfd9ca26e3a22e80000005074183ac09fb104280000006716e478fc9f45ed9 <|
  consChunk 288 0x8000000132c184a6ac7069fc80000001ad3f55782f9c4b8f80000002c6c80d46434bc67a <|
  consChunk 288 0x800000003c676e6c8ac3d9088000000091455aab1f5afa63800000001b36bafb79604834 <|
  consChunk 288 0x80000000538fa9cb91a93e518000000005d676a543dacefa8000000084831df4cd85d1c4 <|
  consChunk 288 0x800000003643bffbf8c08a888000000018a3ff9c711b715b8000000009c8451c6c802eea <|
  consChunk 288 0x8000000000e04b63b53dbe3480000000275c8b4f0e03567b8000000007e4d87f3543cb01 <|
  consChunk 288 0x8000000000004e3dfb00e47680000000008c84a1e0d15d938000000017a3dc9adf82ea9e <|
  0x8000000000603ae3e226369f80000000005a97f83e345752800000000000000987d8dcc0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3062` pass. -/
theorem node3062_first : firstCheck 3062 node3062 = true := by
  cega

/-- The fields `13` to `24` of the node `3062` pass. -/
theorem node3062_second : fieldsCheck 13 12 3062 node3062 = true := by
  cega

/-- The stored value of the node `3063`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3063 : ℕ :=
  consChunk 288 0x7fffffffffe95a509373398d7fffffffffda3bedebe8c91980000000001912f1cb966bec <|
  consChunk 288 0x7ffffffffff6b6601b35ba3d80000000000e2f174753091080000000000e203c8545eb6a <|
  consChunk 288 0x8000000000061f84252c5d3c7ffffffffffd1b66b4ad53d28000000000081b2e4a2ee7c9 <|
  consChunk 288 0x7ffffffffffee6a9bfc093eb8000000000040a4cf129e3a47ffffffffffb5a0fc286fbeb <|
  consChunk 288 0x800000000002a34dcfecfab1800000000001c1c7d89d4bc17ffffffffffd4b69f7f384e4 <|
  consChunk 288 0x800000000000b0bb2883364b7ffffffffffdecb5f554626f7fffffffffff7daa2394536b <|
  consChunk 288 0x8000000000009b80b7a3885a7ffffffffffe5388d16f30f68000000000011e30ad0cffbd <|
  consChunk 288 0x800000000001162702ff6e658000000000001d7f1d821a0d8000000000016ef29f881302 <|
  consChunk 288 0x80000079e8527c228e7f938080000038ee59ff24a4083fb07fffffffffffe4226b07de22 <|
  consChunk 288 0x800000104d4f312d32fd0e148000001059e8f1bef4b9a29c800000280713d28504fadb88 <|
  consChunk 288 0x80000000b913c1241e0247a7800000055971671924b46b4080000006e9c4e26f3f8156ee <|
  consChunk 288 0x8000000146f8352061f3dfe780000001c98828b32eb403be80000002f9ecbe51d4b465f9 <|
  consChunk 288 0x8000000040f521be230f8b8a8000000099f522f13f391b71800000001e3368205fed4272 <|
  consChunk 288 0x8000000059e87361113a23728000000005ee76ee550cb686800000008d2ed3587d309292 <|
  consChunk 288 0x80000000396843efa3f35bc4800000001a97517648bdb875800000000a52cde532ca4dad <|
  consChunk 288 0x8000000000f47b4d5159b2d6800000002a76e941b21ce8a4800000000810652fb0c934e0 <|
  consChunk 288 0x8000000000004fb268d0e76380000000008b4f31cca73000800000001902e41d49482259 <|
  0x800000000062d214e540f14c80000000005d26ed778bd831800000000000000997ced484

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3063` pass. -/
theorem node3063_first : firstCheck 3063 node3063 = true := by
  cega

/-- The fields `13` to `24` of the node `3063` pass. -/
theorem node3063_second : fieldsCheck 13 12 3063 node3063 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
