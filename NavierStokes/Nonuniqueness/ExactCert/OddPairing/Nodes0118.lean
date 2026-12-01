/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0106
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `944` to `951` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `944` to `951`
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

* `node0944` to `node0951`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0944_first`, `_second` to `node0951_first`, `_second`: the two tests of a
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

/-- The stored value of the node `944`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0944 : ℕ :=
  consChunk 288 0x800000000000de633e1970f78000000000031bad5a10daf27ffffffffffc88e5d92ab70c <|
  consChunk 288 0x80000000000072c913eafca77fffffffffff2dad81c7e32b7fffffffffff38cbc07f57b1 <|
  consChunk 288 0x7fffffffffffa4744d207d8580000000000029e072ed9d5c7fffffffffff8ff8c37f5f58 <|
  consChunk 288 0x8000000000000c1178113bc07fffffffffffb11bfeb5a0958000000000002eabe886660d <|
  consChunk 288 0x7fffffffffffc632b536f9577fffffffffffe8765b1a04368000000000000d15f729cf92 <|
  consChunk 288 0x8000000000000ab8552eeef180000000000018c25b47af977ffffffffffffe31d5574c56 <|
  consChunk 288 0x7fffffffffffffda463b6a9b80000000000021cca66a47a57ffffffffffff1a826408761 <|
  consChunk 288 0x7ffffffffffff1d5dba570d67ffffffffffff1d0721a3c597fffffffffffef00c369f064 <|
  consChunk 288 0x800000000173ca88b89e2fdc8000000001e85d9d1856d27b7ffffffffffffb270ab498c9 <|
  consChunk 288 0x80000000002edd72959f0141800000000068655a66449e928000000000b27c4c2aab4d46 <|
  consChunk 288 0x80000000005bc65c9b64dcb880000000000787dfc8b3e87080000000000c84a4de763526 <|
  consChunk 288 0x800000000064e8eeb9040bff8000000000232f37f80a4cee80000000000eede20d170679 <|
  consChunk 288 0x800000000003f98f2e5a6f65800000000017f9d438486ca980000000004b788931746443 <|
  consChunk 288 0x800000000006ca510116f2fb80000000000a1bdededb21b280000000002f79991feee3af <|
  consChunk 288 0x8000000000129574570389f2800000000004aeac8cb38b3c8000000000125d2bc295d2ac <|
  consChunk 288 0x800000000008b0edd4bd323c8000000000029a43381396f480000000000c9e435085029c <|
  consChunk 288 0x8000000000005b719a72be108000000000059b3187d9015d8000000000005a162947dcfe <|
  0x800000000000a7dd95106c3e800000000005fe1ed8cc2d198000000000000009f2adb9b2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `944` pass. -/
theorem node0944_first : firstCheck 944 node0944 = true := by
  cega

/-- The fields `13` to `24` of the node `944` pass. -/
theorem node0944_second : fieldsCheck 13 12 944 node0944 = true := by
  cega

/-- The stored value of the node `945`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0945 : ℕ :=
  consChunk 288 0x800000000000dc74a5fb752080000000000310e61d6433b27ffffffffffc929504c9d792 <|
  consChunk 288 0x8000000000007089164d00157fffffffffff2f6584dd2f6e7fffffffffff3c0f0ba4c484 <|
  consChunk 288 0x7fffffffffffa629842da5b1800000000000291c758481637fffffffffff90810ed161b7 <|
  consChunk 288 0x8000000000000b237ac018a67fffffffffffb20c7d96d10d8000000000002e8b61444ea6 <|
  consChunk 288 0x7fffffffffffc688c70e23177fffffffffffe8eab26bc54a8000000000000d39ab08ec0e <|
  consChunk 288 0x8000000000000aca6da3772780000000000018028e8592457ffffffffffffe9e545541d5 <|
  consChunk 288 0x7fffffffffffff6fc8dcc30b8000000000002224daa808e67ffffffffffff1f847a8fbd7 <|
  consChunk 288 0x7ffffffffffff159e8024eab7ffffffffffff1faee9d9be17fffffffffffefdf94ff2842 <|
  consChunk 288 0x800000000177e462ff04ee7b8000000001ee588f4acc7b5f7ffffffffffffadcaa553fbd <|
  consChunk 288 0x800000000030ce4244d6dee180000000006ab28a3e212fa48000000000b4e4b7cc22851b <|
  consChunk 288 0x80000000005c2bbf26e68555800000000008494401140bcf80000000000da28f521dfd23 <|
  consChunk 288 0x80000000006443f4a1522b94800000000021a79a070e2d5280000000000de0aa7dcc1526 <|
  consChunk 288 0x800000000004282f99c9c5068000000000171bb7da6f569080000000004ee5f0cc723d86 <|
  consChunk 288 0x8000000000074773aad99c0b80000000000ac459d0f59ee380000000002fed167d70ee1f <|
  consChunk 288 0x800000000013b7de4604186f800000000004d116561bc034800000000012616b9dad486e <|
  consChunk 288 0x800000000008e217dd54cd158000000000030184784b418880000000000d407ef0e3086e <|
  consChunk 288 0x8000000000005a52755a6ff78000000000059c93bc7fa8c18000000000006110695f94da <|
  0x800000000000a80972736289800000000005fb762c287e888000000000000009ecf20b44

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `945` pass. -/
theorem node0945_first : firstCheck 945 node0945 = true := by
  cega

/-- The fields `13` to `24` of the node `945` pass. -/
theorem node0945_second : fieldsCheck 13 12 945 node0945 = true := by
  cega

/-- The stored value of the node `946`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0946 : ℕ :=
  consChunk 288 0x800000000000da6129a0381d800000000003059d274e928b7ffffffffffc9cd3bbe1cbf5 <|
  consChunk 288 0x8000000000006e383b0471427fffffffffff3141b44d4b847fffffffffff3f7186da8004 <|
  consChunk 288 0x7fffffffffffa7ee442845528000000000002854268a5e727fffffffffff911d96d5cf8a <|
  consChunk 288 0x8000000000000a390e30687f7fffffffffffb31096dcfb548000000000002e65c8123639 <|
  consChunk 288 0x7fffffffffffc6f0d9b6130e7fffffffffffe9618f28a73f8000000000000d5febcade8b <|
  consChunk 288 0x8000000000000ad3e8dd88e08000000000001742ac0e20077fffffffffffff0acbe92225 <|
  consChunk 288 0x7fffffffffffff053307306c800000000000226fd79794b77ffffffffffff2498a05283b <|
  consChunk 288 0x7ffffffffffff0e2464a5fcb7ffffffffffff22bf858e90b7ffffffffffff0bd1e5885ea <|
  consChunk 288 0x80000000017c036cd586e3dc8000000001f45b7965c9f6627ffffffffffffa968c040147 <|
  consChunk 288 0x800000000032c9645d39b3f880000000006d05b5e452461e8000000000b74e915922c651 <|
  consChunk 288 0x80000000005c749eb4b36031800000000009184a84f94b1c80000000000eceacfbd20022 <|
  consChunk 288 0x800000000063763ceda54d268000000000201c2a5246ade480000000000cd9f939bab7e7 <|
  consChunk 288 0x80000000000456783d8c3f198000000000163a33749dde1180000000005248611a9ad9bc <|
  consChunk 288 0x800000000007c48c0ffbea6e80000000000b75efb798e4db8000000000304361fc8f7be8 <|
  consChunk 288 0x800000000014d63f130e325a800000000004f391466e7e6f8000000000125aca5b1f242d <|
  consChunk 288 0x80000000000918e280c88c2280000000000371855b9cf23380000000000df0b8c9a6dd93 <|
  consChunk 288 0x800000000000592470a60acb8000000000059c36304edf178000000000007516127da375 <|
  0x800000000000a83d963fb525800000000005f81a7448981a8000000000000009e690e3f6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `946` pass. -/
theorem node0946_first : firstCheck 946 node0946 = true := by
  cega

/-- The fields `13` to `24` of the node `946` pass. -/
theorem node0946_second : fieldsCheck 13 12 946 node0946 = true := by
  cega

/-- The stored value of the node `947`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0947 : ℕ :=
  consChunk 288 0x800000000000d82a4530172c800000000002f9e001c684be7ffffffffffca79819fa0989 <|
  consChunk 288 0x8000000000006bd8f683c62a7fffffffffff33403e2c07b57fffffffffff42eeffa7c3a9 <|
  consChunk 288 0x7fffffffffffa9c10a69d58280000000000027887ed971ce7fffffffffff91cd7614f01d <|
  consChunk 288 0x8000000000000953236457547fffffffffffb427a736780e8000000000002e3bc185341c <|
  consChunk 288 0x7fffffffffffc76aaec3c5d37fffffffffffe9da72a45c238000000000000d88f2f8d7bd <|
  consChunk 288 0x8000000000000ad495d30abf8000000000001683775ad2977fffffffffffff76f0fa45a5 <|
  consChunk 288 0x7ffffffffffffe9ae2b6369480000000000022ad5216281b7ffffffffffff29b94fda2b5 <|
  consChunk 288 0x7ffffffffffff06f7774379f7ffffffffffff2635beae19e7ffffffffffff1987a6abfb0 <|
  consChunk 288 0x8000000001801f94708d04368000000001fa5a152e68b43d7ffffffffffffa54ea4eaafe <|
  consChunk 288 0x800000000034cd610cd8d13f80000000006f5c82a4340b0c8000000000b9b56ae9222503 <|
  consChunk 288 0x80000000005ca0035dbb47bf800000000009f4d14324da6d80000000001008aaba3c18c5 <|
  consChunk 288 0x8000000000627f6342e5a32c80000000001e8dd5adf6c96f80000000000bda83d4603fec <|
  consChunk 288 0x800000000004842514a510e0800000000015560d622bea438000000000559b7588b40285 <|
  consChunk 288 0x80000000000840c6d673921f80000000000c2fb24debaccc8000000000307b7ff728231e <|
  consChunk 288 0x800000000015ee5a68a4372c80000000000515daac6fd13a800000000012495413eface4 <|
  consChunk 288 0x800000000009563318714c0e800000000003e94785cc91a180000000000eae637c2fe520 <|
  consChunk 288 0x80000000000057e8d80de0628000000000059abd86bf6f5e80000000000095dbae11cf75 <|
  0x800000000000a871576b0e79800000000005f435f92e6ce48000000000000009dedb06a1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `947` pass. -/
theorem node0947_first : firstCheck 947 node0947 = true := by
  cega

/-- The fields `13` to `24` of the node `947` pass. -/
theorem node0947_second : fieldsCheck 13 12 947 node0947 = true := by
  cega

/-- The stored value of the node `948`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0948 : ℕ :=
  consChunk 288 0x800000000000d5d1911fa128800000000002edbca61f56c37ffffffffffcb2d7d5ed3dd6 <|
  consChunk 288 0x800000000000696dd79b61ed7fffffffffff355f36b3f38c7fffffffffff46831e7472b7 <|
  consChunk 288 0x7fffffffffffaba03c43090480000000000026ba7c04c3df7fffffffffff928fb9d90d9d <|
  consChunk 288 0x8000000000000872ab7cb4467fffffffffffb550f25c320a8000000000002e0df3674eb8 <|
  consChunk 288 0x7fffffffffffc7f5f36c51fa7fffffffffffea54dcf67c7a8000000000000db4f5e880c8 <|
  consChunk 288 0x8000000000000acc4a498e4080000000000015c5b4da35307fffffffffffffe276739f16 <|
  consChunk 288 0x7ffffffffffffe3136428fe280000000000022dd0c752d0f7ffffffffffff2ee10a95731 <|
  consChunk 288 0x7ffffffffffff001fa2b21cd7ffffffffffff2a0e2ae55e77ffffffffffff270c42004fd <|
  consChunk 288 0x8000000001842fb6d5ccc400800000000200478b2cb8c6767ffffffffffffa17fd5bc0d7 <|
  consChunk 288 0x800000000036d89d70b729ff800000000071b41bbcdba5c18000000000bc14b317da56a7 <|
  consChunk 288 0x80000000005cad229066425380000000000adea57f80036d8000000000115006778c7a92 <|
  consChunk 288 0x8000000000615f483d31815580000000001cfd98fc40593180000000000ae30c235737c0 <|
  consChunk 288 0x800000000004b0f09d8f9505800000000014700768305384800000000058dac2c18db6e6 <|
  consChunk 288 0x800000000008bb4e349b3f8080000000000cf09503e8883e80000000003094a2fff3518a <|
  consChunk 288 0x800000000016fdf8e181570b80000000000537acaa755d008000000000122d18e46b3032 <|
  consChunk 288 0x8000000000099ad1b51a055b80000000000467b70731b60880000000000f78b760009067 <|
  consChunk 288 0x80000000000056a10204cf6780000000000598e492e554cb800000000000c2f334940199 <|
  0x800000000000a8a1e473da65800000000005efc03e726bd68000000000000009d6200b74

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `948` pass. -/
theorem node0948_first : firstCheck 948 node0948 = true := by
  cega

/-- The fields `13` to `24` of the node `948` pass. -/
theorem node0948_second : fieldsCheck 13 12 948 node0948 = true := by
  cega

/-- The stored value of the node `949`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0949 : ℕ :=
  consChunk 288 0x800000000000d358c03fbddd800000000002e141582afc537ffffffffffcbe8855f61379 <|
  consChunk 288 0x80000000000066f980beef427fffffffffff379c9c67f5e57fffffffffff4a29730a9fe1 <|
  consChunk 288 0x7fffffffffffad8a2a4ea50180000000000025eb1dbec6a97fffffffffff9363654fc9d0 <|
  consChunk 288 0x800000000000079895ffe3837fffffffffffb68ba3d68e7f8000000000002ddd01733d11 <|
  consChunk 288 0x7fffffffffffc892407669cc7fffffffffffead04de1ebae8000000000000de42311bc82 <|
  consChunk 288 0x8000000000000abae4b23e5e800000000000150a281c2bfe800000000000004d0ce37f6f <|
  consChunk 288 0x7ffffffffffffdc88ca5b90d80000000000022fed6eeb4a97ffffffffffff340a6010e10 <|
  consChunk 288 0x7fffffffffffef9a4a03a9d17ffffffffffff2e4521e19e47ffffffffffff345184bb082 <|
  consChunk 288 0x80000000018829b9ff8fa72080000000020616b2eff615c07ffffffffffff9dffa92a0c1 <|
  consChunk 288 0x800000000038e95fb4434d2d80000000007409349d34b2878000000000be67caccaf6f7f <|
  consChunk 288 0x80000000005c9b63ca824c2880000000000bd5826fabe093800000000012a4095dac1702 <|
  consChunk 288 0x800000000060161360ce9e8980000000001b6c82a5894a89800000000009f45ba10609e0 <|
  consChunk 288 0x800000000004dc949b4c72f480000000001388e078a709f880000000005c01e2d582b5bf <|
  consChunk 288 0x800000000009334bbb4f0a3e80000000000db77130f9c1358000000000308e2f5ed47a9f <|
  consChunk 288 0x80000000001802ed83baee1280000000000558bf0e60c238800000000012062cbde6a23d <|
  consChunk 288 0x800000000009e762cd858e4e800000000004ebac8e2bbab28000000000104eb48724eca1 <|
  consChunk 288 0x800000000000554e4ca1c9508000000000059777972b7845800000000000fbccbcf6756b <|
  0x800000000000a8cd64f13ea3800000000005ea8f4ca2b9e58000000000000009cc5320c5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `949` pass. -/
theorem node0949_first : firstCheck 949 node0949 = true := by
  cega

/-- The fields `13` to `24` of the node `949` pass. -/
theorem node0949_second : fieldsCheck 13 12 949 node0949 = true := by
  cega

/-- The stored value of the node `950`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0950 : ℕ :=
  consChunk 288 0x800000000000d0c19caa9bca800000000002d47c7cd74d817ffffffffffcca9ec561840c <|
  consChunk 288 0x800000000000647e9f7d87247fffffffffff39f65d783a267fffffffffff4ddd83a5aeec <|
  consChunk 288 0x7fffffffffffaf7d150ee5c4800000000000251b62cc94e27fffffffffff944775e3bcc1 <|
  consChunk 288 0x80000000000006c5ceae654b7fffffffffffb7d6d0a416088000000000002da989024fe4 <|
  consChunk 288 0x7fffffffffffc93f1ad0823b7fffffffffffeb4c45ba0ac98000000000000e169ea12044 <|
  consChunk 288 0x8000000000000aa04e80dec8800000000000145191a9d3f980000000000000b662435fd6 <|
  consChunk 288 0x7ffffffffffffd6145a196a180000000000023128fa783bc7ffffffffffff392ff490c1a <|
  consChunk 288 0x7fffffffffffef38dec0d43a7ffffffffffff32d6aec603d7ffffffffffff41497dfdc4e <|
  consChunk 288 0x80000000018c02cdd403f45180000000020bba507cc2a0577ffffffffffff9ad1467c18d <|
  consChunk 288 0x80000000003afdcf0bc14cfc800000000076581a1128d79b8000000000c0aa132cfd51fe <|
  consChunk 288 0x80000000005c6a645dec00b380000000000cd90f4456106280000000001403c5eb06f89e <|
  consChunk 288 0x80000000005ea4333eb1b4ca800000000019dbb4d6c793ee8000000000090f3e1f5259c3 <|
  consChunk 288 0x80000000000506cae9fdfb7b800000000012a158fb230f1780000000005f0c814e3a7834 <|
  consChunk 288 0x800000000009a7ea4bcb231a80000000000e830aafe5260f80000000003067bd2ee480bb <|
  consChunk 288 0x800000000018fb1ab970ee3880000000000578c849686087800000000011d4a8ce2587eb <|
  consChunk 288 0x80000000000a3c6220f9607780000000000573eff94ff1c08000000000112f260eb2bee2 <|
  consChunk 288 0x80000000000053f21a5d216a800000000005974ef85bd0a38000000000013fb78eec2dd2 <|
  0x800000000000a8f7fba1b7a4800000000005e49ea9929c288000000000000009c1307276

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `950` pass. -/
theorem node0950_first : firstCheck 950 node0950 = true := by
  cega

/-- The fields `13` to `24` of the node `950` pass. -/
theorem node0950_second : fieldsCheck 13 12 950 node0950 = true := by
  cega

/-- The stored value of the node `951`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0951 : ℕ :=
  consChunk 288 0x800000000000ce0e03b4556f800000000002c77c6e0a0b6e7ffffffffffcd7102bf20a07 <|
  consChunk 288 0x80000000000061ffe2c104987fffffffffff3c6a5e09a3a87fffffffffff519add926b6b <|
  consChunk 288 0x7fffffffffffb177327d3bd8800000000000244c45a3bc017fffffffffff953ae84b49ee <|
  consChunk 288 0x80000000000005fb3af0026a7fffffffffffb9317986c6188000000000002d741c28f473 <|
  consChunk 288 0x7fffffffffffc9fbf49fcff87fffffffffffebc8465024bb8000000000000e4c7eb1e8d5 <|
  consChunk 288 0x8000000000000a7c7ebff721800000000000139caca1ec7e800000000000011e21f2a189 <|
  consChunk 288 0x7ffffffffffffcfbc1c32ca38000000000002318226aa0927ffffffffffff3e4c87efd87 <|
  consChunk 288 0x7fffffffffffeede2ba1abef7ffffffffffff37be7f118107ffffffffffff4de6a51f184 <|
  consChunk 288 0x80000000018fafcb16d19dd280000000021125475162bec97ffffffffffff97f7a2ec17d <|
  consChunk 288 0x80000000003d13ef89c469598000000000789cd0369b18aa8000000000c2d6f292039908 <|
  consChunk 288 0x80000000005c19f9d0aa155c80000000000de8dc330459d38000000000156e1a42f20a1a <|
  consChunk 288 0x80000000005d0a5c5bba6c828000000000184c678fcbdd6e800000000008347c861d75e2 <|
  consChunk 288 0x8000000000052f4e5e40dc82800000000011ba38d6cddd4a800000000061f66697ee3de1 <|
  consChunk 288 0x80000000000a1858320f889980000000000f52149c665b7c80000000003021194427f9fc <|
  consChunk 288 0x800000000019e476b26a2de7800000000005977e7c0d083e80000000001198ae5a702ea2 <|
  consChunk 288 0x80000000000a9a1efb12cec5800000000005ff3b4a7bb83880000000001218a67fc335d9 <|
  consChunk 288 0x800000000000528dceab88b1800000000005994957612b518000000000018de38f766070 <|
  0x800000000000a92360069c32800000000005ddf34c21dde78000000000000009b4b7291e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `951` pass. -/
theorem node0951_first : firstCheck 951 node0951 = true := by
  cega

/-- The fields `13` to `24` of the node `951` pass. -/
theorem node0951_second : fieldsCheck 13 12 951 node0951 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
