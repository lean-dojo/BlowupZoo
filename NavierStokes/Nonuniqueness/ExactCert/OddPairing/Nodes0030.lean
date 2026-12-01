/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0018
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `240` to `247` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `240` to `247`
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

* `node0240` to `node0247`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0240_first`, `_second` to `node0247_first`, `_second`: the two tests of a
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

/-- The stored value of the node `240`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0240 : ℕ :=
  consChunk 288 0x800000000000001fd93e294a800000000000003bad57904a7fffffffffffffbb0f368337 <|
  consChunk 288 0x7fffffffffffffee369ce63a8000000000000009e2b419c67ffffffffffffff93b75acd5 <|
  consChunk 288 0x800000000000000ab99f39197ffffffffffffff9e56499f58000000000000010d78075b2 <|
  consChunk 288 0x800000000000000554a6be397ffffffffffffffb81920ae17ffffffffffffffe057f21ed <|
  consChunk 288 0x7ffffffffffffff55973cb037ffffffffffffffc2b700b078000000000000008b6b5d835 <|
  consChunk 288 0x7ffffffffffffffb460e653d8000000000000006aa4dfa86800000000000000050ea0b33 <|
  consChunk 288 0x8000000000000001bb56d0758000000000000000c7d8cb277fffffffffffffff30850337 <|
  consChunk 288 0x8000000000000007cce447e67fffffffffffffff14966b30800000000000000597a79fb9 <|
  consChunk 288 0x8000000002942644a3124b3c800000000383ff5f51dccfb78000000000000002142963a9 <|
  consChunk 288 0x80000000003af53c33993d15800000000013f84a295edb968000000000b6810d2779b557 <|
  consChunk 288 0x80000000000ae9a226e8606d80000000004d04e7afca539f80000000006aced880624402 <|
  consChunk 288 0x80000000000ecb7ef5f66247800000000006928bb48cdaa380000000001b3db7e1f29408 <|
  consChunk 288 0x8000000000200bf3733b09b380000000001a0c191f69f3438000000000136babfa8fab0d <|
  consChunk 288 0x80000000001228065621033d8000000000079eb42a2640bd8000000000253150bff3cb23 <|
  consChunk 288 0x800000000001fc61698dbd598000000000150bc035f8ff738000000000096e7ac6fc1cc3 <|
  consChunk 288 0x80000000000b19c19cfe8efe80000000000be952995ee9528000000000082a63f0aaf759 <|
  consChunk 288 0x80000000000000001f4e4c7680000000000863a0e426a17480000000001528ac5bba54dd <|
  0x800000000000562c4b8d7de780000000000056c41fb1d2b5800000000000000001ee3ec2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `240` pass. -/
theorem node0240_first : firstCheck 240 node0240 = true := by
  cega

/-- The fields `13` to `24` of the node `240` pass. -/
theorem node0240_second : fieldsCheck 13 12 240 node0240 = true := by
  cega

/-- The stored value of the node `241`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0241 : ℕ :=
  consChunk 288 0x800000000000001f8be3bdf9800000000000003b873dcf5c7fffffffffffffbb17022ac8 <|
  consChunk 288 0x7fffffffffffffee1aac5d11800000000000000a28240a9a7ffffffffffffff992587241 <|
  consChunk 288 0x800000000000000a73a542f97ffffffffffffff9f5767eb78000000000000010c0b059d1 <|
  consChunk 288 0x800000000000000572075bc27ffffffffffffffb3fcd11817ffffffffffffffe5a8eb6a4 <|
  consChunk 288 0x7ffffffffffffff56d1f70877ffffffffffffffc215f250f8000000000000008d060d2cc <|
  consChunk 288 0x7ffffffffffffffb76cdbd4e80000000000000067a93b8f4800000000000000052183642 <|
  consChunk 288 0x8000000000000001a0b33164800000000000000077757e067fffffffffffffff5202b5cb <|
  consChunk 288 0x8000000000000007d756c4f27ffffffffffffffef71026008000000000000005d5ed5d23 <|
  consChunk 288 0x8000000002936ffb1e0419778000000003871414d7a424fb8000000000000002236ef5e4 <|
  consChunk 288 0x80000000003cabe9d1a9dd6f800000000013960424b1c4c78000000000b386e6e6b563c8 <|
  consChunk 288 0x80000000000ab57a03d4d73980000000004c2b15b7c171e280000000006bd6a3b2605594 <|
  consChunk 288 0x80000000000fa8a19ac15376800000000006ba12af9f54aa800000000019e94f052f62c4 <|
  consChunk 288 0x80000000001fe7332e6cca0080000000001a633975319b84800000000013e8ad6a91c7f4 <|
  consChunk 288 0x8000000000117bed9a4a03be800000000007d6f4a685a6678000000000249848c4f1f1d3 <|
  consChunk 288 0x8000000000022af953b90c20800000000014fb43e67b3f6a800000000008f53f7d0a9735 <|
  consChunk 288 0x80000000000b314ead4644e380000000000cc18491d7905c8000000000081c22ef2ae549 <|
  consChunk 288 0x80000000000000001f623d038000000000085c2e39c3cedf80000000001570c3e00a5b9c <|
  0x800000000000567980225fea800000000000571098d7bc70800000000000000001ef3fd7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `241` pass. -/
theorem node0241_first : firstCheck 241 node0241 = true := by
  cega

/-- The fields `13` to `24` of the node `241` pass. -/
theorem node0241_second : fieldsCheck 13 12 241 node0241 = true := by
  cega

/-- The stored value of the node `242`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0242 : ℕ :=
  consChunk 288 0x800000000000001f3d1e8d40800000000000003b5ef46dcd7fffffffffffffbb2121f416 <|
  consChunk 288 0x7fffffffffffffee00122a9e800000000000000a6cf079057ffffffffffffff9e993d364 <|
  consChunk 288 0x800000000000000a2cf6f1087ffffffffffffffa0600e2cb8000000000000010a87f70fe <|
  consChunk 288 0x80000000000000058de85a807ffffffffffffffaffb289ca7ffffffffffffffeaf0c0c67 <|
  consChunk 288 0x7ffffffffffffff5837b075a7ffffffffffffffc17aea8558000000000000008e7655cff <|
  consChunk 288 0x7ffffffffffffffba8d7950d8000000000000006496402ac8000000000000000541c044b <|
  consChunk 288 0x8000000000000001863e96fd8000000000000000272a6f4c7fffffffffffffff734e7292 <|
  consChunk 288 0x8000000000000007de797f847ffffffffffffffedabe0ffd800000000000000611ec0801 <|
  consChunk 288 0x800000000292a63532de7aa280000000038a1877cf71154c800000000000000231083854 <|
  consChunk 288 0x80000000003e6c1dbe95ad148000000000134211f42583098000000000b08a73dd410044 <|
  consChunk 288 0x80000000000a808019e45f0380000000004b48d9c190734c80000000006cd7b1fbb39d2c <|
  consChunk 288 0x80000000001088a5cb592caa800000000006f10f99f5d57a8000000000189caedad8bc5d <|
  consChunk 288 0x80000000001fc185b5b4720880000000001aadca805851d080000000001460d56c58eb42 <|
  consChunk 288 0x800000000010ce39ad9ac8fc800000000008129abe4068c7800000000023f016c4642767 <|
  consChunk 288 0x8000000000026b65921a694b800000000014e9fd988495f4800000000008825b6297f8a6 <|
  consChunk 288 0x80000000000b45e94bd4f2d480000000000d9db6709153948000000000080e14a51e8bbe <|
  consChunk 288 0x80000000000000001f75f08680000000000851bae4fbbe33800000000015aa404edb1245 <|
  0x80000000000056c559e4fbe2800000000000575bb2ac3247800000000000000001f03bb4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `242` pass. -/
theorem node0242_first : firstCheck 242 node0242 = true := by
  cega

/-- The fields `13` to `24` of the node `242` pass. -/
theorem node0242_second : fieldsCheck 13 12 242 node0242 = true := by
  cega

/-- The stored value of the node `243`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0243 : ℕ :=
  consChunk 288 0x800000000000001eecab4396800000000000003b342eebed7fffffffffffffbb2de28d81 <|
  consChunk 288 0x7fffffffffffffede6a14f79800000000000000ab147e6b77ffffffffffffffa415d753a <|
  consChunk 288 0x8000000000000009e5c440fa7ffffffffffffffa16f3450880000000000000108f1a0381 <|
  consChunk 288 0x8000000000000005a836b5e07ffffffffffffffac16565e47fffffffffffffff02c95ebb <|
  consChunk 288 0x7ffffffffffffff59c8b9a857ffffffffffffffc0e63c5048000000000000008fbafb324 <|
  consChunk 288 0x7ffffffffffffffbdc1df616800000000000000616c39bfa800000000000000056f1bfe7 <|
  consChunk 288 0x80000000000000016c06830b7fffffffffffffffd70e02087fffffffffffffff9468af1e <|
  consChunk 288 0x8000000000000007e2545f4a7ffffffffffffffebfabaa8f80000000000000064b968d34 <|
  consChunk 288 0x800000000291c8db4f4cfc6d80000000038d0c2c0a87d3dc80000000000000023cf40218 <|
  consChunk 288 0x800000000040361aa50e1d14800000000012fd0e081b5ad88000000000ad8c3d9e871dcc <|
  consChunk 288 0x80000000000a4acc14a57aeb80000000004a5ea8bab69c4680000000006dd22aa2759bde <|
  consChunk 288 0x8000000000116aa83628c41a80000000000737204b09e6c7800000000017585d41345c8c <|
  consChunk 288 0x80000000001f9af6c561cdba80000000001aeb67bbea553b800000000014d3adeea294a4 <|
  consChunk 288 0x8000000000101f849de4ef1a80000000000851c36cfff1c38000000000233946b378918f <|
  consChunk 288 0x800000000002bd7a80ce5b81800000000014d7ef33f5eb8e800000000008166df2a4c20b <|
  consChunk 288 0x80000000000b575f8d9b595580000000000e7c9f8558de3080000000000800255c3d17a9 <|
  consChunk 288 0x80000000000000001f8968218000000000084461f40ea1c5800000000015d4b8506c9338 <|
  0x800000000000570fc65c4d3f80000000000057a55aac2e96800000000000000001f1324a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `243` pass. -/
theorem node0243_first : firstCheck 243 node0243 = true := by
  cega

/-- The fields `13` to `24` of the node `243` pass. -/
theorem node0243_second : fieldsCheck 13 12 243 node0243 = true := by
  cega

/-- The stored value of the node `244`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0244 : ℕ :=
  consChunk 288 0x800000000000001e9a7c8abd800000000000003b06d98d487fffffffffffffbb3d59ff7a <|
  consChunk 288 0x7fffffffffffffedce515f6e800000000000000af53010c27ffffffffffffffa99bccf27 <|
  consChunk 288 0x80000000000000099e21996e7ffffffffffffffa2847dedc8000000000000010748d913c <|
  consChunk 288 0x8000000000000005c0eb0eff7ffffffffffffffa84f5d7f77fffffffffffffff55b08652 <|
  consChunk 288 0x7ffffffffffffff5b848138e7ffffffffffffffc0581424380000000000000090d3c1812 <|
  consChunk 288 0x7ffffffffffffffc108a2f8f8000000000000005e2c0e0f080000000000000005a91d9f7 <|
  consChunk 288 0x8000000000000001521aa1c17fffffffffffffff873f8a037fffffffffffffffb54f0162 <|
  consChunk 288 0x8000000000000007e2ebee6d7ffffffffffffffea5e66f24800000000000000682d9dc35 <|
  consChunk 288 0x800000000290d9f02544adc480000000038ff14db1bfdd658000000000000002472ff8cd <|
  consChunk 288 0x8000000000420917c2551a10800000000012c7198be4fe0e8000000000aa8d8121426a10 <|
  consChunk 288 0x80000000000a145d6e6aac878000000000496c467f6d73f880000000006ec518281ad33d <|
  consChunk 288 0x8000000000124e1217a704f58000000000078c0d2bcb63c48000000000161ca0b69390b0 <|
  consChunk 288 0x80000000001f73943854bcc980000000001b1c04d608823680000000001540fc10e614a2 <|
  consChunk 288 0x80000000000f707f1666adb680000000000894844527251580000000002274ba04b53034 <|
  consChunk 288 0x80000000000320e994b5740c800000000014c5189c4369b1800000000007b21a004fefe1 <|
  consChunk 288 0x80000000000b657220ade26480000000000f5ce89cd6844e800000000007f236721b2f0c <|
  consChunk 288 0x80000000000000001f9ca5078000000000083439bb4d285d800000000015efd455a121b4 <|
  0x8000000000005758fcd209a680000000000057edc81bdaae800000000000000001f22388

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `244` pass. -/
theorem node0244_first : firstCheck 244 node0244 = true := by
  cega

/-- The fields `13` to `24` of the node `244` pass. -/
theorem node0244_second : fieldsCheck 13 12 244 node0244 = true := by
  cega

/-- The stored value of the node `245`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0245 : ℕ :=
  consChunk 288 0x800000000000001e46bf5064800000000000003ad71e14297fffffffffffffbb4f630d6d <|
  consChunk 288 0x7fffffffffffffedb740d01c800000000000000b388322ac7ffffffffffffffaf287bd1f <|
  consChunk 288 0x80000000000000095606645a7ffffffffffffffa3a043878800000000000001058c7103c <|
  consChunk 288 0x8000000000000005d80a0f4d7ffffffffffffffa4a6096e87fffffffffffffffa7c40295 <|
  consChunk 288 0x7ffffffffffffff5d698bc997ffffffffffffffbfd06f18f80000000000000091c175a07 <|
  consChunk 288 0x7ffffffffffffffc45fcd1f38000000000000005ad74613080000000000000005ef13065 <|
  consChunk 288 0x8000000000000001388c6ba57fffffffffffffff37e799cb7fffffffffffffffd5fb811a <|
  consChunk 288 0x8000000000000007e040bed77ffffffffffffffe8d7d856c8000000000000006b79c5443 <|
  consChunk 288 0x80000000028fdd231486516a800000000392cbfceac1c91880000000000000024fb8c51f <|
  consChunk 288 0x800000000043e357228358a88000000000129fd1eb0f639f8000000000a78ff148f4fcd8 <|
  consChunk 288 0x800000000009dd209891062480000000004870eb1f18874f80000000006fae903586201a <|
  consChunk 288 0x8000000000133295d61647bf800000000007efd29303223c800000000014e99b9935e370 <|
  consChunk 288 0x80000000001f4b6e2d13abbc80000000001b3fe16a076225800000000015a8baf4de8a4c <|
  consChunk 288 0x80000000000ec1e85765787b800000000008daead22526ac800000000021a397063ee90b <|
  consChunk 288 0x800000000003953c413ae7e2800000000014b177c72d3cd280000000000755fd6cd5235e <|
  consChunk 288 0x80000000000b6fd6b6768d978000000000103d2d88e41765800000000007e41edb62c1c6 <|
  consChunk 288 0x80000000000000001fafa87a8000000000082155b4f9a0e2800000000015fb507a118fb6 <|
  0x80000000000057a17414e0ed800000000000583571c4699e800000000000000001f30f60

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `245` pass. -/
theorem node0245_first : firstCheck 245 node0245 = true := by
  cega

/-- The fields `13` to `24` of the node `245` pass. -/
theorem node0245_second : fieldsCheck 13 12 245 node0245 = true := by
  cega

/-- The stored value of the node `246`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0246 : ℕ :=
  consChunk 288 0x800000000000001df1d26629800000000000003aa55b21df7fffffffffffffbb63a577ed <|
  consChunk 288 0x7fffffffffffffeda1aec7ab800000000000000b7af667607ffffffffffffffb4b69d9a0 <|
  consChunk 288 0x80000000000000090d51fe077ffffffffffffffa4c3742d080000000000000103b984c1f <|
  consChunk 288 0x8000000000000005eda247177ffffffffffffffa119243b07ffffffffffffffff91ab167 <|
  consChunk 288 0x7ffffffffffffff5f759c29f7ffffffffffffffbf4f1c8cc8000000000000009285bed51 <|
  consChunk 288 0x7ffffffffffffffc7c4f7e6a800000000000000576ff5810800000000000000064020819 <|
  consChunk 288 0x80000000000000011f6e4e877ffffffffffffffee9363b777ffffffffffffffff664f08c <|
  consChunk 288 0x8000000000000007da500d737ffffffffffffffe7680e5ca8000000000000006e9bee49c <|
  consChunk 288 0x80000000028ed701df150b28800000000395a1751183dd328000000000000002568ac03e <|
  consChunk 288 0x800000000045c27151436dea8000000000128662b7b0a2dc8000000000a4955e51ea0b04 <|
  consChunk 288 0x800000000009a4f8217c38d48000000000476b85f74e746c8000000000708c1115eec38c <|
  consChunk 288 0x80000000001418198e451928800000000008629a04ddd6d9800000000013bf6be4fc054c <|
  consChunk 288 0x80000000001f2296b0b103db80000000001b576e0d7660008000000000160b0ad0797ded <|
  consChunk 288 0x80000000000e1482e7fdc6a580000000000924fd909d96aa800000000020c72b9baf28fe <|
  consChunk 288 0x80000000000419d354a76c8e8000000000149d0949388a8b80000000000702a845de829d <|
  consChunk 288 0x80000000000b763e75935cf78000000000111c01cbc12c0a800000000007d5adfeb35598 <|
  consChunk 288 0x80000000000000001fc273cf8000000000080bcac520562d800000000015f6ffe081516a <|
  0x80000000000057e9c369ef62800000000000587ceee58435800000000000000001f3f5c0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `246` pass. -/
theorem node0246_first : firstCheck 246 node0246 = true := by
  cega

/-- The fields `13` to `24` of the node `246` pass. -/
theorem node0246_second : fieldsCheck 13 12 246 node0246 = true := by
  cega

/-- The stored value of the node `247`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0247 : ℕ :=
  consChunk 288 0x800000000000001d9c33422d800000000000003a7210102c7fffffffffffffbb79a95f79 <|
  consChunk 288 0x7fffffffffffffed8dedbd12800000000000000bbc290bb47ffffffffffffffba3f50fa3 <|
  consChunk 288 0x8000000000000008c3d5eaa27ffffffffffffffa5ef55f2380000000000000101cc340f9 <|
  consChunk 288 0x800000000000000601c7fce57ffffffffffffff9da6e34f9800000000000000049d71ffc <|
  consChunk 288 0x7ffffffffffffff61a602f8c7ffffffffffffffbed3c9e098000000000000009322c3b48 <|
  consChunk 288 0x7ffffffffffffffcb358288a80000000000000053f885320800000000000000069b584f2 <|
  consChunk 288 0x800000000000000106d28a647ffffffffffffffe9b5f72368000000000000000167fa4c5 <|
  consChunk 288 0x8000000000000007d115806d7ffffffffffffffe610016a48000000000000007191fa497 <|
  consChunk 288 0x80000000028dcbf8aecd737980000000039876e3d07819b680000000000000025ba2f451 <|
  consChunk 288 0x800000000047a3c6f4b7454a80000000001279b1c2e915dc8000000000a19f57bbfb33f2 <|
  consChunk 288 0x8000000000096bc7befb4c6f8000000000465b0f68f6e34d8000000000715b0073933dfc <|
  consChunk 288 0x800000000014fe94712ca0f6800000000008e4a461a09a318000000000129e47a1210044 <|
  consChunk 288 0x80000000001ef921044b46fa80000000001b632936266d5d80000000001668182e41bb1c <|
  consChunk 288 0x80000000000d6908a7d698ca80000000000972be71ea6ad580000000001fe0ca4d7e51e0 <|
  consChunk 288 0x800000000004adeb87658b4880000000001487c93a973e75800000000006b895abe46c35 <|
  consChunk 288 0x80000000000b785f183c5f5b800000000011f7f7e6c43ab7800000000007c6b065db1944 <|
  consChunk 288 0x80000000000000001fd50868800000000007f3b4c50f4e4b800000000015e2d0cf95eb70 <|
  0x800000000000583286dff88380000000000058c4db854fc5800000000000000001f4d699

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `247` pass. -/
theorem node0247_first : firstCheck 247 node0247 = true := by
  cega

/-- The fields `13` to `24` of the node `247` pass. -/
theorem node0247_second : fieldsCheck 13 12 247 node0247 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
