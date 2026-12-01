/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0382
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3152` to `3159` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3152` to `3159`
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

* `node3152` to `node3159`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3152_first`, `_second` to `node3159_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3152`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3152 : ℕ :=
  consChunk 288 0x80000000000f0bdb8ec2feb9800000000018bf41c58a817d7ffffffffff0318c75af5f1e <|
  consChunk 288 0x800000000006836700815cf87ffffffffff6e08e0d621c247ffffffffff66fccd31940ea <|
  consChunk 288 0x7ffffffffffbb8e618fa3670800000000002362e04b4cef37ffffffffffb06c75057a0d7 <|
  consChunk 288 0x800000000001438224874ee97ffffffffffd7b8504b7552a800000000002f49c1abc7d12 <|
  consChunk 288 0x7ffffffffffe7968f324da1d7ffffffffffeb74b79ce9c54800000000001ab0faeb4429f <|
  consChunk 288 0x7fffffffffff77e3aca87254800000000001927f967c0551800000000000193a528b4d40 <|
  consChunk 288 0x7fffffffffffca8b736bc36a800000000000d812b1c21cf87fffffffffff2792a403fb9c <|
  consChunk 288 0x7fffffffffff59d69fb252037fffffffffffddb07a76c9d67ffffffffffee6327645d345 <|
  consChunk 288 0x80000097fdb3f6a1fed34c408000003f0f44818315e614b080000000000014ced7a3fc0f <|
  consChunk 288 0x800000152879657cd112e8ec80000017257b82822fabe9148000003b2f8773184a485b30 <|
  consChunk 288 0x80000001349b5d6667cfd7c58000000643e5362780fe6bce8000000afaadf5e6982bb08a <|
  consChunk 288 0x800000019ae590e71dc58dd0800000023b6640532497a3bd80000004b7e97daf8d1148f5 <|
  consChunk 288 0x800000006c3e76b9c7c1ae4780000000bbc163979d1b9caa800000006ab60562eef5a7dd <|
  consChunk 288 0x800000009f752e27e1dcb07e8000000000e3a92cc904ba9b8000000095606d532de7db7c <|
  consChunk 288 0x800000002ed52e98baacc7098000000030895e410c96723480000000143107a73f50c447 <|
  consChunk 288 0x800000000115731a3a2d32c4800000004d2834f897e137b28000000003201eabedb3cf5e <|
  consChunk 288 0x80000000000017b00d245611800000000082191c2fca9c80800000001deb6992c07a21bb <|
  0x80000000005b6662dde4345380000000005d1c55d3baed06800000000000000461b322d3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3152` pass. -/
theorem node3152_first : firstCheck 3152 node3152 = true := by
  cega

/-- The fields `13` to `24` of the node `3152` pass. -/
theorem node3152_second : fieldsCheck 13 12 3152 node3152 = true := by
  cega

/-- The stored value of the node `3153`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3153 : ℕ :=
  consChunk 288 0x80000000000ea205908f95b8800000000017ff752e221b907ffffffffff0b707a6623985 <|
  consChunk 288 0x80000000000656f74621c7857ffffffffff72563947d67067ffffffffff6b4b43e6b0376 <|
  consChunk 288 0x7ffffffffffbd6ada83e26de80000000000226f86cd522777ffffffffffb2da6979a317a <|
  consChunk 288 0x8000000000013cd5909eb6af7ffffffffffd8fa41ce75a68800000000002def24d8d722b <|
  consChunk 288 0x7ffffffffffe86595ddf775b7ffffffffffec015a9e6f9448000000000019f9cd182315f <|
  consChunk 288 0x7fffffffffff7aa9f4285a8f800000000001878f2a24a6c98000000000001812516df8ab <|
  consChunk 288 0x7fffffffffffcc3d3cf4789d800000000000d13e386dc78f7fffffffffff2d1a3b9336a1 <|
  consChunk 288 0x7fffffffffff5d8b56b820e77fffffffffffdec9556201b47ffffffffffeee9be1e7e71c <|
  consChunk 288 0x800000942747cf5e555bcb008000003d5a5a8824923c6dc0800000000000141a54fbf04f <|
  consChunk 288 0x80000014a0c70ba5056b1a40800000169ab32d4556857a6c80000039d4cde63805aa1060 <|
  consChunk 288 0x800000012e2803593868bbb68000000618a77f581a03c78f8000000abea2736485ad2ec0 <|
  consChunk 288 0x800000018f88f3a242c2d6d2800000022d8af7e130178dbe800000049d81475e4e798334 <|
  consChunk 288 0x8000000069e5df4e4ee2cf1580000000b7e4f8b50a09d2e5800000006935883904e8056f <|
  consChunk 288 0x800000009c0809418427d2928000000000d9eb3469a0a5388000000090aa91598394698e <|
  consChunk 288 0x800000002d83293fc90ba89b800000002f87db44f5ec6bfb8000000013f45910d113365d <|
  consChunk 288 0x80000000010e74475a32bb4e800000004b2c70e4bdcb0b5980000000030c4eb459325533 <|
  consChunk 288 0x80000000000017081e14db2880000000007c5c0e5d8380fc800000001d7c7b0a31b7ea1e <|
  0x80000000005945adf59be87080000000005af51bab00712380000000000000044c154803

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3153` pass. -/
theorem node3153_first : firstCheck 3153 node3153 = true := by
  cega

/-- The fields `13` to `24` of the node `3153` pass. -/
theorem node3153_second : fieldsCheck 13 12 3153 node3153 = true := by
  cega

/-- The stored value of the node `3154`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3154 : ℕ :=
  consChunk 288 0x80000000000e379ed4c7b9de8000000000173fc1ed187efe7ffffffffff13b9a7324a939 <|
  consChunk 288 0x8000000000062a364db952017ffffffffff76a4e9bf2455d7ffffffffff6f9e2fb775bab <|
  consChunk 288 0x7ffffffffffbf4a4bc28f2c9800000000002179fe8e7cd267ffffffffffb547c4de014db <|
  consChunk 288 0x80000000000135f25e15d6df7ffffffffffda3bdb445c005800000000002c93eacfbd309 <|
  consChunk 288 0x7ffffffffffe9337461ba6ee7ffffffffffec8f1de45e04d800000000001942096ab52e5 <|
  consChunk 288 0x7fffffffffff7d84909ff3b08000000000017c855b342d5980000000000016f7f513098f <|
  consChunk 288 0x7fffffffffffcde9572d9b0c800000000000ca7bed32e63c7fffffffffff32b042aa64dd <|
  consChunk 288 0x7fffffffffff61482c4acd347fffffffffffdfde34b7bfb57ffffffffffef712e42d78b3 <|
  consChunk 288 0x800000904b501961447ded008000003ba49897c0f1add490800000000000136327b4d2be <|
  consChunk 288 0x8000001418523e455a830090800000160ed457cce0d02414800000387740a8c5b2ac7f48 <|
  consChunk 288 0x8000000127984dabe73bb85e80000005ed55876068868bc28000000a81ef346fbf6b580e <|
  consChunk 288 0x800000018420eb69cef7a519800000021fa4c970a891fabf8000000482c9b45a3ff53496 <|
  consChunk 288 0x800000006785b3281dd75b0580000000b403c5e0d41ad49c8000000067a4ae8bd77d6090 <|
  consChunk 288 0x80000000988b11ece3a8e9828000000000d0cc28f19b46c1800000008bfa83311644ce07 <|
  consChunk 288 0x800000002c368110d0bae746800000002e835148193af5748000000013b44ba327994916 <|
  consChunk 288 0x800000000107c29afb9c2277800000004928c52757114f698000000002f8afaffb244e3e <|
  consChunk 288 0x8000000000001665e429810f8000000000768efccbe5cc34800000001d0cdbdd320fdeb8 <|
  0x8000000000572755f4b75f01800000000058d03d38f8facb8000000000000004369fe78c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3154` pass. -/
theorem node3154_first : firstCheck 3154 node3154 = true := by
  cega

/-- The fields `13` to `24` of the node `3154` pass. -/
theorem node3154_second : fieldsCheck 13 12 3154 node3154 = true := by
  cega

/-- The stored value of the node `3155`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3155 : ℕ :=
  consChunk 288 0x80000000000dccf04e65cb23800000000016809bac405be47ffffffffff1bf01d0de1365 <|
  consChunk 288 0x800000000005fd43d0937ef07ffffffffff7af23d9dc2e297ffffffffff73f2aabc5e6fe <|
  consChunk 288 0x7ffffffffffc12b6995562d3800000000002082feb45fd237ffffffffffb7b3110b0b7f1 <|
  consChunk 288 0x8000000000012edfd0163fe97ffffffffffdb7c59ff1b1ad800000000002b38f12b3c21b <|
  consChunk 288 0x7ffffffffffe9ffb62a8ccc37ffffffffffed1d9a549568780000000000188a208e9ebef <|
  consChunk 288 0x7fffffffffff80711d45f4a6800000000001716a572ed4e880000000000015ead2066792 <|
  consChunk 288 0x7fffffffffffcf8f8b30128f800000000000c3ced2a96af17fffffffffff3850739d3d48 <|
  consChunk 288 0x7fffffffffff650b05e7990c7fffffffffffe0ee5e6d8e6e7ffffffffffeff912336cb35 <|
  consChunk 288 0x8000008c6bbc1a954e78418080000039eee28c9633e8af6080000000000012aa15bbfc7c <|
  consChunk 288 0x800000138f5d9ead987be7dc80000015822267defe00e7a8800000371785e659d31b4fe8 <|
  consChunk 288 0x8000000120efa491cb98666c80000005c203d731e481e6788000000a44b136ddf57405c2 <|
  consChunk 288 0x8000000178b371e13645199c8000000211b9f247b33641a18000000467cff0b0c4b3ca9a <|
  consChunk 288 0x80000000651f1e217838bb8880000000b01f377f0b64866e80000000660424a0766e5f00 <|
  consChunk 288 0x8000000095002c5c771cc8858000000000c84437a07d405680000000875298a416918dba <|
  consChunk 288 0x800000002aef9356043f747f800000002d7c3bee3a2c54e9800000001370eb9d539363a8 <|
  consChunk 288 0x80000000010160c9bc79bf5780000000471e87fc6ed1e9c68000000002e53e3951b7fa5d <|
  consChunk 288 0x80000000000015c92e33470d800000000070b95b168af764800000001c9c8efab85acab4 <|
  0x8000000000550bd44dd07cc9800000000056ae354970fd5580000000000000042154ad3d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3155` pass. -/
theorem node3155_first : firstCheck 3155 node3155 = true := by
  cega

/-- The fields `13` to `24` of the node `3155` pass. -/
theorem node3155_second : fieldsCheck 13 12 3155 node3155 = true := by
  cega

/-- The stored value of the node `3156`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3156 : ℕ :=
  consChunk 288 0x80000000000d623e8ae596c7800000000015c26e49a6b4967ffffffffff240fffb963a3b <|
  consChunk 288 0x800000000005d03daec5d5ca7ffffffffff7f3bad494e95e7ffffffffff7845fcbb7d9bf <|
  consChunk 288 0x7ffffffffffc30cfbbd338f1800000000001f8b342f3964a7ffffffffffba1af15cb1a2a <|
  consChunk 288 0x80000000000127a4e10ae1697ffffffffffdcbb087aa1e0a8000000000029df0715650c0 <|
  consChunk 288 0x7ffffffffffeac9efb22c9617ffffffffffedac6eb6625368000000000017d27c13b1cb1 <|
  consChunk 288 0x7fffffffffff836d462822e18000000000016645da934ea680000000000014ea76d12f27 <|
  consChunk 288 0x7fffffffffffd12fa7e39250800000000000bd399f774b817fffffffffff3df6c5ca6315 <|
  consChunk 288 0x7fffffffffff68d1e7deb4427fffffffffffe1f930f0056b7fffffffffff0810a09c0706 <|
  consChunk 288 0x800000888a72119a489fb9e0800000383a14a3c1c63d604880000000000011efde46915d <|
  consChunk 288 0x80000013062aa203e82a439080000014f4e02169ae32a97880000035b64213a8571b0fc0 <|
  consChunk 288 0x800000011a317c6b58d76b418000000596c67310d4c6c1138000000a07056638a665c6ee <|
  consChunk 288 0x800000016d465c98ea4169918000000203d090e8636e5e88800000044ca11db8a064922e <|
  consChunk 288 0x8000000062b34cc45082a74380000000ac38b4916ba11152800000006454a9c698789550 <|
  consChunk 288 0x8000000091694359a280a6248000000000c04b83119e34888000000082b50be1195183a1 <|
  consChunk 288 0x8000000029aeb3253a9f62c8800000002c731731d6598d1280000000132a49451902be98 <|
  consChunk 288 0x8000000000fb50f69146c4ef80000000450f1076373d4f238000000002d1f716e2710063 <|
  consChunk 288 0x8000000000001531cb1f83ab80000000006ae2856be8328a800000001c2b97a3e92fbe00 <|
  0x800000000052f39ce5b6a9c08000000000548f79096b3cc080000000000000040c352e3c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3156` pass. -/
theorem node3156_first : firstCheck 3156 node3156 = true := by
  cega

/-- The fields `13` to `24` of the node `3156` pass. -/
theorem node3156_second : fieldsCheck 13 12 3156 node3156 = true := by
  cega

/-- The stored value of the node `3157`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3157 : ℕ :=
  consChunk 288 0x80000000000cf7c9bd1688f3800000000015059df5c933707ffffffffff2c15c5345c73a <|
  consChunk 288 0x800000000005a33ff289ebb97ffffffffff837edd8586ab07ffffffffff7c959ab850068 <|
  consChunk 288 0x7ffffffffffc4eddd467f6e4800000000001e9341c42cf9d7ffffffffffbc7e2245afe8c <|
  consChunk 288 0x800000000001204840b018357ffffffffffddf73e21db826800000000002886ed7b28eb4 <|
  consChunk 288 0x7ffffffffffeb91be47a88bd7ffffffffffee3b3facc9d6e80000000000171b7e8a05766 <|
  consChunk 288 0x7fffffffffff8676c90dcbc68000000000015b1f30ed878980000000000013f66d036c1e <|
  consChunk 288 0x7fffffffffffd2c9818075b7800000000000b6bec16e03ad7fffffffffff439f6d883da1 <|
  consChunk 288 0x7fffffffffff6c9af48d3ec97fffffffffffe2fe2227abaa7fffffffffff108bb9855af6 <|
  consChunk 288 0x80000084a94caf592c1c56e0800000368702a460d26c4138800000000000113539298bda <|
  consChunk 288 0x800000127cf93d429b778e3080000014674f41a6897f7980800000345417107bbcef4270 <|
  consChunk 288 0x8000000113614fbb016ce420800000056bb0c0fc350e73ff80000009c9086e66fec095dc <|
  consChunk 288 0x8000000161df5624b143a26380000001f5ee9bbb2689625e80000004314a3eb0546bd455 <|
  consChunk 288 0x8000000060436a7b6ebc717580000000a8519c7211d68a458000000062970e31685e0f09 <|
  consChunk 288 0x800000008dc8450cf7e775158000000000b8da2fee925173800000007e23f92beceabab6 <|
  consChunk 288 0x80000000287429504bae5753800000002b685e9a104e6f858000000012e078ace3507362 <|
  consChunk 288 0x8000000000f594b5ee07a24f8000000042fbb437e81c9b168000000002bed74936147a13 <|
  consChunk 288 0x800000000000149f8a27d82580000000006511b236f5508d800000001bb9f9690ca395ce <|
  0x800000000050df1d85e03fe680000000005274777e2d55648000000000000003f742e6a5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3157` pass. -/
theorem node3157_first : firstCheck 3157 node3157 = true := by
  cega

/-- The fields `13` to `24` of the node `3157` pass. -/
theorem node3157_second : fieldsCheck 13 12 3157 node3157 = true := by
  cega

/-- The stored value of the node `3158`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3158 : ℕ :=
  consChunk 288 0x80000000000c8dcdcbec787e8000000000144a8758ab514b7ffffffffff33fe335a1f06e <|
  consChunk 288 0x8000000000057664d5513dbf7ffffffffff87b99eab2f7057ffffffffff80df2658c8f4f <|
  consChunk 288 0x7ffffffffffc6ccfc4cdaef5800000000001d9bc021644957ffffffffffbedb78d0fffb2 <|
  consChunk 288 0x80000000000118d05282b80b7ffffffffffdf305f0b98c0c800000000002731574a28376 <|
  consChunk 288 0x7ffffffffffec56c7d39980c7ffffffffffeec9b7aa1ba8180000000000166583a286088 <|
  consChunk 288 0x7fffffffffff898b764b9ade8000000000014ffd355efb81800000000000130e3a43667c <|
  consChunk 288 0x7fffffffffffd45cf10903e7800000000000b06060ad81887fffffffffff4946dbc89403 <|
  consChunk 288 0x7fffffffffff70646b8ea8bc7fffffffffffe3fcbe620e877fffffffffff18fd265a9453 <|
  consChunk 288 0x80000080ca18ce817e26d10080000034d677238a1d614118800000000000107ad64f4cfa <|
  consChunk 288 0x80000011f407981edaedfddc80000013d9b021d623bf64a080000032f1a359c91ca2c930 <|
  consChunk 288 0x800000010c82994fa708ca288000000540d57168a7f9a04c800000098ad6912f61bbe3ca <|
  consChunk 288 0x800000015683d7cc9360c03780000001e819d8627a369a068000000415d8268d0218c404 <|
  consChunk 288 0x800000005dd09fe160a2f1d680000000a46b44b4fe3dcb708000000060cc30c1c20aa879 <|
  consChunk 288 0x800000008a1f1fe8c2ba39108000000000b1e870f2a806438000000079a15cda0630e9de <|
  consChunk 288 0x80000000274034625b85fec7800000002a5c8c7d467434d88000000012939175f1b5e79f <|
  consChunk 288 0x8000000000f02d12d7a9b9c78000000040e5c54feff4e5178000000002abdc18d60543f4 <|
  consChunk 288 0x80000000000014123afdbd6580000000005f4de455d0f20f800000001b47b824fc1b2c26 <|
  0x80000000004ecebc947256ec8000000000505d983706f4318000000000000003e27f3de8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3158` pass. -/
theorem node3158_first : firstCheck 3158 node3158 = true := by
  cega

/-- The fields `13` to `24` of the node `3158` pass. -/
theorem node3158_second : fieldsCheck 13 12 3158 node3158 = true := by
  cega

/-- The stored value of the node `3159`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3159 : ℕ :=
  consChunk 288 0x80000000000c248264a56478800000000013917fbd17dded7ffffffffff3bc65d5b7f50e <|
  consChunk 288 0x80000000000549c4c64c9aae7ffffffffff8be9ebc1d2ec27ffffffffff85206d245a9fd <|
  consChunk 288 0x7ffffffffffc8a959b2ab097800000000001ca53dfa0f50d7ffffffffffc131e2141aaaf <|
  consChunk 288 0x80000000000111432c78603f7ffffffffffe065dbb1eb54d8000000000025dee9b7616b2 <|
  consChunk 288 0x7ffffffffffed18ba9955a557ffffffffffef5786dd729718000000000015b0e05348e46 <|
  consChunk 288 0x7fffffffffff8ca93191b25880000000000144e653867181800000000000123161692f12 <|
  consChunk 288 0x7fffffffffffd5e9d3b780c7800000000000aa2062c8a9677fffffffffff4ee9bd782897 <|
  consChunk 288 0x7fffffffffff742ca8e288a97fffffffffffe4f4a7185c2b7fffffffffff215ffa1e9b13 <|
  consChunk 288 0x8000007cee936f13ff4a66a0800000332932e2103c6042c08000000000000fc15d416eac <|
  consChunk 288 0x800000116b91c7ae4a862d24800000134c4163788cbaa6e4800000318f814d25f9f8d788 <|
  consChunk 288 0x800000010598ceb5460342918000000516466ae77ce7423e800000094c8b7f64164b493e <|
  consChunk 288 0x800000014b3923e751ab2c8f80000001da57d4195a044c0880000003fa5767401eff18d0 <|
  consChunk 288 0x800000005b5c112e0d6eaf2f80000000a086f756593ea5ed800000005ef4fcd189b011ee <|
  consChunk 288 0x80000000866fbfbc7569dda18000000000ab6e91fe2142d780000000752f11a863c74587 <|
  consChunk 288 0x80000000261308b45f63c6548000000029501951f0ca8951800000001243ae94a2717e6a <|
  consChunk 288 0x8000000000eb1a95730833a5800000003ece90320fdaf208800000000299032355429801 <|
  consChunk 288 0x8000000000001389adf1ccc28000000000599ddd3cf9531b800000001ad4d7fcf840937e <|
  0x80000000004cc2db5b38872280000000004e4b3d993e95e18000000000000003cdeb8632

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3159` pass. -/
theorem node3159_first : firstCheck 3159 node3159 = true := by
  cega

/-- The fields `13` to `24` of the node `3159` pass. -/
theorem node3159_second : fieldsCheck 13 12 3159 node3159 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
