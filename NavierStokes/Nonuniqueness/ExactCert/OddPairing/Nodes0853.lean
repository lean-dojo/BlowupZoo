/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0841
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6824` to `6831` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6824` to `6831`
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

* `node6824` to `node6831`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6824_first`, `_second` to `node6831_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6824`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6824 : ℕ :=
  consChunk 288 0x7ffffffffffffec1638aa5db7ffffffffffffd4c53eee7f1800000000000008ab82e74ef <|
  consChunk 288 0x7fffffffffffff34f95deab980000000000000b59244e817800000000000013872a9626c <|
  consChunk 288 0x800000000000007686ce68bc7fffffffffffffab536db219800000000000006234f0b82b <|
  consChunk 288 0x7fffffffffffffd82a2cdb1280000000000000471519bc497fffffffffffffbc7d6f916b <|
  consChunk 288 0x800000000000003712c76d728000000000000021513515b67fffffffffffffe4986a1564 <|
  consChunk 288 0x800000000000000379d0a78c7fffffffffffffe0d785872f7fffffffffffffff4843961a <|
  consChunk 288 0x80000000000000087b2d33fa7fffffffffffffdcfcc7f27e8000000000000015faed86bd <|
  consChunk 288 0x8000000000000017e8f6835a8000000000000004e872d9cb8000000000000012c45341f7 <|
  consChunk 288 0x800000000475fed527ed710b80000000007438625650ee4980000000000000034ff7336a <|
  consChunk 288 0x80000000006649ed107ab4d88000000000d4c65a3e8d5cdf80000000011f66a51e188024 <|
  consChunk 288 0x80000000000b0f8f1b4a8aa0800000000023ae0f162b1717800000000056025627e8b4d3 <|
  consChunk 288 0x80000000000b0a9476d1570080000000000e63e4519d0f6480000000001ee0ee6ab54a8c <|
  consChunk 288 0x8000000000029c544bb1c9a9800000000004d09116da859280000000000279e316909e82 <|
  consChunk 288 0x800000000002e0eccf0280898000000000002ac1131f8ce280000000000531ec8fbf6ba4 <|
  consChunk 288 0x800000000001e14663fbdc1c8000000000016092262a4c23800000000000aaeedf7fd457 <|
  consChunk 288 0x8000000000000f598e59047980000000000183bad677e004800000000000215dd8f75f0d <|
  consChunk 288 0x800000000000000fd5c3013480000000000016805cb76178800000000000fce72183f042 <|
  0x80000000000119141f44b4a58000000000008f8c048116e980000000000000003ccf54de

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6824` pass. -/
theorem node6824_first : firstCheck 6824 node6824 = true := by
  cega

/-- The fields `13` to `24` of the node `6824` pass. -/
theorem node6824_second : fieldsCheck 13 12 6824 node6824 = true := by
  cega

/-- The stored value of the node `6825`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6825 : ℕ :=
  consChunk 288 0x7ffffffffffffebdc1aa986f7ffffffffffffd435f38a416800000000000008c47e45d9b <|
  consChunk 288 0x7fffffffffffff325155c77480000000000000b79ddbea04800000000000013c86b2fa77 <|
  consChunk 288 0x8000000000000078078dd2107fffffffffffffaa0bb7b21980000000000000633cc6e533 <|
  consChunk 288 0x7fffffffffffffd78080e4a98000000000000047f04675a37fffffffffffffbbb3234c05 <|
  consChunk 288 0x8000000000000037ce0508568000000000000021c0c1e4827fffffffffffffe4624ba3a6 <|
  consChunk 288 0x80000000000000036de526287fffffffffffffe0737ae1047fffffffffffffff5ac69c78 <|
  consChunk 288 0x8000000000000008913592697fffffffffffffdc816773eb80000000000000163f1336ea <|
  consChunk 288 0x800000000000001839f2f0ac800000000000000501de92ff8000000000000012f8add9c3 <|
  consChunk 288 0x800000000484bf4b388f4e648000000000760f0786c513dd80000000000000036585af45 <|
  consChunk 288 0x800000000067a5652e258eac8000000000d7762e98a2edfe8000000001232c33fb05d6e5 <|
  consChunk 288 0x80000000000b350f7236e86e80000000002429e39989e94c800000000057170e285d8cf5 <|
  consChunk 288 0x80000000000b2d92daa6a33b80000000000e954ad9e8f17a80000000001f442e8e32ae45 <|
  consChunk 288 0x800000000002a4d7dfca4d4c800000000004e33b7a78eb38800000000002834f214c9617 <|
  consChunk 288 0x800000000002eae1103cabb28000000000002bdc8f18863380000000000541949a7214a9 <|
  consChunk 288 0x800000000001e6cbbc8588fd800000000001651a5ea682c9800000000000ae29896d3f0e <|
  consChunk 288 0x8000000000000fc5bf6b537f80000000000189585afc1e1480000000000021dac5008ae9 <|
  consChunk 288 0x800000000000001023f51d8280000000000017321551e3a9800000000000ffc5ab512a03 <|
  0x8000000000011a1e285d1e7e80000000000090a8094f609c80000000000000003cf81cbc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6825` pass. -/
theorem node6825_first : firstCheck 6825 node6825 = true := by
  cega

/-- The fields `13` to `24` of the node `6825` pass. -/
theorem node6825_second : fieldsCheck 13 12 6825 node6825 = true := by
  cega

/-- The stored value of the node `6826`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6826 : ℕ :=
  consChunk 288 0x7ffffffffffffeba15411db77ffffffffffffd3a4f2f125e800000000000008ddda28ce0 <|
  consChunk 288 0x7fffffffffffff2fa0a2add280000000000000b9afd081938000000000000140a801df6f <|
  consChunk 288 0x80000000000000798d06ee6a7fffffffffffffa8bf909bd18000000000000064485ab6f1 <|
  consChunk 288 0x7fffffffffffffd6d3156efc8000000000000048cd365c817fffffffffffffbae53891e9 <|
  consChunk 288 0x80000000000000388ad5faad800000000000002231d8aab77fffffffffffffe42ae6470c <|
  consChunk 288 0x8000000000000003623f372f7fffffffffffffe00d58bff97fffffffffffffff6e804f1c <|
  consChunk 288 0x8000000000000008a6819ab77fffffffffffffdc051d219e80000000000000168427971b <|
  consChunk 288 0x80000000000000188b61a14780000000000000051bd70dac80000000000000132e5cc58b <|
  consChunk 288 0x800000000493b66a9cf1463a800000000077f01af2500aac80000000000000037b6fa445 <|
  consChunk 288 0x800000000069077fb7763de48000000000da307f283e9e1680000000012702de6877dbbf <|
  consChunk 288 0x80000000000b5afdd15566e7800000000024a8633c543853800000000058302a633e5bf1 <|
  consChunk 288 0x80000000000b51277dd7229180000000000ec7d530514aa780000000001fa928f4bce841 <|
  consChunk 288 0x800000000002ad798051c8bb800000000004f66182a483688000000000028cf59f40f684 <|
  consChunk 288 0x800000000002f50e99d1d6838000000000002cffb0a54f698000000000055169a2cfc6a0 <|
  consChunk 288 0x800000000001ec5a0cd9c0b180000000000169b38eeefa4e800000000000b17b5fc5d5fd <|
  consChunk 288 0x8000000000001035316af78c8000000000018f1761bed16f8000000000002257de71caa1 <|
  consChunk 288 0x800000000000001073d9394b80000000000017e7ebf46d6980000000000102a71cb2c9b4 <|
  0x8000000000011b295ef7da0c80000000000091c6aad2a06480000000000000003d2146df

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6826` pass. -/
theorem node6826_first : firstCheck 6826 node6826 = true := by
  cega

/-- The fields `13` to `24` of the node `6826` pass. -/
theorem node6826_second : fieldsCheck 13 12 6826 node6826 = true := by
  cega

/-- The stored value of the node `6827`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6827 : ℕ :=
  consChunk 288 0x7ffffffffffffeb65ec3130d7ffffffffffffd31243021a5800000000000008f79025e8b <|
  consChunk 288 0x7fffffffffffff2ce79d9a8180000000000000bbc7c047988000000000000144d63917ac <|
  consChunk 288 0x800000000000007b16e788bc7fffffffffffffa76f0b33978000000000000065575a2cfb <|
  consChunk 288 0x7fffffffffffffd621f76f6e8000000000000049aba1764b7fffffffffffffba13eb371c <|
  consChunk 288 0x80000000000000394907ef978000000000000022a4815f037fffffffffffffe3f26a4d8c <|
  consChunk 288 0x800000000000000356bd13027fffffffffffffdfa52b9c067fffffffffffffff8368df8f <|
  consChunk 288 0x8000000000000008bb1925e77fffffffffffffdb880b23988000000000000016ca2ee498 <|
  consChunk 288 0x8000000000000018dd37691180000000000000053674f22480000000000000136556b250 <|
  consChunk 288 0x8000000004a2e327eaf4f31b800000000079db620dc8d19f800000000000000391aa2ef1 <|
  consChunk 288 0x80000000006a6fea29700d7a8000000000dcf4ba6b862a3480000000012aea0e781f1d54 <|
  consChunk 288 0x80000000000b8150c6ee607d8000000000252962a553496a8000000000594d54035cee46 <|
  consChunk 288 0x80000000000b753e3a3c477780000000000efb6b089befc08000000000200fb0c7bcbdbd <|
  consChunk 288 0x800000000002b63a17b485d480000000000509fa80620b1780000000000296d25eb46da1 <|
  consChunk 288 0x800000000002ff727247c5bb8000000000002e2b55803e0a800000000005616118e4ab86 <|
  consChunk 288 0x800000000001f1ed0af752368000000000016e5e3fabe7de800000000000b4e2a67d6120 <|
  consChunk 288 0x80000000000010a86113f1e480000000000194f6bdbbb6ab80000000000022d5b7e855ba <|
  consChunk 288 0x8000000000000010c579f11d80000000000018a23c564682800000000001058a91fcc8e0 <|
  0x8000000000011c35e8f33c7480000000000092e81eeaf39480000000000000003d4ac130

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6827` pass. -/
theorem node6827_first : firstCheck 6827 node6827 = true := by
  cega

/-- The fields `13` to `24` of the node `6827` pass. -/
theorem node6827_second : fieldsCheck 13 12 6827 node6827 = true := by
  cega

/-- The stored value of the node `6828`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6828 : ℕ :=
  consChunk 288 0x7ffffffffffffeb29edaff807ffffffffffffd27ded3c88c8000000000000091196c4f8b <|
  consChunk 288 0x7fffffffffffff2a26caef7e80000000000000bde51b8631800000000000014910ca1fec <|
  consChunk 288 0x800000000000007ca4b905ec7fffffffffffffa61a4856868000000000000066694d872e <|
  consChunk 288 0x7fffffffffffffd56d42d542800000000000004a8b24bc727fffffffffffffb93f95f676 <|
  consChunk 288 0x800000000000003a0854bda3800000000000002318c537f17fffffffffffffe3b91d50a1 <|
  consChunk 288 0x80000000000000034b2f3d657fffffffffffffdf3b09a7007fffffffffffffff99705c3e <|
  consChunk 288 0x8000000000000008cf0b0d2d7fffffffffffffdb0a61242b8000000000000017112e95b2 <|
  consChunk 288 0x80000000000000192f65c0d5800000000000000551d8d0ad80000000000000139d8bb7c9 <|
  consChunk 288 0x8000000004b243bbe5c8f0e580000000007bd07f767870a88000000000000003a823afd3 <|
  consChunk 288 0x80000000006bde2412cd7ab58000000000dfc2068d7ef31580000000012ee0d2bb25527b <|
  consChunk 288 0x80000000000ba7facc3a0449800000000025ac9f696650d380000000005a6e0bfd25105e <|
  consChunk 288 0x80000000000b99ba45d990c480000000000f2fe7f9cf008f80000000002077850110eb8c <|
  consChunk 288 0x800000000002bf1ab93d1af68000000000051df90d0d1f6e800000000002a0deeea90daa <|
  consChunk 288 0x8000000000030a07e4e9d5088000000000002f6096acff3d800000000005716c312bfa49 <|
  consChunk 288 0x800000000001f77ebe768818800000000001731b11646983800000000000b85ca1a4336f <|
  consChunk 288 0x800000000000111fefb2498e8000000000019af469e2873980000000000023551f30893b <|
  consChunk 288 0x800000000000001118e22c30800000000000196167542eb9800000000001086ed51e6689 <|
  0x8000000000011d4367627aa6800000000000940bfe2f5bc280000000000000003d74bb57

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6828` pass. -/
theorem node6828_first : firstCheck 6828 node6828 = true := by
  cega

/-- The fields `13` to `24` of the node `6828` pass. -/
theorem node6828_second : fieldsCheck 13 12 6828 node6828 = true := by
  cega

/-- The stored value of the node `6829`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6829 : ℕ :=
  consChunk 288 0x7ffffffffffffeaed6432b147ffffffffffffd1e7fc5e7108000000000000092be3ca739 <|
  consChunk 288 0x7fffffffffffff275ebcc02d80000000000000c00744eed9800000000000014d5716c79e <|
  consChunk 288 0x800000000000007e35f918ac7fffffffffffffa4c16da9d680000000000000677db1f54c <|
  consChunk 288 0x7fffffffffffffd4b5175378800000000000004b6b53927f7fffffffffffffb8689c4acf <|
  consChunk 288 0x800000000000003ac86f2f7580000000000000238eae18f17fffffffffffffe37f4aea4f <|
  consChunk 288 0x80000000000000033f62615b7fffffffffffffdecf0ba62d7fffffffffffffffb0849899 <|
  consChunk 288 0x8000000000000008e267fb697fffffffffffffda8c5389c98000000000000017592cd8df <|
  consChunk 288 0x800000000000001981dcf60e80000000000000056e25d21a8000000000000013d6ea35b1 <|
  consChunk 288 0x8000000004c1d6288a1ca7a280000000007dcf17057322918000000000000003bec82911 <|
  consChunk 288 0x80000000006d51a152ff039a8000000000e2977565a76373800000000132e6237bc6fb3a <|
  consChunk 288 0x80000000000bceed280dac0d80000000002631d1254e9d1a80000000005b91c8097b17b5 <|
  consChunk 288 0x80000000000bbe7c53f42ef380000000000f652478af5714800000000020e05ef036e7c0 <|
  consChunk 288 0x800000000002c81c882dc1f9800000000005324e8a22f68e800000000002ab1447149c23 <|
  consChunk 288 0x80000000000314c9cd9bebb180000000000030a09b93e9b5800000000005817adf8dd86c <|
  consChunk 288 0x800000000001fd08b0d6ec4180000000000177eaac872add800000000000bbe64f30c220 <|
  consChunk 288 0x800000000000119c8937298b800000000001a10e2ac0012480000000000023d6f2392f3d <|
  consChunk 288 0x80000000000000116e1d1ea38000000000001a25ce369fdb8000000000010b5297e06383 <|
  0x8000000000011e524f7ddc778000000000009532c92945d680000000000000003d9f044e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6829` pass. -/
theorem node6829_first : firstCheck 6829 node6829 = true := by
  cega

/-- The fields `13` to `24` of the node `6829` pass. -/
theorem node6829_second : fieldsCheck 13 12 6829 node6829 = true := by
  cega

/-- The stored value of the node `6830`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6830 : ℕ :=
  consChunk 288 0x7ffffffffffffeab059c1f987ffffffffffffd15079b97e4800000000000009466eb0a2c <|
  consChunk 288 0x7fffffffffffff248ff1c97c80000000000000c22db4785c8000000000000151a896d89f <|
  consChunk 288 0x800000000000007fca3542297fffffffffffffa3649afcdf80000000000000689416dcd2 <|
  consChunk 288 0x7fffffffffffffd3f98c0e33800000000000004c4bcb748d7fffffffffffffb78f522347 <|
  consChunk 288 0x800000000000003b891183f980000000000000240645d92a7fffffffffffffe345340987 <|
  consChunk 288 0x8000000000000003332a0c617fffffffffffffde614529457fffffffffffffffc897b77e <|
  consChunk 288 0x8000000000000008f53cc8447fffffffffffffda0e117e7e8000000000000017a22fe339 <|
  consChunk 288 0x8000000000000019d48ea90480000000000000058b7bd0148000000000000014116411a7 <|
  consChunk 288 0x8000000004d198cc2415fa5180000000007fd6f2bf27e9ec8000000000000003d586404b <|
  consChunk 288 0x80000000006ec9ef96c10c278000000000e5743d9d36325d800000000136f92e4e9038f2 <|
  consChunk 288 0x80000000000bf61b206c90dc800000000026b8bc3f7ed23a80000000005cb8127715d5c4 <|
  consChunk 288 0x80000000000be369545259e980000000000f9affb0072f8f8000000000214a022e40a036 <|
  consChunk 288 0x800000000002d1409bf62c8480000000000546eefa891722800000000002b56c9aa4e002 <|
  consChunk 288 0x8000000000031fb404766dac80000000000031ec69c9cd95800000000005917f2209687c <|
  consChunk 288 0x80000000000202853e08e9458000000000017ccdaf99b4e9800000000000bf7d3577cc6d <|
  consChunk 288 0x800000000000121ec81f2a2b800000000001a7423ff0f21c800000000000245bf09e384b <|
  consChunk 288 0x8000000000000011c5364bd78000000000001aefce45c6118000000000010e34b4230db9 <|
  0x8000000000011f625f093099800000000000965c48f6761480000000000000003dc9b787

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6830` pass. -/
theorem node6830_first : firstCheck 6830 node6830 = true := by
  cega

/-- The fields `13` to `24` of the node `6830` pass. -/
theorem node6830_second : fieldsCheck 13 12 6830 node6830 = true := by
  cega

/-- The stored value of the node `6831`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6831 : ℕ :=
  consChunk 288 0x7ffffffffffffea72d488d647ffffffffffffd0b76ad35ac8000000000000096132c68f5 <|
  consChunk 288 0x7fffffffffffff21bab83eb080000000000000c45815db4d800000000000015604f960ff <|
  consChunk 288 0x800000000000008161232a2d7fffffffffffffa203e0aacf8000000000000069ac37623f <|
  consChunk 288 0x7fffffffffffffd33aa4d623800000000000004d2c4599bc7fffffffffffffb6b3e6b1b5 <|
  consChunk 288 0x800000000000003c4a0a7f4580000000000000247f958bef7fffffffffffffe30b007d80 <|
  consChunk 288 0x80000000000000032669f9fe7fffffffffffffddf1bdcc027fffffffffffffffe1a5edd3 <|
  consChunk 288 0x8000000000000009078d94197fffffffffffffd98fbbf1708000000000000017ec3d34c5 <|
  consChunk 288 0x800000000000001a27700bff8000000000000005a9f21ad080000000000000144cf33658 <|
  consChunk 288 0x8000000004e18ae28870dcb2800000000081e820adea31cc8000000000000003ec53cd49 <|
  consChunk 288 0x80000000007046d6f8b3a2b28000000000e857ec9709ff7780000000013b1997a82e4b43 <|
  consChunk 288 0x80000000000c1d7cc9579f54800000000027414243dc374e80000000005de0a5ebd0f6e0 <|
  consChunk 288 0x80000000000c087058c8cb2a80000000000fd168159d5afb800000000021b44a8a4fa054 <|
  consChunk 288 0x800000000002da87e7afa3c28000000000055bd45fcc1413800000000002bfe4ed27c8db <|
  consChunk 288 0x8000000000032ac49ad504318000000000003344bbd39106800000000005a16fe36f9a37 <|
  consChunk 288 0x80000000000207f0bbb378ca80000000000181c49f7f9bb3800000000000c32019425f34 <|
  consChunk 288 0x80000000000012a71d229a8c800000000001ad8fff27e34d80000000000024e493d51b06 <|
  consChunk 288 0x80000000000000121e3988ca8000000000001bbfbd5f9a808000000000011114642247bf <|
  0x8000000000012073879c80ba80000000000097886de7310c80000000000000003df4dff3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6831` pass. -/
theorem node6831_first : firstCheck 6831 node6831 = true := by
  cega

/-- The fields `13` to `24` of the node `6831` pass. -/
theorem node6831_second : fieldsCheck 13 12 6831 node6831 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
