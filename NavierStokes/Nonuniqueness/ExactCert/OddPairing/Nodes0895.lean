/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0883
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7160` to `7167` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7160` to `7167`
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

* `node7160` to `node7167`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7160_first`, `_second` to `node7167_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7160`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7160 : ℕ :=
  consChunk 288 0x80000000000d27a85a4fa11a800000000015aee35215bb587ffffffffff29b6ab1edbd80 <|
  consChunk 288 0x8000000000059a8d14302c987ffffffffff7f331dd0537c77ffffffffff7b44f52ae641f <|
  consChunk 288 0x7ffffffffffc4e0b704f33e8800000000001f670689969be7ffffffffffb986a25a7cbe4 <|
  consChunk 288 0x8000000000010da91e1443a67ffffffffffdbdc09651ab6080000000000293f58f058618 <|
  consChunk 288 0x7ffffffffffe97d9e772d8067ffffffffffee4b84573e258800000000001680336eda09a <|
  consChunk 288 0x7fffffffffff94a0cc8dfac18000000000015b47e6535c678000000000001780b41fac94 <|
  consChunk 288 0x7fffffffffffcff444113492800000000000c2c24de0840a7fffffffffff48d34e255ab1 <|
  consChunk 288 0x7fffffffffff79ddd6f69e0a7fffffffffffe09e0610d20b7fffffffffff04efc46ed1a0 <|
  consChunk 288 0x800000812b2326d9878187a080000030dc7e09270504511880000000000012ec4790c6d1 <|
  consChunk 288 0x800000126d1331e67b8d62308000001426b542e71b917f78800000347c767bba54591d00 <|
  consChunk 288 0x8000000112b4f3e72f9da312800000057558f805ca36c3c080000009a1a83829170dc7f2 <|
  consChunk 288 0x8000000163c531a84eccc86f80000001f598fbb35866788a800000041ba97db5cd4502b7 <|
  consChunk 288 0x800000005f9e7360174b6219800000009ef692b359fd24fd8000000062c4b59ede2f3dfd <|
  consChunk 288 0x800000008a62708ea32a5e948000000000b39a2a47dacf928000000085c6e243993f7c3e <|
  consChunk 288 0x8000000028f194d1d660194f800000002b5e639be2fa7c2d8000000010dcea9fec73e9a1 <|
  consChunk 288 0x8000000000ff3453bfe7ad678000000043fa22467704b1a280000000027518d79cbe84f3 <|
  consChunk 288 0x8000000000001dd37e21cde780000000008b0bda1a23462b80000000194f4eaed9475678 <|
  0x8000000000683996c72c3cba80000000006a13c77904b54880000000000000054321da77

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7160` pass. -/
theorem node7160_first : firstCheck 7160 node7160 = true := by
  cega

/-- The fields `13` to `24` of the node `7160` pass. -/
theorem node7160_second : fieldsCheck 13 12 7160 node7160 = true := by
  cega

/-- The stored value of the node `7161`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7161 : ℕ :=
  consChunk 288 0x80000000000d0575b3b9c3838000000000155f2f2775de427ffffffffff2dd741db76b18 <|
  consChunk 288 0x8000000000058dcaf213277a7ffffffffff80e3a3100f3bc7ffffffffff7cbe6965998b2 <|
  consChunk 288 0x7ffffffffffc571fed1d3ed6800000000001f2096879009a7ffffffffffba908a723f474 <|
  consChunk 288 0x8000000000010e5e548a7fa97ffffffffffdc6a1558045378000000000028bdd00a3e6e0 <|
  consChunk 288 0x7ffffffffffe9e800b2139a97ffffffffffee7253eefeb5880000000000164417b1a23a2 <|
  consChunk 288 0x7fffffffffff9466dcbf84da800000000001584c57f2b2ca800000000000163a9b7e2611 <|
  consChunk 288 0x7fffffffffffd113a71dd3be800000000000bef37f73e3937fffffffffff4a09e68b8184 <|
  consChunk 288 0x7fffffffffff7a9c8e09207d7fffffffffffe13468081d757fffffffffff07c3d3ba20c6 <|
  consChunk 288 0x8000007ca76e9c3201ed14408000002ef28e4120df98568080000000000012c1accb53fe <|
  consChunk 288 0x80000011cf21437b7b5274c0800000137fffdbb6f4551a2480000032e2dace52419ced48 <|
  consChunk 288 0x800000010acf5cec0b44fe7a80000005434c17d981b5c82b8000000958a6420e480a4dc2 <|
  consChunk 288 0x800000015732f1cbe5355bad80000001e4c8baa90ff628f980000003fc3e6857d4483e50 <|
  consChunk 288 0x800000005cc3102f19a059e5800000009a1eba66154083248000000060b58d3076a19cd4 <|
  consChunk 288 0x80000000865066055128224a8000000000a8a688eec9ef9680000000807d208115021b8a <|
  consChunk 288 0x8000000027530b29546bf974800000002a1d8d6aea3f01d580000000108e952e36f5bbbd <|
  consChunk 288 0x8000000000f371b7584d4bd68000000041c7f9e3df285d1080000000025f82114a8e057e <|
  consChunk 288 0x8000000000001cf73a19e0ec80000000008645c8cd029ea78000000018aec57af6a03a60 <|
  0x800000000065ec5f915da31a800000000067c8407c6b3cb280000000000000052bea3303

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7161` pass. -/
theorem node7161_first : firstCheck 7161 node7161 = true := by
  cega

/-- The fields `13` to `24` of the node `7161` pass. -/
theorem node7161_second : fieldsCheck 13 12 7161 node7161 = true := by
  cega

/-- The stored value of the node `7162`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7162 : ℕ :=
  consChunk 288 0x80000000000cddf88faab2dd8000000000150738ecfb0a577ffffffffff32416c15d7934 <|
  consChunk 288 0x8000000000057eb59965886f7ffffffffff82c5c03fd89357ffffffffff7e6d9154aa72c <|
  consChunk 288 0x7ffffffffffc61b9f689f5b7800000000001ecc6918a2f737ffffffffffbbb4bf0a1a626 <|
  consChunk 288 0x8000000000010e7dd38325177ffffffffffdd05cc1b3e01b80000000000282c7f836c26a <|
  consChunk 288 0x7ffffffffffea5a2d94618827ffffffffffeea0c98f5cb128000000000015ffddb4672f6 <|
  consChunk 288 0x7fffffffffff945f3fb1b09c80000000000154b40bab94568000000000001500f00bd78e <|
  consChunk 288 0x7fffffffffffd234e75af5c9800000000000baf47e25bfd47fffffffffff4b9247097187 <|
  consChunk 288 0x7fffffffffff7b859db84dba7fffffffffffe1d75c2b0a287fffffffffff0b0e5a34b0a8 <|
  consChunk 288 0x800000782c9844067411cb808000002d10031b8827a0f1e0800000000000128963491179 <|
  consChunk 288 0x8000001131f4dc49189e8e4480000012d9da9718f8c718d4800000314977ab8074d5b698 <|
  consChunk 288 0x8000000102e12cfcef3af5748000000511a922e5f91f099e800000090f9d89289cb26786 <|
  consChunk 288 0x800000014ab2a61d78da4bf280000001d4167ff65c7d94de80000003dccd0978ab72cf77 <|
  consChunk 288 0x8000000059e6a128e368b7a380000000954faa0e60943827800000005e990e2503bbff44 <|
  consChunk 288 0x800000008239548c12f1517a80000000009e6a8712a7a118800000007b439e76944abedb <|
  consChunk 288 0x8000000025bdcc1d96d8d6de8000000028dc237be1e2dbf980000000103e2c3319507265 <|
  consChunk 288 0x8000000000e827f9d3c9e1ad800000003f92cc024131fbbd80000000024a85f4f6eb3ccb <|
  consChunk 288 0x8000000000001c221c3d34028000000000814ce357b3d99680000000180fa2c5e8afd1a2 <|
  0x8000000000639d49b7da71e28000000000657a9ed0ff41cd800000000000000514caf3d4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7162` pass. -/
theorem node7162_first : firstCheck 7162 node7162 = true := by
  cega

/-- The fields `13` to `24` of the node `7162` pass. -/
theorem node7162_second : fieldsCheck 13 12 7162 node7162 = true := by
  cega

/-- The stored value of the node `7163`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7163 : ℕ :=
  consChunk 288 0x80000000000cb18d6e41a6c6800000000014a7a449222e1c7ffffffffff36ee5d1da0d89 <|
  consChunk 288 0x8000000000056d74216c6ccc7ffffffffff84d5c41354d417ffffffffff804ea7a4f6fcc <|
  consChunk 288 0x7ffffffffffc6dbfe5f86f52800000000001e6b592fea1647ffffffffffbcf1280113320 <|
  consChunk 288 0x8000000000010e0de17a03687ffffffffffddae1a210db7380000000000278c98f6d53bb <|
  consChunk 288 0x7ffffffffffead36854916267ffffffffffeed668eeecdd68000000000015b41b8af8134 <|
  consChunk 288 0x7fffffffffff9488749336c0800000000001508870dc4f9980000000000013d413093f45 <|
  consChunk 288 0x7fffffffffffd357938f677c800000000000b6cb687bfe987fffffffffff4d676d22fc7a <|
  consChunk 288 0x7fffffffffff7c967d5bfc177fffffffffffe284e9ba07f17fffffffffff0ec7baedfe07 <|
  consChunk 288 0x80000073bcbe6a880c003d208000002b35a4179557602e688000000000001243d9a54ab4 <|
  consChunk 288 0x8000001095dc4ecfa980a788800000123498c3f14d6800048000002fb122e447236bc540 <|
  consChunk 288 0x80000000faeecee1f7d097ac80000004e087e5be6e4b411780000008c6b3ea9e82b5ff64 <|
  consChunk 288 0x800000013e4ad8d6c92a639780000001c38a3615e45eb93880000003bd65d09436053c3f <|
  consChunk 288 0x80000000570aad3ab1da7db680000000908b4a58c216fb5e800000005c7083940f7d8664 <|
  consChunk 288 0x800000007e1f830b354de511800000000094ddbe6475e3f680000000761d04b45bd8c97d <|
  consChunk 288 0x8000000024325750401bf00680000000279ad30081447e4e800000000febc8faffac9b96 <|
  consChunk 288 0x8000000000dd5a88ed06b4b8800000003d5c0c49fc3fea898000000002361f63be5fdf3d <|
  consChunk 288 0x8000000000001b53fb63f43580000000007c28b7369a6f21800000001772062452876ad8 <|
  0x8000000000614d10557864918000000000632b9eaa6c8de98000000000000004fdc69ed7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7163` pass. -/
theorem node7163_first : firstCheck 7163 node7163 = true := by
  cega

/-- The fields `13` to `24` of the node `7163` pass. -/
theorem node7163_second : fieldsCheck 13 12 7163 node7163 = true := by
  cega

/-- The stored value of the node `7164`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7164 : ℕ :=
  consChunk 288 0x80000000000c8090378771508000000000144112eaf49eb57ffffffffff3bd76ab65dd69 <|
  consChunk 288 0x8000000000055a2d74d061587ffffffffff871007210ed997ffffffffff825dee0bbc476 <|
  consChunk 288 0x7ffffffffffc7b183609be7b800000000001dfe41ec7c9d47ffffffffffbe43b43e5be8b <|
  consChunk 288 0x8000000000010d14f435ef4b7ffffffffffde61ef301be808000000000026df4a92b8906 <|
  consChunk 288 0x7ffffffffffeb52f79a3466e7ffffffffffef12b5ee8d9a480000000000156165112b2be <|
  consChunk 288 0x7fffffffffff94e0ea7b47078000000000014bd2fe0f0df980000000000012b44aadde23 <|
  consChunk 288 0x7fffffffffffd47b49fc77ad800000000000b27e21a0eb6a7fffffffffff4f8455200d27 <|
  consChunk 288 0x7fffffffffff7dccb78586ad7fffffffffffe33b2b8793657fffffffffff12e84d1a1465 <|
  consChunk 288 0x8000006f59e387cd1fcd587080000029642a3378bc7cc0f880000000000011f1925fed2a <|
  consChunk 288 0x8000000ffb2254671cb634d880000011908a285824e745848000002e1aaa54f0696121c0 <|
  consChunk 288 0x80000000f2fc93832655330c80000004affedace767865a1800000087e0deae59d23783c <|
  consChunk 288 0x800000013201c72c1f5ff67580000001b32b568fd493f7d4800000039e189e93524191d1 <|
  consChunk 288 0x800000005430af90934c942f800000008bd3655176a1809f800000005a3d3d30c7365107 <|
  consChunk 288 0x800000007a052daa1458fff080000000008bf7bf3e75631580000000710bcd184b0582b6 <|
  consChunk 288 0x8000000022b119ec08cf8e7780000000265a43abdb5d8845800000000f9786283e68c19f <|
  consChunk 288 0x8000000000d30bd9faae57ad800000003b252917268b3781800000000222492f51ce011d <|
  consChunk 288 0x8000000000001a8cac5bab27800000000076e1375a1ae3808000000016d60af89af2515e <|
  0x80000000005efc66c13b41f6800000000060dbf4815642ad8000000000000004e74efc50

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7164` pass. -/
theorem node7164_first : firstCheck 7164 node7164 = true := by
  cega

/-- The fields `13` to `24` of the node `7164` pass. -/
theorem node7164_second : fieldsCheck 13 12 7164 node7164 = true := by
  cega

/-- The stored value of the node `7165`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7165 : ℕ :=
  consChunk 288 0x80000000000c4b5be052fb15800000000013d423facc97977ffffffffff40f612534b9f8 <|
  consChunk 288 0x800000000005450829718acf7ffffffffff8970ef429ff687ffffffffff8497b0ec96d9c <|
  consChunk 288 0x7ffffffffffc89a99c8fee7d800000000001d85fda5448d87ffffffffffbfaa5b8769ddc <|
  consChunk 288 0x8000000000010b99a698447b7ffffffffffdf203f56eb376800000000002625bdf8f758a <|
  consChunk 288 0x7ffffffffffebd8261ff232c7ffffffffffef55351c7389d8000000000015084b69a1d16 <|
  consChunk 288 0x7fffffffffff95670253ab51800000000001469d26a1393a80000000000011a1c3ef311d <|
  consChunk 288 0x7fffffffffffd59fb6d6e93d800000000000ae124d7d91347fffffffffff51e3ffaa4051 <|
  consChunk 288 0x7fffffffffff7f25eb3904e67fffffffffffe3f851eca0be7fffffffffff176864dc9fe0 <|
  consChunk 288 0x8000006b05ecda0e25c83e80800000279c3f8a2155760060800000000000119322810614 <|
  consChunk 288 0x8000000f620dcf288544d2b880000010edfabf0ce9dea3788000002c86d328e6ad1a94a8 <|
  consChunk 288 0x80000000eb0eac88f2d6ba3f8000000480231a2c437f22838000000835ce930a5b3d8398 <|
  consChunk 288 0x8000000125dd5b4bf41be6c080000001a300e4722f2a3db2800000037ef4b5ded851e18f <|
  consChunk 288 0x80000000515a16357f00c471800000008729a590a16d3e528000000058008d24caab61b7 <|
  consChunk 288 0x8000000075ec8321b7a93f9f800000000083b020b6e41368800000006c1240ec201322d8 <|
  consChunk 288 0x80000000213a6f082a11da4a80000000251b171b5691c143800000000f417f9d7b4d07d1 <|
  consChunk 288 0x8000000000c93d7ab56f81ca8000000038ef894bdda592d480000000020efe312c0f8e91 <|
  consChunk 288 0x80000000000019cc023c84d08000000000717ea1cb99c8d280000000163bc8b58f2116ae <|
  0x80000000005cabf8f4a2209980000000005e8c4d729013c58000000000000004d112d466

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7165` pass. -/
theorem node7165_first : firstCheck 7165 node7165 = true := by
  cega

/-- The fields `13` to `24` of the node `7165` pass. -/
theorem node7165_second : fieldsCheck 13 12 7165 node7165 = true := by
  cega

/-- The stored value of the node `7166`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7166 : ℕ :=
  consChunk 288 0x80000000000c124a169cb98b800000000013617398695fdf7ffffffffff4643fdc716049 <|
  consChunk 288 0x8000000000052e2a5b927d627ffffffffff8bf4f2a6971947ffffffffff86f84aad86865 <|
  consChunk 288 0x7ffffffffffc995b225245d1800000000001d0365064d5c67ffffffffffc123202680bf9 <|
  consChunk 288 0x80000000000109a2af0036467ffffffffffdfe803c87db92800000000002561173cf892e <|
  consChunk 288 0x7ffffffffffec624343ee36a7ffffffffffef9d6c2dc32408000000000014a95c8c29739 <|
  consChunk 288 0x7fffffffffff9619109e588c80000000000140f0511fb17b800000000000109c9443d444 <|
  consChunk 288 0x7fffffffffffd6c492d19367800000000000a98d4d9a8dfb7fffffffffff54817702b2db <|
  consChunk 288 0x7fffffffffff809fcccac1247fffffffffffe4baa47488147fffffffffff1c405b9ccbf0 <|
  consChunk 288 0x80000066c2a15268e800d20080000025de7f159eb42af5f88000000000001129300666ea <|
  consChunk 288 0x8000000ecae19a68dc9bc344800000104d32852c54142f288000002af6593f24d878fe20 <|
  consChunk 288 0x80000000e32927d0bd9f51a28000000451084f595ee545a880000007ee1755efc61136cc <|
  consChunk 288 0x8000000119e327e5a9a5911c800000019311696d0f9f4566800000036008ae1e9fd4287a <|
  consChunk 288 0x800000004e8840d12f47bae980000000828f963eb686c7958000000055bbc651219907cd <|
  consChunk 288 0x8000000071d7a26a857241af80000000007bfe8ded66efc980000000673277dadfa5f718 <|
  consChunk 288 0x800000001fcea0596c62e6e68000000023dde84f720f5ef9800000000ee9d283c098d804 <|
  consChunk 288 0x8000000000bff020c7dcb6df8000000036bc8a4e95e82ebe8000000001fc395b2b0edf9f <|
  consChunk 288 0x8000000000001911ceb9fb3f80000000006c09615dd47d378000000015a35335221917ca <|
  0x80000000005a5c6c0576bff380000000005c3d4fbd1fb2c78000000000000004baf3ef56

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7166` pass. -/
theorem node7166_first : firstCheck 7166 node7166 = true := by
  cega

/-- The fields `13` to `24` of the node `7166` pass. -/
theorem node7166_second : fieldsCheck 13 12 7166 node7166 = true := by
  cega

/-- The stored value of the node `7167`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7167 : ℕ :=
  consChunk 288 0x80000000000bd5b2f5a580cd800000000012e99a660528c07ffffffffff4bbb0760d7c84 <|
  consChunk 288 0x80000000000515b98c82f1c97ffffffffff8e989a90ee9ed7ffffffffff897c26b8c1733 <|
  consChunk 288 0x7ffffffffffcaa14387048e1800000000001c774e4167ffa7ffffffffffc2ac1060e992b <|
  consChunk 288 0x8000000000010736d6633fa07ffffffffffe0b83b9fd770280000000000249273ff80c0c <|
  consChunk 288 0x7ffffffffffecf0a3857b6c07ffffffffffefeae26ea701580000000000144522e3be1e0 <|
  consChunk 288 0x7fffffffffff96f55f09cd888000000000013ad5ce6b37198000000000000fa4bb4de0d5 <|
  consChunk 288 0x7fffffffffffd7e9a1c776ef800000000000a4f43ec3dc7b7fffffffffff5757d3d0b336 <|
  consChunk 288 0x7fffffffffff8238266c1d327fffffffffffe5808350f24d7fffffffffff216897ccfc5e <|
  consChunk 288 0x8000006291a8cd12d17024e0800000242b74965da110287080000000000010b4702a3242 <|
  consChunk 288 0x8000000e35dc69489982251c8000000fae7556a06cfdfd988000002969eeafb79aeedd90 <|
  consChunk 288 0x80000000db4febc1d409ac858000000422c0b454fce7cd4980000007a707fd194c870f90 <|
  consChunk 288 0x800000010e18652ac3169230800000018362f5402ddba73e8000000341626b889661e87c <|
  consChunk 288 0x800000004bbc7f861dd6c3d4800000007e06a3d043d739d68000000053703af8b1a9236c <|
  consChunk 288 0x800000006dc898c7eddf5cf9800000000074dad0cd11412f80000000626e57ab81bd3399 <|
  consChunk 288 0x800000001e6de72338f606bc8000000022a34b341df77b94800000000e909d68d86c65d0 <|
  consChunk 288 0x8000000000b723b7c6e568ae80000000348d7e3af0a522b68000000001e9f5c1fac64070 <|
  consChunk 288 0x800000000000185de26ed22b80000000006689ed3c5dcc0680000000150cbb1e20682305 <|
  0x8000000000580e5de74002ec800000000059ef9a820797d48000000000000004a4f4738d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7167` pass. -/
theorem node7167_first : firstCheck 7167 node7167 = true := by
  cega

/-- The fields `13` to `24` of the node `7167` pass. -/
theorem node7167_second : fieldsCheck 13 12 7167 node7167 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
