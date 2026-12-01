/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0612
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4992` to `4999` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4992` to `4999`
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

* `node4992` to `node4999`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4992_first`, `_second` to `node4999_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4992`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4992 : ℕ :=
  consChunk 288 0x8000000000024f1e8198e1bd800000000004903f1d11edf07ffffffffffc6ef2ff4b762a <|
  consChunk 288 0x800000000000e604e1bb12c47ffffffffffe611d8ab33d7f7ffffffffffe8884855f76b5 <|
  consChunk 288 0x7fffffffffff662ff02c17ad8000000000004af5e1f121b17fffffffffff0beede58936c <|
  consChunk 288 0x800000000000170a9d1d84337fffffffffff95dd1f79d6028000000000008aafa8ee60b5 <|
  consChunk 288 0x7fffffffffffb530465ac4ef7fffffffffffd0c63f6103ab8000000000004fa236594778 <|
  consChunk 288 0x7fffffffffffeec44f0c233480000000000033e6309f8d62800000000000119717efdfe2 <|
  consChunk 288 0x7fffffffffffeb6087c21aaa8000000000003626806dcb547fffffffffffe18bfae8888e <|
  consChunk 288 0x7fffffffffffd923fbd35aa97ffffffffffffcd51e7081cc7fffffffffffe1031b2a1819 <|
  consChunk 288 0x80000023e6841f84bd9ab6f88000000fd85879d52922a5f87ffffffffffffea1c9627e76 <|
  consChunk 288 0x8000000524b257a0f63ccfb38000000520e87ce7c64d7de68000000d67657e36ac6541ee <|
  consChunk 288 0x800000003cc667b92c5ad0a180000001a80498ca3ea47add8000000241ccabc5572a7304 <|
  consChunk 288 0x8000000065397441fe332c3f800000008ff3bd41d2758fd680000000f72f906c9bfff919 <|
  consChunk 288 0x8000000015de1702fb67646e800000002c6d12740b200d53800000000cb84c03b1ad74f5 <|
  consChunk 288 0x800000001bfcf0e5e0d48b84800000000116485dd5581928800000002e68a65499ca26a1 <|
  consChunk 288 0x800000001344fb42e3aabff8800000000973186648d9609680000000028efcd2c0479614 <|
  consChunk 288 0x80000000005d7d72b8998c17800000000c57b4fa706415308000000001e24cfc3de277c6 <|
  consChunk 288 0x80000000000030731bba99e180000000000e008f250d66fb80000000091ed8e3972ce156 <|
  0x80000000001ca4d6d254bfc280000000001a9adc363fe12a8000000000000007244ef5d1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4992` pass. -/
theorem node4992_first : firstCheck 4992 node4992 = true := by
  cega

/-- The fields `13` to `24` of the node `4992` pass. -/
theorem node4992_second : fieldsCheck 13 12 4992 node4992 = true := by
  cega

/-- The stored value of the node `4993`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4993 : ℕ :=
  consChunk 288 0x8000000000020835be53e1c780000000000417ae9843d1f97ffffffffffcc190b84a469d <|
  consChunk 288 0x800000000000c8f4d9db42417ffffffffffe8df879e4f86a7ffffffffffeb4adc1069472 <|
  consChunk 288 0x7fffffffffff797ab7d0bbe18000000000004197f76dfcf17fffffffffff2558838a2e9b <|
  consChunk 288 0x8000000000001301a1bdc0347fffffffffffa29f6f3da87a8000000000007c3884831915 <|
  consChunk 288 0x7fffffffffffbdfe0329a1ac7fffffffffffd6713deb485f80000000000047d515b9d906 <|
  consChunk 288 0x7ffffffffffff04d5f6d8c738000000000002d939259663b80000000000010747bf72d56 <|
  consChunk 288 0x7fffffffffffecef28369831800000000000306bfe426a127fffffffffffe53e316fa8de <|
  consChunk 288 0x7fffffffffffdcf338bcca9c7ffffffffffffdb66bed4d077fffffffffffe5202bfdaf87 <|
  consChunk 288 0x8000002180a651fb01a75c708000000ef6fd35840623f3787ffffffffffffebd5c719469 <|
  consChunk 288 0x80000004d15c328e1df34c9c80000004c1c5aba1f73b780d8000000c807c1ce87eed9d38 <|
  consChunk 288 0x8000000037b3763919a8b373800000018e9756923c197a168000000216594bed1580dc3d <|
  consChunk 288 0x800000005e8118c80640b9bd8000000086e07e88783d800b80000000e5083b71c2144814 <|
  consChunk 288 0x800000001434fa96ed1b23c8800000002a104a70774ebcaa800000000b4423c7a5910d8a <|
  consChunk 288 0x8000000019d903526904b84880000000011e2a405a4d8a3b800000002b48a95dbd03476b <|
  consChunk 288 0x800000001225cba2e925e10c8000000008b67ac485c0e35f800000000273fe4c1d7c7748 <|
  consChunk 288 0x80000000004fb13286fa2d2e800000000b5a9a6a4649d4288000000001e2fb247b8ed428 <|
  consChunk 288 0x8000000000002f44142203af80000000000ef7ec8614dcf680000000089f6089a37ac706 <|
  0x80000000001bb353feb52d00800000000019a46e20b7b06780000000000000070157fcda

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4993` pass. -/
theorem node4993_first : firstCheck 4993 node4993 = true := by
  cega

/-- The fields `13` to `24` of the node `4993` pass. -/
theorem node4993_second : fieldsCheck 13 12 4993 node4993 = true := by
  cega

/-- The stored value of the node `4994`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4994 : ℕ :=
  consChunk 288 0x800000000001c6fdbea52d33800000000003a8728b8981167ffffffffffd0e975fc9c3d1 <|
  consChunk 288 0x800000000000ae6bf9ceae8b7ffffffffffeb76f1a42e9747ffffffffffedd21f359a044 <|
  consChunk 288 0x7fffffffffff8b21614f7ab58000000000003918d6c80daf7fffffffffff3ce86d566c39 <|
  consChunk 288 0x8000000000000f7b699ec8a27fffffffffffae635d3ccb698000000000006eda2fa25997 <|
  consChunk 288 0x7fffffffffffc61e4e90de157fffffffffffdb9dc13b69ff8000000000004091692d32cf <|
  consChunk 288 0x7ffffffffffff1bc388b958180000000000027d1249a50738000000000000f4fbf97914a <|
  consChunk 288 0x7fffffffffffee7646d17a348000000000002b14b983198a7fffffffffffe89bc9be1012 <|
  consChunk 288 0x7fffffffffffe083e118f3af7ffffffffffffe7666733c137fffffffffffe8d89f6e37ba <|
  consChunk 288 0x8000001f10e4741ca6bd5f208000000e0a63766485a72fc07ffffffffffffed42fc95395 <|
  consChunk 288 0x800000047c7f4fb1b9718e8780000004627466e926a578468000000b97ef8494bbaf3e88 <|
  consChunk 288 0x8000000032b75ff83f80de798000000174809b644f34e96380000001eb1711cf41ecc56c <|
  consChunk 288 0x8000000057acb7e8b7026802800000007da4cb1aae981a7480000000d2e4b91f2083621b <|
  consChunk 288 0x80000000128f37390341a24480000000279aba2b52de1c7e8000000009e7e505e0d27526 <|
  consChunk 288 0x8000000017ba2a09549ab15e800000000123bb959b901eb180000000281c1ed0cd877b43 <|
  consChunk 288 0x8000000010fb136832d1857e8000000007fc6e18a1c0373780000000025761a44f0fb014 <|
  consChunk 288 0x800000000043a1f8e78e2f1c800000000a61ce963e116eff8000000001e00984490c5273 <|
  consChunk 288 0x8000000000002e1736e21fec80000000000ff4961f6f148d80000000081a2034605fdddd <|
  0x80000000001ab29b939d1dde800000000018a214c0db1b0f8000000000000006de1c7103

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4994` pass. -/
theorem node4994_first : firstCheck 4994 node4994 = true := by
  cega

/-- The fields `13` to `24` of the node `4994` pass. -/
theorem node4994_second : fieldsCheck 13 12 4994 node4994 = true := by
  cega

/-- The stored value of the node `4995`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4995 : ℕ :=
  consChunk 288 0x8000000000018b7846ab4b5c80000000000342990edf03d07ffffffffffd55e144580370 <|
  consChunk 288 0x80000000000096651e9f30377ffffffffffedd79d6b8ee807fffffffffff01e49c487385 <|
  consChunk 288 0x7fffffffffff9b2600c59fa880000000000031747ce1f07b7fffffffffff5297ea8cf534 <|
  consChunk 288 0x8000000000000c70f668cc1d7fffffffffffb926b5d8750b8000000000006296ba6bf22c <|
  consChunk 288 0x7fffffffffffcd8f764a0daf7fffffffffffe04d2c48084680000000000039da52b366ae <|
  consChunk 288 0x7ffffffffffff3103beb21c4800000000000229d00f0f80c8000000000000e2ca40ba0cf <|
  consChunk 288 0x7fffffffffffeff23a1bc94b8000000000002623a5aa81597fffffffffffeba615881cfa <|
  consChunk 288 0x7fffffffffffe3d3c952e99c7fffffffffffff1735ad2af37fffffffffffec2e92b021f0 <|
  consChunk 288 0x8000001c9fdb91e38c5df3088000000d167eb12c568fdc327ffffffffffffee6a3bb2c34 <|
  consChunk 288 0x80000004273cbf82f6456408800000040422269547e172d78000000ab092779ee03a82d8 <|
  consChunk 288 0x800000002ddfaca998fa4a75800000015a1cf342444b387280000001c087062cc7085edc <|
  consChunk 288 0x8000000050d40f22fcfc992280000000745fb03d1b33a0f280000000c0fcb6a248e37dd2 <|
  consChunk 288 0x8000000010f184720422a94c80000000251581ffaef238368000000008a53b5959e2acbf <|
  consChunk 288 0x8000000015a66a2850becfeb800000000126f254bb038f1b8000000024ee22fdecc1b3ca <|
  consChunk 288 0x800000000fc96f9ddf61085e800000000746e3da678751248000000002398b5f26a5ce6d <|
  consChunk 288 0x80000000003949624947835580000000096fe23392eaa5808000000001d9a28fdef7b981 <|
  consChunk 288 0x8000000000002cec4585d1ce800000000010f1ee81108bdd80000000079119b87915b238 <|
  0x800000000019a52d9bdd69ba800000000017960c103772118000000000000006babaf573

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4995` pass. -/
theorem node4995_first : firstCheck 4995 node4995 = true := by
  cega

/-- The fields `13` to `24` of the node `4995` pass. -/
theorem node4995_second : fieldsCheck 13 12 4995 node4995 = true := by
  cega

/-- The stored value of the node `4996`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4996 : ℕ :=
  consChunk 288 0x8000000000015592e6198e64800000000002e60c4dab612b7ffffffffffd9762103723fc <|
  consChunk 288 0x80000000000080d2aab94e757fffffffffff001e12c88f327fffffffffff230644740550 <|
  consChunk 288 0x7fffffffffffa9904c7f15db8000000000002aa437dc95667fffffffffff6667ae5828f4 <|
  consChunk 288 0x80000000000009da47431ddc7fffffffffffc2eb17d8d61a800000000000576c09b00f20 <|
  consChunk 288 0x7fffffffffffd4526aea9f6c7fffffffffffe4827cc35b3980000000000033b0ac671ac9 <|
  consChunk 288 0x7ffffffffffff4493597f6c68000000000001df373c443398000000000000d0e8319cf19 <|
  consChunk 288 0x7ffffffffffff15fddf9ccec8000000000002199f754d80f7fffffffffffee5f6b3d31d6 <|
  consChunk 288 0x7fffffffffffe6e1e3501a097fffffffffffff9b41a480237fffffffffffef254d610206 <|
  consChunk 288 0x8000001a3574e1965c104e2c8000000c1f13bb95bc20ca4e7ffffffffffffef529efc2b3 <|
  consChunk 288 0x80000003d29f7378bcb1ef1580000003a7dde4d6c0a4651880000009ccf5d2bd6ae838e8 <|
  consChunk 288 0x800000002938055dff236f33800000013fc2b7ccdba7474280000001971bd70c2e9ec5a9 <|
  consChunk 288 0x800000004a0cfcdc463f7e93800000006b2dcf978721787b80000000af8208ed28d9f9e8 <|
  consChunk 288 0x800000000f600a528fe9c9248000000022895000558f5c1780000000077d2d69355fcfdb <|
  consChunk 288 0x8000000013a30b56912ae21e800000000127d3119f26524e8000000021c8f04d7be16469 <|
  consChunk 288 0x800000000e9544197fa0e27f8000000006978c4ed0b5a66d80000000021add887e708c83 <|
  consChunk 288 0x800000000030970a974029b080000000088708c00ceb27418000000001d00184a09f14f5 <|
  consChunk 288 0x8000000000002bc30eab78b5800000000011eb287a26a2688000000007063af6ec2e393d <|
  0x8000000000188d858d4850fa80000000001682d28254afde8000000000000006973924f0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4996` pass. -/
theorem node4996_first : firstCheck 4996 node4996 = true := by
  cega

/-- The fields `13` to `24` of the node `4996` pass. -/
theorem node4996_second : fieldsCheck 13 12 4996 node4996 = true := by
  cega

/-- The stored value of the node `4997`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4997 : ℕ :=
  consChunk 288 0x800000000001252939da198a80000000000292966aa0cb5c7ffffffffffdd32487ef1743 <|
  consChunk 288 0x8000000000006d9f944b492f7fffffffffff1f6cd2ad31307fffffffffff40a2ef9d167f <|
  consChunk 288 0x7fffffffffffb66cefdb27b8800000000000249f08b949057fffffffffff785f173374fd <|
  consChunk 288 0x80000000000007ae984b31b67fffffffffffcbb5906f75098000000000004d544773fa56 <|
  consChunk 288 0x7fffffffffffda6a7bacb2b67fffffffffffe842153d64f68000000000002e133bf1edb8 <|
  consChunk 288 0x7ffffffffffff56753979fe480000000000019cf3a9c683d8000000000000bf84831cecb <|
  consChunk 288 0x7ffffffffffff2bc9765bf3a8000000000001d77485ddee97ffffffffffff0cb0199e2da <|
  consChunk 288 0x7fffffffffffe9ae292452f580000000000000051f3fe9aa7ffffffffffff1c114a91347 <|
  consChunk 288 0x80000017d8c4b51e49b7273c8000000b27a4eb4c5d12f3fe7fffffffffffff00407b79e9 <|
  consChunk 288 0x800000037f97ef74b123dd2f800000034e94651316f035bc80000008ef5f4e4041a37d32 <|
  consChunk 288 0x8000000024ca199eca7f21168000000125c09331943fa13d800000016f386cc440c85d92 <|
  consChunk 288 0x80000000436b231a740d7eda800000006228ea6de87bea96800000009ea0041fb3736bf0 <|
  consChunk 288 0x800000000dde55ec4f92c799800000001ffe36267db8624980000000067027baf05a724b <|
  consChunk 288 0x8000000011b489d05b013b0a8000000001266fe1c7904038800000001eb5b307c7ab08cc <|
  consChunk 288 0x800000000d62a46c36f25d598000000005efd2bcb004fbf78000000001fbb5d0b885c50d <|
  consChunk 288 0x800000000029722867b4f0f08000000007a9146d276abe6a8000000001c36fcd9bf8ba4d <|
  consChunk 288 0x8000000000002a9b6f73bd37800000000012db73aed698a680000000067b53ad20c86f83 <|
  0x8000000000176e12217b30338000000000156ad32231ba01800000000000000673a75678

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4997` pass. -/
theorem node4997_first : firstCheck 4997 node4997 = true := by
  cega

/-- The fields `13` to `24` of the node `4997` pass. -/
theorem node4997_second : fieldsCheck 13 12 4997 node4997 = true := by
  cega

/-- The stored value of the node `4998`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4998 : ℕ :=
  consChunk 288 0x800000000000fa07607f547f80000000000247e5c707dddf7ffffffffffe0947f4ed4980 <|
  consChunk 288 0x8000000000005cb086d3eeb17fffffffffff3b813f3c5df87fffffffffff5ae06f2f34a0 <|
  consChunk 288 0x7fffffffffffc1ccd0cda0b88000000000001f5a09b324887fffffffffff888b5fc4a23d <|
  consChunk 288 0x80000000000005e4a0a7c5607fffffffffffd38e2c18c9c880000000000044465f2819f8 <|
  consChunk 288 0x7fffffffffffdfdd0a56f5297fffffffffffeb91841f754b80000000000028feed979e42 <|
  consChunk 288 0x7ffffffffffff66b1be6a8f28000000000001629c5c4d0388000000000000aec6cc2590c <|
  consChunk 288 0x7ffffffffffff406548fe95c80000000000019b9c2680e067ffffffffffff2ecc98b4c8c <|
  consChunk 288 0x7fffffffffffec39838355ef80000000000000577d91673b7ffffffffffff406fcd1e48c <|
  consChunk 288 0x800000158ff2ba0e0ab16e388000000a3362006494c6cb007fffffffffffff086ce3302d <|
  consChunk 288 0x800000032ef9223e72b0e74480000002f90dd33476d8bbeb8000000819c3376aa2a478c2 <|
  consChunk 288 0x80000000209d95ddd252a32e800000010c5c5ebb42f562cb80000001492f166f2243c60c <|
  consChunk 288 0x800000003cffa3abc7384f8b8000000059678cf4f04c521f800000008e7b135bb36759ae <|
  consChunk 288 0x800000000c6f534c6f30422f800000001d7b88bf6b785be580000000057e0b1439ebc148 <|
  consChunk 288 0x800000000fde8fb47e24a138800000000122e6e4480028fc800000001bbc693230761ba4 <|
  consChunk 288 0x800000000c35414127bc24ac800000000550dbf1c73fda888000000001dc6bf351223e88 <|
  consChunk 288 0x800000000023bb4668f5e1a18000000006d77548ff7698b48000000001b4421d1f935887 <|
  consChunk 288 0x8000000000002975546c1a76800000000013be292db8af168000000005f20cf806cde729 <|
  0x800000000016492fc2a4d088800000000014506471e440b88000000000000006501c7972

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4998` pass. -/
theorem node4998_first : firstCheck 4998 node4998 = true := by
  cega

/-- The fields `13` to `24` of the node `4998` pass. -/
theorem node4998_second : fieldsCheck 13 12 4998 node4998 = true := by
  cega

/-- The stored value of the node `4999`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4999 : ℕ :=
  consChunk 288 0x800000000000d3ec8c13ec9a800000000002059186366c797ffffffffffe39fd55db8aee <|
  consChunk 288 0x8000000000004de50e3f71e37fffffffffff547f130c8b5e7fffffffffff71eca3974ce7 <|
  consChunk 288 0x7fffffffffffcbc44e410ac38000000000001ac8d612f60f7fffffffffff96fec1336b3f <|
  consChunk 288 0x8000000000000472cd9e56a57fffffffffffda7f805e53028000000000003c36811fac88 <|
  consChunk 288 0x7fffffffffffe4b13a0dcd977fffffffffffee774959aac5800000000000246f14961e73 <|
  consChunk 288 0x7ffffffffffff755615bfdd580000000000012fb7b2ec73b80000000000009ecf79f0ac0 <|
  consChunk 288 0x7ffffffffffff53b89aa2308800000000000165e4e0eff027ffffffffffff4c94795d9a0 <|
  consChunk 288 0x7fffffffffffee85ad007f2680000000000000951476d6e07ffffffffffff5fcbaba1dba <|
  consChunk 288 0x80000013602b8c694208f90880000009451c19b0a1ca49f47fffffffffffff0e37463856 <|
  consChunk 288 0x80000002e1766766a7f035b280000002a7ecb29ca7134ab1800000074dc11613c6a79004 <|
  consChunk 288 0x800000001cb82a095b547d2880000000f3d25f4777dc447a80000001254147f7217bc084 <|
  consChunk 288 0x8000000036d8f6011ae48faa8000000050fcda012028d777800000007f308f18f05e1951 <|
  consChunk 288 0x800000000b154caa1275a0a8800000001b07c59d8426cb5b8000000004a63d90c242fced <|
  consChunk 288 0x800000000e23f5261099920b80000000011d607f9b5c6d7e8000000018e3cea6791c0efa <|
  consChunk 288 0x800000000b105a7db56f50098000000004bb86ed131bc9588000000001bd50723cd01759 <|
  consChunk 288 0x80000000001f4e0611cd51b28000000006133b5cf73335918000000001a2d55a9bb16d3c <|
  consChunk 288 0x8000000000002850b9f5c6bb8000000000148ef560e2ccbe80000000056be2b5feeca7b6 <|
  0x8000000000152121eafb221880000000001335c241de81cb80000000000000062c9f1522

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4999` pass. -/
theorem node4999_first : firstCheck 4999 node4999 = true := by
  cega

/-- The fields `13` to `24` of the node `4999` pass. -/
theorem node4999_second : fieldsCheck 13 12 4999 node4999 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
