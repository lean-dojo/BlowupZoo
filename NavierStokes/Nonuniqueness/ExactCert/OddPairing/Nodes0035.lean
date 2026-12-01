/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0023
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `280` to `287` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `280` to `287`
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

* `node0280` to `node0287`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0280_first`, `_second` to `node0287_first`, `_second`: the two tests of a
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

/-- The stored value of the node `280`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0280 : ℕ :=
  consChunk 288 0x80000000000000121c75e800800000000000003124f1e6dc7fffffffffffffc1d0c6e8ef <|
  consChunk 288 0x7fffffffffffffef1b985992800000000000001099acaadc80000000000000053466db43 <|
  consChunk 288 0x7ffffffffffffffef4fc70237ffffffffffffffd9e5e7185800000000000000936cb76c2 <|
  consChunk 288 0x80000000000000057621d09a7ffffffffffffff6f6f0002d800000000000000809e711a3 <|
  consChunk 288 0x7ffffffffffffffda8135ba57ffffffffffffffbc1b68c098000000000000005ead61a28 <|
  consChunk 288 0x800000000000000309e23f3c7ffffffffffffffddaf1c6648000000000000001a9f0b420 <|
  consChunk 288 0x7fffffffffffffffae241cfc7ffffffffffffff8e4437a0c800000000000000315c6051b <|
  consChunk 288 0x80000000000000015efd58687ffffffffffffffecdf6b6848000000000000006a059b08d <|
  consChunk 288 0x80000000025a34156752a50a8000000003ece881f977f307800000000000000058123e8b <|
  consChunk 288 0x800000000082ef9b4aa9d1c980000000002af1817e2f06de80000000004aaa52c1ca53c6 <|
  consChunk 288 0x8000000000022dc3630c8e838000000000193c7d8c7e48e080000000006bef538c2dc890 <|
  consChunk 288 0x8000000000248847c539da8e80000000002d2b95a95bb3ec80000000000bc3b6dfd10fc5 <|
  consChunk 288 0x800000000019a7d973dd9cc2800000000009c35b90d7f10680000000001324eea06a33f6 <|
  consChunk 288 0x8000000000045dab8cd7f23880000000001ad91de1f8f1ff800000000002086b794a62f7 <|
  consChunk 288 0x80000000001dd9b69275e6028000000000105f53fba93b5a80000000000fe379803f595d <|
  consChunk 288 0x800000000006d6ff267652188000000000138959b9b74c0e8000000000042812c733160d <|
  consChunk 288 0x800000000000000021f00bd48000000000075736c8798df6800000000002d04ea91e5634 <|
  0x800000000000618f230debf680000000000061fb11e14e778000000000000000025c50c3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `280` pass. -/
theorem node0280_first : firstCheck 280 node0280 = true := by
  cega

/-- The fields `13` to `24` of the node `280` pass. -/
theorem node0280_second : fieldsCheck 13 12 280 node0280 = true := by
  cega

/-- The stored value of the node `281`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0281 : ℕ :=
  consChunk 288 0x8000000000000011c4574ff48000000000000030c9335c0c7fffffffffffffc21e6eedbd <|
  consChunk 288 0x7fffffffffffffef4457a2a88000000000000010a1965e7a80000000000000056b1f49f0 <|
  consChunk 288 0x7ffffffffffffffeb23190e57ffffffffffffffdba3e7b028000000000000008f32a8a7e <|
  consChunk 288 0x80000000000000055c7325267ffffffffffffff702548690800000000000000828a13607 <|
  consChunk 288 0x7ffffffffffffffde96ed1067ffffffffffffffbc737413d8000000000000005b8799d53 <|
  consChunk 288 0x8000000000000003262112fe7ffffffffffffffdad88d7328000000000000001b072776e <|
  consChunk 288 0x7fffffffffffffffb2c0d8317ffffffffffffff8e4217845800000000000000321c05fe9 <|
  consChunk 288 0x80000000000000011af4d5db7ffffffffffffffee325bc48800000000000000670076fe7 <|
  consChunk 288 0x800000000258242311d1f7628000000003ef27c0717d4987800000000000000040c0abdd <|
  consChunk 288 0x80000000008463bb0daf496b80000000002c6500228e383f80000000004879f576f97253 <|
  consChunk 288 0x8000000000020682db4a352e800000000017fce15246163f80000000006ad7e2b29b0630 <|
  consChunk 288 0x8000000000244351b55d6d5680000000002e4f4101edd8c680000000000c948292a1efd8 <|
  consChunk 288 0x800000000019870611e2274b8000000000091b8d0b0979988000000000129f776171e552 <|
  consChunk 288 0x800000000004901f28af410580000000001b7a878100333a800000000001b6682a0189fc <|
  consChunk 288 0x80000000001dee3613f574fd80000000001039350efc00e28000000000105ee51c3b3736 <|
  consChunk 288 0x800000000006d7922730fb3a800000000012b5b4d66a2ef180000000000416d3b390e386 <|
  consChunk 288 0x800000000000000021ffe78680000000000790410ae8cfa380000000000284cf5931e4af <|
  0x80000000000061d5ef354fc680000000000062405c8327358000000000000000025f95d1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `281` pass. -/
theorem node0281_first : firstCheck 281 node0281 = true := by
  cega

/-- The fields `13` to `24` of the node `281` pass. -/
theorem node0281_second : fieldsCheck 13 12 281 node0281 = true := by
  cega

/-- The stored value of the node `282`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0282 : ℕ :=
  consChunk 288 0x80000000000000116bc4567f80000000000000306b8c4e0a7fffffffffffffc26ea68959 <|
  consChunk 288 0x7fffffffffffffef6df0c0b28000000000000010a84a8f048000000000000005a11c284b <|
  consChunk 288 0x7ffffffffffffffe71036e537ffffffffffffffdd5e10ed38000000000000008afbe1c52 <|
  consChunk 288 0x800000000000000541ae67487ffffffffffffff70fcc9400800000000000000844f3db2f <|
  consChunk 288 0x7ffffffffffffffe2a5cdff17ffffffffffffffbcd2d92968000000000000005853aac68 <|
  consChunk 288 0x800000000000000340a6c6c67ffffffffffffffd815f0ce78000000000000001b66f4f93 <|
  consChunk 288 0x7fffffffffffffffb7fc7e717ffffffffffffff8e68dfa8f80000000000000032d03c3cf <|
  consChunk 288 0x8000000000000000d77b14d47ffffffffffffffef8a20bba80000000000000063e15702e <|
  consChunk 288 0x80000000025604ae6112e1878000000003f156c303fa77fd800000000000000029e24fd8 <|
  consChunk 288 0x800000000085d4227fcdbdf280000000002de52353e5b6b980000000004650dc0c0f228b <|
  consChunk 288 0x800000000001e11f2acd24b1800000000016c630fe898190800000000069b8747d72acab <|
  consChunk 288 0x800000000023f08eefc7216680000000002f68458ed37f2b80000000000d719ae5853c04 <|
  consChunk 288 0x80000000001966f3cfc461488000000000087a377176e755800000000012159c30bbaaef <|
  consChunk 288 0x800000000004c7ba1c90442e80000000001c1abcd26c06928000000000017254c9d742ed <|
  consChunk 288 0x80000000001df0ab3e1a5271800000000010132d3a8e5e28800000000010d5aa03938f4d <|
  consChunk 288 0x800000000006def8bd2d6957800000000011dc9c75d28b34800000000004094cd15693d2 <|
  consChunk 288 0x8000000000000000220fdd0e800000000007cc3e3e9e987e8000000000024731d6c41a01 <|
  0x800000000000621b85505fab80000000000062846ba8e0c780000000000000000262d818

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `282` pass. -/
theorem node0282_first : firstCheck 282 node0282 = true := by
  cega

/-- The fields `13` to `24` of the node `282` pass. -/
theorem node0282_second : fieldsCheck 13 12 282 node0282 = true := by
  cega

/-- The stored value of the node `283`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0283 : ℕ :=
  consChunk 288 0x800000000000001112718f2f80000000000000300ba7dfa27fffffffffffffc2c1c35429 <|
  consChunk 288 0x7fffffffffffffef9825dd8c8000000000000010ae05cfab8000000000000005d69d42ae <|
  consChunk 288 0x7ffffffffffffffe31a528347ffffffffffffffdf131aaf880000000000000086cbfe53c <|
  consChunk 288 0x800000000000000525cf73557ffffffffffffff71f678c0180000000000000085ebc92ed <|
  consChunk 288 0x7ffffffffffffffe6ada8fc67ffffffffffffffbd39f03df800000000000000551199be5 <|
  consChunk 288 0x80000000000000035977bebb7ffffffffffffffd56714a128000000000000001bbe3eeb0 <|
  consChunk 288 0x7fffffffffffffffbdcb245c7ffffffffffffff8eb72618c800000000000000337954677 <|
  consChunk 288 0x800000000000000094b9babe7fffffffffffffff0e560fbb80000000000000060aab3854 <|
  consChunk 288 0x800000000253d60a84c5c4058000000003f375a68425cae78000000000000000138a760f <|
  consChunk 288 0x80000000008740c7459a127e80000000002f721cc6aafe8f8000000000442f973509191d <|
  consChunk 288 0x800000000001bd9f261fbd9380000000001598b921cfe0788000000000689158f2c01597 <|
  consChunk 288 0x800000000023903d7d87414480000000003075d03d21f2df80000000000e5a5f63ce1e11 <|
  consChunk 288 0x80000000001947a0a95543b0800000000007e0294badfabc80000000001187bb7f7ee073 <|
  consChunk 288 0x8000000000050420a7eee13f80000000001cb9686a984ad28000000000013c44f1d4c173 <|
  consChunk 288 0x80000000001de117a214941780000000000fed48b067fefa8000000000114717b61f152e <|
  consChunk 288 0x800000000006ed61463ac581800000000010ff3073669891800000000003ffd0dc6afb27 <|
  consChunk 288 0x8000000000000000221fefd68000000000080ac6c9de52b380000000000217a6e2401c02 <|
  0x800000000000625fe5a4479480000000000062c73f9193bd800000000000000002661784

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `283` pass. -/
theorem node0283_first : firstCheck 283 node0283 = true := by
  cega

/-- The fields `13` to `24` of the node `283` pass. -/
theorem node0283_second : fieldsCheck 13 12 283 node0283 = true := by
  cega

/-- The stored value of the node `284`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0284 : ℕ :=
  consChunk 288 0x8000000000000010b84bfb11800000000000002fa96ca7ac7fffffffffffffc317e1b31a <|
  consChunk 288 0x7fffffffffffffefc2df3f768000000000000010b2da45d380000000000000060bb23e6d <|
  consChunk 288 0x7ffffffffffffffdf42cc4c07ffffffffffffffe0c27116a80000000000000082a4961b1 <|
  consChunk 288 0x800000000000000508ddfbf87ffffffffffffff73121608d800000000000000875f1d20b <|
  consChunk 288 0x7ffffffffffffffeaad795f97ffffffffffffffbda8e622d80000000000000051c268d5f <|
  consChunk 288 0x80000000000000037090d4067ffffffffffffffd2cc568ca8000000000000001c0c9e5ce <|
  consChunk 288 0x7fffffffffffffffc422e8927ffffffffffffff8f2c0521380000000000000034176e680 <|
  consChunk 288 0x800000000000000052d452107fffffffffffffff242f187a8000000000000005d5e94fb9 <|
  consChunk 288 0x8000000002519a65eac551ec8000000003f586fc883174517ffffffffffffffffdc967a3 <|
  consChunk 288 0x800000000088a8796a6ca2c78000000000310b3d74be550d80000000004216e9370a1924 <|
  consChunk 288 0x8000000000019c036238c0f98000000000147490d673125c8000000000676209f959f1f7 <|
  consChunk 288 0x80000000002322f88e92d905800000000031779a945d14ef80000000000f4e7eb9c47daf <|
  consChunk 288 0x800000000019290ae07a15968000000000074e3c9850937c800000000010f65f45d19b4d <|
  consChunk 288 0x80000000000544ee7e0cfb3580000000001d561b214da1868000000000011440ae4f35e2 <|
  consChunk 288 0x80000000001dbf6e290681a180000000000fc791f4455172800000000011b26405ca0856 <|
  consChunk 288 0x80000000000702ea8676c1798000000000101e88254addfc800000000003faac324f495b <|
  consChunk 288 0x80000000000000002230235e8000000000084b6e54ca0356800000000001f64708c15dfd <|
  0x80000000000062a34dbc485c800000000000630915c23afc800000000000000002695401

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `284` pass. -/
theorem node0284_first : firstCheck 284 node0284 = true := by
  cega

/-- The fields `13` to `24` of the node `284` pass. -/
theorem node0284_second : fieldsCheck 13 12 284 node0284 = true := by
  cega

/-- The stored value of the node `285`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0285 : ℕ :=
  consChunk 288 0x80000000000000105d7ece15800000000000002f4502f4da7fffffffffffffc370dec740 <|
  consChunk 288 0x7fffffffffffffefee2ebeae8000000000000010b6aba28180000000000000064035d6e7 <|
  consChunk 288 0x7ffffffffffffffdb890db917ffffffffffffffe26c437a18000000000000007e8510d0e <|
  consChunk 288 0x8000000000000004eaee50c57ffffffffffffff744e135be80000000000000088aa4c826 <|
  consChunk 288 0x7ffffffffffffffeea3561807ffffffffffffffbe1fb366e8000000000000004e6827bac <|
  consChunk 288 0x800000000000000385e6ee3a7ffffffffffffffd046b20068000000000000001c517b7ab <|
  consChunk 288 0x7fffffffffffffffcafbd2477ffffffffffffff8fc726ded80000000000000034aa6eafc <|
  consChunk 288 0x800000000000000011e7849b7fffffffffffffff3a1d541780000000000000059fe85f86 <|
  consChunk 288 0x80000000024f55526f009af48000000003f78f3c4eaeb1867fffffffffffffffe8ac6f2a <|
  consChunk 288 0x80000000008a0917c1ee8b35800000000032af0db3bbb0e7800000000040079e0e0405c1 <|
  consChunk 288 0x8000000000017c492def370f80000000001359b417ba7cf0800000000066295f1b9dd3dc <|
  consChunk 288 0x800000000022a9a3c36d8df88000000000326dd5cfdff0c48000000000104df5309a9661 <|
  consChunk 288 0x8000000000190b3130550947800000000006c548de7fc41880000000001062327790d5a3 <|
  consChunk 288 0x80000000000589b583d0d6e580000000001df04fd6d60151800000000000fa3c88c27732 <|
  consChunk 288 0x80000000001d8b9bd608b5cb80000000000fa211e605bbea80000000001216b1145d6d05 <|
  consChunk 288 0x8000000000071fa596d4d46d80000000000f3bb5a2756440800000000003fa266d0514cf <|
  consChunk 288 0x800000000000000022407b448000000000088dc4f5cc5636800000000001e3145de0824a <|
  0x80000000000062e62c4a23ba800000000000634a5ce624028000000000000000026c8d7d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `285` pass. -/
theorem node0285_first : firstCheck 285 node0285 = true := by
  cega

/-- The fields `13` to `24` of the node `285` pass. -/
theorem node0285_second : fieldsCheck 13 12 285 node0285 = true := by
  cega

/-- The stored value of the node `286`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0286 : ℕ :=
  consChunk 288 0x8000000000000010026bb83c800000000000002edeccd1fd7fffffffffffffc3cc60169a <|
  consChunk 288 0x7ffffffffffffff01a4a2de58000000000000010b935380e800000000000000673d4981e <|
  consChunk 288 0x7ffffffffffffffd7eacfcd67ffffffffffffffe4116933d8000000000000007a6af3370 <|
  consChunk 288 0x8000000000000004cc1f78f27ffffffffffffff75a7c68c580000000000000089cfd8f6a <|
  consChunk 288 0x7fffffffffffffff28c956067ffffffffffffffbe9e1ec058000000000000004b05ca680 <|
  consChunk 288 0x800000000000000399688b537ffffffffffffffcdd7aa2018000000000000001c8c1a745 <|
  consChunk 288 0x7fffffffffffffffd24f31af7ffffffffffffff9088ad640800000000000000353201961 <|
  consChunk 288 0x7fffffffffffffffd209ab8f7fffffffffffffff50132b5e800000000000000568ba248c <|
  consChunk 288 0x80000000024d0afe2ecc79e08000000003f993c6e012a90d7fffffffffffffffd43e5d0f <|
  consChunk 288 0x80000000008b5ff90bb362438000000000345b915e39c94180000000003e026152d0f2e9 <|
  consChunk 288 0x8000000000015e6dbcfa0b9b8000000000124820c89c0072800000000064e5e3aeaecdf1 <|
  consChunk 288 0x800000000022254877673bb380000000003358fb93399b5c80000000001158f628201eed <|
  consChunk 288 0x800000000018ee12ca8a6f758000000000064615100ae98180000000000fcbefe9903a0f <|
  consChunk 288 0x800000000005d1fe63d8bdc680000000001e877429d1746c800000000000ee13b72bdc37 <|
  consChunk 288 0x80000000001d459753ac1d5d80000000000f7cd026a6262b8000000000127319eae9baeb <|
  consChunk 288 0x8000000000074397dee7c6ab80000000000e57ca6ef723ac800000000003fe8472a1f9c2 <|
  consChunk 288 0x80000000000000002250fb3a800000000008d157501b8e53800000000001ddfbad05bd85 <|
  0x80000000000063290441db2f800000000000638b97eb66a38000000000000000026fc3e5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `286` pass. -/
theorem node0286_first : firstCheck 286 node0286 = true := by
  cega

/-- The fields `13` to `24` of the node `286` pass. -/
theorem node0286_second : fieldsCheck 13 12 286 node0286 = true := by
  cega

/-- The stored value of the node `287`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0287 : ℕ :=
  consChunk 288 0x800000000000000fa7975593800000000000002e77517c457fffffffffffffc429e74dd8 <|
  consChunk 288 0x7ffffffffffffff0477de5c18000000000000010ba18e1728000000000000006a61da94f <|
  consChunk 288 0x7ffffffffffffffd464be4a17ffffffffffffffe5b32209a80000000000000076529535e <|
  consChunk 288 0x8000000000000004ac9708977ffffffffffffff771bd55ef8000000000000008ad3283ba <|
  consChunk 288 0x7fffffffffffffff6661bf027ffffffffffffffbf23ca329800000000000000479ece85e <|
  consChunk 288 0x8000000000000003ab00e32b7ffffffffffffffcb8113e0f8000000000000001cbbb16bd <|
  consChunk 288 0x7fffffffffffffffda16a61b7ffffffffffffff9170fca5d80000000000000035adab69c <|
  consChunk 288 0x7fffffffffffffff934c92dd7fffffffffffffff660428718000000000000005306bfac4 <|
  consChunk 288 0x80000000024abf4a3e1169ab8000000003fb99b6c58344387fffffffffffffffc0886d90 <|
  consChunk 288 0x80000000008caa73155bb5b38000000000360eaa3284d31a80000000003c079cd8813ec6 <|
  consChunk 288 0x8000000000014270c0351d6f8000000000113fef759083e6800000000063963c0d7e426a <|
  consChunk 288 0x80000000002196ed54a7d684800000000034398f263a7f588000000000126fc55ae689bb <|
  consChunk 288 0x800000000018d1af23a7e7a4800000000005d14cf423bc1980000000000f344ebc25951d <|
  consChunk 288 0x8000000000061d4b0d4ab7cf80000000001f1af455c40847800000000000ef8641ebd474 <|
  consChunk 288 0x80000000001ced739780d39080000000000f57d3be728034800000000012c6c31bd31655 <|
  consChunk 288 0x8000000000076ebc6b45956480000000000d73dbf6ee4788800000000004080a42eba999 <|
  consChunk 288 0x80000000000000002261a70d80000000000915adb9fbc46c800000000001e6d4d20f2fdd <|
  0x800000000000636c57103bd280000000000063cd48388a1680000000000000000272f725

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `287` pass. -/
theorem node0287_first : firstCheck 287 node0287 = true := by
  cega

/-- The fields `13` to `24` of the node `287` pass. -/
theorem node0287_second : fieldsCheck 13 12 287 node0287 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
