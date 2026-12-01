/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0098
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `880` to `887` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `880` to `887`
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

* `node0880` to `node0887`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0880_first`, `_second` to `node0887_first`, `_second`: the two tests of a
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

/-- The stored value of the node `880`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0880 : ℕ :=
  consChunk 288 0x8000000000006699be46a50780000000000130d7724355277ffffffffffe742510824399 <|
  consChunk 288 0x800000000000479d380953537fffffffffffb8b3e20bb2cc7fffffffffffab51a32a6db8 <|
  consChunk 288 0x7fffffffffffc63d990e3c0b8000000000001750af2b674e7fffffffffffed780fe5efe8 <|
  consChunk 288 0x800000000000176d4d0252837fffffffffffe60777016cd580000000000007b688cb9d84 <|
  consChunk 288 0x7ffffffffffffe13f96694c47ffffffffffff31a8d747de88000000000000ba3c170533f <|
  consChunk 288 0x7ffffffffffff259ecbd933b800000000000162f036163c37ffffffffffffe24a9fff44d <|
  consChunk 288 0x7ffffffffffffc1b965c98ff7ffffffffffffb82c4c3b8807ffffffffffff90d77ec13e9 <|
  consChunk 288 0x7ffffffffffffc152705705080000000000005e7424b93107ffffffffffff0e6bd59a521 <|
  consChunk 288 0x80000000027d85fa014bdd068000000003825a0cdd32edda800000000000048093ea3be0 <|
  consChunk 288 0x800000000010d46f8770b8e880000000002f0661fd3902f88000000000d51f1dafc682f4 <|
  consChunk 288 0x8000000000348184ecec7a8f80000000005d6c9f92abc042800000000042d6ddcf1b8a16 <|
  consChunk 288 0x80000000001668f8b32d3e12800000000050f3d383fcc014800000000078f7c8fa96ee78 <|
  consChunk 288 0x8000000000013284362c90dc8000000000048bec8b1d3d70800000000012903429d83d53 <|
  consChunk 288 0x800000000010a3b2118f3ce380000000000104f56fe78f01800000000012bbf205e9237a <|
  consChunk 288 0x80000000001b4d117627a925800000000007756193252f028000000000124f219094cc52 <|
  consChunk 288 0x80000000000a3dc0ab361b9f800000000010d78287c5033980000000000191e9863da0b8 <|
  consChunk 288 0x80000000000025c68101e070800000000004c2c1393779ef80000000000f493099447740 <|
  0x800000000000d34619ed8153800000000003cf327bd2bfe28000000000000005d1c52188

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `880` pass. -/
theorem node0880_first : firstCheck 880 node0880 = true := by
  cega

/-- The fields `13` to `24` of the node `880` pass. -/
theorem node0880_second : fieldsCheck 13 12 880 node0880 = true := by
  cega

/-- The stored value of the node `881`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0881 : ℕ :=
  consChunk 288 0x800000000000695992f9c8e08000000000013ab1674d03557ffffffffffe692b8bceafe7 <|
  consChunk 288 0x800000000000491f4c2d8d2e7fffffffffffb6216697a85a7fffffffffffa8d824a5ece2 <|
  consChunk 288 0x7fffffffffffc4d93b8b736680000000000017e2143842c77fffffffffffec44daf8952a <|
  consChunk 288 0x80000000000017f9cddf5e5f7fffffffffffe4d882eb0fd980000000000007f366594ae4 <|
  consChunk 288 0x7ffffffffffffd76bf1a82b37ffffffffffff2b526e32adc8000000000000b6c93a707fe <|
  consChunk 288 0x7ffffffffffff25e9b2033e680000000000016c6aea6402d7ffffffffffffdce01303c16 <|
  consChunk 288 0x7ffffffffffffc5d0080b3757ffffffffffffb56b4adeb267ffffffffffff8c269dbde4d <|
  consChunk 288 0x7ffffffffffffc56621520f980000000000005ecc11a0da07ffffffffffff030a0908a82 <|
  consChunk 288 0x800000000273250e0035edf980000000037162b63e61790780000000000004e5165bc678 <|
  consChunk 288 0x80000000000fac4fc1b379d880000000002fe09c14a8f75f8000000000d391ba5ca00e85 <|
  consChunk 288 0x8000000000347277aa405ac4800000000059b75df89d256680000000003f1e6dfd4c7a58 <|
  consChunk 288 0x800000000017c9cf2467185e800000000051eb12e7f2f96480000000007775db735654d2 <|
  consChunk 288 0x800000000001327381e9678e8000000000051740778a35f48000000000122a9d8b2faeaa <|
  consChunk 288 0x8000000000105d3dc933a97180000000000135df99fb6857800000000011448895a5e0e8 <|
  consChunk 288 0x80000000001baf4e9444298d80000000000749641b9da4518000000000113110ba4fa5c9 <|
  consChunk 288 0x800000000009e88139e5aeda8000000000111dbb51db122c80000000000148f4213fcc7f <|
  consChunk 288 0x80000000000026e84dcde93780000000000519968730290c80000000000f4c7df0013a06 <|
  0x800000000000d22dd418ae40800000000003dc8f68f851d08000000000000005e97a92e2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `881` pass. -/
theorem node0881_first : firstCheck 881 node0881 = true := by
  cega

/-- The fields `13` to `24` of the node `881` pass. -/
theorem node0881_second : fieldsCheck 13 12 881 node0881 = true := by
  cega

/-- The stored value of the node `882`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0882 : ℕ :=
  consChunk 288 0x8000000000006c23817d8df980000000000144e0aa11d82d7ffffffffffe5df783da8af3 <|
  consChunk 288 0x8000000000004aa6d58e2d777fffffffffffb37bf8ac4c707fffffffffffa648cd895e7b <|
  consChunk 288 0x7fffffffffffc37393f6d21980000000000018771b6261607fffffffffffeb0121597f4d <|
  consChunk 288 0x800000000000188404020b837fffffffffffe3a3a9780e558000000000000839a42f8b0a <|
  consChunk 288 0x7ffffffffffffccf0a7e36257ffffffffffff24e1c81ea168000000000000b356121625d <|
  consChunk 288 0x7ffffffffffff26a5601a622800000000000175dd915fdc37ffffffffffffd763ab7d424 <|
  consChunk 288 0x7ffffffffffffca2492288ba7ffffffffffffb32009c434c7ffffffffffff875ee14808e <|
  consChunk 288 0x7ffffffffffffc98b7983ac380000000000005eb2c2a07e27fffffffffffef797b6921bc <|
  consChunk 288 0x800000000268abf1bc76ada180000000036060fc585d2c4380000000000005479652b996 <|
  consChunk 288 0x80000000000e9cb2f2a96544800000000030b0e1616856068000000000d1e6f8b0d1679a <|
  consChunk 288 0x80000000003461f22d22655b800000000056088f57a8912a80000000003b84a8ba5182ff <|
  consChunk 288 0x80000000001934056bf9070e800000000052c271874bd984800000000075d779782ec140 <|
  consChunk 288 0x80000000000131df5e1503a5800000000005b7cf3a886962800000000011bb3fd0cd315a <|
  consChunk 288 0x8000000000100f412b2377f58000000000016c1a1638f68a80000000000fd8976341b683 <|
  consChunk 288 0x80000000001bf89cebf4dc928000000000071dada368d141800000000010135d340f1da6 <|
  consChunk 288 0x800000000009898a04a1ee64800000000011609b1fb878558000000000010c09e76dbf60 <|
  consChunk 288 0x80000000000028121774d33c80000000000570bcb092b51880000000000f54bcdaa57c1d <|
  0x800000000000d10ecd65cc10800000000003e9ecca86ee908000000000000006012d56d4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `882` pass. -/
theorem node0882_first : firstCheck 882 node0882 = true := by
  cega

/-- The fields `13` to `24` of the node `882` pass. -/
theorem node0882_second : fieldsCheck 13 12 882 node0882 = true := by
  cega

/-- The stored value of the node `883`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0883 : ℕ :=
  consChunk 288 0x8000000000006ef72f8243728000000000014f65652ef7057ffffffffffe5289b3f66021 <|
  consChunk 288 0x8000000000004c33e68a3ce97fffffffffffb0c3d9705a037fffffffffffa3a36629f261 <|
  consChunk 288 0x7fffffffffffc20cd2a00876800000000000190fb1d33f437fffffffffffe9acdb0336c5 <|
  consChunk 288 0x800000000000190bbbcca0427fffffffffffe26941739b798000000000000889927ee3a1 <|
  consChunk 288 0x7ffffffffffffc1cefae249f7ffffffffffff1e57fea0c7c8000000000000afe95fd6eac <|
  consChunk 288 0x7ffffffffffff27d1318993980000000000017f4480e78ce7ffffffffffffd1d9f4dfacd <|
  consChunk 288 0x7ffffffffffffceb31cd88297ffffffffffffb151afb125d7ffffffffffff828158e79e0 <|
  consChunk 288 0x7ffffffffffffcdbbc83647180000000000005e25bfc88377fffffffffffeec1c5157535 <|
  consChunk 288 0x80000000025e1f6eff34a9a580000000034f5d81d5897d3580000000000005a7984472da <|
  consChunk 288 0x80000000000da4902a05345480000000003176b8d799ec068000000000d0215b8a50518e <|
  consChunk 288 0x8000000000345051b5247165800000000052626ce351d25f8000000000380a59a4bbc2a1 <|
  consChunk 288 0x80000000001aa62c7e0749b18000000000537a37997450518000000000741f62c3233866 <|
  consChunk 288 0x80000000000130ca164a90db8000000000066b95d645cb68800000000011431efac3dd59 <|
  consChunk 288 0x80000000000fba1852185892800000000001a6ef6e9ecb1080000000000e79de4baf6c31 <|
  consChunk 288 0x80000000001c28cd3938bafb800000000006f24a738da4b180000000000ef814ba6cfbbf <|
  consChunk 288 0x8000000000092211b82843898000000000119f15bf81d348800000000000db3a631c5fb5 <|
  consChunk 288 0x8000000000002943d668e3eb800000000005c6cd64768f2f80000000000f615aaf365e57 <|
  0x800000000000cfe8596d8716800000000003f747c43a7895800000000000000618f39aaa

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `883` pass. -/
theorem node0883_first : firstCheck 883 node0883 = true := by
  cega

/-- The fields `13` to `24` of the node `883` pass. -/
theorem node0883_second : fieldsCheck 13 12 883 node0883 = true := by
  cega

/-- The stored value of the node `884`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0884 : ℕ :=
  consChunk 288 0x80000000000071d441a2879f8000000000015a3f6bcc49737ffffffffffe46e2fdadcfe2 <|
  consChunk 288 0x8000000000004dc68c5efbcf7fffffffffffadf957a675bc7fffffffffffa0e7d098b70a <|
  consChunk 288 0x7fffffffffffc0a524771b0480000000000019abc2290b127fffffffffffe84811be3589 <|
  consChunk 288 0x8000000000001990c48813147fffffffffffe129a1b89e8e80000000000008e372ec2c50 <|
  consChunk 288 0x7ffffffffffffb608cd5591f7ffffffffffff17b6441b5138000000000000ac89b04a830 <|
  consChunk 288 0x7ffffffffffff296bf8dc6a48000000000001889c3d58f857ffffffffffffcc4782e967d <|
  consChunk 288 0x7ffffffffffffd3776c60ada7ffffffffffffb006b47bab07ffffffffffff7d8f32fb9af <|
  consChunk 288 0x7ffffffffffffd1f0604ad6b80000000000005d234109b607fffffffffffee09f2dcbc13 <|
  consChunk 288 0x80000000025384b7be7147ae80000000033e61602622c4908000000000000604a5772f61 <|
  consChunk 288 0x80000000000cc2e0023ffb1180000000003231cfb980ef2a8000000000ce43a268173c6b <|
  consChunk 288 0x8000000000343df42f85514480000000004ec711dca4fae2800000000034b01e8ad15a50 <|
  consChunk 288 0x80000000001c1ef19ebfbf1180000000005412e76b88e689800000000072505ac3da0cba <|
  consChunk 288 0x8000000000012f36d35c84da800000000007308fde735477800000000010c3479ad42518 <|
  consChunk 288 0x80000000000f5e2e53a1505b800000000001e5aaa20109fc80000000000d29f3a0ac3f25 <|
  consChunk 288 0x80000000001c3ff2a9ae97f4800000000006c746182afe4880000000000de1239b1f18ab <|
  consChunk 288 0x800000000008b35dcb27a80a800000000011d8370379c886800000000000b67873c42489 <|
  consChunk 288 0x8000000000002a7d7c0b00da8000000000061a7e5cdbf16c80000000000f71ba1e341415 <|
  0x800000000000ceb9bc36d3f8800000000004049d5a6a5e768000000000000006311f1ca4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `884` pass. -/
theorem node0884_first : firstCheck 884 node0884 = true := by
  cega

/-- The fields `13` to `24` of the node `884` pass. -/
theorem node0884_second : fieldsCheck 13 12 884 node0884 = true := by
  cega

/-- The stored value of the node `885`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0885 : ℕ :=
  consChunk 288 0x80000000000074ba5d582e5b800000000001656e2efb82e27ffffffffffe3b046735d3cf <|
  consChunk 288 0x8000000000004f5ecd1625c57fffffffffffab1ccf74440e7fffffffffff9e160d98bbaa <|
  consChunk 288 0x7fffffffffffbf3cb30a98218000000000001a4b34ef77d27fffffffffffe6d2e2ea532c <|
  consChunk 288 0x8000000000001a12f02e771a7fffffffffffdfe51fc3d32f800000000000094775d76023 <|
  consChunk 288 0x7ffffffffffffa9a09c540be7ffffffffffff10fde5a22028000000000000a93d32115ff <|
  consChunk 288 0x7ffffffffffff2b741059585800000000000191e1809344e7ffffffffffffc6b0e54b7b8 <|
  consChunk 288 0x7ffffffffffffd86cfad8d067ffffffffffffaf44caee3597ffffffffffff7889c150330 <|
  consChunk 288 0x7ffffffffffffd622b5eed4f80000000000005baa31115947fffffffffffed5276b97c95 <|
  consChunk 288 0x800000000248e18c93fd775080000000032d75e73de174fd800000000000065e4dc88d32 <|
  consChunk 288 0x80000000000bf6a1f6726135800000000032e20946f0fd788000000000cc50aa80f5fb66 <|
  consChunk 288 0x8000000000342b3a6d410d8c80000000004b3883a9335ce6800000000031765e7400bfd6 <|
  consChunk 288 0x80000000001d9d1e86aaa2f08000000000548d440162e1308000000000706d14aa771abd <|
  consChunk 288 0x8000000000012d29843d54ea80000000000804bfd5bfc2598000000000103cc98e9f5deb <|
  consChunk 288 0x80000000000efbfa2e2be8228000000000022798663373a180000000000bea45cad9ee28 <|
  consChunk 288 0x80000000001c3e6063d1b4f88000000000069cab42580cce80000000000cd050254f64ab <|
  consChunk 288 0x8000000000083ebc0f86309d8000000000120b24a380f0dc8000000000009d9be5935420 <|
  consChunk 288 0x8000000000002bbef23794c38000000000066aa51c75464780000000000f853754a34d81 <|
  0x800000000000cd823393205880000000000411ea7c36efde80000000000000064943b868

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `885` pass. -/
theorem node0885_first : firstCheck 885 node0885 = true := by
  cega

/-- The fields `13` to `24` of the node `885` pass. -/
theorem node0885_second : fieldsCheck 13 12 885 node0885 = true := by
  cega

/-- The stored value of the node `886`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0886 : ℕ :=
  consChunk 288 0x80000000000077a92a2f1e4780000000000170f0b48ff02a7ffffffffffe2eef1b536436 <|
  consChunk 288 0x80000000000050fca557eac77fffffffffffa82eaa40f0127fffffffffff9b2e40f78d1b <|
  consChunk 288 0x7fffffffffffbdd3a4f132598000000000001aedf0e686867fffffffffffe54d80bf8d4c <|
  consChunk 288 0x8000000000001a9212efd3257fffffffffffde9c0e851fa280000000000009b5b831ac01 <|
  consChunk 288 0x7ffffffffffff9c99758cadd7ffffffffffff0a304d69de28000000000000a60991941f3 <|
  consChunk 288 0x7ffffffffffff2de76dc072e80000000000019b113cd62757ffffffffffffc11a9cdf266 <|
  consChunk 288 0x7ffffffffffffdd8f0397f827ffffffffffffaf10d1f622c7ffffffffffff73727d3f635 <|
  consChunk 288 0x7ffffffffffffda4c78ac55d800000000000059ba2ace9197fffffffffffec9bbe46d11e <|
  consChunk 288 0x80000000023e3c47f9e9b74d80000000031ca45906159a5480000000000006b4291f9916 <|
  consChunk 288 0x80000000000b3edf9c53c3bd8000000000338788d759499c8000000000ca4b50866c35ab <|
  consChunk 288 0x800000000034188a7138cd17800000000047b8b58811427980000000002e5d45a551eede <|
  consChunk 288 0x80000000001f1f9860efdda3800000000054ea528ef2eb4380000000006e782329d0a688 <|
  consChunk 288 0x8000000000012aa6d034ca9c800000000008e6367b6de6c280000000000fb0b3c8c03fa4 <|
  consChunk 288 0x80000000000e93fbd067d84c8000000000026c081115172d80000000000abc1c97890fa0 <|
  consChunk 288 0x80000000001c24a53d53a14e8000000000067283d10344a780000000000bc737fd053f41 <|
  consChunk 288 0x800000000007c57cbcf2ceb5800000000012371f0f2cd09780000000000090631aa3849c <|
  consChunk 288 0x8000000000002d081ad56cc2800000000006b6399115ac7c80000000000f9b2b7ccec371 <|
  0x800000000000cc47ba3fd5728000000000041f2c19cad089800000000000000662239618

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `886` pass. -/
theorem node0886_first : firstCheck 886 node0886 = true := by
  cega

/-- The fields `13` to `24` of the node `886` pass. -/
theorem node0886_second : fieldsCheck 13 12 886 node0886 = true := by
  cega

/-- The stored value of the node `887`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0887 : ℕ :=
  consChunk 288 0x8000000000007aa051ed8d178000000000017cc5906c5ba67ffffffffffe22a46b5de312 <|
  consChunk 288 0x80000000000052a0065cb1217fffffffffffa52f5eb6d6857fffffffffff9830b4b12634 <|
  consChunk 288 0x7fffffffffffbc6a1ea140ec8000000000001b93db039af37fffffffffffe3b832c159ff <|
  consChunk 288 0x8000000000001b0e027ab6637fffffffffffdd4ebd956b328000000000000a2e42412693 <|
  consChunk 288 0x7ffffffffffff8ef6ea54b8a7ffffffffffff034f05b4bf38000000000000a2f3de07f9f <|
  consChunk 288 0x7ffffffffffff30c3b71dbe28000000000001a4289ab804e7ffffffffffffbb89133c631 <|
  consChunk 288 0x7ffffffffffffe2d88f609ca7ffffffffffffaf6ecf875797ffffffffffff6e4b0ac307c <|
  consChunk 288 0x7ffffffffffffde67a6eae138000000000000575371aa6f47fffffffffffebe6321d206d <|
  consChunk 288 0x8000000002339bc99cada66480000000030bf5aa8f71da198000000000000705d85f365f <|
  consChunk 288 0x80000000000a9aadb9a9f4ec80000000003422b3b68f35578000000000c836581aa568ec <|
  consChunk 288 0x800000000034065160f8e1208000000000444986f9f8087a80000000002b64c7802e0249 <|
  consChunk 288 0x800000000020a55e5d0aaced8000000000552b55614609de80000000006c73ee4d1e8713 <|
  consChunk 288 0x80000000000127b4131a580d800000000009d3182ca78e0380000000000f2011a09af067 <|
  consChunk 288 0x80000000000e26b97c1b4167800000000002b24c548c2c38800000000009a099f78f314e <|
  consChunk 288 0x80000000001bf385968d027f80000000000648d90061d00280000000000ac74f543c1f5d <|
  consChunk 288 0x80000000000748ed4561e7fc8000000000125b815371db478000000000008e74ceeb332a <|
  consChunk 288 0x8000000000002e58cf677471800000000006fc576e29852580000000000fb2ef6a5c3604 <|
  0x800000000000cb180bc76e968000000000042c74bb0e2cf580000000000000067b9df0c3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `887` pass. -/
theorem node0887_first : firstCheck 887 node0887 = true := by
  cega

/-- The fields `13` to `24` of the node `887` pass. -/
theorem node0887_second : fieldsCheck 13 12 887 node0887 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
