/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0970
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7856` to `7863` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7856` to `7863`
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

* `node7856` to `node7863`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7856_first`, `_second` to `node7863_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7856`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7856 : ℕ :=
  consChunk 288 0x7fffffffffffff69da75c9617fffffffffffff66082c632080000000000000953bf693a4 <|
  consChunk 288 0x7fffffffffffffafefc9801b80000000000000656c3624f2800000000000007c15588de0 <|
  consChunk 288 0x8000000000000027f96716d57fffffffffffffeda30069f780000000000000380be1142c <|
  consChunk 288 0x7ffffffffffffff6d55ed40c80000000000000129d287ff77fffffffffffffe51fbab608 <|
  consChunk 288 0x800000000000000d88c3261d800000000000000b5aac8bc97ffffffffffffff12677248d <|
  consChunk 288 0x8000000000000006a62510557ffffffffffffff24b342def800000000000000052368479 <|
  consChunk 288 0x800000000000000123eb5b827ffffffffffffff416243516800000000000000737e6f0ba <|
  consChunk 288 0x80000000000000084762ed527fffffffffffffff8e3ed20c800000000000000bbc3c4a8c <|
  consChunk 288 0x800000017f5b5f890c6f84148000000166ea6f425242f7b67fffffffffffffff8df1dd06 <|
  consChunk 288 0x80000000af49825f981667cd80000000ee7aa35e9470adc080000001532e76ec7e46c390 <|
  consChunk 288 0x80000000097b229af61baeb68000000052329c68f2698701800000008243c3524f72f6e5 <|
  consChunk 288 0x80000000106e78fba71213f58000000020e10d1a06baba118000000037d66ae0f51236ce <|
  consChunk 288 0x80000000017b08486688acec80000000089879c5f8af59b680000000053a066bb08d0b5d <|
  consChunk 288 0x8000000003f1b319a506dea080000000002600cee05ab8a08000000005ea7ce75a2adb6b <|
  consChunk 288 0x80000000020f709a6521a78d8000000001d1b520fcaa9b528000000001109bf2b2639dbf <|
  consChunk 288 0x800000000033d24f7f0bfbf2800000000285f56686952c858000000000466f8550d91a11 <|
  consChunk 288 0x800000000000000018011bf280000000002b75aafe7888628000000001bc8d20170e3ad2 <|
  0x80000000000436b8cb7a455e80000000000436188e5d496c800000000000000001cdd48f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7856` pass. -/
theorem node7856_first : firstCheck 7856 node7856 = true := by
  cega

/-- The fields `13` to `24` of the node `7856` pass. -/
theorem node7856_second : fieldsCheck 13 12 7856 node7856 = true := by
  cega

/-- The stored value of the node `7857`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7857 : ℕ :=
  consChunk 288 0x7fffffffffffff69ea178a6f7fffffffffffff6633d3c2668000000000000094fd8f7004 <|
  consChunk 288 0x7fffffffffffffaf6a24ec178000000000000065c7fa3f19800000000000007c3c714ae3 <|
  consChunk 288 0x80000000000000288347585b7fffffffffffffed6bf973ff80000000000000389c15fa11 <|
  consChunk 288 0x7ffffffffffffff6bb5a5fa48000000000000012db8823407fffffffffffffe4b6d0e493 <|
  consChunk 288 0x800000000000000d901ac155800000000000000b776b081b7ffffffffffffff10ba63ffc <|
  consChunk 288 0x80000000000000069d956b997ffffffffffffff24588002480000000000000004b3100a9 <|
  consChunk 288 0x800000000000000125f3fda87ffffffffffffff414a1454e80000000000000073a75c410 <|
  consChunk 288 0x80000000000000085fa37e1c7fffffffffffffff83d75d8c800000000000000bca5053b4 <|
  consChunk 288 0x8000000178f9de6651a1226d8000000160d46cfeaff707dc7fffffffffffffff9f3a73d9 <|
  consChunk 288 0x80000000acd289bdd1d7071e80000000eadd9b5fcc06f494800000014dbe2e80c99916a7 <|
  consChunk 288 0x8000000009622aac4317664e800000005149971329bd102580000000809b6d2a4c810f93 <|
  consChunk 288 0x800000001058745f2946f8a48000000020a72e64b92794498000000037554e582c68de7a <|
  consChunk 288 0x800000000174700996626a2180000000088ff0ff1b2290e980000000053490532c008831 <|
  consChunk 288 0x8000000003e44e7e66ceb0ce80000000002659b6d8f7bec08000000005e10143855f2183 <|
  consChunk 288 0x800000000209f7e7bddb75408000000001c6dbc2ac89f36b800000000110bf878b0260ea <|
  consChunk 288 0x800000000032f8ce38e78eab80000000027a0ebb81da4713800000000044a74ba0285112 <|
  consChunk 288 0x800000000000000017da90b780000000002b046cd71e78d18000000001b367441709a63b <|
  0x8000000000042c11ec8371d08000000000042b71d8f35671800000000000000001cb478b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7857` pass. -/
theorem node7857_first : firstCheck 7857 node7857 = true := by
  cega

/-- The fields `13` to `24` of the node `7857` pass. -/
theorem node7857_second : fieldsCheck 13 12 7857 node7857 = true := by
  cega

/-- The stored value of the node `7858`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7858 : ℕ :=
  consChunk 288 0x7fffffffffffff6a03feb5e27fffffffffffff66698d2bb58000000000000094b5dd60b1 <|
  consChunk 288 0x7fffffffffffffaeeb9be23f80000000000000661b562941800000000000007c5a2f1d56 <|
  consChunk 288 0x80000000000000290a1fbd1f7fffffffffffffed3690697d8000000000000039274bc790 <|
  consChunk 288 0x7ffffffffffffff6a10f4959800000000000001319c3bbe17fffffffffffffe44f1bc922 <|
  consChunk 288 0x800000000000000d979dd295800000000000000b933f38e97ffffffffffffff0f07abd22 <|
  consChunk 288 0x80000000000000069509cac57ffffffffffffff2406b117d800000000000000044ae2d74 <|
  consChunk 288 0x800000000000000127e0b7847ffffffffffffff4140eccb680000000000000073c402be3 <|
  consChunk 288 0x8000000000000008767eb9c97fffffffffffffff799c2e21800000000000000bd6cc8c83 <|
  consChunk 288 0x8000000172a2c5f1426e2190800000015ac94fd0bce30eab7fffffffffffffffb07671f3 <|
  consChunk 288 0x80000000aa5c495e03dbbb2180000000e743bf852b2f94b78000000148552095ea773c63 <|
  consChunk 288 0x800000000948fdd502556bb680000000505f25d43b087f90800000007ef2489ccd38eeb1 <|
  consChunk 288 0x800000001041f7fb4d2bbb0080000000206c3c5e6412b5938000000036d2a94a718d9a85 <|
  consChunk 288 0x80000000016deb84f008eaa880000000088750fcff1b4f3780000000052efab1db06e387 <|
  consChunk 288 0x8000000003d711ef55278dd0800000000026bc6410f9222d8000000005d798db75c8092d <|
  consChunk 288 0x80000000020495589bf7f3a98000000001bc27d8ba9175bd800000000110eab36acc7d7f <|
  consChunk 288 0x800000000032196d4771182880000000026e5212b7ad8b3d800000000042de83d29a9767 <|
  consChunk 288 0x800000000000000017b3c4fa80000000002a8e72b86f1bf38000000001aa57446c6567c6 <|
  0x800000000004216c99d57b1280000000000420ccb1f93338800000000000000001c8b8d9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7858` pass. -/
theorem node7858_first : firstCheck 7858 node7858 = true := by
  cega

/-- The fields `13` to `24` of the node `7858` pass. -/
theorem node7858_second : fieldsCheck 13 12 7858 node7858 = true := by
  cega

/-- The stored value of the node `7859`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7859 : ℕ :=
  consChunk 288 0x7fffffffffffff6a287c56997fffffffffffff66a9ab0ed18000000000000094649254b7 <|
  consChunk 288 0x7fffffffffffffae747ce785800000000000006665fe5771800000000000007c6e468036 <|
  consChunk 288 0x80000000000000298da594fa7fffffffffffffed02e0e4058000000000000039ad36ab66 <|
  consChunk 288 0x7ffffffffffffff686988e3c800000000000001357abe8dc7fffffffffffffe3e8dc2679 <|
  consChunk 288 0x800000000000000d9f37ba1b800000000000000bae24e0067ffffffffffffff0d5147b39 <|
  consChunk 288 0x80000000000000068c7b1ebf7ffffffffffffff23be6f60b80000000000000003ea91621 <|
  consChunk 288 0x800000000000000129b326be7ffffffffffffff41472683f80000000000000073d44524d <|
  consChunk 288 0x80000000000000088be90c767fffffffffffffff6f918ddd800000000000000be1aa4da4 <|
  consChunk 288 0x800000016c56992de8b5aebb8000000154c98ca4374f739c7fffffffffffffffc19ef8ed <|
  consChunk 288 0x80000000a7e70b8c9fc98ca880000000e3ad6dadec0d07ff8000000142f3c87a70c853f3 <|
  consChunk 288 0x80000000092fa05e2f85644e800000004f736e38166fa317800000007d4890314a29f82b <|
  consChunk 288 0x80000000102b06db6d8ea7a680000000203041847f13c72c80000000364e93175ba63206 <|
  consChunk 288 0x8000000001677b28fca4cb2580000000087e9a17e6d3e2fd80000000052945f16d5f1ce4 <|
  consChunk 288 0x8000000003c9fe93245feaa78000000000272885b564b9458000000005ce444db60620cb <|
  consChunk 288 0x8000000001ff493277e8507a8000000001b19a49d533e99a8000000001111d7194925565 <|
  consChunk 288 0x80000000003133f8980c4f20800000000262c087d22d8631800000000041156a2f409e65 <|
  consChunk 288 0x8000000000000000178cb98880000000002a1360ca1e31e78000000001a15f2821865291 <|
  0x80000000000416c90e0f36e4800000000004162954100ce5800000000000000001c62880

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7859` pass. -/
theorem node7859_first : firstCheck 7859 node7859 = true := by
  cega

/-- The fields `13` to `24` of the node `7859` pass. -/
theorem node7859_second : fieldsCheck 13 12 7859 node7859 = true := by
  cega

/-- The stored value of the node `7860`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7860 : ℕ :=
  consChunk 288 0x7fffffffffffff6a57eccc577fffffffffffff66f48c15208000000000000094095438cf <|
  consChunk 288 0x7fffffffffffffae051d757e8000000000000066a79f4829800000000000007c7862987c <|
  consChunk 288 0x800000000000002a0d88e2837fffffffffffffecd1088573800000000000003a2d85059f <|
  consChunk 288 0x7ffffffffffffff66c13a0778000000000000013950d67047fffffffffffffe3845776e8 <|
  consChunk 288 0x800000000000000da6d0c708800000000000000bc816fef87ffffffffffffff0b996c85f <|
  consChunk 288 0x800000000000000683e0ae627ffffffffffffff23807731e8000000000000000391c29b7 <|
  consChunk 288 0x80000000000000012b6d07f77ffffffffffffff415d36ed380000000000000073d7f82e4 <|
  consChunk 288 0x80000000000000089fd635a97fffffffffffffff65bbd894800000000000000beae1c5fb <|
  consChunk 288 0x800000016615e6b4c3bd66d3800000014ed5a35052871e0f7fffffffffffffffd2ad2890 <|
  consChunk 288 0x80000000a573204241c95f2080000000e01b0aedd64504c1800000013d9aab897e6d4a5f <|
  consChunk 288 0x80000000091616fe365e25c0800000004e869933b3bb27d6800000007b9e832813322296 <|
  consChunk 288 0x800000001013a4ce67f68740800000001ff349fea43e59528000000035c925c89834c3ff <|
  consChunk 288 0x8000000001611f79ee5becd4800000000875ccdb84fbc4fb80000000052372a11b098c5a <|
  consChunk 288 0x8000000003bd15b9b1be12338000000000279dac7f75b7768000000005c50438248d4784 <|
  consChunk 288 0x8000000001fa139e190dffad8000000001a73411116a8a8b8000000001115775e236fabd <|
  consChunk 288 0x80000000003048283b4482978000000002575b37196261dc80000000003f4c200c5de52b <|
  consChunk 288 0x800000000000000017656f3a80000000002992ccee65496880000000019880ec5d5b55b4 <|
  0x8000000000040c27844763138000000000040b87fa50ebbb800000000000000001c39689

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7860` pass. -/
theorem node7860_first : firstCheck 7860 node7860 = true := by
  cega

/-- The fields `13` to `24` of the node `7860` pass. -/
theorem node7860_second : fieldsCheck 13 12 7860 node7860 = true := by
  cega

/-- The stored value of the node `7861`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7861 : ℕ :=
  consChunk 288 0x7fffffffffffff6a929e60397fffffffffffff674a8070d58000000000000093a3d6a8fe <|
  consChunk 288 0x7fffffffffffffad9dc87d1b8000000000000066dff0e0c1800000000000007c783b06e8 <|
  consChunk 288 0x800000000000002a89819f197fffffffffffffeca121cefb800000000000003aa7ee342a <|
  consChunk 288 0x7ffffffffffffff6519b069d8000000000000013d1b9d5447fffffffffffffe321ccae47 <|
  consChunk 288 0x800000000000000dae5490e6800000000000000be110ef617ffffffffffffff09e2117df <|
  consChunk 288 0x80000000000000067b341a037ffffffffffffff234d6293e80000000000000003402f5eb <|
  consChunk 288 0x80000000000000012d0ef3ad7ffffffffffffff4183691ec80000000000000073cef7c85 <|
  consChunk 288 0x8000000000000008b23ba76f7fffffffffffffff5c1e0806800000000000000bf26d568f <|
  consChunk 288 0x800000015fe132b7891c4b088000000148ee0a32ea3070f47fffffffffffffffe39b5042 <|
  consChunk 288 0x80000000a300d22e7f801efc80000000dc8cf566eef3918b80000001384a45a83fc5392d <|
  consChunk 288 0x8000000008fc6622064d8eb4800000004d98cd2dccfa324a8000000079f45cbb87aa1f91 <|
  consChunk 288 0x800000000ffbd51199c3a22f800000001fb560ef16129fde80000000354279b37202993e <|
  consChunk 288 0x80000000015ad8f5057a720880000000086ce96826cce93780000000051d8114cd39d840 <|
  consChunk 288 0x8000000003b0587f976f79ba8000000000281b6254b3d1b68000000005bbd8d7a7390061 <|
  consChunk 288 0x8000000001f4f494d6f7f7b480000000019cf61ba1609d03800000000111984cb070d1ec <|
  consChunk 288 0x80000000002f55b634f14cec80000000024c23068938a00b80000000003d82c738bbcda0 <|
  consChunk 288 0x8000000000000000173de6e88000000000290c48af50bc3b80000000018fbe5e4e247402 <|
  0x80000000000401883875af4880000000000400e8e0b5bcaa800000000000000001c102fd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7861` pass. -/
theorem node7861_first : firstCheck 7861 node7861 = true := by
  cega

/-- The fields `13` to `24` of the node `7861` pass. -/
theorem node7861_second : fieldsCheck 13 12 7861 node7861 = true := by
  cega

/-- The stored value of the node `7862`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7862 : ℕ :=
  consChunk 288 0x7fffffffffffff6ad8baeebc7fffffffffffff67abb25e50800000000000009333f19818 <|
  consChunk 288 0x7fffffffffffffad3eaf2a2880000000000000670ec7586b800000000000007c6da70694 <|
  consChunk 288 0x800000000000002b015b36847fffffffffffffec733fa6ce800000000000003b1c3f6d11 <|
  consChunk 288 0x7ffffffffffffff63741bd0b80000000000000140d8f409c7fffffffffffffe2c16a85f0 <|
  consChunk 288 0x800000000000000db5b76ddb800000000000000bf90f6c327ffffffffffffff082c8c000 <|
  consChunk 288 0x80000000000000067274c0f27ffffffffffffff23256caa580000000000000002f5b8f23 <|
  consChunk 288 0x80000000000000012e975fce7ffffffffffffff41b9a1ae780000000000000073b93af19 <|
  consChunk 288 0x8000000000000008c312a6157fffffffffffffff52b8888e800000000000000bf84c874d <|
  consChunk 288 0x8000000159b8e3381baea8d88000000143131bc8d98ab1487ffffffffffffffff465e51c <|
  consChunk 288 0x80000000a0905cf118d540ba80000000d90377a792e9e008800000013302f7c9c558a917 <|
  consChunk 288 0x8000000008e29147a6331cf9800000004caa28a1652d813b80000000784a4c4d201d10ac <|
  consChunk 288 0x800000000fe3991899192c14800000001f768dff6508b5018000000034baa182d0acdce0 <|
  consChunk 288 0x800000000154a7f526fb97c0800000000863eee37e0609a5800000000517710e6e4d57d4 <|
  consChunk 288 0x8000000003a3c77b4ac48dbb800000000028a141444fda7b8000000005b2c1b63d0945cc <|
  consChunk 288 0x8000000001efebdaa0d984a7800000000192e12793493dff800000000111df81da7c0ea0 <|
  consChunk 288 0x80000000002e5c7805243cc480000000024118788167127e80000000003bb99f4f80a3ee <|
  consChunk 288 0x8000000000000000171621718000000000287f6eeb3ad1da80000000018718fa05a8f203 <|
  0x800000000003f6eb61fd42b6800000000003f64c3ea3d725800000000000000001be6de4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7862` pass. -/
theorem node7862_first : firstCheck 7862 node7862 = true := by
  cega

/-- The fields `13` to `24` of the node `7862` pass. -/
theorem node7862_second : fieldsCheck 13 12 7862 node7862 = true := by
  cega

/-- The stored value of the node `7863`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7863 : ℕ :=
  consChunk 288 0x7fffffffffffff6b2a39843d7fffffffffffff681816f52e8000000000000092b9affe95 <|
  consChunk 288 0x7ffffffffffffface7df38668000000000000067341e0305800000000000007c58a9ae8f <|
  consChunk 288 0x800000000000002b74fbbb3d7fffffffffffffec476a8589800000000000003b8a63dabc <|
  consChunk 288 0x7ffffffffffffff61d105a8b8000000000000014487cd3d77fffffffffffffe263496e99 <|
  consChunk 288 0x800000000000000dbcf9d447800000000000000c101152097ffffffffffffff067951c61 <|
  consChunk 288 0x800000000000000669a9ca057ffffffffffffff23084b24d80000000000000002b275685 <|
  consChunk 288 0x800000000000000130021e9d7ffffffffffffff41ff398df8000000000000007396e2027 <|
  consChunk 288 0x8000000000000008d259b1d37fffffffffffffff498898d4800000000000000bfc85ee60 <|
  consChunk 288 0x80000001539d32bd1f1c0ff2800000013d450a42898120548000000000000000050c065a <|
  consChunk 288 0x800000009e21e6a0b3b3660180000000d57ec04a5bc9447d800000012dc4fc4441b56219 <|
  consChunk 288 0x8000000008c89a8e6120ae98800000004bbabe856d37dd6c8000000076a07031ab3ac9ab <|
  consChunk 288 0x800000000fcaefb673b4c8da800000001f36d3b30a5094a4800000003431a78781a2a0d9 <|
  consChunk 288 0x80000000014e8c9ea459e87e80000000085adb185e161eb880000000051141847de49e6d <|
  consChunk 288 0x80000000039762857f80fe998000000000292f04be5dc2e38000000005a9bd78cd820e71 <|
  consChunk 288 0x8000000001eaf90539ff1d49800000000188f5aae3059f338000000001122cc56fb7b3c0 <|
  consChunk 288 0x80000000002d5c760f23ec628000000002363b91e2a09abf800000000039f11e2cdab17f <|
  consChunk 288 0x800000000000000016ee1fb0800000000027ebf23eb4a04d80000000017e91d58b9991e9 <|
  0x800000000003ec512669af40800000000003ebb239a8f05d800000000000000001bbd747

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7863` pass. -/
theorem node7863_first : firstCheck 7863 node7863 = true := by
  cega

/-- The fields `13` to `24` of the node `7863` pass. -/
theorem node7863_second : fieldsCheck 13 12 7863 node7863 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
