/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0617
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5032` to `5039` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5032` to `5039`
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

* `node5032` to `node5039`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5032_first`, `_second` to `node5039_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5032`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5032 : ℕ :=
  consChunk 288 0x80000000000014fa50c53552800000000000623edbef4cac7fffffffffffa2a6f631ac78 <|
  consChunk 288 0x8000000000000b762d8b887e7fffffffffffe84f33fc34597fffffffffffe7ce5238b644 <|
  consChunk 288 0x7ffffffffffff9687e23dbfe8000000000000594f91b788c7ffffffffffff0fe28e5cbd9 <|
  consChunk 288 0x80000000000002e1239506027ffffffffffffd157bd61df88000000000000a1d4d8525d2 <|
  consChunk 288 0x7ffffffffffffe002eedc1357ffffffffffffcf42606ec8280000000000006275704ea2f <|
  consChunk 288 0x7ffffffffffffdcc979a09b180000000000003cb172fc24080000000000000c1be352293 <|
  consChunk 288 0x7fffffffffffff44f82726fb80000000000001a28166dd317ffffffffffffdf1fb0f51bc <|
  consChunk 288 0x7ffffffffffffe4b5f2b4a1f7fffffffffffffe9a17a59437ffffffffffffd88d9e96e04 <|
  consChunk 288 0x80000000050175ab80ebfbea800000000915f5a57e02db917ffffffffffffff28d17d733 <|
  consChunk 288 0x8000000002ccc148941af17e800000000070d4ce734fcfcc80000000066b1fba4b13142e <|
  consChunk 288 0x80000000000f725552bbaea980000000015bafcd257f95bb8000000000260a39d0a9cee1 <|
  consChunk 288 0x80000000000757c102b0f921800000000072105d933d415a800000000011081f8f285b8a <|
  consChunk 288 0x80000000000427c512f845c98000000000523cedcc29da988000000000116435e86d0c41 <|
  consChunk 288 0x80000000000710273602dc3180000000000e8a040642202f8000000000025fe7df4836ee <|
  consChunk 288 0x800000000001b21159e2c1538000000000029b0398562e18800000000014c5f23ca87496 <|
  consChunk 288 0x80000000000afcb35f98ceb38000000000042d0994420ecc800000000009c51fc83ceb66 <|
  consChunk 288 0x8000000000000bada69aaed38000000000088e3060650ea18000000000027645318e8dd8 <|
  0x800000000000c1a93d3499608000000000022f101bf099c48000000000000002a71d97f9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5032` pass. -/
theorem node5032_first : firstCheck 5032 node5032 = true := by
  cega

/-- The fields `13` to `24` of the node `5032` pass. -/
theorem node5032_second : fieldsCheck 13 12 5032 node5032 = true := by
  cega

/-- The stored value of the node `5033`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5033 : ℕ :=
  consChunk 288 0x800000000000149786bb68d68000000000005f1c73f3aa907fffffffffffa59ca6a947d9 <|
  consChunk 288 0x8000000000000b33c205705a7fffffffffffe8f907e160937fffffffffffe876e160edb8 <|
  consChunk 288 0x7ffffffffffff98cb2225268800000000000056965b47b1f7ffffffffffff16c2805753b <|
  consChunk 288 0x80000000000002cdf2e6806f7ffffffffffffd251da7bb2780000000000009d256c85f0b <|
  consChunk 288 0x7ffffffffffffe0fb0495cb97ffffffffffffd08c0f3661d80000000000005fc817fe46c <|
  consChunk 288 0x7ffffffffffffdd8fa6cd7c180000000000003b4215ca56380000000000000bbd4e7d0a4 <|
  consChunk 288 0x7fffffffffffff4c4b34e9f480000000000001916168d0da7ffffffffffffdff7ad6003d <|
  consChunk 288 0x7ffffffffffffe5d78d07d0f7fffffffffffffeb7dc6f2aa7ffffffffffffd93aaaeec87 <|
  consChunk 288 0x8000000003b8cbe974c7704c8000000008387df6ecc11c057ffffffffffffff8bb9ba33d <|
  consChunk 288 0x80000000025442e8c13ec57f800000000051eb83a06a3134800000000552cd9417970767 <|
  consChunk 288 0x80000000000fb99adffb1211800000000128b74f7fa8ece080000000001bc60397b2826e <|
  consChunk 288 0x800000000004f7aac1d0d3e0800000000062088a7bdfa0cf80000000000bf23924b252d9 <|
  consChunk 288 0x8000000000035c1ae010e15b800000000048f360de9cd5d5800000000010671846fee615 <|
  consChunk 288 0x800000000005e156b037849b80000000000d0a1a62235f7880000000000207e9d144ea9a <|
  consChunk 288 0x800000000001339b48b630598000000000022d97209e8028800000000013498c27ba2fb8 <|
  consChunk 288 0x80000000000a41d5e343d1c1800000000003a2d7f7fed6598000000000088602fe73ab73 <|
  consChunk 288 0x8000000000000b336bbae866800000000008204014718a6e800000000001ca2cb0aed5fd <|
  0x800000000000c0f102e07b89800000000002252ddf6a9d81800000000000000296156d25

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5033` pass. -/
theorem node5033_first : firstCheck 5033 node5033 = true := by
  cega

/-- The fields `13` to `24` of the node `5033` pass. -/
theorem node5033_second : fieldsCheck 13 12 5033 node5033 = true := by
  cega

/-- The stored value of the node `5034`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5034 : ℕ :=
  consChunk 288 0x800000000000142b0a8965298000000000005c003618e11c7fffffffffffa885e783060a <|
  consChunk 288 0x8000000000000aed2bfe33357fffffffffffe9a4669516fb7fffffffffffe922f63fa17b <|
  consChunk 288 0x7ffffffffffff9b3bcaca285800000000000053d45446a6f7ffffffffffff1da5fa29229 <|
  consChunk 288 0x80000000000002ba40b5b8207ffffffffffffd368f6430d8800000000000098779695da2 <|
  consChunk 288 0x7ffffffffffffe200e96290d7ffffffffffffd1dc9d5060e80000000000005d1b895cb7b <|
  consChunk 288 0x7ffffffffffffde5753ee026800000000000039c89ce6aec80000000000000b605eb8833 <|
  consChunk 288 0x7fffffffffffff538adf206b80000000000001803148f1e47ffffffffffffe0d43aa6bd2 <|
  consChunk 288 0x7ffffffffffffe6f4feec4da7fffffffffffffed53813bfd7ffffffffffffd9f3de6d22d <|
  consChunk 288 0x8000000002c58cac6e4a1808800000000794c2effd4a5a2c7ffffffffffffffe6dc241c0 <|
  consChunk 288 0x8000000001f23ed8e7220a1c80000000003c05749e7c369180000000046f6681ecf4f65e <|
  consChunk 288 0x80000000000ffa480ed3a9848000000000fe7eac98cfa6bd800000000014d1e5bdb02a2e <|
  consChunk 288 0x800000000003712789166bd2800000000054bcb3203bfd2e800000000008783aa9393c00 <|
  consChunk 288 0x800000000002be1cf2772a018000000000410380a2e90e1080000000000f6fda69cfeb78 <|
  consChunk 288 0x800000000004f1f5d93551a780000000000bb76c537b68e2800000000001f6791625db04 <|
  consChunk 288 0x800000000000ea9a0859b035800000000001d63180cce945800000000011f3e31cfc431d <|
  consChunk 288 0x800000000009921f406875a1800000000003348bb3a3e3d580000000000774002fca996c <|
  consChunk 288 0x8000000000000abe79fe59eb800000000007b8a1806ca52280000000000148c99863035d <|
  0x800000000000c03e4bfe88b88000000000021b99324f09d18000000000000002859329d4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5034` pass. -/
theorem node5034_first : firstCheck 5034 node5034 = true := by
  cega

/-- The fields `13` to `24` of the node `5034` pass. -/
theorem node5034_second : fieldsCheck 13 12 5034 node5034 = true := by
  cega

/-- The stored value of the node `5035`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5035 : ℕ :=
  consChunk 288 0x80000000000013b689ec4cd880000000000058ece997e0cb7fffffffffffab615729430e <|
  consChunk 288 0x8000000000000aa35815af1a7fffffffffffea506f36ae2d7fffffffffffe9d1440b0c95 <|
  consChunk 288 0x7ffffffffffff9dd0a65fda48000000000000510eae5b9db7ffffffffffff2485f5184b0 <|
  consChunk 288 0x80000000000002a6427d4f9f7ffffffffffffd497f68573b800000000000093cfdaa4c49 <|
  consChunk 288 0x7ffffffffffffe31166d8b1a7ffffffffffffd331793b6de80000000000005a71d78f77b <|
  consChunk 288 0x7ffffffffffffdf1ff6369b2800000000000038481ccd97980000000000000b04c0c17ee <|
  consChunk 288 0x7fffffffffffff5ab7405768800000000000016f07f7e6b17ffffffffffffe1b3b00ad1a <|
  consChunk 288 0x7ffffffffffffe80d92fe0337fffffffffffffef196d778e7ffffffffffffdab6d4b8b21 <|
  consChunk 288 0x800000000212d6beb733042380000000071d5d251ab564c88000000000000003a7563a93 <|
  consChunk 288 0x8000000001a2703cc5b5b81080000000002cb93944bc93018000000003b6be06f1b16dda <|
  consChunk 288 0x8000000000102b43cde721908000000000db76c5a45bce348000000000103b18dc6b5e48 <|
  consChunk 288 0x80000000000287f40a6e5a82800000000049afebd5608637800000000006281f7792f6bd <|
  consChunk 288 0x800000000002435ed4d8813880000000003a3736aa368baa80000000000e807fcddf7073 <|
  consChunk 288 0x8000000000043475a8c291e780000000000a8c887e8786308000000000021378462de292 <|
  consChunk 288 0x800000000000c85cbca210ba8000000000019030c8c20c94800000000010c06e4c29063c <|
  consChunk 288 0x800000000008ed6d71e6ad64800000000002dc820f91c59d80000000000688a54bf5e92e <|
  consChunk 288 0x8000000000000a4ea0da4cf3800000000007570181aceff4800000000000e8eec6f764e1 <|
  0x800000000000bf8fc9a5b27b800000000002124eade424de80000000000000027592e9ef

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5035` pass. -/
theorem node5035_first : firstCheck 5035 node5035 = true := by
  cega

/-- The fields `13` to `24` of the node `5035` pass. -/
theorem node5035_second : fieldsCheck 13 12 5035 node5035 = true := by
  cega

/-- The stored value of the node `5036`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5036 : ℕ :=
  consChunk 288 0x800000000000133b9be10e0d80000000000055e50dfd88a27fffffffffffae2db43e0f71 <|
  consChunk 288 0x8000000000000a571f3d09d87fffffffffffeafc4df535597fffffffffffea809bb8ca29 <|
  consChunk 288 0x7ffffffffffffa0812f5456880000000000004e4a06446227ffffffffffff2b5bc27d99c <|
  consChunk 288 0x80000000000002922652b98a7ffffffffffffd5da055a2ea80000000000008f326ccf420 <|
  consChunk 288 0x7ffffffffffffe429771d3e67ffffffffffffd4884f77e4e800000000000057cd0657de1 <|
  consChunk 288 0x7ffffffffffffdfe8ff1db99800000000000036c362b9eb780000000000000aaa41bd8c7 <|
  consChunk 288 0x7fffffffffffff61cef5348c800000000000015dfb85fb497ffffffffffffe2948d7d7ab <|
  consChunk 288 0x7ffffffffffffe920990f47d7ffffffffffffff0c8a731aa7ffffffffffffdb815f53003 <|
  consChunk 288 0x80000000019080b61f9a46338000000006c7ad677ae1dfc580000000000000086cef9b6a <|
  consChunk 288 0x8000000001615d8b4f12f78380000000002232579a8e206780000000032092ee1b35ab3c <|
  consChunk 288 0x800000000010479ef11769628000000000be56dd8a46882980000000000d4bc55ebaa84e <|
  consChunk 288 0x8000000000020ddc8ac9df328000000000407b8368fa74b8800000000004aba38abdcb44 <|
  consChunk 288 0x800000000001e3c56b82b5cc80000000003460e85b2222e880000000000d9aa35de94176 <|
  consChunk 288 0x8000000000039e2c18958ebb8000000000098493f5ff05428000000000024cf02835fece <|
  consChunk 288 0x800000000000c17d863b76ab80000000000157ec3349f29880000000000fab2f9c21e744 <|
  consChunk 288 0x800000000008537bf3b50af1800000000002963f68dff555800000000005be5b7d0edab7 <|
  consChunk 288 0x80000000000009e3af70fd10800000000006fb0af20c84ca800000000000a335d63af8a9 <|
  0x800000000000bee47096f49d800000000002094b2f101a1980000000000000026610c976

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5036` pass. -/
theorem node5036_first : firstCheck 5036 node5036 = true := by
  cega

/-- The fields `13` to `24` of the node `5036` pass. -/
theorem node5036_second : fieldsCheck 13 12 5036 node5036 = true := by
  cega

/-- The stored value of the node `5037`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5037 : ℕ :=
  consChunk 288 0x80000000000012bbbb3d1abb80000000000052ead6152da07fffffffffffb0e9e33336bc <|
  consChunk 288 0x8000000000000a0945c1d4887fffffffffffeba73f6a74727fffffffffffeb2fed806976 <|
  consChunk 288 0x7ffffffffffffa3459d8e21980000000000004b8a663ff5e7ffffffffffff32212cab217 <|
  consChunk 288 0x800000000000027e13929a5f7ffffffffffffd72aa034c3580000000000008aa3234b119 <|
  consChunk 288 0x7ffffffffffffe5464e3d70a7ffffffffffffd5df0d46f9f8000000000000552efe2e4dc <|
  consChunk 288 0x7ffffffffffffe0b1df8a6988000000000000353cf2e1b0480000000000000a50c63d0d9 <|
  consChunk 288 0x7fffffffffffff68cfae112b800000000000014d209c60c57ffffffffffffe3757d17a1d <|
  consChunk 288 0x7ffffffffffffea2d6ce56377ffffffffffffff25c5913987ffffffffffffdc5185d048b <|
  consChunk 288 0x80000000013221bb140fbd8e80000000068b58f5a9b8df8c800000000000000cc3babdb3 <|
  consChunk 288 0x80000000012c349618a8279680000000001b112c13599a3c8000000002a637128ad0cc79 <|
  consChunk 288 0x8000000000104d63333564a08000000000a610a5ab80088d80000000000b7d8aa084b6f8 <|
  consChunk 288 0x800000000001dfe4724fd7e4800000000038cb240bcd429c800000000003c249c9e9b02d <|
  consChunk 288 0x800000000001990b18e4eb3c80000000002f5a26f015c2eb80000000000cbf79d77cbd7c <|
  consChunk 288 0x80000000000326ba8401f1238000000000089b40d0620afe80000000000295c1fac4b863 <|
  consChunk 288 0x800000000000cd3f6d6824a28000000000012a81d1befe6480000000000eb0a094fc513b <|
  consChunk 288 0x800000000007c3eb06ead9438000000000025e326c50d63d800000000005105092f15db8 <|
  consChunk 288 0x800000000000097d74ebb13f800000000006a468fee2b4d980000000000071b07546d314 <|
  0x800000000000be3b6fa31df6800000000002008bcf36b3c880000000000000025708e8f0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5037` pass. -/
theorem node5037_first : firstCheck 5037 node5037 = true := by
  cega

/-- The fields `13` to `24` of the node `5037` pass. -/
theorem node5037_second : fieldsCheck 13 12 5037 node5037 = true := by
  cega

/-- The stored value of the node `5038`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5038 : ℕ :=
  consChunk 288 0x8000000000001238432f722c8000000000005000265e590f7fffffffffffb394f197c044 <|
  consChunk 288 0x80000000000009ba7b04ca027fffffffffffec5092c676ce7fffffffffffebde4933e9ec <|
  consChunk 288 0x7ffffffffffffa616ed5f3c5800000000000048d34b3c7a87ffffffffffff38d08d2343b <|
  consChunk 288 0x800000000000026a2b7d8f9b7ffffffffffffd885a265503800000000000086256de77d3 <|
  consChunk 288 0x7ffffffffffffe665605aaa07ffffffffffffd733e0ec46780000000000005299839a86c <|
  consChunk 288 0x7ffffffffffffe17a0afd286800000000000033b70877481800000000000009f84394864 <|
  consChunk 288 0x7fffffffffffff6fb699e191800000000000013c8a206ed17ffffffffffffe455530a678 <|
  consChunk 288 0x7ffffffffffffeb337abbd287ffffffffffffff3d16e035a7ffffffffffffdd25852c72e <|
  consChunk 288 0x8000000000ee469a3c0ac7eb800000000661daa9272fdf018000000000000010b145bfae <|
  consChunk 288 0x800000000100ac585f33da8680000000001650e67c422ed4800000000242458fc1bbc6d8 <|
  consChunk 288 0x8000000000103ca782f9d642800000000091c628af203c8580000000000a6ea478f6c353 <|
  consChunk 288 0x800000000001e3ef44c2c43f800000000032599685e1a15e8000000000033c86161b9c81 <|
  consChunk 288 0x8000000000015e5b10d8f7b580000000002b0290bcd2f31b80000000000befd903565571 <|
  consChunk 288 0x800000000002c791970de5e9800000000007ccc32cfc62d6800000000002e496f7ee6b50 <|
  consChunk 288 0x800000000000e5076702fc9e80000000000105ad86cbff3580000000000dcda25ddad4c3 <|
  consChunk 288 0x8000000000073e4665afbfe98000000000023183458c7faf8000000000047a60bb3818a8 <|
  consChunk 288 0x800000000000091bc0c953ee80000000000652c8e0df48ab8000000000004fa561bfdca6 <|
  0x800000000000c09134e90862800000000001f80dddfba45c800000000000000248777178

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5038` pass. -/
theorem node5038_first : firstCheck 5038 node5038 = true := by
  cega

/-- The fields `13` to `24` of the node `5038` pass. -/
theorem node5038_second : fieldsCheck 13 12 5038 node5038 = true := by
  cega

/-- The stored value of the node `5039`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5039 : ℕ :=
  consChunk 288 0x80000000000011b26d37c7008000000000004d269623d8de7fffffffffffb62e17a32c77 <|
  consChunk 288 0x800000000000096b59a8dc7e7fffffffffffecf7ab1702727fffffffffffec8addc376d0 <|
  consChunk 288 0x7ffffffffffffa8eee219b3580000000000004627abb72847ffffffffffff3f64dafa08f <|
  consChunk 288 0x800000000000025689c173907ffffffffffffd9e74c53110800000000000081bc513630c <|
  consChunk 288 0x7ffffffffffffe78465a734e7ffffffffffffd885380c35e8000000000000500e30d6880 <|
  consChunk 288 0x7ffffffffffffe240faca0aa8000000000000323396d2d65800000000000009a0bb4d626 <|
  consChunk 288 0x7fffffffffffff7680ae5fbe800000000000012c48f4b59f7ffffffffffffe5330c675ad <|
  consChunk 288 0x7ffffffffffffec32420a35f7ffffffffffffff5263ec68e7ffffffffffffddfbce97c13 <|
  consChunk 288 0x8000000000bdccc2868b5616800000000646269c477dafb480000000000000143b56d6e9 <|
  consChunk 288 0x8000000000dcebd41f6f115d80000000001332a3d9ead86e8000000001f06579fef2733a <|
  consChunk 288 0x80000000001016dc01ccca1f800000000080c15b825add6a800000000009d93f0bdbe106 <|
  consChunk 288 0x80000000000206d6d974ee3580000000002cee13d313fb80800000000002f7da905bfc9f <|
  consChunk 288 0x800000000001300044b496588000000000273edf767140a780000000000b2c4161fb71f1 <|
  consChunk 288 0x8000000000027b8e015b45c280000000000715c53aa37b9b80000000000333030e2e13dd <|
  consChunk 288 0x80000000000103ec938b53b7800000000000e7a7dada84ff80000000000cff70f8da2d53 <|
  consChunk 288 0x800000000006c20b716142278000000000020decc2db1b30800000000003f901114d3377 <|
  consChunk 288 0x80000000000008be632212b280000000000605dafc9b11fa8000000000003957c656cca6 <|
  0x800000000000c319a276ba77800000000001efced118971280000000000000023a589824

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5039` pass. -/
theorem node5039_first : firstCheck 5039 node5039 = true := by
  cega

/-- The fields `13` to `24` of the node `5039` pass. -/
theorem node5039_second : fieldsCheck 13 12 5039 node5039 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
