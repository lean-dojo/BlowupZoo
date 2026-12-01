/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0990
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `8016` to `8023` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `8016` to `8023`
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

* `node8016` to `node8023`: the stored value of a node, `54` signed slots of
  width `96`.
* `node8016_first`, `_second` to `node8023_first`, `_second`: the two tests of a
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

/-- The stored value of the node `8016`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node8016 : ℕ :=
  consChunk 288 0x8000000000000000d1a513ff8000000000000000d6d698ea7fffffffffffffff3e21693a <|
  consChunk 288 0x8000000000000000bcf01e937fffffffffffffff41d5f7527fffffffffffffff3ad6336f <|
  consChunk 288 0x7fffffffffffffff470ecb2080000000000000003da7edc97fffffffffffffff4a47e1d1 <|
  consChunk 288 0x80000000000000007cfbcabe7fffffffffffffff62608eea8000000000000000b6eff65a <|
  consChunk 288 0x7fffffffffffffff76144c2c8000000000000000a3fa27028000000000000000986fe5ac <|
  consChunk 288 0x7fffffffffffffff40509a3b800000000000000010adaea67fffffffffffffff6afa4d4d <|
  consChunk 288 0x8000000000000000b3f10aef80000000000000008b1e0bd680000000000000005941056d <|
  consChunk 288 0x7fffffffffffffffc6b8c7c68000000000000000b0b8d2b47fffffffffffffffc3046c7c <|
  consChunk 288 0x800000000008a69441a455e7800000000007265aac0c96317fffffffffffffff5bf88866 <|
  consChunk 288 0x800000000006b03655285fda80000000000744af48a158c88000000000086328f70cfb6a <|
  consChunk 288 0x800000000000afb668e43e28800000000005f7a48482ab5180000000000688736db067ed <|
  consChunk 288 0x800000000004648fc8e1c28c800000000005ef9575ac911e8000000000061ffb1a45ddc6 <|
  consChunk 288 0x800000000004a54d93c1b266800000000004167ab5948d8b800000000002bb86b079a4d6 <|
  consChunk 288 0x8000000000001514f129cea5800000000003d66e279dfd658000000000035890aac2e516 <|
  consChunk 288 0x800000000003614a54f718e78000000000016136150825ae8000000000065ea788813da7 <|
  consChunk 288 0x8000000000056699d75f0312800000000000ab204096f5f580000000000597f94c785404 <|
  consChunk 288 0x8000000000000000005aa29f800000000004a6ee15e373378000000000009530485c1793 <|
  0x8000000000003b29b529f42f80000000000006ed3ba2e53c8000000000000000058c766a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `8016` pass. -/
theorem node8016_first : firstCheck 8016 node8016 = true := by
  cega

/-- The fields `13` to `24` of the node `8016` pass. -/
theorem node8016_second : fieldsCheck 13 12 8016 node8016 = true := by
  cega

/-- The stored value of the node `8017`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node8017 : ℕ :=
  consChunk 288 0x8000000000000000bdf49d738000000000000000c28b0f1e7fffffffffffffff503f8f4c <|
  consChunk 288 0x8000000000000000aacf613b7fffffffffffffff53f309b87fffffffffffffff4d83ea7e <|
  consChunk 288 0x7fffffffffffffff593c3413800000000000000037bceb887fffffffffffffff5bf3a9f5 <|
  consChunk 288 0x8000000000000000700ab0d17fffffffffffffff722cd5c48000000000000000a4b0af25 <|
  consChunk 288 0x7fffffffffffffff8408ea5c800000000000000090b444e480000000000000008909af2c <|
  consChunk 288 0x7fffffffffffffff54e659ed8000000000000000100c02197fffffffffffffff7b5e9f3d <|
  consChunk 288 0x8000000000000000a01f355280000000000000007cbe72e180000000000000004ef9d22f <|
  consChunk 288 0x7fffffffffffffffcc8c81a980000000000000009d8a77947fffffffffffffffc8f18294 <|
  consChunk 288 0x800000000007d9ca380b15408000000000067af1a923edb87fffffffffffffff6db70f72 <|
  consChunk 288 0x8000000000061ca2e0813126800000000006a0d0fbf580ee800000000007a15e3fc6122d <|
  consChunk 288 0x800000000000a132886837fc800000000005769df4ca2364800000000005fa8db1cc6e3b <|
  consChunk 288 0x800000000004049be38917f28000000000056e12379afaa38000000000059bbb8fad9562 <|
  consChunk 288 0x8000000000041c5bb9bf43c8800000000003bc969fc3e6d38000000000027ca28bc23adc <|
  consChunk 288 0x800000000000130c5fffe54a80000000000374060fe2f6b48000000000030eb2731b83bf <|
  consChunk 288 0x8000000000031436737610648000000000013a0fafcbba30800000000005c2c709f22184 <|
  consChunk 288 0x800000000004dff917e716268000000000009cd26b9689c4800000000005082fcef95a3d <|
  consChunk 288 0x8000000000000000004fbfec80000000000433cf479d4bd780000000000087c22b6ed2fe <|
  0x8000000000003a0bd8413ef080000000000006aa59836a148000000000000000056729ec

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `8017` pass. -/
theorem node8017_first : firstCheck 8017 node8017 = true := by
  cega

/-- The fields `13` to `24` of the node `8017` pass. -/
theorem node8017_second : fieldsCheck 13 12 8017 node8017 = true := by
  cega

/-- The stored value of the node `8018`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node8018 : ℕ :=
  consChunk 288 0x8000000000000000aa2aa1b88000000000000000ae2e983a7fffffffffffffff627c7014 <|
  consChunk 288 0x800000000000000098b605c77fffffffffffffff6613335b7fffffffffffffff603cea7f <|
  consChunk 288 0x7fffffffffffffff6b401b3d800000000000000031d4a1ee7fffffffffffffff6d85b943 <|
  consChunk 288 0x80000000000000006369278a7fffffffffffffff81bd7e12800000000000000092af8151 <|
  consChunk 288 0x7fffffffffffffff91bebc0e80000000000000007e889e7a800000000000000079e6c55d <|
  consChunk 288 0x7fffffffffffffff68c8a00680000000000000000f203faa7fffffffffffffff8b196901 <|
  consChunk 288 0x80000000000000008d1c3deb80000000000000006eb560228000000000000000453bcd29 <|
  consChunk 288 0x7fffffffffffffffd243b57080000000000000008b1155b57fffffffffffffffced59cda <|
  consChunk 288 0x80000000000706d9a907d6ab800000000005ca7df4b17d1f7fffffffffffffff7ed1fd03 <|
  consChunk 288 0x80000000000583001e974c56800000000005f6c2da0684ea800000000006d8e22104244e <|
  consChunk 288 0x80000000000091f671e08d2d800000000004f028f48f06b680000000000566867632ff06 <|
  consChunk 288 0x800000000003a1437bf843cf800000000004e7df13c6f869800000000005121483c58fcf <|
  consChunk 288 0x8000000000039a87b6cdc8a68000000000035fc3a4c062488000000000023ca278e98351 <|
  consChunk 288 0x80000000000010e3e3c1dcab800000000003132f190228fb800000000002c27c99834267 <|
  consChunk 288 0x800000000002c59a3c8c8d28800000000001148b013988a8800000000005273f4739c559 <|
  consChunk 288 0x8000000000045a767055d6228000000000008dddc8dfdd2d8000000000047acd6971ad5f <|
  consChunk 288 0x800000000000000000458b62800000000003c16cc18d77948000000000007a14674e5bdb <|
  0x800000000000385b96f5783380000000000006485243aad280000000000000000558f6a0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `8018` pass. -/
theorem node8018_first : firstCheck 8018 node8018 = true := by
  cega

/-- The fields `13` to `24` of the node `8018` pass. -/
theorem node8018_second : fieldsCheck 13 12 8018 node8018 = true := by
  cega

/-- The stored value of the node `8019`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node8019 : ℕ :=
  consChunk 288 0x8000000000000000968ae72c80000000000000009a054e677fffffffffffffff74982481 <|
  consChunk 288 0x800000000000000086dc18587fffffffffffffff77fc46fc7fffffffffffffff72c384cd <|
  consChunk 288 0x7fffffffffffffff7ce9343580000000000000002c01383c7fffffffffffffff7ecb2630 <|
  consChunk 288 0x80000000000000005730800d7fffffffffffffff90ec792280000000000000008119d5aa <|
  consChunk 288 0x7fffffffffffffff9f164c9980000000000000006d7df6da80000000000000006b2a57d9 <|
  consChunk 288 0x7fffffffffffffff7bd977a180000000000000000dfa38957fffffffffffffff9a17c25e <|
  consChunk 288 0x80000000000000007afe83938000000000000000611ee73280000000000000003c0cf949 <|
  consChunk 288 0x7fffffffffffffffd7d1d0f180000000000000007966878d7fffffffffffffffd4a036b3 <|
  consChunk 288 0x80000000000637d981ec26aa8000000000051e1455e971127fffffffffffffff8f3160c6 <|
  consChunk 288 0x800000000004e91f824b6e248000000000054d90bc77cbdb80000000000612e6b1d946db <|
  consChunk 288 0x800000000000828035f4667a800000000004685df8303224800000000004d177d15f4082 <|
  consChunk 288 0x8000000000033cd09df61835800000000004603dd22a68e780000000000486cdb28edb4e <|
  consChunk 288 0x800000000003202995d6003980000000000301fc526c846e800000000001fcaab3a221e7 <|
  consChunk 288 0x8000000000000edb93f3a12f800000000002b4c74d2bc43e800000000002758d1c35c534 <|
  consChunk 288 0x80000000000276cc25725314800000000000f0dab3cac5f38000000000048deb606b7ee1 <|
  consChunk 288 0x800000000003d7678e979d058000000000007eace356326f800000000003f10b5285fd05 <|
  consChunk 288 0x8000000000000000003c061680000000000350f0fa9334c28000000000006c6bdcb180c2 <|
  0x80000000000036115e85058880000000000005c871dff5a280000000000000000564572e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `8019` pass. -/
theorem node8019_first : firstCheck 8019 node8019 = true := by
  cega

/-- The fields `13` to `24` of the node `8019` pass. -/
theorem node8019_second : fieldsCheck 13 12 8019 node8019 = true := by
  cega

/-- The stored value of the node `8020`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node8020 : ℕ :=
  consChunk 288 0x8000000000000000835464478000000000000000864e6fc17fffffffffffffff865758b0 <|
  consChunk 288 0x80000000000000007575ce677fffffffffffffff897823227fffffffffffffff84de61f1 <|
  consChunk 288 0x7fffffffffffffff8e096d68800000000000000026539fec7fffffffffffffff8f947284 <|
  consChunk 288 0x80000000000000004b7882717fffffffffffffff9f9613728000000000000000701a30a9 <|
  consChunk 288 0x7fffffffffffffffabf1f8b080000000000000005d9ab89980000000000000005cf57f4b <|
  consChunk 288 0x7fffffffffffffff8dfc8ab480000000000000000ca8d57a7fffffffffffffffa847cac5 <|
  consChunk 288 0x800000000000000069db45d580000000000000005415a21e800000000000000033731314 <|
  consChunk 288 0x7fffffffffffffffdd2ada94800000000000000068a1f05c7fffffffffffffffda41a230 <|
  consChunk 288 0x800000000005766e7e67de558000000000047e57c13d95617fffffffffffffff9ebe6ac4 <|
  consChunk 288 0x80000000000454c5d3126ffe800000000004ac21543cd4a1800000000005584fb83d7bc8 <|
  consChunk 288 0x800000000000734f64f70842800000000003e35cb1570c50800000000004407d544f539b <|
  consChunk 288 0x800000000002d98f55c98ca7800000000003da75cfabfcf5800000000003fdb79dfe9949 <|
  consChunk 288 0x800000000002ad946375225b800000000002a539e5265851800000000001bdde2fd6d9bd <|
  consChunk 288 0x8000000000000d30c4e663ba80000000000259a9173b2952800000000002297d8a5f1e2d <|
  consChunk 288 0x800000000002291c16fcdcea800000000000cf2e27e44eaa800000000003f89eae461779 <|
  consChunk 288 0x800000000003581d028be0fe8000000000006fa54ebf75298000000000036c1cac1ff023 <|
  consChunk 288 0x80000000000000000033310f800000000002e3828236a5038000000000005f0a0a84f0df <|
  0x80000000000033365f3da7168000000000000530b07c419c8000000000000000058b1307

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `8020` pass. -/
theorem node8020_first : firstCheck 8020 node8020 = true := by
  cega

/-- The fields `13` to `24` of the node `8020` pass. -/
theorem node8020_second : fieldsCheck 13 12 8020 node8020 = true := by
  cega

/-- The stored value of the node `8021`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node8021 : ℕ :=
  consChunk 288 0x800000000000000070c11351800000000000000073442e217fffffffffffffff97837ef0 <|
  consChunk 288 0x800000000000000064b36d197fffffffffffffff9a54cfc07fffffffffffffff9658a49d <|
  consChunk 288 0x7fffffffffffffff9e760502800000000000000020db8cf27fffffffffffffff9fb5a14a <|
  consChunk 288 0x8000000000000000405760fb7fffffffffffffffad9906e680000000000000005fd81e72 <|
  consChunk 288 0x7fffffffffffffffb836033280000000000000004ee4f7fc80000000000000004f6729e1 <|
  consChunk 288 0x7fffffffffffffff9f17360b80000000000000000b3a06477fffffffffffffffb598b16b <|
  consChunk 288 0x800000000000000059c6966b800000000000000047b297ea80000000000000002b7392f2 <|
  consChunk 288 0x7fffffffffffffffe24386d6800000000000000058da27f77fffffffffffffffdfab1e70 <|
  consChunk 288 0x800000000004c6bf28fc3758800000000003eed457a47a277fffffffffffffffad638113 <|
  consChunk 288 0x800000000003c8feca1e1f5380000000000415d5374d359b800000000004ad211f785dea <|
  consChunk 288 0x80000000000064b2c470ad6980000000000363b1c6e8dd8c800000000003b67fa6d19f98 <|
  consChunk 288 0x8000000000027930dbb2708280000000000358da688401eb800000000003795a3f27f8ea <|
  consChunk 288 0x80000000000243128f1a624d8000000000024b022a8c31f380000000000181220ab5938f <|
  consChunk 288 0x8000000000000bf714b45688800000000002029fb1d85eb3800000000001df8ac9d07bb1 <|
  consChunk 288 0x800000000001dda43404cda3800000000000afac879331c080000000000368f997ea4c44 <|
  consChunk 288 0x800000000002ddd5a12e7efb800000000000610e2076c324800000000002ed23ff24a256 <|
  consChunk 288 0x8000000000000000002b0d438000000000027a3a55ed7fab800000000000521fcaa673c4 <|
  0x800000000000309ea683593e80000000000004adc386958a800000000000000005a26f47

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `8021` pass. -/
theorem node8021_first : firstCheck 8021 node8021 = true := by
  cega

/-- The fields `13` to `24` of the node `8021` pass. -/
theorem node8021_second : fieldsCheck 13 12 8021 node8021 = true := by
  cega

/-- The stored value of the node `8022`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node8022 : ℕ :=
  consChunk 288 0x80000000000000005f065b8e8000000000000000611c1a6b7fffffffffffffffa7ea6c71 <|
  consChunk 288 0x800000000000000054c199597fffffffffffffffaa6427d17fffffffffffffffa7018b57 <|
  consChunk 288 0x7fffffffffffffffae074ba680000000000000001ba78dbb7fffffffffffffffaf05f219 <|
  consChunk 288 0x800000000000000035e1cdec7fffffffffffffffbad6556280000000000000005078655d <|
  consChunk 288 0x7fffffffffffffffc3c881288000000000000000416270b18000000000000000429c36a8 <|
  consChunk 288 0x7fffffffffffffffaf10819e800000000000000009bacc987fffffffffffffffc1faaff1 <|
  consChunk 288 0x80000000000000004ad355c080000000000000003c0d3fd180000000000000002413a9dc <|
  consChunk 288 0x7fffffffffffffffe711402480000000000000004a2472ae7fffffffffffffffe4ced9a8 <|
  consChunk 288 0x800000000004251e5df0354e8000000000036bdd3f9d8aaa7fffffffffffffffbb0c4b73 <|
  consChunk 288 0x80000000000344cec64379b280000000000388e8a6cbdaff8000000000040e598eaaf23e <|
  consChunk 288 0x80000000000056aeb307446e800000000002e98733116a97800000000003331bb49d0287 <|
  consChunk 288 0x8000000000021c7a577c4262800000000002dc49cd0962c3800000000002fa47fd4008a7 <|
  consChunk 288 0x800000000001e0e4718abc11800000000001f42cba42649580000000000146fdfe79f702 <|
  consChunk 288 0x8000000000000b06c349b707800000000001b0603557cfce8000000000019868d046a618 <|
  consChunk 288 0x80000000000195321bfb044b8000000000009272dc19f151800000000002e052c86ee77d <|
  consChunk 288 0x80000000000269b734d2ed0780000000000053053497ed7b800000000002752ceb88a2ce <|
  consChunk 288 0x800000000000000000239b95800000000002161e321ddad280000000000045c818a33239 <|
  0x8000000000002f98d57a7786800000000000047b22854c2a80000000000000000558afc0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `8022` pass. -/
theorem node8022_first : firstCheck 8022 node8022 = true := by
  cega

/-- The fields `13` to `24` of the node `8022` pass. -/
theorem node8022_second : fieldsCheck 13 12 8022 node8022 = true := by
  cega

/-- The stored value of the node `8023`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node8023 : ℕ :=
  consChunk 288 0x80000000000000004e55c8e580000000000000005007e2857fffffffffffffffb75da451 <|
  consChunk 288 0x800000000000000045c9db8e7fffffffffffffffb97b48f37fffffffffffffffb6abd000 <|
  consChunk 288 0x7fffffffffffffffbc984127800000000000000016c532237fffffffffffffffbd5f7171 <|
  consChunk 288 0x80000000000000002c2b20707fffffffffffffffc7310ab78000000000000000421d5857 <|
  consChunk 288 0x7fffffffffffffffce91338c800000000000000035187f04800000000000000036afa567 <|
  consChunk 288 0x7fffffffffffffffbdd10dd080000000000000000837539b7fffffffffffffffcd5f0117 <|
  consChunk 288 0x80000000000000003d1332518000000000000000313b91ab80000000000000001d5838ad <|
  consChunk 288 0x7fffffffffffffffeb8a25e080000000000000003c94bcfb7fffffffffffffffe99fe7c6 <|
  consChunk 288 0x800000000003888903609b89800000000002ecdb9354268d7fffffffffffffffc7a5bb8c <|
  consChunk 288 0x800000000002c46f025d48ed800000000003000d8d05543980000000000374298adb5153 <|
  consChunk 288 0x8000000000004912e9ee32a18000000000027357d019d78c800000000002b3a09f2bb65b <|
  consChunk 288 0x800000000001c384c64c070180000000000264948375dc1b8000000000027fad3c44c7f4 <|
  consChunk 288 0x80000000000187421d0da099800000000001a1107943cf5a8000000000010fb47d3dac30 <|
  consChunk 288 0x8000000000000a0f0bac89bb800000000001638c2e97ecdf800000000001546681c23e5e <|
  consChunk 288 0x800000000001505943891dac8000000000007796bb0fbe3e8000000000025fc57b53c391 <|
  consChunk 288 0x800000000001fccfeef38887800000000000458b4a88ceee800000000002052d6a023004 <|
  consChunk 288 0x8000000000000000001cdcd9800000000001b82111a50e338000000000003a0e8d2a7a34 <|
  0x8000000000002e4f69edb64b800000000000043d48d05724800000000000000005159af8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `8023` pass. -/
theorem node8023_first : firstCheck 8023 node8023 = true := by
  cega

/-- The fields `13` to `24` of the node `8023` pass. -/
theorem node8023_second : fieldsCheck 13 12 8023 node8023 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
