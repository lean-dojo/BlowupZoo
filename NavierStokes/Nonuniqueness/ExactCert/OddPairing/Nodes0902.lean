/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0890
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7216` to `7223` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7216` to `7223`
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

* `node7216` to `node7223`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7216_first`, `_second` to `node7223_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7216`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7216 : ℕ :=
  consChunk 288 0x8000000000006ee659bdab197fffffffffff526bb7af543b800000000001167b477edbcd <|
  consChunk 288 0x8000000000003e10d44a38bc8000000000001967bc90443e7fffffffffffe09ed6ce22d0 <|
  consChunk 288 0x7ffffffffffff1b3cb46026d8000000000000077c0ef7316800000000000101060fc9938 <|
  consChunk 288 0x8000000000000ff19858e28d80000000000018e44224a9fd8000000000001790f24dabf3 <|
  consChunk 288 0x800000000000020ced16c2d77ffffffffffff8fbcb9eed35800000000000125cccad4bca <|
  consChunk 288 0x8000000000000070587a74807ffffffffffffa0a63253b677fffffffffffff0c0a5d928d <|
  consChunk 288 0x80000000000006f8af1cb7fb8000000000000bdd38454f617ffffffffffff4375b109848 <|
  consChunk 288 0x7ffffffffffff41a896ee3a37ffffffffffff8979c71e1e08000000000000a0b1459b5f1 <|
  consChunk 288 0x80000007e6f1d5191ac1410080000004089a87e7c7b57d3f80000000000000ac8578df5b <|
  consChunk 288 0x8000000103bef16e4f4dc63780000001274b950b85b590e28000000332ab7f510c6b8d9c <|
  consChunk 288 0x80000000129384871a6269f78000000045d168acf0252b2980000000a3f8eb1a7ef71c9b <|
  consChunk 288 0x80000000119840b26791b568800000001f02ae1ef28facae8000000041016e28b799aee8 <|
  consChunk 288 0x8000000005d77f76a98d2576800000000caf182239969c588000000007907177efdfe23c <|
  consChunk 288 0x8000000007d4e82db4aebe4880000000001c84ee15387b5c8000000005d42f0cb5224056 <|
  consChunk 288 0x80000000032682e00738907580000000033d7c9f5b15227f8000000001756d1047983268 <|
  consChunk 288 0x80000000005080298df229998000000002fa9b7fbfc1a63b8000000000522a19d0f0616f <|
  consChunk 288 0x800000000000071c0e9e846a8000000000155a038969939b8000000002d7d868eeb4795d <|
  0x800000000013ddaf8c8d0e8e800000000013f9d73fefdb4e8000000000000002518f64b3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7216` pass. -/
theorem node7216_first : firstCheck 7216 node7216 = true := by
  cega

/-- The fields `13` to `24` of the node `7216` pass. -/
theorem node7216_second : fieldsCheck 13 12 7216 node7216 = true := by
  cega

/-- The stored value of the node `7217`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7217 : ℕ :=
  consChunk 288 0x80000000000057d4ee8b94d67fffffffffff31d472c663f0800000000001268512c78f4f <|
  consChunk 288 0x80000000000033b2920826178000000000002628b6cac1037fffffffffffee576b978ff6 <|
  consChunk 288 0x7ffffffffffff8a7ea51216f7ffffffffffffcd478ed732e800000000000161d99e1408b <|
  consChunk 288 0x8000000000000d3020a9334e8000000000001bd2b192cd0a8000000000001386b984347e <|
  consChunk 288 0x80000000000003615877ac077ffffffffffffb00367bc15d8000000000000f63700d5f6d <|
  consChunk 288 0x80000000000001bc494809927ffffffffffff7ab67b814947ffffffffffffecc4edfc403 <|
  consChunk 288 0x800000000000076db4e4f9ea8000000000000a8e49060a8b7ffffffffffff592bd125aed <|
  consChunk 288 0x7ffffffffffff5c0978c10c87ffffffffffff8e92ac6cbc88000000000000b1fb9140279 <|
  consChunk 288 0x80000007aeff7fbbed7df2e080000003fed1591b458f16f880000000000000ea2d4fcc6a <|
  consChunk 288 0x80000000fa169403eb111d6e800000011b062be3b20eb9dd800000030bf58c0b27e03683 <|
  consChunk 288 0x8000000011d2a51f7e69437380000000436c6b6f12352158800000009c55372ecc7e0938 <|
  consChunk 288 0x800000001115df52626d0a15800000001db856da1ba0ffcf800000003e1cf7b8a6724bd3 <|
  consChunk 288 0x80000000059456c6baa902a5800000000c20855990a239428000000007292ec7cae7115c <|
  consChunk 288 0x800000000784fdec72436e0780000000001c6b767b34f9288000000005a1f0d2de74ec82 <|
  consChunk 288 0x8000000003070b5bdd1f2b85800000000319d1d4ae927c07800000000166a7377ac260b7 <|
  consChunk 288 0x80000000004f91d1b325ceaf8000000002dfebca4f6a94cf80000000005363ffd2466347 <|
  consChunk 288 0x80000000000006efc00093728000000000160765dc39f5098000000002b5ad595ec56280 <|
  0x8000000000135acf464a16d88000000000137350fc1440dc80000000000000024a3f230a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7217` pass. -/
theorem node7217_first : firstCheck 7217 node7217 = true := by
  cega

/-- The fields `13` to `24` of the node `7217` pass. -/
theorem node7217_second : fieldsCheck 13 12 7217 node7217 = true := by
  cega

/-- The stored value of the node `7218`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7218 : ℕ :=
  consChunk 288 0x800000000000422a291598467fffffffffff13a4dfc808fa80000000000135167ad25766 <|
  consChunk 288 0x80000000000029eca2926e758000000000003206c5e813e17ffffffffffffb2959c9b539 <|
  consChunk 288 0x7fffffffffffff31cbebc7107ffffffffffff96ce50a309a8000000000001bb1ca254c50 <|
  consChunk 288 0x8000000000000a93efc3b7148000000000001e7e1bf2c3f48000000000000fbcbe34a84f <|
  consChunk 288 0x8000000000000495adad28467ffffffffffffce477b93f638000000000000c8cce7be235 <|
  consChunk 288 0x80000000000002f4b264be6c7ffffffffffff5792874d8ab7ffffffffffffe8c8efaf3a6 <|
  consChunk 288 0x80000000000007da4178b9f3800000000000094a6f4f8f467ffffffffffff6da9dee4ca7 <|
  consChunk 288 0x7ffffffffffff756cfec7e867ffffffffffff93da953ed318000000000000c153e901f0b <|
  consChunk 288 0x800000077d13b9ea3f11c03280000003f6b1abec1b81a0508000000000000129667782c4 <|
  consChunk 288 0x80000000f1608b91028b2018800000010fd4d71fbe85e10780000002e840561ded59904f <|
  consChunk 288 0x800000001121e1638e9e3263800000004147147d699de2b48000000095420b957b6ae7e9 <|
  consChunk 288 0x8000000010a2f8d844ed3eb1800000001c86dbba7548ace1800000003b7820f8508e491e <|
  consChunk 288 0x800000000556c3a503c41ae4800000000b9bd0dd761224068000000006c9f867247967fc <|
  consChunk 288 0x80000000073cf97f3bd52de480000000001c626f9ade7d4b8000000005745922ee68432a <|
  consChunk 288 0x8000000002e95991d9296bc08000000002f8a495c59d3de2800000000159a3be66ae23f2 <|
  consChunk 288 0x80000000004e94fd25af43f98000000002c805104e1f8cb7800000000054d9558b973f2e <|
  consChunk 288 0x80000000000006c460f71afd800000000016bd0d9f134e75800000000295c7cde5e53d25 <|
  0x800000000012d9877d3e4c84800000000012ee8174979213800000000000000242e1a037

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7218` pass. -/
theorem node7218_first : firstCheck 7218 node7218 = true := by
  cega

/-- The fields `13` to `24` of the node `7218` pass. -/
theorem node7218_second : fieldsCheck 13 12 7218 node7218 = true := by
  cega

/-- The stored value of the node `7219`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7219 : ℕ :=
  consChunk 288 0x8000000000002dda69b8fe8b7ffffffffffef7c69f1658d4800000000001423f2e85a6a0 <|
  consChunk 288 0x80000000000020ba4d03f2e68000000000003d09d07dfc0f800000000000071c875cc537 <|
  consChunk 288 0x8000000000000554862206db7ffffffffffff63f383df16b80000000000020d1b35089e6 <|
  consChunk 288 0x800000000000081c5b285c5c80000000000020e9257519938000000000000c308aecca6a <|
  consChunk 288 0x80000000000005abc0c5c44d7ffffffffffffea98eaebfb180000000000009d824f887c5 <|
  consChunk 288 0x8000000000000419b07986d77ffffffffffff3723932213a7ffffffffffffe4cf61ea318 <|
  consChunk 288 0x800000000000083e4d66ede680000000000008115cec16ea7ffffffffffff80f9acf0703 <|
  consChunk 288 0x7ffffffffffff8dd05a441217ffffffffffff994f9b904508000000000000ced3546f57d <|
  consChunk 288 0x8000000750b843beb8b7c9c480000003f011b8583ca736458000000000000169b10228e8 <|
  consChunk 288 0x80000000e98bee3bda7153d38000000105a58223b93e1ecd80000002c75e6f8c404b55ed <|
  consChunk 288 0x8000000010802f9fd2c4af52800000003f5c7a7826a9d279800000008eb73eb1d43109d2 <|
  consChunk 288 0x80000000103e2f6bf5f946d9800000001b6cace4c104d2f280000000390f2a2fddb76af4 <|
  consChunk 288 0x80000000051e6dfb7c4ad5df800000000b208da83253e71d80000000067267a63aeb1231 <|
  consChunk 288 0x8000000006fc451dae2b522480000000001c6a9fba2893d580000000054b024cf6bde5e9 <|
  consChunk 288 0x8000000002cd5f221fea6b288000000002d9d0d310152fb180000000014e4819068c4b92 <|
  consChunk 288 0x80000000004d8b1424c7c1328000000002b2a30df3db746c80000000005684519bd5357c <|
  consChunk 288 0x8000000000000699ec604d5d8000000000177b327e863a2d80000000027817f28e11c587 <|
  0x80000000001259d7241031d68000000000126b67568e44c680000000000000023b7851be

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7219` pass. -/
theorem node7219_first : firstCheck 7219 node7219 = true := by
  cega

/-- The fields `13` to `24` of the node `7219` pass. -/
theorem node7219_second : fieldsCheck 13 12 7219 node7219 = true := by
  cega

/-- The stored value of the node `7220`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7220 : ℕ :=
  consChunk 288 0x8000000000001ad9f01e05707ffffffffffede234285f9458000000000014e0ec6f4e4d4 <|
  consChunk 288 0x8000000000001816c6089b908000000000004739cb1b17918000000000001238ebfe58d5 <|
  consChunk 288 0x8000000000000b133fc36a0f7ffffffffffff3499bebbe958000000000002582194ddb5c <|
  consChunk 288 0x80000000000005c8a8e1b602800000000000231676f0002980000000000008dfa96eabae <|
  consChunk 288 0x80000000000006a55dda49be80000000000000507e83bd4c8000000000000744ab5e8767 <|
  consChunk 288 0x800000000000052b6e32786f7ffffffffffff1952451ef0e7ffffffffffffe0db1994200 <|
  consChunk 288 0x8000000000000899d645bbed80000000000006e2c99d82df7ffffffffffff93252db65dd <|
  consChunk 288 0x7ffffffffffffa5315702d1b7ffffffffffff9eef5e3f5408000000000000da92e87c932 <|
  consChunk 288 0x80000007297ce273a412ed0280000003eaca69a2a385d8cf80000000000001aa90b70996 <|
  consChunk 288 0x80000000e2889ddd8be7b21880000000fc66e866bbdc918d80000002a9243dcc6799fdea <|
  consChunk 288 0x800000000fec908c82c13a23800000003da7f8d4840c074b8000000088acf7344eab031c <|
  consChunk 288 0x800000000fe63996a14e84ba800000001a684e6ce1e5a1828000000036de770e1cbed99a <|
  consChunk 288 0x8000000004eb011c54e962d4800000000aae51d267ce7daf80000000062217595d6d8645 <|
  consChunk 288 0x8000000006c2517c2820611f80000000001c84b4d3a6f8418000000005258e1a1a546111 <|
  consChunk 288 0x8000000002b30eca8458d3f48000000002bd33e57214dfd080000000014479a1f9a14fd6 <|
  consChunk 288 0x80000000004c75bdbc49459480000000029f867457d763aa8000000000585f0258ef2251 <|
  consChunk 288 0x80000000000006705d61923980000000001841fa6b5097a680000000025c8cdb38d038be <|
  0x800000000011dbb98456956a800000000011e9fd21a8ed5f80000000000000023404a585

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7220` pass. -/
theorem node7220_first : firstCheck 7220 node7220 = true := by
  cega

/-- The fields `13` to `24` of the node `7220` pass. -/
theorem node7220_second : fieldsCheck 13 12 7220 node7220 = true := by
  cega

/-- The stored value of the node `7221`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7221 : ℕ :=
  consChunk 288 0x800000000000091ce7a9ecaa7ffffffffffec6a460c1ae788000000000015894bbef803b <|
  consChunk 288 0x8000000000000ffd35d9ed76800000000000509eb041d9cc8000000000001c8688744587 <|
  consChunk 288 0x80000000000010712c2e872a7ffffffffffff08a322bed6080000000000029c7bd85a180 <|
  consChunk 288 0x80000000000003981152ac948000000000002508bae9082980000000000005c7a5a78c32 <|
  consChunk 288 0x800000000000078447591a3780000000000001da4d32c30580000000000004d195b5c3fb <|
  consChunk 288 0x800000000000062a233d3dec7fffffffffffefe06cb17a977ffffffffffffdceeff0c2fa <|
  consChunk 288 0x80000000000008ecdef367f580000000000005be732fc1c47ffffffffffffa4366957f81 <|
  consChunk 288 0x7ffffffffffffbb8e5ab982b7ffffffffffffa4b70cca0548000000000000e4abaa3ac9d <|
  consChunk 288 0x8000000706f7463b7db5728c80000003e6b743b7acdc22cb80000000000001eb8d762109 <|
  consChunk 288 0x80000000dc4745860f17da2f80000000f408943a02ae7a43800000028d67fa17693a7271 <|
  consChunk 288 0x800000000f660f6d69f48a63800000003c252e5c8466fbac80000000831bacc1d9a2e763 <|
  consChunk 288 0x800000000f99e1c259ce6ab28000000019785820f224b9998000000034e28efdb8252aea <|
  consChunk 288 0x8000000004bc2bc63c6c513d800000000a44b6a950ae6d3c8000000005d8a42c2dab758e <|
  consChunk 288 0x80000000068e95dec38eba9080000000001cb1420691bab8800000000503a5703e04b124 <|
  consChunk 288 0x80000000029a5c52f6f069568000000002a2ac8ca59f99db80000000013c1dc035d0f5b6 <|
  consChunk 288 0x80000000004b56d77ca7046980000000028e74bde643653380000000005a635ab2d94014 <|
  consChunk 288 0x8000000000000647af613df280000000001911752267c70c8000000002431499d1a020b4 <|
  0x8000000000115f32981483788000000000116a4603568ea680000000000000022c880208

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7221` pass. -/
theorem node7221_first : firstCheck 7221 node7221 = true := by
  cega

/-- The fields `13` to `24` of the node `7221` pass. -/
theorem node7221_second : fieldsCheck 13 12 7221 node7221 = true := by
  cega

/-- The stored value of the node `7222`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7222 : ℕ :=
  consChunk 288 0x7ffffffffffff897743e1c137ffffffffffeb133a83d653980000000000161e05854ad91 <|
  consChunk 288 0x8000000000000868beb01d1e800000000000594078064147800000000000260d5da954ae <|
  consChunk 288 0x800000000000157186a70f287fffffffffffedff183ecb9b8000000000002da759954e45 <|
  consChunk 288 0x8000000000000189c14a758080000000000026c29a4f394a80000000000002e61109ffa9 <|
  consChunk 288 0x800000000000084a341e4c898000000000000348029e233c800000000000027e15d635df <|
  consChunk 288 0x80000000000007161301355f7fffffffffffee528fb629f07ffffffffffffd90e0147d0e <|
  consChunk 288 0x80000000000009376ff2245880000000000004a41db9b8577ffffffffffffb4377460415 <|
  consChunk 288 0x7ffffffffffffd0e662b4caf7ffffffffffffaaa375bd0bd8000000000000ed36713c087 <|
  consChunk 288 0x80000006e8c2e6f24e4eb07280000003e3b6455b17145eaa800000000000022c3379529f <|
  consChunk 288 0x80000000d6b9552a9647b2ad80000000ec7adba5d35625db800000027401ae490121beda <|
  consChunk 288 0x800000000eebc20a9f7d1827800000003acffb0304cfaba2800000007dfc27b22bbef3ae <|
  consChunk 288 0x800000000f580579b28b316480000000189b751a3c7d98638000000033181cea6ed350da <|
  consChunk 288 0x800000000491a02557b35b8d8000000009e358aa49ec24d9800000000595acdf72c2e472 <|
  consChunk 288 0x80000000066090166e2358a880000000001cf0bf464050a98000000004e4f7e957c4d1f7 <|
  consChunk 288 0x8000000002833c75aa36355e80000000028a1aec79fc7d1f8000000001351a0140709d02 <|
  consChunk 288 0x80000000004a306ccdf376ef80000000027f37f9895912c880000000005c8b42944b47cd <|
  consChunk 288 0x800000000000061fde00ab3f800000000019e9971265a69e80000000022b9c546a3e61ec <|
  0x800000000010e43ca195ba7e800000000010ec3c054c846580000000000000022503c4e7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7222` pass. -/
theorem node7222_first : firstCheck 7222 node7222 = true := by
  cega

/-- The fields `13` to `24` of the node `7222` pass. -/
theorem node7222_second : fieldsCheck 13 12 7222 node7222 = true := by
  cega

/-- The stored value of the node `7223`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7223 : ℕ :=
  consChunk 288 0x7fffffffffffe93dbea826f37ffffffffffe9dbaf121d9958000000000016a00aec0cb72 <|
  consChunk 288 0x8000000000000154832c149180000000000061270fd1bda48000000000002ed563efdc19 <|
  consChunk 288 0x8000000000001a178d9d94ce7fffffffffffeba66900899380000000000031259a13a4bb <|
  consChunk 288 0x7fffffffffffff9cdc2e16578000000000002846b92ebce5800000000000003885eebe94 <|
  consChunk 288 0x80000000000008f8cd8e53e1800000000000049aa7b4437a80000000000000495d1ebe18 <|
  consChunk 288 0x80000000000007ef8b3a98437fffffffffffecea0759bb237ffffffffffffd53b082dcb6 <|
  consChunk 288 0x800000000000097997c7d1cd800000000000039393e85a277ffffffffffffc332672ae9e <|
  consChunk 288 0x7ffffffffffffe5390083d927ffffffffffffb0b1166b60f8000000000000f44bcae2a1f <|
  consChunk 288 0x80000006ce80da32dd70625880000003e1a7c91038436baa800000000000026c13855f13 <|
  consChunk 288 0x80000000d1d0fc00cfd171ad80000000e5aedbbcd6fda134800000025ccb2ed93fa06162 <|
  consChunk 288 0x800000000e7cc88a84756b608000000039a47d3e7fdb71e38000000079477ffed9d0c47e <|
  consChunk 288 0x800000000f1f94814284c3158000000017d063177cabdc0c80000000317bee952de00217 <|
  consChunk 288 0x80000000046b13d1a5b996a5800000000989d763fbe57103800000000558d2724ab6c437 <|
  consChunk 288 0x800000000637c46de0e4bd0580000000001d438af45b3a758000000004c93b63b0d4ae48 <|
  consChunk 288 0x80000000026da4c1878a28808000000002736089819e86f880000000012f542a612c50b9 <|
  consChunk 288 0x80000000004904aeca13a15f8000000002719e906a6212de80000000005ed0a938bae004 <|
  consChunk 288 0x80000000000005f8e516b50c80000000001aca33dd27d1ef800000000216105af417e3ed <|
  0x80000000001077b9ad131a758000000000106fddee927e3980000000000000021d79a287

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7223` pass. -/
theorem node7223_first : firstCheck 7223 node7223 = true := by
  cega

/-- The fields `13` to `24` of the node `7223` pass. -/
theorem node7223_second : fieldsCheck 13 12 7223 node7223 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
