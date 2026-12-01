/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.OddExteriorValues.Field0
public import NavierStokes.Nonuniqueness.Determinant.OddExteriorValues.Field1
public import NavierStokes.Nonuniqueness.Determinant.OddExteriorValues.Field2
public import NavierStokes.Nonuniqueness.Determinant.OddExteriorValues.Field3
public import NavierStokes.Nonuniqueness.Determinant.OddExteriorValues.Field4
public import NavierStokes.Nonuniqueness.Determinant.OddExteriorValues.Field5
public import NavierStokes.Nonuniqueness.Determinant.OddExteriorValues.Field6
public import NavierStokes.Nonuniqueness.Determinant.OddExteriorValues.Field7
public import NavierStokes.Nonuniqueness.Determinant.OddExteriorValues.Field8
public import NavierStokes.Nonuniqueness.Determinant.OddExteriorValues.Field9
public import NavierStokes.Nonuniqueness.Determinant.OddExteriorValues.Field10
public import NavierStokes.Nonuniqueness.Determinant.OddExteriorValues.Field11
public import NavierStokes.Nonuniqueness.Determinant.OddExteriorValues.Field12
public import NavierStokes.Nonuniqueness.Determinant.OddExteriorValues.Field13
public import NavierStokes.Nonuniqueness.Determinant.OddExteriorValues.Field14
public import NavierStokes.Nonuniqueness.Determinant.OddExteriorValues.Field15
public import NavierStokes.Nonuniqueness.Determinant.OddExteriorValues.Field16
public import NavierStokes.Nonuniqueness.Determinant.OddExteriorValues.Field17
public import NavierStokes.Nonuniqueness.Determinant.OddExteriorValues.Field18
public import NavierStokes.Nonuniqueness.Determinant.OddExteriorValues.Field19
public import NavierStokes.Nonuniqueness.Determinant.OddExteriorValues.Field20
public import NavierStokes.Nonuniqueness.Determinant.OddExteriorValues.Field21
public import NavierStokes.Nonuniqueness.Determinant.OddExteriorValues.Field22
public import NavierStokes.Nonuniqueness.Determinant.OddExteriorValues.Field23
public import NavierStokes.Nonuniqueness.Determinant.OddExteriorValues.Field24

/-!
# The values of the odd exterior program

The values `oddExtValue a k` of the 25 fields (the modules `OddExteriorValues.Field<a>`)
as a table.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The values of the odd exterior program. -/
def oddExtValueTable : Fin 25 → Fin 3 → ℤ := ![
  ![13813243001559064979214703160407427143172096,
    21316483092861934438910470913376225396785152,
    3587099554176809141688755442086383606038528],
  ![8982714462121884950003721509735200774946816,
    14625027920543527300435850237511193460211712,
    3212915757867713249964877506319191308763136],
  ![5535941100966255034147802825432300684574720,
    7762495382738516512193420106586417527783424,
    2922868764113873437554896907504879222390784],
  ![4517425820184277340575141505653331483426816,
    5365744430981272075658542235344975599239168,
    3156076831943963865032455495315578312982528],
  ![4240004083549624954322619861232683804000256,
    3870071343012507289329117304969611567431680,
    2969146545246730272065268772048617033433088],
  ![3923623498278143415020332039714305315700736,
    3221488381802086759850516400862435033481216,
    3015476471724330241752163454923941399232512],
  ![4039468800727897916193350244076876648939520,
    3603796668550059666823514060499019280678912,
    2914215888894556868161128921364899215966208],
  ![4543736535678055639784886877201361864491008,
    4134445782714813084050711793510843918057472,
    3399155898674287509414177829562555204632576],
  ![3613969756005124718748765773638382487601152,
    3552820018070158475826256222126347515330560,
    2965927350217840377239753336550417203986432],
  ![3800353596011727513373153182516730319077376,
    3657820680876598063685652522088095253266432,
    2623528166764453917036064927862213376737280],
  ![4365380943304465049581291339417867367481344,
    3732496495568532337161521046900268705775616,
    2700140992176047857026176360731585000243200],
  ![3325388685067509881881758844504181363441664,
    3672635083996552269696084880109904117366784,
    2773438631365732164908171230570342499221504],
  ![3848775043621946704312492212587858697650176,
    3383825566096228767672114854783841940013056,
    2544453726022402648412963092738107625177088],
  ![2817032530429898143288237321654962806849536,
    2888651460188457436828434715366946456469504,
    2449130261269094834138192809448690612961280],
  ![4082355196462678729224466731238888835383296,
    3415747254360838287067900478466216266825728,
    2409937279776469025357916360030909690019840],
  ![2965007785093615235071532498028058883391488,
    3269894239932293522005629556942828292276224,
    2365124597207475392133380443002008160698368],
  ![3515150352783326739154615242489092232445952,
    3227510694998965149063560005606535062880256,
    2831250548761991781781339436718596017094656],
  ![3168147021139387318595138729744366693253120,
    3025785192267619596172785940301666740338688,
    2646604706357444647390226553117145388023808],
  ![3119152530999476193397322756820604869410816,
    2858122200146447543053020460539388727918592,
    3010496715331097633654240505847261868589056],
  ![3914260885429789693710725523124670055841792,
    3419411913874967950629577185928443695464448,
    2635871348937051284838031488028843738398720],
  ![3213931208418812101903145328986074188087296,
    2954239571978787907332986396747730153373696,
    2582840156272062553792314790870338882240512],
  ![3548257740158446978774202812415663099346944,
    3369344824632645643326949721171333978521600,
    2890945958196796942019353271958890463100928],
  ![2669888035453168107742833457043275506515968,
    3168675955458609230914031179951121579638784,
    2105459056712323127886112125674477225771008],
  ![3494304745265464279446024791402446409170944,
    3521769736424647293516776627918763241504768,
    2928601623090874916849473175000979170131968],
  ![3031620612700303119423900175892989136863232,
    3678321184637941166703239318124413626875904,
    2835008989840942126356301101561666714992640]]

/-- For every field `a : Fin 25` and component `k : Fin 3`, the stored integer table is exactly the
odd exterior program value, collecting all 75 component certificates. -/
theorem oddExtValue_eq_table (a : Fin 25) (k : Fin 3) :
    oddExtValue a k = oddExtValueTable a k := by
  fin_cases a <;> fin_cases k
  exacts [oddExtValue_0_0, oddExtValue_0_1, oddExtValue_0_2, oddExtValue_1_0, oddExtValue_1_1,
    oddExtValue_1_2, oddExtValue_2_0, oddExtValue_2_1, oddExtValue_2_2, oddExtValue_3_0,
    oddExtValue_3_1, oddExtValue_3_2, oddExtValue_4_0, oddExtValue_4_1, oddExtValue_4_2,
    oddExtValue_5_0, oddExtValue_5_1, oddExtValue_5_2, oddExtValue_6_0, oddExtValue_6_1,
    oddExtValue_6_2, oddExtValue_7_0, oddExtValue_7_1, oddExtValue_7_2, oddExtValue_8_0,
    oddExtValue_8_1, oddExtValue_8_2, oddExtValue_9_0, oddExtValue_9_1, oddExtValue_9_2,
    oddExtValue_10_0, oddExtValue_10_1, oddExtValue_10_2, oddExtValue_11_0, oddExtValue_11_1,
    oddExtValue_11_2, oddExtValue_12_0, oddExtValue_12_1, oddExtValue_12_2, oddExtValue_13_0,
    oddExtValue_13_1, oddExtValue_13_2, oddExtValue_14_0, oddExtValue_14_1, oddExtValue_14_2,
    oddExtValue_15_0, oddExtValue_15_1, oddExtValue_15_2, oddExtValue_16_0, oddExtValue_16_1,
    oddExtValue_16_2, oddExtValue_17_0, oddExtValue_17_1, oddExtValue_17_2, oddExtValue_18_0,
    oddExtValue_18_1, oddExtValue_18_2, oddExtValue_19_0, oddExtValue_19_1, oddExtValue_19_2,
    oddExtValue_20_0, oddExtValue_20_1, oddExtValue_20_2, oddExtValue_21_0, oddExtValue_21_1,
    oddExtValue_21_2, oddExtValue_22_0, oddExtValue_22_1, oddExtValue_22_2, oddExtValue_23_0,
    oddExtValue_23_1, oddExtValue_23_2, oddExtValue_24_0, oddExtValue_24_1, oddExtValue_24_2]

end NavierStokes.Nonuniqueness.Determinant
