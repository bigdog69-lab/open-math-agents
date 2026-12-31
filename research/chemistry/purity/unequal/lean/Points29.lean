import Series

namespace FermionOffset.Pt29s31

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 91 1 2237940039285380274899124224

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 85 1 4484082340058021676940506,
   unpack 79 1 72701357856667970394513,
   unpack 75 1 29850236462221498214599,
   unpack 77 1 31544965017287968696904,
   unpack 71 1 2012687102685825174447,
   unpack 64 1 16851507320404718674,
   unpack 74 1 4652098453878599384944,
   unpack 67 1 132725627781399942529,
   unpack 63 1 7557956527106777065,
   unpack 59 1 572519199908628253,
   unpack 71 1 236063452432520189933,
   unpack 63 1 2257617073103853414,
   unpack 57 1 20115551632028487,
   unpack 53 1 645758330142230,
   unpack 53 1 657575339110243,
   unpack 68 1 52625437209165492974,
   unpack 59 1 563443443090739379,
   unpack 57 1 121731854229981094,
   unpack 54 1 15500136603377774,
   unpack 49 1 502752366117852,
   unpack 48 1 265728940017844,
   unpack 66 1 18096813640920775033,
   unpack 59 1 28866742702796345,
   unpack 55 1 7120231679022707,
   unpack 50 1 186554864176814,
   unpack 48 1 19191695319539,
   unpack 44 1 14395164245299,
   unpack 43 1 1530723217680,
   unpack 61 1 364027510994795045,
   unpack 55 1 33424027953334633,
   unpack 49 1 459397576878698,
   unpack 48 1 260036494378621,
   unpack 46 1 11101618124709,
   unpack 43 1 7356916554217,
   unpack 41 1 549716487109,
   unpack 36 1 60674955737,
   unpack 61 1 549430774845719184,
   unpack 54 1 2628257125346604,
   unpack 50 1 153016299275892,
   unpack 45 1 35164809406408,
   unpack 44 1 343702481964,
   unpack 41 1 1886116489029,
   unpack 39 1 120351347499,
   unpack 32 1 4000965933,
   unpack 33 1 2037623781,
   unpack 58 1 57867199466625709,
   unpack 51 1 1865916013158429,
   unpack 47 1 9803117281488,
   unpack 46 1 54178371192200,
   unpack 42 1 534623035306,
   unpack 40 1 930821625716,
   unpack 36 1 9105063215,
   unpack 34 1 15202994178,
   unpack 27 1 101701234,
   unpack 30 1 828486501,
   unpack 57 1 26606339131698427,
   unpack 50 1 897260691168186,
   unpack 47 1 27596239219379,
   unpack 44 1 14207525314072,
   unpack 41 1 283408319851,
   unpack 38 1 218178848034,
   unpack 35 1 1390888990,
   unpack 30 1 874130689,
   unpack 30 1 103438412,
   unpack 23 1 6459039,
   unpack 26 1 2079292,
   unpack 54 1 1629870779794566,
   unpack 50 1 861212273338875,
   unpack 46 1 13555876533235,
   unpack 43 1 7664284430516,
   unpack 40 1 195982990080,
   unpack 37 1 107083107182,
   unpack 34 1 2745069693,
   unpack 30 1 867479153,
   unpack 28 1 14279248,
   unpack 26 1 61481091,
   unpack 23 1 2080900,
   unpack 24 1 14993207,
   unpack 54 1 151503725805516,
   unpack 49 1 467805563301462,
   unpack 45 1 2995993598226,
   unpack 42 1 3945669464834,
   unpack 39 1 103812167716,
   unpack 36 1 53390485467,
   unpack 33 1 1334839728,
   unpack 23 1 1603418,
   unpack 28 1 12991425,
   unpack 23 1 139127,
   unpack 25 1 7933737,
   unpack 21 1 1782651,
   unpack 22 1 378705,
   unpack 53 1 164950990610778,
   unpack 48 1 252544407379100,
   unpack 44 1 665847934974,
   unpack 41 1 2084174371492,
   unpack 37 1 10050664312,
   unpack 35 1 29110720724,
   unpack 30 1 117855935,
   unpack 29 1 474555725,
   unpack 25 1 5859466,
   unpack 25 1 29420433,
   unpack 21 1 1786629,
   unpack 23 1 7004292,
   unpack 17 1 119396,
   unpack 21 1 1912511,
   unpack 53 1 1237778405110444,
   unpack 48 1 220438279699070,
   unpack 44 1 3841895823783,
   unpack 40 1 1061244194046,
   unpack 37 1 28158566307,
   unpack 33 1 8389132181,
   unpack 31 1 380738936,
   unpack 25 1 31133373,
   unpack 26 1 2767287,
   unpack 21 1 140275,
   unpack 22 1 275996,
   unpack 19 1 498835,
   unpack 21 1 298093,
   unpack 19 1 411326,
   unpack 20 1 223005,
   unpack 52 1 40367827341638,
   unpack 47 1 128376023306557,
   unpack 43 1 1611096335151,
   unpack 40 1 900513425874,
   unpack 35 1 623376631,
   unpack 33 1 7467453317,
   unpack 29 1 103387287,
   unpack 27 1 132013885,
   unpack 21 1 1614099,
   unpack 24 1 13386412,
   unpack 21 1 2057861,
   unpack 22 1 3205632,
   unpack 18 1 245721,
   unpack 20 1 952519,
   unpack 16 1 57263,
   unpack 19 1 423087,
   unpack 52 1 121469870515929,
   unpack 47 1 107798940804466,
   unpack 42 1 439034207101,
   unpack 39 1 474551495085,
   unpack 35 1 3308981889,
   unpack 32 1 3340469087,
   unpack 30 1 225195614,
   unpack 25 1 706739,
   unpack 25 1 2456428,
   unpack 22 1 167861,
   unpack 22 1 909906,
   unpack 19 1 114964,
   unpack 20 1 148731,
   unpack 16 1 57705,
   unpack 19 1 125443,
   unpack 14 1 1604,
   unpack 18 1 41048,
   unpack 52 1 992939594802520,
   unpack 46 1 61240486494718,
   unpack 41 1 210789796348,
   unpack 38 1 225363543551,
   unpack 32 1 156739788,
   unpack 32 1 3389345938,
   unpack 25 1 28271102,
   unpack 26 1 66746463,
   unpack 21 1 1990324,
   unpack 22 1 3961584,
   unpack 20 1 884065,
   unpack 20 1 1044684,
   unpack 18 1 238786,
   unpack 19 1 465134,
   unpack 17 1 106141,
   unpack 18 1 204599,
   unpack 15 1 27966,
   unpack 17 1 108421,
   unpack 52 1 1040826564152465,
   unpack 46 1 55246261576851,
   unpack 40 1 37971818846,
   unpack 36 1 59491995929,
   unpack 31 1 349758037,
   unpack 31 1 1745379254,
   unpack 27 1 17459368,
   unpack 22 1 121114,
   unpack 25 1 7009749,
   unpack 21 1 32691,
   unpack 21 1 25070,
   unpack 18 1 24418,
   unpack 19 1 99545,
   unpack 16 1 2436,
   unpack 18 1 57721,
   unpack 13 1 1749,
   unpack 17 1 26082,
   unpack 12 1 622,
   unpack 16 1 15171,
   unpack 51 1 148763614079813,
   unpack 45 1 33531090473124,
   unpack 40 1 6343798197,
   unpack 34 1 16105572163,
   unpack 30 1 1053553871,
   unpack 31 1 1882454235,
   unpack 27 1 131312931,
   unpack 26 1 54531613,
   unpack 22 1 4897,
   unpack 23 1 6819815,
   unpack 16 1 3100,
   unpack 20 1 948550,
   unpack 18 1 217573,
   unpack 18 1 213194,
   unpack 16 1 56384,
   unpack 17 1 129353,
   unpack 15 1 7839,
   unpack 17 1 107750,
   unpack 11 1 501,
   unpack 16 1 52720,
   unpack 51 1 237317264232029,
   unpack 45 1 30366699380495,
   unpack 41 1 462360814259,
   unpack 35 1 2368369133,
   unpack 33 1 790298140,
   unpack 25 1 7796345,
   unpack 27 1 5705272,
   unpack 25 1 7868038,
   unpack 23 1 1071835,
   unpack 21 1 2074244,
   unpack 19 1 46641,
   unpack 19 1 492116,
   unpack 18 1 23343,
   unpack 15 1 31479,
   unpack 18 1 59014,
   unpack 14 1 14456,
   unpack 16 1 997,
   unpack 16 1 51228,
   unpack 17 1 32408,
   unpack 15 1 26014,
   unpack 17 1 32372,
   unpack 51 1 473907587295043,
   unpack 45 1 29218000063157,
   unpack 41 1 542781293026,
   unpack 34 1 580542529,
   unpack 34 1 3520951587,
   unpack 24 1 13734502,
   unpack 28 1 47490513,
   unpack 23 1 7338416,
   unpack 24 1 13340410,
   unpack 22 1 3850940,
   unpack 15 1 25497,
   unpack 20 1 1016893,
   unpack 18 1 43377,
   unpack 15 1 32282,
   unpack 18 1 22275,
   unpack 17 1 124678,
   unpack 16 1 15872,
   unpack 15 1 29663,
   unpack 17 1 26946,
   unpack 17 1 105030,
   unpack 16 1 62709,
   unpack 17 1 112760,
   unpack 51 1 457090587433209,
   unpack 45 1 28774359192942,
   unpack 41 1 486416557005,
   unpack 36 1 63598704680,
   unpack 34 1 585643781,
   unpack 31 1 1662082019,
   unpack 29 1 119609274,
   unpack 24 1 16304777,
   unpack 24 1 14037675,
   unpack 23 1 2093722,
   unpack 22 1 650953,
   unpack 21 1 2054904,
   unpack 20 1 224938,
   unpack 18 1 236830,
   unpack 20 1 150958,
   unpack 20 1 819295,
   unpack 19 1 119629,
   unpack 18 1 251125,
   unpack 19 1 83374,
   unpack 19 1 409449,
   unpack 14 1 13828,
   unpack 10 1 201,
   unpack 19 1 13525,
   unpack 51 1 133398042011212,
   unpack 45 1 26769987425299,
   unpack 41 1 88538416538,
   unpack 38 1 214652401034,
   unpack 35 1 5505414847,
   unpack 31 1 1958328826,
   unpack 27 1 1721419,
   unpack 26 1 53365979,
   unpack 23 1 1960659,
   unpack 24 1 3649527,
   unpack 23 1 1605986,
   unpack 23 1 6746342,
   unpack 22 1 1012092,
   unpack 21 1 1890286,
   unpack 22 1 944611,
   unpack 21 1 2079442,
   unpack 21 1 348303,
   unpack 21 1 1670599,
   unpack 21 1 361707,
   unpack 21 1 1612210,
   unpack 19 1 23476,
   unpack 19 1 410449,
   unpack 21 1 416678,
   unpack 21 1 1612138,
   unpack 52 1 317027887371853,
   unpack 44 1 14381258593861,
   unpack 42 1 489144362846,
   unpack 38 1 256053976351,
   unpack 36 1 16895199231,
   unpack 31 1 1813926811,
   unpack 28 1 35718783,
   unpack 26 1 54437778,
   unpack 25 1 2750480,
   unpack 24 1 455946,
   unpack 24 1 4053110,
   unpack 24 1 12697867,
   unpack 23 1 1460163,
   unpack 23 1 6358235,
   unpack 23 1 1354431,
   unpack 23 1 6818849,
   unpack 23 1 1872627,
   unpack 23 1 6489332,
   unpack 23 1 1859317,
   unpack 23 1 6539367,
   unpack 23 1 2079941,
   unpack 22 1 3892871,
   unpack 22 1 733921,
   unpack 24 1 13479126,
   unpack 22 1 3488124,
   unpack 53 1 1109563663877787,
   unpack 45 1 29358368089770,
   unpack 43 1 1012462514956,
   unpack 39 1 471721890398,
   unpack 36 1 341889717,
   unpack 32 1 3281498454,
   unpack 29 1 65483208,
   unpack 27 1 103936761,
   unpack 27 1 24829009,
   unpack 24 1 1850096,
   unpack 24 1 236176,
   unpack 25 1 28394557,
   unpack 25 1 7036297,
   unpack 24 1 16601996,
   unpack 25 1 7390366,
   unpack 25 1 26063364,
   unpack 25 1 8057547,
   unpack 25 1 25884716,
   unpack 25 1 7865169,
   unpack 25 1 25498128,
   unpack 25 1 7705876,
   unpack 25 1 26213665,
   unpack 25 1 7639227,
   unpack 24 1 14081549,
   unpack 26 1 10057814,
   unpack 27 1 24665557,
   unpack 54 1 1224463665572358,
   unpack 47 1 122317125143332,
   unpack 45 1 7444903570014,
   unpack 40 1 1039041532847,
   unpack 38 1 36224376927,
   unpack 33 1 8571684859,
   unpack 31 1 268286541,
   unpack 29 1 459189398,
   unpack 29 1 122428993,
   unpack 27 1 108800553,
   unpack 27 1 2743929,
   unpack 28 1 207476631,
   unpack 28 1 62100925,
   unpack 27 1 133985776,
   unpack 28 1 64032538,
   unpack 28 1 204415553,
   unpack 28 1 65088009,
   unpack 28 1 202641907,
   unpack 28 1 63521705,
   unpack 28 1 203477472,
   unpack 28 1 66362843,
   unpack 27 1 131674002,
   unpack 28 1 57526145,
   unpack 28 1 211488349,
   unpack 27 1 19027286,
   unpack 29 1 474064623,
   unpack 28 1 24743446,
   unpack 56 1 5490871649555916,
   unpack 50 1 910263354724469,
   unpack 47 1 19661584938961,
   unpack 43 1 7528716955719,
   unpack 40 1 93435305898,
   unpack 37 1 104095713430,
   unpack 35 1 7593987171,
   unpack 28 1 36218387,
   unpack 30 1 163855408,
   unpack 29 1 478884379,
   unpack 30 1 266595717,
   unpack 29 1 463043816,
   unpack 29 1 41026833,
   unpack 29 1 482539887,
   unpack 29 1 40906945,
   unpack 29 1 481788225,
   unpack 29 1 36154788,
   unpack 29 1 472748300,
   unpack 29 1 40037578,
   unpack 29 1 481677237,
   unpack 30 1 260066134,
   unpack 29 1 482569733,
   unpack 27 1 122666125,
   unpack 26 1 60305992,
   unpack 32 1 911686676,
   unpack 32 1 3786175166,
   unpack 34 1 14874483893,
   unpack 36 1 14154457589,
   unpack 60 1 198590880616832968,
   unpack 54 1 13912136190915708,
   unpack 51 1 534343839711212,
   unpack 47 1 107288655777146,
   unpack 44 1 1651419429528,
   unpack 41 1 1901490048214,
   unpack 40 1 245279398943,
   unpack 38 1 212499781196,
   unpack 37 1 1217678446,
   unpack 37 1 119682014242,
   unpack 36 1 54394089,
   unpack 36 1 52134137702,
   unpack 35 1 4167743307,
   unpack 35 1 27658223727,
   unpack 34 1 476501041,
   unpack 34 1 15973960255,
   unpack 34 1 1265486412,
   unpack 34 1 16372326449,
   unpack 34 1 2410190600,
   unpack 34 1 13874700150,
   unpack 34 1 1857253282,
   unpack 35 1 26855304710,
   unpack 35 1 4222892116,
   unpack 33 1 7883684197,
   unpack 35 1 30723020715,
   unpack 36 1 11138385847,
   unpack 36 1 59009723620,
   unpack 38 1 46129781234,
   unpack 44 1 16976108466333]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 29 31 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 29 31 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 29 31 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 29 31 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 29 31 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 29 31 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 29 31 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 29 31 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 29 31 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 29 31 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 29 31 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 29 31 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 29 31 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 29 31 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 29 31 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 29 31 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 29 31 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 29 31 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 29 31 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 29 31 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 29 31 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 29 31 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 29 31 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 29 31 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 29 31 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 29 31 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 29 31 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 29 31 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 29 31 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 29 31 d t 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 29 31 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29

end FermionOffset.Pt29s31

namespace FermionOffset.Pt29s32

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 101 1 2267650600228229401496703205376

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 95 1 5547688480769965482411082739,
   unpack 90 1 243677335298058861339305130,
   unpack 85 1 30043108912617129428851175,
   unpack 86 1 4187467539697941587447188,
   unpack 81 1 1865077275660952466106561,
   unpack 72 1 923487793016423751956,
   unpack 83 1 643879636913276021440859,
   unpack 77 1 138695795947714644374299,
   unpack 70 1 1123942832375800536744,
   unpack 69 1 559030656950365705024,
   unpack 81 1 113191197854221690636338,
   unpack 69 1 141842331146659552910,
   unpack 70 1 224246594159959449263,
   unpack 66 1 4332185010208737454,
   unpack 64 1 3351928275871471552,
   unpack 77 1 15315285557959966465968,
   unpack 67 1 27939596689351381066,
   unpack 63 1 2251058359274387007,
   unpack 64 1 15328553340149770860,
   unpack 60 1 177160838572281302,
   unpack 58 1 243946841857244105,
   unpack 76 1 10751328142707960328210,
   unpack 70 1 275430580921887662071,
   unpack 65 1 2547082731580498749,
   unpack 61 1 96858194724771438,
   unpack 58 1 17454927222401380,
   unpack 54 1 909791753372752,
   unpack 51 1 25607906018770,
   unpack 70 1 57054332008285253151,
   unpack 65 1 33774473181907186568,
   unpack 60 1 1027992130021523059,
   unpack 56 1 55865583958705801,
   unpack 54 1 831209742071565,
   unpack 50 1 225201034547395,
   unpack 49 1 92602867587156,
   unpack 45 1 8389997009335,
   unpack 69 1 95764347091795135855,
   unpack 63 1 1475977669326200451,
   unpack 59 1 139050236442952639,
   unpack 51 1 2077438705036650,
   unpack 53 1 2202245252237538,
   unpack 49 1 482421496535276,
   unpack 47 1 28350854346780,
   unpack 41 1 189300123802,
   unpack 40 1 86224818271,
   unpack 65 1 7887976127218450330,
   unpack 60 1 1074918952052676116,
   unpack 55 1 2090438274174857,
   unpack 53 1 8709910806144774,
   unpack 51 1 330805859347637,
   unpack 48 1 256324939088617,
   unpack 46 1 13576629777946,
   unpack 42 1 3643332398522,
   unpack 40 1 187350897347,
   unpack 38 1 226889413163,
   unpack 65 1 4199802382657799369,
   unpack 60 1 1078054447448350786,
   unpack 56 1 14739344873144884,
   unpack 53 1 8273002440346420,
   unpack 49 1 74371841807334,
   unpack 47 1 127186365978742,
   unpack 45 1 7472988513060,
   unpack 39 1 430406794878,
   unpack 40 1 146046186464,
   unpack 36 1 16734137681,
   unpack 36 1 14080114121,
   unpack 65 1 2682876803285911361,
   unpack 59 1 529627948450256895,
   unpack 55 1 4295325689335280,
   unpack 52 1 4321303242946861,
   unpack 46 1 56992944252660,
   unpack 47 1 113719232324064,
   unpack 41 1 524421440562,
   unpack 41 1 1830849754696,
   unpack 38 1 63309674445,
   unpack 36 1 56436159148,
   unpack 34 1 13727519366,
   unpack 34 1 14792933084,
   unpack 64 1 157143254306916379,
   unpack 59 1 484085697907828552,
   unpack 54 1 1533418320572640,
   unpack 51 1 2200902043224505,
   unpack 45 1 3669463741492,
   unpack 46 1 62086564723949,
   unpack 40 1 79162198104,
   unpack 39 1 500372221495,
   unpack 38 1 52834471271,
   unpack 35 1 6972548316,
   unpack 34 1 3684280775,
   unpack 27 1 101914635,
   unpack 31 1 200248258,
   unpack 64 1 3253970604349652417,
   unpack 58 1 276460512082944001,
   unpack 54 1 3792213962863263,
   unpack 51 1 1751747922863128,
   unpack 47 1 32714252161078,
   unpack 45 1 34720609951812,
   unpack 35 1 30321886766,
   unpack 40 1 851162268546,
   unpack 34 1 3894377049,
   unpack 34 1 15518488600,
   unpack 32 1 3700847841,
   unpack 32 1 4070931810,
   unpack 31 1 1629192612,
   unpack 29 1 519353805,
   unpack 64 1 4515280412074141043,
   unpack 58 1 219120720514854723,
   unpack 54 1 4370159753591694,
   unpack 50 1 938413241766374,
   unpack 47 1 24622006237583,
   unpack 44 1 16539852650462,
   unpack 41 1 513191208075,
   unpack 38 1 210057407065,
   unpack 36 1 2721854780,
   unpack 33 1 853006350,
   unpack 33 1 1842225805,
   unpack 30 1 149296372,
   unpack 30 1 148932758,
   unpack 29 1 123642706,
   unpack 29 1 54365074,
   unpack 63 1 1919866763324328733,
   unpack 57 1 123239921071772044,
   unpack 53 1 1680113903726069,
   unpack 49 1 541079584998331,
   unpack 46 1 12957801862780,
   unpack 44 1 15104581986520,
   unpack 36 1 15826870426,
   unpack 38 1 254907991852,
   unpack 28 1 50223606,
   unpack 33 1 6826647888,
   unpack 31 1 1768620784,
   unpack 31 1 1837243134,
   unpack 30 1 1061170464,
   unpack 29 1 428807621,
   unpack 27 1 122882237,
   unpack 28 1 202393237,
   unpack 62 1 773806580837427580,
   unpack 56 1 66521300413521593,
   unpack 52 1 173796223050805,
   unpack 48 1 280706901400229,
   unpack 46 1 15742751300831,
   unpack 43 1 7531317850685,
   unpack 38 1 1762569707,
   unpack 37 1 103209847956,
   unpack 35 1 7067925641,
   unpack 32 1 308394546,
   unpack 31 1 104303594,
   unpack 31 1 476496338,
   unpack 29 1 129391742,
   unpack 27 1 19451244,
   unpack 27 1 19519331,
   unpack 23 1 92906,
   unpack 25 1 25604795,
   unpack 61 1 194924650294014296,
   unpack 55 1 30612871140257118,
   unpack 52 1 744555837439499,
   unpack 47 1 137877425922148,
   unpack 45 1 4833693905157,
   unpack 42 1 4205968285416,
   unpack 38 1 208255014644,
   unpack 37 1 124064924085,
   unpack 32 1 3501830636,
   unpack 32 1 3765036409,
   unpack 31 1 1742372731,
   unpack 29 1 518117973,
   unpack 29 1 455535805,
   unpack 28 1 204171997,
   unpack 22 1 3387211,
   unpack 26 1 53303449,
   unpack 24 1 14230454,
   unpack 24 1 15202530,
   unpack 61 1 405418283171328255,
   unpack 54 1 15466820193432464,
   unpack 51 1 117126528864048,
   unpack 44 1 17384179217081,
   unpack 45 1 6032168360488,
   unpack 40 1 1054961479199,
   unpack 37 1 29689924498,
   unpack 35 1 29503009488,
   unpack 34 1 3203587979,
   unpack 31 1 190430417,
   unpack 29 1 11092574,
   unpack 30 1 253387753,
   unpack 28 1 28406337,
   unpack 26 1 9585154,
   unpack 26 1 14009846,
   unpack 23 1 858762,
   unpack 23 1 7043727,
   unpack 21 1 1777758,
   unpack 21 1 1932492,
   unpack 60 1 58061500462824516,
   unpack 55 1 27827356600876404,
   unpack 49 1 45972085617015,
   unpack 43 1 8615958955738,
   unpack 43 1 882503874578,
   unpack 41 1 1774102017977,
   unpack 37 1 123387668582,
   unpack 36 1 68590520002,
   unpack 32 1 670761725,
   unpack 30 1 822699035,
   unpack 29 1 475330038,
   unpack 27 1 121230944,
   unpack 27 1 112132084,
   unpack 26 1 51440539,
   unpack 25 1 3553784,
   unpack 25 1 30097981,
   unpack 24 1 14446294,
   unpack 26 1 60809634,
   unpack 26 1 51340375,
   unpack 26 1 55617817,
   unpack 60 1 181072715934905341,
   unpack 55 1 28687424562055780,
   unpack 48 1 218831651371384,
   unpack 44 1 15356690650530,
   unpack 38 1 235803708426,
   unpack 40 1 862613289946,
   unpack 36 1 56854042323,
   unpack 35 1 27026174801,
   unpack 32 1 196775083,
   unpack 31 1 394212609,
   unpack 30 1 97474076,
   unpack 28 1 259040872,
   unpack 30 1 172712546,
   unpack 28 1 248540415,
   unpack 29 1 66125400,
   unpack 29 1 406638050,
   unpack 28 1 8576173,
   unpack 28 1 240400743,
   unpack 27 1 18132089,
   unpack 28 1 206539917,
   unpack 26 1 11676006,
   unpack 59 1 27548691710285423,
   unpack 54 1 17283689295146950,
   unpack 47 1 141646039282,
   unpack 46 1 57359591109674,
   unpack 41 1 1789975511346,
   unpack 38 1 18594594144,
   unpack 37 1 20171049241,
   unpack 31 1 324488148,
   unpack 24 1 3509879,
   unpack 31 1 1941890630,
   unpack 30 1 15009144,
   unpack 31 1 1795469887,
   unpack 31 1 525873614,
   unpack 30 1 925802568,
   unpack 30 1 34784713,
   unpack 30 1 815129956,
   unpack 30 1 204680749,
   unpack 29 1 468115357,
   unpack 29 1 107356602,
   unpack 28 1 257946110,
   unpack 26 1 10716685,
   unpack 27 1 9502560,
   unpack 58 1 1306163740806267,
   unpack 54 1 17961202789026060,
   unpack 50 1 225228524616673,
   unpack 46 1 54424328621281,
   unpack 38 1 53650860909,
   unpack 40 1 251991490746,
   unpack 39 1 131658740263,
   unpack 35 1 26664767781,
   unpack 34 1 14223949876,
   unpack 32 1 3898132231,
   unpack 30 1 42918602,
   unpack 32 1 3253522942,
   unpack 31 1 212026412,
   unpack 31 1 1714697148,
   unpack 31 1 410697530,
   unpack 31 1 1688376474,
   unpack 31 1 511664090,
   unpack 30 1 965621974,
   unpack 30 1 136199778,
   unpack 30 1 909093911,
   unpack 30 1 243713778,
   unpack 29 1 473536075,
   unpack 27 1 125875254,
   unpack 59 1 136009409186401541,
   unpack 55 1 29914350650040758,
   unpack 50 1 42696514538498,
   unpack 45 1 32807103663780,
   unpack 43 1 2033083594762,
   unpack 36 1 9174035843,
   unpack 35 1 4181531167,
   unpack 36 1 54722633314,
   unpack 33 1 1558870439,
   unpack 32 1 954656932,
   unpack 31 1 292271077,
   unpack 33 1 6715185339,
   unpack 32 1 939742944,
   unpack 32 1 3375588793,
   unpack 32 1 567217284,
   unpack 32 1 3485931228,
   unpack 32 1 719245348,
   unpack 32 1 3580749459,
   unpack 32 1 815924965,
   unpack 32 1 3585881842,
   unpack 32 1 580391128,
   unpack 32 1 3307277141,
   unpack 31 1 87987416,
   unpack 33 1 7333003366,
   unpack 58 1 3452459841632998,
   unpack 55 1 30842216524057168,
   unpack 51 1 321292446213500,
   unpack 46 1 59870033812503,
   unpack 43 1 1679472973294,
   unpack 41 1 2015597184757,
   unpack 39 1 57058824760,
   unpack 37 1 126216690379,
   unpack 31 1 124440743,
   unpack 33 1 687805697,
   unpack 32 1 13411486,
   unpack 34 1 13574207182,
   unpack 33 1 498364139,
   unpack 33 1 7317867678,
   unpack 33 1 887037954,
   unpack 33 1 7822288188,
   unpack 33 1 710592237,
   unpack 33 1 7709903363,
   unpack 33 1 1064658491,
   unpack 33 1 7814071306,
   unpack 33 1 410190509,
   unpack 33 1 7849181812,
   unpack 32 1 819318309,
   unpack 33 1 8508656499,
   unpack 34 1 173233626,
   unpack 59 1 113352686208519098,
   unpack 56 1 54787801972654345,
   unpack 52 1 599186112559671,
   unpack 48 1 219563911343796,
   unpack 44 1 843612151134,
   unpack 43 1 8222203608076,
   unpack 41 1 188950526777,
   unpack 39 1 495715081870,
   unpack 36 1 1412213785,
   unpack 36 1 8846063814,
   unpack 33 1 6761881019,
   unpack 35 1 31216065591,
   unpack 35 1 8395269147,
   unpack 34 1 14630885874,
   unpack 34 1 1702932426,
   unpack 34 1 15553091567,
   unpack 34 1 538338987,
   unpack 34 1 16369386856,
   unpack 34 1 2939295646,
   unpack 34 1 15512889112,
   unpack 35 1 7623533817,
   unpack 35 1 26988498989,
   unpack 32 1 230184582,
   unpack 36 1 13039452798,
   unpack 37 1 21040355469,
   unpack 39 1 485021897216,
   unpack 60 1 242334571518673452,
   unpack 57 1 116804057539448234,
   unpack 54 1 4021987354885574,
   unpack 50 1 863011707911713,
   unpack 45 1 2209835863007,
   unpack 45 1 30874430841139,
   unpack 44 1 4253748219575,
   unpack 41 1 1773669309633,
   unpack 38 1 62379924869,
   unpack 36 1 1344220123,
   unpack 34 1 15434093601,
   unpack 37 1 124596003114,
   unpack 37 1 13278413936,
   unpack 37 1 103268113782,
   unpack 37 1 33080146956,
   unpack 37 1 110801392018,
   unpack 37 1 26194796821,
   unpack 37 1 110730663228,
   unpack 37 1 31884753540,
   unpack 36 1 68180680620,
   unpack 37 1 17263375813,
   unpack 37 1 127246245185,
   unpack 35 1 4276650450,
   unpack 36 1 2749597234,
   unpack 38 1 249311615438,
   unpack 40 1 1011462240806,
   unpack 44 1 3557751062110,
   unpack 64 1 4335250055559519997,
   unpack 56 1 64849330478133179,
   unpack 55 1 503482103531018,
   unpack 52 1 3511938556098376,
   unpack 48 1 61841898914965,
   unpack 46 1 59692925894588,
   unpack 44 1 2632340354129,
   unpack 43 1 7589020984279,
   unpack 41 1 338469661446,
   unpack 40 1 864586792652,
   unpack 38 1 244436023143,
   unpack 32 1 447150995,
   unpack 31 1 1826070490,
   unpack 32 1 3389343044,
   unpack 31 1 2071236370,
   unpack 36 1 55091532400,
   unpack 34 1 870691320,
   unpack 33 1 7894121866,
   unpack 34 1 15347892071,
   unpack 36 1 16821101408,
   unpack 35 1 1065687737,
   unpack 39 1 434328167346,
   unpack 39 1 110895282544,
   unpack 40 1 54154605093,
   unpack 41 1 2117569965803,
   unpack 43 1 337909783738,
   unpack 46 1 61553975416288,
   unpack 48 1 30638478882834,
   unpack 69 1 133654534878239980282,
   unpack 63 1 1542751073146475526,
   unpack 60 1 286957040730857937,
   unpack 51 1 99735736594576,
   unpack 53 1 161781990622767,
   unpack 51 1 1716441562541268,
   unpack 49 1 76806998703724,
   unpack 46 1 61194176633342,
   unpack 45 1 7866133816215,
   unpack 45 1 28718994250877,
   unpack 45 1 8597825034981,
   unpack 44 1 15191568704778,
   unpack 43 1 273742330792,
   unpack 43 1 8293205431488,
   unpack 43 1 144771468021,
   unpack 44 1 13482195476628,
   unpack 44 1 4125725758155,
   unpack 44 1 13692185387480,
   unpack 44 1 3953062684236,
   unpack 44 1 13409899615347,
   unpack 43 1 1053403297735,
   unpack 43 1 6738672041653,
   unpack 44 1 4058441580925,
   unpack 44 1 15320489239544,
   unpack 46 1 54333226962449,
   unpack 48 1 57896100406314,
   unpack 49 1 436938653929902,
   unpack 47 1 124548402689825,
   unpack 51 1 383248616862275]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 29 32 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 29 32 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 29 32 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 29 32 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 29 32 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 29 32 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 29 32 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 29 32 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 29 32 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 29 32 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 29 32 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 29 32 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 29 32 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 29 32 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 29 32 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 29 32 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 29 32 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 29 32 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 29 32 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 29 32 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 29 32 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 29 32 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 29 32 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 29 32 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 29 32 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 29 32 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 29 32 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 29 32 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 29 32 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 29 32 d t 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 29 32 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29

end FermionOffset.Pt29s32

namespace FermionOffset.Pt29s33

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 101 1 2267650600228229401496703205376

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 95 1 6009438107046781375650487242,
   unpack 90 1 227628814705209330742058768,
   unpack 85 1 29513889685298641741199831,
   unpack 87 1 38074564077208090030987499,
   unpack 80 1 1050564543608308426870764,
   unpack 74 1 4118384896315965087808,
   unpack 83 1 678917352943299836418918,
   unpack 78 1 226869459994368886526742,
   unpack 69 1 526753767683819566206,
   unpack 69 1 494268058185783640080,
   unpack 81 1 146468774140433852397321,
   unpack 64 1 14333685977979417290,
   unpack 70 1 160391866545658118231,
   unpack 66 1 1339089923106159725,
   unpack 64 1 3505005009333017935,
   unpack 77 1 15714521409440299929304,
   unpack 70 1 277624240184359160764,
   unpack 65 1 4353620044992161867,
   unpack 63 1 8257449871594658866,
   unpack 60 1 181176252384561755,
   unpack 57 1 133790768707024786,
   unpack 76 1 13908839510430908551347,
   unpack 69 1 24773694094845263165,
   unpack 65 1 3510813734483360834,
   unpack 61 1 300517789770858082,
   unpack 58 1 22842094800771233,
   unpack 54 1 2562463247069638,
   unpack 50 1 186126625998461,
   unpack 70 1 187268614808258743731,
   unpack 65 1 32812429028694563848,
   unpack 60 1 965083975221334411,
   unpack 54 1 15875749733418733,
   unpack 54 1 3326678097719202,
   unpack 51 1 525789527051106,
   unpack 48 1 41567124712231,
   unpack 44 1 1530405384662,
   unpack 69 1 87059672067534635291,
   unpack 61 1 532183844626536782,
   unpack 55 1 7485855475496007,
   unpack 51 1 2225721993391274,
   unpack 51 1 75928113698752,
   unpack 47 1 28380122140159,
   unpack 46 1 10349371686877,
   unpack 43 1 181557467362,
   unpack 42 1 1086207190350,
   unpack 65 1 6281891110785113862,
   unpack 60 1 1119069604714335813,
   unpack 55 1 1928117668413326,
   unpack 52 1 4331877465670667,
   unpack 50 1 233975019015768,
   unpack 47 1 122470224422164,
   unpack 45 1 4991295409591,
   unpack 40 1 1046986358853,
   unpack 40 1 248351394006,
   unpack 38 1 227254213548,
   unpack 65 1 5160857815890910432,
   unpack 60 1 950441467263334651,
   unpack 54 1 1695743562612728,
   unpack 53 1 6867807705218751,
   unpack 49 1 137041011217355,
   unpack 47 1 117928975620336,
   unpack 44 1 498052334555,
   unpack 38 1 221676536173,
   unpack 40 1 209700872524,
   unpack 35 1 1653399214,
   unpack 36 1 16219822773,
   unpack 65 1 2068228515241743382,
   unpack 59 1 557147148373935700,
   unpack 55 1 6657603294082333,
   unpack 52 1 3788987229364333,
   unpack 46 1 59061620389706,
   unpack 47 1 117619840761765,
   unpack 38 1 250874663435,
   unpack 41 1 1792320747853,
   unpack 37 1 20214002776,
   unpack 36 1 54079513905,
   unpack 33 1 7552386255,
   unpack 33 1 8485913316,
   unpack 64 1 1365490647039023270,
   unpack 59 1 515187639408641709,
   unpack 54 1 73504935347535,
   unpack 51 1 1718073603772594,
   unpack 46 1 15050598980389,
   unpack 46 1 59894573740855,
   unpack 40 1 131080881210,
   unpack 39 1 428504141225,
   unpack 38 1 51241340670,
   unpack 35 1 5513366278,
   unpack 33 1 277363405,
   unpack 31 1 1737431176,
   unpack 30 1 237312168,
   unpack 63 1 80064669610202907,
   unpack 58 1 277796901280954215,
   unpack 54 1 4024029271411062,
   unpack 50 1 914913375421493,
   unpack 47 1 25845948208494,
   unpack 45 1 32054610137606,
   unpack 39 1 442041323759,
   unpack 39 1 539302899985,
   unpack 32 1 4120676432,
   unpack 34 1 14691364349,
   unpack 32 1 3228952880,
   unpack 31 1 2038950295,
   unpack 28 1 250320851,
   unpack 28 1 223329190,
   unpack 63 1 579751331764355213,
   unpack 57 1 133814865089996811,
   unpack 53 1 1014574205230423,
   unpack 49 1 523127196473424,
   unpack 47 1 24353074070337,
   unpack 44 1 15977393729731,
   unpack 40 1 113171219647,
   unpack 37 1 118040865448,
   unpack 36 1 10306854105,
   unpack 34 1 3977017352,
   unpack 32 1 484240379,
   unpack 29 1 53559058,
   unpack 28 1 8616317,
   unpack 28 1 63417423,
   unpack 29 1 120451386,
   unpack 62 1 79925656730078622,
   unpack 56 1 68889712705709902,
   unpack 53 1 2137684402651287,
   unpack 49 1 464356177732700,
   unpack 46 1 8387651700472,
   unpack 44 1 13960707246956,
   unpack 33 1 607197209,
   unpack 38 1 227906305062,
   unpack 33 1 7084793561,
   unpack 33 1 7063573202,
   unpack 31 1 1786042737,
   unpack 30 1 946774251,
   unpack 29 1 490907849,
   unpack 28 1 210174600,
   unpack 23 1 7633663,
   unpack 26 1 61983176,
   unpack 61 1 80706434107292992,
   unpack 56 1 54192990717093915,
   unpack 52 1 600084174531754,
   unpack 48 1 238868406861818,
   unpack 46 1 15883317978181,
   unpack 43 1 6797535244883,
   unpack 38 1 45438573985,
   unpack 36 1 59492324587,
   unpack 35 1 7778873534,
   unpack 32 1 385310751,
   unpack 31 1 475220414,
   unpack 30 1 231541288,
   unpack 28 1 62618963,
   unpack 24 1 15416303,
   unpack 27 1 14714543,
   unpack 22 1 955044,
   unpack 23 1 1357042,
   unpack 61 1 463192255368042642,
   unpack 55 1 27650846509338068,
   unpack 51 1 41392941662646,
   unpack 47 1 133308285210113,
   unpack 45 1 6114064722740,
   unpack 42 1 3737560628712,
   unpack 37 1 109466801606,
   unpack 37 1 107462242958,
   unpack 31 1 1934228644,
   unpack 31 1 2020126554,
   unpack 30 1 1008316903,
   unpack 29 1 415971082,
   unpack 27 1 114561735,
   unpack 26 1 64738742,
   unpack 24 1 2033323,
   unpack 21 1 1936197,
   unpack 21 1 1854807,
   unpack 23 1 7559100,
   unpack 61 1 538401893908451412,
   unpack 54 1 14396035655530206,
   unpack 51 1 416655713442817,
   unpack 46 1 70053690498421,
   unpack 45 1 8578896779288,
   unpack 41 1 1692091746531,
   unpack 35 1 570152124,
   unpack 35 1 32029299727,
   unpack 33 1 5489079,
   unpack 31 1 333780142,
   unpack 29 1 3536560,
   unpack 29 1 64034881,
   unpack 28 1 61605818,
   unpack 25 1 7652028,
   unpack 26 1 15520482,
   unpack 25 1 7745225,
   unpack 24 1 1274586,
   unpack 23 1 1675797,
   unpack 18 1 37768,
   unpack 60 1 220586264278040331,
   unpack 54 1 13568537435149751,
   unpack 50 1 264969067702649,
   unpack 46 1 61592714952210,
   unpack 44 1 4092807863765,
   unpack 40 1 928412577679,
   unpack 36 1 57027473273,
   unpack 35 1 33828185918,
   unpack 30 1 848513496,
   unpack 28 1 208044196,
   unpack 29 1 439815063,
   unpack 29 1 419954906,
   unpack 23 1 881233,
   unpack 26 1 61741440,
   unpack 25 1 2969590,
   unpack 26 1 57877779,
   unpack 25 1 1093077,
   unpack 26 1 53077657,
   unpack 25 1 6696923,
   unpack 26 1 54924515,
   unpack 59 1 83196202203027755,
   unpack 54 1 13580691391501648,
   unpack 47 1 22996356677675,
   unpack 46 1 53132522137366,
   unpack 42 1 218552140871,
   unpack 37 1 132055602405,
   unpack 32 1 4219975580,
   unpack 34 1 14672773518,
   unpack 30 1 25187678,
   unpack 29 1 129550329,
   unpack 30 1 90785129,
   unpack 29 1 412742027,
   unpack 29 1 7081022,
   unpack 29 1 407764054,
   unpack 29 1 133218356,
   unpack 28 1 255102043,
   unpack 28 1 43150483,
   unpack 28 1 219440261,
   unpack 27 1 23856711,
   unpack 27 1 118404808,
   unpack 27 1 31402057,
   unpack 59 1 127452988828571263,
   unpack 54 1 14152703793434746,
   unpack 48 1 26045671604634,
   unpack 46 1 55110806471756,
   unpack 42 1 820518397458,
   unpack 38 1 28345484714,
   unpack 35 1 3569510522,
   unpack 34 1 14987130815,
   unpack 29 1 471995081,
   unpack 30 1 1060026413,
   unpack 31 1 478179245,
   unpack 31 1 1660350951,
   unpack 30 1 186650405,
   unpack 30 1 836363903,
   unpack 30 1 255455887,
   unpack 29 1 454649180,
   unpack 29 1 96968369,
   unpack 28 1 254503533,
   unpack 28 1 39574198,
   unpack 28 1 221239719,
   unpack 27 1 20688695,
   unpack 27 1 111479882,
   unpack 58 1 27580176851563123,
   unpack 54 1 15764093920566418,
   unpack 50 1 53255377481723,
   unpack 47 1 108952852929790,
   unpack 40 1 213219113099,
   unpack 40 1 182721072550,
   unpack 37 1 28871287586,
   unpack 35 1 27315939685,
   unpack 32 1 3246472736,
   unpack 29 1 508925963,
   unpack 31 1 432842137,
   unpack 30 1 1073135633,
   unpack 30 1 108935642,
   unpack 30 1 899630436,
   unpack 30 1 153659737,
   unpack 30 1 867330242,
   unpack 30 1 233088327,
   unpack 30 1 835794199,
   unpack 29 1 835283,
   unpack 29 1 517547144,
   unpack 29 1 215384,
   unpack 29 1 464191753,
   unpack 30 1 239709158,
   unpack 58 1 40514490483200900,
   unpack 55 1 27329778887259897,
   unpack 51 1 241209668832024,
   unpack 47 1 115785524321138,
   unpack 42 1 3632013492322,
   unpack 39 1 18729950031,
   unpack 37 1 290950034,
   unpack 34 1 15038958119,
   unpack 31 1 131875714,
   unpack 30 1 199560786,
   unpack 31 1 103562089,
   unpack 32 1 3295670797,
   unpack 31 1 392036561,
   unpack 31 1 1837409521,
   unpack 31 1 218271928,
   unpack 31 1 1796816986,
   unpack 31 1 316672231,
   unpack 31 1 1860260222,
   unpack 31 1 385406790,
   unpack 31 1 1839069107,
   unpack 31 1 321481854,
   unpack 31 1 1669187224,
   unpack 31 1 284117113,
   unpack 31 1 1972076726,
   unpack 59 1 101901863260899903,
   unpack 55 1 30644955393221582,
   unpack 51 1 228764727098487,
   unpack 46 1 66047729191632,
   unpack 39 1 77166305831,
   unpack 37 1 122156264414,
   unpack 37 1 15748276197,
   unpack 36 1 51865839747,
   unpack 34 1 2593475946,
   unpack 33 1 1686272290,
   unpack 33 1 2034108847,
   unpack 32 1 4175543204,
   unpack 32 1 933697771,
   unpack 32 1 3725172229,
   unpack 32 1 731602210,
   unpack 32 1 3438572953,
   unpack 32 1 750413869,
   unpack 32 1 3419200882,
   unpack 32 1 988769689,
   unpack 32 1 3427283965,
   unpack 32 1 987204341,
   unpack 31 1 2125730962,
   unpack 32 1 991138386,
   unpack 31 1 1783640708,
   unpack 32 1 734137811,
   unpack 60 1 165463732725187358,
   unpack 56 1 55594329641202846,
   unpack 51 1 57913111101262,
   unpack 46 1 69624052588562,
   unpack 44 1 886489105533,
   unpack 40 1 836811174057,
   unpack 39 1 73030515637,
   unpack 37 1 130462021481,
   unpack 35 1 5743101824,
   unpack 33 1 123459703,
   unpack 33 1 887587609,
   unpack 34 1 12894209376,
   unpack 33 1 960304520,
   unpack 33 1 7324371257,
   unpack 33 1 1503622452,
   unpack 33 1 6915087434,
   unpack 33 1 1713363008,
   unpack 33 1 6620068324,
   unpack 32 1 149047671,
   unpack 32 1 3886080744,
   unpack 32 1 70971587,
   unpack 32 1 3973622846,
   unpack 31 1 427811056,
   unpack 29 1 476257440,
   unpack 33 1 1957585856,
   unpack 35 1 33173952174,
   unpack 62 1 774647416391142334,
   unpack 57 1 125558861342579414,
   unpack 53 1 1117726363436554,
   unpack 47 1 125214888315098,
   unpack 47 1 28968986815540,
   unpack 39 1 530077256397,
   unpack 42 1 366277405993,
   unpack 41 1 1651897944916,
   unpack 38 1 57393278907,
   unpack 34 1 16027340322,
   unpack 30 1 10298720,
   unpack 35 1 27495409446,
   unpack 35 1 1120938044,
   unpack 35 1 31764690560,
   unpack 35 1 3266203129,
   unpack 35 1 28345477762,
   unpack 35 1 5017667850,
   unpack 35 1 30412780142,
   unpack 35 1 4961532823,
   unpack 35 1 28801872801,
   unpack 35 1 7743162725,
   unpack 35 1 25940561715,
   unpack 35 1 4747994003,
   unpack 36 1 59354374638,
   unpack 37 1 24161874612,
   unpack 37 1 109015791608,
   unpack 40 1 258745145788,
   unpack 66 1 15825195626633722476,
   unpack 59 1 570327416758675160,
   unpack 56 1 7157615674326848,
   unpack 51 1 54384030574912,
   unpack 50 1 156294502001615,
   unpack 44 1 15810837255772,
   unpack 45 1 3313881396033,
   unpack 43 1 8146126524552,
   unpack 40 1 123312179408,
   unpack 39 1 486043089083,
   unpack 35 1 5103494277,
   unpack 37 1 30654201074,
   unpack 35 1 30912348672,
   unpack 32 1 318236376,
   unpack 35 1 8525338868,
   unpack 27 1 120746546,
   unpack 32 1 947173051,
   unpack 31 1 352470773,
   unpack 27 1 129369227,
   unpack 34 1 4019607287,
   unpack 36 1 52325874150,
   unpack 35 1 32040160999,
   unpack 39 1 131604908315,
   unpack 39 1 525458943131,
   unpack 38 1 223468698038,
   unpack 40 1 5758026722,
   unpack 42 1 3778518766089,
   unpack 44 1 3006012538948,
   unpack 69 1 68465844624484460632,
   unpack 62 1 3930911152649770864,
   unpack 60 1 271883548649162896,
   unpack 53 1 7780628629093199,
   unpack 53 1 1725992367688324,
   unpack 51 1 1790730158918934,
   unpack 48 1 42689665876327,
   unpack 46 1 55058712212378,
   unpack 43 1 1833079491140,
   unpack 42 1 3767484559869,
   unpack 43 1 1487185158357,
   unpack 43 1 7581918347037,
   unpack 43 1 1885359358078,
   unpack 43 1 6606305374319,
   unpack 43 1 2091934736124,
   unpack 43 1 6911448661563,
   unpack 43 1 1878807630961,
   unpack 43 1 6821526436031,
   unpack 43 1 1994637396457,
   unpack 43 1 6925205423830,
   unpack 43 1 2008081138511,
   unpack 42 1 4073340923238,
   unpack 43 1 1353228654628,
   unpack 43 1 7605970424699,
   unpack 44 1 13915017154309,
   unpack 45 1 6605726078857,
   unpack 45 1 28531078128688,
   unpack 45 1 3955304756552,
   unpack 49 1 443527664256395]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 29 33 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 29 33 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 29 33 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 29 33 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 29 33 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 29 33 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 29 33 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 29 33 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 29 33 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 29 33 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 29 33 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 29 33 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 29 33 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 29 33 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 29 33 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 29 33 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 29 33 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 29 33 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 29 33 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 29 33 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 29 33 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 29 33 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 29 33 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 29 33 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 29 33 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 29 33 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 29 33 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 29 33 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 29 33 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 29 33 d t 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 29 33 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29

end FermionOffset.Pt29s33

namespace FermionOffset.Pt29s34

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 108 1 262259276829213363391578010288128

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 102 1 1260402245053075714237995199143,
   unpack 97 1 39517019964949470444318293630,
   unpack 91 1 2075697868921694795274830065,
   unpack 93 1 191277104350415420828204312,
   unpack 86 1 63272405577520079766692422,
   unpack 82 1 642108132247813402467515,
   unpack 90 1 175134700826533371801386500,
   unpack 84 1 18839139509202982128202689,
   unpack 74 1 16665581671826428441070,
   unpack 75 1 32640449147935786216977,
   unpack 88 1 47095974878641786808758112,
   unpack 79 1 15076738892722980683812,
   unpack 77 1 23128263263299877653553,
   unpack 73 1 1726839466852646402949,
   unpack 70 1 5802070268960999021,
   unpack 83 1 533109898911079590168387,
   unpack 76 1 57741556123562463509453,
   unpack 71 1 159622889605514670582,
   unpack 69 1 496710727346542650689,
   unpack 67 1 35544850794992838998,
   unpack 63 1 8715756087496932897,
   unpack 82 1 150893770393347984726158,
   unpack 76 1 10949292199759174457808,
   unpack 72 1 870843073555851538217,
   unpack 67 1 6777935697971988608,
   unpack 65 1 6851685732233338213,
   unpack 60 1 84178122017339179,
   unpack 56 1 16361915761982978,
   unpack 77 1 35861111985717424582202,
   unpack 72 1 3762229817133899235653,
   unpack 66 1 69651456286451502018,
   unpack 60 1 1084441194421212156,
   unpack 60 1 44098852428199035,
   unpack 57 1 19045025838317729,
   unpack 54 1 619011588574034,
   unpack 49 1 121476852042094,
   unpack 75 1 4741045507438922032258,
   unpack 67 1 142984838466320120321,
   unpack 63 1 8874153482176351667,
   unpack 60 1 1010120291361941265,
   unpack 57 1 22761607447809958,
   unpack 52 1 855370768277905,
   unpack 52 1 61232112801706,
   unpack 50 1 238100426877701,
   unpack 48 1 14495856337916,
   unpack 73 1 1084194296668981259716,
   unpack 67 1 124742753991308942274,
   unpack 60 1 98850885535438827,
   unpack 59 1 539702566988429909,
   unpack 55 1 28897759531714317,
   unpack 54 1 15772639574804195,
   unpack 50 1 231749436368098,
   unpack 48 1 222202407086622,
   unpack 46 1 13336563993716,
   unpack 45 1 31119596711645,
   unpack 72 1 886041264820977931982,
   unpack 67 1 114642099223051080748,
   unpack 60 1 78323613476849581,
   unpack 58 1 275068008833647394,
   unpack 54 1 2183774254092730,
   unpack 53 1 8970401753224710,
   unpack 51 1 482451805109882,
   unpack 44 1 15474423472434,
   unpack 46 1 4486182727167,
   unpack 41 1 29071074551,
   unpack 43 1 2161816189920,
   unpack 71 1 17894845725926739245,
   unpack 66 1 64204927781341389580,
   unpack 61 1 223486137690849088,
   unpack 58 1 216825124280171329,
   unpack 52 1 360943153966789,
   unpack 53 1 8350168227291384,
   unpack 48 1 63766642581810,
   unpack 47 1 124199144232822,
   unpack 44 1 4207850100562,
   unpack 42 1 4344925236587,
   unpack 37 1 116091318910,
   unpack 40 1 843681673238,
   unpack 71 1 588719531900019381927,
   unpack 66 1 56881684451413385801,
   unpack 61 1 381952881425130688,
   unpack 55 1 34762800862926307,
   unpack 54 1 2529260920105449,
   unpack 52 1 3857927847349639,
   unpack 48 1 62976210327625,
   unpack 45 1 28041607371615,
   unpack 44 1 2462580989253,
   unpack 40 1 10098717835,
   unpack 40 1 207831918967,
   unpack 37 1 31992629766,
   unpack 38 1 66597769523,
   unpack 70 1 263651852301435594423,
   unpack 65 1 29378272512394739025,
   unpack 60 1 220972956056586288,
   unpack 56 1 57149955098597988,
   unpack 54 1 4421603439157623,
   unpack 51 1 2242367256176571,
   unpack 40 1 71442251492,
   unpack 46 1 53859202349185,
   unpack 39 1 54813888711,
   unpack 40 1 957374050406,
   unpack 38 1 215492738067,
   unpack 37 1 104448002688,
   unpack 34 1 1377287296,
   unpack 35 1 30949527546,
   unpack 70 1 284773626655583292554,
   unpack 63 1 8686067028432557411,
   unpack 59 1 59249950501316538,
   unpack 55 1 34655848096595988,
   unpack 53 1 63595591118213,
   unpack 50 1 1101982486887789,
   unpack 47 1 29760537780869,
   unpack 43 1 8099817321011,
   unpack 42 1 690943295572,
   unpack 39 1 98468002451,
   unpack 37 1 24466805742,
   unpack 35 1 1043382358,
   unpack 36 1 16864958697,
   unpack 33 1 1999100457,
   unpack 34 1 609101909,
   unpack 69 1 134160245304009816578,
   unpack 62 1 4214366969706872158,
   unpack 58 1 250531172407244,
   unpack 55 1 33054761141007446,
   unpack 53 1 1763003188821814,
   unpack 50 1 961160621039423,
   unpack 45 1 5717972045774,
   unpack 44 1 15359372860591,
   unpack 38 1 213527375815,
   unpack 39 1 444326147949,
   unpack 37 1 132215273407,
   unpack 36 1 58573072188,
   unpack 33 1 7733951510,
   unpack 34 1 14783483063,
   unpack 31 1 141977820,
   unpack 32 1 4149999958,
   unpack 67 1 920497186541844627,
   unpack 62 1 3505144582385038262,
   unpack 58 1 41755974375393183,
   unpack 55 1 27135773452780432,
   unpack 52 1 149271783824177,
   unpack 49 1 436591045812260,
   unpack 45 1 499049645196,
   unpack 42 1 3814122847474,
   unpack 41 1 462444619341,
   unpack 38 1 49516859511,
   unpack 36 1 8161835712,
   unpack 33 1 763224659,
   unpack 34 1 1832992621,
   unpack 28 1 222386595,
   unpack 33 1 655334460,
   unpack 29 1 34394840,
   unpack 32 1 815439807,
   unpack 67 1 26545797007578388513,
   unpack 61 1 1741203643522669210,
   unpack 57 1 3301517743613982,
   unpack 54 1 16280887341007562,
   unpack 51 1 22332241082653,
   unpack 48 1 236739902978373,
   unpack 42 1 246239494224,
   unpack 43 1 7027836337488,
   unpack 31 1 223128904,
   unpack 37 1 130595002781,
   unpack 36 1 52478543002,
   unpack 35 1 29996554374,
   unpack 28 1 251951445,
   unpack 33 1 7195812707,
   unpack 31 1 45923030,
   unpack 31 1 1980814961,
   unpack 29 1 101577108,
   unpack 31 1 1985332713,
   unpack 67 1 25348994613378867534,
   unpack 58 1 238664314486237194,
   unpack 57 1 19197561321962574,
   unpack 53 1 8630979077975121,
   unpack 51 1 273661759562383,
   unpack 46 1 59903320397575,
   unpack 44 1 2671267906234,
   unpack 41 1 1757354908523,
   unpack 39 1 10159803383,
   unpack 37 1 23773695683,
   unpack 36 1 10586270652,
   unpack 30 1 224836881,
   unpack 33 1 1244544796,
   unpack 32 1 3367409198,
   unpack 33 1 1926182141,
   unpack 29 1 413685202,
   unpack 32 1 665719459,
   unpack 29 1 430693595,
   unpack 31 1 362461742,
   unpack 66 1 5730675338781032493,
   unpack 56 1 65231432411002681,
   unpack 56 1 4521199892179409,
   unpack 53 1 7485697936624773,
   unpack 50 1 88548951888502,
   unpack 46 1 53986741740663,
   unpack 42 1 460656847117,
   unpack 41 1 1883155304282,
   unpack 37 1 118525153311,
   unpack 35 1 28250496691,
   unpack 35 1 7390899091,
   unpack 35 1 30132431658,
   unpack 33 1 533265356,
   unpack 33 1 7943141592,
   unpack 33 1 1066857614,
   unpack 33 1 7109322884,
   unpack 32 1 92813896,
   unpack 32 1 3981784753,
   unpack 31 1 88227935,
   unpack 32 1 3426898145,
   unpack 66 1 17193493964257213784,
   unpack 59 1 480087323079223660,
   unpack 55 1 3332374724077206,
   unpack 52 1 4451061128822975,
   unpack 49 1 27468528265831,
   unpack 44 1 13834420532396,
   unpack 42 1 707426633216,
   unpack 39 1 506543951927,
   unpack 36 1 16571610444,
   unpack 31 1 2114373144,
   unpack 37 1 28612569284,
   unpack 35 1 31020365503,
   unpack 35 1 6497759178,
   unpack 35 1 26216480198,
   unpack 34 1 1255595845,
   unpack 34 1 13780063655,
   unpack 34 1 3881766544,
   unpack 33 1 7584158509,
   unpack 33 1 1557495066,
   unpack 33 1 6523502582,
   unpack 31 1 30911806,
   unpack 65 1 4164923297733937644,
   unpack 60 1 897210278438139469,
   unpack 55 1 7747638683404012,
   unpack 52 1 4131867969093505,
   unpack 48 1 27336471127914,
   unpack 44 1 14840371940288,
   unpack 42 1 692528547207,
   unpack 41 1 1669000278930,
   unpack 37 1 115324065232,
   unpack 37 1 109464715051,
   unpack 37 1 12960060135,
   unpack 37 1 105514450995,
   unpack 36 1 12456644813,
   unpack 36 1 51788051999,
   unpack 35 1 3470552880,
   unpack 35 1 26898503841,
   unpack 34 1 1371964023,
   unpack 34 1 14431053839,
   unpack 33 1 44933917,
   unpack 33 1 8547546035,
   unpack 33 1 676104181,
   unpack 33 1 7502334589,
   unpack 65 1 4625141652606011861,
   unpack 60 1 962042973500583943,
   unpack 56 1 17335609633235438,
   unpack 52 1 3916269980847356,
   unpack 48 1 27750556924637,
   unpack 45 1 27022460655511,
   unpack 43 1 2123071378465,
   unpack 41 1 1810985854459,
   unpack 35 1 2038855309,
   unpack 36 1 66863025228,
   unpack 38 1 56144279155,
   unpack 37 1 122171273202,
   unpack 37 1 28568560497,
   unpack 36 1 64006683285,
   unpack 36 1 9233944027,
   unpack 36 1 53208134468,
   unpack 35 1 1703678206,
   unpack 35 1 28670698076,
   unpack 35 1 7130560595,
   unpack 34 1 17004823161,
   unpack 34 1 834391247,
   unpack 34 1 15688720831,
   unpack 35 1 5373557459,
   unpack 65 1 5461312434250913416,
   unpack 61 1 1822485152794387471,
   unpack 56 1 2052851860049074,
   unpack 52 1 3991254339136353,
   unpack 48 1 8933274753927,
   unpack 46 1 54260292135326,
   unpack 44 1 2871465994167,
   unpack 40 1 1078958508265,
   unpack 39 1 134280144301,
   unpack 32 1 4186268806,
   unpack 38 1 59321744492,
   unpack 38 1 206541396112,
   unpack 37 1 15984614518,
   unpack 37 1 108402317047,
   unpack 37 1 33610862689,
   unpack 36 1 64384437045,
   unpack 36 1 10056026482,
   unpack 36 1 53778872990,
   unpack 35 1 1579558906,
   unpack 35 1 29526735296,
   unpack 35 1 7775060592,
   unpack 33 1 7725728415,
   unpack 33 1 1452868337,
   unpack 35 1 30171947436,
   unpack 66 1 11276225184002877224,
   unpack 62 1 3589285804738373712,
   unpack 57 1 6936808193983214,
   unpack 53 1 7908036258991919,
   unpack 49 1 49378618060450,
   unpack 46 1 69066126304011,
   unpack 44 1 5083274419,
   unpack 42 1 3605136650580,
   unpack 40 1 22604842444,
   unpack 38 1 25817181333,
   unpack 38 1 44014087530,
   unpack 37 1 135894045730,
   unpack 37 1 17706450240,
   unpack 37 1 112764371144,
   unpack 36 1 5830035934,
   unpack 36 1 54027451060,
   unpack 35 1 2692094295,
   unpack 34 1 13419313709,
   unpack 33 1 6960755085,
   unpack 35 1 8354649604,
   unpack 35 1 34208869969,
   unpack 35 1 3156975018,
   unpack 37 1 107069759059,
   unpack 37 1 9656585571,
   unpack 37 1 103398671139,
   unpack 67 1 29020473841974632410,
   unpack 62 1 4395921187274834566,
   unpack 59 1 128285481036728899,
   unpack 54 1 15714018474513713,
   unpack 52 1 1077736391191666,
   unpack 46 1 55601479940218,
   unpack 46 1 8129117582685,
   unpack 45 1 26567099884559,
   unpack 41 1 125485481047,
   unpack 39 1 118336850466,
   unpack 39 1 57307738020,
   unpack 38 1 252891220365,
   unpack 38 1 36537214746,
   unpack 38 1 237838765989,
   unpack 38 1 63297720148,
   unpack 37 1 111160143657,
   unpack 36 1 3601352081,
   unpack 35 1 27783498095,
   unpack 35 1 26638356564,
   unpack 37 1 26978182247,
   unpack 36 1 68491970661,
   unpack 37 1 21572605403,
   unpack 38 1 221961628509,
   unpack 38 1 4420507636,
   unpack 39 1 412444732499,
   unpack 39 1 73640284693,
   unpack 69 1 80126599831052623800,
   unpack 65 1 29512111681901580353,
   unpack 60 1 128631894744027493,
   unpack 55 1 32585134304316502,
   unpack 54 1 2658994786344030,
   unpack 50 1 913289962997694,
   unpack 49 1 39629249755748,
   unpack 48 1 213705377069206,
   unpack 44 1 2240566125473,
   unpack 41 1 1994357537797,
   unpack 33 1 159283880,
   unpack 40 1 196373028607,
   unpack 40 1 264780359529,
   unpack 40 1 1064056772757,
   unpack 40 1 171743383913,
   unpack 39 1 444095357493,
   unpack 39 1 98018688434,
   unpack 39 1 518329715350,
   unpack 40 1 254068595325,
   unpack 39 1 450973740428,
   unpack 36 1 52939222289,
   unpack 38 1 46337601824,
   unpack 40 1 81185744434,
   unpack 41 1 1989860710380,
   unpack 41 1 111125280310,
   unpack 41 1 521393548293,
   unpack 44 1 3567464728874,
   unpack 72 1 641545581106251948753,
   unpack 68 1 254311847403773033247,
   unpack 63 1 1893125635662991155,
   unpack 58 1 245123939486269034,
   unpack 57 1 28249944832968772,
   unpack 54 1 15473686233042319,
   unpack 52 1 324438268695260,
   unpack 50 1 916654035962250,
   unpack 46 1 12434895718560,
   unpack 45 1 27816142044189,
   unpack 42 1 154294229463,
   unpack 43 1 1587015756764,
   unpack 42 1 4208869318110,
   unpack 41 1 1725924040145,
   unpack 41 1 457466894700,
   unpack 40 1 839901329756,
   unpack 40 1 1090533032989,
   unpack 40 1 268239016454,
   unpack 41 1 432262774680,
   unpack 38 1 229766614647,
   unpack 41 1 1870134290687,
   unpack 39 1 126052589215,
   unpack 43 1 1903647491694,
   unpack 43 1 8391171264896,
   unpack 42 1 333522659060,
   unpack 45 1 5789107497404,
   unpack 46 1 62964682018057,
   unpack 47 1 16219222190433,
   unpack 75 1 3115395117768193279994,
   unpack 71 1 1916737839397325321029,
   unpack 66 1 11934310049902397568,
   unpack 62 1 3869810257704667570,
   unpack 59 1 39009764706501288,
   unpack 57 1 131744098357698529,
   unpack 55 1 7204307929943848,
   unpack 52 1 3777992377063864,
   unpack 48 1 14238255236814,
   unpack 47 1 137901421675146,
   unpack 48 1 41196391582834,
   unpack 49 1 444375394776739,
   unpack 49 1 134752181894336,
   unpack 48 1 265105238260862,
   unpack 48 1 17429575522064,
   unpack 48 1 273107805958293,
   unpack 48 1 4243345277140,
   unpack 48 1 274195853042020,
   unpack 48 1 12804249781712,
   unpack 48 1 272571074087320,
   unpack 48 1 9441232559627,
   unpack 48 1 265584342448525,
   unpack 48 1 16193670507455,
   unpack 48 1 256639863944378,
   unpack 47 1 937338072480,
   unpack 48 1 45880944000827,
   unpack 51 1 1923983015448668,
   unpack 50 1 123719149390750,
   unpack 51 1 1822806471601075]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 29 34 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 29 34 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 29 34 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 29 34 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 29 34 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 29 34 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 29 34 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 29 34 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 29 34 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 29 34 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 29 34 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 29 34 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 29 34 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 29 34 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 29 34 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 29 34 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 29 34 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 29 34 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 29 34 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 29 34 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 29 34 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 29 34 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 29 34 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 29 34 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 29 34 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 29 34 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 29 34 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 29 34 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 29 34 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 29 34 d t 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 29 34 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29

end FermionOffset.Pt29s34

namespace FermionOffset.Pt29s35

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 101 1 2267650600228229401496703205376

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 95 1 8017014082187953600286539720,
   unpack 90 1 233237136046145047350840633,
   unpack 84 1 16147553890272485068140037,
   unpack 87 1 17165699695853072328378696,
   unpack 79 1 492270383071480414594940,
   unpack 76 1 9653429948153533062728,
   unpack 83 1 685977025138027966587906,
   unpack 78 1 239604260398104361369698,
   unpack 67 1 13868618947550111146,
   unpack 68 1 287685711058757334060,
   unpack 81 1 109223649146554093263317,
   unpack 74 1 3579634745638881281029,
   unpack 71 1 588639512021257951334,
   unpack 66 1 5883558355010124813,
   unpack 64 1 3747484716069153973,
   unpack 76 1 8809418643780472921466,
   unpack 71 1 2162665295062704912331,
   unpack 64 1 1638743523842054253,
   unpack 61 1 2047725946884241438,
   unpack 60 1 149821850000272795,
   unpack 56 1 60282098893971241,
   unpack 76 1 16917369808583748338260,
   unpack 69 1 45664197294262220574,
   unpack 65 1 5862735791376232269,
   unpack 61 1 565928379184056096,
   unpack 58 1 58491629703204393,
   unpack 54 1 4460960324032135,
   unpack 50 1 192412175884871,
   unpack 70 1 155540724185908956169,
   unpack 65 1 30589088628329244495,
   unpack 60 1 900049101063892757,
   unpack 53 1 8236939674453591,
   unpack 53 1 756738109321959,
   unpack 50 1 233706823478954,
   unpack 47 1 10513643320758,
   unpack 43 1 7799764441453,
   unpack 68 1 2573668607333500458,
   unpack 60 1 1150606446859618323,
   unpack 57 1 110732036829486557,
   unpack 53 1 7687933311288428,
   unpack 50 1 275933012259271,
   unpack 45 1 3551367228511,
   unpack 46 1 14410503676585,
   unpack 42 1 599698019353,
   unpack 42 1 715342545816,
   unpack 67 1 16640015192613040340,
   unpack 61 1 1806361976992206232,
   unpack 52 1 4297919858523925,
   unpack 53 1 7339765641538596,
   unpack 49 1 556173873871863,
   unpack 48 1 231674490152640,
   unpack 40 1 245934721406,
   unpack 42 1 4247018562020,
   unpack 39 1 134730341732,
   unpack 39 1 425190659106,
   unpack 65 1 4417218160129173442,
   unpack 60 1 1015422753544873307,
   unpack 55 1 5066063343911084,
   unpack 51 1 1725023777036986,
   unpack 48 1 58119768830447,
   unpack 47 1 114562873205515,
   unpack 44 1 2091265243672,
   unpack 39 1 472675019050,
   unpack 39 1 13601264412,
   unpack 34 1 4279855642,
   unpack 35 1 1756952260,
   unpack 64 1 2344568949266067514,
   unpack 59 1 479914564756902135,
   unpack 54 1 2768978056818751,
   unpack 50 1 1033449790507823,
   unpack 47 1 26942322128205,
   unpack 46 1 61984286353843,
   unpack 42 1 384523957282,
   unpack 40 1 918552482620,
   unpack 36 1 2930476611,
   unpack 36 1 51544170003,
   unpack 31 1 416332853,
   unpack 32 1 3622002530,
   unpack 63 1 859737520116268974,
   unpack 58 1 261417463389367460,
   unpack 53 1 1439014309096171,
   unpack 49 1 502317521243781,
   unpack 47 1 18617026534895,
   unpack 45 1 26928729327708,
   unpack 42 1 1009947427174,
   unpack 37 1 121852252984,
   unpack 37 1 27125339346,
   unpack 31 1 304063386,
   unpack 33 1 1498043790,
   unpack 31 1 324195521,
   unpack 30 1 24919184,
   unpack 62 1 127808051632236643,
   unpack 57 1 142042470694975263,
   unpack 52 1 278934829473370,
   unpack 49 1 507954781218656,
   unpack 47 1 30456413401623,
   unpack 44 1 15692760380795,
   unpack 40 1 140137193314,
   unpack 38 1 237595243321,
   unpack 34 1 2945045683,
   unpack 33 1 7937589316,
   unpack 31 1 1974780599,
   unpack 30 1 994090286,
   unpack 28 1 224121891,
   unpack 29 1 422301637,
   unpack 62 1 105165308265391857,
   unpack 56 1 63116341282241752,
   unpack 52 1 540551996513479,
   unpack 48 1 279937542171314,
   unpack 47 1 30891822857226,
   unpack 43 1 8233846732396,
   unpack 40 1 57970042086,
   unpack 37 1 108174160566,
   unpack 35 1 7255992442,
   unpack 31 1 111569951,
   unpack 30 1 65351402,
   unpack 29 1 127477720,
   unpack 28 1 12716036,
   unpack 24 1 14998856,
   unpack 27 1 18645338,
   unpack 61 1 189307713085111705,
   unpack 55 1 31102354089086777,
   unpack 51 1 379573170974854,
   unpack 49 1 424769975868850,
   unpack 46 1 12935439971405,
   unpack 43 1 7423430586227,
   unpack 39 1 14813814361,
   unpack 37 1 115491690424,
   unpack 28 1 17698571,
   unpack 32 1 3448353649,
   unpack 30 1 861707309,
   unpack 29 1 457368792,
   unpack 26 1 60515124,
   unpack 28 1 202032504,
   unpack 21 1 458637,
   unpack 26 1 56485070,
   unpack 60 1 63177828178398931,
   unpack 54 1 17154980837457846,
   unpack 50 1 67431456217773,
   unpack 48 1 244542721501280,
   unpack 45 1 2414609878374,
   unpack 42 1 3489393022110,
   unpack 39 1 41801688341,
   unpack 35 1 30619202338,
   unpack 33 1 744275060,
   unpack 30 1 200435082,
   unpack 29 1 7389214,
   unpack 26 1 52922076,
   unpack 27 1 17620903,
   unpack 25 1 29382732,
   unpack 26 1 7947871,
   unpack 22 1 4119517,
   unpack 25 1 2601266,
   unpack 60 1 261526212017500945,
   unpack 53 1 8160038340812861,
   unpack 50 1 38290297504999,
   unpack 48 1 220428088962814,
   unpack 45 1 8384833454419,
   unpack 41 1 1870589921364,
   unpack 38 1 31529787587,
   unpack 35 1 30548341451,
   unpack 27 1 25447533,
   unpack 30 1 908519555,
   unpack 27 1 11832206,
   unpack 28 1 264345633,
   unpack 23 1 6578616,
   unpack 27 1 112107403,
   unpack 23 1 993000,
   unpack 26 1 51983814,
   unpack 23 1 1128776,
   unpack 25 1 25729144,
   unpack 60 1 189636476560376122,
   unpack 47 1 13278237968978,
   unpack 50 1 54853824858988,
   unpack 47 1 116383000535054,
   unpack 44 1 1477473372815,
   unpack 39 1 519290488568,
   unpack 38 1 49981104274,
   unpack 31 1 300950077,
   unpack 32 1 813078058,
   unpack 29 1 115195374,
   unpack 30 1 238008171,
   unpack 27 1 123972477,
   unpack 27 1 14945923,
   unpack 26 1 55996844,
   unpack 26 1 7446352,
   unpack 25 1 29767338,
   unpack 25 1 3576769,
   unpack 24 1 13338021,
   unpack 24 1 542227,
   unpack 59 1 34607798634029453,
   unpack 50 1 88279976737355,
   unpack 49 1 22430729510875,
   unpack 46 1 63249230698949,
   unpack 43 1 912835404907,
   unpack 40 1 830879359493,
   unpack 36 1 7917315701,
   unpack 33 1 6547675281,
   unpack 28 1 240349136,
   unpack 30 1 814480130,
   unpack 29 1 125683145,
   unpack 29 1 423010390,
   unpack 27 1 22808662,
   unpack 27 1 111054755,
   unpack 26 1 10599992,
   unpack 26 1 59063043,
   unpack 25 1 5416288,
   unpack 25 1 26325395,
   unpack 23 1 1898632,
   unpack 24 1 13259755,
   unpack 59 1 85887771836433797,
   unpack 51 1 1823441026719739,
   unpack 47 1 11659818786851,
   unpack 45 1 34632346460729,
   unpack 41 1 92359648753,
   unpack 39 1 472883930539,
   unpack 36 1 12360673718,
   unpack 31 1 1832753773,
   unpack 30 1 50718858,
   unpack 27 1 8332912,
   unpack 30 1 184237127,
   unpack 28 1 257949213,
   unpack 28 1 50545069,
   unpack 27 1 115365294,
   unpack 27 1 20199901,
   unpack 26 1 62558561,
   unpack 26 1 16123483,
   unpack 25 1 28506902,
   unpack 25 1 6275751,
   unpack 24 1 14310903,
   unpack 23 1 6638372,
   unpack 59 1 130849051826821257,
   unpack 52 1 3885058473070921,
   unpack 46 1 2216669571114,
   unpack 45 1 30810394571274,
   unpack 40 1 123886578505,
   unpack 39 1 536857952069,
   unpack 36 1 2919206166,
   unpack 33 1 8023153661,
   unpack 28 1 227017965,
   unpack 28 1 256111733,
   unpack 30 1 108484035,
   unpack 30 1 817745369,
   unpack 29 1 121831697,
   unpack 28 1 224369534,
   unpack 27 1 7454669,
   unpack 27 1 106875701,
   unpack 26 1 16698467,
   unpack 24 1 14613803,
   unpack 19 1 17883,
   unpack 24 1 16325832,
   unpack 24 1 1207685,
   unpack 24 1 13931536,
   unpack 59 1 137801448735627544,
   unpack 53 1 6799254981681646,
   unpack 48 1 45598332728919,
   unpack 45 1 30938122631506,
   unpack 42 1 1071427520284,
   unpack 40 1 971103238497,
   unpack 37 1 5551942570,
   unpack 34 1 15047197563,
   unpack 29 1 444590495,
   unpack 29 1 525390933,
   unpack 31 1 334766768,
   unpack 30 1 1067110791,
   unpack 30 1 208148062,
   unpack 29 1 466180681,
   unpack 28 1 2143976,
   unpack 28 1 210672341,
   unpack 27 1 25296928,
   unpack 25 1 26829955,
   unpack 22 1 3730420,
   unpack 23 1 1431370,
   unpack 25 1 5066137,
   unpack 26 1 52083664,
   unpack 27 1 23558047,
   unpack 59 1 86580884016505813,
   unpack 54 1 13864966926279493,
   unpack 49 1 86473263348123,
   unpack 46 1 53700779565493,
   unpack 43 1 1752539663622,
   unpack 41 1 1767380887604,
   unpack 38 1 38125383724,
   unpack 35 1 26494318826,
   unpack 31 1 383422806,
   unpack 28 1 239344175,
   unpack 31 1 330053371,
   unpack 31 1 1698737509,
   unpack 30 1 91228120,
   unpack 29 1 527318678,
   unpack 29 1 127970757,
   unpack 28 1 214472849,
   unpack 27 1 32254271,
   unpack 26 1 10403485,
   unpack 27 1 121486642,
   unpack 27 1 7881183,
   unpack 27 1 111299386,
   unpack 27 1 9312506,
   unpack 27 1 127252468,
   unpack 28 1 247888326,
   unpack 60 1 109642886683704855,
   unpack 55 1 30181781767243222,
   unpack 50 1 72423040511618,
   unpack 46 1 68237292991156,
   unpack 44 1 3055128257585,
   unpack 42 1 3309269951996,
   unpack 39 1 115747278340,
   unpack 36 1 61343457988,
   unpack 32 1 197449729,
   unpack 29 1 3502953,
   unpack 31 1 470276903,
   unpack 30 1 952286418,
   unpack 30 1 104690258,
   unpack 29 1 509525048,
   unpack 29 1 128660392,
   unpack 27 1 121320765,
   unpack 25 1 7006360,
   unpack 26 1 8908884,
   unpack 27 1 129066450,
   unpack 28 1 49409436,
   unpack 27 1 125212299,
   unpack 27 1 4752134,
   unpack 29 1 422599150,
   unpack 30 1 248804757,
   unpack 30 1 21489346,
   unpack 61 1 26895110647721279,
   unpack 56 1 66686964707220154,
   unpack 52 1 846638131697908,
   unpack 48 1 238305038869067,
   unpack 46 1 17090219814277,
   unpack 43 1 7301278235074,
   unpack 41 1 510572577440,
   unpack 38 1 265122788178,
   unpack 33 1 447882112,
   unpack 31 1 1624117194,
   unpack 31 1 371126734,
   unpack 27 1 28601791,
   unpack 27 1 9517082,
   unpack 29 1 535855938,
   unpack 30 1 162752891,
   unpack 29 1 480898319,
   unpack 27 1 1343890,
   unpack 28 1 256400619,
   unpack 29 1 115031951,
   unpack 27 1 125952259,
   unpack 26 1 7164417,
   unpack 29 1 468557933,
   unpack 30 1 94639062,
   unpack 30 1 78967475,
   unpack 33 1 6448691030,
   unpack 33 1 451218067,
   unpack 63 1 373391288044743724,
   unpack 58 1 286881906644145712,
   unpack 54 1 2643706276619540,
   unpack 50 1 1020073024440036,
   unpack 48 1 59622417267163,
   unpack 45 1 33879605331045,
   unpack 43 1 467068097322,
   unpack 41 1 1727454968835,
   unpack 36 1 2800046957,
   unpack 34 1 13331695803,
   unpack 28 1 47467582,
   unpack 33 1 1447768863,
   unpack 29 1 84096363,
   unpack 33 1 6471555947,
   unpack 33 1 2054942180,
   unpack 31 1 2117160581,
   unpack 30 1 63264166,
   unpack 32 1 3554315419,
   unpack 32 1 18592103,
   unpack 32 1 3318180937,
   unpack 30 1 880553076,
   unpack 31 1 1983026319,
   unpack 33 1 323501893,
   unpack 34 1 15045316056,
   unpack 33 1 8155048030,
   unpack 35 1 5643785295,
   unpack 36 1 56333005129,
   unpack 66 1 3459505121306810451,
   unpack 61 1 2269798179364444193,
   unpack 57 1 23488876409379551,
   unpack 53 1 7854285600391148,
   unpack 50 1 130510076742770,
   unpack 48 1 243110835555490,
   unpack 46 1 12568337833552,
   unpack 42 1 4335652881049,
   unpack 38 1 59550460015,
   unpack 35 1 34024113600,
   unpack 34 1 1685123194,
   unpack 35 1 3111791424,
   unpack 35 1 28076042542,
   unpack 28 1 264623954,
   unpack 34 1 1002133496,
   unpack 33 1 7406047189,
   unpack 34 1 14006366684,
   unpack 33 1 390383937,
   unpack 34 1 3891614273,
   unpack 34 1 16554315541,
   unpack 33 1 8222125423,
   unpack 35 1 6128916671,
   unpack 35 1 30417655877,
   unpack 32 1 529374183,
   unpack 38 1 33720341322,
   unpack 39 1 536166890317,
   unpack 41 1 417296752279,
   unpack 42 1 4290241701595,
   unpack 69 1 52158861475999806021,
   unpack 64 1 16942071389759498261,
   unpack 60 1 217976303122559513,
   unpack 56 1 58906243830630135,
   unpack 53 1 1904113262851326,
   unpack 51 1 1709649215195659,
   unpack 48 1 37585594889418,
   unpack 44 1 17388458937574,
   unpack 41 1 499097781375,
   unpack 40 1 835081737995,
   unpack 41 1 540789490509,
   unpack 42 1 3298858495564,
   unpack 41 1 243957161068,
   unpack 41 1 1726233768266,
   unpack 41 1 443887523446,
   unpack 41 1 1836852139991,
   unpack 41 1 357442736730,
   unpack 41 1 1809041447639,
   unpack 41 1 364293913035,
   unpack 41 1 1877210638088,
   unpack 41 1 418885521529,
   unpack 40 1 1005836745276,
   unpack 40 1 129046857610,
   unpack 40 1 1037954536283,
   unpack 39 1 21831835792,
   unpack 41 1 1903919794926,
   unpack 41 1 29966381289,
   unpack 43 1 954237819722,
   unpack 48 1 223750980964863]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 29 35 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 29 35 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 29 35 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 29 35 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 29 35 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 29 35 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 29 35 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 29 35 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 29 35 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 29 35 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 29 35 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 29 35 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 29 35 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 29 35 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 29 35 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 29 35 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 29 35 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 29 35 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 29 35 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 29 35 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 29 35 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 29 35 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 29 35 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 29 35 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 29 35 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 29 35 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 29 35 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 29 35 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 29 35 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 29 35 d t 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 29 35 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29

end FermionOffset.Pt29s35

namespace FermionOffset.Pt29s36

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 101 1 2267650600228229401496703205376

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 95 1 8287554026516212022451648079,
   unpack 90 1 220179414089396972084028828,
   unpack 84 1 15372726215778958214499613,
   unpack 87 1 13116750265678926767420411,
   unpack 77 1 145588086625994704852054,
   unpack 76 1 3454309072666477724490,
   unpack 83 1 951203478890204985657295,
   unpack 78 1 236668284414949987326298,
   unpack 69 1 42836019915678974255,
   unpack 68 1 289376477763155813832,
   unpack 81 1 110642767696854900522560,
   unpack 74 1 3900966688132268795299,
   unpack 71 1 483179827675386831979,
   unpack 66 1 8323059766334689296,
   unpack 64 1 4251523575964952240,
   unpack 76 1 10614029180639603676324,
   unpack 71 1 2237598704424769776405,
   unpack 65 1 6172951702128735832,
   unpack 59 1 101372958311300574,
   unpack 60 1 194012814931184442,
   unpack 54 1 14864709716972298,
   unpack 75 1 979830963031413764395,
   unpack 69 1 139865604506958205996,
   unpack 64 1 940694465886305492,
   unpack 60 1 103367028569443264,
   unpack 57 1 8506149219018084,
   unpack 53 1 350902289072529,
   unpack 50 1 148385858675362,
   unpack 70 1 135047582720362601985,
   unpack 64 1 16809274540424721588,
   unpack 59 1 567643274082638911,
   unpack 55 1 33414589619514022,
   unpack 51 1 90540836093020,
   unpack 48 1 226364426035635,
   unpack 45 1 833390452514,
   unpack 45 1 28151144364630,
   unpack 68 1 1111554276467904178,
   unpack 61 1 1778761185784180871,
   unpack 56 1 16424406674768045,
   unpack 52 1 927602705439360,
   unpack 50 1 75250976690143,
   unpack 45 1 33020783963860,
   unpack 45 1 436126407392,
   unpack 41 1 1987227782192,
   unpack 42 1 1074926432948,
   unpack 67 1 24688083723230518686,
   unpack 61 1 2013385623682745079,
   unpack 52 1 993785996079517,
   unpack 52 1 3788022451683235,
   unpack 48 1 250616061270143,
   unpack 48 1 226499369164781,
   unpack 42 1 604008757132,
   unpack 43 1 6681784679958,
   unpack 38 1 16249188066,
   unpack 38 1 214072313672,
   unpack 65 1 5702092119321437760,
   unpack 59 1 573877078590025745,
   unpack 54 1 416571918053331,
   unpack 49 1 423968418808421,
   unpack 49 1 134282580341950,
   unpack 46 1 69487254930869,
   unpack 44 1 3295697290805,
   unpack 40 1 1036439541957,
   unpack 39 1 130715036360,
   unpack 32 1 788813371,
   unpack 34 1 484464250,
   unpack 64 1 3777173200278190684,
   unpack 58 1 285005271158972462,
   unpack 52 1 1072445784772845,
   unpack 50 1 904998550880285,
   unpack 47 1 10799175818110,
   unpack 45 1 35158955214129,
   unpack 42 1 83976567799,
   unpack 40 1 916546329922,
   unpack 35 1 2373881208,
   unpack 35 1 29556421333,
   unpack 31 1 1915627924,
   unpack 32 1 3265352637,
   unpack 63 1 1511308673360600274,
   unpack 58 1 236066275552385600,
   unpack 51 1 218097222363291,
   unpack 49 1 490337918375854,
   unpack 47 1 25240354473148,
   unpack 44 1 15011502318050,
   unpack 42 1 966195791234,
   unpack 38 1 240574894427,
   unpack 36 1 9365029426,
   unpack 32 1 998521857,
   unpack 32 1 104271376,
   unpack 31 1 458698013,
   unpack 30 1 92864343,
   unpack 62 1 623409183456429831,
   unpack 57 1 115422374212289075,
   unpack 52 1 996118145357276,
   unpack 49 1 499675173512702,
   unpack 46 1 4075224876519,
   unpack 44 1 14261955811958,
   unpack 40 1 127612077288,
   unpack 38 1 241490878577,
   unpack 32 1 928597627,
   unpack 33 1 7103256790,
   unpack 29 1 528992748,
   unpack 29 1 498473382,
   unpack 25 1 31547593,
   unpack 28 1 257694512,
   unpack 62 1 571522841029517208,
   unpack 55 1 29437363194390110,
   unpack 52 1 893449196754097,
   unpack 48 1 270374125129851,
   unpack 46 1 5346584397866,
   unpack 43 1 7782354681955,
   unpack 40 1 108452429721,
   unpack 37 1 105711591480,
   unpack 34 1 1663625240,
   unpack 30 1 16968642,
   unpack 31 1 505732634,
   unpack 28 1 48360405,
   unpack 28 1 30641058,
   unpack 26 1 58254386,
   unpack 27 1 26465156,
   unpack 61 1 411659116549642788,
   unpack 54 1 15793502642064638,
   unpack 51 1 518465046523648,
   unpack 48 1 263319211888154,
   unpack 45 1 1407301224871,
   unpack 43 1 7118366333533,
   unpack 39 1 38175069884,
   unpack 37 1 108918825381,
   unpack 31 1 2093463798,
   unpack 32 1 3332159828,
   unpack 28 1 230063828,
   unpack 29 1 460363769,
   unpack 25 1 27360177,
   unpack 27 1 127584355,
   unpack 24 1 1791189,
   unpack 25 1 32975088,
   unpack 60 1 117060419884924671,
   unpack 54 1 14270036638568304,
   unpack 50 1 96053109310190,
   unpack 48 1 221263618662132,
   unpack 45 1 5513141054089,
   unpack 42 1 3429854209125,
   unpack 39 1 47935883465,
   unpack 35 1 27433986716,
   unpack 33 1 1952464167,
   unpack 29 1 81273027,
   unpack 30 1 154522818,
   unpack 26 1 50554777,
   unpack 28 1 65925723,
   unpack 25 1 33067379,
   unpack 26 1 8463499,
   unpack 22 1 3203600,
   unpack 25 1 8341784,
   unpack 59 1 1646430271887254,
   unpack 53 1 6781935384808666,
   unpack 50 1 107668475357964,
   unpack 47 1 133217936949929,
   unpack 44 1 1081298792322,
   unpack 41 1 1902350568887,
   unpack 38 1 36471630487,
   unpack 35 1 28904355962,
   unpack 30 1 947522905,
   unpack 30 1 1057347449,
   unpack 28 1 25908283,
   unpack 28 1 263305684,
   unpack 26 1 12186539,
   unpack 27 1 106802544,
   unpack 25 1 6213556,
   unpack 25 1 28447193,
   unpack 16 1 10066,
   unpack 24 1 13661871,
   unpack 59 1 212303191297508,
   unpack 47 1 12796133782793,
   unpack 50 1 162318527329438,
   unpack 47 1 109424046781836,
   unpack 44 1 2731808198468,
   unpack 40 1 908544872013,
   unpack 38 1 67732114174,
   unpack 31 1 1615339256,
   unpack 32 1 1058462988,
   unpack 26 1 4414714,
   unpack 30 1 251856984,
   unpack 27 1 118360704,
   unpack 27 1 20349512,
   unpack 26 1 51890720,
   unpack 26 1 12970110,
   unpack 25 1 26136080,
   unpack 24 1 1414047,
   unpack 23 1 6334643,
   unpack 23 1 1070579,
   unpack 59 1 109379635622075035,
   unpack 48 1 211167788172007,
   unpack 49 1 78308599289083,
   unpack 46 1 61280284516426,
   unpack 43 1 1388418385849,
   unpack 40 1 873804570357,
   unpack 35 1 3211765735,
   unpack 33 1 7030541100,
   unpack 30 1 898691010,
   unpack 30 1 908878865,
   unpack 28 1 10879223,
   unpack 28 1 239909183,
   unpack 26 1 15824704,
   unpack 26 1 57031135,
   unpack 25 1 2533244,
   unpack 25 1 29334854,
   unpack 24 1 2902286,
   unpack 24 1 15196138,
   unpack 23 1 2026426,
   unpack 22 1 3219277,
   unpack 58 1 3740272662235738,
   unpack 51 1 2012709969231674,
   unpack 47 1 1498311394507,
   unpack 45 1 32077559474993,
   unpack 42 1 970127400234,
   unpack 39 1 464942753644,
   unpack 35 1 3198369362,
   unpack 29 1 480013517,
   unpack 30 1 27867399,
   unpack 27 1 116770421,
   unpack 29 1 27832648,
   unpack 28 1 208302612,
   unpack 27 1 26397469,
   unpack 25 1 32462631,
   unpack 26 1 16771779,
   unpack 24 1 15511167,
   unpack 24 1 3767879,
   unpack 23 1 6668608,
   unpack 24 1 3981334,
   unpack 23 1 7792517,
   unpack 18 1 225995,
   unpack 58 1 34673021053923347,
   unpack 52 1 3591055298288958,
   unpack 47 1 18831210255106,
   unpack 45 1 26532542134575,
   unpack 41 1 468249171539,
   unpack 39 1 470805352989,
   unpack 36 1 15045656971,
   unpack 33 1 7539079270,
   unpack 26 1 4036156,
   unpack 29 1 491720729,
   unpack 30 1 254774682,
   unpack 29 1 453101473,
   unpack 28 1 57328522,
   unpack 27 1 109204578,
   unpack 26 1 11483384,
   unpack 25 1 27192023,
   unpack 22 1 899574,
   unpack 22 1 958393,
   unpack 22 1 3651257,
   unpack 23 1 8108012,
   unpack 25 1 7893180,
   unpack 24 1 13350251,
   unpack 58 1 25792767041012190,
   unpack 52 1 4201636674613073,
   unpack 48 1 50927766011050,
   unpack 45 1 27095331045277,
   unpack 42 1 1073040575935,
   unpack 40 1 854001170686,
   unpack 37 1 27854757701,
   unpack 34 1 13260968784,
   unpack 27 1 102333804,
   unpack 29 1 475410652,
   unpack 30 1 98700254,
   unpack 30 1 816026466,
   unpack 29 1 124575182,
   unpack 28 1 217181636,
   unpack 27 1 19970075,
   unpack 26 1 53109280,
   unpack 23 1 728906,
   unpack 24 1 853168,
   unpack 25 1 27968821,
   unpack 25 1 4371694,
   unpack 24 1 14349409,
   unpack 24 1 14649887,
   unpack 26 1 16126148,
   unpack 59 1 114133894759675506,
   unpack 53 1 8904624108916262,
   unpack 49 1 98617598955829,
   unpack 45 1 34116338482753,
   unpack 43 1 1142799770621,
   unpack 41 1 1785250440177,
   unpack 38 1 41411202044,
   unpack 34 1 17006895820,
   unpack 31 1 1830394119,
   unpack 29 1 86870959,
   unpack 30 1 129485532,
   unpack 30 1 808361899,
   unpack 29 1 132788466,
   unpack 28 1 228652075,
   unpack 27 1 13891573,
   unpack 26 1 56690251,
   unpack 24 1 2803726,
   unpack 23 1 1502816,
   unpack 25 1 28797783,
   unpack 26 1 11632783,
   unpack 26 1 52646184,
   unpack 26 1 8676171,
   unpack 26 1 58303048,
   unpack 21 1 1927842,
   unpack 60 1 185950410741950722,
   unpack 55 1 28200353555468005,
   unpack 50 1 83400897190644,
   unpack 47 1 114892472843984,
   unpack 45 1 7635095250202,
   unpack 42 1 4008850957367,
   unpack 39 1 26875750440,
   unpack 36 1 57229396669,
   unpack 32 1 542015412,
   unpack 30 1 965206747,
   unpack 25 1 8347679,
   unpack 28 1 11460712,
   unpack 28 1 19519429,
   unpack 29 1 429687491,
   unpack 27 1 910293,
   unpack 22 1 3908419,
   unpack 24 1 1660425,
   unpack 26 1 61699733,
   unpack 23 1 58898,
   unpack 26 1 13439479,
   unpack 24 1 3285721,
   unpack 26 1 56112677,
   unpack 28 1 204666023,
   unpack 28 1 33075030,
   unpack 30 1 251711798,
   unpack 61 1 120228067469414947,
   unpack 56 1 65390611604523167,
   unpack 52 1 689820201576834,
   unpack 49 1 444740142587226,
   unpack 46 1 3364905174858,
   unpack 44 1 14509659198766,
   unpack 41 1 267199514231,
   unpack 38 1 219602661620,
   unpack 34 1 2483054406,
   unpack 33 1 6507569323,
   unpack 29 1 448175249,
   unpack 31 1 234343870,
   unpack 26 1 61312962,
   unpack 30 1 932296346,
   unpack 30 1 244395826,
   unpack 27 1 117567680,
   unpack 21 1 159955,
   unpack 29 1 433996856,
   unpack 29 1 61896995,
   unpack 27 1 116530579,
   unpack 26 1 50350216,
   unpack 28 1 255352881,
   unpack 30 1 118873415,
   unpack 29 1 448005205,
   unpack 30 1 1015832117,
   unpack 32 1 371360076,
   unpack 63 1 208486943819205758,
   unpack 59 1 452647972979265976,
   unpack 54 1 1313782801925160,
   unpack 51 1 1840850139009799,
   unpack 48 1 31954367121055,
   unpack 46 1 55373803172141,
   unpack 43 1 1360371857579,
   unpack 39 1 517965941265,
   unpack 35 1 6481726036,
   unpack 31 1 1638131956,
   unpack 32 1 116253741,
   unpack 31 1 526113106,
   unpack 32 1 3601634697,
   unpack 30 1 989926713,
   unpack 32 1 997522659,
   unpack 29 1 532720611,
   unpack 30 1 825645191,
   unpack 29 1 490864289,
   unpack 31 1 263825913,
   unpack 30 1 929108028,
   unpack 31 1 1716000605,
   unpack 29 1 46828192,
   unpack 32 1 348158546,
   unpack 33 1 7851267502,
   unpack 32 1 4202267266,
   unpack 36 1 16079825540,
   unpack 37 1 136794355848,
   unpack 67 1 34431520968311002683,
   unpack 61 1 2243615582953855570,
   unpack 57 1 24110601639088345,
   unpack 53 1 7937412759413751,
   unpack 50 1 135213435450300,
   unpack 48 1 218646878376611,
   unpack 45 1 6054523201098,
   unpack 41 1 1779856424080,
   unpack 36 1 7350539406,
   unpack 34 1 4098274177,
   unpack 35 1 8196715496,
   unpack 34 1 13960347845,
   unpack 34 1 16481791936,
   unpack 33 1 1438201734,
   unpack 34 1 4152741341,
   unpack 33 1 7281046104,
   unpack 32 1 4120197815,
   unpack 33 1 1816246153,
   unpack 32 1 147757887,
   unpack 34 1 12905174412,
   unpack 30 1 104681949,
   unpack 34 1 3807450170,
   unpack 35 1 27860540973,
   unpack 35 1 8083132051,
   unpack 37 1 12306580388,
   unpack 40 1 843566482658,
   unpack 41 1 195046609323,
   unpack 42 1 4239550825171,
   unpack 69 1 14940396061399783518,
   unpack 64 1 15381948958860921172,
   unpack 59 1 5031679261416026,
   unpack 55 1 35511202789920433,
   unpack 52 1 369391658461500,
   unpack 50 1 900416319378938,
   unpack 47 1 22134260792465,
   unpack 43 1 7728169500218,
   unpack 41 1 541858084486,
   unpack 40 1 871522324747,
   unpack 40 1 202633681073,
   unpack 41 1 1683895418040,
   unpack 40 1 58269299912,
   unpack 40 1 910240518353,
   unpack 40 1 178786797500,
   unpack 40 1 960209153643,
   unpack 40 1 144139361372,
   unpack 40 1 940121376778,
   unpack 40 1 147024969829,
   unpack 40 1 969967341174,
   unpack 40 1 168858835941,
   unpack 40 1 832482494213,
   unpack 39 1 20351305072,
   unpack 40 1 877593684175,
   unpack 39 1 25307015170,
   unpack 41 1 427455777916,
   unpack 43 1 7410413181340,
   unpack 45 1 3042846230266,
   unpack 48 1 215935075350796]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 29 36 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 29 36 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 29 36 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 29 36 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 29 36 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 29 36 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 29 36 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 29 36 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 29 36 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 29 36 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 29 36 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 29 36 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 29 36 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 29 36 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 29 36 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 29 36 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 29 36 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 29 36 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 29 36 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 29 36 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 29 36 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 29 36 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 29 36 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 29 36 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 29 36 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 29 36 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 29 36 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 29 36 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 29 36 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 29 36 d t 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 29 36 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29

end FermionOffset.Pt29s36

namespace FermionOffset.Pt29s37

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 98 1 258456325028528675187087900672

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 92 1 1178761652215269359634595482,
   unpack 87 1 37576896041278638793674311,
   unpack 80 1 1168709706686283318081224,
   unpack 84 1 3784903639185489309123575,
   unpack 72 1 4615833811972719282997,
   unpack 73 1 1198188507639325894134,
   unpack 80 1 256153581554585957940421,
   unpack 74 1 17345766208432282192350,
   unpack 66 1 5349919575264137049,
   unpack 65 1 27755581499848114830,
   unpack 78 1 49120321176380016659560,
   unpack 70 1 193508192251386943014,
   unpack 67 1 4561878256028156766,
   unpack 63 1 2035774387306936502,
   unpack 60 1 188523923343553267,
   unpack 73 1 2295962151185342797026,
   unpack 68 1 260538278803396901143,
   unpack 62 1 1034744949602489065,
   unpack 58 1 36456079699850090,
   unpack 56 1 8565038031344369,
   unpack 50 1 869938559807902,
   unpack 72 1 723916872696390555420,
   unpack 65 1 9057388140358236742,
   unpack 60 1 14641549793514477,
   unpack 57 1 35183125497997645,
   unpack 54 1 3758537255978504,
   unpack 50 1 170645547590973,
   unpack 47 1 18835014004158,
   unpack 67 1 17284375782149472433,
   unpack 61 1 1770007932033534484,
   unpack 56 1 65751767432410984,
   unpack 53 1 7116058948319728,
   unpack 48 1 228590724921162,
   unpack 47 1 115452082846590,
   unpack 41 1 1682235622852,
   unpack 42 1 4038712787494,
   unpack 65 1 4773570078458827477,
   unpack 59 1 475810606300805111,
   unpack 54 1 968175958336830,
   unpack 51 1 479853550595029,
   unpack 47 1 3714265338072,
   unpack 44 1 16310605580369,
   unpack 41 1 15169826955,
   unpack 40 1 917560680248,
   unpack 38 1 56383516744,
   unpack 63 1 78715298720535582,
   unpack 58 1 255414798867467389,
   unpack 51 1 219806691324884,
   unpack 45 1 28534338292615,
   unpack 44 1 2440371426958,
   unpack 44 1 16911294555075,
   unpack 40 1 254210006841,
   unpack 39 1 509264724894,
   unpack 35 1 3064477819,
   unpack 33 1 7449514707,
   unpack 62 1 774630817505727540,
   unpack 57 1 109309511084815756,
   unpack 51 1 277804660280865,
   unpack 47 1 23076819244107,
   unpack 45 1 473563372315,
   unpack 43 1 7053775525486,
   unpack 40 1 133000035992,
   unpack 37 1 131676165281,
   unpack 34 1 104153559,
   unpack 29 1 488628245,
   unpack 30 1 168396514,
   unpack 61 1 434377224453417669,
   unpack 56 1 54830921826770155,
   unpack 48 1 259390558901352,
   unpack 45 1 32608536757836,
   unpack 44 1 2931865663586,
   unpack 42 1 3437691301611,
   unpack 39 1 121178762745,
   unpack 37 1 108356036843,
   unpack 30 1 946312689,
   unpack 32 1 3261569853,
   unpack 29 1 409320226,
   unpack 28 1 256781662,
   unpack 60 1 113354706963057262,
   unpack 54 1 17227755248338535,
   unpack 47 1 12898807093040,
   unpack 45 1 29733511853419,
   unpack 44 1 4072686726800,
   unpack 40 1 895602667591,
   unpack 38 1 24438561028,
   unpack 35 1 26133396993,
   unpack 32 1 7252067,
   unpack 29 1 100513916,
   unpack 29 1 54803907,
   unpack 27 1 25547750,
   unpack 27 1 19943191,
   unpack 59 1 132393657472112164,
   unpack 53 1 7663392990490113,
   unpack 48 1 55711116251310,
   unpack 46 1 55241905769797,
   unpack 43 1 1580035697645,
   unpack 40 1 1044988667124,
   unpack 37 1 20973399785,
   unpack 35 1 28459056282,
   unpack 25 1 29681260,
   unpack 30 1 811420910,
   unpack 25 1 5786482,
   unpack 26 1 61647812,
   unpack 24 1 3084728,
   unpack 25 1 28248326,
   unpack 59 1 140293390464318878,
   unpack 50 1 1088857964479630,
   unpack 48 1 32444588680831,
   unpack 45 1 27358678937714,
   unpack 42 1 60780260561,
   unpack 39 1 518377365026,
   unpack 37 1 28914375642,
   unpack 33 1 7107343293,
   unpack 31 1 522550889,
   unpack 26 1 14187650,
   unpack 28 1 63398281,
   unpack 23 1 6378967,
   unpack 25 1 3954389,
   unpack 23 1 7235120,
   unpack 23 1 511539,
   unpack 57 1 393969510706616,
   unpack 49 1 512362444334052,
   unpack 47 1 7396963381289,
   unpack 45 1 27835030498093,
   unpack 42 1 934987081546,
   unpack 39 1 520023191194,
   unpack 36 1 9704972444,
   unpack 33 1 7959246458,
   unpack 28 1 255040512,
   unpack 28 1 256265761,
   unpack 24 1 3252840,
   unpack 26 1 57189435,
   unpack 23 1 1070156,
   unpack 24 1 14221417,
   unpack 22 1 1017579,
   unpack 22 1 3224164,
   unpack 57 1 17879701744619907,
   unpack 49 1 557442004590705,
   unpack 47 1 18103281319619,
   unpack 44 1 15197185609581,
   unpack 41 1 203723203857,
   unpack 38 1 241953590184,
   unpack 36 1 15577385261,
   unpack 31 1 1663361702,
   unpack 29 1 55523940,
   unpack 23 1 1137900,
   unpack 27 1 22844259,
   unpack 24 1 12838602,
   unpack 24 1 280242,
   unpack 22 1 3925533,
   unpack 23 1 2011642,
   unpack 19 1 503819,
   unpack 20 1 79964,
   unpack 56 1 10668962641103083,
   unpack 49 1 520527427377770,
   unpack 47 1 33474859072548,
   unpack 44 1 14175425901237,
   unpack 41 1 471357715805,
   unpack 38 1 230093947739,
   unpack 35 1 7264042806,
   unpack 32 1 3294745041,
   unpack 27 1 101832713,
   unpack 27 1 134061931,
   unpack 25 1 4274667,
   unpack 25 1 30697667,
   unpack 23 1 988534,
   unpack 23 1 7577407,
   unpack 21 1 121499,
   unpack 21 1 1805966,
   unpack 18 1 246628,
   unpack 19 1 508208,
   unpack 56 1 17561767946713077,
   unpack 48 1 279162069715757,
   unpack 46 1 10411954111306,
   unpack 43 1 7514697161355,
   unpack 40 1 153149934476,
   unpack 37 1 106449777748,
   unpack 34 1 3144151312,
   unpack 25 1 6916732,
   unpack 28 1 39977673,
   unpack 25 1 29056952,
   unpack 26 1 9346274,
   unpack 24 1 13457278,
   unpack 24 1 3769252,
   unpack 22 1 3525648,
   unpack 22 1 532422,
   unpack 21 1 1675162,
   unpack 20 1 86604,
   unpack 17 1 127776,
   unpack 19 1 84353,
   unpack 55 1 6831409473018878,
   unpack 48 1 257873647583208,
   unpack 45 1 2555780898177,
   unpack 43 1 6611945506483,
   unpack 39 1 34985599599,
   unpack 36 1 66285793035,
   unpack 32 1 179120372,
   unpack 29 1 431263076,
   unpack 26 1 51260976,
   unpack 27 1 104074172,
   unpack 25 1 7078539,
   unpack 25 1 25286652,
   unpack 22 1 566601,
   unpack 22 1 3399415,
   unpack 21 1 353919,
   unpack 21 1 1666514,
   unpack 18 1 52462,
   unpack 20 1 872807,
   unpack 17 1 28650,
   unpack 17 1 101388,
   unpack 55 1 5929722482650604,
   unpack 48 1 267864996826768,
   unpack 45 1 7174792817369,
   unpack 42 1 3498793280912,
   unpack 39 1 124851412749,
   unpack 36 1 53272863071,
   unpack 31 1 19558100,
   unpack 27 1 33467347,
   unpack 27 1 25545711,
   unpack 26 1 55294490,
   unpack 26 1 15230788,
   unpack 24 1 15486269,
   unpack 23 1 1122416,
   unpack 21 1 1846689,
   unpack 21 1 355725,
   unpack 19 1 424444,
   unpack 17 1 31246,
   unpack 17 1 26873,
   unpack 19 1 89124,
   unpack 19 1 412567,
   unpack 16 1 53714,
   unpack 55 1 8627075116290496,
   unpack 49 1 427269228503544,
   unpack 44 1 1052570071065,
   unpack 40 1 1063961165213,
   unpack 37 1 8601388833,
   unpack 35 1 28567545433,
   unpack 31 1 220263684,
   unpack 30 1 836973212,
   unpack 26 1 4352141,
   unpack 26 1 62601369,
   unpack 26 1 12786863,
   unpack 25 1 30737491,
   unpack 24 1 2919004,
   unpack 23 1 6929501,
   unpack 22 1 999295,
   unpack 20 1 949336,
   unpack 18 1 223789,
   unpack 19 1 102665,
   unpack 19 1 419316,
   unpack 17 1 110080,
   unpack 20 1 158325,
   unpack 20 1 789790,
   unpack 55 1 6966988554801986,
   unpack 49 1 493402266025768,
   unpack 45 1 8233623819954,
   unpack 40 1 1073603096273,
   unpack 38 1 44368147471,
   unpack 35 1 34208595204,
   unpack 32 1 169089789,
   unpack 30 1 964364024,
   unpack 25 1 27565576,
   unpack 26 1 51286092,
   unpack 26 1 9816227,
   unpack 25 1 30407758,
   unpack 24 1 2601500,
   unpack 23 1 7359860,
   unpack 22 1 327182,
   unpack 21 1 1924231,
   unpack 18 1 62624,
   unpack 19 1 126760,
   unpack 20 1 803802,
   unpack 20 1 166829,
   unpack 20 1 873105,
   unpack 20 1 796843,
   unpack 22 1 544524,
   unpack 55 1 1062019028473396,
   unpack 50 1 1042271496590476,
   unpack 45 1 1512481998685,
   unpack 42 1 3380321026866,
   unpack 39 1 59647608104,
   unpack 37 1 108700423950,
   unpack 34 1 3370186574,
   unpack 31 1 2000056532,
   unpack 28 1 204202193,
   unpack 25 1 6475864,
   unpack 25 1 617445,
   unpack 25 1 25545630,
   unpack 24 1 4137360,
   unpack 23 1 7818074,
   unpack 22 1 17153,
   unpack 22 1 3168496,
   unpack 20 1 192113,
   unpack 20 1 975170,
   unpack 19 1 29004,
   unpack 21 1 520510,
   unpack 21 1 1806091,
   unpack 21 1 345837,
   unpack 22 1 3760833,
   unpack 22 1 985484,
   unpack 56 1 5585219219987796,
   unpack 52 1 3401966122631699,
   unpack 47 1 29442692248493,
   unpack 44 1 13220972069334,
   unpack 41 1 337792330691,
   unpack 39 1 414475055494,
   unpack 35 1 1968045113,
   unpack 33 1 6725648972,
   unpack 28 1 31350989,
   unpack 27 1 131838211,
   unpack 25 1 30312032,
   unpack 25 1 7428356,
   unpack 25 1 4759447,
   unpack 25 1 31672084,
   unpack 24 1 261902,
   unpack 24 1 13578989,
   unpack 24 1 2810389,
   unpack 24 1 15587317,
   unpack 24 1 2330949,
   unpack 24 1 13073989,
   unpack 24 1 3376041,
   unpack 24 1 15213200,
   unpack 23 1 481103,
   unpack 21 1 1745445,
   unpack 25 1 5167506,
   unpack 57 1 7625746186719771,
   unpack 53 1 7619031383391495,
   unpack 49 1 121580402683316,
   unpack 45 1 32043609287380,
   unpack 43 1 2034331858790,
   unpack 40 1 951558812309,
   unpack 37 1 30735823100,
   unpack 34 1 13406240279,
   unpack 30 1 7079573,
   unpack 29 1 441267002,
   unpack 27 1 110009591,
   unpack 27 1 19634437,
   unpack 23 1 6469563,
   unpack 26 1 55473167,
   unpack 25 1 4349268,
   unpack 21 1 1663680,
   unpack 21 1 2028686,
   unpack 24 1 15828749,
   unpack 25 1 7850708,
   unpack 21 1 1760187,
   unpack 17 1 128881,
   unpack 23 1 8007123,
   unpack 25 1 5279149,
   unpack 26 1 53465068,
   unpack 23 1 6385925,
   unpack 28 1 46462140,
   unpack 60 1 262557402218998262,
   unpack 55 1 31157912483938615,
   unpack 51 1 329727902706830,
   unpack 47 1 123558690701063,
   unpack 44 1 1258582607472,
   unpack 42 1 3398438572034,
   unpack 38 1 32438452440,
   unpack 34 1 16464692703,
   unpack 30 1 80955297,
   unpack 29 1 406311104,
   unpack 30 1 265226609,
   unpack 25 1 6786389,
   unpack 28 1 265526581,
   unpack 27 1 105078460,
   unpack 27 1 11786497,
   unpack 26 1 53684423,
   unpack 26 1 62110830,
   unpack 26 1 54278039,
   unpack 26 1 4435904,
   unpack 26 1 55459077,
   unpack 26 1 53727456,
   unpack 26 1 1646424,
   unpack 28 1 45853185,
   unpack 28 1 258579125,
   unpack 28 1 231156929,
   unpack 30 1 78525560,
   unpack 32 1 3277901323,
   unpack 63 1 1887604403775404218,
   unpack 57 1 141189672867573185,
   unpack 53 1 404170042141105,
   unpack 49 1 498552911356944,
   unpack 46 1 6511576814298,
   unpack 43 1 8571055833753,
   unpack 40 1 136766971105,
   unpack 36 1 56361344568,
   unpack 31 1 496751629,
   unpack 30 1 224616108,
   unpack 32 1 939433427,
   unpack 30 1 962194449,
   unpack 30 1 961829111,
   unpack 27 1 32585785,
   unpack 29 1 62687428,
   unpack 29 1 479929150,
   unpack 28 1 214476807,
   unpack 28 1 225428773,
   unpack 24 1 3127690,
   unpack 29 1 502927564,
   unpack 28 1 62122789,
   unpack 25 1 28590857,
   unpack 29 1 419571958,
   unpack 31 1 507140983,
   unpack 31 1 109231631,
   unpack 34 1 15472248870,
   unpack 36 1 17134501611,
   unpack 31 1 52272018,
   unpack 65 1 1251457496666300109,
   unpack 60 1 918107283979373410,
   unpack 56 1 16558647571310792,
   unpack 51 1 2118423875228360,
   unpack 48 1 15676945370054,
   unpack 46 1 53683576005209,
   unpack 42 1 65864779872,
   unpack 39 1 510877186760,
   unpack 37 1 11375850638,
   unpack 36 1 61408925365,
   unpack 36 1 10165205830,
   unpack 37 1 103249778674,
   unpack 36 1 7012375729,
   unpack 36 1 55074043946,
   unpack 36 1 10300497140,
   unpack 36 1 55434638095,
   unpack 36 1 10496597904,
   unpack 36 1 55275858208,
   unpack 36 1 10481552712,
   unpack 36 1 54424524644,
   unpack 36 1 13758508718,
   unpack 36 1 53789693283,
   unpack 35 1 4251602675,
   unpack 36 1 51728036880,
   unpack 36 1 14549152554,
   unpack 36 1 14316219745,
   unpack 39 1 461620654409,
   unpack 41 1 393006884645,
   unpack 42 1 3569810039334]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 29 37 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 29 37 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 29 37 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 29 37 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 29 37 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 29 37 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 29 37 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 29 37 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 29 37 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 29 37 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 29 37 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 29 37 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 29 37 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 29 37 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 29 37 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 29 37 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 29 37 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 29 37 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 29 37 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 29 37 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 29 37 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 29 37 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 29 37 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 29 37 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 29 37 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 29 37 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 29 37 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 29 37 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 29 37 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 29 37 d t 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 29 37 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29

end FermionOffset.Pt29s37

namespace FermionOffset.Pt29s38

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 104 1 20141204801825835211973625643008

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 98 1 23167389831233911144889125544,
   unpack 93 1 846795866726539478509005703,
   unpack 87 1 137790093122921379859434819,
   unpack 90 1 18232484159367751441657084,
   unpack 79 1 23762669690276400864141,
   unpack 80 1 261215055185277309656478,
   unpack 86 1 10864952067474512313781103,
   unpack 81 1 1969609119924623717000924,
   unpack 74 1 1680497849288695472514,
   unpack 70 1 1094071854382475721772,
   unpack 85 1 9642254462090458735405414,
   unpack 76 1 3293807156892880781268,
   unpack 74 1 3054892618569454941029,
   unpack 69 1 58843633491867723085,
   unpack 66 1 8770444775781538334,
   unpack 79 1 89433951473492992823584,
   unpack 75 1 29851131947141650059895,
   unpack 69 1 116374346468110899723,
   unpack 65 1 6969065365283307567,
   unpack 62 1 199406311339458651,
   unpack 58 1 283427778938030712,
   unpack 78 1 8179453020968876830994,
   unpack 71 1 550942335513906749329,
   unpack 67 1 35825447565403763334,
   unpack 63 1 2198645397686424771,
   unpack 60 1 141085001281404428,
   unpack 56 1 5340943442332519,
   unpack 54 1 2503189785229799,
   unpack 74 1 1359596804572153141532,
   unpack 67 1 125239296858972840021,
   unpack 63 1 8202902676816091808,
   unpack 60 1 1034937905199018058,
   unpack 57 1 114620274622928433,
   unpack 55 1 27879686503476171,
   unpack 50 1 1125251252673837,
   unpack 49 1 557554069043736,
   unpack 72 1 723560579726332556282,
   unpack 66 1 56576532221327468040,
   unpack 62 1 852738670367863470,
   unpack 58 1 34619697160252119,
   unpack 54 1 1236089089625670,
   unpack 51 1 2209469487804158,
   unpack 47 1 34189965734972,
   unpack 47 1 116470350969622,
   unpack 44 1 3391802103988,
   unpack 70 1 40624483175392492486,
   unpack 65 1 29947141013117597975,
   unpack 56 1 7796904880551219,
   unpack 54 1 15467129367178880,
   unpack 50 1 1039696234829618,
   unpack 51 1 1938789333840940,
   unpack 44 1 17467202145840,
   unpack 46 1 56359298368281,
   unpack 40 1 154264770913,
   unpack 40 1 890502641645,
   unpack 69 1 115015898936432476054,
   unpack 64 1 14482341508056695154,
   unpack 58 1 71010950556082843,
   unpack 55 1 8493671571582630,
   unpack 52 1 571028721556201,
   unpack 49 1 456145421935805,
   unpack 46 1 11006394932795,
   unpack 44 1 14672764590294,
   unpack 40 1 166016170725,
   unpack 37 1 121434554400,
   unpack 37 1 29741770020,
   unpack 68 1 70890929368678309324,
   unpack 63 1 6964485709514978386,
   unpack 56 1 54738717337311380,
   unpack 46 1 62037504147446,
   unpack 51 1 474313565273114,
   unpack 48 1 223851009033549,
   unpack 45 1 8569304918607,
   unpack 43 1 7659915937157,
   unpack 39 1 499018539342,
   unpack 38 1 249146453817,
   unpack 35 1 29767471445,
   unpack 35 1 29005700259,
   unpack 67 1 29056518549090608642,
   unpack 61 1 1814558456240301165,
   unpack 54 1 1385635262471330,
   unpack 52 1 3732331990585912,
   unpack 50 1 99806310709996,
   unpack 46 1 65801279925174,
   unpack 45 1 7335528333479,
   unpack 41 1 1775453177305,
   unpack 39 1 107081814741,
   unpack 35 1 3667462836,
   unpack 35 1 947867665,
   unpack 32 1 955700312,
   unpack 33 1 808484144,
   unpack 65 1 6407395532163018159,
   unpack 59 1 494270880173302145,
   unpack 54 1 725894931658839,
   unpack 52 1 3647352081934097,
   unpack 49 1 86218251776973,
   unpack 46 1 64751597815067,
   unpack 43 1 453521013891,
   unpack 41 1 1893373459667,
   unpack 31 1 1615335358,
   unpack 36 1 52372367247,
   unpack 33 1 1778491478,
   unpack 33 1 7350387676,
   unpack 30 1 73794406,
   unpack 31 1 2018877637,
   unpack 65 1 6638719524775110531,
   unpack 56 1 63812369036069436,
   unpack 55 1 8614779856148431,
   unpack 51 1 1938316748737731,
   unpack 49 1 125641991819967,
   unpack 46 1 55000972454720,
   unpack 43 1 545804041060,
   unpack 39 1 505532432135,
   unpack 37 1 23898415555,
   unpack 32 1 431475820,
   unpack 34 1 2389044085,
   unpack 31 1 1666503990,
   unpack 32 1 983882721,
   unpack 29 1 407782762,
   unpack 29 1 5333160,
   unpack 64 1 3017629580882339683,
   unpack 55 1 30776117279889624,
   unpack 54 1 2265874403859145,
   unpack 51 1 2057821014213620,
   unpack 48 1 27983575158849,
   unpack 46 1 54134107161350,
   unpack 42 1 133420095142,
   unpack 39 1 514614545109,
   unpack 35 1 27409990928,
   unpack 35 1 26783402697,
   unpack 31 1 281195917,
   unpack 32 1 4040252961,
   unpack 30 1 236108325,
   unpack 30 1 916040254,
   unpack 27 1 1379049,
   unpack 28 1 210671102,
   unpack 64 1 4407995598902807243,
   unpack 55 1 35077217049040140,
   unpack 54 1 3680391373367144,
   unpack 51 1 1702676141365583,
   unpack 48 1 53846271796101,
   unpack 45 1 28814596822936,
   unpack 42 1 251986160120,
   unpack 37 1 115638691126,
   unpack 36 1 11225960555,
   unpack 32 1 777517122,
   unpack 33 1 727067421,
   unpack 30 1 980200402,
   unpack 31 1 447514479,
   unpack 27 1 125304518,
   unpack 29 1 129317061,
   unpack 21 1 2058768,
   unpack 26 1 7287736,
   unpack 62 1 613858811792000670,
   unpack 56 1 60386698994693979,
   unpack 53 1 1705482854537557,
   unpack 50 1 926336120743004,
   unpack 47 1 35059696208488,
   unpack 44 1 14451755640219,
   unpack 41 1 501414456436,
   unpack 37 1 127915249155,
   unpack 30 1 99539203,
   unpack 33 1 8465927575,
   unpack 32 1 991199249,
   unpack 32 1 3247900827,
   unpack 29 1 62790256,
   unpack 29 1 473878708,
   unpack 27 1 13594992,
   unpack 27 1 109683018,
   unpack 23 1 1986928,
   unpack 25 1 25416546,
   unpack 62 1 1146027593304786069,
   unpack 56 1 58308404136794602,
   unpack 52 1 140876641200314,
   unpack 50 1 880338093556712,
   unpack 47 1 32865569751956,
   unpack 44 1 13357718835723,
   unpack 40 1 3592804359,
   unpack 34 1 15605928381,
   unpack 35 1 8300740394,
   unpack 30 1 857186529,
   unpack 32 1 218645414,
   unpack 30 1 887279210,
   unpack 30 1 196640129,
   unpack 28 1 201879599,
   unpack 28 1 50997747,
   unpack 26 1 51500915,
   unpack 26 1 14749241,
   unpack 23 1 1951288,
   unpack 24 1 2134830,
   unpack 61 1 366806694827654780,
   unpack 55 1 35265942363962503,
   unpack 52 1 617007952263276,
   unpack 49 1 508098205938212,
   unpack 46 1 9309747675507,
   unpack 43 1 8069756074021,
   unpack 39 1 90748909893,
   unpack 32 1 910439094,
   unpack 32 1 3432344048,
   unpack 33 1 6802504855,
   unpack 31 1 150246143,
   unpack 31 1 1722448352,
   unpack 28 1 11491216,
   unpack 28 1 211607012,
   unpack 25 1 2805012,
   unpack 25 1 33457298,
   unpack 24 1 13704113,
   unpack 25 1 26685451,
   unpack 23 1 1433437,
   unpack 23 1 6815796,
   unpack 61 1 241266171432294779,
   unpack 55 1 31621260764049181,
   unpack 51 1 178334808245649,
   unpack 47 1 119160982215467,
   unpack 44 1 1662060673728,
   unpack 41 1 1860232981197,
   unpack 38 1 50438251471,
   unpack 33 1 7083580992,
   unpack 34 1 2905834890,
   unpack 32 1 3812005921,
   unpack 32 1 532377704,
   unpack 31 1 1650258100,
   unpack 29 1 25570245,
   unpack 27 1 109107996,
   unpack 26 1 15957202,
   unpack 23 1 8121933,
   unpack 22 1 3816957,
   unpack 22 1 14987,
   unpack 25 1 7949523,
   unpack 24 1 13706510,
   unpack 23 1 7064765,
   unpack 61 1 446032001559401038,
   unpack 55 1 33867850143120793,
   unpack 51 1 411572609843729,
   unpack 46 1 60311136184236,
   unpack 44 1 3095472356174,
   unpack 41 1 1849999220607,
   unpack 37 1 14778082435,
   unpack 35 1 32174516187,
   unpack 33 1 467472826,
   unpack 32 1 3927412594,
   unpack 32 1 608569757,
   unpack 31 1 1884719836,
   unpack 30 1 254377109,
   unpack 28 1 267454257,
   unpack 27 1 23077433,
   unpack 25 1 32624358,
   unpack 25 1 25542772,
   unpack 25 1 25830880,
   unpack 23 1 3604,
   unpack 23 1 6367328,
   unpack 26 1 13613737,
   unpack 26 1 52504924,
   unpack 61 1 140105012638518692,
   unpack 56 1 60924863966391462,
   unpack 51 1 148290747665730,
   unpack 47 1 117308447553167,
   unpack 44 1 454617666091,
   unpack 41 1 1846685512573,
   unpack 37 1 30642119414,
   unpack 36 1 67456486727,
   unpack 29 1 57716734,
   unpack 31 1 1828559164,
   unpack 32 1 1052008883,
   unpack 30 1 954050445,
   unpack 29 1 40467093,
   unpack 28 1 256401066,
   unpack 27 1 10144264,
   unpack 27 1 110834385,
   unpack 25 1 2063959,
   unpack 26 1 59043491,
   unpack 24 1 1393001,
   unpack 25 1 32856668,
   unpack 25 1 7631502,
   unpack 25 1 28147716,
   unpack 28 1 47103087,
   unpack 62 1 458724544864850783,
   unpack 57 1 117456525918327443,
   unpack 52 1 691222974138580,
   unpack 47 1 135341352826623,
   unpack 46 1 14686392190677,
   unpack 42 1 4089940243137,
   unpack 40 1 213463388271,
   unpack 38 1 217884558515,
   unpack 33 1 7804001089,
   unpack 26 1 58276960,
   unpack 31 1 300123144,
   unpack 30 1 993112333,
   unpack 30 1 257492596,
   unpack 30 1 826429756,
   unpack 29 1 54739214,
   unpack 28 1 232045709,
   unpack 27 1 26390285,
   unpack 28 1 219489698,
   unpack 26 1 16026536,
   unpack 26 1 3350231,
   unpack 26 1 57522895,
   unpack 27 1 16230736,
   unpack 29 1 432393329,
   unpack 26 1 7208314,
   unpack 63 1 1698335627405935511,
   unpack 58 1 235884687068846645,
   unpack 53 1 292351652427531,
   unpack 49 1 526899812773547,
   unpack 46 1 424998419365,
   unpack 44 1 14315352771496,
   unpack 41 1 143727273574,
   unpack 39 1 461508293631,
   unpack 34 1 1483493053,
   unpack 32 1 3619915839,
   unpack 29 1 455844374,
   unpack 31 1 1800593765,
   unpack 31 1 341303049,
   unpack 32 1 3263998317,
   unpack 31 1 167406328,
   unpack 31 1 1755268737,
   unpack 31 1 486409900,
   unpack 31 1 1801834421,
   unpack 31 1 430600886,
   unpack 30 1 1050069628,
   unpack 31 1 506602864,
   unpack 30 1 1022658667,
   unpack 31 1 471960369,
   unpack 29 1 506972609,
   unpack 30 1 237322566,
   unpack 64 1 1863174931123805348,
   unpack 60 1 866871509535513679,
   unpack 55 1 2392466771425615,
   unpack 51 1 2156001167231470,
   unpack 49 1 125695202770525,
   unpack 45 1 33555423640784,
   unpack 43 1 1963977006072,
   unpack 40 1 877088878070,
   unpack 36 1 16992457816,
   unpack 34 1 15478961466,
   unpack 32 1 946443772,
   unpack 32 1 214436223,
   unpack 32 1 3533049734,
   unpack 31 1 2093554378,
   unpack 31 1 179937194,
   unpack 29 1 88594637,
   unpack 29 1 451946949,
   unpack 29 1 487059237,
   unpack 30 1 129408422,
   unpack 24 1 3822214,
   unpack 30 1 861482393,
   unpack 30 1 860472648,
   unpack 30 1 228843960,
   unpack 29 1 502414658,
   unpack 32 1 359618998,
   unpack 33 1 2062897872,
   unpack 67 1 27458710635289177952,
   unpack 62 1 3635230040182828990,
   unpack 57 1 10272699605867430,
   unpack 53 1 7969820916143511,
   unpack 50 1 203902800475440,
   unpack 47 1 131456115590070,
   unpack 44 1 3463122962777,
   unpack 40 1 863294341559,
   unpack 37 1 3037255476,
   unpack 36 1 63014179650,
   unpack 35 1 461948472,
   unpack 34 1 1923269756,
   unpack 34 1 12906512196,
   unpack 33 1 8491340187,
   unpack 33 1 194975020,
   unpack 31 1 1682982666,
   unpack 31 1 5551011,
   unpack 31 1 1904430382,
   unpack 33 1 565091483,
   unpack 32 1 4203207891,
   unpack 33 1 6789683241,
   unpack 33 1 7819708275,
   unpack 33 1 207643577,
   unpack 34 1 13315889188,
   unpack 33 1 6744539239,
   unpack 36 1 13023284928,
   unpack 39 1 454095835461,
   unpack 70 1 292912148575425746380,
   unpack 64 1 15309790329494807783,
   unpack 59 1 30918741180536575,
   unpack 55 1 27025142958683195,
   unpack 52 1 811936567567915,
   unpack 49 1 434346159843780,
   unpack 46 1 5592012827542,
   unpack 42 1 3771768141693,
   unpack 39 1 114646804335,
   unpack 37 1 105448744978,
   unpack 36 1 8218183010,
   unpack 34 1 14008561779,
   unpack 35 1 3859222816,
   unpack 36 1 62483965491,
   unpack 35 1 293492069,
   unpack 35 1 29434934490,
   unpack 36 1 7192779985,
   unpack 35 1 29692663005,
   unpack 36 1 16354490401,
   unpack 36 1 54083645312,
   unpack 36 1 9697009517,
   unpack 35 1 32288389884,
   unpack 32 1 531198835,
   unpack 36 1 64405222582,
   unpack 32 1 1041117514,
   unpack 39 1 472569210960,
   unpack 41 1 49899848394,
   unpack 43 1 2180147830019,
   unpack 72 1 797023137244905555422,
   unpack 66 1 62128867001843634148,
   unpack 62 1 1076555962683616531,
   unpack 57 1 138386307135065246,
   unpack 54 1 3166674921718266,
   unpack 52 1 3544067569369373,
   unpack 49 1 81837526141620,
   unpack 46 1 61060730931234,
   unpack 43 1 830909037725,
   unpack 42 1 4115315195653,
   unpack 42 1 108505760807,
   unpack 43 1 6637127132339,
   unpack 42 1 715207794151,
   unpack 42 1 3580640044124,
   unpack 42 1 1043011460765,
   unpack 42 1 3393975824962,
   unpack 42 1 819232736762,
   unpack 42 1 3606128728635,
   unpack 41 1 114109184775,
   unpack 42 1 3533719090790,
   unpack 42 1 768603074300,
   unpack 41 1 1706474007842,
   unpack 41 1 443273992240,
   unpack 42 1 3464474310637,
   unpack 43 1 1852371431542,
   unpack 43 1 7546281846515,
   unpack 44 1 14163772473487,
   unpack 45 1 6692970346924,
   unpack 50 1 249193328726734]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 29 38 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 29 38 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 29 38 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 29 38 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 29 38 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 29 38 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 29 38 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 29 38 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 29 38 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 29 38 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 29 38 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 29 38 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 29 38 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 29 38 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 29 38 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 29 38 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 29 38 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 29 38 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 29 38 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 29 38 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 29 38 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 29 38 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 29 38 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 29 38 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 29 38 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 29 38 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 29 38 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 29 38 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 29 38 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 29 38 d t 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 29 38 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29

end FermionOffset.Pt29s38

namespace FermionOffset.Pt29s39

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 108 1 262259276829213363391578010288128

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 102 1 1026845397992802821311272589192,
   unpack 97 1 38940378951169912983527575702,
   unpack 90 1 1236440497254511095688011957,
   unpack 94 1 4202372983544768539843255052,
   unpack 83 1 1501955608434147047638837,
   unpack 83 1 1730733584231166752507160,
   unpack 89 1 110134027847997554133042444,
   unpack 84 1 16674772705231424957480125,
   unpack 78 1 17275873531264797531672,
   unpack 70 1 1031240529218304123712,
   unpack 88 1 67208328517988618942043461,
   unpack 79 1 86547803898354870304748,
   unpack 77 1 22599765432062144694274,
   unpack 72 1 311679823557716110516,
   unpack 69 1 122256303139764298867,
   unpack 82 1 426507502239842773139965,
   unpack 78 1 258929948245452578627162,
   unpack 72 1 51722509546180590044,
   unpack 68 1 40197280858147660235,
   unpack 65 1 3864804741045801083,
   unpack 63 1 7151844520673506269,
   unpack 82 1 1203944873103136806873724,
   unpack 72 1 471283665524555515302,
   unpack 69 1 39553919245892632620,
   unpack 65 1 2386079017819015074,
   unpack 63 1 1095645566585954974,
   unpack 58 1 21307689239264785,
   unpack 58 1 58518900764196921,
   unpack 78 1 15892381968976991879178,
   unpack 72 1 3613887466898367388446,
   unpack 67 1 120259874407988546507,
   unpack 64 1 15278057373583950503,
   unpack 61 1 1917770112934957451,
   unpack 59 1 456186927608166347,
   unpack 55 1 30944892041239345,
   unpack 53 1 8488005809972221,
   unpack 76 1 16948019564251103662604,
   unpack 69 1 472650752760801887697,
   unpack 65 1 249674467001126328,
   unpack 62 1 923756068214976430,
   unpack 58 1 58347686800667656,
   unpack 55 1 28746397748254380,
   unpack 49 1 450111205608735,
   unpack 50 1 973324081434057,
   unpack 46 1 4831606063661,
   unpack 74 1 3402832319365657601201,
   unpack 68 1 254414458289742886932,
   unpack 61 1 1943407990631185961,
   unpack 58 1 237273336840945126,
   unpack 55 1 29503693249348851,
   unpack 54 1 15580062832615233,
   unpack 50 1 1004594626395728,
   unpack 49 1 454451872073117,
   unpack 44 1 15218339591923,
   unpack 44 1 13305474999213,
   unpack 73 1 2338692228031623232026,
   unpack 67 1 132302614446185401019,
   unpack 61 1 170935550585795014,
   unpack 59 1 139548567987138328,
   unpack 55 1 1433673051312498,
   unpack 51 1 2067825186131167,
   unpack 48 1 56323242646363,
   unpack 47 1 117824643692831,
   unpack 39 1 44643226488,
   unpack 41 1 1948203184462,
   unpack 40 1 255502315348,
   unpack 71 1 260843152804339747460,
   unpack 66 1 61581815710104578072,
   unpack 60 1 871432435934806792,
   unpack 53 1 7201015052171196,
   unpack 54 1 3999664382530822,
   unpack 51 1 1821634264168991,
   unpack 47 1 26896075643191,
   unpack 46 1 64244248786347,
   unpack 42 1 4287146763988,
   unpack 41 1 2163863874421,
   unpack 38 1 230172854294,
   unpack 38 1 232276388096,
   unpack 70 1 113880565942163509808,
   unpack 64 1 14080756955606844284,
   unpack 57 1 14812883042929027,
   unpack 55 1 30137144703196819,
   unpack 53 1 649184462802291,
   unpack 48 1 244651557684923,
   unpack 48 1 45429601029140,
   unpack 43 1 6906407209657,
   unpack 42 1 58873970454,
   unpack 38 1 47248564588,
   unpack 38 1 3308801991,
   unpack 35 1 7264089718,
   unpack 36 1 8403603038,
   unpack 68 1 40927348534069714465,
   unpack 61 1 2138992468950998850,
   unpack 58 1 50849116572307263,
   unpack 55 1 29922584637596901,
   unpack 52 1 533848162167799,
   unpack 49 1 511680454012737,
   unpack 47 1 27243080193347,
   unpack 44 1 14911906594425,
   unpack 40 1 224948911521,
   unpack 39 1 469822920544,
   unpack 35 1 3720786676,
   unpack 36 1 56967123176,
   unpack 34 1 2811028504,
   unpack 34 1 14791123041,
   unpack 68 1 34371335840408573406,
   unpack 57 1 124254311221906787,
   unpack 58 1 46016574146326430,
   unpack 54 1 16660753385147654,
   unpack 52 1 996273916182038,
   unpack 49 1 437924673987042,
   unpack 47 1 34120536526639,
   unpack 42 1 3686594145142,
   unpack 41 1 358912200708,
   unpack 35 1 8344179428,
   unpack 37 1 17535849989,
   unpack 33 1 8485424324,
   unpack 35 1 7060723201,
   unpack 31 1 1766867830,
   unpack 32 1 224569686,
   unpack 67 1 30117336570496836640,
   unpack 59 1 507027206604622182,
   unpack 57 1 11716008527040601,
   unpack 54 1 15640358783469128,
   unpack 51 1 314508864351025,
   unpack 48 1 278909086505174,
   unpack 46 1 16590188494897,
   unpack 42 1 4115616658870,
   unpack 39 1 128088465105,
   unpack 38 1 226548093930,
   unpack 34 1 1816238804,
   unpack 35 1 30973010534,
   unpack 33 1 1370540926,
   unpack 33 1 6474094078,
   unpack 30 1 185475537,
   unpack 29 1 511883788,
   unpack 67 1 32596216238712860602,
   unpack 59 1 543835085585486711,
   unpack 57 1 29252134926270945,
   unpack 54 1 13676746054278711,
   unpack 51 1 492688665534540,
   unpack 48 1 221159611601127,
   unpack 45 1 2894147808284,
   unpack 40 1 877734539468,
   unpack 40 1 189552174267,
   unpack 35 1 4630323017,
   unpack 36 1 7269246263,
   unpack 32 1 4115462102,
   unpack 34 1 3970995333,
   unpack 27 1 117370533,
   unpack 31 1 463671802,
   unpack 28 1 25931453,
   unpack 28 1 43743975,
   unpack 65 1 5768454228917817098,
   unpack 60 1 872974691208954439,
   unpack 56 1 11055737547192570,
   unpack 53 1 8143646145521723,
   unpack 50 1 158837999775512,
   unpack 47 1 134796598981328,
   unpack 44 1 1690224677091,
   unpack 41 1 1827684063301,
   unpack 38 1 43162364497,
   unpack 36 1 68074380299,
   unpack 34 1 2730758323,
   unpack 34 1 16325533976,
   unpack 32 1 696152782,
   unpack 32 1 3221483823,
   unpack 27 1 113228296,
   unpack 28 1 237688632,
   unpack 25 1 27948383,
   unpack 26 1 62101333,
   unpack 65 1 9028309855939850017,
   unpack 59 1 545428593869996444,
   unpack 55 1 237666183426420,
   unpack 53 1 6954685803814118,
   unpack 50 1 270313602832708,
   unpack 47 1 112796415022660,
   unpack 44 1 4086367414715,
   unpack 39 1 546530292036,
   unpack 38 1 2605415562,
   unpack 32 1 492902135,
   unpack 35 1 3098530646,
   unpack 32 1 4125428731,
   unpack 33 1 1805510725,
   unpack 28 1 238104543,
   unpack 29 1 79746595,
   unpack 27 1 105099835,
   unpack 27 1 6327014,
   unpack 27 1 20714609,
   unpack 27 1 16978246,
   unpack 64 1 2227170455727671117,
   unpack 59 1 469354157227694596,
   unpack 55 1 4156243203711843,
   unpack 52 1 3751843453742816,
   unpack 49 1 89751636396132,
   unpack 46 1 60363701890626,
   unpack 42 1 197488953757,
   unpack 39 1 513577687851,
   unpack 37 1 5733451630,
   unpack 36 1 53337053797,
   unpack 34 1 2919824046,
   unpack 33 1 8427980180,
   unpack 32 1 958759492,
   unpack 30 1 891925026,
   unpack 28 1 224810476,
   unpack 28 1 243614426,
   unpack 25 1 29034789,
   unpack 28 1 209742769,
   unpack 26 1 52450351,
   unpack 27 1 117513351,
   unpack 64 1 1416430324379709191,
   unpack 58 1 269816938838264712,
   unpack 55 1 7084505650686058,
   unpack 51 1 1771510458077184,
   unpack 48 1 35170694852054,
   unpack 45 1 29008190057283,
   unpack 41 1 465080586801,
   unpack 38 1 221918336594,
   unpack 38 1 63022686680,
   unpack 35 1 32858764347,
   unpack 35 1 4939105146,
   unpack 34 1 13001386480,
   unpack 32 1 244037706,
   unpack 29 1 524952369,
   unpack 24 1 15009430,
   unpack 24 1 13485058,
   unpack 25 1 30191351,
   unpack 25 1 30379009,
   unpack 27 1 6335943,
   unpack 27 1 109666172,
   unpack 23 1 7976419,
   unpack 64 1 1870357693251216433,
   unpack 58 1 273118798604762400,
   unpack 54 1 784951624303550,
   unpack 49 1 550583317499945,
   unpack 47 1 22602112941525,
   unpack 44 1 15001597137511,
   unpack 40 1 58358395884,
   unpack 38 1 231205606978,
   unpack 37 1 27044453620,
   unpack 35 1 26831172064,
   unpack 34 1 1859531432,
   unpack 34 1 13212275927,
   unpack 32 1 556320817,
   unpack 31 1 1931439922,
   unpack 30 1 203792268,
   unpack 30 1 930180321,
   unpack 30 1 260573518,
   unpack 30 1 907934274,
   unpack 30 1 204336313,
   unpack 30 1 910095743,
   unpack 30 1 183927822,
   unpack 30 1 811845696,
   unpack 65 1 7923906336813797297,
   unpack 59 1 483458434065653394,
   unpack 54 1 283216503722242,
   unpack 49 1 448858724225415,
   unpack 47 1 11741375510235,
   unpack 44 1 13371248849373,
   unpack 41 1 515011887167,
   unpack 39 1 446129585662,
   unpack 36 1 15250041415,
   unpack 32 1 3848363813,
   unpack 33 1 968798608,
   unpack 32 1 3919526723,
   unpack 32 1 889065295,
   unpack 31 1 2076520614,
   unpack 30 1 16383874,
   unpack 30 1 970755287,
   unpack 30 1 134970820,
   unpack 30 1 1000639021,
   unpack 30 1 219884022,
   unpack 30 1 925551315,
   unpack 30 1 158454589,
   unpack 30 1 827710377,
   unpack 30 1 11341989,
   unpack 65 1 3783892554391316152,
   unpack 60 1 951918063776247205,
   unpack 55 1 5854704242823709,
   unpack 50 1 1070019103398775,
   unpack 48 1 52647376105688,
   unpack 44 1 15482099971967,
   unpack 42 1 717468636107,
   unpack 40 1 879137105065,
   unpack 37 1 24243793128,
   unpack 33 1 1001833594,
   unpack 32 1 1030037350,
   unpack 32 1 4013165712,
   unpack 32 1 983065608,
   unpack 32 1 3720764346,
   unpack 31 1 179639689,
   unpack 30 1 1062353358,
   unpack 30 1 187601894,
   unpack 31 1 1653535946,
   unpack 30 1 256308664,
   unpack 29 1 477017115,
   unpack 29 1 54683392,
   unpack 30 1 814580331,
   unpack 24 1 15616408,
   unpack 31 1 1655238876,
   unpack 66 1 9418480992363814028,
   unpack 61 1 1977311469991427995,
   unpack 56 1 6221641914971178,
   unpack 52 1 4108275402562690,
   unpack 49 1 95482438376144,
   unpack 45 1 29918837841843,
   unpack 44 1 4155304056574,
   unpack 41 1 1899484758255,
   unpack 37 1 20065026019,
   unpack 34 1 16281465204,
   unpack 35 1 7941329142,
   unpack 34 1 14547864837,
   unpack 34 1 3410316862,
   unpack 34 1 16825900125,
   unpack 34 1 2107941761,
   unpack 34 1 13660090998,
   unpack 34 1 3813960132,
   unpack 34 1 13266751074,
   unpack 33 1 171992719,
   unpack 33 1 7994007339,
   unpack 33 1 1495640950,
   unpack 33 1 7232028259,
   unpack 33 1 1341164201,
   unpack 32 1 3409248753,
   unpack 30 1 48254448,
   unpack 68 1 59765756922589727875,
   unpack 63 1 7258376619429191050,
   unpack 58 1 45319484088286003,
   unpack 54 1 15232749774661352,
   unpack 50 1 48867823864343,
   unpack 46 1 63622939860942,
   unpack 46 1 17529437144845,
   unpack 42 1 4370878407261,
   unpack 38 1 60461200008,
   unpack 37 1 114925263704,
   unpack 36 1 16725756883,
   unpack 35 1 2746400788,
   unpack 35 1 28312957496,
   unpack 34 1 16955280096,
   unpack 33 1 799398082,
   unpack 31 1 385328103,
   unpack 32 1 3688697377,
   unpack 32 1 3433869988,
   unpack 31 1 183033991,
   unpack 30 1 963965307,
   unpack 32 1 3229175222,
   unpack 33 1 2067335466,
   unpack 33 1 1309167246,
   unpack 34 1 13658753203,
   unpack 31 1 1972442245,
   unpack 35 1 8256734049,
   unpack 70 1 144796782018968638652,
   unpack 65 1 29534597943254762726,
   unpack 60 1 264618833720906687,
   unpack 55 1 33001988113525857,
   unpack 51 1 224710049266508,
   unpack 49 1 442025288084242,
   unpack 47 1 19480531587147,
   unpack 43 1 7678238504128,
   unpack 39 1 83258163174,
   unpack 38 1 233107976521,
   unpack 38 1 66940765536,
   unpack 34 1 14409539058,
   unpack 35 1 4730784820,
   unpack 37 1 123328971575,
   unpack 37 1 31294841829,
   unpack 36 1 65819145185,
   unpack 36 1 2232891859,
   unpack 37 1 107644105597,
   unpack 37 1 33153805377,
   unpack 36 1 67480136631,
   unpack 36 1 425452601,
   unpack 36 1 65793352152,
   unpack 37 1 28801562298,
   unpack 37 1 110801786885,
   unpack 37 1 30756954830,
   unpack 30 1 187590433,
   unpack 41 1 1933874450495,
   unpack 72 1 169378650434315551004,
   unpack 67 1 120690649251469041143,
   unpack 62 1 1142523778322698186,
   unpack 56 1 70460716255611120,
   unpack 53 1 1964142582656608,
   unpack 51 1 1990963254154365,
   unpack 49 1 103061220689534,
   unpack 45 1 30597809472238,
   unpack 42 1 1061417263800,
   unpack 37 1 116954960327,
   unpack 34 1 3715551134,
   unpack 38 1 250804080393,
   unpack 38 1 15612065082,
   unpack 39 1 422999985037,
   unpack 38 1 43081865015,
   unpack 38 1 230160846750,
   unpack 38 1 21507394478,
   unpack 38 1 258998926173,
   unpack 38 1 31071052745,
   unpack 38 1 229848422915,
   unpack 38 1 22428757666,
   unpack 39 1 422880814203,
   unpack 38 1 45520237240,
   unpack 38 1 225939893511,
   unpack 35 1 7860943901,
   unpack 39 1 447373594953,
   unpack 42 1 405525581568,
   unpack 44 1 13583125361076,
   unpack 74 1 109630852595749251495,
   unpack 69 1 478743667634199800988,
   unpack 64 1 2950264290875599021,
   unpack 60 1 921780826972146683,
   unpack 56 1 4960735009819795,
   unpack 53 1 8752117560080996,
   unpack 52 1 850795583508218,
   unpack 49 1 538734250744904,
   unpack 47 1 12428562714651,
   unpack 46 1 58583616940336,
   unpack 45 1 4987618254071,
   unpack 45 1 27928500704178,
   unpack 44 1 407441288324,
   unpack 44 1 16282316931617,
   unpack 44 1 1498512730514,
   unpack 44 1 16031772331700,
   unpack 44 1 1480875560760,
   unpack 44 1 16065390637591,
   unpack 44 1 1475808329895,
   unpack 44 1 16216591018660,
   unpack 44 1 1890755695057,
   unpack 44 1 14141880922987,
   unpack 43 1 161678162114,
   unpack 44 1 14554209731290,
   unpack 45 1 5848161987818,
   unpack 46 1 63700161308282,
   unpack 47 1 23543020982688,
   unpack 43 1 1813523205459,
   unpack 48 1 39538386279358]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 29 39 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 29 39 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 29 39 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 29 39 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 29 39 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 29 39 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 29 39 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 29 39 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 29 39 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 29 39 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 29 39 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 29 39 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 29 39 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 29 39 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 29 39 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 29 39 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 29 39 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 29 39 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 29 39 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 29 39 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 29 39 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 29 39 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 29 39 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 29 39 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 29 39 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 29 39 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 29 39 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 29 39 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 29 39 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 29 39 d t 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 29 39 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29

end FermionOffset.Pt29s39

namespace FermionOffset.Pt29s40

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 104 1 20141204801825835211973625643008

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 99 1 153459494650257776220957760331,
   unpack 93 1 879755904470057567956469078,
   unpack 87 1 141727748288596770306368525,
   unpack 90 1 82440339227275791733476358,
   unpack 82 1 1138819356157624530751073,
   unpack 79 1 12956575371276481023384,
   unpack 85 1 6174610057381088410163327,
   unpack 81 1 1818407540092523032735787,
   unpack 76 1 17905469648756698011395,
   unpack 68 1 230183229297666319663,
   unpack 84 1 1741339848834449635062831,
   unpack 69 1 483734602279957086830,
   unpack 73 1 305937568790434809862,
   unpack 68 1 2781055139004224517,
   unpack 65 1 6958318656644983539,
   unpack 79 1 90499400674004373335944,
   unpack 75 1 28815438184962487577391,
   unpack 69 1 76852283645462459755,
   unpack 64 1 227671568859867354,
   unpack 60 1 60161672008299305,
   unpack 60 1 910137727348808471,
   unpack 78 1 51196694524516508384718,
   unpack 71 1 1874206544550044875245,
   unpack 66 1 10478663508141730577,
   unpack 62 1 1012369220928294366,
   unpack 59 1 4961134343674935,
   unpack 55 1 34634078964314010,
   unpack 55 1 8585066946391607,
   unpack 75 1 1450962829200122897901,
   unpack 69 1 487658392745734370736,
   unpack 64 1 14585942530094174412,
   unpack 61 1 1927443323000803503,
   unpack 58 1 240193251743976307,
   unpack 56 1 58007066771334622,
   unpack 52 1 3982656692124668,
   unpack 50 1 1002532103933241,
   unpack 73 1 2197712387109465820002,
   unpack 66 1 57446262880588436637,
   unpack 62 1 210824505422273212,
   unpack 59 1 132784086202724661,
   unpack 55 1 8305043542195556,
   unpack 51 1 2207479726189652,
   unpack 47 1 113672335006200,
   unpack 47 1 106077590470828,
   unpack 41 1 46246843682,
   unpack 71 1 457137971298260412374,
   unpack 65 1 31294399782349095294,
   unpack 59 1 464559967125543284,
   unpack 55 1 28785354208739043,
   unpack 52 1 3538062266197746,
   unpack 51 1 1769220655400611,
   unpack 47 1 132540849730549,
   unpack 45 1 34549710257526,
   unpack 42 1 3725722157723,
   unpack 40 1 1036221004140,
   unpack 70 1 264017075592435392981,
   unpack 63 1 8858899458513482839,
   unpack 58 1 45108813666806695,
   unpack 55 1 3307542598809336,
   unpack 52 1 563220042361267,
   unpack 45 1 29012038629109,
   unpack 45 1 7156138080880,
   unpack 43 1 6663114110499,
   unpack 33 1 615341194,
   unpack 38 1 215001170403,
   unpack 37 1 27260760468,
   unpack 68 1 65415581021866915638,
   unpack 62 1 3971272715368321151,
   unpack 55 1 35724186042594542,
   unpack 51 1 1843037582289599,
   unpack 50 1 280659402656050,
   unpack 47 1 112856194987070,
   unpack 43 1 932703292772,
   unpack 42 1 4362346624581,
   unpack 39 1 418448280609,
   unpack 38 1 248177369202,
   unpack 34 1 15418209378,
   unpack 35 1 29042446430,
   unpack 67 1 32994236180574677571,
   unpack 59 1 564378184601759641,
   unpack 54 1 3296837951234774,
   unpack 51 1 2108016443521455,
   unpack 49 1 38630006216522,
   unpack 44 1 14233871472036,
   unpack 44 1 459497723104,
   unpack 39 1 522401616088,
   unpack 39 1 33881388570,
   unpack 32 1 778189806,
   unpack 35 1 534190390,
   unpack 31 1 283982503,
   unpack 33 1 1095083818,
   unpack 65 1 6785596987865495907,
   unpack 57 1 142128256559464645,
   unpack 54 1 2773444178598502,
   unpack 51 1 2233231707250739,
   unpack 48 1 52230608016433,
   unpack 46 1 55786827331631,
   unpack 43 1 1251842207015,
   unpack 41 1 1743191526201,
   unpack 37 1 23239033236,
   unpack 36 1 62953118519,
   unpack 31 1 218910430,
   unpack 33 1 7100825933,
   unpack 31 1 529606315,
   unpack 30 1 1064471113,
   unpack 65 1 8299480946511204939,
   unpack 56 1 56707716706299323,
   unpack 54 1 381161035410093,
   unpack 50 1 1114172755384701,
   unpack 48 1 52102836410372,
   unpack 45 1 29722782390179,
   unpack 43 1 1423310574057,
   unpack 39 1 433506512128,
   unpack 38 1 41219038139,
   unpack 31 1 1941632514,
   unpack 34 1 2906117931,
   unpack 30 1 1061659137,
   unpack 31 1 233379034,
   unpack 28 1 217542033,
   unpack 28 1 10160326,
   unpack 63 1 836621417808689606,
   unpack 56 1 62759924221854062,
   unpack 54 1 3687820384286844,
   unpack 50 1 1070120631664619,
   unpack 47 1 10806950233544,
   unpack 45 1 28938835727153,
   unpack 42 1 624246633872,
   unpack 39 1 493521804463,
   unpack 36 1 5007754971,
   unpack 35 1 27380362181,
   unpack 31 1 112248852,
   unpack 32 1 3343251252,
   unpack 29 1 3209360,
   unpack 28 1 263402485,
   unpack 26 1 13495002,
   unpack 26 1 50643059,
   unpack 63 1 1304712755045585561,
   unpack 56 1 63597443628402403,
   unpack 53 1 292572974766334,
   unpack 50 1 850207348973597,
   unpack 47 1 17893260100135,
   unpack 44 1 16089471993222,
   unpack 42 1 1024835050218,
   unpack 38 1 240218783189,
   unpack 37 1 32369663609,
   unpack 31 1 2070605234,
   unpack 32 1 3596743,
   unpack 30 1 858425217,
   unpack 30 1 252972067,
   unpack 26 1 52547279,
   unpack 26 1 11198366,
   unpack 23 1 985945,
   unpack 24 1 424593,
   unpack 61 1 129568481785705781,
   unpack 56 1 68127008779787748,
   unpack 53 1 2064174078381136,
   unpack 49 1 517408424214967,
   unpack 47 1 34607727431462,
   unpack 44 1 14567288234694,
   unpack 41 1 491329403329,
   unpack 38 1 251167285659,
   unpack 35 1 1401996740,
   unpack 33 1 7616847246,
   unpack 31 1 313392364,
   unpack 30 1 958551144,
   unpack 28 1 30833300,
   unpack 27 1 100954968,
   unpack 24 1 14687341,
   unpack 26 1 50770293,
   unpack 24 1 13180586,
   unpack 24 1 15427941,
   unpack 61 1 358163966359475345,
   unpack 56 1 63567234235884385,
   unpack 52 1 600277977284726,
   unpack 49 1 433471690680792,
   unpack 46 1 8077519216138,
   unpack 43 1 8097287114621,
   unpack 40 1 140113692693,
   unpack 38 1 209714264584,
   unpack 35 1 3700820639,
   unpack 32 1 3508466903,
   unpack 31 1 211327528,
   unpack 29 1 439644612,
   unpack 28 1 11372074,
   unpack 25 1 7011574,
   unpack 24 1 312985,
   unpack 25 1 25314932,
   unpack 25 1 6838318,
   unpack 23 1 7573827,
   unpack 24 1 2997736,
   unpack 60 1 66145569255681538,
   unpack 56 1 54812943820586948,
   unpack 52 1 1025380421110281,
   unpack 48 1 242923088975874,
   unpack 45 1 677955856448,
   unpack 43 1 6795690691460,
   unpack 39 1 49162346687,
   unpack 37 1 117548483027,
   unpack 35 1 7643293757,
   unpack 32 1 3841927919,
   unpack 31 1 511568859,
   unpack 30 1 828700632,
   unpack 27 1 11157791,
   unpack 26 1 56690959,
   unpack 24 1 14586898,
   unpack 25 1 33131216,
   unpack 22 1 3888745,
   unpack 25 1 25601227,
   unpack 23 1 1957575,
   unpack 23 1 6658205,
   unpack 60 1 33031767898182031,
   unpack 55 1 31416573926975489,
   unpack 51 1 230974208906016,
   unpack 47 1 133623692534258,
   unpack 45 1 6994942192731,
   unpack 42 1 3431599445849,
   unpack 39 1 130234351102,
   unpack 36 1 63859695424,
   unpack 34 1 1467239525,
   unpack 32 1 3849587681,
   unpack 31 1 355187757,
   unpack 30 1 837476488,
   unpack 29 1 134002060,
   unpack 26 1 61969195,
   unpack 26 1 16693967,
   unpack 25 1 27392679,
   unpack 25 1 5106890,
   unpack 25 1 27894363,
   unpack 25 1 3193754,
   unpack 25 1 27847881,
   unpack 24 1 2450423,
   unpack 60 1 5964424311837601,
   unpack 55 1 33750667305797995,
   unpack 51 1 421239193066489,
   unpack 47 1 116798691091870,
   unpack 44 1 2221678267006,
   unpack 41 1 1870313616034,
   unpack 38 1 59567917505,
   unpack 36 1 52962458838,
   unpack 33 1 1133671377,
   unpack 31 1 2037999575,
   unpack 30 1 177698130,
   unpack 30 1 831060982,
   unpack 28 1 1470449,
   unpack 28 1 216134495,
   unpack 26 1 3764611,
   unpack 27 1 103008819,
   unpack 26 1 7943266,
   unpack 26 1 62396483,
   unpack 26 1 10746773,
   unpack 26 1 58856534,
   unpack 26 1 15203030,
   unpack 25 1 29155009,
   unpack 61 1 466007743443418996,
   unpack 56 1 58144377561572149,
   unpack 51 1 318540450234003,
   unpack 47 1 124587409393741,
   unpack 44 1 2277167141166,
   unpack 41 1 1803649145118,
   unpack 38 1 45175253277,
   unpack 36 1 51813322373,
   unpack 32 1 286407508,
   unpack 29 1 464142718,
   unpack 29 1 105231288,
   unpack 28 1 232819763,
   unpack 28 1 33680380,
   unpack 27 1 124920477,
   unpack 26 1 13562933,
   unpack 25 1 31469568,
   unpack 25 1 8142824,
   unpack 25 1 27338639,
   unpack 24 1 3319385,
   unpack 22 1 3856748,
   unpack 24 1 1255133,
   unpack 23 1 6630748,
   unpack 25 1 4410789,
   unpack 61 1 238431839709671549,
   unpack 57 1 110470645638337954,
   unpack 52 1 729477251665900,
   unpack 48 1 230042424779377,
   unpack 45 1 7976414505377,
   unpack 41 1 1979361620032,
   unpack 39 1 127510599829,
   unpack 36 1 64879186924,
   unpack 33 1 154937048,
   unpack 30 1 855853372,
   unpack 27 1 10029111,
   unpack 28 1 210439466,
   unpack 29 1 114394294,
   unpack 29 1 434085816,
   unpack 28 1 50849347,
   unpack 27 1 120286404,
   unpack 27 1 20200852,
   unpack 27 1 106290463,
   unpack 26 1 1156828,
   unpack 26 1 54581461,
   unpack 21 1 268182,
   unpack 26 1 55257893,
   unpack 23 1 563290,
   unpack 24 1 15534126,
   unpack 63 1 1954871008988376568,
   unpack 58 1 246092222869675077,
   unpack 53 1 1217217893741637,
   unpack 49 1 478825141564861,
   unpack 45 1 2264456109737,
   unpack 41 1 1716314331933,
   unpack 40 1 180208377359,
   unpack 37 1 125610080638,
   unpack 35 1 4178807378,
   unpack 32 1 3286928104,
   unpack 30 1 147987825,
   unpack 28 1 232207333,
   unpack 30 1 72231401,
   unpack 31 1 1640468955,
   unpack 30 1 165117349,
   unpack 30 1 822029087,
   unpack 29 1 13235775,
   unpack 29 1 499032317,
   unpack 29 1 99646007,
   unpack 28 1 251362029,
   unpack 28 1 40705209,
   unpack 26 1 64516935,
   unpack 26 1 16051662,
   unpack 27 1 27253628,
   unpack 29 1 419990683,
   unpack 65 1 5750622402405178177,
   unpack 60 1 880808390115451763,
   unpack 54 1 3390072149889948,
   unpack 50 1 1092449067440899,
   unpack 44 1 2263011163993,
   unpack 43 1 7361877393333,
   unpack 41 1 456715206725,
   unpack 39 1 455982520636,
   unpack 36 1 15071735382,
   unpack 33 1 7708772815,
   unpack 31 1 407351832,
   unpack 31 1 107646168,
   unpack 30 1 914115453,
   unpack 30 1 980042307,
   unpack 29 1 77412074,
   unpack 25 1 29276586,
   unpack 27 1 114959852,
   unpack 28 1 202716006,
   unpack 27 1 1428078,
   unpack 27 1 102732586,
   unpack 28 1 224188236,
   unpack 26 1 6941372,
   unpack 28 1 29564474,
   unpack 30 1 848903821,
   unpack 29 1 419772053,
   unpack 32 1 842809286,
   unpack 67 1 21390698053035581616,
   unpack 61 1 1966102005035006949,
   unpack 55 1 1477054174019285,
   unpack 51 1 1791094076946944,
   unpack 43 1 7729045869459,
   unpack 45 1 33002128647656,
   unpack 41 1 134572944425,
   unpack 40 1 931885267576,
   unpack 36 1 10055659604,
   unpack 34 1 16693071600,
   unpack 34 1 3360967703,
   unpack 33 1 7990253825,
   unpack 33 1 1995339251,
   unpack 33 1 7761880015,
   unpack 33 1 1082705508,
   unpack 33 1 7553250381,
   unpack 33 1 1018532424,
   unpack 33 1 7424896089,
   unpack 33 1 1064248240,
   unpack 33 1 7431042455,
   unpack 33 1 1031224129,
   unpack 33 1 7478926885,
   unpack 33 1 1472832767,
   unpack 33 1 7332599615,
   unpack 33 1 137975384,
   unpack 33 1 6697240564,
   unpack 34 1 14077615860,
   unpack 69 1 129117640331146331287,
   unpack 62 1 4497710417875006281,
   unpack 57 1 14909923144981691,
   unpack 52 1 3646130350299804,
   unpack 49 1 95531618589142,
   unpack 47 1 113768133371969,
   unpack 44 1 584377237949,
   unpack 42 1 3991183761227,
   unpack 40 1 250503460744,
   unpack 38 1 214992222112,
   unpack 36 1 5856926338,
   unpack 36 1 53794483207,
   unpack 33 1 1957080107,
   unpack 33 1 1284802076,
   unpack 33 1 6898039476,
   unpack 31 1 447326440,
   unpack 32 1 775812738,
   unpack 32 1 3628437532,
   unpack 30 1 155174996,
   unpack 31 1 137271612,
   unpack 32 1 3603604544,
   unpack 30 1 42445575,
   unpack 33 1 1018312410,
   unpack 34 1 15543763172,
   unpack 36 1 14157084665,
   unpack 38 1 206944268154,
   unpack 38 1 65744573765,
   unpack 36 1 65224828313,
   unpack 70 1 36051364379727519233,
   unpack 64 1 15820336690002031928,
   unpack 59 1 27809697063630578,
   unpack 56 1 56070579936708275,
   unpack 53 1 1790650575326687,
   unpack 49 1 554677329353587,
   unpack 48 1 45845945440840,
   unpack 46 1 65201309996036,
   unpack 44 1 1686782958025,
   unpack 42 1 3800727040759,
   unpack 41 1 455315602235,
   unpack 40 1 1019139571400,
   unpack 40 1 137113659901,
   unpack 40 1 972130801726,
   unpack 40 1 134629400576,
   unpack 40 1 958856605437,
   unpack 40 1 126526233635,
   unpack 40 1 975562015784,
   unpack 40 1 116520750196,
   unpack 40 1 980754012563,
   unpack 40 1 144919391147,
   unpack 40 1 909865840614,
   unpack 40 1 197654729861,
   unpack 40 1 1079173162786,
   unpack 41 1 499343293,
   unpack 42 1 4308703191953,
   unpack 43 1 2057548788787,
   unpack 42 1 3576170861095,
   unpack 43 1 8083430512722]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 29 40 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 29 40 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 29 40 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 29 40 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 29 40 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 29 40 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 29 40 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 29 40 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 29 40 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 29 40 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 29 40 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 29 40 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 29 40 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 29 40 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 29 40 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 29 40 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 29 40 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 29 40 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 29 40 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 29 40 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 29 40 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 29 40 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 29 40 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 29 40 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 29 40 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 29 40 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 29 40 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 29 40 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 29 40 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 29 40 d t 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 29 40 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29

end FermionOffset.Pt29s40

namespace FermionOffset.Pt29s41

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 104 1 20141204801825835211973625643008

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 99 1 143444224840229373368032349533,
   unpack 93 1 922532484575413487682062544,
   unpack 87 1 141949536035330428975228096,
   unpack 90 1 121206691065740719705204444,
   unpack 82 1 648482431352496089342766,
   unpack 79 1 13476017396858517059628,
   unpack 85 1 9101859671382640623052176,
   unpack 80 1 1184861938565715138876488,
   unpack 76 1 17095245635513735040973,
   unpack 65 1 32264431972455790800,
   unpack 84 1 2344881196946896434138721,
   unpack 75 1 30833524466151921338188,
   unpack 73 1 718362101851495455447,
   unpack 68 1 41688927652351730386,
   unpack 64 1 1404526563997594514,
   unpack 79 1 9311339095278435755256,
   unpack 75 1 29122255059687810238393,
   unpack 69 1 112167660697575347582,
   unpack 61 1 81723535263771146,
   unpack 59 1 536720187552876248,
   unpack 60 1 989755799134861069,
   unpack 78 1 63833884259982619303337,
   unpack 71 1 2195207701774720428260,
   unpack 66 1 13537826001548114633,
   unpack 61 1 48746218604481669,
   unpack 59 1 68095597097295330,
   unpack 56 1 61300465984275151,
   unpack 54 1 763560249341989,
   unpack 75 1 3258934083342440416531,
   unpack 69 1 489568009257648518290,
   unpack 63 1 8750304898729873976,
   unpack 61 1 1852702238178281095,
   unpack 58 1 216416249217178767,
   unpack 56 1 56337193884044466,
   unpack 52 1 3557229949911380,
   unpack 50 1 906336952339424,
   unpack 73 1 2339965653542471767770,
   unpack 66 1 59138343135559650524,
   unpack 62 1 531760589253893638,
   unpack 58 1 17037037135517619,
   unpack 55 1 6762286072908995,
   unpack 52 1 3550370683196520,
   unpack 46 1 13103455683719,
   unpack 47 1 105788027992440,
   unpack 41 1 1774658872108,
   unpack 71 1 503631919125319667201,
   unpack 65 1 33280290542044221425,
   unpack 58 1 264080659306349170,
   unpack 52 1 3695179098191523,
   unpack 51 1 435589628066100,
   unpack 50 1 1078011451542764,
   unpack 46 1 64439644319649,
   unpack 45 1 31153414215787,
   unpack 42 1 3695174605600,
   unpack 40 1 1098897531491,
   unpack 70 1 247874305834990172956,
   unpack 63 1 7586306572012530449,
   unpack 58 1 60504501024577346,
   unpack 55 1 7132867822781283,
   unpack 52 1 765842464111078,
   unpack 43 1 1678190029811,
   unpack 45 1 1757133821570,
   unpack 42 1 3632720282882,
   unpack 39 1 104825048194,
   unpack 37 1 115343508642,
   unpack 37 1 2829373206,
   unpack 68 1 65257578527416731524,
   unpack 62 1 3579021210234178528,
   unpack 55 1 32643207570489318,
   unpack 52 1 3503231557615877,
   unpack 49 1 113903047849112,
   unpack 47 1 105555460399107,
   unpack 43 1 1146375689459,
   unpack 42 1 4073321971458,
   unpack 38 1 242586233537,
   unpack 38 1 253069304587,
   unpack 33 1 8082834226,
   unpack 35 1 32504179050,
   unpack 67 1 28572217241619084893,
   unpack 59 1 509483156016823655,
   unpack 54 1 1682377614932362,
   unpack 50 1 910557484273166,
   unpack 49 1 88116998377887,
   unpack 43 1 7086563194759,
   unpack 44 1 1993326210394,
   unpack 40 1 847073957718,
   unpack 39 1 64493543960,
   unpack 33 1 8139997250,
   unpack 36 1 16078819036,
   unpack 25 1 32786724,
   unpack 33 1 1126733612,
   unpack 65 1 3356752785133931147,
   unpack 57 1 111172814744250515,
   unpack 53 1 328864724243041,
   unpack 51 1 1953940781145096,
   unpack 47 1 15011883818342,
   unpack 45 1 33773994555289,
   unpack 43 1 2084666987051,
   unpack 41 1 1703130185010,
   unpack 37 1 22628540287,
   unpack 36 1 63420989051,
   unpack 32 1 338639184,
   unpack 33 1 7445979293,
   unpack 30 1 42714078,
   unpack 30 1 1067329804,
   unpack 65 1 8149875564798940692,
   unpack 53 1 8890870357568514,
   unpack 54 1 1347675180064521,
   unpack 50 1 917931094283736,
   unpack 48 1 66662025943695,
   unpack 45 1 27194261388404,
   unpack 43 1 1873395028749,
   unpack 39 1 448838708791,
   unpack 38 1 53472981303,
   unpack 33 1 7350740772,
   unpack 34 1 3381795287,
   unpack 31 1 1685714910,
   unpack 31 1 394485545,
   unpack 28 1 247961959,
   unpack 28 1 50916373,
   unpack 63 1 1209091145953957915,
   unpack 56 1 61060379100091018,
   unpack 54 1 4453840960465869,
   unpack 50 1 959258047564676,
   unpack 47 1 24055605547273,
   unpack 45 1 27175903136212,
   unpack 42 1 883098282150,
   unpack 39 1 468341255790,
   unpack 36 1 7376746269,
   unpack 34 1 16640175710,
   unpack 32 1 890844040,
   unpack 31 1 1922012695,
   unpack 29 1 29110330,
   unpack 28 1 220144241,
   unpack 26 1 13748506,
   unpack 23 1 7511255,
   unpack 62 1 21064035351884533,
   unpack 56 1 65717807470949421,
   unpack 53 1 775868189138292,
   unpack 49 1 497578026662760,
   unpack 47 1 27578016684824,
   unpack 44 1 15438318030281,
   unpack 41 1 142589225740,
   unpack 38 1 248558351078,
   unpack 36 1 8677849122,
   unpack 32 1 3916350506,
   unpack 32 1 645128994,
   unpack 30 1 860215724,
   unpack 29 1 95219573,
   unpack 27 1 109032932,
   unpack 25 1 3279665,
   unpack 20 1 970406,
   unpack 23 1 838438,
   unpack 61 1 419013291054304518,
   unpack 56 1 66219888029225067,
   unpack 52 1 98039447265044,
   unpack 49 1 470771897620960,
   unpack 46 1 5599832199249,
   unpack 44 1 13819810726381,
   unpack 40 1 4076104127,
   unpack 38 1 236777383448,
   unpack 35 1 3500568065,
   unpack 32 1 4171493847,
   unpack 31 1 314971776,
   unpack 29 1 516980777,
   unpack 28 1 60758242,
   unpack 27 1 102651038,
   unpack 23 1 1716483,
   unpack 25 1 31010268,
   unpack 22 1 3833346,
   unpack 24 1 14720435,
   unpack 60 1 10015130534585473,
   unpack 56 1 59503636781126238,
   unpack 52 1 852024340927629,
   unpack 48 1 264741371403718,
   unpack 46 1 12774381197996,
   unpack 43 1 7612739974451,
   unpack 40 1 159424348538,
   unpack 37 1 136763482855,
   unpack 35 1 6758977751,
   unpack 32 1 3625128866,
   unpack 31 1 430182637,
   unpack 29 1 403436392,
   unpack 28 1 44919181,
   unpack 23 1 8107799,
   unpack 24 1 1951228,
   unpack 24 1 12944213,
   unpack 24 1 1032974,
   unpack 23 1 6490406,
   unpack 24 1 3043311,
   unpack 60 1 196591450804196173,
   unpack 55 1 35252053108804472,
   unpack 51 1 139232288562086,
   unpack 48 1 218052242510836,
   unpack 45 1 4564382545447,
   unpack 42 1 4184416949280,
   unpack 39 1 46504792027,
   unpack 37 1 111000024399,
   unpack 34 1 305174565,
   unpack 32 1 3483005324,
   unpack 30 1 20807069,
   unpack 29 1 481974590,
   unpack 27 1 22372677,
   unpack 26 1 61446531,
   unpack 23 1 6773931,
   unpack 25 1 27807371,
   unpack 20 1 86293,
   unpack 24 1 14578787,
   unpack 23 1 1614912,
   unpack 23 1 7225270,
   unpack 60 1 146830066883715889,
   unpack 55 1 32910948841351109,
   unpack 51 1 473149092309874,
   unpack 47 1 124033532552549,
   unpack 45 1 8586765723220,
   unpack 42 1 3317529025118,
   unpack 39 1 114562130418,
   unpack 36 1 60566664566,
   unpack 34 1 3878275572,
   unpack 31 1 2116876922,
   unpack 30 1 42517760,
   unpack 29 1 431316252,
   unpack 28 1 46192565,
   unpack 26 1 55382708,
   unpack 26 1 14667707,
   unpack 25 1 26519476,
   unpack 25 1 6465121,
   unpack 24 1 15699414,
   unpack 24 1 1137815,
   unpack 24 1 13156514,
   unpack 23 1 298808,
   unpack 60 1 148593156906609828,
   unpack 55 1 34378188292161381,
   unpack 50 1 709954169238,
   unpack 47 1 124231631503434,
   unpack 44 1 583382667836,
   unpack 41 1 1863915482156,
   unpack 38 1 10458119536,
   unpack 35 1 33528376959,
   unpack 31 1 307653588,
   unpack 31 1 1614413474,
   unpack 29 1 44228193,
   unpack 29 1 469082579,
   unpack 28 1 64255114,
   unpack 27 1 121763726,
   unpack 25 1 6545989,
   unpack 26 1 50539734,
   unpack 25 1 2810893,
   unpack 25 1 27540843,
   unpack 24 1 2652761,
   unpack 25 1 26715718,
   unpack 24 1 4113877,
   unpack 23 1 7352485,
   unpack 60 1 60891853288140584,
   unpack 56 1 56076072459125601,
   unpack 51 1 369643168854230,
   unpack 48 1 213344703673633,
   unpack 45 1 8614251537042,
   unpack 41 1 1771837767285,
   unpack 38 1 12631982537,
   unpack 35 1 33492669356,
   unpack 31 1 316979275,
   unpack 28 1 251089151,
   unpack 29 1 113113900,
   unpack 28 1 246588049,
   unpack 28 1 30877957,
   unpack 27 1 123933108,
   unpack 26 1 14675954,
   unpack 25 1 30107875,
   unpack 25 1 7734488,
   unpack 24 1 15847231,
   unpack 23 1 1855349,
   unpack 23 1 802609,
   unpack 23 1 1934135,
   unpack 22 1 735867,
   unpack 20 1 923646,
   unpack 61 1 306325905156552424,
   unpack 57 1 108130335150338218,
   unpack 52 1 828345233246104,
   unpack 48 1 253830404343562,
   unpack 45 1 6226643290985,
   unpack 41 1 1709838380081,
   unpack 39 1 103878254113,
   unpack 36 1 65982255517,
   unpack 33 1 1810161831,
   unpack 30 1 934915089,
   unpack 28 1 229740693,
   unpack 28 1 260165933,
   unpack 29 1 97076326,
   unpack 29 1 405833572,
   unpack 27 1 2972418,
   unpack 27 1 120491546,
   unpack 27 1 26556744,
   unpack 26 1 64496342,
   unpack 25 1 522401,
   unpack 24 1 16312705,
   unpack 23 1 7674688,
   unpack 20 1 252775,
   unpack 26 1 57246931,
   unpack 26 1 6626580,
   unpack 63 1 1736872359375156348,
   unpack 58 1 238321921886055687,
   unpack 53 1 1428073104295001,
   unpack 49 1 478831016260047,
   unpack 45 1 5245900018276,
   unpack 39 1 528241383395,
   unpack 40 1 132570953593,
   unpack 37 1 115274227917,
   unpack 35 1 4568290812,
   unpack 30 1 857111956,
   unpack 28 1 262314361,
   unpack 27 1 28868185,
   unpack 29 1 41082697,
   unpack 29 1 521030723,
   unpack 29 1 98916925,
   unpack 28 1 230454534,
   unpack 28 1 30043150,
   unpack 28 1 230000629,
   unpack 28 1 56973739,
   unpack 27 1 114109735,
   unpack 27 1 28936068,
   unpack 27 1 106533501,
   unpack 27 1 23012755,
   unpack 26 1 2587624,
   unpack 28 1 221340464,
   unpack 65 1 5889146286060702407,
   unpack 59 1 538437684872928838,
   unpack 54 1 3229659074988925,
   unpack 50 1 848622801935261,
   unpack 45 1 8266667822231,
   unpack 42 1 3635454357726,
   unpack 41 1 146953999606,
   unpack 37 1 113640702184,
   unpack 36 1 7483914367,
   unpack 31 1 2025809812,
   unpack 31 1 381724886,
   unpack 30 1 188225378,
   unpack 24 1 389982,
   unpack 29 1 475882671,
   unpack 29 1 90062122,
   unpack 28 1 237505450,
   unpack 26 1 6769684,
   unpack 28 1 208624497,
   unpack 28 1 45125075,
   unpack 27 1 114491560,
   unpack 22 1 3785145,
   unpack 21 1 340792,
   unpack 29 1 122694321,
   unpack 29 1 435494223,
   unpack 29 1 469997258,
   unpack 29 1 35274408,
   unpack 67 1 31394271606001360319,
   unpack 61 1 1754075349735681181,
   unpack 55 1 3926423139093632,
   unpack 49 1 493954363569108,
   unpack 46 1 7792008784415,
   unpack 45 1 26694423282912,
   unpack 42 1 569797089574,
   unpack 39 1 475474156395,
   unpack 37 1 669424418,
   unpack 35 1 26115024751,
   unpack 34 1 2316047149,
   unpack 32 1 3720367126,
   unpack 31 1 18190089,
   unpack 32 1 3542646382,
   unpack 32 1 521776897,
   unpack 32 1 3787980044,
   unpack 32 1 483658263,
   unpack 32 1 3590675944,
   unpack 32 1 577050606,
   unpack 32 1 3693504732,
   unpack 32 1 516808505,
   unpack 32 1 3669728871,
   unpack 31 1 8175029,
   unpack 32 1 3676999520,
   unpack 33 1 2049939466,
   unpack 33 1 6893172432,
   unpack 34 1 2311268570,
   unpack 68 1 36779375082427806346,
   unpack 62 1 3810999034156564985,
   unpack 57 1 31504451315085346,
   unpack 52 1 3975627011551102,
   unpack 48 1 6771854771356,
   unpack 47 1 116058123758509,
   unpack 44 1 2158925032169,
   unpack 42 1 4317266640029,
   unpack 40 1 8389393306,
   unpack 39 1 434366413469,
   unpack 37 1 2045299136,
   unpack 36 1 57966774863,
   unpack 33 1 1037323537,
   unpack 33 1 266882286,
   unpack 33 1 8281650551,
   unpack 32 1 833065038,
   unpack 32 1 822273493,
   unpack 32 1 3865545890,
   unpack 31 1 73388329,
   unpack 31 1 169625062,
   unpack 33 1 6524404217,
   unpack 33 1 2086076555,
   unpack 32 1 597259538,
   unpack 35 1 26079337212,
   unpack 36 1 1933027188,
   unpack 37 1 136686325041,
   unpack 38 1 53172875234,
   unpack 38 1 267651866825,
   unpack 70 1 243424643083468654800,
   unpack 63 1 9150933731259176224,
   unpack 59 1 87195059442596033,
   unpack 56 1 56597359778891647,
   unpack 52 1 255793038520710,
   unpack 50 1 861428064903415,
   unpack 48 1 67453981685802,
   unpack 46 1 56671228418421,
   unpack 44 1 4061333497626,
   unpack 42 1 3516015989142,
   unpack 40 1 33100828883,
   unpack 40 1 857551837584,
   unpack 39 1 34525315257,
   unpack 39 1 517008184589,
   unpack 39 1 42131085734,
   unpack 39 1 518181367481,
   unpack 39 1 27792195911,
   unpack 39 1 528033234973,
   unpack 39 1 19379882483,
   unpack 39 1 527448971814,
   unpack 39 1 53630870358,
   unpack 39 1 481936526016,
   unpack 39 1 24484117017,
   unpack 40 1 935646756998,
   unpack 41 1 462843278156,
   unpack 41 1 1924878852109,
   unpack 41 1 384213918996,
   unpack 41 1 1667136826991,
   unpack 42 1 846010618563]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 29 41 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 29 41 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 29 41 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 29 41 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 29 41 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 29 41 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 29 41 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 29 41 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 29 41 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 29 41 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 29 41 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 29 41 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 29 41 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 29 41 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 29 41 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 29 41 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 29 41 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 29 41 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 29 41 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 29 41 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 29 41 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 29 41 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 29 41 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 29 41 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 29 41 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 29 41 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 29 41 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 29 41 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 29 41 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 29 41 d t 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 29 41 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29

end FermionOffset.Pt29s41

namespace FermionOffset.Pt29s42

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 111 1 2298074214633706907132624082305024

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 105 1 849549775140519211166629095631,
   unpack 100 1 219817002429359231628451458541,
   unpack 94 1 16558703522765084624444960503,
   unpack 96 1 4256740706235797117582933275,
   unpack 89 1 96796378624338872401137681,
   unpack 86 1 7004497176519581879875726,
   unpack 91 1 149201436247930732098056270,
   unpack 87 1 130517795398081304944933866,
   unpack 82 1 423625986420641852425875,
   unpack 77 1 123103744683827655993691,
   unpack 90 1 31401493313870472761697274,
   unpack 83 1 8304482658668609326051349,
   unpack 80 1 249377508510087888354832,
   unpack 73 1 2266669486651068132622,
   unpack 70 1 26542662108295622921,
   unpack 86 1 5423816825494491588203329,
   unpack 81 1 2352918497356456963765674,
   unpack 76 1 14790626306662616562135,
   unpack 70 1 1106180429804302946423,
   unpack 66 1 57385416900704242801,
   unpack 67 1 116512056587473066544,
   unpack 84 1 602146563852960457797465,
   unpack 78 1 270486576575973889654896,
   unpack 73 1 2212826305179671038303,
   unpack 67 1 21356891323027730931,
   unpack 66 1 16161226401674051976,
   unpack 63 1 7780913918606504919,
   unpack 61 1 555994604698797546,
   unpack 82 1 956585575237074611884465,
   unpack 76 1 57266544247090903577369,
   unpack 70 1 1046445356516012500509,
   unpack 67 1 145842971639891842984,
   unpack 64 1 14556447138333057201,
   unpack 62 1 4113420149319160886,
   unpack 58 1 239389375203328041,
   unpack 56 1 64475708034830603,
   unpack 80 1 284311262596620108139795,
   unpack 72 1 4380716500555849403581,
   unpack 68 1 3040959346296748609,
   unpack 65 1 8379654440687367333,
   unpack 62 1 947363087192349184,
   unpack 58 1 241560264101756021,
   unpack 55 1 7180340187318392,
   unpack 52 1 4219037110234214,
   unpack 50 1 220909345155175,
   unpack 78 1 64534512834841647654075,
   unpack 72 1 3981015933377782918280,
   unpack 65 1 36213731380173138538,
   unpack 61 1 1834551016751960825,
   unpack 57 1 6415568075644801,
   unpack 57 1 125607113637000360,
   unpack 52 1 4009944830776494,
   unpack 52 1 3749145705617533,
   unpack 49 1 434086963643951,
   unpack 48 1 223030618325852,
   unpack 76 1 883949971744752342805,
   unpack 70 1 924953822906989981781,
   unpack 64 1 2606573103360663713,
   unpack 61 1 368767221799949324,
   unpack 58 1 5580846184064813,
   unpack 53 1 786084852794868,
   unpack 53 1 1954991780185429,
   unpack 47 1 130971668617188,
   unpack 47 1 11550698337349,
   unpack 44 1 13969291503521,
   unpack 45 1 7575920497620,
   unpack 74 1 322254658357848162081,
   unpack 68 1 263699005885194257493,
   unpack 60 1 925356765640868015,
   unpack 57 1 113685067618233456,
   unpack 56 1 17132389605852144,
   unpack 53 1 7068517969210212,
   unpack 50 1 87929629607499,
   unpack 49 1 463185348089653,
   unpack 44 1 14864709284093,
   unpack 45 1 29726674956064,
   unpack 39 1 27885508612,
   unpack 42 1 4066200982716,
   unpack 74 1 4089827387340108528896,
   unpack 64 1 15205686130579933118,
   unpack 62 1 742740724748573479,
   unpack 54 1 1557872154910579,
   unpack 55 1 5144726005558130,
   unpack 49 1 101381071079710,
   unpack 50 1 9115626476113,
   unpack 46 1 67622905071632,
   unpack 46 1 15177748986178,
   unpack 40 1 1001929714409,
   unpack 42 1 455194278917,
   unpack 38 1 241107643070,
   unpack 40 1 262244107090,
   unpack 72 1 591892088689970595425,
   unpack 62 1 593085638132761987,
   unpack 60 1 176315369853026702,
   unpack 57 1 135848429499756199,
   unpack 51 1 273565013925133,
   unpack 52 1 3708066034817032,
   unpack 49 1 121318175359808,
   unpack 47 1 130903158153564,
   unpack 43 1 1485866213980,
   unpack 43 1 6825136512681,
   unpack 40 1 218814476951,
   unpack 40 1 840277585309,
   unpack 37 1 13413358563,
   unpack 37 1 107225418737,
   unpack 71 1 200748682794461626082,
   unpack 62 1 66871262115171799,
   unpack 61 1 411936784890397881,
   unpack 55 1 31385052739432130,
   unpack 54 1 3185361210211813,
   unpack 51 1 1795725259224152,
   unpack 49 1 66495829573624,
   unpack 46 1 52789544898531,
   unpack 44 1 1892372804564,
   unpack 39 1 439004599076,
   unpack 40 1 117676810316,
   unpack 37 1 134655912734,
   unpack 37 1 12646521266,
   unpack 35 1 27756302990,
   unpack 34 1 2977078204,
   unpack 70 1 268234073665841143920,
   unpack 61 1 2241889548635095287,
   unpack 60 1 214609527885450313,
   unpack 56 1 66396274342452786,
   unpack 53 1 1064068579654668,
   unpack 51 1 1992897397465037,
   unpack 48 1 21535285783573,
   unpack 46 1 54720005370699,
   unpack 42 1 534350653098,
   unpack 41 1 1701391333300,
   unpack 38 1 22366068094,
   unpack 38 1 211682065440,
   unpack 36 1 13753181425,
   unpack 34 1 16661654005,
   unpack 32 1 1059050924,
   unpack 32 1 3384233300,
   unpack 69 1 117193202722575156811,
   unpack 63 1 7398960473482729574,
   unpack 59 1 10589894918892682,
   unpack 55 1 33688664837138141,
   unpack 53 1 1090281568805173,
   unpack 50 1 1116487603123220,
   unpack 48 1 46921509460728,
   unpack 45 1 27588421194011,
   unpack 42 1 244181021893,
   unpack 36 1 65740745809,
   unpack 38 1 5628973274,
   unpack 36 1 52801933557,
   unpack 36 1 16251516507,
   unpack 33 1 6815589962,
   unpack 32 1 176353317,
   unpack 29 1 87398319,
   unpack 31 1 343315380,
   unpack 67 1 18189927455123972374,
   unpack 63 1 7828869022362294879,
   unpack 59 1 118934634383863501,
   unpack 55 1 30808542287477103,
   unpack 52 1 19155856976979,
   unpack 50 1 1004776361340858,
   unpack 47 1 16072139542664,
   unpack 44 1 17544893939737,
   unpack 41 1 132574289707,
   unpack 38 1 255357452714,
   unpack 37 1 9837225179,
   unpack 36 1 57411583871,
   unpack 34 1 3426102388,
   unpack 34 1 13251814939,
   unpack 31 1 1730774319,
   unpack 32 1 3986234641,
   unpack 30 1 844269311,
   unpack 31 1 1980976633,
   unpack 67 1 28707139647713026160,
   unpack 63 1 7219419984079324045,
   unpack 58 1 37279161715772056,
   unpack 54 1 17154767556666377,
   unpack 52 1 498402435262908,
   unpack 50 1 853018921048126,
   unpack 47 1 32198989723838,
   unpack 44 1 14824822736208,
   unpack 41 1 380757611632,
   unpack 38 1 221055820246,
   unpack 37 1 10542874558,
   unpack 35 1 29131036547,
   unpack 35 1 7219034876,
   unpack 31 1 1622372348,
   unpack 32 1 1018944594,
   unpack 25 1 7787111,
   unpack 31 1 381275222,
   unpack 29 1 406992205,
   unpack 31 1 483857408,
   unpack 66 1 2532794515098251100,
   unpack 62 1 4313588839566093463,
   unpack 58 1 64967620051376487,
   unpack 54 1 14566629372062124,
   unpack 52 1 1107991282107069,
   unpack 49 1 453493758170344,
   unpack 46 1 10959863678973,
   unpack 43 1 7710885170253,
   unpack 40 1 51180552219,
   unpack 38 1 229307168376,
   unpack 36 1 489173013,
   unpack 36 1 56754622097,
   unpack 33 1 927950846,
   unpack 33 1 7998512939,
   unpack 30 1 898260563,
   unpack 32 1 3409827642,
   unpack 24 1 3932556,
   unpack 31 1 1724860035,
   unpack 25 1 1926181,
   unpack 30 1 903666829,
   unpack 66 1 4191191276033223646,
   unpack 62 1 4116292453175420420,
   unpack 57 1 14151243719418351,
   unpack 54 1 13637263924548834,
   unpack 51 1 273162144747699,
   unpack 48 1 248625065239413,
   unpack 45 1 1194898423645,
   unpack 42 1 4031487811001,
   unpack 39 1 75880140388,
   unpack 37 1 108683612010,
   unpack 37 1 30193401430,
   unpack 35 1 33952418320,
   unpack 34 1 1566812902,
   unpack 33 1 7102441582,
   unpack 32 1 958360820,
   unpack 32 1 3315609496,
   unpack 31 1 271519350,
   unpack 31 1 1738153130,
   unpack 31 1 486008000,
   unpack 30 1 826958145,
   unpack 30 1 164244210,
   unpack 66 1 2384074413477363836,
   unpack 62 1 4217239059563428607,
   unpack 57 1 13610865627772733,
   unpack 54 1 13744517688334641,
   unpack 51 1 321215983078581,
   unpack 48 1 215390816506133,
   unpack 45 1 3829873915712,
   unpack 42 1 3430820164923,
   unpack 37 1 21538275960,
   unpack 35 1 31280302697,
   unpack 36 1 12504276423,
   unpack 36 1 56389184255,
   unpack 34 1 2974721355,
   unpack 34 1 13378312290,
   unpack 31 1 363265200,
   unpack 32 1 3561208988,
   unpack 31 1 279374613,
   unpack 31 1 1864003669,
   unpack 29 1 57597194,
   unpack 31 1 1650955832,
   unpack 29 1 99893624,
   unpack 30 1 907272692,
   unpack 66 1 7800675916824326455,
   unpack 62 1 4251835424018247910,
   unpack 58 1 42835883149494078,
   unpack 54 1 16929631096078038,
   unpack 51 1 333664781103244,
   unpack 48 1 214382276324594,
   unpack 45 1 3533870963348,
   unpack 42 1 3744926566383,
   unpack 39 1 124650877699,
   unpack 36 1 10518477131,
   unpack 36 1 14909086566,
   unpack 36 1 53166743092,
   unpack 35 1 6346288217,
   unpack 34 1 15265173464,
   unpack 33 1 1514536280,
   unpack 32 1 4194833899,
   unpack 32 1 917703771,
   unpack 31 1 1996940796,
   unpack 30 1 250079367,
   unpack 28 1 48403760,
   unpack 28 1 231255940,
   unpack 30 1 12562850,
   unpack 30 1 880897406,
   unpack 67 1 36446927185212778741,
   unpack 63 1 7519170454129039611,
   unpack 59 1 93261027078929419,
   unpack 55 1 32643372725409376,
   unpack 51 1 140673012432383,
   unpack 47 1 136645372416255,
   unpack 46 1 13505143436291,
   unpack 43 1 8121866773971,
   unpack 40 1 264229983252,
   unpack 35 1 4832211062,
   unpack 35 1 4877221743,
   unpack 36 1 53507314906,
   unpack 36 1 11848643443,
   unpack 35 1 32712666301,
   unpack 35 1 7962543724,
   unpack 34 1 15618624864,
   unpack 34 1 3501931784,
   unpack 33 1 8207722086,
   unpack 32 1 37514741,
   unpack 31 1 2073796155,
   unpack 27 1 12342033,
   unpack 29 1 84961060,
   unpack 33 1 6966727230,
   unpack 33 1 625181897,
   unpack 68 1 33940921172272631440,
   unpack 64 1 17020895600587450182,
   unpack 60 1 206096060041886166,
   unpack 56 1 56823103208933195,
   unpack 52 1 905089941006849,
   unpack 47 1 119796161982433,
   unpack 47 1 22161208207928,
   unpack 44 1 15554273917034,
   unpack 41 1 454834550427,
   unpack 38 1 241176744337,
   unpack 36 1 56522088413,
   unpack 35 1 34117969372,
   unpack 35 1 8016144276,
   unpack 36 1 58563055308,
   unpack 35 1 6706088964,
   unpack 35 1 26193962328,
   unpack 34 1 1741470762,
   unpack 34 1 14915497141,
   unpack 34 1 3302750595,
   unpack 33 1 8171422505,
   unpack 33 1 1682750215,
   unpack 33 1 7883626850,
   unpack 33 1 5789306,
   unpack 31 1 462371192,
   unpack 34 1 13182210857,
   unpack 70 1 281800266152901222381,
   unpack 66 1 56360809355061119958,
   unpack 61 1 562662063730371732,
   unpack 55 1 32060287799916486,
   unpack 53 1 1974233788698402,
   unpack 49 1 443978998514833,
   unpack 48 1 35579600974287,
   unpack 45 1 28082015101480,
   unpack 42 1 405303702996,
   unpack 41 1 1724137922561,
   unpack 38 1 215054735338,
   unpack 37 1 112338388215,
   unpack 36 1 63154643170,
   unpack 37 1 103218782311,
   unpack 34 1 3708994775,
   unpack 35 1 34062754904,
   unpack 33 1 1780773954,
   unpack 35 1 26182492120,
   unpack 34 1 2160801866,
   unpack 34 1 13680800932,
   unpack 33 1 1232275844,
   unpack 33 1 7465093411,
   unpack 34 1 744919025,
   unpack 35 1 28373707243,
   unpack 32 1 8599142,
   unpack 34 1 13298557208,
   unpack 73 1 2279853085378704091122,
   unpack 66 1 73224260164233520158,
   unpack 61 1 273905873026757568,
   unpack 57 1 120360452227163715,
   unpack 51 1 352723988227444,
   unpack 52 1 3536097371090236,
   unpack 49 1 67025298541437,
   unpack 46 1 65863915903877,
   unpack 45 1 5816458834662,
   unpack 42 1 3324676511748,
   unpack 41 1 294639790063,
   unpack 37 1 34303545701,
   unpack 37 1 29343353258,
   unpack 36 1 12089255491,
   unpack 36 1 10112867725,
   unpack 37 1 106770446570,
   unpack 37 1 32701864902,
   unpack 36 1 56418456135,
   unpack 36 1 7479423269,
   unpack 36 1 59378563053,
   unpack 36 1 1395043373,
   unpack 35 1 30779825186,
   unpack 34 1 4022751780,
   unpack 37 1 117749252971,
   unpack 37 1 12097170991,
   unpack 37 1 134705332201,
   unpack 37 1 6302516921,
   unpack 74 1 4645102058088646118988,
   unpack 67 1 147078370571559187440,
   unpack 62 1 120480771955468009,
   unpack 59 1 455399534295489034,
   unpack 55 1 5194059379684447,
   unpack 54 1 13880721452542441,
   unpack 51 1 212974734210458,
   unpack 49 1 520297701012285,
   unpack 47 1 9905675591050,
   unpack 45 1 33132287857202,
   unpack 44 1 2448882593919,
   unpack 42 1 4203901503020,
   unpack 39 1 8053718241,
   unpack 40 1 216024557154,
   unpack 40 1 898198505224,
   unpack 38 1 30669804666,
   unpack 38 1 4921630572,
   unpack 38 1 269881919093,
   unpack 36 1 6943704608,
   unpack 38 1 43244437769,
   unpack 38 1 250464610664,
   unpack 36 1 6689672333,
   unpack 38 1 37772779478,
   unpack 40 1 978011007678,
   unpack 42 1 1088512309121,
   unpack 42 1 3619000045156,
   unpack 41 1 402762039426,
   unpack 41 1 1797049061329,
   unpack 76 1 17460685705662062937058,
   unpack 69 1 531347936765682295246,
   unpack 65 1 5798796143085483232,
   unpack 61 1 2105730147765129160,
   unpack 59 1 114702599260367985,
   unpack 56 1 65866459020081029,
   unpack 54 1 3077220808686917,
   unpack 52 1 3785027417135385,
   unpack 50 1 178916785778920,
   unpack 48 1 236784785083045,
   unpack 47 1 27126793340038,
   unpack 46 1 58396700656516,
   unpack 45 1 774548498300,
   unpack 45 1 30603894810845,
   unpack 45 1 4491768811701,
   unpack 45 1 31470307827092,
   unpack 45 1 2390950391620,
   unpack 45 1 32751305744903,
   unpack 45 1 2604215304797,
   unpack 45 1 32294658197069,
   unpack 45 1 4538972558054,
   unpack 45 1 30364508500397,
   unpack 45 1 2366381012137,
   unpack 46 1 57943487159937,
   unpack 46 1 1197291968789,
   unpack 47 1 107854713830404,
   unpack 46 1 7979034894754,
   unpack 45 1 28738023781708,
   unpack 46 1 4269665951503]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 29 42 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 29 42 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 29 42 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 29 42 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 29 42 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 29 42 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 29 42 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 29 42 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 29 42 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 29 42 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 29 42 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 29 42 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 29 42 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 29 42 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 29 42 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 29 42 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 29 42 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 29 42 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 29 42 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 29 42 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 29 42 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 29 42 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 29 42 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 29 42 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 29 42 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 29 42 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 29 42 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 29 42 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 29 42 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 29 42 d t 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 29 42 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29

end FermionOffset.Pt29s42

namespace FermionOffset.Pt29s43

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 111 1 2298074214633706907132624082305024

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 105 1 535407478930317657830690423904,
   unpack 100 1 221386867168986607658899424207,
   unpack 94 1 16602870490291715979078767431,
   unpack 96 1 3447544818383042036112611124,
   unpack 89 1 83783218626826232586337395,
   unpack 86 1 6235720597980134912677538,
   unpack 91 1 311944190292598006373460388,
   unpack 87 1 126449697750034324347028743,
   unpack 82 1 440020572713357228469409,
   unpack 77 1 119345604520655629497064,
   unpack 90 1 100544681445795368856870424,
   unpack 83 1 8683803808932456596145188,
   unpack 80 1 291660975262494820643945,
   unpack 72 1 547533137371662031526,
   unpack 70 1 216837645710656428267,
   unpack 86 1 3028955889049151231108244,
   unpack 81 1 2345640226473426832440289,
   unpack 76 1 17311243543821920264984,
   unpack 71 1 2063398717701156041387,
   unpack 68 1 223171673337470835052,
   unpack 67 1 112348533461467711754,
   unpack 84 1 1286487346431611296444409,
   unpack 78 1 276696837284611820496652,
   unpack 73 1 1495249113097202764423,
   unpack 68 1 71243793392364148710,
   unpack 65 1 51716981389059522,
   unpack 63 1 8286101881819447516,
   unpack 60 1 41184440344790220,
   unpack 82 1 818874093864898479705394,
   unpack 76 1 64509893092447840699223,
   unpack 70 1 1027698780077848455376,
   unpack 67 1 132259109235766460039,
   unpack 63 1 8225793123973467900,
   unpack 62 1 3937576633922592841,
   unpack 58 1 228935696062082137,
   unpack 56 1 62956426892323092,
   unpack 80 1 230042705292634456149231,
   unpack 72 1 3701606839060266642030,
   unpack 68 1 60673002826059335768,
   unpack 64 1 1875318059250448644,
   unpack 62 1 756601115600745325,
   unpack 57 1 114853408191236834,
   unpack 56 1 14526511428091041,
   unpack 51 1 1742390443530706,
   unpack 51 1 540627012452284,
   unpack 77 1 5818577334103928723412,
   unpack 72 1 3553076695029324334580,
   unpack 65 1 35378128101169479711,
   unpack 61 1 1782499853668532952,
   unpack 58 1 32715111719445552,
   unpack 56 1 69174480845406023,
   unpack 51 1 425685298825070,
   unpack 52 1 3386700544719223,
   unpack 48 1 216799038758671,
   unpack 48 1 230745654080342,
   unpack 76 1 1234343164032576142993,
   unpack 69 1 457645004032219527729,
   unpack 64 1 1698312949920387642,
   unpack 61 1 453992289756604698,
   unpack 58 1 28584896349346714,
   unpack 53 1 1863215370390750,
   unpack 53 1 2061092131006763,
   unpack 48 1 213199933269078,
   unpack 48 1 54484256546665,
   unpack 43 1 8365294664739,
   unpack 45 1 7192199752179,
   unpack 74 1 903664821955669853314,
   unpack 68 1 228838791164682509358,
   unpack 58 1 43885477339467990,
   unpack 58 1 227314257885153617,
   unpack 52 1 2539809035577,
   unpack 53 1 7286257601251292,
   unpack 49 1 126048754490315,
   unpack 49 1 438334497689839,
   unpack 43 1 1012169686632,
   unpack 45 1 29612027376517,
   unpack 41 1 420973602498,
   unpack 42 1 3623963920242,
   unpack 73 1 1133170559413259883458,
   unpack 63 1 7661719819218178779,
   unpack 62 1 641953423786929111,
   unpack 54 1 3271262911178326,
   unpack 55 1 6902327408962383,
   unpack 50 1 1117555663832913,
   unpack 51 1 557125459410366,
   unpack 47 1 117054607125379,
   unpack 46 1 11493837768981,
   unpack 41 1 2122215146747,
   unpack 42 1 693690931106,
   unpack 39 1 444446968085,
   unpack 39 1 92657732030,
   unpack 72 1 922252866286568178971,
   unpack 62 1 1144845958307174158,
   unpack 60 1 27818685364228212,
   unpack 57 1 120863022244823266,
   unpack 49 1 37170257611197,
   unpack 51 1 2083590969576430,
   unpack 48 1 66873726978622,
   unpack 47 1 111713285208849,
   unpack 44 1 4206355038549,
   unpack 42 1 4191129383286,
   unpack 40 1 243471445969,
   unpack 39 1 483577829278,
   unpack 37 1 31051129440,
   unpack 36 1 53844000902,
   unpack 71 1 542629635765643644391,
   unpack 61 1 2052275256953025889,
   unpack 61 1 566135848698696020,
   unpack 56 1 55107694990212879,
   unpack 54 1 4068877474797059,
   unpack 51 1 1845674019501854,
   unpack 49 1 85006226302865,
   unpack 46 1 57191984745226,
   unpack 44 1 1977144767314,
   unpack 40 1 875232036697,
   unpack 40 1 235578523963,
   unpack 37 1 127478777127,
   unpack 37 1 33286031948,
   unpack 33 1 8386801724,
   unpack 33 1 1139687841,
   unpack 69 1 25862188909884930202,
   unpack 63 1 7361230787949161074,
   unpack 59 1 12693181493877735,
   unpack 56 1 60416594281682701,
   unpack 53 1 1854913072417163,
   unpack 51 1 1779854829610970,
   unpack 48 1 55038935205925,
   unpack 45 1 34973280302915,
   unpack 42 1 238079027629,
   unpack 40 1 1032462932853,
   unpack 37 1 613710269,
   unpack 37 1 128472099867,
   unpack 35 1 6638935531,
   unpack 34 1 16590070756,
   unpack 27 1 123292632,
   unpack 32 1 3898962622,
   unpack 69 1 147529840298061647414,
   unpack 63 1 7419368887264512284,
   unpack 59 1 82671777469775040,
   unpack 55 1 30823142228443522,
   unpack 53 1 1891776807603681,
   unpack 50 1 985254768633009,
   unpack 48 1 63830389859174,
   unpack 45 1 26633981592452,
   unpack 42 1 342655790323,
   unpack 36 1 66474639801,
   unpack 38 1 39024884886,
   unpack 35 1 29757016227,
   unpack 35 1 1387352524,
   unpack 31 1 1830516666,
   unpack 33 1 1656094274,
   unpack 20 1 46088,
   unpack 32 1 1065460592,
   unpack 67 1 23958880857506952262,
   unpack 63 1 7284836576761622752,
   unpack 58 1 14314606866650955,
   unpack 55 1 28925818860030454,
   unpack 52 1 349029968125250,
   unpack 50 1 930182954874780,
   unpack 47 1 19345513914033,
   unpack 44 1 17573411396399,
   unpack 41 1 88581002955,
   unpack 38 1 246279705336,
   unpack 36 1 6774298182,
   unpack 36 1 55350706270,
   unpack 33 1 284701791,
   unpack 34 1 12917161058,
   unpack 27 1 113458566,
   unpack 32 1 3658352222,
   unpack 26 1 13872764,
   unpack 31 1 1786530645,
   unpack 67 1 34922825993319123509,
   unpack 62 1 4379600015643610933,
   unpack 58 1 59985383090835073,
   unpack 54 1 15683358891094097,
   unpack 52 1 937548562881498,
   unpack 49 1 502994865570798,
   unpack 46 1 3399408609428,
   unpack 44 1 13679984901029,
   unpack 41 1 409694917932,
   unpack 37 1 125185753120,
   unpack 37 1 32192022046,
   unpack 35 1 26091420659,
   unpack 34 1 1659794641,
   unpack 32 1 3690745003,
   unpack 32 1 622784441,
   unpack 30 1 1021636504,
   unpack 31 1 357787480,
   unpack 28 1 261313909,
   unpack 30 1 115561230,
   unpack 66 1 13543468331518699892,
   unpack 62 1 3812941757429202624,
   unpack 57 1 3311953880354685,
   unpack 54 1 13940187361537290,
   unpack 51 1 192830252129170,
   unpack 49 1 427659600054986,
   unpack 46 1 13884698709380,
   unpack 43 1 7642785130260,
   unpack 40 1 203550020751,
   unpack 37 1 135745055711,
   unpack 35 1 725279439,
   unpack 35 1 30286466189,
   unpack 33 1 602146559,
   unpack 33 1 7431468100,
   unpack 31 1 398020949,
   unpack 32 1 3286452470,
   unpack 30 1 194889458,
   unpack 31 1 1673155041,
   unpack 28 1 37768952,
   unpack 30 1 873529099,
   unpack 66 1 13452356978895636601,
   unpack 62 1 3639019396397054313,
   unpack 57 1 4721335120552536,
   unpack 54 1 14328597311968711,
   unpack 51 1 229958333177130,
   unpack 48 1 260545070146678,
   unpack 45 1 1371780015689,
   unpack 42 1 3966404579141,
   unpack 39 1 117738304955,
   unpack 35 1 30310036235,
   unpack 36 1 12254427311,
   unpack 34 1 16925469030,
   unpack 34 1 2598842190,
   unpack 32 1 4212729533,
   unpack 31 1 34229486,
   unpack 31 1 1883996182,
   unpack 31 1 396430369,
   unpack 30 1 976826116,
   unpack 30 1 81560555,
   unpack 29 1 471691342,
   unpack 29 1 26450271,
   unpack 66 1 11722353762346248716,
   unpack 62 1 3888161305357703536,
   unpack 58 1 71264389139804605,
   unpack 54 1 15252591030056641,
   unpack 51 1 324982043975764,
   unpack 48 1 222007775542951,
   unpack 45 1 4388112788752,
   unpack 41 1 1845971544566,
   unpack 36 1 15559544650,
   unpack 36 1 52002796938,
   unpack 34 1 755453805,
   unpack 35 1 29969669142,
   unpack 33 1 354224475,
   unpack 33 1 7527631980,
   unpack 30 1 101899224,
   unpack 31 1 2053458228,
   unpack 30 1 173983044,
   unpack 30 1 1065678240,
   unpack 28 1 56218778,
   unpack 30 1 919917207,
   unpack 29 1 66233142,
   unpack 30 1 860286097,
   unpack 67 1 36208752650838826443,
   unpack 62 1 4418104724627801294,
   unpack 58 1 38314596434830835,
   unpack 54 1 17205740748661647,
   unpack 51 1 373134478523355,
   unpack 47 1 129146163960606,
   unpack 45 1 5787428299806,
   unpack 41 1 2127238388235,
   unpack 39 1 74579557119,
   unpack 37 1 32647375696,
   unpack 35 1 1905040521,
   unpack 34 1 16162587170,
   unpack 34 1 1031088873,
   unpack 33 1 7859831669,
   unpack 32 1 205615008,
   unpack 31 1 1894611910,
   unpack 31 1 190272522,
   unpack 30 1 995033826,
   unpack 29 1 26383814,
   unpack 27 1 115722612,
   unpack 28 1 5379741,
   unpack 27 1 112459765,
   unpack 29 1 27583372,
   unpack 67 1 12077098396437088463,
   unpack 63 1 8166781420212048936,
   unpack 59 1 129976126407264320,
   unpack 55 1 29503257790848979,
   unpack 51 1 2695315189047,
   unpack 48 1 242854686044429,
   unpack 46 1 17077283244437,
   unpack 43 1 6714130839901,
   unpack 39 1 32633375271,
   unpack 35 1 30672957630,
   unpack 35 1 28556147073,
   unpack 36 1 52222676065,
   unpack 34 1 1228303454,
   unpack 35 1 28322682028,
   unpack 33 1 1265636981,
   unpack 33 1 8497666555,
   unpack 32 1 87171175,
   unpack 33 1 6516342118,
   unpack 31 1 191009253,
   unpack 31 1 1841758447,
   unpack 29 1 7113526,
   unpack 28 1 13956645,
   unpack 31 1 1689001152,
   unpack 31 1 375455145,
   unpack 69 1 80470837887140916070,
   unpack 64 1 15795345201649585447,
   unpack 59 1 70788042449489255,
   unpack 55 1 31216088821351195,
   unpack 52 1 825887613891869,
   unpack 48 1 267818370453779,
   unpack 47 1 24253980272419,
   unpack 43 1 7137602805043,
   unpack 42 1 997785601528,
   unpack 37 1 27294671392,
   unpack 35 1 6196761555,
   unpack 33 1 7521573280,
   unpack 35 1 3942574898,
   unpack 35 1 31997272561,
   unpack 34 1 352141009,
   unpack 34 1 15004963726,
   unpack 34 1 4207979096,
   unpack 33 1 8338632765,
   unpack 33 1 747257566,
   unpack 32 1 4032190367,
   unpack 32 1 279001201,
   unpack 32 1 4243721540,
   unpack 33 1 1913624739,
   unpack 30 1 215028176,
   unpack 32 1 3262112560,
   unpack 71 1 450273350255858035206,
   unpack 65 1 29352519325728760058,
   unpack 60 1 259014595894885549,
   unpack 56 1 54311463408190775,
   unpack 51 1 109834575342367,
   unpack 50 1 948080273600883,
   unpack 47 1 16498044869105,
   unpack 45 1 31242269942149,
   unpack 42 1 375183171792,
   unpack 40 1 974651135843,
   unpack 36 1 9029891129,
   unpack 33 1 1991002798,
   unpack 35 1 4513207237,
   unpack 35 1 27964613304,
   unpack 36 1 13248087612,
   unpack 35 1 28088464348,
   unpack 35 1 7161162414,
   unpack 34 1 15258512148,
   unpack 34 1 788595586,
   unpack 34 1 13600376229,
   unpack 33 1 85363727,
   unpack 33 1 6555058523,
   unpack 33 1 1607829835,
   unpack 34 1 14268432580,
   unpack 34 1 3475203183,
   unpack 35 1 27780818611,
   unpack 72 1 562235208243016511822,
   unpack 66 1 55895357333624560999,
   unpack 61 1 573720863542524545,
   unpack 57 1 109541611197965401,
   unpack 53 1 1659275014349430,
   unpack 51 1 1892262539089847,
   unpack 49 1 101550895174564,
   unpack 47 1 106614403692086,
   unpack 44 1 730967682689,
   unpack 42 1 4277405496355,
   unpack 40 1 142942507360,
   unpack 37 1 128209445692,
   unpack 33 1 503013436,
   unpack 37 1 25971822554,
   unpack 36 1 11771829976,
   unpack 35 1 28629795983,
   unpack 36 1 13228040150,
   unpack 35 1 25907700546,
   unpack 34 1 3702889313,
   unpack 35 1 28783831026,
   unpack 35 1 5041370033,
   unpack 33 1 6756546844,
   unpack 31 1 2079522978,
   unpack 35 1 26284051064,
   unpack 34 1 1927347487,
   unpack 37 1 132749663055,
   unpack 35 1 3193953767,
   unpack 72 1 234429027705584908653,
   unpack 67 1 128529605405702546422,
   unpack 62 1 565953107214116568,
   unpack 59 1 434490592523855334,
   unpack 55 1 2119681099977962,
   unpack 53 1 7083190495782180,
   unpack 51 1 365172890187344,
   unpack 49 1 483979200224494,
   unpack 47 1 27168617711307,
   unpack 45 1 29575190460962,
   unpack 43 1 638560794082,
   unpack 41 1 1903969688420,
   unpack 39 1 79952621461,
   unpack 39 1 40864024908,
   unpack 38 1 241940402963,
   unpack 38 1 57937238859,
   unpack 38 1 52180039705,
   unpack 38 1 206847823930,
   unpack 35 1 28761618165,
   unpack 37 1 21161977971,
   unpack 37 1 136114274576,
   unpack 38 1 218316865923,
   unpack 39 1 48264502689,
   unpack 37 1 28888216565,
   unpack 40 1 980536917761,
   unpack 42 1 1092001722212,
   unpack 42 1 3656735693571,
   unpack 41 1 1866680272,
   unpack 75 1 4374811679411238156564,
   unpack 69 1 529107684973068392735,
   unpack 65 1 7678930886485138630,
   unpack 61 1 2256233118315978209,
   unpack 58 1 20060375968530186,
   unpack 56 1 55997188180526814,
   unpack 54 1 4464832279045462,
   unpack 52 1 3389174793542301,
   unpack 49 1 26123863771961,
   unpack 48 1 215126686751590,
   unpack 46 1 13595465180993,
   unpack 45 1 33731919494087,
   unpack 44 1 2243882124303,
   unpack 45 1 28934476098071,
   unpack 44 1 2872231480774,
   unpack 45 1 27622268711244,
   unpack 44 1 272738534981,
   unpack 44 1 17456625845393,
   unpack 45 1 8249920392672,
   unpack 44 1 16896110165962,
   unpack 44 1 1091438068823,
   unpack 45 1 26835959312270,
   unpack 45 1 7112226772678,
   unpack 45 1 27280950260926,
   unpack 45 1 4763895067740,
   unpack 45 1 27804561348958,
   unpack 39 1 431318245057,
   unpack 47 1 107204870466026,
   unpack 49 1 488634648666586]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 29 43 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 29 43 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 29 43 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 29 43 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 29 43 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 29 43 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 29 43 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 29 43 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 29 43 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 29 43 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 29 43 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 29 43 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 29 43 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 29 43 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 29 43 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 29 43 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 29 43 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 29 43 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 29 43 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 29 43 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 29 43 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 29 43 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 29 43 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 29 43 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 29 43 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 29 43 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 29 43 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 29 43 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 29 43 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 29 43 d t 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 29 43 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29

end FermionOffset.Pt29s43

namespace FermionOffset.Pt29s44

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 111 1 2298074214633706907132624082305024

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 105 1 236613798969160750247597735096,
   unpack 100 1 228581959415099825821652285496,
   unpack 94 1 16539252684080588621400686715,
   unpack 96 1 2511809652809306895486253608,
   unpack 89 1 146018278582353269208998115,
   unpack 86 1 5720253737454502822342955,
   unpack 91 1 582054278772627202129960677,
   unpack 87 1 119755964037181520368824899,
   unpack 82 1 524985601190939924501100,
   unpack 76 1 74699908541155615706296,
   unpack 90 1 127858669209831107134295540,
   unpack 83 1 8477108247312853006863250,
   unpack 79 1 17521834948039972529796,
   unpack 72 1 638140647035335023565,
   unpack 70 1 200440575867297620230,
   unpack 87 1 35885684876809391798685922,
   unpack 81 1 2359294024082743021813029,
   unpack 75 1 4280483807495662495456,
   unpack 72 1 3634923652503969086183,
   unpack 68 1 286717260155455446786,
   unpack 66 1 73548559991379654792,
   unpack 84 1 1985989229069371680054923,
   unpack 78 1 282020572821939992553464,
   unpack 73 1 927606554603753729194,
   unpack 68 1 47318168617760508397,
   unpack 65 1 3316231478557352761,
   unpack 63 1 8094387812663634867,
   unpack 60 1 110772398355314429,
   unpack 82 1 987076252363131547270309,
   unpack 76 1 64764329612656942345368,
   unpack 70 1 944818384958399235351,
   unpack 67 1 116782290042671927307,
   unpack 62 1 4078508339017573106,
   unpack 62 1 3657790537231937888,
   unpack 56 1 64478578842936811,
   unpack 56 1 60220275002531356,
   unpack 80 1 240430059398760907701261,
   unpack 72 1 3775186117560716640817,
   unpack 67 1 20376291344940721655,
   unpack 64 1 4596759079520314792,
   unpack 62 1 908352156068245637,
   unpack 56 1 59281998608370803,
   unpack 56 1 9514143861113914,
   unpack 47 1 21534529031048,
   unpack 51 1 272510352229158,
   unpack 77 1 13759759875219080937989,
   unpack 71 1 2055759076311263742066,
   unpack 65 1 33573156091009804725,
   unpack 61 1 2010711164956837970,
   unpack 58 1 42911099372330862,
   unpack 56 1 63962619956465544,
   unpack 52 1 591995288887437,
   unpack 51 1 2195290617173942,
   unpack 46 1 67431615359943,
   unpack 48 1 225326492263240,
   unpack 76 1 6670071073981693027624,
   unpack 64 1 14592726631944136062,
   unpack 64 1 1856085049034855306,
   unpack 60 1 185287276591143881,
   unpack 58 1 64344905972328902,
   unpack 52 1 30864153095903,
   unpack 52 1 22322649310120,
   unpack 45 1 32995762768578,
   unpack 48 1 49707128847639,
   unpack 43 1 7498007144491,
   unpack 44 1 647138600156,
   unpack 74 1 380335149484944137773,
   unpack 67 1 121080139652439647977,
   unpack 59 1 66834330719205513,
   unpack 59 1 477411074725898124,
   unpack 55 1 28587808598799205,
   unpack 53 1 8712499958778156,
   unpack 48 1 24815415330481,
   unpack 49 1 458477254837452,
   unpack 44 1 925043031497,
   unpack 45 1 27793643502623,
   unpack 40 1 63576176607,
   unpack 41 1 1984214625257,
   unpack 73 1 1138898326537417719597,
   unpack 64 1 15325670606612166982,
   unpack 62 1 644247301043598716,
   unpack 54 1 3893755985622609,
   unpack 54 1 767550872471961,
   unpack 49 1 497589154936610,
   unpack 50 1 100615230008782,
   unpack 46 1 59940054295736,
   unpack 46 1 13885029006023,
   unpack 41 1 1760094475068,
   unpack 42 1 1028760842588,
   unpack 37 1 121380751796,
   unpack 38 1 24258676168,
   unpack 72 1 1124164800559852225062,
   unpack 63 1 8536631046669051746,
   unpack 60 1 90407511865294030,
   unpack 57 1 122925733319271642,
   unpack 51 1 49631225550225,
   unpack 52 1 3393991028923223,
   unpack 48 1 6600634487085,
   unpack 47 1 120041698456536,
   unpack 44 1 3299023711218,
   unpack 42 1 3876234249674,
   unpack 39 1 135897533024,
   unpack 38 1 268091217634,
   unpack 35 1 3956637788,
   unpack 35 1 33272152025,
   unpack 70 1 80723773575873516549,
   unpack 63 1 8360702653272675901,
   unpack 60 1 115217102905187590,
   unpack 55 1 33575870322794280,
   unpack 53 1 928328741500842,
   unpack 50 1 1026934585604162,
   unpack 48 1 6983837823689,
   unpack 45 1 34662667434298,
   unpack 44 1 4082030764023,
   unpack 40 1 853900582612,
   unpack 39 1 81845902433,
   unpack 36 1 58778666765,
   unpack 36 1 12180399775,
   unpack 33 1 6735185412,
   unpack 33 1 494244011,
   unpack 69 1 103316163534927868354,
   unpack 63 1 8900887511116375942,
   unpack 59 1 86800901572450089,
   unpack 56 1 58959039361649152,
   unpack 52 1 567778752351986,
   unpack 50 1 1104100865727378,
   unpack 47 1 7022883933809,
   unpack 45 1 33681641707513,
   unpack 42 1 739532789226,
   unpack 40 1 911668874738,
   unpack 36 1 664488966,
   unpack 36 1 67423004468,
   unpack 34 1 4055398116,
   unpack 34 1 14952170934,
   unpack 29 1 98022328,
   unpack 32 1 3645317817,
   unpack 68 1 60937700412488229037,
   unpack 63 1 7741134300519247827,
   unpack 59 1 129968753879134630,
   unpack 55 1 29980201082723162,
   unpack 52 1 109042170678339,
   unpack 50 1 914177780642125,
   unpack 47 1 6998038064026,
   unpack 45 1 26652655155973,
   unpack 42 1 723584934392,
   unpack 37 1 132080844138,
   unpack 37 1 6765315633,
   unpack 33 1 6963314073,
   unpack 35 1 6799907092,
   unpack 31 1 1875071685,
   unpack 33 1 2048062775,
   unpack 27 1 111125399,
   unpack 31 1 312615463,
   unpack 67 1 33818017310630518506,
   unpack 62 1 4484778405516479801,
   unpack 58 1 37141954750856824,
   unpack 55 1 27868860469168392,
   unpack 52 1 731452450560992,
   unpack 49 1 534495951513310,
   unpack 47 1 28197363926645,
   unpack 44 1 15634234929973,
   unpack 41 1 383571345418,
   unpack 38 1 252208036372,
   unpack 35 1 8190355708,
   unpack 35 1 30910264891,
   unpack 32 1 299826019,
   unpack 33 1 8023795865,
   unpack 29 1 24869984,
   unpack 32 1 3323653322,
   unpack 27 1 31082241,
   unpack 30 1 1007792515,
   unpack 66 1 10262143705906104298,
   unpack 62 1 3858292336998972147,
   unpack 58 1 70020086072442037,
   unpack 54 1 16604387741043902,
   unpack 52 1 1082265565422845,
   unpack 49 1 470996126693817,
   unpack 46 1 3379553698386,
   unpack 44 1 13383215093798,
   unpack 41 1 467334933649,
   unpack 37 1 116165217371,
   unpack 36 1 11011341274,
   unpack 33 1 7285228834,
   unpack 34 1 3547759344,
   unpack 32 1 3392063842,
   unpack 32 1 844053692,
   unpack 30 1 830834103,
   unpack 30 1 36188248,
   unpack 28 1 247008958,
   unpack 30 1 253864997,
   unpack 66 1 18066155629774391209,
   unpack 62 1 3562446543812065888,
   unpack 57 1 4046027930396675,
   unpack 54 1 14873678388226137,
   unpack 51 1 270897199476645,
   unpack 48 1 267746662845093,
   unpack 46 1 13536808237718,
   unpack 43 1 7220359067049,
   unpack 40 1 235079391191,
   unpack 37 1 131503969279,
   unpack 34 1 2392575913,
   unpack 34 1 16963675041,
   unpack 33 1 1717489222,
   unpack 33 1 6807798475,
   unpack 30 1 69296551,
   unpack 31 1 1792908454,
   unpack 29 1 124337177,
   unpack 30 1 850288222,
   unpack 27 1 7632423,
   unpack 29 1 427871504,
   unpack 66 1 15022570479489128435,
   unpack 62 1 3503243422430340468,
   unpack 57 1 2124146962895479,
   unpack 54 1 14431814452925554,
   unpack 51 1 460800006808569,
   unpack 48 1 225657599712379,
   unpack 45 1 4086900940284,
   unpack 42 1 3485057953839,
   unpack 39 1 120118853962,
   unpack 34 1 17090753652,
   unpack 35 1 3119237631,
   unpack 34 1 13091181780,
   unpack 34 1 3855349568,
   unpack 32 1 3915559566,
   unpack 31 1 129638003,
   unpack 30 1 981071169,
   unpack 30 1 96129438,
   unpack 29 1 480823159,
   unpack 29 1 30336136,
   unpack 27 1 107861058,
   unpack 28 1 61699436,
   unpack 66 1 13958005124089748406,
   unpack 62 1 3656872290253327308,
   unpack 58 1 69318521436653210,
   unpack 54 1 15276828754812475,
   unpack 51 1 530047531342859,
   unpack 47 1 139779059814572,
   unpack 45 1 8594647156436,
   unpack 41 1 1888758849333,
   unpack 37 1 32945193293,
   unpack 35 1 27650376359,
   unpack 34 1 3442657603,
   unpack 34 1 16701295804,
   unpack 33 1 1140657762,
   unpack 33 1 6957756326,
   unpack 30 1 84594316,
   unpack 31 1 1853933322,
   unpack 30 1 184303616,
   unpack 30 1 897007206,
   unpack 28 1 2672620,
   unpack 29 1 472587766,
   unpack 29 1 93304209,
   unpack 29 1 440201157,
   unpack 67 1 30131623319950648164,
   unpack 62 1 3888455395397666395,
   unpack 58 1 48276962882592502,
   unpack 54 1 15748822465397519,
   unpack 51 1 424798457677665,
   unpack 47 1 129198510090853,
   unpack 45 1 8035085354347,
   unpack 41 1 1732533726733,
   unpack 38 1 6269289339,
   unpack 34 1 2514407952,
   unpack 34 1 423578233,
   unpack 34 1 13245517908,
   unpack 34 1 3217503701,
   unpack 33 1 7063056056,
   unpack 32 1 746097412,
   unpack 31 1 1722616855,
   unpack 31 1 460892753,
   unpack 30 1 863127205,
   unpack 30 1 261924995,
   unpack 27 1 112233634,
   unpack 29 1 133638533,
   unpack 29 1 413206471,
   unpack 29 1 94820748,
   unpack 68 1 40045467611986292322,
   unpack 62 1 4560591007799168916,
   unpack 58 1 35191320362225166,
   unpack 54 1 16584613726551465,
   unpack 51 1 496115436806611,
   unpack 48 1 236864710137084,
   unpack 45 1 8442114342042,
   unpack 42 1 4087904790017,
   unpack 38 1 30815655022,
   unpack 37 1 106054273421,
   unpack 33 1 6711500788,
   unpack 35 1 27027701796,
   unpack 34 1 2227034774,
   unpack 34 1 15112362784,
   unpack 33 1 1303514101,
   unpack 33 1 6646479775,
   unpack 32 1 764967861,
   unpack 31 1 2086714211,
   unpack 30 1 47367554,
   unpack 29 1 405390525,
   unpack 28 1 238837677,
   unpack 30 1 172316803,
   unpack 31 1 1614862491,
   unpack 30 1 65188845,
   unpack 69 1 24460805098831377908,
   unpack 63 1 8570727488767388441,
   unpack 58 1 8445912010509514,
   unpack 54 1 16647326746865969,
   unpack 51 1 404247926883863,
   unpack 48 1 280637430013438,
   unpack 46 1 16838031309667,
   unpack 43 1 7892519361749,
   unpack 40 1 49474072342,
   unpack 36 1 61749189645,
   unpack 35 1 2556658808,
   unpack 33 1 8320829162,
   unpack 35 1 6337963175,
   unpack 35 1 25875137004,
   unpack 34 1 2010939429,
   unpack 33 1 8276525686,
   unpack 33 1 1006347939,
   unpack 33 1 6542864237,
   unpack 32 1 113833210,
   unpack 31 1 2071138603,
   unpack 31 1 154817386,
   unpack 31 1 2066344844,
   unpack 31 1 181015355,
   unpack 28 1 251246614,
   unpack 31 1 2026319352,
   unpack 71 1 566251220381396790924,
   unpack 64 1 16696155754950154216,
   unpack 59 1 54748846561894245,
   unpack 55 1 30157616678748459,
   unpack 51 1 17799115861414,
   unpack 49 1 551864052388120,
   unpack 47 1 33207077407774,
   unpack 45 1 26620299935988,
   unpack 42 1 940829637767,
   unpack 39 1 541642930858,
   unpack 36 1 352368889,
   unpack 35 1 26926971790,
   unpack 34 1 2564226425,
   unpack 35 1 26130744401,
   unpack 35 1 7222855224,
   unpack 34 1 16538673941,
   unpack 34 1 3073318396,
   unpack 33 1 7773973434,
   unpack 33 1 860666511,
   unpack 33 1 6712092890,
   unpack 32 1 905126811,
   unpack 30 1 953665226,
   unpack 29 1 515925479,
   unpack 32 1 4153613971,
   unpack 33 1 151409117,
   unpack 33 1 8244516664,
   unpack 71 1 26981467380388540985,
   unpack 65 1 33588847068113228696,
   unpack 60 1 37413741942792756,
   unpack 57 1 108424642936650800,
   unpack 53 1 951376422636734,
   unpack 51 1 1689217601800195,
   unpack 48 1 2972429813595,
   unpack 46 1 62217510216409,
   unpack 44 1 3265148091150,
   unpack 42 1 3661550932832,
   unpack 39 1 14923670133,
   unpack 38 1 219825307966,
   unpack 32 1 4097421838,
   unpack 35 1 7800049574,
   unpack 34 1 13098536583,
   unpack 35 1 28000844412,
   unpack 35 1 6994512247,
   unpack 33 1 8224111634,
   unpack 33 1 1180538792,
   unpack 33 1 6752692807,
   unpack 33 1 90660548,
   unpack 32 1 3956675576,
   unpack 33 1 7636919245,
   unpack 34 1 3984634618,
   unpack 31 1 1643879912,
   unpack 36 1 66282109458,
   unpack 37 1 19892119471,
   unpack 72 1 1173193691900831533916,
   unpack 67 1 112392594554952152326,
   unpack 62 1 447302797067836170,
   unpack 59 1 462661723153108888,
   unpack 56 1 16667440496454825,
   unpack 53 1 6865875504605795,
   unpack 50 1 11452967531387,
   unpack 49 1 426945944595472,
   unpack 46 1 3152343934925,
   unpack 44 1 16943778852081,
   unpack 43 1 1988037957491,
   unpack 40 1 1081953618645,
   unpack 39 1 133299334790,
   unpack 37 1 17528507196,
   unpack 38 1 232092178779,
   unpack 36 1 16499792029,
   unpack 37 1 24585227216,
   unpack 37 1 110928382013,
   unpack 35 1 225580544,
   unpack 36 1 8698791888,
   unpack 36 1 56347577442,
   unpack 37 1 129986824840,
   unpack 38 1 20321439444,
   unpack 36 1 58187021920,
   unpack 40 1 879087254818,
   unpack 41 1 383218337226,
   unpack 41 1 1968471370711,
   unpack 42 1 971235815913,
   unpack 75 1 9292482293909046668918,
   unpack 68 1 277105906026308389357,
   unpack 65 1 9175894549194221755,
   unpack 61 1 2218037782250375900,
   unpack 59 1 143806457871553437,
   unpack 55 1 34941799807871221,
   unpack 53 1 1855499178151549,
   unpack 51 1 1943735202596537,
   unpack 49 1 53526097988813,
   unpack 47 1 117425276229596,
   unpack 45 1 3493007649501,
   unpack 44 1 16266495998015,
   unpack 44 1 3344362279474,
   unpack 44 1 14473318474465,
   unpack 44 1 2725533482972,
   unpack 44 1 14011391810459,
   unpack 44 1 3767782235044,
   unpack 44 1 14156367235495,
   unpack 44 1 3622496019197,
   unpack 44 1 14113557891773,
   unpack 44 1 3743946742584,
   unpack 44 1 13625668711743,
   unpack 44 1 3426005847166,
   unpack 44 1 15260274534726,
   unpack 44 1 2243643507846,
   unpack 44 1 13975790057807,
   unpack 43 1 172389248944,
   unpack 43 1 7783692444442,
   unpack 43 1 7935401479108]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 29 44 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 29 44 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 29 44 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 29 44 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 29 44 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 29 44 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 29 44 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 29 44 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 29 44 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 29 44 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 29 44 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 29 44 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 29 44 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 29 44 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 29 44 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 29 44 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 29 44 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 29 44 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 29 44 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 29 44 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 29 44 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 29 44 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 29 44 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 29 44 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 29 44 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 29 44 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 29 44 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 29 44 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 29 44 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 29 44 d t 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 29 44 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29

end FermionOffset.Pt29s44

namespace FermionOffset.Pt29s45

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 111 1 2298074214633706907132624082305024

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 105 1 739675752973480790483166943591,
   unpack 100 1 219649575021483305439802033059,
   unpack 94 1 16819637123711694593903106482,
   unpack 97 1 38311444295966670166936494993,
   unpack 89 1 138091182682675926119807428,
   unpack 86 1 4759457296822303646087599,
   unpack 91 1 569944885131639011277528171,
   unpack 87 1 118441558401628826681029441,
   unpack 82 1 593624727416931476225484,
   unpack 77 1 118223178411122679587834,
   unpack 90 1 135951517377906379600909719,
   unpack 83 1 7990519336183556385712631,
   unpack 79 1 18888356837658595334577,
   unpack 72 1 570716839135409912512,
   unpack 70 1 163909289418397623786,
   unpack 87 1 35322894544896615380938400,
   unpack 81 1 2324046069148444750320325,
   unpack 75 1 5796195828773025309347,
   unpack 72 1 3878472524721617608397,
   unpack 69 1 456556890320493511252,
   unpack 66 1 70448173521178539895,
   unpack 84 1 2933748724853687340740074,
   unpack 78 1 271555948339207711347837,
   unpack 73 1 1013654354223425936523,
   unpack 68 1 46440402822353360001,
   unpack 65 1 3858100637008018027,
   unpack 63 1 7560370140925975348,
   unpack 60 1 183213677252836498,
   unpack 82 1 1116449521870078765053433,
   unpack 76 1 61350396236529549685163,
   unpack 70 1 944214473918934002352,
   unpack 67 1 113890235580527827130,
   unpack 61 1 2171123348685824978,
   unpack 61 1 2278657685360266206,
   unpack 54 1 17926198609005422,
   unpack 56 1 57065624345147878,
   unpack 80 1 261390085597190905095329,
   unpack 71 1 2134205710844835817362,
   unpack 66 1 4700672880581151718,
   unpack 63 1 2089462372850721234,
   unpack 62 1 1025702791116824983,
   unpack 55 1 29516892476975867,
   unpack 56 1 8321728756825220,
   unpack 50 1 39935870070826,
   unpack 51 1 183693776164635,
   unpack 77 1 20604670933334919957101,
   unpack 71 1 1928033407094694153194,
   unpack 65 1 30207090817728981062,
   unpack 61 1 1842914564340360355,
   unpack 58 1 45378877508139584,
   unpack 56 1 60016507304436255,
   unpack 52 1 505687659894794,
   unpack 51 1 2112760229953538,
   unpack 45 1 28331451185164,
   unpack 48 1 214457331785425,
   unpack 76 1 10466049937492590155107,
   unpack 67 1 36656291480339565552,
   unpack 64 1 2267217618747630899,
   unpack 59 1 15458954167066014,
   unpack 57 1 7803934600403514,
   unpack 52 1 852571297157490,
   unpack 52 1 285377382034241,
   unpack 46 1 69837736663126,
   unpack 48 1 59839886136459,
   unpack 43 1 7744480111520,
   unpack 44 1 2494877855468,
   unpack 74 1 695032437489531315731,
   unpack 66 1 64620371342720503821,
   unpack 60 1 180664860628237727,
   unpack 59 1 497336980829135966,
   unpack 55 1 31139945694281995,
   unpack 53 1 8728652035641622,
   unpack 48 1 66839560025310,
   unpack 49 1 446950043306813,
   unpack 44 1 306533512833,
   unpack 44 1 16538722788017,
   unpack 41 1 507068152897,
   unpack 41 1 1670259660518,
   unpack 73 1 1339735808827570174159,
   unpack 64 1 14378063542761251097,
   unpack 62 1 560992156982034888,
   unpack 53 1 1779956746323606,
   unpack 54 1 2363945102084889,
   unpack 50 1 919662173387230,
   unpack 50 1 171217377451808,
   unpack 46 1 62043812560753,
   unpack 45 1 249506040686,
   unpack 40 1 1016973329691,
   unpack 41 1 260414928610,
   unpack 37 1 106985818891,
   unpack 38 1 60233590810,
   unpack 71 1 141039182573131154046,
   unpack 64 1 15060885763749657471,
   unpack 60 1 153808392421666217,
   unpack 57 1 124385605148903638,
   unpack 50 1 233500658517217,
   unpack 51 1 2110551962619180,
   unpack 48 1 45177875857169,
   unpack 47 1 110993902099557,
   unpack 43 1 726328733006,
   unpack 42 1 3342934646071,
   unpack 38 1 30584238368,
   unpack 38 1 224967804481,
   unpack 35 1 8361941289,
   unpack 35 1 29388092551,
   unpack 70 1 169166591370029998316,
   unpack 64 1 13880349357096632758,
   unpack 60 1 128114988796919196,
   unpack 55 1 33587222796516885,
   unpack 53 1 1315335217921284,
   unpack 50 1 1017723067498583,
   unpack 48 1 27013227594578,
   unpack 45 1 32341192027540,
   unpack 43 1 852557335998,
   unpack 38 1 250773207985,
   unpack 39 1 122474324651,
   unpack 35 1 26278521371,
   unpack 36 1 15934376941,
   unpack 32 1 3536489720,
   unpack 33 1 768858134,
   unpack 68 1 3221125236472063632,
   unpack 63 1 8767737091173564847,
   unpack 59 1 105408028030736047,
   unpack 56 1 56695411233523441,
   unpack 52 1 788101062918877,
   unpack 50 1 947864306747739,
   unpack 47 1 20523237535533,
   unpack 45 1 29015434308306,
   unpack 41 1 342857193650,
   unpack 39 1 502606240605,
   unpack 36 1 14340909913,
   unpack 36 1 58437696805,
   unpack 32 1 77030771,
   unpack 34 1 14227203597,
   unpack 29 1 487437823,
   unpack 32 1 3804579440,
   unpack 67 1 9407300816234164024,
   unpack 63 1 7378722763264824611,
   unpack 58 1 8606774110638707,
   unpack 55 1 29925270160711985,
   unpack 52 1 208447198341225,
   unpack 50 1 886101720076358,
   unpack 47 1 13245702911463,
   unpack 44 1 16837542228843,
   unpack 41 1 50841749301,
   unpack 37 1 107756647792,
   unpack 37 1 25992809515,
   unpack 30 1 96489868,
   unpack 34 1 775718175,
   unpack 31 1 1816682790,
   unpack 32 1 308752381,
   unpack 28 1 202825676,
   unpack 31 1 364633856,
   unpack 66 1 2442242917022774892,
   unpack 62 1 4240992187061752052,
   unpack 58 1 47658882227275869,
   unpack 54 1 17790614762414394,
   unpack 52 1 917217195531846,
   unpack 49 1 505432605439270,
   unpack 47 1 32219796668456,
   unpack 44 1 14414641562421,
   unpack 41 1 539892042920,
   unpack 38 1 224236115782,
   unpack 34 1 3760954705,
   unpack 35 1 27204156378,
   unpack 30 1 165782418,
   unpack 33 1 7437564788,
   unpack 27 1 114682310,
   unpack 31 1 2144167062,
   unpack 26 1 58407299,
   unpack 30 1 944383721,
   unpack 66 1 10734775793751500933,
   unpack 62 1 3774199807869115587,
   unpack 57 1 9983575479874907,
   unpack 54 1 15413781544696849,
   unpack 51 1 262721498797525,
   unpack 48 1 257369520326733,
   unpack 46 1 13715435886108,
   unpack 43 1 7101283720104,
   unpack 40 1 181502877595,
   unpack 35 1 30694307948,
   unpack 36 1 14632655750,
   unpack 31 1 1918150877,
   unpack 33 1 254553642,
   unpack 31 1 2033269785,
   unpack 31 1 239767860,
   unpack 29 1 451699999,
   unpack 30 1 145230214,
   unpack 27 1 121458179,
   unpack 29 1 45224711,
   unpack 65 1 1410260711862787175,
   unpack 62 1 3481031255736048888,
   unpack 57 1 9972456705632801,
   unpack 54 1 14610385651839677,
   unpack 51 1 312224372446121,
   unpack 48 1 255961786181382,
   unpack 46 1 14652371783728,
   unpack 42 1 4321971862955,
   unpack 39 1 39782143359,
   unpack 37 1 106984761337,
   unpack 33 1 1922524574,
   unpack 34 1 14774745566,
   unpack 32 1 861338584,
   unpack 33 1 6453430942,
   unpack 29 1 85766609,
   unpack 31 1 1711452490,
   unpack 27 1 4516854,
   unpack 29 1 509251590,
   unpack 27 1 31448453,
   unpack 28 1 239211792,
   unpack 66 1 17019279741659065305,
   unpack 61 1 2189625325019916744,
   unpack 57 1 5423956473616508,
   unpack 54 1 14294968639016952,
   unpack 51 1 536820896021641,
   unpack 47 1 139290802228336,
   unpack 45 1 5782786445598,
   unpack 41 1 2053084423786,
   unpack 37 1 7573345509,
   unpack 31 1 206887927,
   unpack 34 1 455997240,
   unpack 33 1 7162777516,
   unpack 33 1 664838427,
   unpack 32 1 3456503751,
   unpack 31 1 452154225,
   unpack 30 1 847397654,
   unpack 30 1 203406203,
   unpack 28 1 246441758,
   unpack 29 1 104769682,
   unpack 27 1 106829366,
   unpack 27 1 22588676,
   unpack 66 1 14464391908398212470,
   unpack 61 1 2278669256639599767,
   unpack 57 1 6457552211563145,
   unpack 54 1 14187237586688536,
   unpack 50 1 114460575165374,
   unpack 47 1 114494687198516,
   unpack 44 1 2144425477644,
   unpack 40 1 987361369677,
   unpack 36 1 8528946187,
   unpack 34 1 15219913900,
   unpack 34 1 4242033915,
   unpack 34 1 14001823144,
   unpack 32 1 26461948,
   unpack 32 1 4228261143,
   unpack 30 1 216003991,
   unpack 31 1 1693235697,
   unpack 29 1 613979,
   unpack 30 1 821422204,
   unpack 28 1 39309656,
   unpack 29 1 404500656,
   unpack 28 1 28264099,
   unpack 28 1 263563737,
   unpack 67 1 27455177255046577827,
   unpack 62 1 3583079534282777520,
   unpack 58 1 62087761237257093,
   unpack 54 1 14059568588973612,
   unpack 50 1 43860905656964,
   unpack 47 1 122165983644293,
   unpack 44 1 526092395293,
   unpack 40 1 1080067554081,
   unpack 38 1 44948945961,
   unpack 35 1 7274990544,
   unpack 34 1 1873602448,
   unpack 33 1 7894208303,
   unpack 34 1 4263131259,
   unpack 33 1 6458731661,
   unpack 32 1 846651142,
   unpack 31 1 1646297767,
   unpack 31 1 486181863,
   unpack 29 1 502125851,
   unpack 30 1 263499193,
   unpack 25 1 231917,
   unpack 28 1 50554650,
   unpack 24 1 16387215,
   unpack 28 1 43876279,
   unpack 68 1 24331783263631008100,
   unpack 62 1 4087656526698939427,
   unpack 58 1 51178950006892481,
   unpack 54 1 14796947458024520,
   unpack 50 1 213357667930633,
   unpack 48 1 211779388946586,
   unpack 44 1 1708936767917,
   unpack 42 1 3574389573282,
   unpack 38 1 64544926755,
   unpack 37 1 105149265161,
   unpack 30 1 58231856,
   unpack 34 1 15918689915,
   unpack 34 1 2941519079,
   unpack 34 1 13795805201,
   unpack 33 1 1798042388,
   unpack 32 1 4047843076,
   unpack 32 1 906110325,
   unpack 31 1 1762940586,
   unpack 30 1 114135150,
   unpack 28 1 208389230,
   unpack 27 1 109785438,
   unpack 30 1 251895385,
   unpack 30 1 907892563,
   unpack 30 1 161162291,
   unpack 69 1 27464306448419564263,
   unpack 63 1 7967599367045610539,
   unpack 58 1 28208587341384122,
   unpack 54 1 14970694100548756,
   unpack 50 1 74810638562699,
   unpack 48 1 250264830970568,
   unpack 45 1 4805910452566,
   unpack 43 1 7210786101156,
   unpack 40 1 190852233304,
   unpack 37 1 106189400717,
   unpack 35 1 8449596661,
   unpack 33 1 8351889119,
   unpack 34 1 1464919749,
   unpack 34 1 15223949889,
   unpack 34 1 4043345694,
   unpack 33 1 7131013844,
   unpack 33 1 1897090363,
   unpack 32 1 3671895289,
   unpack 32 1 793077363,
   unpack 31 1 1854490945,
   unpack 31 1 383144017,
   unpack 31 1 1910932905,
   unpack 30 1 44458730,
   unpack 30 1 1060049173,
   unpack 28 1 226701665,
   unpack 70 1 90882573708283146381,
   unpack 64 1 15861107935449888281,
   unpack 59 1 83549721637783578,
   unpack 55 1 28826279545065309,
   unpack 52 1 1025178464857224,
   unpack 49 1 459666720823772,
   unpack 46 1 3648118011337,
   unpack 44 1 16408225181737,
   unpack 41 1 153622980961,
   unpack 39 1 502157813981,
   unpack 35 1 278765693,
   unpack 34 1 13394483084,
   unpack 33 1 1337427501,
   unpack 33 1 8212726336,
   unpack 34 1 3053417833,
   unpack 33 1 8125534059,
   unpack 33 1 1217319160,
   unpack 32 1 3611037556,
   unpack 32 1 472148323,
   unpack 32 1 3299404481,
   unpack 31 1 365730420,
   unpack 29 1 436066220,
   unpack 28 1 229490220,
   unpack 32 1 3304316048,
   unpack 33 1 1402666811,
   unpack 33 1 6998338702,
   unpack 71 1 301703524667319724274,
   unpack 65 1 30739144502991578090,
   unpack 60 1 124654952196477396,
   unpack 57 1 110385991561525097,
   unpack 53 1 528684497858378,
   unpack 50 1 990991248214524,
   unpack 48 1 38904114134234,
   unpack 46 1 58114749558160,
   unpack 44 1 4231319595226,
   unpack 42 1 3437861181600,
   unpack 39 1 22433182674,
   unpack 37 1 118996455111,
   unpack 32 1 927512202,
   unpack 35 1 5833988787,
   unpack 32 1 3238249495,
   unpack 34 1 15520527280,
   unpack 35 1 7260873288,
   unpack 33 1 7036437993,
   unpack 33 1 2110065604,
   unpack 33 1 8290869843,
   unpack 33 1 1639353518,
   unpack 32 1 3233906440,
   unpack 34 1 2170591434,
   unpack 34 1 1504008564,
   unpack 34 1 13032428367,
   unpack 34 1 13114838990,
   unpack 36 1 3287096772,
   unpack 71 1 286487070876407646059,
   unpack 66 1 66419508528770532394,
   unpack 62 1 665063629372847650,
   unpack 59 1 453795119133255428,
   unpack 56 1 16208389073450376,
   unpack 52 1 4393107832117145,
   unpack 50 1 225681762152280,
   unpack 48 1 244831520174132,
   unpack 46 1 8851427740459,
   unpack 44 1 15036575837608,
   unpack 42 1 371171953379,
   unpack 40 1 1053446479130,
   unpack 38 1 36877664422,
   unpack 33 1 534870821,
   unpack 34 1 3971371104,
   unpack 37 1 131415584608,
   unpack 38 1 47670201176,
   unpack 38 1 230590866760,
   unpack 37 1 11838682341,
   unpack 37 1 114451418748,
   unpack 37 1 12003307676,
   unpack 38 1 241294042746,
   unpack 38 1 3053690061,
   unpack 37 1 124884301334,
   unpack 38 1 262409933952,
   unpack 40 1 94177204966,
   unpack 41 1 1821779099215,
   unpack 42 1 1027372100132,
   unpack 74 1 2418012564567141577443,
   unpack 68 1 272251267676170446058,
   unpack 64 1 1382810055757487771,
   unpack 61 1 1959723122237477227,
   unpack 58 1 33199333917841487,
   unpack 55 1 33356790936055293,
   unpack 52 1 238349475083073,
   unpack 50 1 1006916658404872,
   unpack 49 1 134076515227415,
   unpack 47 1 109269387969557,
   unpack 45 1 8116302237679,
   unpack 44 1 13899252104074,
   unpack 43 1 76816839604,
   unpack 43 1 8601195247799,
   unpack 43 1 695394380806,
   unpack 43 1 7844883871842,
   unpack 43 1 1616229914555,
   unpack 43 1 7968984846023,
   unpack 43 1 1084814117414,
   unpack 43 1 6958472703466,
   unpack 43 1 1058756846105,
   unpack 43 1 7346540739474,
   unpack 43 1 1594698651526,
   unpack 43 1 8323630565251,
   unpack 43 1 533535622121,
   unpack 43 1 7327652223610,
   unpack 44 1 3452662610286,
   unpack 42 1 575672404219,
   unpack 47 1 14454090344484]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 29 45 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 29 45 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 29 45 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 29 45 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 29 45 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 29 45 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 29 45 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 29 45 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 29 45 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 29 45 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 29 45 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 29 45 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 29 45 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 29 45 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 29 45 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 29 45 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 29 45 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 29 45 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 29 45 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 29 45 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 29 45 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 29 45 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 29 45 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 29 45 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 29 45 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 29 45 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 29 45 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 29 45 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 29 45 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 29 45 d t 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 29 45 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29

end FermionOffset.Pt29s45

namespace FermionOffset.Pt29s46

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 111 1 2298074214633706907132624082305024

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 105 1 810315152727128035709086142848,
   unpack 100 1 218803255733588929021332496514,
   unpack 94 1 17049711881460639276856357779,
   unpack 97 1 36816847655242203401805429744,
   unpack 89 1 137961017601913576736036127,
   unpack 86 1 5703282084429899734777000,
   unpack 90 1 1973452438005557470675164,
   unpack 87 1 116806656113302211443210365,
   unpack 82 1 618173769917382921666987,
   unpack 77 1 115690005394109179010408,
   unpack 90 1 147522637327554708694949553,
   unpack 83 1 7888503288040695420369832,
   unpack 79 1 21299645573231839055306,
   unpack 71 1 18687244157959299838,
   unpack 70 1 163661765056879514338,
   unpack 87 1 34140803078305934224320537,
   unpack 81 1 2290928648791295642903509,
   unpack 75 1 8928265681650655557674,
   unpack 72 1 4090235576466725300131,
   unpack 69 1 478558828877600388351,
   unpack 66 1 69640322258921013798,
   unpack 84 1 3244377990023342256903886,
   unpack 78 1 261371967463587577369456,
   unpack 73 1 945872098598062272863,
   unpack 68 1 40962823027661024928,
   unpack 65 1 4668891006743393228,
   unpack 63 1 7260136108924223188,
   unpack 60 1 189293549576394233,
   unpack 81 1 22855353490879607533972,
   unpack 76 1 59855598065118354287894,
   unpack 70 1 995242427401116405104,
   unpack 67 1 111934733115487296203,
   unpack 61 1 1930112885386457408,
   unpack 61 1 2137489602189180603,
   unpack 52 1 4052385817398457,
   unpack 56 1 55826779517151111,
   unpack 80 1 286177860819637639091212,
   unpack 70 1 1123610440437881907778,
   unpack 66 1 14969403925032709715,
   unpack 62 1 597948810643261774,
   unpack 61 1 45571557799263846,
   unpack 51 1 332934659500381,
   unpack 56 1 10117614632053634,
   unpack 51 1 399510433243344,
   unpack 51 1 221700960511434,
   unpack 77 1 29023639489473849211015,
   unpack 70 1 1174385083274781318762,
   unpack 65 1 29140038193087790890,
   unpack 61 1 1869504475625416048,
   unpack 57 1 7947367865672679,
   unpack 56 1 56876396293222270,
   unpack 52 1 857335304559720,
   unpack 51 1 2008485137120490,
   unpack 43 1 48176434892,
   unpack 47 1 130193988473758,
   unpack 76 1 15697999823861974243410,
   unpack 67 1 11347388634601862420,
   unpack 64 1 2230846631675877068,
   unpack 59 1 90792290184147715,
   unpack 57 1 23148672903290486,
   unpack 50 1 55184258004299,
   unpack 52 1 560111388142156,
   unpack 47 1 125223836984663,
   unpack 48 1 69154748338758,
   unpack 43 1 8133755741591,
   unpack 44 1 4367526299894,
   unpack 74 1 2325235039677881715069,
   unpack 66 1 63467489318485811793,
   unpack 60 1 152722729087650073,
   unpack 59 1 510015667220588002,
   unpack 55 1 33056150768611851,
   unpack 53 1 8627593428101662,
   unpack 47 1 6280762379616,
   unpack 49 1 427634217950082,
   unpack 45 1 7681250825440,
   unpack 44 1 14260130725186,
   unpack 41 1 536717221903,
   unpack 40 1 876430729461,
   unpack 73 1 1757115242218642080794,
   unpack 64 1 13964729860061165631,
   unpack 62 1 377521090567219771,
   unpack 55 1 5526643015315836,
   unpack 54 1 2867235573547825,
   unpack 49 1 557552128553160,
   unpack 50 1 226616346596184,
   unpack 46 1 59794481673664,
   unpack 45 1 3928234010943,
   unpack 40 1 884110428522,
   unpack 41 1 549703558485,
   unpack 34 1 17066381875,
   unpack 37 1 11094145823,
   unpack 71 1 467119841472185853229,
   unpack 64 1 16866360284189733796,
   unpack 60 1 202889620755200241,
   unpack 57 1 120391847749973830,
   unpack 51 1 493712501204730,
   unpack 51 1 1974393790447410,
   unpack 48 1 49443612243666,
   unpack 46 1 68789136842228,
   unpack 43 1 1248909447714,
   unpack 41 1 1796480934087,
   unpack 37 1 2074660275,
   unpack 37 1 129555805482,
   unpack 34 1 4210449889,
   unpack 35 1 28952631056,
   unpack 69 1 26822099401194757426,
   unpack 64 1 14697591820932119258,
   unpack 60 1 164815072172494003,
   unpack 55 1 32491440548385879,
   unpack 53 1 1898353573158546,
   unpack 50 1 962766178810147,
   unpack 48 1 50901639291503,
   unpack 45 1 31151499861166,
   unpack 43 1 2034579200002,
   unpack 38 1 231075735679,
   unpack 38 1 39502801323,
   unpack 33 1 8168289500,
   unpack 35 1 3187129971,
   unpack 32 1 3708874354,
   unpack 33 1 1157723396,
   unpack 68 1 46004649948168728408,
   unpack 63 1 8282788178749027298,
   unpack 59 1 108119550974630512,
   unpack 56 1 54534631617798385,
   unpack 52 1 640823680918022,
   unpack 50 1 932888405222972,
   unpack 47 1 17783672329816,
   unpack 45 1 27724934435784,
   unpack 41 1 343183837624,
   unpack 39 1 416986464797,
   unpack 35 1 2634564123,
   unpack 35 1 32652438687,
   unpack 32 1 83376959,
   unpack 34 1 13323012800,
   unpack 28 1 237742743,
   unpack 32 1 3478355879,
   unpack 67 1 36810248418840138458,
   unpack 63 1 6953552056034997030,
   unpack 58 1 29909567971447680,
   unpack 55 1 28036856517095331,
   unpack 52 1 660274012173196,
   unpack 49 1 536720986918297,
   unpack 47 1 28498509243574,
   unpack 44 1 14850906818348,
   unpack 41 1 453314737018,
   unpack 36 1 52432979261,
   unpack 36 1 7010453564,
   unpack 29 1 423215948,
   unpack 34 1 2641584196,
   unpack 31 1 2108369818,
   unpack 32 1 690817122,
   unpack 28 1 212790367,
   unpack 31 1 530862982,
   unpack 66 1 8092443314306349799,
   unpack 62 1 3994643839889325212,
   unpack 58 1 61208363193255761,
   unpack 54 1 16376890204628193,
   unpack 52 1 1076924674417446,
   unpack 49 1 460703403847479,
   unpack 46 1 4646516374772,
   unpack 43 1 8685418672986,
   unpack 40 1 182692105691,
   unpack 37 1 122689050329,
   unpack 30 1 73829556,
   unpack 34 1 16346737002,
   unpack 30 1 178370311,
   unpack 33 1 7041155019,
   unpack 28 1 239652551,
   unpack 31 1 1858853910,
   unpack 25 1 27337805,
   unpack 30 1 853812419,
   unpack 66 1 14158581697368856276,
   unpack 62 1 3485900664426118897,
   unpack 57 1 14473588315563659,
   unpack 54 1 15380936080506080,
   unpack 51 1 237878566696806,
   unpack 48 1 263025968382187,
   unpack 46 1 12946035414064,
   unpack 43 1 6967962566235,
   unpack 40 1 246183617809,
   unpack 35 1 29192779175,
   unpack 35 1 4711682930,
   unpack 30 1 1051110296,
   unpack 33 1 1557495983,
   unpack 31 1 2087037673,
   unpack 30 1 11126332,
   unpack 28 1 257870007,
   unpack 29 1 5564738,
   unpack 26 1 62446903,
   unpack 29 1 124684984,
   unpack 65 1 5454516264142822200,
   unpack 61 1 2070356424137112116,
   unpack 57 1 15408714282980861,
   unpack 54 1 14002381590052470,
   unpack 51 1 500834263301459,
   unpack 48 1 226256127701195,
   unpack 45 1 3753609420609,
   unpack 42 1 3602286177338,
   unpack 38 1 56645333078,
   unpack 36 1 52814307751,
   unpack 28 1 250632143,
   unpack 34 1 13394320267,
   unpack 32 1 865371153,
   unpack 32 1 3889065066,
   unpack 24 1 834547,
   unpack 30 1 965164617,
   unpack 28 1 67027323,
   unpack 29 1 442342752,
   unpack 25 1 7788341,
   unpack 27 1 111387552,
   unpack 65 1 10459845299425626,
   unpack 61 1 2045634858578834287,
   unpack 57 1 14665773953748198,
   unpack 54 1 13545716431255350,
   unpack 50 1 114431582577422,
   unpack 47 1 119645044611014,
   unpack 45 1 8622041598657,
   unpack 40 1 1016853691265,
   unpack 37 1 31113519524,
   unpack 33 1 1086396613,
   unpack 34 1 1616665244,
   unpack 32 1 3705123043,
   unpack 33 1 1475332422,
   unpack 32 1 3244330059,
   unpack 30 1 70922697,
   unpack 29 1 530019469,
   unpack 30 1 259179130,
   unpack 28 1 204406266,
   unpack 29 1 124014274,
   unpack 27 1 105102096,
   unpack 28 1 55062915,
   unpack 66 1 16781459824733627616,
   unpack 61 1 2133647345197667649,
   unpack 57 1 19854090398559672,
   unpack 53 1 8853876583677169,
   unpack 50 1 202223702715021,
   unpack 47 1 111029593153967,
   unpack 44 1 3229942219010,
   unpack 40 1 994872450186,
   unpack 35 1 29387067752,
   unpack 34 1 14523530383,
   unpack 29 1 95565016,
   unpack 34 1 13458681554,
   unpack 32 1 523900882,
   unpack 32 1 3982557958,
   unpack 29 1 44331422,
   unpack 30 1 1034531521,
   unpack 29 1 5367048,
   unpack 29 1 518170467,
   unpack 28 1 53780475,
   unpack 28 1 228898291,
   unpack 28 1 32981559,
   unpack 28 1 259336586,
   unpack 67 1 17552284698702256912,
   unpack 61 1 2178435096614407734,
   unpack 57 1 8853858958539474,
   unpack 53 1 7918343061128156,
   unpack 50 1 226683414173619,
   unpack 47 1 105688859159413,
   unpack 44 1 2618611926862,
   unpack 39 1 521751252262,
   unpack 38 1 42883678937,
   unpack 35 1 5501502949,
   unpack 34 1 747699322,
   unpack 33 1 6480091824,
   unpack 33 1 590180084,
   unpack 32 1 3979859249,
   unpack 32 1 1065922863,
   unpack 31 1 1639928312,
   unpack 30 1 29865096,
   unpack 29 1 429710475,
   unpack 29 1 67148151,
   unpack 22 1 3898638,
   unpack 25 1 4213457,
   unpack 26 1 4165164,
   unpack 26 1 1421874,
   unpack 68 1 16294608230381079247,
   unpack 62 1 3762759838700765705,
   unpack 57 1 4172054369713070,
   unpack 53 1 8398433107942036,
   unpack 49 1 79020188509412,
   unpack 47 1 131124612840444,
   unpack 44 1 4388055850016,
   unpack 42 1 3338715265323,
   unpack 37 1 16870961187,
   unpack 36 1 59282179577,
   unpack 32 1 4144265428,
   unpack 34 1 14570408090,
   unpack 33 1 367895063,
   unpack 33 1 7938634235,
   unpack 32 1 360561158,
   unpack 32 1 3465809351,
   unpack 31 1 164475634,
   unpack 30 1 1018695559,
   unpack 29 1 22932644,
   unpack 26 1 51632459,
   unpack 27 1 131791505,
   unpack 29 1 76168213,
   unpack 30 1 916595097,
   unpack 30 1 233098831,
   unpack 69 1 68091154396823130378,
   unpack 63 1 7433160781477351302,
   unpack 58 1 62633997014227005,
   unpack 53 1 8450008841201935,
   unpack 50 1 226826668949481,
   unpack 48 1 231013626169081,
   unpack 44 1 1210829193355,
   unpack 43 1 6869952675291,
   unpack 39 1 83920348423,
   unpack 37 1 117050229343,
   unpack 33 1 1286424339,
   unpack 33 1 7782592910,
   unpack 34 1 3007777044,
   unpack 34 1 13408062606,
   unpack 33 1 853968690,
   unpack 33 1 6563139415,
   unpack 32 1 202725380,
   unpack 32 1 3355692696,
   unpack 32 1 1045937534,
   unpack 31 1 1646430115,
   unpack 31 1 484999331,
   unpack 30 1 964064211,
   unpack 30 1 77066680,
   unpack 29 1 427019594,
   unpack 28 1 230965953,
   unpack 70 1 221663296833205663712,
   unpack 64 1 14427549604820839981,
   unpack 59 1 126720506068181131,
   unpack 54 1 16793603033021443,
   unpack 51 1 234952027483503,
   unpack 48 1 280523407301620,
   unpack 46 1 12664579456135,
   unpack 44 1 14119596162045,
   unpack 41 1 347811710920,
   unpack 39 1 437429342367,
   unpack 36 1 16983002645,
   unpack 31 1 22345948,
   unpack 31 1 204485467,
   unpack 33 1 6499626254,
   unpack 33 1 1998210325,
   unpack 32 1 4039161005,
   unpack 32 1 578412380,
   unpack 31 1 1685932456,
   unpack 31 1 324991297,
   unpack 31 1 1640853767,
   unpack 28 1 13770063,
   unpack 27 1 118353686,
   unpack 27 1 133372616,
   unpack 29 1 532026587,
   unpack 32 1 1020398190,
   unpack 31 1 2041136031,
   unpack 71 1 524233169698627748287,
   unpack 65 1 27797312266664221446,
   unpack 60 1 198053492600305226,
   unpack 56 1 67699407885368328,
   unpack 53 1 806289586257896,
   unpack 50 1 934918575471446,
   unpack 48 1 68857280910255,
   unpack 46 1 53548981726917,
   unpack 43 1 950551633860,
   unpack 41 1 1939970548540,
   unpack 39 1 86062087283,
   unpack 37 1 114280500189,
   unpack 34 1 4201151823,
   unpack 34 1 129773408,
   unpack 31 1 2074063183,
   unpack 34 1 13674904057,
   unpack 34 1 1041304129,
   unpack 33 1 8491781470,
   unpack 33 1 1472921401,
   unpack 33 1 7218169830,
   unpack 33 1 1489251371,
   unpack 34 1 13357632339,
   unpack 34 1 4238674112,
   unpack 30 1 895413628,
   unpack 34 1 13078873320,
   unpack 29 1 423371115,
   unpack 35 1 5088200064,
   unpack 70 1 71032414383925404343,
   unpack 66 1 61460073057741672257,
   unpack 62 1 982400013909762813,
   unpack 58 1 280285891423570106,
   unpack 55 1 179181882126974,
   unpack 52 1 4175323219757507,
   unpack 49 1 3346464015534,
   unpack 48 1 218760573884018,
   unpack 46 1 15046306985808,
   unpack 43 1 8704082589421,
   unpack 41 1 17737725237,
   unpack 40 1 934169656721,
   unpack 38 1 40542554356,
   unpack 36 1 56908867320,
   unpack 37 1 22903897964,
   unpack 38 1 209789749270,
   unpack 38 1 42621170217,
   unpack 38 1 227269213377,
   unpack 38 1 66295183816,
   unpack 37 1 132278539318,
   unpack 38 1 59567991889,
   unpack 38 1 233233013741,
   unpack 38 1 32266287731,
   unpack 38 1 210087404596,
   unpack 35 1 33360489640,
   unpack 39 1 130955873497,
   unpack 39 1 519212951824,
   unpack 40 1 122036823658,
   unpack 74 1 4547720587060845036240,
   unpack 68 1 242886419462540699037,
   unpack 64 1 3747565214216159448,
   unpack 61 1 1755066649053269114,
   unpack 58 1 50722912343981239,
   unpack 55 1 30071872359420530,
   unpack 52 1 577532658685117,
   unpack 50 1 926651108425270,
   unpack 48 1 28832323802966,
   unpack 46 1 62651868619793,
   unpack 44 1 1902734963208,
   unpack 43 1 7654961289513,
   unpack 43 1 1327890713041,
   unpack 43 1 7241116545225,
   unpack 43 1 1883360064712,
   unpack 42 1 4357161696418,
   unpack 42 1 177877211963,
   unpack 42 1 4188785847740,
   unpack 42 1 252373716729,
   unpack 42 1 4092867243159,
   unpack 42 1 466411347038,
   unpack 42 1 3764407278641,
   unpack 42 1 503982594032,
   unpack 42 1 4177353884430,
   unpack 43 1 2197871782133,
   unpack 43 1 6740831832718,
   unpack 43 1 2032222646227,
   unpack 43 1 6829556496065,
   unpack 43 1 885122982243]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 29 46 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 29 46 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 29 46 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 29 46 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 29 46 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 29 46 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 29 46 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 29 46 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 29 46 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 29 46 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 29 46 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 29 46 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 29 46 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 29 46 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 29 46 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 29 46 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 29 46 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 29 46 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 29 46 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 29 46 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 29 46 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 29 46 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 29 46 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 29 46 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 29 46 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 29 46 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 29 46 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 29 46 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 29 46 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 29 46 d t 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 29 46 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29

end FermionOffset.Pt29s46

namespace FermionOffset.Pt29s47

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 111 1 2298074214633706907132624082305024

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 105 1 1099375004841706990429983717124,
   unpack 100 1 217157110565292807942805430329,
   unpack 94 1 17391873640184184745253918440,
   unpack 97 1 33695257776518055546676688777,
   unpack 89 1 109286094495226860909655428,
   unpack 86 1 7510405807305977946118525,
   unpack 91 1 602783979518062536337690710,
   unpack 87 1 117122339569073650816988715,
   unpack 82 1 675040953969384567057662,
   unpack 77 1 122803348429680239039338,
   unpack 90 1 172362004943761182886790153,
   unpack 83 1 7823785137923963045101016,
   unpack 79 1 10819270181693394693332,
   unpack 70 1 158664862443962903607,
   unpack 70 1 279397592915116197869,
   unpack 87 1 33437776863569543404507071,
   unpack 81 1 2226139145669847399366728,
   unpack 74 1 2136572755643824535323,
   unpack 72 1 4399042224983978377566,
   unpack 69 1 503924515603654684063,
   unpack 66 1 68100908067728729297,
   unpack 84 1 3678875081523784846364205,
   unpack 78 1 247122560386724614333915,
   unpack 73 1 1017264352952790813476,
   unpack 68 1 47993301590277617163,
   unpack 65 1 8031665232071584908,
   unpack 62 1 4532611102014813048,
   unpack 60 1 220087601368408957,
   unpack 81 1 153110888033201874642981,
   unpack 76 1 57809564856789802267191,
   unpack 70 1 982540313355632440060,
   unpack 66 1 71927777040787330349,
   unpack 61 1 2035828255308025419,
   unpack 61 1 1948865538794912746,
   unpack 53 1 227367149922330,
   unpack 55 1 36001958207915375,
   unpack 79 1 4454103919314427343637,
   unpack 70 1 1004005063568792329370,
   unpack 65 1 4163082196194799368,
   unpack 61 1 16963113911322517,
   unpack 61 1 258393354047532115,
   unpack 55 1 2582558492728902,
   unpack 56 1 11662866991287471,
   unpack 51 1 61408049827855,
   unpack 51 1 201747356625174,
   unpack 77 1 25970210029257515855443,
   unpack 70 1 1021233003479480225233,
   unpack 65 1 32202300335046668501,
   unpack 62 1 3475718260539033189,
   unpack 56 1 65190644158602677,
   unpack 56 1 57998311176895411,
   unpack 50 1 207425996215853,
   unpack 51 1 1949774841691705,
   unpack 45 1 4113418235221,
   unpack 47 1 118728867724362,
   unpack 76 1 17755607833170059375192,
   unpack 67 1 12477977743976373254,
   unpack 64 1 3333088713110124707,
   unpack 59 1 136736499128502879,
   unpack 57 1 35836818751484836,
   unpack 52 1 994024445174162,
   unpack 52 1 772627063469793,
   unpack 46 1 56785189569794,
   unpack 47 1 5902984482025,
   unpack 43 1 7191853376685,
   unpack 43 1 1238720230558,
   unpack 74 1 2713618717957349729588,
   unpack 66 1 58377312148521430891,
   unpack 60 1 78009880444671765,
   unpack 59 1 489268825378991261,
   unpack 55 1 33898468519324955,
   unpack 53 1 7954380357284069,
   unpack 46 1 17220354541006,
   unpack 48 1 259734882636399,
   unpack 44 1 1214945760502,
   unpack 43 1 8387240997240,
   unpack 40 1 221028826962,
   unpack 39 1 472850767371,
   unpack 73 1 2109102998182717904087,
   unpack 63 1 8578658189726520867,
   unpack 62 1 546604724929982136,
   unpack 56 1 17235683831591066,
   unpack 54 1 3991560211786461,
   unpack 49 1 520921853706719,
   unpack 49 1 18240071767638,
   unpack 46 1 56747577577917,
   unpack 45 1 7525718565930,
   unpack 38 1 255335522215,
   unpack 40 1 167258707843,
   unpack 35 1 2296098511,
   unpack 37 1 21789136829,
   unpack 71 1 552224606396217430810,
   unpack 64 1 17335038047572819682,
   unpack 59 1 2419212485770994,
   unpack 57 1 116514815614580671,
   unpack 49 1 539893750794029,
   unpack 51 1 1931542110551016,
   unpack 48 1 68163140123966,
   unpack 46 1 62451324183196,
   unpack 43 1 2017508752377,
   unpack 40 1 1038580837350,
   unpack 36 1 10489162480,
   unpack 37 1 112930527514,
   unpack 33 1 1921170634,
   unpack 35 1 26310282526,
   unpack 69 1 58129184243545510877,
   unpack 64 1 14799976069089005357,
   unpack 60 1 210943213280867078,
   unpack 55 1 27770260149659863,
   unpack 53 1 1968880406821291,
   unpack 50 1 945216778746472,
   unpack 48 1 67505240108557,
   unpack 45 1 29430534840970,
   unpack 42 1 598440279378,
   unpack 37 1 137364153190,
   unpack 38 1 67028809278,
   unpack 32 1 3695343781,
   unpack 35 1 7286007921,
   unpack 31 1 1857976271,
   unpack 33 1 1828661151,
   unpack 68 1 60328808932505431393,
   unpack 63 1 7988292104543919406,
   unpack 59 1 125932232321216347,
   unpack 55 1 32363183564697704,
   unpack 52 1 736240853089811,
   unpack 50 1 883579892459271,
   unpack 47 1 25469987808225,
   unpack 44 1 16733880366507,
   unpack 40 1 65727603490,
   unpack 38 1 243544287283,
   unpack 35 1 7199448951,
   unpack 35 1 27546444650,
   unpack 32 1 495434915,
   unpack 33 1 7502410333,
   unpack 28 1 213034963,
   unpack 31 1 1968363655,
   unpack 66 1 9126822805912169788,
   unpack 62 1 4205755189732755734,
   unpack 58 1 41045596264945625,
   unpack 54 1 17347952167884776,
   unpack 52 1 918600586775060,
   unpack 49 1 503405498460215,
   unpack 46 1 488190122199,
   unpack 44 1 13686322405232,
   unpack 40 1 99793728651,
   unpack 36 1 56671787579,
   unpack 36 1 15997210773,
   unpack 29 1 487878343,
   unpack 33 1 11935987,
   unpack 31 1 1727208998,
   unpack 31 1 23730800,
   unpack 27 1 108089830,
   unpack 30 1 226874321,
   unpack 66 1 12991603758498630419,
   unpack 62 1 3700796865506501683,
   unpack 57 1 3126594623477369,
   unpack 54 1 15401692168288659,
   unpack 51 1 80515700426204,
   unpack 49 1 435684514866595,
   unpack 46 1 9066929403991,
   unpack 43 1 7846056440993,
   unpack 40 1 263994673449,
   unpack 37 1 121991458496,
   unpack 32 1 3447922417,
   unpack 34 1 14947358066,
   unpack 29 1 94929174,
   unpack 32 1 4220416984,
   unpack 28 1 209350858,
   unpack 31 1 1615145080,
   unpack 26 1 55119256,
   unpack 29 1 470552762,
   unpack 66 1 16816683932316255533,
   unpack 61 1 2231909319649554821,
   unpack 57 1 25745557329978251,
   unpack 54 1 14685026747582132,
   unpack 51 1 343241197792108,
   unpack 48 1 247494723480826,
   unpack 46 1 16669821999947,
   unpack 42 1 4062433529163,
   unpack 39 1 14202699724,
   unpack 34 1 14354528460,
   unpack 35 1 6094468410,
   unpack 29 1 471806445,
   unpack 33 1 1982598806,
   unpack 31 1 1717009018,
   unpack 30 1 40912407,
   unpack 27 1 111296511,
   unpack 29 1 67247590,
   unpack 25 1 31840483,
   unpack 28 1 15397966,
   unpack 65 1 4960478737318628545,
   unpack 61 1 2024594502179962679,
   unpack 57 1 22325050230069143,
   unpack 53 1 8891240819145342,
   unpack 51 1 545078559695511,
   unpack 48 1 219429162643780,
   unpack 45 1 6458047110669,
   unpack 42 1 3307048244377,
   unpack 37 1 25574577719,
   unpack 36 1 52569120358,
   unpack 32 1 3771802334,
   unpack 33 1 8117108287,
   unpack 31 1 52651652,
   unpack 32 1 3456724714,
   unpack 25 1 2004796,
   unpack 30 1 835506892,
   unpack 27 1 23043523,
   unpack 28 1 249514712,
   unpack 25 1 569485,
   unpack 27 1 117342253,
   unpack 66 1 13117842726977746034,
   unpack 61 1 1983633001683311546,
   unpack 57 1 23268285332770167,
   unpack 53 1 8271080304200581,
   unpack 50 1 131717358021827,
   unpack 47 1 118347603486011,
   unpack 44 1 1094160157009,
   unpack 40 1 839480756939,
   unpack 37 1 33803344247,
   unpack 34 1 724868390,
   unpack 34 1 2551298819,
   unpack 31 1 1851089117,
   unpack 33 1 2003612867,
   unpack 31 1 1797350414,
   unpack 30 1 99526273,
   unpack 29 1 439099834,
   unpack 29 1 27752426,
   unpack 27 1 111573505,
   unpack 28 1 11747321,
   unpack 26 1 62530263,
   unpack 28 1 43278792,
   unpack 66 1 9941971264411709805,
   unpack 61 1 2077677313383432810,
   unpack 57 1 33811929416228160,
   unpack 53 1 7818644011554311,
   unpack 49 1 32439873851997,
   unpack 47 1 107149608939881,
   unpack 43 1 86899411482,
   unpack 40 1 844142914980,
   unpack 33 1 6919229786,
   unpack 34 1 13401872677,
   unpack 31 1 1936212861,
   unpack 33 1 8048714150,
   unpack 32 1 822674012,
   unpack 32 1 3513021920,
   unpack 29 1 19780047,
   unpack 30 1 955926318,
   unpack 29 1 60067507,
   unpack 29 1 473756821,
   unpack 28 1 59049076,
   unpack 28 1 210856520,
   unpack 27 1 15968695,
   unpack 28 1 234967110,
   unpack 67 1 11416513947607330085,
   unpack 61 1 2140578662575018980,
   unpack 57 1 28839916744489174,
   unpack 52 1 4254565583958480,
   unpack 49 1 68453103773932,
   unpack 46 1 60090738989719,
   unpack 43 1 463415243931,
   unpack 39 1 533643763907,
   unpack 37 1 10326200833,
   unpack 34 1 2341676801,
   unpack 34 1 2529093568,
   unpack 32 1 3603833479,
   unpack 33 1 1418702909,
   unpack 32 1 3474111961,
   unpack 31 1 224705438,
   unpack 30 1 963895568,
   unpack 30 1 143759526,
   unpack 28 1 228962054,
   unpack 29 1 128068395,
   unpack 24 1 791832,
   unpack 25 1 7472986,
   unpack 27 1 14613593,
   unpack 20 1 165361,
   unpack 68 1 23234155938101348834,
   unpack 62 1 3607108985686382223,
   unpack 57 1 28846549135833459,
   unpack 53 1 6934136275322559,
   unpack 49 1 134650422889103,
   unpack 47 1 108879161550158,
   unpack 43 1 1947129083821,
   unpack 41 1 1984806998627,
   unpack 36 1 8310211791,
   unpack 36 1 56050967144,
   unpack 32 1 3458117124,
   unpack 33 1 8518939134,
   unpack 33 1 1429483574,
   unpack 33 1 6794005721,
   unpack 32 1 805203900,
   unpack 31 1 2000584802,
   unpack 31 1 463354688,
   unpack 30 1 869426990,
   unpack 28 1 1774767,
   unpack 25 1 7491358,
   unpack 28 1 219653010,
   unpack 28 1 7822165,
   unpack 29 1 513644469,
   unpack 29 1 38258350,
   unpack 69 1 104344106458219304820,
   unpack 62 1 4569579538499767380,
   unpack 57 1 14996689694662420,
   unpack 53 1 7349085768867454,
   unpack 49 1 12548415369454,
   unpack 47 1 131552572221187,
   unpack 44 1 4344416269209,
   unpack 42 1 3888425103250,
   unpack 39 1 104529014356,
   unpack 37 1 103438783007,
   unpack 32 1 661141448,
   unpack 31 1 1730724006,
   unpack 33 1 1245228191,
   unpack 33 1 6625879195,
   unpack 32 1 218474416,
   unpack 32 1 3302133881,
   unpack 31 1 41938528,
   unpack 31 1 1681139902,
   unpack 31 1 459657642,
   unpack 30 1 865880480,
   unpack 30 1 180225318,
   unpack 29 1 502754406,
   unpack 30 1 196471947,
   unpack 29 1 485459759,
   unpack 27 1 13481466,
   unpack 69 1 20168445297993019841,
   unpack 63 1 8597604586523592269,
   unpack 59 1 135511847330894258,
   unpack 54 1 14881902062509189,
   unpack 51 1 293672568708987,
   unpack 48 1 247369813765518,
   unpack 46 1 16140467813582,
   unpack 43 1 8033266453020,
   unpack 41 1 527143925733,
   unpack 38 1 273955200449,
   unpack 32 1 47350777,
   unpack 31 1 510733878,
   unpack 30 1 159905901,
   unpack 29 1 497516780,
   unpack 31 1 443120995,
   unpack 31 1 2021970386,
   unpack 31 1 396733711,
   unpack 28 1 231297836,
   unpack 29 1 1993809,
   unpack 30 1 812431749,
   unpack 28 1 14412085,
   unpack 19 1 464196,
   unpack 28 1 64039408,
   unpack 30 1 878678673,
   unpack 31 1 408188122,
   unpack 30 1 878471027,
   unpack 70 1 133151310400183611825,
   unpack 64 1 16642193051826848596,
   unpack 60 1 178341568138181997,
   unpack 56 1 66863522554006593,
   unpack 53 1 1446224837280995,
   unpack 50 1 875414012474756,
   unpack 47 1 10757114748244,
   unpack 45 1 30386518391785,
   unpack 43 1 2024350049720,
   unpack 41 1 1708067765347,
   unpack 38 1 17776850498,
   unpack 36 1 63849824718,
   unpack 34 1 1915999007,
   unpack 34 1 4176604134,
   unpack 29 1 23946305,
   unpack 34 1 15303992731,
   unpack 34 1 805998295,
   unpack 34 1 13261681141,
   unpack 33 1 316422825,
   unpack 34 1 13156053101,
   unpack 34 1 3663116465,
   unpack 34 1 14314571866,
   unpack 34 1 3848855543,
   unpack 33 1 7360088833,
   unpack 32 1 138681036,
   unpack 33 1 7328984245,
   unpack 35 1 8006352984,
   unpack 70 1 130915761866296008324,
   unpack 66 1 57591816350711711119,
   unpack 62 1 1000501328528080592,
   unpack 58 1 278667577541366345,
   unpack 55 1 2968176063550242,
   unpack 52 1 3653640250450883,
   unpack 49 1 98217930528522,
   unpack 47 1 125758192901516,
   unpack 45 1 3197176928622,
   unpack 43 1 7230401287169,
   unpack 41 1 396806413694,
   unpack 39 1 486594161714,
   unpack 37 1 24771718090,
   unpack 36 1 59212320043,
   unpack 37 1 19638955834,
   unpack 38 1 209968187295,
   unpack 38 1 56111662408,
   unpack 38 1 209999057951,
   unpack 37 1 8143900882,
   unpack 37 1 127909286383,
   unpack 38 1 65429383477,
   unpack 38 1 219987546058,
   unpack 38 1 63300014859,
   unpack 37 1 120756502758,
   unpack 36 1 1703834655,
   unpack 35 1 28120807117,
   unpack 37 1 22026091433,
   unpack 40 1 1031838092647,
   unpack 73 1 1481900375522213335918,
   unpack 68 1 223342212905952169683,
   unpack 64 1 4274791053571019497,
   unpack 60 1 1149807453658942464,
   unpack 58 1 67851224572819898,
   unpack 54 1 17888649496388719,
   unpack 51 1 49689016144486,
   unpack 49 1 533836245840336,
   unpack 48 1 54918731770951,
   unpack 46 1 53137776044923,
   unpack 43 1 862769299843,
   unpack 42 1 4009161091339,
   unpack 42 1 354938174326,
   unpack 42 1 3999389872760,
   unpack 42 1 582262372800,
   unpack 42 1 3608001279998,
   unpack 42 1 935292187357,
   unpack 42 1 3423683451490,
   unpack 42 1 980221332407,
   unpack 42 1 3362177146235,
   unpack 41 1 13402514433,
   unpack 41 1 2108704701944,
   unpack 41 1 146390458273,
   unpack 41 1 2062251508643,
   unpack 42 1 1066899088260,
   unpack 42 1 3587064658646,
   unpack 42 1 514852822548,
   unpack 42 1 3845731407037,
   unpack 39 1 455049861709]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 29 47 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 29 47 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 29 47 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 29 47 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 29 47 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 29 47 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 29 47 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 29 47 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 29 47 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 29 47 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 29 47 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 29 47 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 29 47 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 29 47 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 29 47 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 29 47 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 29 47 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 29 47 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 29 47 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 29 47 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 29 47 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 29 47 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 29 47 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 29 47 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 29 47 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 29 47 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 29 47 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 29 47 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 29 47 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 29 47 d t 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 29 47 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29

end FermionOffset.Pt29s47

namespace FermionOffset.Pt29s48

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 114 1 20384593717069655257060992658440192

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 109 1 135845891882253398719565148702743,
   unpack 103 1 945203983238285957165465226924,
   unpack 97 1 158032789303519762647517506573,
   unpack 100 1 127700501149506848809709714370,
   unpack 93 1 2428823196276757408987145897,
   unpack 89 1 19874016966391822536366927,
   unpack 94 1 2363001734120872090905763283,
   unpack 90 1 1027521743879289890262287783,
   unpack 85 1 4734310519603083402758000,
   unpack 80 1 1126660229063864184320150,
   unpack 93 1 1373518822281048395355003817,
   unpack 86 1 72079166567440287656285904,
   unpack 83 1 2061240596929212649466914,
   unpack 76 1 65634590552428748435380,
   unpack 73 1 1804645289174139139093,
   unpack 90 1 196080166243769051709179518,
   unpack 84 1 19182609069768849862539104,
   unpack 78 1 66447541569321266270899,
   unpack 76 1 60823855268298812671386,
   unpack 72 1 4618734409986171819634,
   unpack 69 1 571127398681019134094,
   unpack 87 1 14605757929369146685049529,
   unpack 81 1 1832343552785649863046089,
   unpack 77 1 35575696895208147904366,
   unpack 71 1 129290103042964788156,
   unpack 67 1 4857337891551947976,
   unpack 65 1 33485689644146327457,
   unpack 63 1 1682169286977628793,
   unpack 85 1 8042242942829533894970364,
   unpack 79 1 501282014132714608967587,
   unpack 73 1 8780682930814899303361,
   unpack 70 1 1015624577803355329213,
   unpack 66 1 63070482702143433481,
   unpack 64 1 15499015068913983353,
   unpack 56 1 70998678024118103,
   unpack 59 1 456281206803733960,
   unpack 83 1 1572994288363049570485765,
   unpack 74 1 14812992108798122205239,
   unpack 70 1 250248320552928786973,
   unpack 65 1 632469498967680109,
   unpack 64 1 3293701933283438669,
   unpack 60 1 105403212730056308,
   unpack 59 1 29792868317749848,
   unpack 55 1 131050355506060,
   unpack 55 1 6925774101755623,
   unpack 80 1 58771062326543602666089,
   unpack 73 1 8258289315779972030199,
   unpack 69 1 477986731337483822525,
   unpack 65 1 35708911655167316342,
   unpack 62 1 3629461251251475953,
   unpack 59 1 552081961832392534,
   unpack 55 1 27370041994767455,
   unpack 54 1 16790827093539903,
   unpack 49 1 88828353981295,
   unpack 50 1 946174475868792,
   unpack 79 1 146401443039065912491348,
   unpack 71 1 576955131174131336755,
   unpack 67 1 21936045002576582283,
   unpack 62 1 937829715669319228,
   unpack 59 1 43219601401872942,
   unpack 55 1 6937773078760568,
   unpack 55 1 6039139720649826,
   unpack 47 1 19852472770557,
   unpack 50 1 48874226453034,
   unpack 46 1 52903677618423,
   unpack 46 1 16821852760791,
   unpack 77 1 32555869799226682128226,
   unpack 69 1 559554554899715801874,
   unpack 62 1 53979428966464577,
   unpack 62 1 3866885522091763285,
   unpack 59 1 438596367416187237,
   unpack 56 1 67705176626831899,
   unpack 49 1 523207412896209,
   unpack 51 1 1955837619330918,
   unpack 48 1 62221649545445,
   unpack 45 1 32688438513455,
   unpack 43 1 778854305241,
   unpack 41 1 1867716997132,
   unpack 75 1 3300231825934275823497,
   unpack 67 1 119975482124207498589,
   unpack 65 1 6177520573116555323,
   unpack 58 1 31736160722404429,
   unpack 56 1 1053547540705962,
   unpack 53 1 7301490060967682,
   unpack 52 1 607379319174680,
   unpack 49 1 499066794498664,
   unpack 47 1 17270903736339,
   unpack 42 1 4391429053442,
   unpack 43 1 1876434710786,
   unpack 39 1 71852077738,
   unpack 40 1 178390371145,
   unpack 73 1 1144249450210281434168,
   unpack 67 1 132924345686706570091,
   unpack 62 1 763976763349726170,
   unpack 59 1 538846807437485190,
   unpack 55 1 7573600923738483,
   unpack 54 1 14155029946145952,
   unpack 51 1 440819540913273,
   unpack 49 1 472968968220465,
   unpack 45 1 809707222909,
   unpack 44 1 13225031193580,
   unpack 39 1 95062765470,
   unpack 40 1 883758062141,
   unpack 36 1 9478831790,
   unpack 37 1 131759936911,
   unpack 72 1 269231512118327551353,
   unpack 67 1 112230173202994388832,
   unpack 63 1 1570506676215460162,
   unpack 57 1 127618138383799703,
   unpack 56 1 14681580643480239,
   unpack 53 1 7790216598551990,
   unpack 51 1 554650335532437,
   unpack 48 1 238895340288072,
   unpack 45 1 6366958327807,
   unpack 42 1 3431337655353,
   unpack 41 1 463757725594,
   unpack 36 1 6998580589,
   unpack 38 1 28342070393,
   unpack 35 1 2525443330,
   unpack 36 1 13747869875,
   unpack 71 1 396714843096017540481,
   unpack 66 1 64982164579577794383,
   unpack 61 1 26245997351617606,
   unpack 58 1 251540347318940439,
   unpack 55 1 5064912448619141,
   unpack 53 1 6849306177085822,
   unpack 50 1 177449447117978,
   unpack 47 1 131208839090450,
   unpack 43 1 907289180069,
   unpack 42 1 3861479648159,
   unpack 37 1 21925744675,
   unpack 38 1 255200667414,
   unpack 33 1 1482871249,
   unpack 36 1 58539782405,
   unpack 33 1 7803970602,
   unpack 34 1 15922137169,
   unpack 70 1 128046527310152800703,
   unpack 65 1 35338035530604672189,
   unpack 61 1 412863973006613664,
   unpack 57 1 140483356682631884,
   unpack 55 1 6557282006679750,
   unpack 52 1 3992603685124986,
   unpack 50 1 235961105250411,
   unpack 47 1 106396995797334,
   unpack 44 1 3948203643247,
   unpack 40 1 945204498715,
   unpack 39 1 55881954846,
   unpack 36 1 16211304761,
   unpack 37 1 20962153711,
   unpack 34 1 2881010192,
   unpack 35 1 7413338258,
   unpack 28 1 11011863,
   unpack 33 1 1534357547,
   unpack 69 1 12006955568300359653,
   unpack 65 1 30935340308503891256,
   unpack 60 1 106462634253422619,
   unpack 57 1 129596811371973726,
   unpack 54 1 184770958242384,
   unpack 52 1 3664887857414436,
   unpack 49 1 56589016977189,
   unpack 46 1 65133225910464,
   unpack 43 1 1920821666444,
   unpack 41 1 1912163299457,
   unpack 37 1 113485009476,
   unpack 38 1 207386595805,
   unpack 34 1 14150529808,
   unpack 35 1 32639798908,
   unpack 32 1 4063262299,
   unpack 33 1 8247231971,
   unpack 28 1 257866022,
   unpack 32 1 3820516390,
   unpack 69 1 11970051060677327760,
   unpack 65 1 28766320142768020797,
   unpack 60 1 235896545748305863,
   unpack 57 1 119711375716122517,
   unpack 54 1 2655966591804005,
   unpack 51 1 2049183018675886,
   unpack 49 1 113180889508962,
   unpack 45 1 29110959239897,
   unpack 43 1 1170766380853,
   unpack 38 1 254657407663,
   unpack 38 1 11060619436,
   unpack 35 1 8459950725,
   unpack 36 1 10393269786,
   unpack 31 1 1619276515,
   unpack 34 1 3650591091,
   unpack 31 1 1637922552,
   unpack 32 1 745713578,
   unpack 30 1 932080234,
   unpack 31 1 157640044,
   unpack 69 1 90617103130049659670,
   unpack 64 1 18427862342383433435,
   unpack 60 1 128423793929780525,
   unpack 57 1 109555103139027027,
   unpack 53 1 204069738037847,
   unpack 51 1 1862235376469304,
   unpack 48 1 46926561120823,
   unpack 45 1 26680256171693,
   unpack 41 1 350914678423,
   unpack 40 1 1004996456639,
   unpack 37 1 118190996810,
   unpack 37 1 114153134138,
   unpack 32 1 3909267563,
   unpack 35 1 28921300002,
   unpack 29 1 507518273,
   unpack 33 1 7231293566,
   unpack 30 1 63076563,
   unpack 32 1 3477469779,
   unpack 29 1 29726967,
   unpack 31 1 1736492706,
   unpack 70 1 241082545567151877259,
   unpack 65 1 27877875581807677393,
   unpack 60 1 154455293037262804,
   unpack 56 1 68738290572819913,
   unpack 53 1 1114710681687841,
   unpack 50 1 1033109961102599,
   unpack 48 1 62690644494925,
   unpack 42 1 3330272821589,
   unpack 42 1 920334045052,
   unpack 39 1 127172226285,
   unpack 38 1 41860167510,
   unpack 35 1 1097057509,
   unpack 36 1 13515355485,
   unpack 33 1 6995705181,
   unpack 33 1 85454833,
   unpack 31 1 2065038103,
   unpack 32 1 430557191,
   unpack 31 1 1681961377,
   unpack 32 1 1018782210,
   unpack 30 1 806231430,
   unpack 31 1 256938775,
   unpack 70 1 203391154210671763308,
   unpack 65 1 29095238758793119963,
   unpack 59 1 13969182935119958,
   unpack 56 1 65180073254011055,
   unpack 52 1 711372370420180,
   unpack 50 1 938272791219299,
   unpack 46 1 10052634013442,
   unpack 43 1 8581310222057,
   unpack 40 1 949300330329,
   unpack 39 1 517352577496,
   unpack 37 1 116460288931,
   unpack 37 1 109235394394,
   unpack 33 1 2110337374,
   unpack 35 1 29499990313,
   unpack 31 1 531117421,
   unpack 33 1 7335006061,
   unpack 31 1 127344988,
   unpack 32 1 3640816890,
   unpack 30 1 96612904,
   unpack 31 1 1837627956,
   unpack 30 1 238124435,
   unpack 31 1 1919635833,
   unpack 71 1 522479424020018884214,
   unpack 65 1 28768492251210608925,
   unpack 60 1 215126977593826353,
   unpack 55 1 30695659818876780,
   unpack 52 1 912169741129981,
   unpack 49 1 488134458782902,
   unpack 46 1 8222818819626,
   unpack 42 1 3719522426689,
   unpack 41 1 277412390565,
   unpack 38 1 54299016354,
   unpack 37 1 1751423761,
   unpack 32 1 3413362629,
   unpack 36 1 12661054558,
   unpack 34 1 17056899126,
   unpack 34 1 2145223343,
   unpack 33 1 7099190415,
   unpack 33 1 2077248198,
   unpack 31 1 1974333757,
   unpack 31 1 168505984,
   unpack 27 1 24794392,
   unpack 29 1 65407536,
   unpack 29 1 100221881,
   unpack 28 1 11599754,
   unpack 71 1 144020148448346737778,
   unpack 65 1 28613343621062231090,
   unpack 60 1 98722056404467545,
   unpack 55 1 27667332452601343,
   unpack 52 1 998112491723196,
   unpack 49 1 514203538223582,
   unpack 46 1 14211262330771,
   unpack 44 1 15149316024428,
   unpack 40 1 230193686451,
   unpack 39 1 537752714167,
   unpack 37 1 113312387505,
   unpack 36 1 66140757678,
   unpack 34 1 287345169,
   unpack 36 1 51887310688,
   unpack 34 1 1930264501,
   unpack 34 1 14742601499,
   unpack 33 1 1196225689,
   unpack 33 1 6555996734,
   unpack 31 1 413776082,
   unpack 28 1 203065273,
   unpack 32 1 3231973175,
   unpack 32 1 937586220,
   unpack 32 1 4264627535,
   unpack 32 1 7425278,
   unpack 72 1 932714890176077830372,
   unpack 65 1 34142809630756064953,
   unpack 61 1 556837238364881992,
   unpack 55 1 34609857582094976,
   unpack 52 1 137695449091421,
   unpack 50 1 854804915105372,
   unpack 47 1 17427416804141,
   unpack 45 1 28269155812573,
   unpack 42 1 174450304689,
   unpack 39 1 462827265249,
   unpack 37 1 19676273227,
   unpack 37 1 27592063391,
   unpack 35 1 2841825829,
   unpack 34 1 16519992868,
   unpack 34 1 679403198,
   unpack 33 1 7885926229,
   unpack 33 1 1459251697,
   unpack 32 1 4102836317,
   unpack 33 1 1929615267,
   unpack 32 1 3690346886,
   unpack 31 1 206832464,
   unpack 32 1 3249568215,
   unpack 32 1 699895551,
   unpack 32 1 3895656191,
   unpack 33 1 6864008099,
   unpack 72 1 708875338261243241881,
   unpack 66 1 69056327616055543642,
   unpack 61 1 18947660458695732,
   unpack 57 1 116171166111870118,
   unpack 54 1 2383315193072524,
   unpack 51 1 1758937470490457,
   unpack 49 1 138359958520571,
   unpack 46 1 65893823910208,
   unpack 43 1 1125259986999,
   unpack 41 1 1849684926486,
   unpack 36 1 14670317203,
   unpack 35 1 34217016248,
   unpack 35 1 25830345754,
   unpack 32 1 3429679726,
   unpack 32 1 55820847,
   unpack 34 1 16467149312,
   unpack 34 1 3413539538,
   unpack 31 1 1928289708,
   unpack 32 1 382234014,
   unpack 33 1 7683341947,
   unpack 33 1 1435163003,
   unpack 32 1 3724267976,
   unpack 30 1 931531505,
   unpack 33 1 7838928937,
   unpack 34 1 161026851,
   unpack 34 1 13244155504,
   unpack 73 1 2090185595072871205765,
   unpack 67 1 137721879748227337382,
   unpack 63 1 1979776354381738401,
   unpack 59 1 491020932563841646,
   unpack 56 1 11101931585618670,
   unpack 52 1 4425701605428035,
   unpack 50 1 167612706815612,
   unpack 48 1 225045060726984,
   unpack 45 1 4374171746512,
   unpack 42 1 3591245871927,
   unpack 41 1 538459152038,
   unpack 40 1 855156844757,
   unpack 37 1 22048190390,
   unpack 29 1 474051594,
   unpack 36 1 2833261897,
   unpack 38 1 208041358792,
   unpack 38 1 64723915549,
   unpack 37 1 120410746249,
   unpack 37 1 19826142647,
   unpack 37 1 124331644977,
   unpack 37 1 6892776446,
   unpack 37 1 124836376158,
   unpack 37 1 15825967744,
   unpack 37 1 113711695947,
   unpack 37 1 19462709855,
   unpack 37 1 120335835129,
   unpack 38 1 36120714061,
   unpack 73 1 1839343860758542554556,
   unpack 69 1 453107111291743234159,
   unpack 65 1 8484053006201333862,
   unpack 61 1 2089318678635896952,
   unpack 58 1 28564043318296205,
   unpack 55 1 28896752311923953,
   unpack 51 1 168838415835048,
   unpack 49 1 554048355626740,
   unpack 48 1 66635412415895,
   unpack 45 1 29478100273659,
   unpack 43 1 1780800482130,
   unpack 41 1 2091379694897,
   unpack 40 1 138508557366,
   unpack 39 1 547236198729,
   unpack 40 1 204736902351,
   unpack 40 1 1030486060513,
   unpack 40 1 78379779226,
   unpack 40 1 1014539440339,
   unpack 40 1 125325958454,
   unpack 40 1 946456647802,
   unpack 40 1 111111233355,
   unpack 40 1 1071867894780,
   unpack 40 1 68808364615,
   unpack 40 1 873596068135,
   unpack 39 1 28904846403,
   unpack 40 1 885692334414,
   unpack 42 1 808181303966,
   unpack 44 1 13914364000301,
   unpack 76 1 13749891178428478724676,
   unpack 71 1 1858827848077836923449,
   unpack 67 1 34552305926591922142,
   unpack 63 1 9127044893665885917,
   unpack 61 1 534890565568136290,
   unpack 57 1 140223502025791145,
   unpack 54 1 1400453504575523,
   unpack 52 1 3674543388652946,
   unpack 50 1 77780457744517,
   unpack 48 1 257239306838957,
   unpack 46 1 13869319154327,
   unpack 45 1 26758677982451,
   unpack 45 1 6071631386204,
   unpack 45 1 27940876788973,
   unpack 45 1 7879024225358,
   unpack 44 1 17582824288154,
   unpack 44 1 1171697193058,
   unpack 44 1 16582598112976,
   unpack 44 1 847871898114,
   unpack 44 1 16081344580062,
   unpack 44 1 2000528057906,
   unpack 44 1 15463085353514,
   unpack 44 1 3181077275203,
   unpack 44 1 14009918433406,
   unpack 44 1 2508427908602,
   unpack 44 1 16935755529004,
   unpack 45 1 7029054834550,
   unpack 44 1 15994715793313,
   unpack 47 1 114434561747611]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 29 48 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 29 48 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 29 48 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 29 48 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 29 48 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 29 48 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 29 48 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 29 48 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 29 48 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 29 48 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 29 48 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 29 48 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 29 48 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 29 48 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 29 48 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 29 48 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 29 48 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 29 48 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 29 48 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 29 48 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 29 48 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 29 48 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 29 48 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 29 48 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 29 48 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 29 48 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 29 48 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 29 48 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 29 48 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 29 48 d t 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 29 48 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29

end FermionOffset.Pt29s48

namespace FermionOffset.Pt29s49

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 114 1 20384593717069655257060992658440192

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 109 1 130754792544955279508043503579045,
   unpack 103 1 1094753446466946587985789445811,
   unpack 98 1 241674747633162622644413595273,
   unpack 100 1 103671628927877275889784083178,
   unpack 92 1 175322024303842473484435501,
   unpack 89 1 79731485848048648138841525,
   unpack 94 1 4664802483206874357483863690,
   unpack 90 1 939177115698725691470151143,
   unpack 85 1 4614179957793219236288698,
   unpack 81 1 1861854652535033713108330,
   unpack 92 1 238384388019973368444391236,
   unpack 87 1 122968512061711936671815114,
   unpack 82 1 311348813606024108604526,
   unpack 77 1 130160411427536657969389,
   unpack 73 1 1327033617965488164773,
   unpack 90 1 204943737275306199689225786,
   unpack 84 1 18650386727404744212679894,
   unpack 78 1 67044631522971222576225,
   unpack 76 1 65131885733986380596182,
   unpack 72 1 4461564277019786361068,
   unpack 69 1 535830276391053349579,
   unpack 88 1 70136601716685655767728286,
   unpack 80 1 993565999622917741294451,
   unpack 77 1 27390256953116600655676,
   unpack 71 1 478142990062225519603,
   unpack 68 1 70234440447760636972,
   unpack 62 1 4451371341164541785,
   unpack 63 1 1558743105943915161,
   unpack 85 1 6606332180287067481311594,
   unpack 79 1 522511111372343922639201,
   unpack 73 1 7540289958685214532225,
   unpack 70 1 1079719515361096862642,
   unpack 67 1 113665279929307945608,
   unpack 64 1 14824787729459340765,
   unpack 57 1 132231163848979687,
   unpack 59 1 442271990074173056,
   unpack 83 1 967534903214412821127788,
   unpack 70 1 1057602372476009140263,
   unpack 71 1 572818683554019859083,
   unpack 66 1 7376779069391006752,
   unpack 64 1 3657538484153889408,
   unpack 61 1 533965926621908303,
   unpack 59 1 15958654686965057,
   unpack 56 1 17993002161018057,
   unpack 55 1 6409121102118445,
   unpack 80 1 88605537309108871338167,
   unpack 73 1 9273178178925588681955,
   unpack 70 1 920418180637000776156,
   unpack 66 1 68427547440771366186,
   unpack 63 1 7348722884664479366,
   unpack 60 1 965287933472856765,
   unpack 55 1 36013126801172938,
   unpack 54 1 17717007596024307,
   unpack 50 1 102418899664707,
   unpack 50 1 848852817956311,
   unpack 78 1 5495971332069634150387,
   unpack 72 1 801680946503647547199,
   unpack 68 1 71500735460516946616,
   unpack 63 1 2291249030006813005,
   unpack 59 1 73188635622154019,
   unpack 54 1 16827801457803154,
   unpack 54 1 481627064077979,
   unpack 51 1 1980914104836821,
   unpack 50 1 234206677771330,
   unpack 46 1 64634330275251,
   unpack 43 1 1129608443679,
   unpack 76 1 15953936630724318054602,
   unpack 70 1 893754172142540308101,
   unpack 61 1 300188286578881724,
   unpack 61 1 2127414791711733091,
   unpack 58 1 236276955867682326,
   unpack 56 1 62057448088830204,
   unpack 51 1 378773621879777,
   unpack 51 1 1799054207174412,
   unpack 48 1 52477366983639,
   unpack 44 1 15049821039852,
   unpack 42 1 814557131068,
   unpack 40 1 958513994691,
   unpack 74 1 3186459140778266207853,
   unpack 68 1 266462799682778053850,
   unpack 64 1 2409602597550076469,
   unpack 58 1 57909620745784615,
   unpack 56 1 8977444701747512,
   unpack 53 1 8883174089632705,
   unpack 51 1 185634866116457,
   unpack 49 1 524698021702554,
   unpack 46 1 964281504602,
   unpack 43 1 6877142008004,
   unpack 42 1 85509200218,
   unpack 40 1 196447669673,
   unpack 40 1 244741888203,
   unpack 72 1 564657315797647081140,
   unpack 67 1 131991924854184938217,
   unpack 61 1 86999784693777986,
   unpack 58 1 274277292539585793,
   unpack 55 1 6328151827434088,
   unpack 53 1 7842048478545375,
   unpack 50 1 24462630888953,
   unpack 48 1 265061382749245,
   unpack 45 1 4876038905325,
   unpack 43 1 8661310521010,
   unpack 37 1 19044299872,
   unpack 39 1 516207668247,
   unpack 35 1 1532198619,
   unpack 37 1 123057438996,
   unpack 71 1 469416345411631126002,
   unpack 67 1 117520665286681061019,
   unpack 62 1 839551667783019251,
   unpack 57 1 124226114835149705,
   unpack 55 1 5204466719838172,
   unpack 53 1 6950033364584145,
   unpack 50 1 163366971176787,
   unpack 47 1 130750061541182,
   unpack 45 1 7060720862657,
   unpack 42 1 3784228191672,
   unpack 40 1 160495009713,
   unpack 36 1 13968380581,
   unpack 38 1 58482655903,
   unpack 35 1 3659625889,
   unpack 35 1 580142730,
   unpack 70 1 244960157741987783427,
   unpack 66 1 59385363839683892574,
   unpack 61 1 389593604086634948,
   unpack 57 1 118835509480461719,
   unpack 55 1 6027662953415429,
   unpack 52 1 3899050643809996,
   unpack 50 1 241845230309404,
   unpack 47 1 114863043263262,
   unpack 44 1 3592029962570,
   unpack 42 1 3911238531179,
   unpack 33 1 6465568877,
   unpack 38 1 226869087064,
   unpack 33 1 6713860495,
   unpack 35 1 33769723865,
   unpack 33 1 8353164482,
   unpack 34 1 15433521789,
   unpack 71 1 535991800175460789629,
   unpack 65 1 30494224784698617722,
   unpack 60 1 153752707898900757,
   unpack 57 1 121543123518748316,
   unpack 55 1 8967834442260971,
   unpack 52 1 3457461888803008,
   unpack 49 1 227652448090,
   unpack 46 1 60679547906120,
   unpack 44 1 2052623383107,
   unpack 40 1 938949222685,
   unpack 39 1 48222710546,
   unpack 36 1 1967894823,
   unpack 37 1 29616501130,
   unpack 34 1 827058244,
   unpack 34 1 1531153775,
   unpack 30 1 959175608,
   unpack 32 1 41624185,
   unpack 70 1 243082911783389277563,
   unpack 65 1 30317979196901978082,
   unpack 60 1 182228690992833411,
   unpack 57 1 124765547411711409,
   unpack 54 1 2818144120499995,
   unpack 51 1 2244245093352544,
   unpack 49 1 112843260229764,
   unpack 46 1 63612975326459,
   unpack 43 1 1554426340538,
   unpack 41 1 1974941739542,
   unpack 37 1 136727792303,
   unpack 37 1 135466692289,
   unpack 35 1 26553016977,
   unpack 35 1 27131702582,
   unpack 32 1 3624195759,
   unpack 33 1 8056405861,
   unpack 30 1 209422737,
   unpack 31 1 2067650739,
   unpack 70 1 88866599730813903612,
   unpack 65 1 29219577882863808996,
   unpack 60 1 130589607609322247,
   unpack 57 1 113729844939224246,
   unpack 54 1 3381269785862778,
   unpack 51 1 1799619949428289,
   unpack 49 1 124735156344941,
   unpack 45 1 30068487572263,
   unpack 43 1 527481294637,
   unpack 37 1 105231206689,
   unpack 39 1 130025133482,
   unpack 36 1 9027696149,
   unpack 36 1 14429061291,
   unpack 33 1 841802316,
   unpack 34 1 3659931297,
   unpack 31 1 1770598798,
   unpack 32 1 239801226,
   unpack 30 1 882819877,
   unpack 32 1 863667184,
   unpack 69 1 21433370285966691954,
   unpack 65 1 28333627522535959386,
   unpack 60 1 150606448427700666,
   unpack 56 1 69923852231176439,
   unpack 53 1 1060912998639774,
   unpack 51 1 1746216864113957,
   unpack 48 1 45065559765037,
   unpack 45 1 30583423694587,
   unpack 41 1 55951114538,
   unpack 40 1 1081387877504,
   unpack 38 1 221662581970,
   unpack 37 1 116016039983,
   unpack 35 1 28419019345,
   unpack 35 1 25982012826,
   unpack 30 1 957453287,
   unpack 33 1 7265246308,
   unpack 30 1 115843750,
   unpack 32 1 3271270943,
   unpack 30 1 248476449,
   unpack 31 1 2046457540,
   unpack 70 1 48386438001959583573,
   unpack 65 1 28385911032736061332,
   unpack 60 1 214392337676690170,
   unpack 56 1 56569103398950928,
   unpack 53 1 2009861762246489,
   unpack 50 1 1003010958309470,
   unpack 48 1 68239418138290,
   unpack 43 1 7090517387612,
   unpack 43 1 2152977708521,
   unpack 39 1 58670145124,
   unpack 38 1 15024413364,
   unpack 36 1 1700997476,
   unpack 36 1 15029178001,
   unpack 32 1 666326772,
   unpack 33 1 379984947,
   unpack 25 1 8198279,
   unpack 32 1 930274511,
   unpack 27 1 103648038,
   unpack 31 1 408812601,
   unpack 25 1 1776003,
   unpack 30 1 45976556,
   unpack 70 1 160262965916187817156,
   unpack 65 1 28212972421887129589,
   unpack 59 1 85739671111843715,
   unpack 55 1 30828622348558912,
   unpack 52 1 603294249032858,
   unpack 50 1 971367971019710,
   unpack 45 1 6637160861408,
   unpack 44 1 17399801018668,
   unpack 41 1 1672190320734,
   unpack 40 1 925882272136,
   unpack 38 1 227257770334,
   unpack 37 1 118307955922,
   unpack 34 1 14547865627,
   unpack 35 1 26892097756,
   unpack 31 1 1824312611,
   unpack 33 1 6454894279,
   unpack 24 1 14189678,
   unpack 31 1 1849957022,
   unpack 27 1 18857378,
   unpack 30 1 1045862070,
   unpack 26 1 56987280,
   unpack 30 1 972424101,
   unpack 71 1 464007329053359600675,
   unpack 64 1 16540094088260304782,
   unpack 58 1 14331113668261936,
   unpack 54 1 15665639997461048,
   unpack 52 1 549881583202886,
   unpack 49 1 452669376632882,
   unpack 46 1 8849350818927,
   unpack 42 1 3822881202173,
   unpack 42 1 1000595015198,
   unpack 39 1 54636298815,
   unpack 38 1 39636934881,
   unpack 36 1 12152726909,
   unpack 36 1 16828226009,
   unpack 28 1 44424619,
   unpack 33 1 165489971,
   unpack 31 1 1630315809,
   unpack 32 1 802752634,
   unpack 30 1 866059732,
   unpack 31 1 360894248,
   unpack 27 1 124131146,
   unpack 30 1 211850878,
   unpack 28 1 18327030,
   unpack 27 1 15306041,
   unpack 71 1 553344090014271948178,
   unpack 63 1 9045393306516230693,
   unpack 59 1 113048805178927327,
   unpack 54 1 16584941636799599,
   unpack 52 1 850719283257619,
   unpack 49 1 426547302177919,
   unpack 46 1 11493466113322,
   unpack 44 1 15279935358082,
   unpack 40 1 263460841721,
   unpack 40 1 908585630888,
   unpack 38 1 228367824363,
   unpack 36 1 64111660164,
   unpack 35 1 26500576186,
   unpack 35 1 27555859530,
   unpack 32 1 445820908,
   unpack 33 1 7261069876,
   unpack 30 1 37772546,
   unpack 31 1 2045271543,
   unpack 30 1 175994610,
   unpack 30 1 919120021,
   unpack 30 1 820490639,
   unpack 30 1 61865811,
   unpack 30 1 1038388423,
   unpack 30 1 82925524,
   unpack 71 1 216081042183345615978,
   unpack 64 1 15160025624745480310,
   unpack 59 1 54468589104852255,
   unpack 55 1 32094434541238437,
   unpack 52 1 44031821326170,
   unpack 48 1 246498908478043,
   unpack 47 1 856034062860,
   unpack 43 1 6934109524586,
   unpack 43 1 1389340323063,
   unpack 37 1 27669327283,
   unpack 38 1 42731053754,
   unpack 37 1 17305487462,
   unpack 35 1 8044167095,
   unpack 33 1 7036253511,
   unpack 34 1 2984847524,
   unpack 32 1 3851401433,
   unpack 32 1 416709513,
   unpack 32 1 3694563650,
   unpack 32 1 77427061,
   unpack 32 1 3651039914,
   unpack 32 1 993798782,
   unpack 32 1 3643739134,
   unpack 32 1 101073922,
   unpack 32 1 3841301544,
   unpack 31 1 1674629253,
   unpack 71 1 292356748045982528655,
   unpack 65 1 33233582768599676342,
   unpack 60 1 227023336102137016,
   unpack 56 1 69039445596343102,
   unpack 53 1 38315414259482,
   unpack 50 1 1049919480347767,
   unpack 48 1 40410117400803,
   unpack 46 1 57675279917701,
   unpack 42 1 401325944631,
   unpack 41 1 1782664655709,
   unpack 37 1 15662020927,
   unpack 37 1 112735135009,
   unpack 36 1 52247717679,
   unpack 33 1 6578989283,
   unpack 34 1 4208765373,
   unpack 35 1 28338623610,
   unpack 34 1 1474274363,
   unpack 34 1 13168456354,
   unpack 34 1 3695748189,
   unpack 34 1 15647010847,
   unpack 34 1 2124884833,
   unpack 34 1 14405342371,
   unpack 33 1 755440269,
   unpack 34 1 13997362460,
   unpack 35 1 4946452191,
   unpack 35 1 28295007779,
   unpack 71 1 467687645723937209785,
   unpack 66 1 63662108900677831492,
   unpack 62 1 1075429667468664536,
   unpack 58 1 256237148641738011,
   unpack 55 1 2359160490706099,
   unpack 52 1 3904119695012633,
   unpack 49 1 45434840649755,
   unpack 47 1 119411937914528,
   unpack 44 1 3171646558781,
   unpack 40 1 244372834392,
   unpack 40 1 145446223686,
   unpack 39 1 479509901035,
   unpack 36 1 3212184500,
   unpack 33 1 6532194693,
   unpack 36 1 6530549904,
   unpack 37 1 109856509049,
   unpack 37 1 26994855697,
   unpack 36 1 66824992597,
   unpack 36 1 1753347391,
   unpack 37 1 104741915979,
   unpack 36 1 57826931,
   unpack 37 1 103646684187,
   unpack 37 1 33136665745,
   unpack 36 1 61860802444,
   unpack 36 1 453391588,
   unpack 36 1 68676683001,
   unpack 36 1 10396767637,
   unpack 72 1 1037166520075916379353,
   unpack 68 1 228689890520532996448,
   unpack 64 1 3238816930625202256,
   unpack 61 1 1802150202934697449,
   unpack 58 1 59651768608394084,
   unpack 55 1 27091792616100856,
   unpack 51 1 335532110701311,
   unpack 48 1 247251565554501,
   unpack 46 1 9477347433285,
   unpack 43 1 8310421642749,
   unpack 40 1 214850632101,
   unpack 40 1 1030435743257,
   unpack 40 1 167410935954,
   unpack 39 1 470716285354,
   unpack 39 1 90094733116,
   unpack 39 1 503062661004,
   unpack 39 1 38353011349,
   unpack 39 1 493401243346,
   unpack 39 1 63043863852,
   unpack 39 1 494555742278,
   unpack 39 1 50170548431,
   unpack 39 1 512069190589,
   unpack 39 1 29748460306,
   unpack 39 1 455220876506,
   unpack 38 1 65654791866,
   unpack 39 1 538155196412,
   unpack 41 1 103082336575,
   unpack 42 1 3382365718202,
   unpack 76 1 4434984791549944579378,
   unpack 71 1 1799516805761679712768,
   unpack 66 1 3476019657400000306,
   unpack 63 1 8766847836789046571,
   unpack 60 1 35691387354241749,
   unpack 57 1 126674436866786739,
   unpack 54 1 2296849894912521,
   unpack 50 1 1048996199846103,
   unpack 49 1 12255218119715,
   unpack 48 1 222663979354532,
   unpack 46 1 17357134860358,
   unpack 44 1 16999514584559,
   unpack 45 1 8560833771332,
   unpack 44 1 15681455002354,
   unpack 44 1 3339944074855,
   unpack 44 1 13583735658442,
   unpack 44 1 4145931771065,
   unpack 44 1 13564906896161,
   unpack 44 1 3945140449540,
   unpack 44 1 13629476048343,
   unpack 44 1 4027431170942,
   unpack 43 1 8780355899706,
   unpack 43 1 565727398940,
   unpack 43 1 7910201107490,
   unpack 43 1 282531674683,
   unpack 44 1 14391810172486,
   unpack 44 1 1597302631953,
   unpack 44 1 13231785430021,
   unpack 47 1 135008917429196]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 29 49 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 29 49 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 29 49 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 29 49 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 29 49 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 29 49 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 29 49 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 29 49 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 29 49 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 29 49 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 29 49 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 29 49 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 29 49 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 29 49 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 29 49 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 29 49 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 29 49 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 29 49 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 29 49 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 29 49 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 29 49 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 29 49 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 29 49 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 29 49 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 29 49 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 29 49 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 29 49 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 29 49 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 29 49 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 29 49 d t 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 29 49 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29

end FermionOffset.Pt29s49

namespace FermionOffset.Pt29s50

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 114 1 20384593717069655257060992658440192

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 109 1 120539704833725397410041713472094,
   unpack 103 1 1286724673006587580023507478699,
   unpack 98 1 244907364414404128911507303685,
   unpack 100 1 150261551955999799047434506146,
   unpack 92 1 888857701427185582879533799,
   unpack 89 1 107008441013012589736910479,
   unpack 94 1 4640720611586888058221149999,
   unpack 89 1 596067066982544393343123189,
   unpack 85 1 9499861563303853223798588,
   unpack 80 1 1084892989457324971462551,
   unpack 92 1 695337453185545175729307268,
   unpack 87 1 118832790515190527516064506,
   unpack 82 1 954080132016504309686044,
   unpack 77 1 142841470461122555292409,
   unpack 69 1 528624619384612078166,
   unpack 90 1 218682993320415205571537020,
   unpack 84 1 18544702569297985939013325,
   unpack 76 1 3841406258275363026860,
   unpack 76 1 62109091020355736480729,
   unpack 72 1 3977908374273368573146,
   unpack 68 1 278566094355000644896,
   unpack 88 1 60208178790428239042916563,
   unpack 80 1 916797736928631353616946,
   unpack 77 1 18779651817554218175751,
   unpack 69 1 63920558699065704661,
   unpack 67 1 24300967325092166529,
   unpack 65 1 8943401357285793397,
   unpack 63 1 344285043789912540,
   unpack 85 1 7288370508191135700353296,
   unpack 79 1 548336013496190269765722,
   unpack 69 1 9941958216814603239,
   unpack 70 1 1060154528084844564740,
   unpack 67 1 115747427052418982007,
   unpack 63 1 8485483386749599917,
   unpack 59 1 73331679916441276,
   unpack 59 1 450662274921542619,
   unpack 83 1 1027358707324943153512024,
   unpack 73 1 9192788525802345302074,
   unpack 71 1 475970647327866790236,
   unpack 66 1 15804537895493862806,
   unpack 63 1 167505672754543870,
   unpack 61 1 555735831399521424,
   unpack 60 1 259535048854260240,
   unpack 55 1 1005436915585010,
   unpack 55 1 5974720277523183,
   unpack 80 1 72041158565500532223548,
   unpack 73 1 8187404620903709796568,
   unpack 64 1 15890005175907446624,
   unpack 66 1 56790573892364704631,
   unpack 62 1 4565535553842930230,
   unpack 60 1 913317982062327913,
   unpack 53 1 600705183139556,
   unpack 54 1 16192542858938071,
   unpack 51 1 133861757824393,
   unpack 49 1 466194213292234,
   unpack 78 1 11265322111655302088452,
   unpack 72 1 1004371942581630636908,
   unpack 67 1 2035339291315903314,
   unpack 63 1 2243276802725142588,
   unpack 59 1 83402417273349696,
   unpack 55 1 30129154305209043,
   unpack 54 1 474943408982005,
   unpack 51 1 2112772957502233,
   unpack 49 1 16899590328874,
   unpack 43 1 7625794350357,
   unpack 42 1 4236251241639,
   unpack 76 1 15868346505628743110878,
   unpack 69 1 571146205456672412752,
   unpack 64 1 14068793135844483602,
   unpack 62 1 3486156106791177300,
   unpack 58 1 254853050049732132,
   unpack 56 1 60447488181193030,
   unpack 49 1 84154120011423,
   unpack 50 1 1036076860293052,
   unpack 46 1 6326331161533,
   unpack 39 1 30612634492,
   unpack 41 1 291612405262,
   unpack 41 1 1897596785396,
   unpack 74 1 1444799392702061423668,
   unpack 66 1 3221320973875128760,
   unpack 64 1 3791283541388016794,
   unpack 58 1 45762823283372223,
   unpack 56 1 8705033278400491,
   unpack 53 1 6789373934800637,
   unpack 51 1 416352177538659,
   unpack 48 1 277389189920486,
   unpack 46 1 17434099539641,
   unpack 43 1 6999958130475,
   unpack 42 1 919945951399,
   unpack 37 1 21515341540,
   unpack 38 1 8814719999,
   unpack 71 1 70431825993959938503,
   unpack 66 1 70466165393767940153,
   unpack 61 1 281059773376355038,
   unpack 58 1 267654663114748737,
   unpack 54 1 826131755192932,
   unpack 52 1 4480779605267365,
   unpack 50 1 255891673285778,
   unpack 48 1 224116579995994,
   unpack 45 1 7618635417365,
   unpack 43 1 7403274715074,
   unpack 40 1 62636970240,
   unpack 38 1 254843842053,
   unpack 35 1 3047180801,
   unpack 37 1 111029348748,
   unpack 70 1 29645279788657174408,
   unpack 66 1 69628569235879430025,
   unpack 61 1 68120565454016061,
   unpack 57 1 130277041744806191,
   unpack 55 1 8241103053582907,
   unpack 52 1 3654625401740380,
   unpack 50 1 272008063396017,
   unpack 47 1 121488670139306,
   unpack 45 1 8355406544483,
   unpack 42 1 4167695392346,
   unpack 41 1 487190243683,
   unpack 34 1 1596953854,
   unpack 37 1 7756343,
   unpack 35 1 8497408450,
   unpack 35 1 8007870230,
   unpack 70 1 184952940241797584098,
   unpack 66 1 56086060422066620410,
   unpack 61 1 456146712179518695,
   unpack 57 1 129909057621231100,
   unpack 54 1 1246723449667102,
   unpack 52 1 3462750357895394,
   unpack 49 1 76135037554459,
   unpack 47 1 112676365766764,
   unpack 44 1 1916917088189,
   unpack 42 1 4255803560264,
   unpack 39 1 88405885309,
   unpack 38 1 226666698513,
   unpack 30 1 73084652,
   unpack 35 1 29486843398,
   unpack 33 1 7402697215,
   unpack 33 1 8205433422,
   unpack 71 1 562425395276959045105,
   unpack 65 1 33325684368188182820,
   unpack 60 1 156469973109008741,
   unpack 57 1 131891812819747967,
   unpack 54 1 2354366289219127,
   unpack 51 1 1899908398124148,
   unpack 49 1 51580841371642,
   unpack 46 1 56461889954101,
   unpack 45 1 8483132509010,
   unpack 40 1 1082754576294,
   unpack 40 1 247543086867,
   unpack 34 1 4190705874,
   unpack 36 1 10906101018,
   unpack 33 1 24329904,
   unpack 33 1 246139119,
   unpack 29 1 68732756,
   unpack 32 1 26598037,
   unpack 70 1 255591889375209690679,
   unpack 65 1 29100110361754737085,
   unpack 60 1 190056896388008852,
   unpack 57 1 120065565522604465,
   unpack 53 1 760123199060317,
   unpack 51 1 2007718848337078,
   unpack 48 1 46762961630515,
   unpack 46 1 63590390331780,
   unpack 43 1 482817146135,
   unpack 41 1 1821118285048,
   unpack 38 1 50413020598,
   unpack 37 1 113894604072,
   unpack 34 1 16440419423,
   unpack 34 1 16381543902,
   unpack 33 1 6655759757,
   unpack 33 1 6561877443,
   unpack 29 1 459249995,
   unpack 32 1 3411647696,
   unpack 70 1 58180733146797798664,
   unpack 64 1 17373244421309045456,
   unpack 60 1 131987355583768863,
   unpack 56 1 61309075218912227,
   unpack 53 1 493817573144978,
   unpack 50 1 1041688795322001,
   unpack 48 1 22619791806424,
   unpack 45 1 33744592912668,
   unpack 43 1 302561110773,
   unpack 39 1 424441263250,
   unpack 39 1 67940543509,
   unpack 36 1 9341944319,
   unpack 36 1 15916353293,
   unpack 34 1 3711970272,
   unpack 33 1 1006417242,
   unpack 29 1 476731102,
   unpack 32 1 513585466,
   unpack 28 1 223666361,
   unpack 31 1 269174053,
   unpack 70 1 267142726225354546005,
   unpack 64 1 17804104220526364068,
   unpack 60 1 197770110802738539,
   unpack 56 1 61244591675463139,
   unpack 52 1 141386381826371,
   unpack 50 1 993123498011417,
   unpack 48 1 66465156171720,
   unpack 45 1 32567793736231,
   unpack 42 1 836253900424,
   unpack 41 1 1674816057034,
   unpack 35 1 31938856318,
   unpack 37 1 107329260915,
   unpack 35 1 27815255970,
   unpack 34 1 16013465923,
   unpack 32 1 3326823047,
   unpack 33 1 6913253266,
   unpack 27 1 125801328,
   unpack 32 1 3481412253,
   unpack 27 1 107270082,
   unpack 30 1 1072429782,
   unpack 70 1 131733187708947715749,
   unpack 64 1 17072284627720440786,
   unpack 60 1 244499707173847354,
   unpack 55 1 35662822535824312,
   unpack 52 1 811311736803590,
   unpack 50 1 887207451297340,
   unpack 48 1 61772541784622,
   unpack 44 1 13735783046910,
   unpack 43 1 1427447386921,
   unpack 38 1 37436356007,
   unpack 38 1 5990402319,
   unpack 36 1 13539297931,
   unpack 35 1 263366762,
   unpack 33 1 355683751,
   unpack 33 1 419428366,
   unpack 29 1 15387478,
   unpack 32 1 437448809,
   unpack 29 1 24150227,
   unpack 31 1 511521531,
   unpack 28 1 28221149,
   unpack 30 1 94567109,
   unpack 70 1 219708430657963699931,
   unpack 64 1 15782246107699898485,
   unpack 59 1 80566290742467537,
   unpack 54 1 17528227781771544,
   unpack 52 1 984069863968956,
   unpack 50 1 884117684688057,
   unpack 46 1 10692336219835,
   unpack 45 1 27773306377649,
   unpack 40 1 243855609129,
   unpack 40 1 857400013781,
   unpack 37 1 105546429148,
   unpack 37 1 109261546282,
   unpack 35 1 26955132865,
   unpack 35 1 26532696014,
   unpack 32 1 3700608504,
   unpack 33 1 6721319953,
   unpack 30 1 1042536560,
   unpack 31 1 1941966311,
   unpack 29 1 426644203,
   unpack 29 1 506605663,
   unpack 28 1 51843986,
   unpack 28 1 65251684,
   unpack 70 1 28186458691469975072,
   unpack 64 1 14332176056114247430,
   unpack 58 1 67352443041275743,
   unpack 54 1 14692121511277756,
   unpack 52 1 872547053833846,
   unpack 49 1 439019954229360,
   unpack 47 1 31130418334188,
   unpack 43 1 8545327903836,
   unpack 42 1 634053550657,
   unpack 39 1 91783634129,
   unpack 38 1 27272880060,
   unpack 36 1 5204501825,
   unpack 35 1 2999028422,
   unpack 34 1 3346237123,
   unpack 33 1 914310774,
   unpack 29 1 445411819,
   unpack 32 1 451810814,
   unpack 27 1 22142348,
   unpack 31 1 522916686,
   unpack 30 1 944549166,
   unpack 31 1 207085727,
   unpack 30 1 856143585,
   unpack 29 1 100303461,
   unpack 70 1 160148136843914045504,
   unpack 63 1 7418094993827550888,
   unpack 57 1 1475990107980748,
   unpack 54 1 16937005397603705,
   unpack 50 1 2890985836819,
   unpack 49 1 445741054753099,
   unpack 45 1 1495981137566,
   unpack 44 1 15702662173698,
   unpack 38 1 208690041586,
   unpack 40 1 831284283936,
   unpack 37 1 126398773324,
   unpack 36 1 57065305709,
   unpack 35 1 28482794705,
   unpack 34 1 14703046247,
   unpack 30 1 214783252,
   unpack 33 1 7259075711,
   unpack 29 1 69413956,
   unpack 32 1 3414509433,
   unpack 31 1 111008588,
   unpack 32 1 3550740684,
   unpack 31 1 235641194,
   unpack 31 1 1898226565,
   unpack 31 1 55312991,
   unpack 32 1 3898017191,
   unpack 70 1 125389298410163512704,
   unpack 62 1 4080985370711222693,
   unpack 59 1 93897651173708235,
   unpack 53 1 8694829360922194,
   unpack 51 1 20271832446731,
   unpack 48 1 246282143376886,
   unpack 47 1 33184516150566,
   unpack 42 1 3530848673553,
   unpack 42 1 493919722464,
   unpack 39 1 111243579883,
   unpack 38 1 36489056549,
   unpack 36 1 7103719454,
   unpack 35 1 7962648227,
   unpack 32 1 737848988,
   unpack 34 1 2886710087,
   unpack 32 1 3625109279,
   unpack 33 1 1395134619,
   unpack 32 1 3883448078,
   unpack 33 1 1753141730,
   unpack 32 1 4014747391,
   unpack 33 1 2056020106,
   unpack 32 1 4281842081,
   unpack 33 1 2101325798,
   unpack 32 1 3602643494,
   unpack 33 1 1513862562,
   unpack 70 1 270797828748417830503,
   unpack 64 1 16889607909109362753,
   unpack 60 1 283222229257573695,
   unpack 55 1 27352736233966510,
   unpack 52 1 279378304662912,
   unpack 50 1 888432125070234,
   unpack 47 1 23208724565326,
   unpack 44 1 16551919931923,
   unpack 40 1 46157405223,
   unpack 40 1 1014775026104,
   unpack 36 1 1106150649,
   unpack 37 1 108761721110,
   unpack 35 1 28882090648,
   unpack 34 1 16411456382,
   unpack 34 1 845112232,
   unpack 35 1 26945717296,
   unpack 34 1 984070089,
   unpack 34 1 15296113151,
   unpack 34 1 1300831909,
   unpack 34 1 15918170809,
   unpack 34 1 1473181955,
   unpack 34 1 15277565799,
   unpack 34 1 2070076125,
   unpack 34 1 15706148751,
   unpack 34 1 1689337037,
   unpack 35 1 26741502346,
   unpack 70 1 78039656691425951071,
   unpack 66 1 60030195896508390713,
   unpack 61 1 284830723447643897,
   unpack 57 1 110815544321887672,
   unpack 54 1 2927150571391303,
   unpack 51 1 2218911846914377,
   unpack 48 1 51343881753072,
   unpack 45 1 28067219928431,
   unpack 43 1 664090359092,
   unpack 41 1 1753995454144,
   unpack 40 1 274235465796,
   unpack 37 1 125353449005,
   unpack 37 1 33359736712,
   unpack 36 1 55600421858,
   unpack 36 1 3469976886,
   unpack 37 1 106626681690,
   unpack 36 1 1083018452,
   unpack 36 1 59439829824,
   unpack 36 1 7311339849,
   unpack 36 1 57896424237,
   unpack 36 1 10239618220,
   unpack 36 1 54606120095,
   unpack 36 1 14938037565,
   unpack 35 1 28892585993,
   unpack 35 1 6107625953,
   unpack 36 1 52003583735,
   unpack 37 1 28575714263,
   unpack 72 1 480993288942265376609,
   unpack 68 1 233606327060060107387,
   unpack 63 1 415489089044767797,
   unpack 59 1 557647674382172081,
   unpack 57 1 30370359806638087,
   unpack 53 1 8591950069507362,
   unpack 49 1 133731514733628,
   unpack 47 1 126284595036430,
   unpack 45 1 3685181389702,
   unpack 43 1 8289524634799,
   unpack 40 1 244638017778,
   unpack 39 1 539459274300,
   unpack 39 1 50409640185,
   unpack 38 1 255779989751,
   unpack 37 1 11483369428,
   unpack 36 1 62976115981,
   unpack 35 1 2917369501,
   unpack 36 1 67926679373,
   unpack 37 1 24512576896,
   unpack 37 1 110553958496,
   unpack 37 1 23729284672,
   unpack 37 1 105767166717,
   unpack 37 1 17345627604,
   unpack 32 1 3456551200,
   unpack 34 1 14724717079,
   unpack 36 1 57258383071,
   unpack 39 1 74129334626,
   unpack 39 1 475002653168,
   unpack 76 1 6270351811403314223343,
   unpack 70 1 1107723280943627272074,
   unpack 66 1 16927327028294251204,
   unpack 62 1 4517776949066245475,
   unpack 60 1 280162431910649188,
   unpack 56 1 59616383608512147,
   unpack 52 1 144764895506968,
   unpack 50 1 1015883381982283,
   unpack 48 1 30160323211378,
   unpack 46 1 69890549006362,
   unpack 45 1 7400521644781,
   unpack 44 1 14624725323853,
   unpack 43 1 19229066041,
   unpack 43 1 7941688339949,
   unpack 43 1 1460116319640,
   unpack 43 1 7344192714362,
   unpack 43 1 1398522980631,
   unpack 43 1 7558758365986,
   unpack 43 1 1456557542561,
   unpack 43 1 7447024272604,
   unpack 43 1 1493114398131,
   unpack 43 1 7436425900197,
   unpack 43 1 1582731993334,
   unpack 43 1 7338151119151,
   unpack 43 1 1865364825115,
   unpack 43 1 7096634943654,
   unpack 43 1 822188588693,
   unpack 44 1 14269388955546,
   unpack 42 1 717437633664]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 29 50 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 29 50 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 29 50 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 29 50 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 29 50 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 29 50 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 29 50 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 29 50 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 29 50 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 29 50 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 29 50 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 29 50 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 29 50 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 29 50 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 29 50 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 29 50 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 29 50 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 29 50 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 29 50 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 29 50 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 29 50 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 29 50 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 29 50 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 29 50 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 29 50 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 29 50 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 29 50 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 29 50 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 29 50 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 29 50 d t 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 29 50 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29

end FermionOffset.Pt29s50

namespace FermionOffset.Pt29s51

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 118 1 266153499473114484112975882535043072

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 112 1 484603600655391584084116764043368,
   unpack 106 1 7643435240888597626723082569517,
   unpack 101 1 2063871723498812544100814006672,
   unpack 103 1 186869999974934900879875784215,
   unpack 95 1 8444276841653494974295864517,
   unpack 92 1 809814414441479697460506028,
   unpack 97 1 5476815262654169698659420372,
   unpack 93 1 7820533346427657085721185427,
   unpack 87 1 21488767304683902155918995,
   unpack 84 1 14980847611997302108351512,
   unpack 95 1 8424539828400315773555455005,
   unpack 90 1 1051759637621364092793555043,
   unpack 85 1 9463518839482103822484940,
   unpack 81 1 2106536035189639346923212,
   unpack 73 1 580014948615631801585,
   unpack 93 1 989782514340334615448454402,
   unpack 88 1 243204133231116271742607850,
   unpack 78 1 28491472267989305603920,
   unpack 79 1 537522899872555954868367,
   unpack 75 1 32324036258873857108795,
   unpack 71 1 2138288235845600947888,
   unpack 91 1 273750892799644810367870290,
   unpack 83 1 9416048120717291366543764,
   unpack 80 1 81978796367336071974068,
   unpack 74 1 15233884469514366793777,
   unpack 70 1 254647916563592592455,
   unpack 69 1 132913943676433947021,
   unpack 67 1 25226868749749958386,
   unpack 88 1 19987430653080688258202714,
   unpack 82 1 4470855524547262924631423,
   unpack 76 1 14592137257503697760838,
   unpack 73 1 9087879095275852186350,
   unpack 70 1 977377313771194610270,
   unpack 66 1 72340762499232631138,
   unpack 63 1 1482998217169339894,
   unpack 62 1 3795708825162116618,
   unpack 86 1 6191231574268367532617189,
   unpack 77 1 131482303322809284912517,
   unpack 74 1 2006061243612216537244,
   unpack 68 1 72855556174667719514,
   unpack 67 1 36462851196759074894,
   unpack 63 1 24114980131623026,
   unpack 63 1 1679126253857751919,
   unpack 58 1 41134568255002955,
   unpack 58 1 49496835710160826,
   unpack 84 1 4633694941845525456640051,
   unpack 76 1 72051012615878852355376,
   unpack 71 1 115543084300349534820,
   unpack 69 1 461532994895562968475,
   unpack 66 1 56694366277747793440,
   unpack 63 1 7703874922123562535,
   unpack 58 1 241020263084657,
   unpack 57 1 133158902243533830,
   unpack 54 1 128202861325559,
   unpack 51 1 2248892229724576,
   unpack 82 1 1151333015695081712894597,
   unpack 75 1 7401281619707415212742,
   unpack 71 1 476873540802269927165,
   unpack 66 1 13229374271949070395,
   unpack 62 1 302593997237372836,
   unpack 59 1 475612052584357786,
   unpack 57 1 2331484760879626,
   unpack 55 1 28472878950490284,
   unpack 52 1 511621938858287,
   unpack 40 1 944947519491,
   unpack 42 1 714866784995,
   unpack 79 1 116273270336830077685256,
   unpack 73 1 7205165098863300055881,
   unpack 66 1 70301180949704507057,
   unpack 65 1 28473873654304930916,
   unpack 61 1 1987166806023686036,
   unpack 59 1 487700480669484604,
   unpack 54 1 3284936597727631,
   unpack 53 1 8290665662668715,
   unpack 49 1 113918553132655,
   unpack 44 1 15801641300609,
   unpack 43 1 1838986224179,
   unpack 44 1 17370512639325,
   unpack 77 1 23807074098794986195950,
   unpack 68 1 235846282734759774189,
   unpack 66 1 1490387207332192226,
   unpack 61 1 547448670130018109,
   unpack 59 1 119519958840099672,
   unpack 56 1 54834330640899004,
   unpack 54 1 4275388902139063,
   unpack 51 1 1817125186658655,
   unpack 49 1 127554478472235,
   unpack 45 1 29586134817144,
   unpack 45 1 8089465190691,
   unpack 41 1 2018303187489,
   unpack 41 1 219843579467,
   unpack 74 1 2050588278065703289617,
   unpack 69 1 546675804454106387762,
   unpack 64 1 1459745518302360315,
   unpack 61 1 1985924519232052406,
   unpack 58 1 51636323540142300,
   unpack 54 1 17510936444044429,
   unpack 52 1 485969198501561,
   unpack 51 1 1723613172638925,
   unpack 48 1 69856765782759,
   unpack 46 1 59527827367723,
   unpack 43 1 104008871670,
   unpack 42 1 3627766638066,
   unpack 35 1 28008476479,
   unpack 40 1 864335789454,
   unpack 74 1 3748406729828521193526,
   unpack 70 1 890013856974026863336,
   unpack 65 1 9132135514342661792,
   unpack 61 1 1889724002740200944,
   unpack 58 1 68872253115915080,
   unpack 54 1 16247924516263920,
   unpack 53 1 2045703222648886,
   unpack 50 1 949155939222432,
   unpack 48 1 44156140339893,
   unpack 45 1 33177396464161,
   unpack 44 1 2604401083368,
   unpack 37 1 103244866703,
   unpack 40 1 73467073839,
   unpack 35 1 1956983874,
   unpack 37 1 2709336450,
   unpack 72 1 383936707792559021175,
   unpack 69 1 446997637005687924232,
   unpack 64 1 1478263870022560612,
   unpack 60 1 1055398505959282818,
   unpack 57 1 2005023636168540,
   unpack 54 1 17177125766251831,
   unpack 52 1 580689142157137,
   unpack 50 1 966205566449939,
   unpack 48 1 67416233401227,
   unpack 45 1 33651788419301,
   unpack 43 1 1525502282045,
   unpack 41 1 1824594318607,
   unpack 36 1 1343500166,
   unpack 38 1 251432043944,
   unpack 36 1 67023317010,
   unpack 36 1 62087449820,
   unpack 74 1 766040226561479889043,
   unpack 68 1 245794092547814385620,
   unpack 63 1 1197819754949750097,
   unpack 60 1 1007691991272410260,
   unpack 57 1 14293151252445846,
   unpack 53 1 7980136182835486,
   unpack 52 1 255199387247051,
   unpack 49 1 433864313548086,
   unpack 48 1 54280908160296,
   unpack 43 1 7483048910067,
   unpack 43 1 1026730180412,
   unpack 36 1 10591494043,
   unpack 39 1 84111340947,
   unpack 36 1 4347763033,
   unpack 36 1 1691636641,
   unpack 33 1 734143190,
   unpack 35 1 1008639530,
   unpack 73 1 15062829150024397513,
   unpack 68 1 246657174979925359572,
   unpack 62 1 40152487817189699,
   unpack 60 1 1048188700951743731,
   unpack 55 1 4460971410948884,
   unpack 54 1 16987905658493066,
   unpack 51 1 478516270243896,
   unpack 49 1 558884553217370,
   unpack 46 1 4414805197075,
   unpack 44 1 15838229583613,
   unpack 41 1 317967235751,
   unpack 40 1 926833551647,
   unpack 38 1 223345714924,
   unpack 37 1 131034964723,
   unpack 36 1 60998074030,
   unpack 36 1 54297045950,
   unpack 32 1 4064212240,
   unpack 35 1 27541298566,
   unpack 74 1 3037634692087410742331,
   unpack 68 1 225420620331859138263,
   unpack 63 1 476204718570684873,
   unpack 59 1 476341479436652194,
   unpack 56 1 8394474402782016,
   unpack 53 1 8129615306403312,
   unpack 51 1 197761907990420,
   unpack 49 1 438982600029317,
   unpack 46 1 2274400034742,
   unpack 43 1 6644504440999,
   unpack 42 1 485063954241,
   unpack 39 1 124598140142,
   unpack 38 1 14897024955,
   unpack 36 1 1393887496,
   unpack 36 1 12698525924,
   unpack 32 1 900426537,
   unpack 35 1 7402607033,
   unpack 30 1 233097804,
   unpack 34 1 4282171950,
   unpack 73 1 1785436190233258057206,
   unpack 67 1 137485593296094864589,
   unpack 63 1 1019026087412089655,
   unpack 58 1 278134657030530568,
   unpack 56 1 17545615502654978,
   unpack 53 1 7858954072665462,
   unpack 51 1 490527240485763,
   unpack 49 1 428714552576641,
   unpack 45 1 1130515268838,
   unpack 44 1 13213305359003,
   unpack 40 1 216802426311,
   unpack 39 1 531506146635,
   unpack 37 1 111428728167,
   unpack 37 1 116489420287,
   unpack 35 1 28353572822,
   unpack 36 1 53488159979,
   unpack 31 1 378872218,
   unpack 34 1 14680737268,
   unpack 31 1 455555818,
   unpack 33 1 6769708041,
   unpack 74 1 3906552084212264114283,
   unpack 67 1 131152814529738634567,
   unpack 62 1 138767760281832711,
   unpack 58 1 278035107183914686,
   unpack 55 1 7211647869427983,
   unpack 53 1 6928554372821679,
   unpack 51 1 422597313198527,
   unpack 47 1 124459994635626,
   unpack 46 1 8246492912026,
   unpack 41 1 348150716557,
   unpack 42 1 854762961326,
   unpack 38 1 4781215924,
   unpack 38 1 19442604994,
   unpack 36 1 9183690943,
   unpack 36 1 7317981977,
   unpack 31 1 1703479314,
   unpack 35 1 7326737063,
   unpack 28 1 27213971,
   unpack 33 1 259132339,
   unpack 30 1 248492553,
   unpack 32 1 315419246,
   unpack 73 1 1741579484137096723525,
   unpack 67 1 123426111049470697774,
   unpack 61 1 141954250870767447,
   unpack 58 1 265239563544235173,
   unpack 53 1 1792801473777132,
   unpack 53 1 8196668171084301,
   unpack 49 1 72822406556736,
   unpack 48 1 254033697788305,
   unpack 44 1 4223929793142,
   unpack 43 1 7385187999004,
   unpack 39 1 428729152583,
   unpack 39 1 535597492627,
   unpack 38 1 211672387452,
   unpack 37 1 114804818920,
   unpack 35 1 28562364943,
   unpack 36 1 52119458502,
   unpack 33 1 7548243258,
   unpack 33 1 8186369543,
   unpack 30 1 838682323,
   unpack 33 1 7139869830,
   unpack 28 1 43362399,
   unpack 30 1 996558917,
   unpack 73 1 614588899393759835843,
   unpack 66 1 69655237856935672999,
   unpack 61 1 339981693193259252,
   unpack 56 1 55745418588771183,
   unpack 55 1 6706139287525295,
   unpack 52 1 3750140597623058,
   unpack 49 1 8637420683440,
   unpack 47 1 129852126286413,
   unpack 44 1 1497419155774,
   unpack 37 1 32632461402,
   unpack 40 1 32508749204,
   unpack 39 1 108422415224,
   unpack 38 1 65016567418,
   unpack 36 1 8444586373,
   unpack 36 1 4587522197,
   unpack 32 1 4126088808,
   unpack 35 1 7029435844,
   unpack 33 1 7347801563,
   unpack 34 1 1539456128,
   unpack 33 1 8430333076,
   unpack 34 1 2306623482,
   unpack 34 1 14189684751,
   unpack 34 1 2800871514,
   unpack 72 1 362381902827604782035,
   unpack 66 1 57938507083641779513,
   unpack 61 1 365604147040038144,
   unpack 55 1 29732355037410621,
   unpack 55 1 8039433071049271,
   unpack 51 1 1861316046587806,
   unpack 49 1 39374707461011,
   unpack 47 1 109964038296079,
   unpack 42 1 284217872103,
   unpack 42 1 3518486198335,
   unpack 40 1 893384640278,
   unpack 39 1 439974193317,
   unpack 37 1 121200595317,
   unpack 37 1 103100005302,
   unpack 34 1 3792791123,
   unpack 36 1 57111438030,
   unpack 34 1 2529247081,
   unpack 35 1 27159097108,
   unpack 35 1 7600180200,
   unpack 35 1 28890848807,
   unpack 34 1 873974997,
   unpack 34 1 17137289951,
   unpack 34 1 63164756,
   unpack 35 1 29715177999,
   unpack 73 1 1886097282434726920839,
   unpack 66 1 65918857402873095400,
   unpack 62 1 1135832996272813127,
   unpack 56 1 66820511059180478,
   unpack 54 1 381142051791390,
   unpack 52 1 3598899122447087,
   unpack 49 1 13585385488764,
   unpack 45 1 29105023193787,
   unpack 45 1 6253474062185,
   unpack 42 1 522048876707,
   unpack 41 1 88212588427,
   unpack 39 1 107764046480,
   unpack 37 1 11217492025,
   unpack 36 1 15730617793,
   unpack 37 1 29855257319,
   unpack 35 1 33767523324,
   unpack 35 1 908707253,
   unpack 35 1 30889596562,
   unpack 35 1 2223917677,
   unpack 35 1 28703480920,
   unpack 35 1 3202406273,
   unpack 35 1 30122112048,
   unpack 35 1 6395114270,
   unpack 34 1 13837241262,
   unpack 36 1 11285208459,
   unpack 71 1 25075021772001545172,
   unpack 67 1 134118090300607985844,
   unpack 63 1 2219747555347049968,
   unpack 58 1 219619694029464260,
   unpack 55 1 1721523446451233,
   unpack 53 1 7786998387506274,
   unpack 49 1 32801205833850,
   unpack 47 1 130458663661476,
   unpack 45 1 4753197831151,
   unpack 43 1 6885596684753,
   unpack 41 1 375239783562,
   unpack 38 1 225747859379,
   unpack 37 1 130093422983,
   unpack 37 1 127525612802,
   unpack 38 1 61171239302,
   unpack 38 1 211067672133,
   unpack 37 1 21310291456,
   unpack 37 1 112873923628,
   unpack 37 1 20596265703,
   unpack 37 1 115037980368,
   unpack 37 1 31112928154,
   unpack 36 1 64344764505,
   unpack 36 1 2326804347,
   unpack 37 1 111322817081,
   unpack 36 1 9530523540,
   unpack 35 1 32108789360,
   unpack 72 1 187608390863338656,
   unpack 68 1 274173285599357957281,
   unpack 64 1 2294019337913137142,
   unpack 60 1 975143397933269606,
   unpack 57 1 11653473145162876,
   unpack 54 1 17573262819915937,
   unpack 50 1 110575533919434,
   unpack 48 1 217018332880418,
   unpack 47 1 30525572396407,
   unpack 44 1 17498350354230,
   unpack 42 1 800696249941,
   unpack 39 1 500015866018,
   unpack 39 1 2205056813,
   unpack 39 1 450013551485,
   unpack 39 1 116201549507,
   unpack 39 1 480639515332,
   unpack 39 1 95942687470,
   unpack 39 1 414316740615,
   unpack 38 1 24140245889,
   unpack 38 1 246074932683,
   unpack 38 1 34911663232,
   unpack 38 1 225296363827,
   unpack 37 1 11997164411,
   unpack 34 1 4132885458,
   unpack 35 1 28346067877,
   unpack 37 1 126794648037,
   unpack 39 1 114692471412,
   unpack 75 1 8180786346102795799901,
   unpack 70 1 1137726176922125601709,
   unpack 66 1 7669721114807752376,
   unpack 62 1 4469789697912847133,
   unpack 60 1 243713431188857609,
   unpack 57 1 116336936934180158,
   unpack 53 1 1918867711461655,
   unpack 49 1 532946288966866,
   unpack 49 1 120862836113308,
   unpack 47 1 127640043588594,
   unpack 45 1 8464216342635,
   unpack 44 1 13366893154068,
   unpack 43 1 1977127847974,
   unpack 41 1 1845524361717,
   unpack 35 1 33656846087,
   unpack 39 1 133625366504,
   unpack 39 1 472137751205,
   unpack 37 1 9557057713,
   unpack 38 1 7710788173,
   unpack 38 1 222216545210,
   unpack 34 1 3992285497,
   unpack 37 1 28825962658,
   unpack 37 1 110443850010,
   unpack 37 1 22327856015,
   unpack 35 1 4865983561,
   unpack 40 1 926847535555,
   unpack 41 1 113746681105,
   unpack 43 1 7401048518821,
   unpack 79 1 132304715072203719873538,
   unpack 73 1 8445433257952263696618,
   unpack 68 1 24640816404010177769,
   unpack 65 1 29537642762480716373,
   unpack 62 1 77900397680013050,
   unpack 59 1 528177548815173875,
   unpack 56 1 12864820530403566,
   unpack 54 1 13819061679731596,
   unpack 51 1 340510469671046,
   unpack 50 1 1087901243501891,
   unpack 48 1 9345416826444,
   unpack 47 1 126558544341050,
   unpack 46 1 5538226262067,
   unpack 46 1 52941318087518,
   unpack 45 1 2381928722128,
   unpack 46 1 53892853398051,
   unpack 46 1 14722145967384,
   unpack 46 1 54680490606968,
   unpack 46 1 16469283272373,
   unpack 46 1 54100346087630,
   unpack 46 1 16065599305782,
   unpack 46 1 54614228494784,
   unpack 46 1 14941402147508,
   unpack 46 1 53254431048947,
   unpack 45 1 2452645191855,
   unpack 45 1 34070075834699,
   unpack 46 1 8744337270127,
   unpack 47 1 115310293479755,
   unpack 49 1 127504646028797]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 29 51 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 29 51 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 29 51 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 29 51 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 29 51 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 29 51 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 29 51 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 29 51 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 29 51 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 29 51 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 29 51 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 29 51 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 29 51 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 29 51 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 29 51 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 29 51 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 29 51 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 29 51 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 29 51 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 29 51 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 29 51 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 29 51 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 29 51 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 29 51 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 29 51 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 29 51 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 29 51 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 29 51 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 29 51 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 29 51 d t 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 29 51 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29

end FermionOffset.Pt29s51

namespace FermionOffset.Pt29s52

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 124 1 20633823966279326983230456482242756608

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 119 1 120941539538476408251327249199257727,
   unpack 113 1 1879888979052057108329245943630515,
   unpack 108 1 245545048132925209585690523873086,
   unpack 110 1 158030229553238584595598840325557,
   unpack 100 1 51110790202818566620607147533,
   unpack 98 1 2154749428596215962729046383,
   unpack 104 1 3614333174250640222807892704588,
   unpack 99 1 535736415468800874342568488967,
   unpack 93 1 1062793210739519537567013794,
   unpack 90 1 1153198367611948660723158783,
   unpack 101 1 5826601822417862345335888388,
   unpack 96 1 76744767972225040971464890492,
   unpack 91 1 378195264601704680955021082,
   unpack 88 1 247993649039150966790036072,
   unpack 82 1 1058481868690462296668426,
   unpack 100 1 240593641933761878507118095934,
   unpack 94 1 18710673014620024232652295714,
   unpack 84 1 16076541165303954547982411,
   unpack 86 1 62809614135861026539755760,
   unpack 81 1 2118147935453179019473469,
   unpack 78 1 239092557308600058118694,
   unpack 98 1 68140436265306211524522463654,
   unpack 90 1 1155225044757150636841393241,
   unpack 87 1 22532806402851228259513231,
   unpack 81 1 2247163252379911211649455,
   unpack 77 1 12609535120888474268008,
   unpack 75 1 1865117521783150604475,
   unpack 74 1 4112824164721599857212,
   unpack 95 1 7269557171965189252042510953,
   unpack 89 1 481037326044668105251585952,
   unpack 83 1 1908019097873742126477271,
   unpack 80 1 1028033665743485597789779,
   unpack 76 1 68213124295474623262812,
   unpack 73 1 8104286008455254749624,
   unpack 70 1 213185623615766072977,
   unpack 68 1 288040637838982847289,
   unpack 93 1 1848710185303748909920583745,
   unpack 82 1 4525506158827315609650809,
   unpack 81 1 181896485854226468618862,
   unpack 73 1 584397661919976936885,
   unpack 73 1 1431010960507025054100,
   unpack 70 1 288187471451264612617,
   unpack 69 1 19445536627584073043,
   unpack 64 1 4579447504037195530,
   unpack 64 1 1687855731883837509,
   unpack 90 1 168931883063023705879029099,
   unpack 82 1 4574781625583384465597186,
   unpack 79 1 132231376902770742166454,
   unpack 75 1 29707357513565004513018,
   unpack 72 1 3740671636329507166637,
   unpack 69 1 537213364882738828288,
   unpack 65 1 966813618507684222,
   unpack 63 1 9004789639849914097,
   unpack 61 1 475372394172330840,
   unpack 57 1 109480814584188094,
   unpack 88 1 46327843954971040301742801,
   unpack 81 1 212706413442995859305673,
   unpack 77 1 14902660094361077038559,
   unpack 72 1 465910803332276077508,
   unpack 69 1 109070955663774888355,
   unpack 66 1 55680207612236723564,
   unpack 64 1 3565999514161866159,
   unpack 61 1 2046163224638488579,
   unpack 58 1 43083335505454602,
   unpack 53 1 1745510276789499,
   unpack 52 1 518737330806499,
   unpack 85 1 5786668957858943086129420,
   unpack 79 1 480710718004922214475331,
   unpack 73 1 7498608943442020672307,
   unpack 71 1 1952906237658975672036,
   unpack 67 1 120518382150442470960,
   unpack 65 1 33170700371905102512,
   unpack 61 1 391532124033152497,
   unpack 60 1 897995976480485575,
   unpack 55 1 3986186690449609,
   unpack 51 1 1774612570829404,
   unpack 49 1 136694426957130,
   unpack 51 1 1839739527597692,
   unpack 83 1 1375095546704169435330978,
   unpack 76 1 72939515257378431837111,
   unpack 73 1 1373308831416477034886,
   unpack 66 1 63676279278372622805,
   unpack 65 1 4388956379576823683,
   unpack 62 1 4246554141003992407,
   unpack 60 1 90740197369263254,
   unpack 57 1 140424857333454822,
   unpack 55 1 3779035621174840,
   unpack 51 1 2109217734308015,
   unpack 51 1 328956745781854,
   unpack 48 1 232529240205950,
   unpack 47 1 8555110901624,
   unpack 81 1 556827397290109929916117,
   unpack 76 1 68586729279024766183087,
   unpack 71 1 61758262545513683656,
   unpack 68 1 254226520910525684587,
   unpack 65 1 8774620052658444606,
   unpack 59 1 552761536608675340,
   unpack 58 1 3249628369751128,
   unpack 57 1 126215121092534539,
   unpack 54 1 4127127821037926,
   unpack 53 1 6926689546346351,
   unpack 50 1 222273242074172,
   unpack 48 1 278462101826482,
   unpack 45 1 28621894962446,
   unpack 46 1 60766608263334,
   unpack 81 1 538440409642190949599633,
   unpack 76 1 71643689885804258014298,
   unpack 71 1 154964597173878783322,
   unpack 68 1 237323701208019713373,
   unpack 64 1 3143870352217327351,
   unpack 58 1 246625194256290880,
   unpack 59 1 95511200574201528,
   unpack 56 1 63655959642618030,
   unpack 55 1 8995930045324097,
   unpack 51 1 2251726640786160,
   unpack 51 1 513889281514679,
   unpack 45 1 4172528148148,
   unpack 47 1 34312408019597,
   unpack 37 1 111111221616,
   unpack 44 1 4031992748971,
   unpack 81 1 580888153323353315293518,
   unpack 75 1 37206158687773288594855,
   unpack 71 1 569449083517639348668,
   unpack 68 1 223885264516900467875,
   unpack 62 1 412940657143543038,
   unpack 61 1 2032457366309312687,
   unpack 58 1 55138262722209527,
   unpack 57 1 111442210725161854,
   unpack 54 1 3138330171850408,
   unpack 52 1 3684157782506495,
   unpack 49 1 35900337893283,
   unpack 47 1 126505283629184,
   unpack 42 1 3542941706157,
   unpack 45 1 26867587517421,
   unpack 43 1 7106544728685,
   unpack 43 1 7443049658684,
   unpack 81 1 594359056178087755047435,
   unpack 74 1 18827238547003800582145,
   unpack 70 1 179411846662750342920,
   unpack 66 1 70438620034512638203,
   unpack 63 1 58903942933901260,
   unpack 60 1 868224032909447823,
   unpack 59 1 140333524888776507,
   unpack 56 1 55414421082361434,
   unpack 54 1 2618699315159002,
   unpack 50 1 998973295139829,
   unpack 49 1 14438977909234,
   unpack 45 1 7201441694642,
   unpack 45 1 5320893012417,
   unpack 43 1 2170427369635,
   unpack 43 1 2060840018362,
   unpack 40 1 145766689868,
   unpack 42 1 466673399174,
   unpack 80 1 177882821651506516025694,
   unpack 74 1 18233154343765059470943,
   unpack 70 1 280975481633708968603,
   unpack 66 1 71946107567830834470,
   unpack 62 1 1056967659367125939,
   unpack 60 1 1105787140070377838,
   unpack 57 1 6122770281336285,
   unpack 56 1 58623671107796984,
   unpack 53 1 1873973350133969,
   unpack 51 1 1764950161871979,
   unpack 47 1 22901000927138,
   unpack 46 1 66389991698532,
   unpack 44 1 17144649648251,
   unpack 44 1 13468156265450,
   unpack 42 1 4254727699234,
   unpack 42 1 4105791238513,
   unpack 37 1 133444588427,
   unpack 41 1 1871390248160,
   unpack 80 1 99483734508041951263879,
   unpack 74 1 15994109068197853279582,
   unpack 70 1 227511834755440365562,
   unpack 66 1 56207944968939997823,
   unpack 62 1 533800473668911520,
   unpack 59 1 544522838428241616,
   unpack 58 1 64841337486379473,
   unpack 55 1 31600611186974395,
   unpack 53 1 1648102810754969,
   unpack 49 1 467174346641410,
   unpack 49 1 139148747846182,
   unpack 45 1 2976199483075,
   unpack 45 1 8658138390296,
   unpack 42 1 206379014676,
   unpack 42 1 230098258276,
   unpack 35 1 27314362498,
   unpack 42 1 1074543333404,
   unpack 35 1 29516795961,
   unpack 40 1 149520518377,
   unpack 80 1 239563475823953431657914,
   unpack 73 1 9035664572606736994645,
   unpack 69 1 32693034734001895583,
   unpack 65 1 32905959856124251436,
   unpack 61 1 372768992284630270,
   unpack 60 1 932246643135994197,
   unpack 57 1 21250943340531161,
   unpack 55 1 32120947476022120,
   unpack 52 1 777212297889010,
   unpack 50 1 956107719267276,
   unpack 46 1 11152507403190,
   unpack 46 1 57176968523466,
   unpack 44 1 13322186084751,
   unpack 43 1 8587782940190,
   unpack 41 1 1794819900885,
   unpack 42 1 4047849890819,
   unpack 37 1 20856977153,
   unpack 41 1 1704342071399,
   unpack 37 1 28882308009,
   unpack 40 1 869059849420,
   unpack 80 1 215452221023032396589982,
   unpack 73 1 7974994687945316423754,
   unpack 69 1 130802537967665511252,
   unpack 64 1 16996350717459513688,
   unpack 61 1 64312312782326140,
   unpack 59 1 477851374541872300,
   unpack 57 1 17799645306061817,
   unpack 54 1 16510170356117470,
   unpack 52 1 410484292182385,
   unpack 47 1 111530719514961,
   unpack 48 1 38427997796413,
   unpack 45 1 6124034936371,
   unpack 45 1 8513057475016,
   unpack 42 1 507664240167,
   unpack 43 1 1945129883483,
   unpack 37 1 15956848597,
   unpack 41 1 243281437889,
   unpack 38 1 62241147964,
   unpack 40 1 232320230472,
   unpack 36 1 16707549942,
   unpack 39 1 101644497704,
   unpack 79 1 15056066395055841138578,
   unpack 73 1 7435999341218678613185,
   unpack 68 1 53104831886777958227,
   unpack 64 1 14865721234193032336,
   unpack 60 1 25147598713590086,
   unpack 59 1 549566014997134891,
   unpack 56 1 9435741781120572,
   unpack 55 1 27213638433056246,
   unpack 50 1 140371926605039,
   unpack 49 1 498383852768504,
   unpack 45 1 34093552660033,
   unpack 46 1 53376368384943,
   unpack 44 1 14691386888931,
   unpack 43 1 8395595520643,
   unpack 40 1 919974691523,
   unpack 42 1 3669682843420,
   unpack 38 1 227825270139,
   unpack 40 1 951381773331,
   unpack 38 1 61625189679,
   unpack 40 1 891776971502,
   unpack 38 1 1765196185,
   unpack 39 1 464139054481,
   unpack 80 1 251889103397255828620848,
   unpack 72 1 4100012433412923970859,
   unpack 67 1 8914516374848565210,
   unpack 63 1 7421299861989749507,
   unpack 61 1 451189252981424763,
   unpack 58 1 286740850690496380,
   unpack 56 1 10683588812749077,
   unpack 54 1 13629318750904975,
   unpack 51 1 528085514433344,
   unpack 45 1 2386514030953,
   unpack 47 1 33833732086153,
   unpack 45 1 5999990176255,
   unpack 44 1 3439085584695,
   unpack 42 1 707770878532,
   unpack 43 1 1688915063756,
   unpack 39 1 520704462187,
   unpack 41 1 156170758279,
   unpack 40 1 907056645646,
   unpack 41 1 346116853448,
   unpack 40 1 941305578064,
   unpack 40 1 5512450744,
   unpack 40 1 1005409762551,
   unpack 41 1 504285757566,
   unpack 79 1 101214494086617363523912,
   unpack 72 1 3621469543478653235385,
   unpack 67 1 16617925143266112928,
   unpack 63 1 7471358257094158872,
   unpack 60 1 3631695892627968,
   unpack 58 1 267524644199970384,
   unpack 56 1 17495773954630701,
   unpack 54 1 13552653073469608,
   unpack 50 1 259162426386752,
   unpack 48 1 255430967580715,
   unpack 46 1 55233519305324,
   unpack 45 1 29015487288481,
   unpack 44 1 13280301118300,
   unpack 43 1 7445843663248,
   unpack 41 1 103926350307,
   unpack 42 1 4065432293375,
   unpack 41 1 468536568860,
   unpack 41 1 1925696967266,
   unpack 41 1 380677008754,
   unpack 41 1 1994710562558,
   unpack 40 1 8907243885,
   unpack 40 1 1014819557082,
   unpack 40 1 176650588754,
   unpack 41 1 1873675870129,
   unpack 79 1 63083421625716712939298,
   unpack 72 1 4538032660515029024781,
   unpack 68 1 53918102789858486636,
   unpack 63 1 8235789371268577998,
   unpack 61 1 248674207215522710,
   unpack 58 1 262115717689130697,
   unpack 56 1 9371880794590852,
   unpack 53 1 7617067890109368,
   unpack 51 1 135112406637639,
   unpack 45 1 1235388361620,
   unpack 47 1 8517115554808,
   unpack 45 1 6474487338467,
   unpack 43 1 458490589362,
   unpack 41 1 292647742977,
   unpack 43 1 439058764229,
   unpack 42 1 3683198029478,
   unpack 42 1 740660397126,
   unpack 41 1 2182265919868,
   unpack 42 1 1018780523236,
   unpack 41 1 1884337801390,
   unpack 41 1 350850769134,
   unpack 41 1 1770001619893,
   unpack 40 1 88777592829,
   unpack 37 1 111805167382,
   unpack 41 1 498958541536,
   unpack 78 1 45916333772566286681752,
   unpack 73 1 9359360574387776986445,
   unpack 69 1 87950869420210217290,
   unpack 65 1 29030224022864196370,
   unpack 62 1 706443656836095515,
   unpack 59 1 549058049024078063,
   unpack 56 1 4963552167988488,
   unpack 54 1 16288036861275177,
   unpack 52 1 708144875707015,
   unpack 49 1 515465276541916,
   unpack 47 1 24701724270488,
   unpack 44 1 15919612349683,
   unpack 42 1 3610734228615,
   unpack 44 1 15809998427239,
   unpack 44 1 1026138167747,
   unpack 44 1 15423196867886,
   unpack 44 1 4309148042040,
   unpack 43 1 8338059359026,
   unpack 43 1 830521038470,
   unpack 43 1 7717482448175,
   unpack 43 1 2161485331965,
   unpack 42 1 3592897757148,
   unpack 42 1 1058328798862,
   unpack 42 1 3424401857301,
   unpack 41 1 145618206915,
   unpack 41 1 192437545741,
   unpack 79 1 87330935788974139514159,
   unpack 75 1 30136174252567900513676,
   unpack 71 1 545626535015298781645,
   unpack 67 1 112238645143428457650,
   unpack 64 1 4222344890033321567,
   unpack 61 1 1920266005784445923,
   unpack 58 1 71825409275218013,
   unpack 55 1 31671554710937073,
   unpack 53 1 43722843352105,
   unpack 51 1 1795278283573216,
   unpack 48 1 63707917774835,
   unpack 46 1 66648324222052,
   unpack 45 1 64921074904,
   unpack 45 1 29931512599393,
   unpack 45 1 7908442619455,
   unpack 44 1 17107021643893,
   unpack 44 1 1997343678064,
   unpack 43 1 8722222089408,
   unpack 43 1 1087959205486,
   unpack 43 1 6872262734603,
   unpack 42 1 450760797291,
   unpack 42 1 3565406548963,
   unpack 43 1 8090531987935,
   unpack 44 1 3630105658665,
   unpack 44 1 13968343249633,
   unpack 43 1 1744531858186,
   unpack 45 1 26748154820817,
   unpack 81 1 337309977778776194935266,
   unpack 77 1 123001120669111808134732,
   unpack 73 1 2134032009662494599819,
   unpack 69 1 478361271057774283928,
   unpack 66 1 11660053645264183139,
   unpack 63 1 8509914232636251972,
   unpack 60 1 177137707473826809,
   unpack 57 1 128029664834130191,
   unpack 56 1 14077229934945236,
   unpack 54 1 15031119503845607,
   unpack 52 1 929857593756697,
   unpack 50 1 1107959810463042,
   unpack 49 1 41556670470940,
   unpack 48 1 239551119377254,
   unpack 40 1 990398409592,
   unpack 46 1 8948381980920,
   unpack 46 1 53604229383592,
   unpack 40 1 905896013065,
   unpack 45 1 7980916036674,
   unpack 44 1 13214896345180,
   unpack 40 1 236007019748,
   unpack 44 1 1032225953394,
   unpack 43 1 161965301658,
   unpack 44 1 15761575846115,
   unpack 45 1 28610624114171,
   unpack 43 1 520093012820,
   unpack 43 1 259146156215,
   unpack 48 1 41092689125918,
   unpack 85 1 5144438060556311369295586,
   unpack 79 1 545651684564237388385953,
   unpack 75 1 8360381455014043718143,
   unpack 71 1 2151921926894651918917,
   unpack 69 1 144837656958856612251,
   unpack 66 1 58733645094151338387,
   unpack 63 1 2057154462588675529,
   unpack 60 1 1037323177006314563,
   unpack 58 1 28760887774414288,
   unpack 57 1 115299261844853633,
   unpack 55 1 6118525409347633,
   unpack 53 1 8539929957689349,
   unpack 52 1 273778894110620,
   unpack 52 1 3582353703001840,
   unpack 51 1 137527920719053,
   unpack 51 1 2251120690795642,
   unpack 52 1 943928109632257,
   unpack 52 1 3532491513964879,
   unpack 52 1 1068151232530494,
   unpack 52 1 3439081870677132,
   unpack 52 1 973550440611200,
   unpack 52 1 3503388434860757,
   unpack 52 1 974914798853647,
   unpack 51 1 2229209933374044,
   unpack 51 1 62389540319096,
   unpack 52 1 3398314510537810,
   unpack 52 1 704163545337263,
   unpack 53 1 7187489784776410,
   unpack 54 1 752338341180710]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 29 52 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 29 52 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 29 52 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 29 52 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 29 52 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 29 52 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 29 52 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 29 52 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 29 52 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 29 52 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 29 52 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 29 52 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 29 52 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 29 52 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 29 52 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 29 52 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 29 52 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 29 52 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 29 52 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 29 52 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 29 52 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 29 52 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 29 52 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 29 52 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 29 52 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 29 52 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 29 52 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 29 52 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 29 52 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 29 52 d t 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 29 52 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29

end FermionOffset.Pt29s52

namespace FermionOffset.Pt29s53

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 118 1 266153499473114484112975882535043072

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 112 1 524595187581999923112405357648263,
   unpack 106 1 494558348595938086904616890483,
   unpack 101 1 2337368520233568858472136343293,
   unpack 103 1 580473087550614057678543645736,
   unpack 91 1 42449083270488484416362503,
   unpack 92 1 1144994364817514216784030225,
   unpack 96 1 5166272794695482546578203864,
   unpack 91 1 2423907851807445092646081688,
   unpack 87 1 20095357903569643346386160,
   unpack 84 1 15115287817593159021015487,
   unpack 96 1 18630014959283735459671760758,
   unpack 88 1 290378711394941824798783476,
   unpack 85 1 7438070359035524233883270,
   unpack 81 1 2010730433805524370084675,
   unpack 76 1 5686091040241258556288,
   unpack 93 1 1222979489561340317320929332,
   unpack 88 1 240960250570194208881259780,
   unpack 77 1 143915528672873130321206,
   unpack 79 1 527934429067046995948977,
   unpack 74 1 15262549882368798140491,
   unpack 71 1 1919223879588224687614,
   unpack 91 1 372432245045717559733580176,
   unpack 83 1 9401541383220616844092776,
   unpack 80 1 64630405316476614024413,
   unpack 75 1 31339559618725864003398,
   unpack 71 1 250209481589729316492,
   unpack 69 1 118149384334912087323,
   unpack 67 1 21489558548861690376,
   unpack 88 1 75414294331482672125450402,
   unpack 82 1 4114221719314622212351509,
   unpack 77 1 30490215836026596701599,
   unpack 73 1 8283345379027261478892,
   unpack 69 1 466806871211015827704,
   unpack 66 1 62766603444309822799,
   unpack 64 1 4544473225479541867,
   unpack 62 1 3486442603939140153,
   unpack 86 1 2103241796609416293865171,
   unpack 78 1 43933036322429732956233,
   unpack 75 1 2256294512976189550265,
   unpack 67 1 9741310826130515280,
   unpack 66 1 5398740921695908211,
   unpack 63 1 2083665666940026107,
   unpack 63 1 2184059979905643377,
   unpack 55 1 3476674122605863,
   unpack 57 1 19255271277766657,
   unpack 83 1 2192776318691342657232712,
   unpack 76 1 65957079066659433359029,
   unpack 72 1 1086842377888396457656,
   unpack 68 1 242849104036235462258,
   unpack 65 1 28086593461196210771,
   unpack 62 1 4456087587080107750,
   unpack 59 1 105758832598750215,
   unpack 56 1 71706385347623332,
   unpack 54 1 3788016600264489,
   unpack 49 1 133627172765713,
   unpack 82 1 1065506076524983990394584,
   unpack 75 1 5063279445827619133654,
   unpack 71 1 410718330873573340052,
   unpack 66 1 17591629122831156514,
   unpack 62 1 314429623570592257,
   unpack 59 1 439228839083403234,
   unpack 57 1 18414014143024410,
   unpack 54 1 17020693755301097,
   unpack 51 1 467024749598899,
   unpack 45 1 3836282661254,
   unpack 46 1 5339162446003,
   unpack 78 1 47875931318814710573890,
   unpack 72 1 4519314940815320426564,
   unpack 62 1 731366286840399502,
   unpack 64 1 15531365944894447693,
   unpack 59 1 519037905878342012,
   unpack 58 1 241079052003344570,
   unpack 54 1 1842159219190190,
   unpack 53 1 7194562693409927,
   unpack 48 1 58643480841519,
   unpack 47 1 111062984307490,
   unpack 41 1 2110932879942,
   unpack 44 1 15000888625807,
   unpack 77 1 21590361534116241584237,
   unpack 70 1 1163365628818228707121,
   unpack 67 1 30793126515533866332,
   unpack 62 1 3523311465691588065,
   unpack 59 1 136165126669966031,
   unpack 52 1 426875999462301,
   unpack 54 1 4197146750790800,
   unpack 50 1 875753881128927,
   unpack 49 1 104279551794758,
   unpack 41 1 453750216533,
   unpack 44 1 282508052049,
   unpack 41 1 1746730809297,
   unpack 41 1 305045158567,
   unpack 74 1 3505221014839809137788,
   unpack 70 1 1029515445349608115407,
   unpack 66 1 13663452248219564683,
   unpack 61 1 2170304938019447703,
   unpack 58 1 67850221471340567,
   unpack 46 1 67922133749315,
   unpack 51 1 228666703173452,
   unpack 50 1 979299250195564,
   unpack 47 1 12567454784286,
   unpack 46 1 52962954323737,
   unpack 43 1 1106167946766,
   unpack 42 1 3354091251184,
   unpack 39 1 415861166612,
   unpack 39 1 543662771115,
   unpack 74 1 1960084877906376784283,
   unpack 70 1 1010394789964341049673,
   unpack 65 1 3203201740087583735,
   unpack 61 1 2033299895207923602,
   unpack 57 1 34408833942857747,
   unpack 51 1 108118918462713,
   unpack 52 1 805074300844082,
   unpack 49 1 492170715496740,
   unpack 48 1 60163408949337,
   unpack 45 1 27643454952207,
   unpack 44 1 3889684972330,
   unpack 39 1 89077226629,
   unpack 40 1 221777914076,
   unpack 37 1 30143961643,
   unpack 38 1 63389330153,
   unpack 73 1 406737439037414931462,
   unpack 69 1 498284218486568997535,
   unpack 65 1 8387301498105868625,
   unpack 61 1 1803115812447976074,
   unpack 55 1 1561610069850625,
   unpack 54 1 13585704631889942,
   unpack 51 1 360443019811891,
   unpack 50 1 852313475568069,
   unpack 47 1 19438031943106,
   unpack 45 1 29591643065879,
   unpack 42 1 334976134297,
   unpack 40 1 935388088298,
   unpack 35 1 33263816917,
   unpack 38 1 233366578188,
   unpack 36 1 54329633783,
   unpack 36 1 68552885503,
   unpack 73 1 2119373745358242907089,
   unpack 68 1 251020416963467321082,
   unpack 64 1 3418850214886478970,
   unpack 60 1 933718449682835454,
   unpack 56 1 7927794596862760,
   unpack 53 1 7312140121796684,
   unpack 51 1 79756821551948,
   unpack 49 1 485331926412727,
   unpack 47 1 24332381573818,
   unpack 44 1 15080186127328,
   unpack 42 1 555061081186,
   unpack 34 1 16616211009,
   unpack 38 1 33379240267,
   unpack 35 1 5592446138,
   unpack 36 1 5576627251,
   unpack 33 1 6811784968,
   unpack 35 1 3309547337,
   unpack 72 1 236087967288994038486,
   unpack 68 1 228295232831589457724,
   unpack 63 1 1215531175411017074,
   unpack 59 1 544071091315629576,
   unpack 55 1 3226060723771796,
   unpack 53 1 8255611575625690,
   unpack 51 1 444458864638993,
   unpack 49 1 465324158504176,
   unpack 46 1 8397737858374,
   unpack 44 1 14340935428781,
   unpack 40 1 127508728274,
   unpack 39 1 488814699094,
   unpack 36 1 68651762638,
   unpack 37 1 112771879276,
   unpack 34 1 15356797812,
   unpack 36 1 52475545737,
   unpack 31 1 26657111,
   unpack 34 1 15002327011,
   unpack 73 1 1686617893428458698987,
   unpack 67 1 119170272901050092117,
   unpack 63 1 1712984586916365604,
   unpack 58 1 272220152944988341,
   unpack 55 1 4142482312077482,
   unpack 53 1 6862335549344420,
   unpack 51 1 443245541320259,
   unpack 48 1 256707807003238,
   unpack 46 1 9935428543901,
   unpack 43 1 6912012177445,
   unpack 41 1 209879847896,
   unpack 37 1 15702316561,
   unpack 37 1 1510992927,
   unpack 35 1 7175464406,
   unpack 36 1 11187722239,
   unpack 33 1 8154597753,
   unpack 35 1 8529290853,
   unpack 31 1 1792719895,
   unpack 33 1 678155697,
   unpack 73 1 2200359570668386797091,
   unpack 66 1 60924736025920104718,
   unpack 62 1 691157342392280113,
   unpack 58 1 239723939464142748,
   unpack 54 1 1946114173416901,
   unpack 53 1 7055301662756226,
   unpack 50 1 148519398855704,
   unpack 48 1 250669303881663,
   unpack 45 1 3343868320935,
   unpack 43 1 7724087505982,
   unpack 39 1 22618278132,
   unpack 39 1 436651400305,
   unpack 36 1 52455846722,
   unpack 36 1 68642003961,
   unpack 32 1 3279168290,
   unpack 35 1 31436298605,
   unpack 31 1 172038130,
   unpack 34 1 12989998638,
   unpack 30 1 152960147,
   unpack 33 1 6786786376,
   unpack 73 1 2025865726458416692428,
   unpack 65 1 34794692547753153962,
   unpack 61 1 331198984942769435,
   unpack 57 1 125590335704624584,
   unpack 54 1 1764663145090807,
   unpack 52 1 4129729239377933,
   unpack 50 1 204746465850607,
   unpack 48 1 217953371610148,
   unpack 45 1 4835882720205,
   unpack 42 1 3686376203821,
   unpack 41 1 489028967019,
   unpack 36 1 3024597810,
   unpack 37 1 1077705960,
   unpack 34 1 4062144607,
   unpack 36 1 12453744961,
   unpack 33 1 6730611523,
   unpack 34 1 2803195911,
   unpack 30 1 1015409639,
   unpack 33 1 1670471420,
   unpack 29 1 454784818,
   unpack 32 1 980125881,
   unpack 72 1 12973440792660973077,
   unpack 65 1 31174008819562815876,
   unpack 60 1 85519020595026370,
   unpack 57 1 109016124493148747,
   unpack 54 1 3689687195166895,
   unpack 52 1 4320668812793061,
   unpack 49 1 39824278971226,
   unpack 48 1 214483430600797,
   unpack 44 1 3461664481095,
   unpack 42 1 4046801482261,
   unpack 39 1 428972930989,
   unpack 39 1 420074352683,
   unpack 36 1 65412004198,
   unpack 37 1 109980123866,
   unpack 33 1 82276302,
   unpack 35 1 30901828363,
   unpack 31 1 68776863,
   unpack 34 1 13139806830,
   unpack 32 1 901496111,
   unpack 33 1 7729146448,
   unpack 32 1 589238387,
   unpack 32 1 3997393162,
   unpack 73 1 1674756313602099344059,
   unpack 65 1 30165485873334020658,
   unpack 60 1 213301734076513679,
   unpack 56 1 54627200017660115,
   unpack 54 1 1616012859350984,
   unpack 52 1 3480072398354421,
   unpack 49 1 27896439286769,
   unpack 47 1 110272857298460,
   unpack 44 1 2547402669280,
   unpack 39 1 424445043530,
   unpack 39 1 33332523351,
   unpack 38 1 65945596362,
   unpack 37 1 20590980024,
   unpack 32 1 3949805424,
   unpack 36 1 10897986589,
   unpack 34 1 14371113058,
   unpack 34 1 342300949,
   unpack 34 1 13361639357,
   unpack 34 1 2526875476,
   unpack 33 1 7883779399,
   unpack 33 1 1139645480,
   unpack 33 1 6778328315,
   unpack 33 1 1249749864,
   unpack 73 1 2126017559023201324711,
   unpack 66 1 58565098097083964463,
   unpack 59 1 117565169205575387,
   unpack 56 1 68073905676226461,
   unpack 54 1 3103148266719282,
   unpack 52 1 3552998230613179,
   unpack 49 1 86367636548177,
   unpack 47 1 109943065614297,
   unpack 43 1 176112405171,
   unpack 42 1 3382282573542,
   unpack 38 1 238396498447,
   unpack 37 1 134954797871,
   unpack 36 1 61026477752,
   unpack 37 1 103658039640,
   unpack 35 1 5672512797,
   unpack 35 1 32049851300,
   unpack 34 1 2716466157,
   unpack 34 1 15918426758,
   unpack 34 1 3948159867,
   unpack 34 1 13216238113,
   unpack 33 1 1308441958,
   unpack 32 1 3281068392,
   unpack 31 1 1784023565,
   unpack 31 1 1814044038,
   unpack 73 1 2187062048039890205153,
   unpack 67 1 113783382348236679823,
   unpack 61 1 501494195040384965,
   unpack 57 1 122860453345786363,
   unpack 54 1 285390070479448,
   unpack 52 1 3707782278625919,
   unpack 49 1 30466599212851,
   unpack 47 1 107883049638328,
   unpack 45 1 8309968307586,
   unpack 41 1 1661818935528,
   unpack 40 1 137984293498,
   unpack 38 1 66251655943,
   unpack 37 1 20638239258,
   unpack 36 1 55545538768,
   unpack 37 1 25988165125,
   unpack 36 1 56851216873,
   unpack 36 1 13804885812,
   unpack 35 1 32560777941,
   unpack 35 1 2839936015,
   unpack 35 1 27101911130,
   unpack 34 1 1269816251,
   unpack 34 1 13755267083,
   unpack 33 1 300944371,
   unpack 31 1 1966717914,
   unpack 33 1 8369193497,
   unpack 72 1 912903307801869391973,
   unpack 67 1 131155278742782378885,
   unpack 63 1 2100604631194964914,
   unpack 58 1 283654813186431753,
   unpack 56 1 17404958552989198,
   unpack 53 1 7212977408465395,
   unpack 50 1 218913686834240,
   unpack 48 1 219591526671961,
   unpack 45 1 2601214128949,
   unpack 42 1 4354035962779,
   unpack 40 1 249410648575,
   unpack 38 1 261888208364,
   unpack 35 1 5046175257,
   unpack 37 1 125895803361,
   unpack 37 1 15561005842,
   unpack 37 1 115336529552,
   unpack 36 1 2619168772,
   unpack 36 1 60464694323,
   unpack 36 1 14429288972,
   unpack 36 1 51964262974,
   unpack 35 1 5755250973,
   unpack 33 1 8331550845,
   unpack 32 1 561712285,
   unpack 24 1 16248089,
   unpack 34 1 710245540,
   unpack 35 1 8455630639,
   unpack 72 1 908717780803380706696,
   unpack 68 1 261829706474325469789,
   unpack 64 1 1381756658318735254,
   unpack 60 1 1049856457494627732,
   unpack 57 1 16758401475111394,
   unpack 54 1 16647234040935731,
   unpack 51 1 291654677570657,
   unpack 49 1 458188105620226,
   unpack 47 1 23614282334704,
   unpack 44 1 16582825082997,
   unpack 42 1 531676089217,
   unpack 41 1 1740022408621,
   unpack 39 1 114368484242,
   unpack 38 1 222975414788,
   unpack 37 1 25411591951,
   unpack 36 1 52180766960,
   unpack 36 1 14480943238,
   unpack 35 1 32797084955,
   unpack 35 1 6361751438,
   unpack 33 1 7358334144,
   unpack 34 1 3402379152,
   unpack 32 1 3455169760,
   unpack 37 1 105379720133,
   unpack 37 1 28706494458,
   unpack 36 1 64807716038,
   unpack 33 1 7068889299,
   unpack 35 1 32688504803,
   unpack 75 1 7599075919664184491637,
   unpack 70 1 1176308837203957323260,
   unpack 66 1 8554143337153484579,
   unpack 62 1 3999289473020565157,
   unpack 59 1 64639249488261094,
   unpack 57 1 108677947177330455,
   unpack 53 1 88022323915761,
   unpack 51 1 1877107972349524,
   unpack 49 1 35723237773724,
   unpack 47 1 139203866270136,
   unpack 45 1 1048783351144,
   unpack 44 1 15049369787435,
   unpack 42 1 275878338056,
   unpack 40 1 1045878399265,
   unpack 37 1 131375192321,
   unpack 39 1 35342615249,
   unpack 38 1 273843626817,
   unpack 36 1 52229622785,
   unpack 38 1 43743832181,
   unpack 37 1 115656011844,
   unpack 37 1 106292490710,
   unpack 38 1 54290792754,
   unpack 37 1 30357876509,
   unpack 38 1 213997338660,
   unpack 29 1 476101456,
   unpack 38 1 216710322716,
   unpack 40 1 231161624640,
   unpack 38 1 45592468012,
   unpack 80 1 301660667237604095804866,
   unpack 73 1 7792726366857743089177,
   unpack 68 1 32191087820714831771,
   unpack 64 1 16130899463497930183,
   unpack 61 1 9966159017227809,
   unpack 59 1 476051148840958967,
   unpack 56 1 10556874427024203,
   unpack 53 1 8477758362430151,
   unpack 52 1 988088555054153,
   unpack 50 1 937602068373896,
   unpack 48 1 44890314665031,
   unpack 47 1 106127487189040,
   unpack 45 1 3280446031663,
   unpack 44 1 16792276407488,
   unpack 44 1 2554371186498,
   unpack 44 1 15865556080276,
   unpack 44 1 854935534402,
   unpack 44 1 17144350457232,
   unpack 44 1 727171108878,
   unpack 44 1 16746305055430,
   unpack 44 1 953940567956,
   unpack 44 1 16578493199967,
   unpack 44 1 708263946093,
   unpack 44 1 16429250251445,
   unpack 44 1 772254616598,
   unpack 45 1 26853287222569,
   unpack 45 1 4703842797713,
   unpack 45 1 34720284117190,
   unpack 47 1 29934820866553]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 29 53 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 29 53 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 29 53 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 29 53 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 29 53 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 29 53 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 29 53 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 29 53 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 29 53 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 29 53 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 29 53 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 29 53 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 29 53 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 29 53 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 29 53 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 29 53 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 29 53 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 29 53 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 29 53 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 29 53 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 29 53 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 29 53 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 29 53 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 29 53 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 29 53 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 29 53 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 29 53 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 29 53 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 29 53 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 29 53 d t 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 29 53 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29

end FermionOffset.Pt29s53

namespace FermionOffset.Pt29s54

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 124 1 20633823966279326983230456482242756608

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 119 1 131456609652585537434137542123172382,
   unpack 113 1 1048119356151401015466413666344064,
   unpack 108 1 273851841054867068797166870416856,
   unpack 110 1 166379697471028166329560882233332,
   unpack 97 1 14763495786163960485763130055,
   unpack 98 1 17869400785764391616863832430,
   unpack 103 1 303463516772185952693049600491,
   unpack 98 1 282376409528048178799426796672,
   unpack 93 1 652511603460622565406174292,
   unpack 91 1 1885097948355203852156079652,
   unpack 102 1 461115842879088721473603970503,
   unpack 90 1 1139558250657498221348735901,
   unpack 91 1 173946396314266969157798815,
   unpack 87 1 153384286217324005801558568,
   unpack 83 1 495437936918764296745373,
   unpack 100 1 275012671891051991032721000749,
   unpack 94 1 18004339447507890358814464759,
   unpack 84 1 15071956122208792447892904,
   unpack 86 1 62423679308077046168664913,
   unpack 80 1 1112368398629494095030258,
   unpack 77 1 150345704763953928256178,
   unpack 98 1 73138589625164968572714831534,
   unpack 90 1 1013127036551616913853032037,
   unpack 87 1 22748262770859612679156506,
   unpack 81 1 2400804918357236248340999,
   unpack 78 1 55318621167785020021417,
   unpack 75 1 2524854130451885014499,
   unpack 74 1 4330611971566600930800,
   unpack 94 1 3194007333251096526896966268,
   unpack 88 1 291632302180410947771279566,
   unpack 84 1 4166488969033218616012813,
   unpack 80 1 945044935202425537354592,
   unpack 75 1 32196298675880214952837,
   unpack 72 1 4392062267701267665970,
   unpack 70 1 162210306116152391904,
   unpack 68 1 240693214726040839965,
   unpack 93 1 2207501510409729313095899123,
   unpack 84 1 4686656153572466559323281,
   unpack 82 1 744587650693556778841533,
   unpack 73 1 7456121349679997507880,
   unpack 72 1 286161851661957062288,
   unpack 68 1 39501341264292261974,
   unpack 69 1 128854764808210095459,
   unpack 63 1 7506150302525772450,
   unpack 63 1 1795904316752715068,
   unpack 89 1 117954730129326594656378539,
   unpack 82 1 4642087178861443564662693,
   unpack 79 1 143724223479356700287091,
   unpack 74 1 16456147489477850470349,
   unpack 70 1 1116507007313397156118,
   unpack 68 1 276757674919557409145,
   unpack 65 1 1200170471724729431,
   unpack 63 1 7129967624649496055,
   unpack 60 1 247824613232029067,
   unpack 55 1 33690344472582570,
   unpack 88 1 4083188600775041544755826,
   unpack 82 1 990623728261556865671000,
   unpack 78 1 64313341358029951502642,
   unpack 72 1 879023686697041155895,
   unpack 69 1 140736567957981938429,
   unpack 62 1 4500325929836218580,
   unpack 64 1 4331943082781702604,
   unpack 60 1 1060663081158907877,
   unpack 58 1 68564684041144135,
   unpack 53 1 7038881111983318,
   unpack 53 1 2074620968236928,
   unpack 84 1 1276388007682962503430477,
   unpack 79 1 540550450824472445928018,
   unpack 74 1 3877499575817967436820,
   unpack 70 1 1108644455939436097460,
   unpack 64 1 16146096517219273383,
   unpack 63 1 7122601262304410431,
   unpack 61 1 535939517701287946,
   unpack 59 1 504835553123231406,
   unpack 49 1 554340933189040,
   unpack 54 1 17593921853539273,
   unpack 50 1 1043944016018711,
   unpack 50 1 997952728510254,
   unpack 82 1 454807077177621262133028,
   unpack 78 1 258996725033526029899974,
   unpack 73 1 1174284415780743735266,
   unpack 69 1 484174482054349560329,
   unpack 64 1 3201354353566489102,
   unpack 60 1 66025363738390941,
   unpack 60 1 202107580062480578,
   unpack 56 1 65654046972377027,
   unpack 55 1 3084925119152200,
   unpack 49 1 526442309806053,
   unpack 51 1 453640043265309,
   unpack 43 1 1401223542083,
   unpack 47 1 4549448592857,
   unpack 80 1 65397016244870612939679,
   unpack 77 1 120377806117553098665076,
   unpack 73 1 2088703768913671998662,
   unpack 68 1 280160769634403690845,
   unpack 64 1 2417452784499396174,
   unpack 60 1 215859417323201000,
   unpack 58 1 66687101129974776,
   unpack 57 1 116495711065304089,
   unpack 54 1 3347206645786297,
   unpack 52 1 3719592478239535,
   unpack 48 1 5266767094645,
   unpack 48 1 241057832357020,
   unpack 45 1 30486424048222,
   unpack 46 1 53153328094560,
   unpack 80 1 85900208776917868155996,
   unpack 76 1 70176755590367016547002,
   unpack 72 1 831280154915081500902,
   unpack 68 1 246502843251709696157,
   unpack 63 1 510962085074206675,
   unpack 59 1 49449101108255493,
   unpack 58 1 39647279116794548,
   unpack 56 1 65110355220503052,
   unpack 54 1 2013969540042895,
   unpack 51 1 2019237456381166,
   unpack 50 1 183261420456343,
   unpack 46 1 12636179395178,
   unpack 46 1 8885279100862,
   unpack 42 1 806875350970,
   unpack 43 1 539790656970,
   unpack 79 1 96415596375243011582019,
   unpack 75 1 36454028527689633868428,
   unpack 71 1 141043107863113490270,
   unpack 67 1 121082108639228144736,
   unpack 63 1 1811316948568066939,
   unpack 59 1 451737809125304483,
   unpack 58 1 69348148327900973,
   unpack 56 1 60802724489619958,
   unpack 54 1 4115373453552308,
   unpack 51 1 2123221392829860,
   unpack 48 1 15632897401645,
   unpack 47 1 116883845038762,
   unpack 43 1 7403054626380,
   unpack 44 1 16404893775809,
   unpack 40 1 1030741092173,
   unpack 42 1 3904653974098,
   unpack 79 1 137250277596661198865966,
   unpack 75 1 29801556746990462781782,
   unpack 70 1 47867709286892000796,
   unpack 66 1 67819309300075354253,
   unpack 62 1 592910417396986319,
   unpack 59 1 493840539904568585,
   unpack 58 1 60958529443543020,
   unpack 55 1 34381640180260972,
   unpack 53 1 828327366706723,
   unpack 50 1 1074259457896627,
   unpack 48 1 1538001780043,
   unpack 44 1 15288567105256,
   unpack 45 1 7026543485440,
   unpack 33 1 6594895308,
   unpack 42 1 228924700756,
   unpack 38 1 19053217509,
   unpack 41 1 3266200523,
   unpack 79 1 93199197650302802333182,
   unpack 74 1 16342977195196073636477,
   unpack 69 1 28950216414522714654,
   unpack 66 1 64083790933584237957,
   unpack 61 1 285755313365584036,
   unpack 59 1 528102850417033035,
   unpack 57 1 18999351948129662,
   unpack 55 1 34386673975492103,
   unpack 52 1 311726054622444,
   unpack 50 1 1071507114463783,
   unpack 47 1 32547847338129,
   unpack 46 1 59020008574767,
   unpack 41 1 500182863498,
   unpack 43 1 8182090392380,
   unpack 38 1 245802575002,
   unpack 42 1 3387904183512,
   unpack 39 1 114014547212,
   unpack 40 1 1041035920318,
   unpack 80 1 257169901342211435708712,
   unpack 73 1 7388024505181481210619,
   unpack 69 1 18343573362981711308,
   unpack 65 1 30088692223576682011,
   unpack 61 1 73640849585615305,
   unpack 59 1 458151539887230205,
   unpack 57 1 13785800538980537,
   unpack 55 1 28060764691767739,
   unpack 52 1 159531365013704,
   unpack 49 1 514400310677146,
   unpack 48 1 58190807373515,
   unpack 42 1 3378398195308,
   unpack 44 1 1852999604932,
   unpack 40 1 998562015767,
   unpack 42 1 364419597991,
   unpack 40 1 1040075522760,
   unpack 41 1 113419291999,
   unpack 39 1 495618354431,
   unpack 40 1 157489881384,
   unpack 79 1 16456487658271586209541,
   unpack 72 1 3734128733824344846576,
   unpack 69 1 107575373850127559119,
   unpack 64 1 14639284479660813119,
   unpack 61 1 331038574774706851,
   unpack 59 1 472873993914106005,
   unpack 57 1 31900593079170136,
   unpack 55 1 27578456710241934,
   unpack 52 1 982281666458489,
   unpack 50 1 878548074440041,
   unpack 46 1 17489196804768,
   unpack 45 1 34831669127969,
   unpack 40 1 240892060622,
   unpack 43 1 7471751986357,
   unpack 40 1 203706078960,
   unpack 42 1 3611420007617,
   unpack 39 1 33899991318,
   unpack 41 1 1668993105595,
   unpack 37 1 17020858606,
   unpack 40 1 928018292700,
   unpack 79 1 6395818622735372122618,
   unpack 72 1 3726433329099732089434,
   unpack 67 1 2061174978033611646,
   unpack 63 1 8850026125543575434,
   unpack 61 1 568476974300155139,
   unpack 59 1 463730404366030420,
   unpack 56 1 2439735676824245,
   unpack 54 1 14850141693329082,
   unpack 52 1 970695550813329,
   unpack 48 1 252280416563837,
   unpack 47 1 16545241334311,
   unpack 41 1 1958270196357,
   unpack 44 1 2924629271857,
   unpack 40 1 874497018170,
   unpack 42 1 101591580308,
   unpack 40 1 932567816743,
   unpack 41 1 188873547713,
   unpack 39 1 418482457194,
   unpack 40 1 192478094855,
   unpack 37 1 104006030644,
   unpack 39 1 68502248098,
   unpack 79 1 130896245946057686037004,
   unpack 71 1 2248393591979167784853,
   unpack 66 1 16098586386783162279,
   unpack 64 1 14503693107556908018,
   unpack 60 1 174757895992515060,
   unpack 59 1 446695817318084675,
   unpack 56 1 14823328657922113,
   unpack 54 1 15165997067338368,
   unpack 50 1 131027001265040,
   unpack 49 1 473691317696972,
   unpack 44 1 14588877075325,
   unpack 45 1 32752906922274,
   unpack 40 1 886034954422,
   unpack 43 1 7615026596205,
   unpack 41 1 265185556161,
   unpack 42 1 3611246814412,
   unpack 40 1 195431783660,
   unpack 40 1 1079566713054,
   unpack 39 1 103226886502,
   unpack 40 1 891091231676,
   unpack 38 1 22833051074,
   unpack 38 1 258846318108,
   unpack 79 1 94996506897011653513288,
   unpack 72 1 3573259791556634626228,
   unpack 67 1 31430621336149360932,
   unpack 62 1 4020087649131842851,
   unpack 61 1 496978645971085239,
   unpack 58 1 242400105711418300,
   unpack 56 1 13884966520302040,
   unpack 53 1 7631620028630205,
   unpack 51 1 541312002329573,
   unpack 46 1 63848597307185,
   unpack 46 1 9235750102512,
   unpack 43 1 1924552914878,
   unpack 44 1 3675464370571,
   unpack 41 1 1905749966625,
   unpack 43 1 1922318525170,
   unpack 41 1 1858609145870,
   unpack 41 1 40605959941,
   unpack 40 1 1056776299570,
   unpack 41 1 493877591077,
   unpack 40 1 886272268182,
   unpack 40 1 240360342540,
   unpack 39 1 458441502928,
   unpack 39 1 72162364662,
   unpack 79 1 140545800198282744149605,
   unpack 73 1 7696310200400910224045,
   unpack 66 1 2073811308688944916,
   unpack 63 1 7406752768668956752,
   unpack 61 1 434402329869653281,
   unpack 58 1 233916678016800370,
   unpack 56 1 17760032277335463,
   unpack 53 1 7965870492708077,
   unpack 50 1 247152729656447,
   unpack 48 1 257727452610286,
   unpack 44 1 14279565528802,
   unpack 44 1 17500843307661,
   unpack 37 1 12435310040,
   unpack 43 1 7553546971104,
   unpack 42 1 295164440179,
   unpack 42 1 3985998165455,
   unpack 41 1 169463645101,
   unpack 41 1 1796976332281,
   unpack 40 1 40909266326,
   unpack 40 1 953959340773,
   unpack 39 1 59706761336,
   unpack 35 1 8151733977,
   unpack 37 1 121949143550,
   unpack 35 1 1377120248,
   unpack 79 1 36064709265784915484972,
   unpack 74 1 14523949917682060908502,
   unpack 67 1 9015761259059513388,
   unpack 64 1 16179384820353723540,
   unpack 61 1 149202368145932145,
   unpack 59 1 433070404515615669,
   unpack 56 1 14420326412093983,
   unpack 52 1 4383016231831142,
   unpack 51 1 191957380715080,
   unpack 46 1 64869578048363,
   unpack 47 1 34035397756683,
   unpack 43 1 1502395810586,
   unpack 44 1 2987472069200,
   unpack 42 1 3924773746887,
   unpack 43 1 640916466234,
   unpack 42 1 4033269049587,
   unpack 42 1 214041165755,
   unpack 41 1 2184795740619,
   unpack 41 1 28421284945,
   unpack 41 1 1776916738200,
   unpack 40 1 16181794578,
   unpack 39 1 547251628922,
   unpack 39 1 69473021676,
   unpack 37 1 107709831951,
   unpack 40 1 884618800595,
   unpack 79 1 63654379088797852679307,
   unpack 74 1 15130718126949791794658,
   unpack 69 1 33923552263379958543,
   unpack 65 1 35190756726644741699,
   unpack 62 1 350759183723490337,
   unpack 60 1 910920755433324835,
   unpack 56 1 713446080445814,
   unpack 54 1 14770692093948245,
   unpack 52 1 1003122246631375,
   unpack 50 1 866728590210137,
   unpack 46 1 8955186403256,
   unpack 45 1 28693738269525,
   unpack 39 1 441722583622,
   unpack 43 1 6892504158969,
   unpack 43 1 2162341535852,
   unpack 42 1 4389284198759,
   unpack 42 1 693750894734,
   unpack 41 1 2067146721530,
   unpack 41 1 508604578572,
   unpack 41 1 1703036368557,
   unpack 39 1 14856480597,
   unpack 38 1 12172421944,
   unpack 40 1 930156497320,
   unpack 40 1 260424309801,
   unpack 39 1 14872770816,
   unpack 41 1 502175849423,
   unpack 78 1 35734265652851580212377,
   unpack 74 1 18678240623284104899924,
   unpack 71 1 495269625610687202633,
   unpack 67 1 115711157762333130283,
   unpack 63 1 21672020942898049,
   unpack 61 1 1968587480774164006,
   unpack 58 1 20131155113337369,
   unpack 56 1 56338018190068306,
   unpack 53 1 178777887739060,
   unpack 51 1 2042131644797208,
   unpack 49 1 77809828718129,
   unpack 47 1 117994626119353,
   unpack 44 1 1786721679453,
   unpack 44 1 13200196114133,
   unpack 42 1 382922975241,
   unpack 42 1 482046457030,
   unpack 40 1 178685098677,
   unpack 42 1 3349980708038,
   unpack 41 1 397197615964,
   unpack 40 1 922758401595,
   unpack 39 1 488994327153,
   unpack 40 1 870909035089,
   unpack 41 1 1787305188294,
   unpack 41 1 76749270924,
   unpack 42 1 3439623792646,
   unpack 42 1 4134998563444,
   unpack 37 1 106277921701,
   unpack 81 1 133458245128669254390565,
   unpack 77 1 118510234633455223317377,
   unpack 72 1 349971403341451703572,
   unpack 68 1 285404134009014732695,
   unpack 65 1 3125070792417133984,
   unpack 63 1 7358549621549334921,
   unpack 60 1 57534345959574766,
   unpack 58 1 243284137206450121,
   unpack 56 1 17934992706829810,
   unpack 53 1 8837096236609167,
   unpack 52 1 999640288168123,
   unpack 50 1 916647222727400,
   unpack 47 1 2989138576651,
   unpack 46 1 57029708006599,
   unpack 43 1 64513334114,
   unpack 45 1 7596102285765,
   unpack 44 1 16253111153730,
   unpack 42 1 3315325612011,
   unpack 43 1 742149432047,
   unpack 43 1 7014048784253,
   unpack 42 1 3944236109637,
   unpack 42 1 92141840903,
   unpack 39 1 91292386219,
   unpack 44 1 13250725638322,
   unpack 41 1 230441050067,
   unpack 44 1 16308511360278,
   unpack 45 1 5863951046042,
   unpack 48 1 53668563841000,
   unpack 86 1 13779578761243768979937674,
   unpack 79 1 496578245628687872338813,
   unpack 75 1 9140882324164697654654,
   unpack 70 1 989613756887517789082,
   unpack 68 1 73779869522142611302,
   unpack 65 1 30111137726820346457,
   unpack 62 1 153622083800813591,
   unpack 60 1 990172376526439400,
   unpack 58 1 62016711581120720,
   unpack 56 1 56341400008948463,
   unpack 54 1 2443612854520464,
   unpack 52 1 4401594108494467,
   unpack 51 1 284512881551476,
   unpack 50 1 1041256320267923,
   unpack 50 1 131600050662605,
   unpack 50 1 1078123662795602,
   unpack 50 1 23920141166714,
   unpack 50 1 1080385172081880,
   unpack 50 1 60760513611952,
   unpack 50 1 1079853339355841,
   unpack 50 1 30583782120020,
   unpack 50 1 1086515816505627,
   unpack 50 1 53808754768886,
   unpack 50 1 1036287221540916,
   unpack 50 1 69988344464257,
   unpack 51 1 1695483457480437,
   unpack 51 1 255641360856774,
   unpack 52 1 3838327571631148,
   unpack 53 1 2181389701245273]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 29 54 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 29 54 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 29 54 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 29 54 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 29 54 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 29 54 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 29 54 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 29 54 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 29 54 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 29 54 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 29 54 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 29 54 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 29 54 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 29 54 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 29 54 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 29 54 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 29 54 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 29 54 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 29 54 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 29 54 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 29 54 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 29 54 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 29 54 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 29 54 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 29 54 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 29 54 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 29 54 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 29 54 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 29 54 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 29 54 d t 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 29 54 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29

end FermionOffset.Pt29s54

namespace FermionOffset.Pt29s55

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 121 1 2329227995784915872903807060280344576

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 115 1 43040375194313125954631784104973,
   unpack 110 1 268371061681104296808699928645811,
   unpack 105 1 30936019834098979015484678750496,
   unpack 107 1 33801550085928496604396901413336,
   unpack 95 1 37174259124760032488504074665,
   unpack 95 1 8989635404944466656506946320,
   unpack 100 1 9579642120990686677608080078,
   unpack 95 1 33424925929096109357017651318,
   unpack 89 1 17599708043041763933083231,
   unpack 88 1 235240993205995129435967476,
   unpack 99 1 138467430010512271274973434635,
   unpack 91 1 2401594914375291124203364108,
   unpack 87 1 543574106630983582489034,
   unpack 84 1 17798196356104160007766118,
   unpack 80 1 210981271227430773492537,
   unpack 96 1 8076900037708899033621483303,
   unpack 91 1 1942378162285740292823767918,
   unpack 80 1 954871262955842222046540,
   unpack 82 1 4622431141344910208768975,
   unpack 77 1 116026154136426099422943,
   unpack 74 1 15682006719426726531838,
   unpack 94 1 1259064039371436291157402552,
   unpack 86 1 60900848947820167230386170,
   unpack 84 1 4658999189895452085661096,
   unpack 78 1 252683013349749568537137,
   unpack 75 1 7840837389812709003167,
   unpack 72 1 923252875077565796690,
   unpack 70 1 145504867677541248677,
   unpack 91 1 462874386733921932757776687,
   unpack 84 1 18861822712187052225556057,
   unpack 81 1 598860649271353588101186,
   unpack 77 1 114738020064329700565444,
   unpack 72 1 3554379347011509363874,
   unpack 69 1 493691329607635482552,
   unpack 66 1 930229575976315031,
   unpack 64 1 16211767868277846857,
   unpack 89 1 20701210014083077671418791,
   unpack 81 1 243110568227184934395195,
   unpack 79 1 100734165765082412392455,
   unpack 69 1 513315102810732968647,
   unpack 69 1 81059969620640415984,
   unpack 63 1 7865487447420892938,
   unpack 65 1 5436663079218828219,
   unpack 60 1 1111578064354290298,
   unpack 58 1 35417893231597825,
   unpack 86 1 14904328245378576802032337,
   unpack 80 1 1025069758418986703946214,
   unpack 75 1 3842334852381285297139,
   unpack 71 1 2016803235388952098612,
   unpack 67 1 116144853638273471280,
   unpack 65 1 29879906957705687492,
   unpack 62 1 1001781247756049054,
   unpack 59 1 527257349025828451,
   unpack 54 1 15064080115196334,
   unpack 54 1 17184380501404534,
   unpack 84 1 4314890944262864854286137,
   unpack 77 1 124429787949577287374189,
   unpack 74 1 4653940575567691811709,
   unpack 66 1 3357706802047561561,
   unpack 64 1 3300759914420064370,
   unpack 61 1 2034886979145378924,
   unpack 60 1 264166156436677046,
   unpack 56 1 65279105318612403,
   unpack 54 1 1565449286832725,
   unpack 49 1 461232409345856,
   unpack 51 1 472386474675576,
   unpack 80 1 35403096558033826524662,
   unpack 76 1 64967404253080646147434,
   unpack 71 1 507521953576320313495,
   unpack 65 1 30703663749778089221,
   unpack 62 1 998010212556968078,
   unpack 59 1 477903168102845059,
   unpack 57 1 32031296017926892,
   unpack 55 1 35542281315467851,
   unpack 50 1 12955254656907,
   unpack 51 1 1946594284619709,
   unpack 46 1 7373358709451,
   unpack 48 1 220312676555684,
   unpack 80 1 285779827969156907965960,
   unpack 75 1 35557719045941557867756,
   unpack 70 1 195157170118924125006,
   unpack 65 1 32402043395066627899,
   unpack 61 1 301734917528175231,
   unpack 57 1 2897256482723429,
   unpack 56 1 760099357784796,
   unpack 51 1 2197379449468934,
   unpack 52 1 212262735333117,
   unpack 45 1 3307678408483,
   unpack 48 1 32685965406315,
   unpack 44 1 13491485626925,
   unpack 45 1 4690784226712,
   unpack 79 1 38452676340669652430159,
   unpack 74 1 18382942121028361378886,
   unpack 69 1 109553820385480418417,
   unpack 65 1 33736038428274963190,
   unpack 59 1 471491457652531506,
   unpack 57 1 131620107453482367,
   unpack 52 1 4080707297898887,
   unpack 54 1 14420545276770582,
   unpack 49 1 93733751033878,
   unpack 49 1 544671635646743,
   unpack 42 1 891572551205,
   unpack 46 1 56622977149404,
   unpack 42 1 3729263314118,
   unpack 43 1 8048771057576,
   unpack 78 1 71971263971578868278250,
   unpack 73 1 9282082772628625343226,
   unpack 69 1 147156882490318442638,
   unpack 64 1 15096229444569758612,
   unpack 60 1 232020117801391155,
   unpack 55 1 6425492108697636,
   unpack 54 1 155669014488470,
   unpack 52 1 4176742259290571,
   unpack 51 1 429663729281271,
   unpack 47 1 118183873210997,
   unpack 47 1 27647221282173,
   unpack 40 1 174492881121,
   unpack 43 1 443139326046,
   unpack 39 1 108444932753,
   unpack 41 1 13504991044,
   unpack 76 1 3504298162737537995108,
   unpack 73 1 7266491978251156607494,
   unpack 68 1 41678481849286320379,
   unpack 62 1 4567523217196537013,
   unpack 59 1 26166442475324567,
   unpack 54 1 16126681694760372,
   unpack 54 1 2956198212440027,
   unpack 52 1 4270619834766085,
   unpack 49 1 16842857195280,
   unpack 48 1 243436273098653,
   unpack 45 1 8531810833475,
   unpack 44 1 15250382659664,
   unpack 41 1 1830755514649,
   unpack 42 1 3447274818246,
   unpack 38 1 227489394695,
   unpack 40 1 950800873660,
   unpack 77 1 35982047527130095533267,
   unpack 72 1 3738196777306427425860,
   unpack 67 1 17467279072267311879,
   unpack 62 1 4209006781831165690,
   unpack 59 1 129157377370347378,
   unpack 55 1 29361156071955434,
   unpack 54 1 1967268286294735,
   unpack 51 1 2170520916918648,
   unpack 50 1 233778027451683,
   unpack 46 1 65974505436722,
   unpack 45 1 916576275146,
   unpack 38 1 24987231346,
   unpack 42 1 955736625780,
   unpack 38 1 50463544625,
   unpack 40 1 159986328821,
   unpack 36 1 10759901916,
   unpack 39 1 112478351520,
   unpack 76 1 16189209565789681856488,
   unpack 71 1 1962669945077079856667,
   unpack 66 1 12233923585384001373,
   unpack 62 1 4321663147544978855,
   unpack 57 1 1370625227598874,
   unpack 56 1 61628354073072113,
   unpack 53 1 170526155352659,
   unpack 52 1 3513373443150340,
   unpack 49 1 123001474947935,
   unpack 47 1 122305059761971,
   unpack 43 1 133179889547,
   unpack 43 1 6795004173375,
   unpack 39 1 415827405894,
   unpack 40 1 976519851430,
   unpack 36 1 1649373330,
   unpack 38 1 272804372729,
   unpack 34 1 470873875,
   unpack 37 1 137105640830,
   unpack 75 1 7893289300226918691747,
   unpack 70 1 983334674792050910053,
   unpack 65 1 1321138406655266406,
   unpack 61 1 2160807562720283339,
   unpack 58 1 34862895566862012,
   unpack 55 1 35332519056986959,
   unpack 54 1 4343580016950772,
   unpack 51 1 1962856465286009,
   unpack 49 1 98139809593034,
   unpack 46 1 61362063888777,
   unpack 44 1 1643275790550,
   unpack 39 1 548677044950,
   unpack 41 1 539716021138,
   unpack 37 1 108458187370,
   unpack 39 1 85185190649,
   unpack 36 1 67502437894,
   unpack 38 1 65612835321,
   unpack 35 1 29027709802,
   unpack 36 1 3424904201,
   unpack 75 1 6172833820699771789221,
   unpack 69 1 473717214055330168977,
   unpack 64 1 331504251203966488,
   unpack 60 1 1088717460736922992,
   unpack 58 1 59392190473795119,
   unpack 55 1 35385260807693231,
   unpack 53 1 1450185098357867,
   unpack 51 1 1865258342381383,
   unpack 48 1 17812944578594,
   unpack 46 1 63807500181280,
   unpack 43 1 1689049078510,
   unpack 42 1 3570775331341,
   unpack 38 1 214938583420,
   unpack 39 1 549610364116,
   unpack 37 1 20334678145,
   unpack 38 1 230510157850,
   unpack 36 1 2668162663,
   unpack 37 1 116743209647,
   unpack 35 1 697766241,
   unpack 35 1 31537875371,
   unpack 76 1 17401592064668013781251,
   unpack 67 1 127568279563853081315,
   unpack 63 1 571323174227961788,
   unpack 60 1 897261657603876542,
   unpack 57 1 1519667380758306,
   unpack 55 1 29089309165670468,
   unpack 53 1 1687475645058323,
   unpack 50 1 978595853280043,
   unpack 48 1 28844938165747,
   unpack 45 1 29214817975701,
   unpack 44 1 4210695901716,
   unpack 37 1 33048317541,
   unpack 40 1 103184649362,
   unpack 36 1 56422075837,
   unpack 39 1 132486868927,
   unpack 36 1 61336986005,
   unpack 37 1 19547912362,
   unpack 35 1 33684092008,
   unpack 36 1 5295434184,
   unpack 35 1 27427141303,
   unpack 35 1 7390650706,
   unpack 75 1 1249676387815804363473,
   unpack 66 1 70348784647194821650,
   unpack 63 1 2244481167700957953,
   unpack 60 1 973520050709254577,
   unpack 57 1 32602709730532029,
   unpack 55 1 31492107197425972,
   unpack 52 1 756056405664108,
   unpack 50 1 1022007168700260,
   unpack 47 1 29675109487409,
   unpack 45 1 34711553821840,
   unpack 38 1 29265941493,
   unpack 41 1 2179981230250,
   unpack 37 1 127365169291,
   unpack 40 1 839662598642,
   unpack 37 1 3910189549,
   unpack 38 1 238945113834,
   unpack 37 1 31640069215,
   unpack 37 1 110160783176,
   unpack 35 1 1601523816,
   unpack 35 1 29000678924,
   unpack 33 1 1943253026,
   unpack 33 1 8416381425,
   unpack 75 1 5227193623432464641540,
   unpack 68 1 261899109897888855634,
   unpack 63 1 2116559416797321463,
   unpack 60 1 881356616882819337,
   unpack 57 1 13207846848755079,
   unpack 55 1 27096041661764823,
   unpack 52 1 394979464721054,
   unpack 49 1 530091668070664,
   unpack 47 1 13753028070022,
   unpack 43 1 7500711613748,
   unpack 43 1 2084347330764,
   unpack 40 1 258321435641,
   unpack 40 1 197534951761,
   unpack 38 1 217121832102,
   unpack 39 1 114248467275,
   unpack 37 1 132371943675,
   unpack 37 1 9446638623,
   unpack 37 1 105174373485,
   unpack 37 1 33774778619,
   unpack 36 1 52884110336,
   unpack 35 1 6513858422,
   unpack 33 1 7988454880,
   unpack 34 1 3539654104,
   unpack 75 1 8802769567841741766124,
   unpack 69 1 539135339176541023806,
   unpack 62 1 688992231556650090,
   unpack 60 1 994659985488061308,
   unpack 57 1 9460637199316576,
   unpack 55 1 27331043577807979,
   unpack 52 1 686976660724662,
   unpack 49 1 523892651462613,
   unpack 47 1 33329076605153,
   unpack 44 1 16636325633876,
   unpack 39 1 50545153634,
   unpack 41 1 1811114322188,
   unpack 38 1 218649706525,
   unpack 39 1 531831921535,
   unpack 38 1 56195989758,
   unpack 38 1 251425326604,
   unpack 37 1 26635657794,
   unpack 37 1 109323790418,
   unpack 36 1 15306157353,
   unpack 35 1 30938784355,
   unpack 33 1 1796283670,
   unpack 34 1 2381039435,
   unpack 35 1 31039014987,
   unpack 35 1 5370137235,
   unpack 75 1 6823383141262880855145,
   unpack 70 1 886040202323675193261,
   unpack 64 1 3569245624055800821,
   unpack 61 1 1805863878049733217,
   unpack 58 1 53425643688408247,
   unpack 55 1 27788352368762938,
   unpack 52 1 413564363796023,
   unpack 49 1 488210164545235,
   unpack 47 1 2535304358927,
   unpack 44 1 14024416083735,
   unpack 43 1 1644829054144,
   unpack 39 1 488651282262,
   unpack 40 1 166426555346,
   unpack 39 1 457175358802,
   unpack 39 1 50323257288,
   unpack 39 1 413980111576,
   unpack 38 1 17217665298,
   unpack 38 1 221380705752,
   unpack 38 1 62529239536,
   unpack 37 1 117224173278,
   unpack 37 1 33735759975,
   unpack 36 1 57063001974,
   unpack 36 1 14959217741,
   unpack 35 1 25875417978,
   unpack 36 1 57796642521,
   unpack 73 1 397107789854519871580,
   unpack 70 1 887203572615771187587,
   unpack 66 1 16884391537138263356,
   unpack 62 1 3616225869080680059,
   unpack 59 1 133086875580920858,
   unpack 56 1 58601182120303126,
   unpack 53 1 1665552850448374,
   unpack 50 1 1106506407186957,
   unpack 48 1 3775863645586,
   unpack 46 1 59709121631907,
   unpack 44 1 3410528930095,
   unpack 41 1 2099978847085,
   unpack 38 1 2618648287,
   unpack 39 1 472929624045,
   unpack 39 1 99542073947,
   unpack 39 1 437784266322,
   unpack 38 1 17168099127,
   unpack 38 1 226981879080,
   unpack 38 1 63616172593,
   unpack 37 1 126714233311,
   unpack 37 1 24528325828,
   unpack 33 1 6556025436,
   unpack 35 1 27371991613,
   unpack 33 1 7414930151,
   unpack 35 1 4856757808,
   unpack 37 1 13717363420,
   unpack 76 1 16079161521817503155473,
   unpack 71 1 2181490173266180614820,
   unpack 67 1 23834840164578712302,
   unpack 63 1 8165797402828915665,
   unpack 60 1 133463454064402296,
   unpack 57 1 136306941543800192,
   unpack 55 1 7783228753567298,
   unpack 52 1 4268214559088118,
   unpack 50 1 105052731373577,
   unpack 48 1 257752108947254,
   unpack 46 1 10660083014469,
   unpack 44 1 13446361657497,
   unpack 41 1 420583823124,
   unpack 40 1 860817994991,
   unpack 32 1 3619387320,
   unpack 35 1 2278331558,
   unpack 38 1 64648273874,
   unpack 38 1 245530053204,
   unpack 39 1 131552575211,
   unpack 38 1 224713131702,
   unpack 38 1 63615859611,
   unpack 37 1 136954062764,
   unpack 38 1 67532257269,
   unpack 34 1 114110736,
   unpack 37 1 22806616882,
   unpack 39 1 510694477933,
   unpack 40 1 204236324616,
   unpack 79 1 47718485434370255820029,
   unpack 74 1 14464072891420915473468,
   unpack 69 1 138288400074379598536,
   unpack 65 1 32083760598301928316,
   unpack 62 1 770679801501230543,
   unpack 59 1 517346800278056499,
   unpack 57 1 32822640055724248,
   unpack 54 1 16585879698410143,
   unpack 52 1 577887728640942,
   unpack 50 1 1002517555057380,
   unpack 48 1 31641914527309,
   unpack 46 1 55591654332941,
   unpack 44 1 4230633898718,
   unpack 41 1 2119806396197,
   unpack 37 1 128870769287,
   unpack 41 1 524208853300,
   unpack 40 1 984726279011,
   unpack 37 1 114920588794,
   unpack 39 1 6204404272,
   unpack 39 1 512210217832,
   unpack 39 1 425899265442,
   unpack 39 1 14591908624,
   unpack 37 1 33469576999,
   unpack 40 1 1083349760144,
   unpack 40 1 85608561649,
   unpack 39 1 37674343901,
   unpack 43 1 7601480535185,
   unpack 45 1 6236969214577,
   unpack 82 1 901058855056445878423157,
   unpack 76 1 56714063845872264812168,
   unpack 71 1 473104410593389626875,
   unpack 67 1 125512921949783533344,
   unpack 64 1 3235277887691508062,
   unpack 61 1 1980365388570521117,
   unpack 58 1 4717035231949691,
   unpack 56 1 62565911588496365,
   unpack 54 1 3145512307824590,
   unpack 52 1 3911703413297740,
   unpack 50 1 112306652393767,
   unpack 48 1 277445659114585,
   unpack 47 1 11454314893984,
   unpack 47 1 108223688874759,
   unpack 46 1 1601796456722,
   unpack 46 1 69381869035881,
   unpack 46 1 2390189802433,
   unpack 46 1 67042565481730,
   unpack 46 1 1320041563971,
   unpack 47 1 105951322749734,
   unpack 47 1 34937669974179,
   unpack 46 1 67634654656224,
   unpack 46 1 3831442276855,
   unpack 46 1 67564726449934,
   unpack 46 1 99739221294,
   unpack 47 1 110746725342894,
   unpack 47 1 3818237050592,
   unpack 48 1 276009947406389,
   unpack 48 1 2155005762319]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 29 55 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 29 55 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 29 55 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 29 55 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 29 55 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 29 55 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 29 55 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 29 55 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 29 55 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 29 55 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 29 55 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 29 55 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 29 55 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 29 55 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 29 55 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 29 55 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 29 55 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 29 55 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 29 55 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 29 55 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 29 55 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 29 55 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 29 55 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 29 55 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 29 55 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 29 55 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 29 55 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 29 55 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 29 55 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 29 55 d t 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 29 55 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29

end FermionOffset.Pt29s55

namespace FermionOffset.Pt29s56

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 118 1 266153499473114484112975882535043072

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 112 1 481608465100315325191146828520095,
   unpack 106 1 553527906979686612218315550419,
   unpack 101 1 2422207728579322706595232681989,
   unpack 103 1 939020329041068796057966718062,
   unpack 94 1 17702260721419552196777382365,
   unpack 91 1 412032824429069285207034370,
   unpack 97 1 5627774022689507356982676458,
   unpack 91 1 2475287300535639810447544849,
   unpack 81 1 2158655880142109940272921,
   unpack 84 1 18008170682741011822109530,
   unpack 95 1 1311806738185259100187822688,
   unpack 87 1 5436543052756677427970241,
   unpack 85 1 6292382110732653983971860,
   unpack 81 1 1823166037816386306630215,
   unpack 77 1 34353793174720374298813,
   unpack 93 1 2114209373262964309310216668,
   unpack 87 1 142142063077791998105454725,
   unpack 78 1 35924890985706220969166,
   unpack 79 1 505001731044077721433965,
   unpack 73 1 8140028396200982636813,
   unpack 71 1 1787560614814111641133,
   unpack 91 1 367605802403271305871808566,
   unpack 83 1 7440247899958977574678945,
   unpack 80 1 146850294019423567119820,
   unpack 75 1 28492553313170813325521,
   unpack 72 1 955147429731706410905,
   unpack 68 1 1618980646327971260,
   unpack 67 1 33881486530706508938,
   unpack 88 1 73138598466330214651000468,
   unpack 81 1 2347140891387070489980442,
   unpack 77 1 13560213848737127709163,
   unpack 73 1 8940217985433313904681,
   unpack 68 1 261645691155257971173,
   unpack 65 1 32323675306459116987,
   unpack 63 1 2296412612151230395,
   unpack 61 1 1910060924650230163,
   unpack 86 1 12509939635853198861525300,
   unpack 77 1 36568009879554102196479,
   unpack 75 1 576945827417189979614,
   unpack 67 1 25931777577527412320,
   unpack 65 1 1388672597821149355,
   unpack 58 1 20048138157028992,
   unpack 61 1 244420952246194113,
   unpack 57 1 141819094582476153,
   unpack 55 1 5809547641824507,
   unpack 82 1 889359421093675959726909,
   unpack 77 1 129529237487653920840693,
   unpack 72 1 709198094438757083631,
   unpack 67 1 121080485715767939404,
   unpack 62 1 4458816464210880308,
   unpack 61 1 1742600557635170667,
   unpack 58 1 49609593366572134,
   unpack 56 1 61960284060671219,
   unpack 49 1 26136423032955,
   unpack 52 1 3467712575705058,
   unpack 81 1 118570779976275448869952,
   unpack 73 1 2328707605597193283885,
   unpack 71 1 487000019243446369159,
   unpack 64 1 1189414751164690480,
   unpack 61 1 371173934125124398,
   unpack 56 1 6405433851869865,
   unpack 56 1 756010618862671,
   unpack 53 1 7301371108301040,
   unpack 51 1 3886021082597,
   unpack 48 1 278084554869880,
   unpack 48 1 56686912548314,
   unpack 77 1 24605730308580482399222,
   unpack 73 1 7424462484575105625084,
   unpack 68 1 20558319667954581693,
   unpack 63 1 9186749913342500871,
   unpack 57 1 130631459476031101,
   unpack 51 1 2141303995985501,
   unpack 54 1 3016020967563530,
   unpack 52 1 4043785702804820,
   unpack 49 1 110739120508252,
   unpack 48 1 242037677835723,
   unpack 45 1 4997351273740,
   unpack 44 1 14629632130448,
   unpack 75 1 3985306094402085464446,
   unpack 71 1 2202853801226150921021,
   unpack 67 1 23892703657132138425,
   unpack 62 1 4315868094303623130,
   unpack 54 1 1240447616172614,
   unpack 53 1 1164921403165113,
   unpack 53 1 1802847809061138,
   unpack 50 1 982825708800938,
   unpack 49 1 124444546100368,
   unpack 46 1 55750303890842,
   unpack 44 1 1008034975526,
   unpack 42 1 3389073631102,
   unpack 41 1 543798853168,
   unpack 75 1 7881852596503239494846,
   unpack 70 1 1064455577302157522310,
   unpack 66 1 13697424300532037331,
   unpack 62 1 3896354148267144052,
   unpack 55 1 34142943705467966,
   unpack 52 1 3841741166143998,
   unpack 51 1 554796273622972,
   unpack 50 1 977023614806592,
   unpack 47 1 10319444540626,
   unpack 45 1 33341356003647,
   unpack 43 1 1554405201450,
   unpack 41 1 2093142746406,
   unpack 36 1 1591088465,
   unpack 39 1 432698672605,
   unpack 73 1 146121446268016591686,
   unpack 69 1 586701099124674874927,
   unpack 65 1 5584609072001351711,
   unpack 61 1 1762136727855635348,
   unpack 56 1 16340757014176568,
   unpack 51 1 43556471704618,
   unpack 51 1 319077702190063,
   unpack 49 1 483699048316731,
   unpack 47 1 15351479947815,
   unpack 44 1 15868095237081,
   unpack 43 1 1206168632587,
   unpack 38 1 265560156486,
   unpack 39 1 30998300106,
   unpack 34 1 15442795932,
   unpack 37 1 23469360270,
   unpack 72 1 339040795500921862281,
   unpack 69 1 454389967837799816854,
   unpack 64 1 1425137795939596388,
   unpack 59 1 449726682499444083,
   unpack 55 1 8318539196061279,
   unpack 52 1 3815064829809448,
   unpack 50 1 77008753419281,
   unpack 49 1 427716421799246,
   unpack 46 1 4883769818272,
   unpack 44 1 16113603347980,
   unpack 42 1 964929044203,
   unpack 40 1 1029043400583,
   unpack 32 1 1014464243,
   unpack 38 1 216768079662,
   unpack 34 1 15684061205,
   unpack 36 1 55545536905,
   unpack 74 1 4447772519115516601016,
   unpack 67 1 146108364285333045271,
   unpack 63 1 249334510208821390,
   unpack 58 1 237999877058027493,
   unpack 55 1 7848497150206451,
   unpack 52 1 3385243197868478,
   unpack 51 1 521499079172270,
   unpack 48 1 218655499227961,
   unpack 46 1 8089263742563,
   unpack 43 1 7815465671639,
   unpack 42 1 932576123622,
   unpack 38 1 212866754842,
   unpack 38 1 19221772573,
   unpack 32 1 505999981,
   unpack 36 1 9851978730,
   unpack 31 1 204215796,
   unpack 35 1 7234580141,
   unpack 73 1 1730818049941115929469,
   unpack 67 1 119290169299725768018,
   unpack 62 1 793423058797543109,
   unpack 58 1 276087298013374209,
   unpack 53 1 599550655133238,
   unpack 53 1 6953731701780985,
   unpack 50 1 247095149753698,
   unpack 48 1 244400512413186,
   unpack 45 1 3039534196836,
   unpack 43 1 8604048978874,
   unpack 40 1 211534035345,
   unpack 39 1 503848007337,
   unpack 35 1 5734829073,
   unpack 37 1 104211976474,
   unpack 33 1 1915859542,
   unpack 35 1 27080889809,
   unpack 31 1 55093932,
   unpack 34 1 13308542251,
   unpack 72 1 63801080859691922024,
   unpack 66 1 56588546420460176244,
   unpack 61 1 157480066466990275,
   unpack 57 1 124798131076624689,
   unpack 54 1 154973199368818,
   unpack 52 1 3651796354023967,
   unpack 50 1 159342935206775,
   unpack 47 1 133819008176160,
   unpack 45 1 534242955401,
   unpack 42 1 4182573868738,
   unpack 41 1 493145805746,
   unpack 37 1 117299573221,
   unpack 37 1 1705980772,
   unpack 34 1 14684385682,
   unpack 35 1 1827009549,
   unpack 33 1 7903544391,
   unpack 34 1 3159137739,
   unpack 31 1 1880544902,
   unpack 33 1 2112559258,
   unpack 72 1 1106581649150706859722,
   unpack 63 1 7643611338526394171,
   unpack 61 1 489191832869890849,
   unpack 56 1 60310042959487908,
   unpack 54 1 1251308525691619,
   unpack 52 1 3622678018767221,
   unpack 49 1 33480361743033,
   unpack 47 1 132850095632295,
   unpack 45 1 6410743738610,
   unpack 42 1 4353962110276,
   unpack 40 1 269831191753,
   unpack 38 1 253035093692,
   unpack 36 1 16953276622,
   unpack 36 1 57773318437,
   unpack 34 1 3096739186,
   unpack 34 1 15902529937,
   unpack 33 1 1874325584,
   unpack 33 1 7373349360,
   unpack 31 1 176964438,
   unpack 31 1 1966767679,
   unpack 72 1 248002302060490521154,
   unpack 63 1 7090495150066708835,
   unpack 60 1 255837666910149079,
   unpack 56 1 64429846610545845,
   unpack 54 1 2996110188483870,
   unpack 51 1 2081187513096812,
   unpack 49 1 28306394395645,
   unpack 46 1 69419937855303,
   unpack 45 1 6422683584951,
   unpack 41 1 2045690987045,
   unpack 40 1 172675793843,
   unpack 36 1 62160498977,
   unpack 37 1 24919742412,
   unpack 33 1 8391015207,
   unpack 35 1 5578937600,
   unpack 33 1 7351501376,
   unpack 33 1 548797274,
   unpack 31 1 1811041893,
   unpack 32 1 620816876,
   unpack 28 1 238181538,
   unpack 30 1 195197174,
   unpack 70 1 25754428700968940423,
   unpack 65 1 28515644692100652339,
   unpack 56 1 71583088686266719,
   unpack 57 1 126886996390342735,
   unpack 53 1 1525658201641737,
   unpack 51 1 2202437128939204,
   unpack 48 1 16167342072375,
   unpack 47 1 112017976422078,
   unpack 44 1 4010209143664,
   unpack 42 1 3519732892911,
   unpack 38 1 66460694896,
   unpack 38 1 218530500847,
   unpack 35 1 2825456584,
   unpack 36 1 54163623271,
   unpack 34 1 2526610967,
   unpack 34 1 15493502853,
   unpack 33 1 1741141948,
   unpack 33 1 6587806089,
   unpack 31 1 402919679,
   unpack 31 1 1758775396,
   unpack 26 1 63865623,
   unpack 28 1 222458169,
   unpack 71 1 295078194424935716956,
   unpack 65 1 30737055475461411675,
   unpack 59 1 1083705130260520,
   unpack 57 1 113666672394413812,
   unpack 53 1 1335498778059242,
   unpack 51 1 1970761348811924,
   unpack 48 1 6284166308117,
   unpack 46 1 57778717078740,
   unpack 44 1 3119854612199,
   unpack 39 1 440210099546,
   unpack 39 1 109799894891,
   unpack 35 1 29376838126,
   unpack 37 1 32951405571,
   unpack 35 1 26697175150,
   unpack 35 1 3350021438,
   unpack 34 1 14255391208,
   unpack 34 1 4171465325,
   unpack 32 1 3789224240,
   unpack 32 1 150009211,
   unpack 30 1 998233232,
   unpack 30 1 173090757,
   unpack 29 1 529577383,
   unpack 30 1 262311116,
   unpack 70 1 182705514070544209263,
   unpack 65 1 35536662415482966840,
   unpack 61 1 324769615647763786,
   unpack 56 1 70583307190004818,
   unpack 53 1 237886386162217,
   unpack 51 1 1748650599445251,
   unpack 48 1 33929979866727,
   unpack 46 1 57180326921736,
   unpack 43 1 792606315240,
   unpack 40 1 948741164928,
   unpack 37 1 18524806275,
   unpack 37 1 111315031225,
   unpack 35 1 7153068559,
   unpack 36 1 53048186562,
   unpack 34 1 1407321678,
   unpack 34 1 16833506862,
   unpack 33 1 707037945,
   unpack 33 1 6783285630,
   unpack 32 1 603005474,
   unpack 32 1 3391911425,
   unpack 30 1 3547819,
   unpack 28 1 220657665,
   unpack 28 1 263709584,
   unpack 29 1 409251265,
   unpack 72 1 327527299771148027676,
   unpack 66 1 70147220256855769603,
   unpack 62 1 732233924387174401,
   unpack 57 1 115106600145186801,
   unpack 54 1 1021025405834162,
   unpack 51 1 1891511204893708,
   unpack 48 1 9124572204262,
   unpack 46 1 54081528355358,
   unpack 44 1 3107360436314,
   unpack 40 1 998227444275,
   unpack 39 1 120394004376,
   unpack 36 1 63299466460,
   unpack 36 1 3959458448,
   unpack 34 1 17156262515,
   unpack 35 1 2139529837,
   unpack 34 1 15858927546,
   unpack 34 1 2846645135,
   unpack 33 1 6822583475,
   unpack 33 1 1330629345,
   unpack 31 1 2102932068,
   unpack 32 1 801521626,
   unpack 32 1 3295813368,
   unpack 32 1 534599047,
   unpack 32 1 3649809262,
   unpack 32 1 248049896,
   unpack 71 1 313374935296202720611,
   unpack 67 1 128745148149043617307,
   unpack 63 1 1921879786391212020,
   unpack 58 1 260046671522827373,
   unpack 55 1 4637259064446841,
   unpack 52 1 3922887715446192,
   unpack 49 1 24373160901044,
   unpack 47 1 125366378108711,
   unpack 44 1 76559462845,
   unpack 43 1 6633998009685,
   unpack 40 1 260600759523,
   unpack 37 1 121680340335,
   unpack 36 1 16591650418,
   unpack 35 1 26339620528,
   unpack 33 1 1568225328,
   unpack 34 1 16399280656,
   unpack 34 1 2985203404,
   unpack 33 1 7496000509,
   unpack 32 1 78799343,
   unpack 31 1 1774792138,
   unpack 28 1 213987397,
   unpack 30 1 46049722,
   unpack 32 1 3827671000,
   unpack 33 1 2081340794,
   unpack 32 1 4232732781,
   unpack 32 1 3398409220,
   unpack 72 1 760165584693728393212,
   unpack 68 1 249926263550256022241,
   unpack 64 1 3357508639606632280,
   unpack 60 1 911324895855639286,
   unpack 57 1 35928083569036118,
   unpack 54 1 14165759606977557,
   unpack 51 1 261447202218205,
   unpack 49 1 453071573271147,
   unpack 46 1 2794163977046,
   unpack 44 1 15666255144376,
   unpack 42 1 854449043438,
   unpack 38 1 215913874782,
   unpack 37 1 23400748491,
   unpack 35 1 32838011757,
   unpack 31 1 77337834,
   unpack 34 1 2299061630,
   unpack 32 1 15921009,
   unpack 34 1 13716147185,
   unpack 34 1 3209093034,
   unpack 32 1 3442865027,
   unpack 31 1 196980482,
   unpack 33 1 6764410331,
   unpack 33 1 1984592847,
   unpack 32 1 888911524,
   unpack 31 1 2102830917,
   unpack 34 1 14988263613,
   unpack 32 1 3700683366,
   unpack 75 1 4419025187726312651955,
   unpack 70 1 950051764135395623335,
   unpack 65 1 2621895001521308563,
   unpack 62 1 3501534102765046916,
   unpack 58 1 17899690921176336,
   unpack 55 1 35152619185291357,
   unpack 53 1 1291609737623686,
   unpack 51 1 1734464587871437,
   unpack 48 1 27625307104661,
   unpack 46 1 61906673078015,
   unpack 44 1 2750355084895,
   unpack 41 1 2190903755409,
   unpack 39 1 97605139748,
   unpack 38 1 251061610199,
   unpack 37 1 28783801428,
   unpack 36 1 16637341790,
   unpack 37 1 107529974777,
   unpack 34 1 1255613184,
   unpack 36 1 15563758832,
   unpack 36 1 51931546378,
   unpack 34 1 14348376011,
   unpack 35 1 4996439148,
   unpack 34 1 14219595228,
   unpack 36 1 63119859041,
   unpack 35 1 141568338,
   unpack 35 1 32030238849,
   unpack 38 1 214991175011,
   unpack 40 1 190850979293,
   unpack 79 1 148605826877498583131476,
   unpack 72 1 3814261998048532914336,
   unpack 67 1 26119615878650536527,
   unpack 64 1 13877181143589508657,
   unpack 60 1 86788263526440018,
   unpack 57 1 132088591029818625,
   unpack 55 1 7393552053952884,
   unpack 52 1 4370117947652753,
   unpack 50 1 151675609557818,
   unpack 48 1 249569944541831,
   unpack 46 1 3915610570978,
   unpack 45 1 28338933255971,
   unpack 44 1 4033130250493,
   unpack 43 1 6945054005399,
   unpack 43 1 1999201595325,
   unpack 43 1 6788373159505,
   unpack 42 1 8421859171,
   unpack 42 1 4293747478705,
   unpack 42 1 2397253424,
   unpack 43 1 6706165263072,
   unpack 43 1 2096051082851,
   unpack 43 1 6640162076670,
   unpack 42 1 68599320234,
   unpack 42 1 4244668898684,
   unpack 42 1 224128848035,
   unpack 43 1 6818864996732,
   unpack 43 1 242102965671,
   unpack 44 1 15618369373269,
   unpack 44 1 3234941160725]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 29 56 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 29 56 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 29 56 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 29 56 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 29 56 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 29 56 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 29 56 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 29 56 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 29 56 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 29 56 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 29 56 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 29 56 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 29 56 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 29 56 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 29 56 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 29 56 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 29 56 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 29 56 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 29 56 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 29 56 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 29 56 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 29 56 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 29 56 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 29 56 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 29 56 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 29 56 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 29 56 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 29 56 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 29 56 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 29 56 d t 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 29 56 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29

end FermionOffset.Pt29s56

namespace FermionOffset.Pt29s57

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 128 1 270141183460469231731687303715884105728

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 122 1 527402358711901972851206937785754467,
   unpack 116 1 1414283172605969521690414390722080,
   unpack 111 1 2471903048931259557834729625945185,
   unpack 113 1 1199883307986560238501633179880292,
   unpack 104 1 18948455749519676985906473669097,
   unpack 101 1 571044428359866841965935262667,
   unpack 108 1 79463896370542912441147530632749,
   unpack 102 1 3889429936894592236113532454474,
   unpack 94 1 18162918590074542657619568049,
   unpack 94 1 18966801929244679620451435577,
   unpack 105 1 2053839672426989126512477580060,
   unpack 98 1 66205898051424786194889432650,
   unpack 95 1 7621777936016368501894595423,
   unpack 90 1 1152070270253471051339755287,
   unpack 87 1 37165265294086172995968449,
   unpack 102 1 92090642386878558091261725905,
   unpack 97 1 135001903790184180955061343776,
   unpack 89 1 14851414701926742775971288,
   unpack 89 1 505004536562964057148181984,
   unpack 82 1 4606705139518298377643598,
   unpack 81 1 1865350155673602924988022,
   unpack 101 1 380142252220159783162584516758,
   unpack 91 1 2114144132914407821224699846,
   unpack 90 1 162483545768096281940778213,
   unpack 84 1 16839574141047461867609058,
   unpack 82 1 1075344826410441733142201,
   unpack 78 1 16714259866882274577632,
   unpack 76 1 5968237143944028206753,
   unpack 98 1 76419398137742381603890284333,
   unpack 91 1 2329238721772550377064899678,
   unpack 87 1 18176984402691785539161639,
   unpack 83 1 9144979075403867086496071,
   unpack 78 1 257562548197786116903803,
   unpack 75 1 29693440528373215522065,
   unpack 71 1 310615067463998785447,
   unpack 70 1 1173756723245768898559,
   unpack 96 1 17001447817069933124561860093,
   unpack 84 1 17808682122149346204353522,
   unpack 85 1 718327163277924115721740,
   unpack 74 1 14638429545780507446527,
   unpack 75 1 8175484712847189149617,
   unpack 70 1 1089148296624301635116,
   unpack 71 1 566577374056072439005,
   unpack 67 1 139348502645236788055,
   unpack 64 1 2886144188519945870,
   unpack 92 1 1167931356386306175272206551,
   unpack 87 1 138966280832823812066765403,
   unpack 82 1 453257592258919263850564,
   unpack 76 1 62009432526595653709957,
   unpack 70 1 244662665432801804970,
   unpack 70 1 937034945159212435369,
   unpack 67 1 9200501505381612913,
   unpack 66 1 62618536278364203594,
   unpack 58 1 72023643632770090,
   unpack 62 1 3597841941300158109,
   unpack 91 1 303323445652854851490359005,
   unpack 83 1 7613973320478461506582614,
   unpack 80 1 304843060776866938912,
   unpack 74 1 1922164369324862645153,
   unpack 71 1 516262096266009363017,
   unpack 67 1 33417326545163242019,
   unpack 66 1 6769613944490957678,
   unpack 62 1 4257637494095131814,
   unpack 62 1 1066542838910962766,
   unpack 58 1 278115674405063012,
   unpack 58 1 37160120644490065,
   unpack 88 1 74209929980899986686688676,
   unpack 83 1 8036268276034436350964119,
   unpack 78 1 54779394737443444589039,
   unpack 74 1 14176073794045174095732,
   unpack 69 1 516710877677956441880,
   unpack 66 1 58059479436499262581,
   unpack 63 1 1988151999959226834,
   unpack 62 1 4022288939028277967,
   unpack 59 1 109637998438590516,
   unpack 58 1 248266505623262562,
   unpack 55 1 2867001469317693,
   unpack 54 1 16719538624685215,
   unpack 86 1 16468235466220523280780664,
   unpack 82 1 3680397590967934921955595,
   unpack 77 1 29900109961204745410785,
   unpack 73 1 7115085932938384194835,
   unpack 67 1 36502106485093628882,
   unpack 65 1 4983186074436592865,
   unpack 63 1 870893023163815426,
   unpack 60 1 874679482937320049,
   unpack 59 1 104933528704358315,
   unpack 56 1 56728398944426160,
   unpack 55 1 7206334456225805,
   unpack 52 1 3521011949212797,
   unpack 51 1 398005204959894,
   unpack 83 1 1585190070665690536077353,
   unpack 80 1 944380561713313339242551,
   unpack 76 1 11382799712903327165934,
   unpack 72 1 3635456016939535219951,
   unpack 65 1 9148426852552527245,
   unpack 62 1 362070962656581853,
   unpack 61 1 172715410711012568,
   unpack 60 1 919837202872167503,
   unpack 57 1 3026875597304150,
   unpack 55 1 34100094668331176,
   unpack 53 1 309650907777629,
   unpack 51 1 2144236450005034,
   unpack 49 1 102133335574070,
   unpack 48 1 258224352725647,
   unpack 82 1 645794660747933220020092,
   unpack 79 1 486327629790117595667653,
   unpack 75 1 5988831057805505483971,
   unpack 70 1 1039665709684865999619,
   unpack 63 1 875774778390548219,
   unpack 61 1 2231508326600646031,
   unpack 60 1 132868327712467775,
   unpack 59 1 490633108985968982,
   unpack 57 1 33802019549131771,
   unpack 55 1 27361348377444177,
   unpack 53 1 2025946742060226,
   unpack 50 1 882082901684912,
   unpack 49 1 49060644762735,
   unpack 46 1 68421068515089,
   unpack 46 1 3129321287408,
   unpack 82 1 509581687373701946074130,
   unpack 78 1 299723823943964503444673,
   unpack 74 1 2948347019736898960110,
   unpack 68 1 221690288568511322177,
   unpack 64 1 1828560854988226888,
   unpack 62 1 3762817211826740305,
   unpack 60 1 179230598232172598,
   unpack 58 1 254223799070906441,
   unpack 56 1 13367061434935232,
   unpack 54 1 15725718289375023,
   unpack 51 1 190981660828263,
   unpack 50 1 1029758029316027,
   unpack 45 1 7958419955893,
   unpack 47 1 140548054277673,
   unpack 44 1 14296792542370,
   unpack 46 1 54136222090050,
   unpack 84 1 3827485049769725310850893,
   unpack 77 1 143896079656927655080887,
   unpack 73 1 1133267746822913266874,
   unpack 66 1 64627767705340250393,
   unpack 65 1 7465142149019018100,
   unpack 61 1 2039421192346500337,
   unpack 60 1 19125941764979474,
   unpack 57 1 122858078122562525,
   unpack 56 1 11350391243943989,
   unpack 53 1 7095007022282286,
   unpack 52 1 1006867879798138,
   unpack 46 1 57723422301606,
   unpack 48 1 26434705256169,
   unpack 43 1 207134651404,
   unpack 46 1 14264794918475,
   unpack 43 1 2137224135251,
   unpack 45 1 8302090271706,
   unpack 83 1 1306388224850918119013762,
   unpack 76 1 69714881560413444275011,
   unpack 72 1 1059012117211200975455,
   unpack 68 1 226918115952238279878,
   unpack 64 1 4300327554612503437,
   unpack 62 1 4332380536020021932,
   unpack 59 1 16858215870599164,
   unpack 58 1 232279050725603096,
   unpack 55 1 5874651193073678,
   unpack 53 1 8575612291634354,
   unpack 50 1 271718774772968,
   unpack 49 1 510669154035322,
   unpack 43 1 285694133670,
   unpack 46 1 64019006896052,
   unpack 42 1 113618699324,
   unpack 44 1 16874048890368,
   unpack 40 1 196008330076,
   unpack 43 1 8099612081161,
   unpack 82 1 551901161666594954286075,
   unpack 75 1 34627967800950742458488,
   unpack 71 1 526463890812626668791,
   unpack 67 1 126754547184544055708,
   unpack 64 1 2729002569359498813,
   unpack 62 1 3597632145305212966,
   unpack 60 1 284672700372727202,
   unpack 57 1 126883602895820810,
   unpack 55 1 4030809110389507,
   unpack 52 1 4243075931182777,
   unpack 50 1 19405109228233,
   unpack 47 1 119891103856142,
   unpack 47 1 19110817879529,
   unpack 44 1 16513941114467,
   unpack 45 1 6367852501641,
   unpack 43 1 8402246967161,
   unpack 43 1 173059524081,
   unpack 42 1 3424098856030,
   unpack 42 1 894916146984,
   unpack 81 1 439308184365670044115157,
   unpack 74 1 14860887867918893687847,
   unpack 70 1 231570646086313475505,
   unpack 67 1 113287597363194513760,
   unpack 64 1 3281225375515894089,
   unpack 61 1 2263392982877574641,
   unpack 59 1 103805581808617166,
   unpack 57 1 121582659720141591,
   unpack 54 1 57765941600383,
   unpack 52 1 4169188641322777,
   unpack 49 1 42412286399797,
   unpack 48 1 237530577389682,
   unpack 45 1 6113534512601,
   unpack 45 1 32296369561871,
   unpack 44 1 3215413860270,
   unpack 44 1 13719994062477,
   unpack 42 1 398230071872,
   unpack 42 1 4353439366406,
   unpack 41 1 340368277727,
   unpack 40 1 1064655949679,
   unpack 82 1 624300562990637172446892,
   unpack 72 1 4254237390242911856480,
   unpack 70 1 262095347181524058173,
   unpack 66 1 64015785924427215548,
   unpack 64 1 2818761747369365516,
   unpack 61 1 1857312589485421541,
   unpack 59 1 73193734995313066,
   unpack 56 1 60631815406607618,
   unpack 55 1 8470805299163493,
   unpack 51 1 1864671476023199,
   unpack 50 1 241623777369055,
   unpack 45 1 32927214547562,
   unpack 46 1 6604150572200,
   unpack 41 1 1931156762915,
   unpack 44 1 952592382974,
   unpack 42 1 3917699532422,
   unpack 43 1 2038876527005,
   unpack 40 1 827072574801,
   unpack 41 1 266353664096,
   unpack 37 1 23329092500,
   unpack 39 1 84904718278,
   unpack 78 1 58002619029381934738948,
   unpack 74 1 15632011295162454781939,
   unpack 69 1 32840586311072018925,
   unpack 66 1 64766431657392186583,
   unpack 64 1 3808018314757104731,
   unpack 61 1 1807815350499997918,
   unpack 58 1 1043637519693380,
   unpack 56 1 67644403989333304,
   unpack 54 1 3763069613795012,
   unpack 51 1 2151988776728604,
   unpack 48 1 28598465429098,
   unpack 47 1 127279515412956,
   unpack 44 1 398411656798,
   unpack 45 1 28934277475359,
   unpack 44 1 4224510343334,
   unpack 43 1 8710070336740,
   unpack 42 1 874052930115,
   unpack 42 1 3434028093833,
   unpack 40 1 183759049069,
   unpack 40 1 902161525899,
   unpack 39 1 114205517438,
   unpack 38 1 243177321520,
   unpack 81 1 601559519977602231165502,
   unpack 74 1 18528209814519106448211,
   unpack 70 1 216858623491783162323,
   unpack 66 1 67905909370332122399,
   unpack 63 1 950166409374855908,
   unpack 60 1 1143843406058487335,
   unpack 58 1 10923206457085922,
   unpack 55 1 35295659780155134,
   unpack 54 1 3459091077424816,
   unpack 49 1 541938682856692,
   unpack 49 1 106793790331615,
   unpack 46 1 53218790399725,
   unpack 46 1 9379904804249,
   unpack 44 1 15998962048478,
   unpack 45 1 6879486088972,
   unpack 43 1 8703220233727,
   unpack 43 1 1387615981453,
   unpack 41 1 2062891998304,
   unpack 42 1 1092060327096,
   unpack 39 1 452659423043,
   unpack 38 1 40662042810,
   unpack 38 1 221871799752,
   unpack 40 1 206154917486,
   unpack 79 1 10445173963104569353023,
   unpack 75 1 32029697757835509723083,
   unpack 71 1 560426338850985366447,
   unpack 67 1 120543583736429432742,
   unpack 63 1 2288835834030636006,
   unpack 60 1 985394490397162571,
   unpack 58 1 49181228736759119,
   unpack 55 1 33957670571727223,
   unpack 53 1 1444630475709379,
   unpack 50 1 985306545450919,
   unpack 48 1 54876312747980,
   unpack 47 1 106689912881829,
   unpack 42 1 150447851273,
   unpack 45 1 30392633459735,
   unpack 43 1 25837378253,
   unpack 44 1 14573727191839,
   unpack 42 1 632771460567,
   unpack 42 1 3461315720183,
   unpack 41 1 532868359289,
   unpack 41 1 1685669949334,
   unpack 40 1 211223095718,
   unpack 39 1 70832004185,
   unpack 40 1 974898746905,
   unpack 38 1 215730574767,
   unpack 82 1 814587037752962541396854,
   unpack 76 1 65460994041112648572474,
   unpack 71 1 64267478908886632083,
   unpack 67 1 136088626729103318537,
   unpack 63 1 1091715109956618079,
   unpack 61 1 1934589320981948662,
   unpack 58 1 46807095492860288,
   unpack 56 1 54262853715209024,
   unpack 53 1 1239993755799560,
   unpack 51 1 1933995624989106,
   unpack 48 1 56418270657680,
   unpack 46 1 57211199492661,
   unpack 46 1 16173403033790,
   unpack 41 1 207658136966,
   unpack 45 1 7445679371097,
   unpack 43 1 7377071406015,
   unpack 43 1 1014531682342,
   unpack 41 1 2149938825986,
   unpack 42 1 710084641187,
   unpack 40 1 1047269010306,
   unpack 41 1 351685294296,
   unpack 41 1 1711287308781,
   unpack 41 1 123839551186,
   unpack 40 1 1075213000882,
   unpack 41 1 272072165435,
   unpack 81 1 234089369129876563681288,
   unpack 77 1 130635803263940475973845,
   unpack 72 1 157960548484434283092,
   unpack 68 1 240474458188359131893,
   unpack 65 1 5817963520388040194,
   unpack 62 1 3825247741825147293,
   unpack 59 1 31660445688026304,
   unpack 57 1 116538621730230225,
   unpack 54 1 1719674505228397,
   unpack 52 1 4362636545314349,
   unpack 50 1 280105485501730,
   unpack 46 1 67299809898309,
   unpack 45 1 8146930810492,
   unpack 43 1 7802869512281,
   unpack 42 1 862352374034,
   unpack 44 1 14907432313325,
   unpack 43 1 875422026600,
   unpack 43 1 7405687588155,
   unpack 42 1 692810254354,
   unpack 41 1 1973453475073,
   unpack 40 1 24080397163,
   unpack 40 1 896079118715,
   unpack 41 1 2168193633034,
   unpack 42 1 864857759578,
   unpack 41 1 1861224101811,
   unpack 41 1 1728457116905,
   unpack 83 1 1141834055944252113548216,
   unpack 78 1 264500213595660077943422,
   unpack 74 1 4614086730329651734499,
   unpack 70 1 895638132574882386398,
   unpack 66 1 908731780536806618,
   unpack 64 1 14104588722174288250,
   unpack 61 1 362636216520289100,
   unpack 58 1 263136898883280137,
   unpack 56 1 12464207133002379,
   unpack 54 1 14124783620866807,
   unpack 51 1 103260396071625,
   unpack 45 1 33331020049871,
   unpack 47 1 25555718087293,
   unpack 44 1 16524304695495,
   unpack 42 1 1036568507995,
   unpack 44 1 3249644243556,
   unpack 42 1 396397671996,
   unpack 43 1 7473905779955,
   unpack 43 1 836454301037,
   unpack 40 1 917818084019,
   unpack 41 1 332160653725,
   unpack 42 1 4237687205757,
   unpack 41 1 333890036190,
   unpack 40 1 177976059536,
   unpack 41 1 327858058722,
   unpack 44 1 13576220930061,
   unpack 45 1 28732954999813,
   unpack 85 1 4861741127631212750543921,
   unpack 80 1 918737456254766897256608,
   unpack 75 1 5607699816537500207278,
   unpack 72 1 3542706812144407369894,
   unpack 68 1 39768010619344099134,
   unpack 65 1 32455079046266631346,
   unpack 63 1 2082696674488848045,
   unpack 60 1 959894692435861906,
   unpack 57 1 9715903287687086,
   unpack 55 1 35471843521889261,
   unpack 53 1 873322592358315,
   unpack 51 1 1819839372273089,
   unpack 46 1 3836270628976,
   unpack 48 1 257891846086912,
   unpack 46 1 8328605951638,
   unpack 45 1 6854808697857,
   unpack 46 1 58706422133343,
   unpack 42 1 3746651538850,
   unpack 44 1 113673732288,
   unpack 43 1 8353685796846,
   unpack 44 1 13640778185365,
   unpack 43 1 7986835010242,
   unpack 41 1 118241597842,
   unpack 44 1 15885324338245,
   unpack 44 1 15428290457769,
   unpack 41 1 2173450864856,
   unpack 45 1 29770928135838,
   unpack 48 1 59382960892537,
   unpack 88 1 33769240740768225006609424,
   unpack 81 1 2198549915199761248819755,
   unpack 77 1 32737121584118951053180,
   unpack 73 1 8544813213450476728267,
   unpack 70 1 227458653871899435097,
   unpack 67 1 116134179332276437051,
   unpack 64 1 1746772228792283616,
   unpack 62 1 3773895744175361039,
   unpack 59 1 93982628178131082,
   unpack 57 1 139720939484628307,
   unpack 56 1 15524372228272848,
   unpack 54 1 15825491232179100,
   unpack 53 1 1520202980474138,
   unpack 52 1 3973833689486299,
   unpack 52 1 418802182336046,
   unpack 52 1 3870824333451737,
   unpack 52 1 846778860010710,
   unpack 52 1 3668768719988407,
   unpack 52 1 725653965586441,
   unpack 52 1 3777820840827925,
   unpack 52 1 794688904077443,
   unpack 52 1 3691727559702060,
   unpack 52 1 771028977110182,
   unpack 52 1 3654261767543389,
   unpack 52 1 1055566686332416,
   unpack 52 1 3779394010763473,
   unpack 53 1 1547349220994468,
   unpack 53 1 8259394349877856,
   unpack 53 1 1615370182559009]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 29 57 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 29 57 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 29 57 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 29 57 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 29 57 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 29 57 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 29 57 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 29 57 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 29 57 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 29 57 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 29 57 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 29 57 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 29 57 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 29 57 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 29 57 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 29 57 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 29 57 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 29 57 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 29 57 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 29 57 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 29 57 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 29 57 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 29 57 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 29 57 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 29 57 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 29 57 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 29 57 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 29 57 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 29 57 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 29 57 d t 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 29 57 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29

end FermionOffset.Pt29s57

namespace FermionOffset.Pt29s58

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 128 1 270141183460469231731687303715884105728

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 122 1 483624144154469042060075068935333693,
   unpack 116 1 1849073964266439831458010729924869,
   unpack 111 1 2475041280652476625258330734687545,
   unpack 113 1 1517392639904135554829390081101473,
   unpack 105 1 32608590774904338990014574749386,
   unpack 100 1 89160109500901559727361260198,
   unpack 108 1 72667274571933219309363747519046,
   unpack 102 1 3891426039878804670913155157331,
   unpack 96 1 62186886725328621150655004882,
   unpack 94 1 19201289274169183362392456092,
   unpack 105 1 1525151274015889545956432291687,
   unpack 98 1 38239453717027123228762922339,
   unpack 95 1 7022982143211543710947649562,
   unpack 90 1 1124424815846855998524974077,
   unpack 87 1 36319531940022032304377436,
   unpack 102 1 412227117985224029512113660058,
   unpack 97 1 127462928437382616651216999428,
   unpack 90 1 222956175027063757185410720,
   unpack 89 1 482544444640964606647402431,
   unpack 82 1 4729707983145734342949592,
   unpack 80 1 1200526142344423914002551,
   unpack 101 1 357321172773684305913266724040,
   unpack 87 1 31775055855979345414231588,
   unpack 90 1 167233539585897234292773420,
   unpack 84 1 15859618397273197490063605,
   unpack 82 1 938599448122893071764177,
   unpack 78 1 32840447482121787656590,
   unpack 76 1 13799264050066350580203,
   unpack 97 1 9883734346005874915673313145,
   unpack 92 1 3720266927402821287991850124,
   unpack 87 1 26963678963632732064721875,
   unpack 83 1 9282351986144660289566982,
   unpack 78 1 255737910367975902970232,
   unpack 75 1 29707430568437608065469,
   unpack 70 1 275387886104598767575,
   unpack 70 1 1103160322169013667216,
   unpack 96 1 15435041070725041399960670788,
   unpack 86 1 65352838769218401630826566,
   unpack 86 1 18890103137958347409847626,
   unpack 76 1 4302156558656174948703,
   unpack 75 1 8168580388384120589834,
   unpack 67 1 125668782557674991858,
   unpack 70 1 188673744196416498692,
   unpack 67 1 145129084075670350188,
   unpack 64 1 1650375668896069881,
   unpack 92 1 935502489151255584816038776,
   unpack 87 1 143734112019773831733116858,
   unpack 82 1 580135033939263840495368,
   unpack 76 1 61099576267893220408006,
   unpack 70 1 129577946698807041416,
   unpack 69 1 477162628771503411856,
   unpack 66 1 10175710800756292239,
   unpack 66 1 63138131914486652467,
   unpack 61 1 1884327390332562593,
   unpack 62 1 3832906448197918045,
   unpack 91 1 481168665959104571639868584,
   unpack 84 1 15705322809140312693479526,
   unpack 80 1 49574658485513072774633,
   unpack 73 1 1189707126039021516428,
   unpack 70 1 97248592787084222345,
   unpack 67 1 32055633147407591459,
   unpack 66 1 7944538557804618193,
   unpack 63 1 6997116052779894567,
   unpack 62 1 899132889188078409,
   unpack 59 1 463969712282085290,
   unpack 58 1 29361530611925687,
   unpack 88 1 76224541134443647871895596,
   unpack 83 1 8074793436495530799421432,
   unpack 78 1 45732210838839914768894,
   unpack 74 1 14487294462665450264113,
   unpack 69 1 531895625594780956167,
   unpack 65 1 34572331771373625921,
   unpack 63 1 1140801367347885721,
   unpack 62 1 4026086517418228047,
   unpack 59 1 120200283505629618,
   unpack 58 1 250203682292819414,
   unpack 55 1 4307626604481352,
   unpack 54 1 15513205413868362,
   unpack 86 1 17911124935870368742896807,
   unpack 81 1 2321540771398434579799118,
   unpack 77 1 26922259103298652572388,
   unpack 72 1 4685110797591967340698,
   unpack 65 1 5598485766513946394,
   unpack 65 1 7427277184010358638,
   unpack 63 1 800234002930886353,
   unpack 60 1 964701802166975488,
   unpack 59 1 98861223446492261,
   unpack 56 1 67241788407897030,
   unpack 55 1 6819191243478236,
   unpack 52 1 3855667354464821,
   unpack 51 1 552412418747313,
   unpack 83 1 1920992235108519623827574,
   unpack 80 1 915402533570444429624244,
   unpack 76 1 13783665297936610582841,
   unpack 71 1 2210462816217969550556,
   unpack 64 1 17800656858482066707,
   unpack 61 1 26568903563477088,
   unpack 61 1 220115349691367953,
   unpack 59 1 531144432358361369,
   unpack 57 1 16771241104578063,
   unpack 55 1 32238635244702751,
   unpack 53 1 882277961107935,
   unpack 51 1 2070233497744520,
   unpack 49 1 96056895677519,
   unpack 48 1 226626532767509,
   unpack 82 1 861628161291610337735932,
   unpack 79 1 462618138449567085938649,
   unpack 75 1 8008123009754469466299,
   unpack 70 1 913799488766232281775,
   unpack 61 1 1810985309496922375,
   unpack 62 1 3682438267710139722,
   unpack 60 1 206375532031576131,
   unpack 59 1 435721867457930698,
   unpack 56 1 4227469693231526,
   unpack 54 1 17402906472211754,
   unpack 52 1 196045216046612,
   unpack 50 1 856819661495025,
   unpack 49 1 70354317150135,
   unpack 46 1 61893916703062,
   unpack 46 1 4717910789043,
   unpack 82 1 742452498847103514124589,
   unpack 78 1 280104639982372975874368,
   unpack 74 1 4090794607837869094870,
   unpack 66 1 72719063134791904754,
   unpack 64 1 2279055131196153830,
   unpack 62 1 3949384669737242111,
   unpack 60 1 177873931417436097,
   unpack 58 1 245191414940370139,
   unpack 56 1 14596824693899802,
   unpack 54 1 15698833916957683,
   unpack 51 1 295446256492272,
   unpack 50 1 979728815171990,
   unpack 46 1 8709565204642,
   unpack 47 1 131815803428639,
   unpack 44 1 13801515575160,
   unpack 45 1 33115527759863,
   unpack 84 1 4424941450704974895921577,
   unpack 77 1 124341883073826448783119,
   unpack 73 1 1892134817342852919740,
   unpack 65 1 8940782937594206449,
   unpack 64 1 557658503034289817,
   unpack 61 1 2162239011463929321,
   unpack 60 1 99302577200799522,
   unpack 57 1 115759510138374723,
   unpack 56 1 13107111243308661,
   unpack 53 1 7665221881320663,
   unpack 52 1 1062937416233326,
   unpack 47 1 137456097889802,
   unpack 48 1 51374430434306,
   unpack 42 1 3574300208844,
   unpack 46 1 16792223453263,
   unpack 42 1 2638469965,
   unpack 44 1 1841133715781,
   unpack 83 1 1966603744794772636358823,
   unpack 76 1 58932795573224422688248,
   unpack 71 1 516902441233361148413,
   unpack 67 1 127993014885337524096,
   unpack 63 1 1311687183389976044,
   unpack 62 1 3962941624188786950,
   unpack 59 1 86416018605444817,
   unpack 57 1 132557007465199970,
   unpack 54 1 1584025068196779,
   unpack 53 1 7502985337157578,
   unpack 49 1 124739209031816,
   unpack 49 1 455094476159476,
   unpack 46 1 11142710592574,
   unpack 46 1 62386280954030,
   unpack 44 1 4077009235720,
   unpack 44 1 15200624529745,
   unpack 41 1 517801810328,
   unpack 43 1 6786671475010,
   unpack 81 1 154240431031177756802734,
   unpack 75 1 31913552027200500714770,
   unpack 70 1 190324219281225891959,
   unpack 67 1 114637415282397106915,
   unpack 64 1 2890681850468748243,
   unpack 61 1 2186906610749468686,
   unpack 59 1 49575838914767877,
   unpack 57 1 115887216989840200,
   unpack 55 1 5128804275074818,
   unpack 52 1 4244997596936285,
   unpack 50 1 40425990366596,
   unpack 47 1 136843068088597,
   unpack 47 1 31270392594879,
   unpack 45 1 28183348070714,
   unpack 45 1 8065347938254,
   unpack 43 1 7903021973358,
   unpack 43 1 1133531164567,
   unpack 42 1 3385346295437,
   unpack 41 1 418679874879,
   unpack 81 1 551613671224393370638100,
   unpack 74 1 14744538610282457658092,
   unpack 70 1 224433648399917076182,
   unpack 66 1 70394364990896237779,
   unpack 64 1 3316525212782266471,
   unpack 61 1 2103451619223274770,
   unpack 59 1 126052931468235649,
   unpack 57 1 115563873628361136,
   unpack 54 1 899294314872270,
   unpack 52 1 3971072919515334,
   unpack 49 1 71977263359006,
   unpack 48 1 221677809744068,
   unpack 45 1 6821311413863,
   unpack 45 1 32140330441030,
   unpack 44 1 3920924771111,
   unpack 43 1 7968413957065,
   unpack 41 1 319060490099,
   unpack 42 1 3528510535358,
   unpack 40 1 113095688840,
   unpack 40 1 833010853531,
   unpack 82 1 1171265796072680196402018,
   unpack 72 1 4374177287822446480006,
   unpack 70 1 279838184948037727460,
   unpack 66 1 64713776064147085324,
   unpack 64 1 3609982439806025315,
   unpack 61 1 1742371717776378701,
   unpack 59 1 136491686005462029,
   unpack 56 1 59268561825493965,
   unpack 54 1 1685620932621953,
   unpack 51 1 1878405949175525,
   unpack 49 1 8969191410042,
   unpack 46 1 57042107952919,
   unpack 46 1 11974039868712,
   unpack 43 1 7414774155348,
   unpack 44 1 2643091508641,
   unpack 42 1 3576661564985,
   unpack 42 1 566678936807,
   unpack 39 1 520978583142,
   unpack 40 1 186864015416,
   unpack 39 1 124433913766,
   unpack 39 1 59482419275,
   unpack 79 1 53806663738711054925311,
   unpack 74 1 15392640909683112093869,
   unpack 69 1 140921858754434941382,
   unpack 67 1 113221824664989281662,
   unpack 63 1 1608510567893878925,
   unpack 61 1 1811116587167243876,
   unpack 58 1 49623986316926446,
   unpack 56 1 62604583575043549,
   unpack 53 1 410080664105738,
   unpack 51 1 1986805803653450,
   unpack 48 1 63534616029977,
   unpack 47 1 112183637486459,
   unpack 45 1 7584412388490,
   unpack 45 1 28345093484992,
   unpack 44 1 4276182751645,
   unpack 43 1 7208705842583,
   unpack 41 1 437511819296,
   unpack 41 1 1720102888165,
   unpack 35 1 4973294183,
   unpack 39 1 517334426683,
   unpack 34 1 3559420305,
   unpack 39 1 542543650443,
   unpack 79 1 69816137324919339859142,
   unpack 74 1 18791568985922788515862,
   unpack 70 1 222699570215239428663,
   unpack 66 1 71064650569544304438,
   unpack 63 1 1910864708368558039,
   unpack 60 1 1008641094898257837,
   unpack 58 1 47686908121871526,
   unpack 55 1 33858340642314779,
   unpack 53 1 124372938569308,
   unpack 50 1 919230760251501,
   unpack 49 1 135782945973968,
   unpack 46 1 65013181662972,
   unpack 46 1 16171251025547,
   unpack 44 1 16705724741132,
   unpack 44 1 1370378510611,
   unpack 43 1 7532195687930,
   unpack 42 1 62569774116,
   unpack 40 1 997779598148,
   unpack 41 1 500564324669,
   unpack 38 1 52463637652,
   unpack 38 1 258671528172,
   unpack 38 1 20079744931,
   unpack 38 1 41764888561,
   unpack 79 1 82493914029207491303413,
   unpack 75 1 30935283370087725730510,
   unpack 71 1 499888771258009833514,
   unpack 66 1 72420293670684014440,
   unpack 62 1 503642550442694398,
   unpack 60 1 1030702188918998007,
   unpack 58 1 47415189573384928,
   unpack 55 1 32710150564561113,
   unpack 53 1 1000452216475529,
   unpack 50 1 1011323492534404,
   unpack 48 1 50092283737007,
   unpack 46 1 64560607444364,
   unpack 41 1 1894999043847,
   unpack 45 1 27657152263829,
   unpack 43 1 1960871170628,
   unpack 43 1 8350362567545,
   unpack 41 1 98496218075,
   unpack 41 1 1923461421514,
   unpack 40 1 78956227993,
   unpack 40 1 1037085832383,
   unpack 40 1 174810501004,
   unpack 38 1 269205659666,
   unpack 39 1 465682987482,
   unpack 39 1 431296379992,
   unpack 81 1 310886918725023201100156,
   unpack 75 1 37274877981479920999115,
   unpack 71 1 170541230140743728737,
   unpack 67 1 113929117843085915079,
   unpack 63 1 644992398695622370,
   unpack 60 1 1138436202866414917,
   unpack 57 1 7361491620572670,
   unpack 55 1 33578982751364123,
   unpack 52 1 486117392640541,
   unpack 50 1 1009514395654054,
   unpack 48 1 38457721497233,
   unpack 45 1 29424907971249,
   unpack 45 1 3461893694475,
   unpack 41 1 13786362259,
   unpack 44 1 2764696355127,
   unpack 42 1 3503514411534,
   unpack 42 1 49643852934,
   unpack 41 1 1949293120899,
   unpack 41 1 427656091911,
   unpack 40 1 1015718786717,
   unpack 41 1 469924700797,
   unpack 40 1 907097521914,
   unpack 41 1 262290532103,
   unpack 39 1 506647090035,
   unpack 41 1 343958348988,
   unpack 81 1 597975561440715284538047,
   unpack 76 1 73344355888459497593008,
   unpack 72 1 742576295684830504591,
   unpack 68 1 224392483415591299501,
   unpack 65 1 7984224088202202936,
   unpack 62 1 3714079003402364936,
   unpack 59 1 83173590199473139,
   unpack 57 1 112901472522384413,
   unpack 54 1 2069815141059627,
   unpack 52 1 3561120301692142,
   unpack 49 1 51713912766334,
   unpack 44 1 16625567873755,
   unpack 44 1 1336634353385,
   unpack 44 1 14040581608239,
   unpack 42 1 354141240938,
   unpack 43 1 7930457572820,
   unpack 42 1 27639501595,
   unpack 43 1 7419898736640,
   unpack 38 1 8226641216,
   unpack 42 1 3383046843724,
   unpack 40 1 834326567609,
   unpack 40 1 917095938688,
   unpack 42 1 3465542000401,
   unpack 42 1 950053057351,
   unpack 39 1 431582544712,
   unpack 42 1 1005667308249,
   unpack 83 1 245432172702381021537011,
   unpack 78 1 247040874776043052093070,
   unpack 73 1 618289297352765288139,
   unpack 69 1 520179088427480523933,
   unpack 66 1 5405708937701861447,
   unpack 63 1 8336662795359563402,
   unpack 61 1 542151608139440230,
   unpack 58 1 237265347562075963,
   unpack 55 1 1040410749324654,
   unpack 53 1 7318258013689627,
   unpack 50 1 137331327907753,
   unpack 47 1 129645404908385,
   unpack 47 1 31673092128687,
   unpack 43 1 8557120812342,
   unpack 44 1 3467805911452,
   unpack 43 1 742543097760,
   unpack 42 1 619720329623,
   unpack 37 1 115390105950,
   unpack 44 1 3828041898084,
   unpack 40 1 209824686069,
   unpack 40 1 124848895223,
   unpack 43 1 6603481508452,
   unpack 40 1 910374048119,
   unpack 42 1 3378850090929,
   unpack 36 1 52792584260,
   unpack 43 1 7105483762956,
   unpack 45 1 28271667741105,
   unpack 85 1 798076442870489486251007,
   unpack 79 1 604224195915019840275654,
   unpack 75 1 6598996992194350489095,
   unpack 71 1 2068410508358914289761,
   unpack 68 1 61989488407732309064,
   unpack 65 1 28750901080856048176,
   unpack 62 1 640336844661709517,
   unpack 59 1 513334045331671650,
   unpack 56 1 851628604917581,
   unpack 55 1 27581037458429530,
   unpack 52 1 1044189014230626,
   unpack 51 1 1772954063788152,
   unpack 47 1 7928140917948,
   unpack 47 1 140098647857172,
   unpack 46 1 13855970342079,
   unpack 44 1 13832602560338,
   unpack 45 1 30339402324505,
   unpack 45 1 6439391759740,
   unpack 46 1 16884481613161,
   unpack 44 1 1696702646523,
   unpack 43 1 2002150286897,
   unpack 41 1 2167634888625,
   unpack 44 1 1772899509507,
   unpack 43 1 504473101754,
   unpack 44 1 14493874689942,
   unpack 44 1 16687828739619,
   unpack 46 1 12213926166906,
   unpack 47 1 20252954971019,
   unpack 88 1 45548174013799718424512162,
   unpack 81 1 2104270703901977636821694,
   unpack 76 1 3059447655714756074689,
   unpack 73 1 7979564241189067503966,
   unpack 69 1 69089517068820335815,
   unpack 66 1 64528171523741553209,
   unpack 63 1 1412253835893576514,
   unpack 61 1 1862972937848713244,
   unpack 59 1 139390321592323463,
   unpack 57 1 124913919158111941,
   unpack 55 1 5427228084907736,
   unpack 54 1 13517021854851314,
   unpack 52 1 43451776401872,
   unpack 52 1 3977492224537589,
   unpack 51 1 84096495402966,
   unpack 51 1 2109776106420337,
   unpack 51 1 10491558263401,
   unpack 51 1 2209490995896683,
   unpack 51 1 284094985807487,
   unpack 51 1 2188769658867994,
   unpack 51 1 97794160855005,
   unpack 51 1 2049990879321707,
   unpack 51 1 213782835197755,
   unpack 51 1 2010357527983064,
   unpack 51 1 162638311899782,
   unpack 51 1 1884633513560191,
   unpack 52 1 12623980781201,
   unpack 51 1 1770331193675915,
   unpack 51 1 1926540488939668]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 29 58 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 29 58 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 29 58 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 29 58 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 29 58 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 29 58 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 29 58 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 29 58 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 29 58 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 29 58 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 29 58 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 29 58 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 29 58 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 29 58 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 29 58 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 29 58 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 29 58 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 29 58 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 29 58 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 29 58 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 29 58 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 29 58 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 29 58 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 29 58 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 29 58 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 29 58 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 29 58 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 29 58 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 29 58 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 29 58 d t 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 29 58 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29

end FermionOffset.Pt29s58

namespace FermionOffset.Pt29s59

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 124 1 20633823966279326983230456482242756608

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 119 1 110922482134510368808045683621034857,
   unpack 113 1 1534814415229863498555483631858404,
   unpack 108 1 270101638583887993005852098212847,
   unpack 110 1 275324060797630959184659672996085,
   unpack 102 1 4181818554777636699083164487627,
   unpack 97 1 25110392466197425028414526829,
   unpack 104 1 91323706882503773183349849890,
   unpack 98 1 308337524073277651137219706718,
   unpack 93 1 8169449808465478714524924410,
   unpack 91 1 2239768766145877421019010491,
   unpack 102 1 826110085850357192387889241622,
   unpack 94 1 2708033062722349008677780418,
   unpack 91 1 76020318547238500278373814,
   unpack 87 1 128561173626042129479782574,
   unpack 83 1 430895975150520306000823,
   unpack 99 1 122529863934119188320320219466,
   unpack 93 1 8841443530660934254709681569,
   unpack 86 1 1704060459594025994076851,
   unpack 85 1 36453217620618590750185609,
   unpack 79 1 487267269088796901579800,
   unpack 77 1 133809316203006679662051,
   unpack 98 1 73326397093833815385727037318,
   unpack 85 1 9151769711786261184792251,
   unpack 87 1 33939106558056909378790622,
   unpack 80 1 1153611304442480214932151,
   unpack 78 1 4207369263526651399375,
   unpack 74 1 614446337887845097809,
   unpack 72 1 547397917046886711801,
   unpack 94 1 2007480517423293016572096931,
   unpack 88 1 281038114885106938292279979,
   unpack 83 1 557257118567881645763342,
   unpack 80 1 1051050584465603692032257,
   unpack 75 1 30936360598251981509430,
   unpack 72 1 3714113096327311455083,
   unpack 66 1 61666240961173492527,
   unpack 67 1 117206942345348296945,
   unpack 92 1 147219420168112357802036021,
   unpack 84 1 19181630180582797634739751,
   unpack 82 1 594356535640334594339084,
   unpack 73 1 949768268688285484826,
   unpack 72 1 520508322079753678882,
   unpack 67 1 16818075703323664152,
   unpack 66 1 16155804206009475993,
   unpack 64 1 15245048351815018576,
   unpack 61 1 156023347984141922,
   unpack 89 1 149994892569920151077297869,
   unpack 84 1 16137921396045788159466492,
   unpack 78 1 3613514839381746362075,
   unpack 73 1 9234679503761769208105,
   unpack 68 1 72970085193299357945,
   unpack 64 1 16348907201698999379,
   unpack 58 1 219936259900907321,
   unpack 63 1 7504120175473353414,
   unpack 58 1 228473487342628312,
   unpack 59 1 445707315511435155,
   unpack 87 1 32958211712182532087671826,
   unpack 81 1 2071246625782862662267785,
   unpack 77 1 22341588367608762621886,
   unpack 70 1 921804602075398910065,
   unpack 60 1 1098582632558085567,
   unpack 62 1 620092193308221328,
   unpack 62 1 115282832727151037,
   unpack 59 1 546496039221578153,
   unpack 58 1 25160392967504240,
   unpack 56 1 54220300742852354,
   unpack 55 1 8782584762692700,
   unpack 84 1 2691193610821258862771153,
   unpack 79 1 556033492908563576509930,
   unpack 74 1 1865503355718685560865,
   unpack 70 1 1076697385592017812283,
   unpack 66 1 61660202548662292489,
   unpack 62 1 4333689405307804795,
   unpack 60 1 252147298405547897,
   unpack 59 1 451531361269968580,
   unpack 56 1 11670680471668014,
   unpack 55 1 28310177417746826,
   unpack 52 1 648160850185782,
   unpack 50 1 1075038871756115,
   unpack 82 1 937733887762893147801974,
   unpack 78 1 250795701587142156066820,
   unpack 74 1 4538377374951731921876,
   unpack 69 1 508646952121003466335,
   unpack 62 1 3809909893538672275,
   unpack 61 1 449568926041252856,
   unpack 60 1 266057749421494134,
   unpack 56 1 68777128261355620,
   unpack 55 1 1800633486345776,
   unpack 53 1 7402209637140136,
   unpack 51 1 343772109784680,
   unpack 49 1 427929401662965,
   unpack 47 1 30740230879423,
   unpack 79 1 72980588244497658905268,
   unpack 76 1 59522928499677022807685,
   unpack 72 1 876952933187852157376,
   unpack 67 1 132883831680248148177,
   unpack 60 1 282177774191884849,
   unpack 56 1 55320036549826153,
   unpack 58 1 59452046583259002,
   unpack 56 1 59642685954316118,
   unpack 54 1 3630448244308510,
   unpack 52 1 3767537654255462,
   unpack 50 1 272827974076757,
   unpack 48 1 223065183252647,
   unpack 46 1 16445489551997,
   unpack 44 1 16907245166402,
   unpack 75 1 6860824322226902923762,
   unpack 70 1 904877464946213969705,
   unpack 67 1 6849985629247814184,
   unpack 65 1 30761626271797886662,
   unpack 62 1 717882037274114602,
   unpack 59 1 445574907127652260,
   unpack 56 1 9307122546834143,
   unpack 55 1 29752233125413211,
   unpack 53 1 886167434699869,
   unpack 51 1 1832832526844808,
   unpack 48 1 2909342954703,
   unpack 47 1 112528720538586,
   unpack 45 1 5630447206112,
   unpack 44 1 13738137355887,
   unpack 42 1 460193046899,
   unpack 80 1 210152308131932279482978,
   unpack 75 1 28822202308629785557822,
   unpack 69 1 128232435292213341395,
   unpack 66 1 57436811365933193443,
   unpack 59 1 516187211346648328,
   unpack 59 1 518714732345836813,
   unpack 55 1 3441282275600324,
   unpack 55 1 27435262184327551,
   unpack 52 1 913922075361170,
   unpack 50 1 1123908444802463,
   unpack 47 1 12705062990355,
   unpack 46 1 66571937127916,
   unpack 43 1 1631896443686,
   unpack 44 1 13335683963501,
   unpack 40 1 928260586566,
   unpack 41 1 1734144577012,
   unpack 80 1 98969902973436373219767,
   unpack 73 1 9225387801212830319670,
   unpack 69 1 5070225163744742497,
   unpack 62 1 4206961737731485529,
   unpack 61 1 416131743948363805,
   unpack 58 1 229904935671151698,
   unpack 57 1 29016047634599376,
   unpack 53 1 7163022728763882,
   unpack 52 1 286105770981882,
   unpack 49 1 487691412956211,
   unpack 48 1 61434850277746,
   unpack 45 1 27690235454494,
   unpack 44 1 2575817069809,
   unpack 40 1 1067485335569,
   unpack 42 1 772331505044,
   unpack 41 1 260182764634,
   unpack 40 1 111125886392,
   unpack 79 1 56195889163131825853066,
   unpack 71 1 2029489360858166673676,
   unpack 68 1 70351629658337540066,
   unpack 61 1 2080866206072095903,
   unpack 60 1 56440119107660574,
   unpack 58 1 270907199125791940,
   unpack 56 1 15713444127740587,
   unpack 54 1 14525668911416958,
   unpack 51 1 234180162540563,
   unpack 50 1 853315696603316,
   unpack 46 1 3294886692403,
   unpack 45 1 33005250708267,
   unpack 42 1 210890049897,
   unpack 43 1 6617392325572,
   unpack 35 1 850659960,
   unpack 39 1 514942259894,
   unpack 37 1 104286294883,
   unpack 38 1 260665856719,
   unpack 78 1 65879336136772461352974,
   unpack 71 1 1821747524677239930818,
   unpack 66 1 11959145166504482357,
   unpack 63 1 7769279733674041263,
   unpack 61 1 560719896563923365,
   unpack 57 1 143702032381988883,
   unpack 56 1 16335706963929530,
   unpack 53 1 7814255942249819,
   unpack 51 1 150955701252535,
   unpack 49 1 426293847538381,
   unpack 47 1 31452649081719,
   unpack 44 1 15878125734994,
   unpack 43 1 1970594868159,
   unpack 42 1 3555338165427,
   unpack 41 1 478179199514,
   unpack 37 1 32729390674,
   unpack 39 1 59409042595,
   unpack 39 1 445144091290,
   unpack 36 1 5343885314,
   unpack 77 1 24940385174793936097607,
   unpack 71 1 1932228560043436925165,
   unpack 65 1 5398237917812132856,
   unpack 64 1 14826685279165578826,
   unpack 60 1 200060831605564844,
   unpack 58 1 226888783452191196,
   unpack 55 1 7202782611814466,
   unpack 53 1 7898708635076153,
   unpack 50 1 8217675946879,
   unpack 49 1 423235795751556,
   unpack 46 1 17135488536835,
   unpack 44 1 15462453290091,
   unpack 41 1 223518955200,
   unpack 41 1 2017023071713,
   unpack 39 1 37972242640,
   unpack 38 1 209833103024,
   unpack 37 1 19333557347,
   unpack 38 1 238350590043,
   unpack 37 1 20117174780,
   unpack 37 1 114669411657,
   unpack 77 1 6624555109615167332591,
   unpack 70 1 1031147476926833728782,
   unpack 66 1 10462459561518250983,
   unpack 63 1 7385635456183169811,
   unpack 60 1 83828252899594172,
   unpack 57 1 129945612238062822,
   unpack 55 1 5131642051486459,
   unpack 52 1 4239290292980412,
   unpack 51 1 523267720357622,
   unpack 47 1 137570639571182,
   unpack 46 1 13398360341034,
   unpack 43 1 6792290962794,
   unpack 42 1 847821040130,
   unpack 40 1 999798479398,
   unpack 40 1 244735523630,
   unpack 38 1 453208717,
   unpack 38 1 47820690033,
   unpack 36 1 52793817683,
   unpack 34 1 14500897304,
   unpack 35 1 4341037079,
   unpack 36 1 4999356668,
   unpack 77 1 34789871207804760833866,
   unpack 69 1 504170938896926626925,
   unpack 66 1 14610264359744721168,
   unpack 63 1 7394790990118587763,
   unpack 60 1 243095741031942486,
   unpack 57 1 129423971690288153,
   unpack 55 1 8857298856480734,
   unpack 52 1 4500893259159548,
   unpack 50 1 211961602843616,
   unpack 48 1 224654466274209,
   unpack 45 1 5846663689375,
   unpack 43 1 8583002568440,
   unpack 41 1 318915574806,
   unpack 41 1 1951143434638,
   unpack 39 1 61204032134,
   unpack 38 1 239316002869,
   unpack 31 1 442585607,
   unpack 37 1 103301587028,
   unpack 34 1 13208531871,
   unpack 34 1 2337881617,
   unpack 36 1 53354576726,
   unpack 35 1 30071400102,
   unpack 76 1 16525858830835126585647,
   unpack 70 1 908534808632385585131,
   unpack 66 1 2393164730570473330,
   unpack 63 1 7209126363205368448,
   unpack 60 1 256107538156000112,
   unpack 57 1 113822409461795852,
   unpack 54 1 1520956328213490,
   unpack 52 1 3820774999506747,
   unpack 50 1 258352634082582,
   unpack 47 1 123922385934424,
   unpack 45 1 4089072541697,
   unpack 43 1 7373116862555,
   unpack 42 1 1005605854901,
   unpack 41 1 1961686025970,
   unpack 40 1 138393750386,
   unpack 39 1 427557422193,
   unpack 39 1 96429762341,
   unpack 38 1 212213442014,
   unpack 36 1 6544428414,
   unpack 35 1 33296897651,
   unpack 34 1 834976757,
   unpack 33 1 1372945225,
   unpack 27 1 122463095,
   unpack 75 1 4998527276577270769488,
   unpack 71 1 2021319976390993188166,
   unpack 67 1 21118151889098854706,
   unpack 63 1 8119028789158508020,
   unpack 59 1 69239885634059492,
   unpack 57 1 108901961159902360,
   unpack 54 1 1025459063591383,
   unpack 51 1 2133754358203141,
   unpack 49 1 17929063975300,
   unpack 47 1 109251679904629,
   unpack 44 1 922484311377,
   unpack 43 1 6787836750317,
   unpack 39 1 109532437080,
   unpack 40 1 1083030283763,
   unpack 39 1 23412886964,
   unpack 39 1 466123959137,
   unpack 38 1 44797944102,
   unpack 38 1 244349984836,
   unpack 37 1 17387112429,
   unpack 37 1 136965681202,
   unpack 37 1 20788839473,
   unpack 37 1 119757565360,
   unpack 36 1 16766355079,
   unpack 37 1 104740448654,
   unpack 77 1 22755472408091703940830,
   unpack 72 1 3838461628374908015958,
   unpack 67 1 14898089228836701542,
   unpack 63 1 8389214854080966153,
   unpack 60 1 198701293120751675,
   unpack 57 1 128376913871107590,
   unpack 54 1 1108765904201686,
   unpack 52 1 3730018489042322,
   unpack 50 1 254121707969312,
   unpack 47 1 119525221565549,
   unpack 44 1 7655353816,
   unpack 41 1 2062163053996,
   unpack 40 1 154190953682,
   unpack 37 1 112547454345,
   unpack 39 1 116615835843,
   unpack 37 1 110336959229,
   unpack 38 1 7945247588,
   unpack 36 1 61657177611,
   unpack 34 1 3058088483,
   unpack 30 1 959619746,
   unpack 36 1 15255910404,
   unpack 36 1 53867925111,
   unpack 35 1 3659849640,
   unpack 34 1 4205422003,
   unpack 37 1 32019091466,
   unpack 78 1 74104607003395721643915,
   unpack 73 1 7168098797551174152903,
   unpack 68 1 51388811416467672311,
   unpack 64 1 16621104569781922182,
   unpack 61 1 342238515005914981,
   unpack 58 1 265413798067961769,
   unpack 56 1 17565814433529521,
   unpack 53 1 7280437643150331,
   unpack 50 1 128434148603173,
   unpack 48 1 214082622219150,
   unpack 45 1 2443540721649,
   unpack 41 1 2031987678831,
   unpack 41 1 425096063104,
   unpack 40 1 1033810724222,
   unpack 37 1 108051370243,
   unpack 36 1 66441401434,
   unpack 39 1 117999444826,
   unpack 38 1 263814306319,
   unpack 35 1 7498921623,
   unpack 35 1 26010806364,
   unpack 37 1 33401430659,
   unpack 34 1 16756245698,
   unpack 37 1 123364285668,
   unpack 35 1 4475578509,
   unpack 34 1 14789656672,
   unpack 36 1 54951933289,
   unpack 80 1 278079795647881718076066,
   unpack 74 1 16033874053131040567561,
   unpack 69 1 2964679968586666182,
   unpack 66 1 64510290118628406916,
   unpack 63 1 2042766202367148208,
   unpack 60 1 902518434349342920,
   unpack 57 1 28023901620313991,
   unpack 54 1 15223790315915348,
   unpack 51 1 240475840857970,
   unpack 49 1 429837670886939,
   unpack 46 1 15557367196094,
   unpack 44 1 15479653803866,
   unpack 43 1 1854101600311,
   unpack 42 1 3368542384541,
   unpack 40 1 127990312566,
   unpack 39 1 108240192560,
   unpack 40 1 233774289372,
   unpack 40 1 974691500394,
   unpack 40 1 186601355260,
   unpack 39 1 539618444804,
   unpack 39 1 24373426351,
   unpack 40 1 874996778227,
   unpack 39 1 23996654219,
   unpack 40 1 867587334383,
   unpack 39 1 37003605872,
   unpack 36 1 51574795300,
   unpack 38 1 27012786614,
   unpack 82 1 881648466480927280301818,
   unpack 76 1 59546559483614589862504,
   unpack 71 1 153622177879860208207,
   unpack 68 1 243418893868974247947,
   unpack 64 1 992464254539874517,
   unpack 61 1 2061351069879978774,
   unpack 58 1 15112083750800681,
   unpack 55 1 33144036662419812,
   unpack 53 1 1592352599093408,
   unpack 50 1 1066906714099813,
   unpack 48 1 49673764821215,
   unpack 47 1 108405163354416,
   unpack 44 1 2101301954561,
   unpack 44 1 13340263660631,
   unpack 42 1 1070964331033,
   unpack 39 1 117555497481,
   unpack 41 1 1680943424815,
   unpack 41 1 1666837126126,
   unpack 36 1 52219180456,
   unpack 39 1 134132736697,
   unpack 38 1 17722720062,
   unpack 40 1 1086489623783,
   unpack 39 1 91407019477,
   unpack 40 1 187461681992,
   unpack 38 1 29933095010,
   unpack 38 1 61007352568,
   unpack 42 1 408014994683,
   unpack 42 1 4328386233522,
   unpack 84 1 3365124048133595918396291,
   unpack 77 1 130420087330446983038188,
   unpack 73 1 1467652810622177710666,
   unpack 69 1 549209443161321420805,
   unpack 66 1 11354105069240491673,
   unpack 63 1 7230840220691846698,
   unpack 60 1 235032321328865125,
   unpack 57 1 136531564478261930,
   unpack 55 1 5570582420322076,
   unpack 53 1 7619623810866013,
   unpack 51 1 241498305048000,
   unpack 50 1 863674805828244,
   unpack 49 1 132096982775649,
   unpack 48 1 238195238375547,
   unpack 48 1 47976129919780,
   unpack 48 1 220764470131472,
   unpack 47 1 1534556248154,
   unpack 47 1 139520073401308,
   unpack 47 1 1106374940878,
   unpack 47 1 136383389728014,
   unpack 47 1 7986772112893,
   unpack 47 1 133655187417028,
   unpack 47 1 5036418915853,
   unpack 47 1 131993040470743,
   unpack 47 1 11828702733895,
   unpack 48 1 212617118681873,
   unpack 48 1 51071127093993,
   unpack 48 1 237882519780418,
   unpack 48 1 37026808410294]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 29 59 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 29 59 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 29 59 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 29 59 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 29 59 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 29 59 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 29 59 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 29 59 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 29 59 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 29 59 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 29 59 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 29 59 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 29 59 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 29 59 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 29 59 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 29 59 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 29 59 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 29 59 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 29 59 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 29 59 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 29 59 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 29 59 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 29 59 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 29 59 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 29 59 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 29 59 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 29 59 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 29 59 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 29 59 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 29 59 d t 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 29 59 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29

end FermionOffset.Pt29s59

namespace FermionOffset.Pt29s60

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 128 1 270141183460469231731687303715884105728

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 122 1 415951301818315028737805499709967314,
   unpack 116 1 3074456550527336598980661099386860,
   unpack 111 1 2397204879157843285048745259883667,
   unpack 113 1 1951531618731769830084437712769559,
   unpack 105 1 38194733352618019148695854745730,
   unpack 99 1 10486975895798706649920227243,
   unpack 108 1 55675095905270571470419753088069,
   unpack 102 1 4134389301581936975360136372718,
   unpack 97 1 119022855528693935040814335156,
   unpack 95 1 29871761729475549453720903442,
   unpack 105 1 1106936467856590684017877635953,
   unpack 98 1 54504220848801607547272459746,
   unpack 95 1 8018850461259724167111581301,
   unpack 90 1 1073295817646820510188094097,
   unpack 87 1 35667332754721769222690417,
   unpack 102 1 865184192746349590950863745407,
   unpack 96 1 71315291420164150606192949242,
   unpack 91 1 604996554287785095101122565,
   unpack 88 1 300756457137279840904512044,
   unpack 81 1 2377612063972854563445849,
   unpack 80 1 1124908091705086582267369,
   unpack 101 1 416084986016928954932639567193,
   unpack 92 1 838444669815427291721667286,
   unpack 90 1 196546891117159508447474673,
   unpack 83 1 9303257271149054591038255,
   unpack 82 1 990944651169451409295837,
   unpack 78 1 74174409053072055376893,
   unpack 75 1 8589892544916762415645,
   unpack 97 1 13068546517758305729216672535,
   unpack 92 1 3893935333405604086593344228,
   unpack 87 1 36298064597910372322334686,
   unpack 83 1 9017738485401035331598298,
   unpack 78 1 247147859128061783468874,
   unpack 75 1 29410816841489008131788,
   unpack 71 1 1837178262793779084709,
   unpack 70 1 1010115897418577093119,
   unpack 96 1 15965826841134312270794021787,
   unpack 88 1 265590176287066651304423744,
   unpack 85 1 784978996301926933731998,
   unpack 76 1 3701700102933904683776,
   unpack 75 1 2311755010954354752318,
   unpack 70 1 118723604869308333366,
   unpack 69 1 141643885700586191460,
   unpack 67 1 120346392172048588649,
   unpack 65 1 8201629269044408628,
   unpack 92 1 739302194310443856356810861,
   unpack 87 1 145264047251207857650061402,
   unpack 82 1 904807318258799309334083,
   unpack 77 1 134462604895454110127837,
   unpack 70 1 1031840726585899466188,
   unpack 69 1 502456615329720202190,
   unpack 66 1 60488486929767016841,
   unpack 66 1 63514053944726810976,
   unpack 59 1 472946779215467455,
   unpack 62 1 3507652915745124289,
   unpack 90 1 108142521504499759177082640,
   unpack 85 1 32849704028798854854727392,
   unpack 80 1 159742290755391606613871,
   unpack 69 1 35510905490574257226,
   unpack 70 1 233225671280563868663,
   unpack 67 1 6015622169046922540,
   unpack 66 1 8779447033952852612,
   unpack 59 1 530505370804189684,
   unpack 62 1 899158784456897740,
   unpack 58 1 241854428607686152,
   unpack 58 1 41533708627313562,
   unpack 87 1 7636022683275193429481845,
   unpack 83 1 7810687981533610824245972,
   unpack 78 1 58533426247145552705289,
   unpack 73 1 7767422898730629670040,
   unpack 69 1 444574099877048642619,
   unpack 65 1 36281525593659655064,
   unpack 63 1 2064755362059669898,
   unpack 62 1 3890204724447650453,
   unpack 59 1 60306279931113970,
   unpack 58 1 247343392583866605,
   unpack 55 1 3046986873434762,
   unpack 54 1 16295643110183950,
   unpack 85 1 8168429460287211595678652,
   unpack 81 1 2031690160154065704953801,
   unpack 77 1 27208274899513948367385,
   unpack 72 1 4149015153612440097609,
   unpack 66 1 61796631785820389697,
   unpack 63 1 1304987610787908573,
   unpack 62 1 22539718599547245,
   unpack 60 1 1025693841613851147,
   unpack 58 1 4876340164935393,
   unpack 56 1 69558035734133825,
   unpack 55 1 7882711352129648,
   unpack 52 1 4040766370137634,
   unpack 50 1 19547983162741,
   unpack 82 1 787399477320364771329912,
   unpack 79 1 494670601707148527764008,
   unpack 75 1 2615358205806768054845,
   unpack 71 1 1873683595457322544335,
   unpack 65 1 33281011476320872615,
   unpack 61 1 1866183424098671876,
   unpack 61 1 87890675938452809,
   unpack 59 1 491712350007281162,
   unpack 57 1 14156822174882906,
   unpack 55 1 34535055787739089,
   unpack 53 1 889361318147418,
   unpack 51 1 1975141069361765,
   unpack 50 1 279089352599061,
   unpack 47 1 123054752551979,
   unpack 79 1 26801609885362231299014,
   unpack 76 1 72641969321690472115273,
   unpack 73 1 1455235503920492109084,
   unpack 68 1 294444843647335455015,
   unpack 58 1 16142457918152280,
   unpack 62 1 4361350363968597261,
   unpack 60 1 90110977981287143,
   unpack 57 1 137083866236291987,
   unpack 56 1 2119914474414349,
   unpack 54 1 17017448728057803,
   unpack 51 1 216376988882189,
   unpack 50 1 1097435108222778,
   unpack 48 1 45044531448327,
   unpack 47 1 109564577381373,
   unpack 46 1 12062053443466,
   unpack 82 1 1104986943250872193151782,
   unpack 78 1 244847588000763529989806,
   unpack 73 1 1794963810126116011893,
   unpack 67 1 12945543706839331139,
   unpack 64 1 2940888035423886468,
   unpack 62 1 3768273146618625560,
   unpack 59 1 44891156050766689,
   unpack 57 1 132078683191427003,
   unpack 55 1 4966354578949527,
   unpack 54 1 14184099334026624,
   unpack 50 1 116223912854213,
   unpack 50 1 871111810860727,
   unpack 46 1 16758028235611,
   unpack 47 1 110229572069413,
   unpack 43 1 8692122473383,
   unpack 45 1 27824609836974,
   unpack 83 1 824373107390890993484032,
   unpack 77 1 117356541742291697927010,
   unpack 72 1 133995171997209009429,
   unpack 67 1 30730422908479714996,
   unpack 64 1 2264036692344644211,
   unpack 61 1 1989452675874641907,
   unpack 60 1 268268334292862112,
   unpack 55 1 34108040654961131,
   unpack 55 1 1699217749350928,
   unpack 52 1 4113059992102572,
   unpack 51 1 350716519306265,
   unpack 48 1 215270709332525,
   unpack 47 1 5026837978293,
   unpack 43 1 8248525564989,
   unpack 45 1 2782158557944,
   unpack 43 1 87619683956,
   unpack 43 1 488618721611,
   unpack 82 1 937613356785918137695434,
   unpack 75 1 32662147216021034190684,
   unpack 70 1 249354000119989641214,
   unpack 67 1 117629969578857936336,
   unpack 63 1 929228944249354541,
   unpack 62 1 3474682515003276225,
   unpack 58 1 4034630766141527,
   unpack 57 1 116453855168932542,
   unpack 54 1 1465425329923287,
   unpack 53 1 6835600796997134,
   unpack 50 1 234986479059474,
   unpack 48 1 268750058774314,
   unpack 46 1 13021678054933,
   unpack 46 1 54636584164568,
   unpack 43 1 1486147393466,
   unpack 43 1 7606833192487,
   unpack 40 1 223026847279,
   unpack 41 1 1893549995205,
   unpack 80 1 244163747601249436978365,
   unpack 74 1 16538791524707721545229,
   unpack 67 1 17512517174023154928,
   unpack 67 1 118567763414162943074,
   unpack 64 1 4098780691374731424,
   unpack 61 1 1897528301180517523,
   unpack 58 1 2675408489865511,
   unpack 56 1 63895162761320629,
   unpack 54 1 938625448655778,
   unpack 52 1 3526209279554325,
   unpack 50 1 254475621184457,
   unpack 47 1 136421843855143,
   unpack 46 1 17037243127749,
   unpack 45 1 27807161697890,
   unpack 44 1 3785232579396,
   unpack 40 1 994167542066,
   unpack 42 1 849279275731,
   unpack 41 1 2180077254530,
   unpack 39 1 114471595035,
   unpack 79 1 56535127985659269459005,
   unpack 74 1 15221118190535526594004,
   unpack 69 1 60137708853140614326,
   unpack 66 1 67571596522114054279,
   unpack 63 1 90469544351327212,
   unpack 61 1 1780087465536947339,
   unpack 58 1 41413315077739973,
   unpack 56 1 62327508789931937,
   unpack 54 1 3957935730776632,
   unpack 52 1 3494859745619404,
   unpack 49 1 119030984272311,
   unpack 47 1 118978907596628,
   unpack 44 1 1692168145064,
   unpack 44 1 16480761234842,
   unpack 42 1 808926265261,
   unpack 40 1 1091023010006,
   unpack 39 1 464374526659,
   unpack 40 1 890962703903,
   unpack 39 1 77445319212,
   unpack 39 1 470983587902,
   unpack 81 1 575795262398249471890515,
   unpack 73 1 9289212994896657047062,
   unpack 70 1 287842543498130289781,
   unpack 66 1 57604669309657949331,
   unpack 63 1 133522765088644142,
   unpack 60 1 1004615523393560158,
   unpack 58 1 41898579196781257,
   unpack 55 1 35444618182355597,
   unpack 54 1 3855816100954839,
   unpack 51 1 1739614179431000,
   unpack 49 1 73163822402003,
   unpack 45 1 32510451529164,
   unpack 45 1 4030026318359,
   unpack 43 1 7086701163725,
   unpack 43 1 1253927809417,
   unpack 41 1 411799791375,
   unpack 40 1 42021659794,
   unpack 38 1 37913476132,
   unpack 38 1 60792274581,
   unpack 36 1 915205097,
   unpack 39 1 83247256116,
   unpack 78 1 29857217684131000738811,
   unpack 73 1 8148917175739088350808,
   unpack 69 1 99755794560243701276,
   unpack 66 1 65156497382742502723,
   unpack 63 1 1989509965542773629,
   unpack 60 1 1030120335163484508,
   unpack 57 1 20808948789184,
   unpack 55 1 35459027884058873,
   unpack 53 1 1328650434387531,
   unpack 51 1 1843737234570380,
   unpack 48 1 11117199546165,
   unpack 46 1 65621037953075,
   unpack 44 1 117323126659,
   unpack 44 1 15385171859953,
   unpack 42 1 166156591283,
   unpack 41 1 2022855501734,
   unpack 36 1 56138294898,
   unpack 39 1 455638257271,
   unpack 36 1 65606469831,
   unpack 37 1 23562542919,
   unpack 39 1 412499098466,
   unpack 39 1 416169247167,
   unpack 77 1 19703201256221534289728,
   unpack 73 1 8387848523578940654709,
   unpack 70 1 293479953018869697385,
   unpack 66 1 62032129862576040454,
   unpack 62 1 25331213176985143,
   unpack 60 1 872308446291158987,
   unpack 57 1 8501618004993554,
   unpack 55 1 32531764511083707,
   unpack 53 1 1927317440599693,
   unpack 50 1 1008486690630601,
   unpack 48 1 22389381883688,
   unpack 46 1 61445732155982,
   unpack 44 1 1674068398853,
   unpack 44 1 14027196307097,
   unpack 43 1 2152248372537,
   unpack 41 1 1942250949975,
   unpack 41 1 540370429886,
   unpack 39 1 433805019347,
   unpack 39 1 48296669826,
   unpack 39 1 447770784583,
   unpack 37 1 120308748578,
   unpack 37 1 2833621196,
   unpack 36 1 9868107437,
   unpack 78 1 73452880032457298292839,
   unpack 74 1 15035472481956860850023,
   unpack 70 1 164992846728055995972,
   unpack 66 1 62986133058425804067,
   unpack 62 1 714510768724030507,
   unpack 60 1 922003029861658771,
   unpack 57 1 415738314690616,
   unpack 55 1 28194603028149998,
   unpack 52 1 10415352997900,
   unpack 50 1 985381764392510,
   unpack 47 1 17494359755313,
   unpack 45 1 32984356786394,
   unpack 43 1 1496211234882,
   unpack 43 1 6855955615539,
   unpack 42 1 540264001965,
   unpack 41 1 2075969835858,
   unpack 39 1 21907921209,
   unpack 41 1 1669139901720,
   unpack 40 1 205154972276,
   unpack 39 1 540649340886,
   unpack 40 1 193836718063,
   unpack 40 1 884897376735,
   unpack 39 1 64159161723,
   unpack 39 1 533622050206,
   unpack 81 1 570501156681292880313051,
   unpack 74 1 16184418134280209961724,
   unpack 70 1 119726628954439645481,
   unpack 66 1 70864372840508976828,
   unpack 63 1 1513001605203495535,
   unpack 60 1 1070360299168088930,
   unpack 58 1 60967915010319912,
   unpack 55 1 34983091690560372,
   unpack 53 1 2063217378162880,
   unpack 50 1 907551008338874,
   unpack 47 1 9690185068671,
   unpack 44 1 15970688669604,
   unpack 43 1 2091337462963,
   unpack 41 1 2049143776520,
   unpack 41 1 112455941331,
   unpack 41 1 1650806783750,
   unpack 41 1 368563311922,
   unpack 40 1 921709570289,
   unpack 40 1 231566295232,
   unpack 39 1 483591631199,
   unpack 39 1 93916583637,
   unpack 40 1 863186054876,
   unpack 39 1 42801926024,
   unpack 38 1 229896114367,
   unpack 40 1 72128099648,
   unpack 80 1 105675918034858642869867,
   unpack 75 1 35031787214241976352963,
   unpack 71 1 409121389555013069532,
   unpack 67 1 140147959396458594525,
   unpack 64 1 2480509357364597290,
   unpack 61 1 2177060738454365040,
   unpack 58 1 3923468875381805,
   unpack 56 1 59093395953213628,
   unpack 53 1 1451986523642144,
   unpack 50 1 1060669624374580,
   unpack 48 1 26542307686871,
   unpack 40 1 825397945392,
   unpack 44 1 3101141297555,
   unpack 44 1 13767646164567,
   unpack 40 1 970855297037,
   unpack 40 1 185321565097,
   unpack 40 1 141753200830,
   unpack 41 1 1807983880293,
   unpack 40 1 188269445885,
   unpack 37 1 2211492968,
   unpack 36 1 4715870911,
   unpack 38 1 234963975528,
   unpack 39 1 126057129882,
   unpack 39 1 30456034258,
   unpack 38 1 50407954482,
   unpack 39 1 418316529814,
   unpack 83 1 499972544865247267648263,
   unpack 77 1 141047974478166319529925,
   unpack 73 1 2083810003093644939159,
   unpack 69 1 477888605436488027217,
   unpack 66 1 16925512678946355861,
   unpack 62 1 4553687054970765147,
   unpack 59 1 10582299170365084,
   unpack 56 1 69350460523017943,
   unpack 54 1 2627031125053195,
   unpack 51 1 2200462819465933,
   unpack 49 1 52506960603111,
   unpack 47 1 106677534903874,
   unpack 45 1 4346509971939,
   unpack 44 1 15568046498321,
   unpack 44 1 3088364894890,
   unpack 40 1 967204712558,
   unpack 41 1 339126917725,
   unpack 42 1 4362338661863,
   unpack 43 1 1373613253791,
   unpack 42 1 4121217513000,
   unpack 42 1 672530697807,
   unpack 42 1 3882213270245,
   unpack 42 1 161325963681,
   unpack 43 1 6606063654708,
   unpack 42 1 973246716066,
   unpack 41 1 108897474356,
   unpack 43 1 849443339494,
   unpack 85 1 3368245965811208194670449,
   unpack 79 1 514281231412184096349517,
   unpack 74 1 1252365143890642369374,
   unpack 71 1 1870530642637359147978,
   unpack 67 1 13298511125308159718,
   unpack 64 1 15679079660934508324,
   unpack 61 1 414520366631738636,
   unpack 58 1 219699378417658180,
   unpack 56 1 15572496835297581,
   unpack 53 1 8778947767342590,
   unpack 51 1 228656236295829,
   unpack 50 1 853186135960131,
   unpack 48 1 48111471474505,
   unpack 45 1 31415268745047,
   unpack 45 1 1825474391275,
   unpack 43 1 8542497698803,
   unpack 42 1 4072802232519,
   unpack 43 1 1503243611542,
   unpack 38 1 43354663426,
   unpack 41 1 2175261246711,
   unpack 42 1 74961060771,
   unpack 43 1 7219858038828,
   unpack 41 1 1659658539488,
   unpack 43 1 745132781460,
   unpack 43 1 2080677907569,
   unpack 44 1 16477704923904,
   unpack 45 1 7253815050913,
   unpack 44 1 14063059160042,
   unpack 87 1 11438426928590976684645364,
   unpack 80 1 1167754280206954510194091,
   unpack 76 1 17454326098514216461386,
   unpack 73 1 7292963624341164535922,
   unpack 69 1 109325352033606865629,
   unpack 66 1 57257736472023844203,
   unpack 62 1 102239074396497392,
   unpack 60 1 1037960742257523031,
   unpack 58 1 54202289301753993,
   unpack 56 1 58846668325185861,
   unpack 54 1 2107178371778605,
   unpack 53 1 6951709710824564,
   unpack 52 1 1024892860436421,
   unpack 51 1 1846344411532823,
   unpack 51 1 491979482252160,
   unpack 51 1 1715877631644297,
   unpack 50 1 84454994917919,
   unpack 50 1 1017743371455410,
   unpack 50 1 102533322637641,
   unpack 50 1 1006759865449293,
   unpack 50 1 133912868879221,
   unpack 50 1 989257281241451,
   unpack 50 1 133603367231641,
   unpack 50 1 979808253861992,
   unpack 50 1 135697804346441,
   unpack 50 1 1111839402772382,
   unpack 51 1 541060623870766,
   unpack 51 1 1766688816414747,
   unpack 51 1 337031673905618]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 29 60 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 29 60 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 29 60 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 29 60 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 29 60 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 29 60 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 29 60 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 29 60 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 29 60 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 29 60 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 29 60 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 29 60 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 29 60 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 29 60 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 29 60 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 29 60 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 29 60 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 29 60 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 29 60 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 29 60 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 29 60 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 29 60 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 29 60 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 29 60 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 29 60 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 29 60 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 29 60 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 29 60 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 29 60 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 29 60 d t 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 29 60 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29

end FermionOffset.Pt29s60

namespace FermionOffset.Pt29s61

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 131 1 2361129467683753853853498429727072845824

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 126 1 20346499891457714277409058477872059410,
   unpack 120 1 247574050582635838359510718262884727,
   unpack 115 1 32411612312015396654005491137700865,
   unpack 116 1 10134114349495177003055972713816581,
   unpack 108 1 323360835955856396755001648785437,
   unpack 103 1 1001765122873067947170263110889,
   unpack 111 1 368458953635117841246094812276882,
   unpack 105 1 34574186153989088753675749689235,
   unpack 99 1 604710062164056919293664012511,
   unpack 98 1 251558716624036731012032881668,
   unpack 109 1 125849906462827352758824835846478,
   unpack 102 1 1069686171714830491539127798853,
   unpack 98 1 29207335073383335447072526125,
   unpack 93 1 9106782123483159584147204046,
   unpack 90 1 297736319431343168579068278,
   unpack 105 1 2358018170606169230611273315372,
   unpack 99 1 588340964617783831007121991162,
   unpack 94 1 3795935515868986457955637375,
   unpack 92 1 3744277415134490582732038347,
   unpack 85 1 29444349303030942365352261,
   unpack 83 1 9177631228363499710944804,
   unpack 104 1 1673750411439539452114705901403,
   unpack 95 1 3803362311147435601799514318,
   unpack 93 1 774313372966081509736288379,
   unpack 86 1 66543613652997257319055885,
   unpack 85 1 7200137580315731523630853,
   unpack 81 1 497831409395880809017174,
   unpack 78 1 50981095996665098473242,
   unpack 100 1 14123911286602696667791035010,
   unpack 95 1 31445580361321634103771874499,
   unpack 90 1 208312921240586203852421733,
   unpack 86 1 74553403427944941221709941,
   unpack 81 1 1985787880229006960479204,
   unpack 77 1 133773751042650106268429,
   unpack 74 1 15052213043855085311874,
   unpack 73 1 8168256454739636378092,
   unpack 99 1 122486397126238513762602450010,
   unpack 91 1 2286812360524923376552990341,
   unpack 89 1 136438714466329787333805847,
   unpack 80 1 1022512259445163802400157,
   unpack 78 1 62020952169111331608231,
   unpack 73 1 607816896807559117465,
   unpack 71 1 349534969987808158008,
   unpack 70 1 1076236064716547338774,
   unpack 68 1 56546080787254421217,
   unpack 95 1 5765050905740404347768592922,
   unpack 91 1 1894834619359465119144113292,
   unpack 85 1 1707050404456281748676535,
   unpack 80 1 1018334399832723059813318,
   unpack 72 1 45625831833743928539,
   unpack 71 1 1905632940546534525416,
   unpack 68 1 237215694351734707747,
   unpack 69 1 535220619250499182801,
   unpack 64 1 14114690592571707632,
   unpack 65 1 30617016348002305128,
   unpack 93 1 2226082770418848248174226556,
   unpack 88 1 303259801945975950211623370,
   unpack 83 1 704439674021957402408386,
   unpack 77 1 148178352678487314214462,
   unpack 72 1 550400861145848243743,
   unpack 71 1 406535123529989048564,
   unpack 69 1 28158755272709554991,
   unpack 65 1 31626748476518651275,
   unpack 65 1 6759077371118318007,
   unpack 61 1 2065580275793408627,
   unpack 61 1 201374855322875223,
   unpack 91 1 340308780687918091665895942,
   unpack 86 1 74870141101179625038910438,
   unpack 81 1 233166293732129426018148,
   unpack 77 1 115283262241703215693854,
   unpack 73 1 7094539603211896655054,
   unpack 69 1 500226096047541490860,
   unpack 66 1 12579327874297557922,
   unpack 65 1 34395573940562494923,
   unpack 62 1 893413153960030711,
   unpack 61 1 2185636728989032589,
   unpack 58 1 38063741203331393,
   unpack 57 1 138096702473391357,
   unpack 89 1 137630212178784432974614942,
   unpack 85 1 30061844639025746649540147,
   unpack 80 1 214008922633849892971018,
   unpack 74 1 18800612125103836234486,
   unpack 66 1 61608978287193107071,
   unpack 66 1 12855167591853297212,
   unpack 66 1 12607554973672725220,
   unpack 63 1 7663347781865381352,
   unpack 62 1 996094848365964715,
   unpack 59 1 491992237542952790,
   unpack 58 1 51689529684488742,
   unpack 54 1 16978973790338448,
   unpack 54 1 2076746285954798,
   unpack 87 1 25589367581468850359874784,
   unpack 83 1 8966402163515118996112314,
   unpack 79 1 116191225939890355647552,
   unpack 72 1 3821376963219773511985,
   unpack 66 1 64373460161188823140,
   unpack 65 1 33446688626369314849,
   unpack 64 1 1707170869116783077,
   unpack 62 1 4194894844196839833,
   unpack 60 1 225977328978281809,
   unpack 59 1 453772617099041910,
   unpack 55 1 1065450349294558,
   unpack 55 1 28153447533200496,
   unpack 51 1 132961973833882,
   unpack 52 1 3495240219457660,
   unpack 86 1 1134264879028941871249109,
   unpack 82 1 4712020444884046780282009,
   unpack 77 1 4637097230764673844283,
   unpack 70 1 1075733341697742474458,
   unpack 67 1 27755731042994865850,
   unpack 65 1 32688962411662348674,
   unpack 63 1 193117626484857038,
   unpack 61 1 1747191776361701610,
   unpack 60 1 258040638786971514,
   unpack 57 1 118324627286263216,
   unpack 56 1 15731894922068787,
   unpack 52 1 3680769592591927,
   unpack 52 1 191234129113963,
   unpack 45 1 2827627653055,
   unpack 50 1 169437639030125,
   unpack 87 1 36647580708044319152030610,
   unpack 82 1 3679932942895758361272385,
   unpack 76 1 15696146500905005645219,
   unpack 71 1 2239995235302602887195,
   unpack 64 1 2591400264331688800,
   unpack 66 1 60101930978489006420,
   unpack 62 1 1090986834332269801,
   unpack 61 1 1914642033153593965,
   unpack 58 1 49320235791305970,
   unpack 57 1 124462280376533553,
   unpack 53 1 1332495027444947,
   unpack 53 1 8131184928476075,
   unpack 49 1 76324019859524,
   unpack 50 1 1050164628172838,
   unpack 44 1 1274899054017,
   unpack 48 1 261477863972256,
   unpack 86 1 3808489311670895028112996,
   unpack 80 1 1025423101979045004181182,
   unpack 75 1 4773106831257452028257,
   unpack 67 1 144952623360689017223,
   unpack 68 1 64094819279757582042,
   unpack 64 1 18196716651405857849,
   unpack 63 1 1796186041133251320,
   unpack 59 1 512445228361807653,
   unpack 59 1 142714137711396459,
   unpack 55 1 35493640229572040,
   unpack 54 1 1816853168749723,
   unpack 51 1 1919844691248179,
   unpack 51 1 460273767718721,
   unpack 46 1 62992590059879,
   unpack 48 1 237170165633,
   unpack 42 1 4394931036353,
   unpack 47 1 34140827686223,
   unpack 85 1 3056452263219236329670353,
   unpack 78 1 298943891447771219919409,
   unpack 73 1 1309671065082494313458,
   unpack 69 1 455049421349678465799,
   unpack 67 1 25595988318988898097,
   unpack 65 1 29251836185623749796,
   unpack 62 1 1143686433581231151,
   unpack 60 1 951481299593121449,
   unpack 57 1 10148602503242539,
   unpack 56 1 57867129036624802,
   unpack 53 1 2231927994327760,
   unpack 52 1 3541779230459638,
   unpack 49 1 131068725949542,
   unpack 49 1 446518861969486,
   unpack 46 1 15345907558174,
   unpack 47 1 107197434642961,
   unpack 44 1 3396300624575,
   unpack 44 1 16890217816925,
   unpack 84 1 3875212948402182193715721,
   unpack 78 1 242247633510977829953462,
   unpack 72 1 1090837000609311208160,
   unpack 69 1 544586705511476038644,
   unpack 67 1 22028834055451377509,
   unpack 64 1 14389298041961290836,
   unpack 62 1 963820107898088134,
   unpack 59 1 493509918104315806,
   unpack 57 1 4537213406906268,
   unpack 55 1 27862072115832798,
   unpack 53 1 1357347940706685,
   unpack 50 1 1022193579146648,
   unpack 49 1 48239773969750,
   unpack 47 1 118509233359087,
   unpack 47 1 24052303854275,
   unpack 45 1 28000483487333,
   unpack 45 1 6938599700484,
   unpack 43 1 7875643766464,
   unpack 42 1 619896095785,
   unpack 83 1 1881102892930194849405855,
   unpack 77 1 149465571395033252358624,
   unpack 72 1 774919644408846192286,
   unpack 70 1 986848052196965210000,
   unpack 66 1 1248974001605502886,
   unpack 64 1 14958447677591462939,
   unpack 61 1 430460161646886084,
   unpack 59 1 515875871433727516,
   unpack 57 1 32664085674047543,
   unpack 55 1 28225474756997719,
   unpack 52 1 829498251533329,
   unpack 50 1 1097577478854659,
   unpack 48 1 58413751322409,
   unpack 47 1 133322435309253,
   unpack 45 1 4487514477232,
   unpack 45 1 30569115855494,
   unpack 43 1 1466758150434,
   unpack 43 1 6831847841334,
   unpack 40 1 944913675616,
   unpack 41 1 1876765795019,
   unpack 83 1 1665362425395288833785769,
   unpack 77 1 123670595003204400183518,
   unpack 73 1 1801594606649620038296,
   unpack 69 1 570758357567263548155,
   unpack 66 1 2646305670973107364,
   unpack 63 1 8367095796964331958,
   unpack 61 1 343961996018930656,
   unpack 58 1 275455087759000181,
   unpack 57 1 32955270878163626,
   unpack 54 1 14481817544393061,
   unpack 52 1 700998097824148,
   unpack 49 1 522336916020460,
   unpack 48 1 43647042339152,
   unpack 46 1 61301633479333,
   unpack 46 1 13917268777769,
   unpack 43 1 8224467575003,
   unpack 44 1 3403134714010,
   unpack 41 1 2101119211260,
   unpack 41 1 153341145599,
   unpack 40 1 32568689096,
   unpack 41 1 500259200932,
   unpack 82 1 649233837650899579499456,
   unpack 77 1 115003255675655898048769,
   unpack 73 1 2245084316059786942685,
   unpack 69 1 524625464047571319804,
   unpack 66 1 15261913342607982927,
   unpack 63 1 7804934480909369035,
   unpack 60 1 47574010592340487,
   unpack 58 1 278723703351934693,
   unpack 56 1 13245409797126432,
   unpack 54 1 14484198450918844,
   unpack 51 1 195911755672914,
   unpack 49 1 559834680301826,
   unpack 47 1 15975846913207,
   unpack 47 1 113074458861178,
   unpack 44 1 465358709571,
   unpack 45 1 29182522399453,
   unpack 42 1 757019852783,
   unpack 43 1 7202885937920,
   unpack 40 1 996410120005,
   unpack 42 1 3519476765491,
   unpack 39 1 132077267545,
   unpack 41 1 1790639902885,
   unpack 81 1 14228038060746535961126,
   unpack 77 1 120913071024544085489667,
   unpack 73 1 2188587127114532892397,
   unpack 69 1 483471354020535644234,
   unpack 65 1 2425771182490760001,
   unpack 62 1 4579370172542166646,
   unpack 60 1 174704159101170956,
   unpack 58 1 229968004481529143,
   unpack 56 1 17178278095319240,
   unpack 53 1 7754524383964396,
   unpack 51 1 298628658219520,
   unpack 49 1 423833846575597,
   unpack 48 1 66196011053561,
   unpack 45 1 34222063833866,
   unpack 46 1 14702744811844,
   unpack 42 1 4194478697465,
   unpack 44 1 1820026889930,
   unpack 40 1 975450892671,
   unpack 42 1 294528911288,
   unpack 41 1 522540182532,
   unpack 41 1 330062703483,
   unpack 40 1 270768985193,
   unpack 40 1 143424548063,
   unpack 81 1 171399404804189850500830,
   unpack 77 1 138094125350827482328069,
   unpack 73 1 998275184422758417861,
   unpack 69 1 519434004833004102633,
   unpack 65 1 5660635234001041240,
   unpack 62 1 4357447008116207774,
   unpack 60 1 97830261707029618,
   unpack 58 1 217787164040408831,
   unpack 55 1 2107989966398910,
   unpack 53 1 7282889775942926,
   unpack 50 1 116797707395203,
   unpack 48 1 279023748824017,
   unpack 39 1 448311900012,
   unpack 46 1 59566410033700,
   unpack 43 1 1111481877706,
   unpack 45 1 28677644108142,
   unpack 42 1 502003868118,
   unpack 43 1 7964277549258,
   unpack 41 1 199759737372,
   unpack 42 1 4142187407619,
   unpack 41 1 115828660292,
   unpack 42 1 3352069412670,
   unpack 38 1 209941127028,
   unpack 41 1 2175292931510,
   unpack 83 1 1732585177366124540352611,
   unpack 78 1 256813599313122049511368,
   unpack 74 1 3930595569437389405496,
   unpack 69 1 553692459281238320873,
   unpack 66 1 12053457240886920027,
   unpack 63 1 8337692539118823332,
   unpack 61 1 551362223622144200,
   unpack 58 1 241782879982511382,
   unpack 55 1 1026583063492082,
   unpack 53 1 7217524429493595,
   unpack 50 1 101617335560328,
   unpack 47 1 129013342123960,
   unpack 47 1 29438186897731,
   unpack 39 1 446499190626,
   unpack 45 1 4832222547494,
   unpack 44 1 14103182699974,
   unpack 44 1 14708432191,
   unpack 43 1 8503608051601,
   unpack 43 1 1035164741013,
   unpack 43 1 6634246907070,
   unpack 43 1 1292950085006,
   unpack 43 1 6741721417399,
   unpack 43 1 2113557905408,
   unpack 42 1 3457873345614,
   unpack 43 1 2046325724896,
   unpack 84 1 231686711350625895714260,
   unpack 79 1 547912650249483647245378,
   unpack 74 1 776626026408032533775,
   unpack 70 1 1131862414305818000788,
   unpack 67 1 12873161497399589831,
   unpack 64 1 17554251127322404565,
   unpack 62 1 1148986678575785431,
   unpack 59 1 440362666385887570,
   unpack 55 1 982578774735837,
   unpack 53 1 8072871573105950,
   unpack 50 1 137685215617096,
   unpack 49 1 443389653593698,
   unpack 47 1 32946667045595,
   unpack 46 1 63032944736860,
   unpack 42 1 4190198728268,
   unpack 44 1 13646774191980,
   unpack 44 1 3662530513267,
   unpack 44 1 15219857401111,
   unpack 43 1 1169667953590,
   unpack 41 1 2164056045497,
   unpack 42 1 511191665066,
   unpack 43 1 6704088002084,
   unpack 38 1 42731685957,
   unpack 41 1 2130505489730,
   unpack 42 1 685918767149,
   unpack 43 1 7607970703041,
   unpack 87 1 35857548570299940788269052,
   unpack 81 1 1839386600236762388138451,
   unpack 76 1 14661036632799030657468,
   unpack 72 1 4093455915018057316028,
   unpack 69 1 117272426426303363031,
   unpack 66 1 55589167625550914720,
   unpack 62 1 269238747152233801,
   unpack 59 1 545666796700709057,
   unpack 56 1 5276665855712118,
   unpack 54 1 16030862918590617,
   unpack 52 1 158948940853324,
   unpack 50 1 854943332486092,
   unpack 49 1 86035227066704,
   unpack 47 1 136882862903492,
   unpack 46 1 5370940477735,
   unpack 45 1 27087189621022,
   unpack 46 1 2740764740740,
   unpack 46 1 64336962120014,
   unpack 46 1 9592141259784,
   unpack 46 1 59719628845585,
   unpack 46 1 11985179326555,
   unpack 46 1 58507552667952,
   unpack 46 1 12198075366938,
   unpack 46 1 56495474637224,
   unpack 45 1 3761333420664,
   unpack 45 1 30282920145072,
   unpack 46 1 9552880965559,
   unpack 88 1 12590275270987484084168957,
   unpack 82 1 3970527166172571365391876,
   unpack 78 1 72832334605584782352232,
   unpack 74 1 14894942623549917117003,
   unpack 70 1 99782574435879856972,
   unpack 67 1 120048083352225634073,
   unpack 64 1 4071717531954426020,
   unpack 61 1 1749082687668675314,
   unpack 58 1 36854058950924413,
   unpack 56 1 59734151213946233,
   unpack 54 1 981818079425838,
   unpack 52 1 4494816753425844,
   unpack 51 1 542971549037376,
   unpack 49 1 547197308327979,
   unpack 48 1 54218314595593,
   unpack 45 1 6615973234507,
   unpack 43 1 7852052119085,
   unpack 44 1 15892472303425,
   unpack 44 1 1587452245937,
   unpack 42 1 4090288809644,
   unpack 45 1 1024339300600,
   unpack 46 1 57981576474607,
   unpack 42 1 270711908753,
   unpack 45 1 2414581656793,
   unpack 46 1 11288074099391,
   unpack 48 1 214781775731603,
   unpack 47 1 11582971608059,
   unpack 47 1 121795138373538,
   unpack 90 1 197789972852076058307769492,
   unpack 83 1 8406848899117565482407345,
   unpack 79 1 59220783169737908944970,
   unpack 75 1 34079202934316832476985,
   unpack 72 1 1016928686397860800218,
   unpack 68 1 276825539638803353366,
   unpack 65 1 540656743140645538,
   unpack 63 1 7622962232808712544,
   unpack 61 1 511314727597783906,
   unpack 59 1 464248079133604392,
   unpack 57 1 17532599778191900,
   unpack 56 1 59259148616168307,
   unpack 55 1 8160416911743135,
   unpack 54 1 15226367699077305,
   unpack 54 1 3874277672811331,
   unpack 54 1 13614215656506536,
   unpack 53 1 576399220052723,
   unpack 53 1 8182809629103303,
   unpack 53 1 1224118647903395,
   unpack 53 1 7522928416861207,
   unpack 53 1 1630456401278286,
   unpack 53 1 7246224504386085,
   unpack 53 1 1902460681024716,
   unpack 52 1 4494088254956296,
   unpack 53 1 2169430481944844,
   unpack 53 1 7399318080236938,
   unpack 53 1 1589584138067567,
   unpack 53 1 6894034408903713,
   unpack 53 1 1781790196760896]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 29 61 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 29 61 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 29 61 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 29 61 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 29 61 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 29 61 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 29 61 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 29 61 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 29 61 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 29 61 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 29 61 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 29 61 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 29 61 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 29 61 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 29 61 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 29 61 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 29 61 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 29 61 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 29 61 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 29 61 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 29 61 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 29 61 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 29 61 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 29 61 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 29 61 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 29 61 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 29 61 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 29 61 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 29 61 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 29 61 d t 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 29 61 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29

end FermionOffset.Pt29s61

namespace FermionOffset.Pt29s62

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 128 1 270141183460469231731687303715884105728

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 122 1 296309191397132144847195387087816042,
   unpack 116 1 13240819759128482879338743624716830,
   unpack 111 1 2182748571251349448967696823219760,
   unpack 113 1 1932314129125316040567182627692139,
   unpack 106 1 68174113859798799371962160947505,
   unpack 99 1 61574121518928033819089529908,
   unpack 108 1 13026284994278671986994910444040,
   unpack 102 1 5022798439706442167780704561715,
   unpack 97 1 134076759048524883574271995734,
   unpack 95 1 32145081404062003022137521684,
   unpack 106 1 19518237506190721116250304633819,
   unpack 98 1 31949861714404041258574153188,
   unpack 95 1 8984121527169897680244223340,
   unpack 90 1 1023146622706457205979005867,
   unpack 87 1 29705544776993880336350982,
   unpack 101 1 152777625007210044663110461769,
   unpack 96 1 62395614235652351125493829440,
   unpack 90 1 15300287401988974689678202,
   unpack 88 1 281516870830417777180045727,
   unpack 81 1 396887827701112504050734,
   unpack 80 1 1013324386364090422193921,
   unpack 101 1 613321136551768163874527313226,
   unpack 87 1 11896264597903987933374661,
   unpack 90 1 301868344339227881823944135,
   unpack 83 1 8858206364839025132205975,
   unpack 82 1 1081928129892684089475716,
   unpack 77 1 35626354634172665673869,
   unpack 74 1 2558837997190033483635,
   unpack 97 1 30425770777091324329319430516,
   unpack 92 1 3800972891506432028308309571,
   unpack 86 1 11145029334018736792667768,
   unpack 83 1 8949631141940994495440704,
   unpack 76 1 60284614429420853200221,
   unpack 74 1 18765240105969561522006,
   unpack 71 1 2341830551528637919884,
   unpack 70 1 940061241053832626758,
   unpack 96 1 17354557701588239820201881411,
   unpack 88 1 306765057281937378039444949,
   unpack 85 1 5137232416195736294573707,
   unpack 78 1 274286273728578922861061,
   unpack 76 1 12372483975245648883320,
   unpack 72 1 1175054332677051927796,
   unpack 68 1 60463952953620179393,
   unpack 67 1 113022077561948972305,
   unpack 65 1 7508324703133259051,
   unpack 92 1 151323628828812046908347967,
   unpack 87 1 150346229732488225431138638,
   unpack 81 1 266801286383756759666861,
   unpack 78 1 261415531532809110622577,
   unpack 73 1 7272514277480681846454,
   unpack 70 1 956019147598080374119,
   unpack 67 1 118647562781401709057,
   unpack 66 1 64840911883308039761,
   unpack 61 1 1863241020498213577,
   unpack 61 1 2276420474748644317,
   unpack 90 1 150680454426536756882231238,
   unpack 85 1 32050818410129297472464634,
   unpack 80 1 281060595854648665341531,
   unpack 73 1 8963472605019427161881,
   unpack 71 1 261680807961369088594,
   unpack 68 1 22676306250422220164,
   unpack 66 1 7635434018878349421,
   unpack 61 1 1757242719949541052,
   unpack 62 1 1045904008790881223,
   unpack 57 1 119756761641322108,
   unpack 58 1 50322581883226481,
   unpack 88 1 52552701401395243014873044,
   unpack 83 1 8364337925002026183289355,
   unpack 77 1 5408188208695650209881,
   unpack 73 1 9258494187579712137469,
   unpack 69 1 561198709934154573703,
   unpack 66 1 62205118003800056229,
   unpack 61 1 355218488027943599,
   unpack 62 1 3747097937545862281,
   unpack 58 1 47052624169268306,
   unpack 58 1 230550032024242643,
   unpack 54 1 1011765994952180,
   unpack 54 1 15151742661655653,
   unpack 85 1 1164518379670396269442314,
   unpack 81 1 2223058670439835404401597,
   unpack 76 1 12417263935922835216365,
   unpack 70 1 889050016317950533461,
   unpack 66 1 14039946046095337513,
   unpack 63 1 1913554377204936744,
   unpack 62 1 457044819407573396,
   unpack 59 1 449380872197923756,
   unpack 58 1 36403000736334001,
   unpack 55 1 29452943579704080,
   unpack 54 1 800493782612486,
   unpack 49 1 555319979290384,
   unpack 51 1 473885596646150,
   unpack 83 1 1106404493990156514716195,
   unpack 79 1 586826585996523853289971,
   unpack 75 1 7162468524146691613935,
   unpack 65 1 33170210419316389295,
   unpack 61 1 92582434816952148,
   unpack 62 1 3505309997482940172,
   unpack 60 1 73847692040622202,
   unpack 58 1 281648018453464285,
   unpack 56 1 11477574878308882,
   unpack 55 1 31025504917166495,
   unpack 52 1 792221021973356,
   unpack 51 1 1903222136086677,
   unpack 48 1 48545308763357,
   unpack 48 1 235331160030346,
   unpack 82 1 814099296853801563491835,
   unpack 78 1 250135128975114256548742,
   unpack 73 1 1559413312963485978884,
   unpack 66 1 71255166756095526824,
   unpack 64 1 3553611789252455556,
   unpack 62 1 3556418925280416712,
   unpack 59 1 43653012460975175,
   unpack 57 1 112373701667362155,
   unpack 56 1 16208773350933671,
   unpack 53 1 8486009870364639,
   unpack 52 1 941400111923269,
   unpack 49 1 459833385488826,
   unpack 48 1 9901961168292,
   unpack 45 1 31551112241799,
   unpack 46 1 15659673741046,
   unpack 81 1 348512058110246582928606,
   unpack 76 1 66062392752999589414756,
   unpack 71 1 433915358283402836897,
   unpack 68 1 231415620569549742565,
   unpack 64 1 4290799359764982961,
   unpack 62 1 3531620914149868336,
   unpack 58 1 32612523176342701,
   unpack 56 1 71434084234996656,
   unpack 55 1 8764941373217162,
   unpack 53 1 7492558760376705,
   unpack 50 1 42605162907628,
   unpack 49 1 460952777392544,
   unpack 47 1 27395321118370,
   unpack 46 1 55886789003030,
   unpack 44 1 3396107407835,
   unpack 43 1 8455802920651,
   unpack 82 1 435655393109861216388893,
   unpack 74 1 18530380455668385871598,
   unpack 71 1 484041393059467753933,
   unpack 65 1 29642550984581301289,
   unpack 64 1 362841215366980123,
   unpack 61 1 1733139426631519956,
   unpack 59 1 113242020507894076,
   unpack 55 1 33276301861717197,
   unpack 54 1 185056936939147,
   unpack 52 1 3597117530616019,
   unpack 50 1 90302905431615,
   unpack 47 1 134308217636427,
   unpack 47 1 30354687025293,
   unpack 44 1 15369026184944,
   unpack 44 1 2777683253381,
   unpack 40 1 963803514663,
   unpack 41 1 184655029963,
   unpack 79 1 91882612764562965122704,
   unpack 75 1 31916762535169170084699,
   unpack 69 1 50556578097561555111,
   unpack 61 1 2285799246695321655,
   unpack 64 1 3285209594300280522,
   unpack 61 1 1885147774701478391,
   unpack 58 1 29033347993427553,
   unpack 56 1 62626619917928764,
   unpack 54 1 3690402089017101,
   unpack 52 1 4123887632390253,
   unpack 49 1 38655766957536,
   unpack 48 1 238295102710854,
   unpack 45 1 3283201072473,
   unpack 45 1 26946736466280,
   unpack 41 1 17409497171,
   unpack 42 1 3618710120476,
   unpack 39 1 485266199155,
   unpack 39 1 434776406105,
   unpack 80 1 229487476396223897245585,
   unpack 74 1 17171384692482214631490,
   unpack 68 1 28714796176064319501,
   unpack 66 1 56708099651129326376,
   unpack 63 1 10842945047670030,
   unpack 60 1 1038561498545658485,
   unpack 58 1 39466632006977202,
   unpack 55 1 35056470808920078,
   unpack 54 1 3573552154046119,
   unpack 51 1 1955073366771534,
   unpack 49 1 12736533327849,
   unpack 47 1 108303633918059,
   unpack 46 1 17474928455451,
   unpack 43 1 7579205964056,
   unpack 43 1 1893920872106,
   unpack 40 1 824965489970,
   unpack 40 1 209247704920,
   unpack 37 1 123539985299,
   unpack 36 1 13464581349,
   unpack 77 1 32904052187128965966912,
   unpack 73 1 7182696357296521771439,
   unpack 69 1 75737817883740811085,
   unpack 66 1 66232922530340589372,
   unpack 63 1 924164592509972340,
   unpack 60 1 1032938061641809511,
   unpack 58 1 68093380116158856,
   unpack 55 1 34465823011072863,
   unpack 53 1 642981759041645,
   unpack 51 1 1977921035380602,
   unpack 49 1 119821648509854,
   unpack 46 1 69524569885460,
   unpack 45 1 8616418041730,
   unpack 43 1 7671558710603,
   unpack 41 1 112067688418,
   unpack 40 1 922443873676,
   unpack 37 1 6660218334,
   unpack 38 1 235128274247,
   unpack 35 1 32370041061,
   unpack 37 1 121891199433,
   unpack 80 1 193212478111532474340165,
   unpack 72 1 4284765221331235852048,
   unpack 70 1 280300126231811125706,
   unpack 66 1 61737128524852367247,
   unpack 63 1 1127282930449160612,
   unpack 60 1 935821042933691084,
   unpack 58 1 71275701368926596,
   unpack 55 1 29429414925163408,
   unpack 53 1 988418066525510,
   unpack 51 1 1697782357373667,
   unpack 49 1 130886611876634,
   unpack 46 1 54254963108342,
   unpack 44 1 2363970001054,
   unpack 42 1 3790463329955,
   unpack 41 1 383768038697,
   unpack 38 1 270951395557,
   unpack 39 1 54513969160,
   unpack 36 1 1829759462,
   unpack 37 1 3868788167,
   unpack 36 1 15310467512,
   unpack 37 1 25307105892,
   unpack 78 1 35264957131443465031799,
   unpack 73 1 8795586162135272124104,
   unpack 69 1 46682461376775056765,
   unpack 66 1 61994225985854938002,
   unpack 63 1 1970051363575188622,
   unpack 60 1 906293315430202295,
   unpack 57 1 21779124621416908,
   unpack 55 1 29828008954334773,
   unpack 53 1 2207920028533171,
   unpack 51 1 1718061112293465,
   unpack 48 1 59001062672306,
   unpack 46 1 59142634832892,
   unpack 43 1 139040443016,
   unpack 43 1 6866624768468,
   unpack 39 1 88599856239,
   unpack 40 1 995256369547,
   unpack 38 1 230313286871,
   unpack 39 1 423813566866,
   unpack 38 1 222860132997,
   unpack 38 1 225786683359,
   unpack 36 1 64368022276,
   unpack 37 1 119870771895,
   unpack 78 1 42000939888211054937933,
   unpack 73 1 9367392834723493889596,
   unpack 69 1 61190156935029158617,
   unpack 66 1 60699301243524133026,
   unpack 63 1 2296218400582875467,
   unpack 59 1 535988793067689157,
   unpack 57 1 26544247370979517,
   unpack 54 1 17671999379806562,
   unpack 52 1 133513857087561,
   unpack 50 1 909163880651911,
   unpack 48 1 53167666301622,
   unpack 45 1 27924377638119,
   unpack 44 1 2609967041315,
   unpack 41 1 1678570646472,
   unpack 42 1 885732272951,
   unpack 37 1 9414608567,
   unpack 40 1 132223198158,
   unpack 36 1 66511112281,
   unpack 38 1 49152889485,
   unpack 36 1 8694559694,
   unpack 37 1 19867352440,
   unpack 33 1 577590901,
   unpack 36 1 6823856436,
   unpack 78 1 26505478457890826772328,
   unpack 74 1 14538971372925674516649,
   unpack 69 1 4912714469764077263,
   unpack 66 1 61159345170676880747,
   unpack 62 1 28997261812977750,
   unpack 60 1 891107380257292226,
   unpack 57 1 22377848992032345,
   unpack 54 1 16870056136734275,
   unpack 52 1 160803851660724,
   unpack 50 1 921000076197570,
   unpack 47 1 32958723951679,
   unpack 45 1 32457091603939,
   unpack 40 1 52545569855,
   unpack 42 1 3884939712856,
   unpack 39 1 20580635898,
   unpack 41 1 1845582056139,
   unpack 39 1 93545643817,
   unpack 40 1 900634949451,
   unpack 38 1 7026768916,
   unpack 39 1 416113303440,
   unpack 38 1 49206476089,
   unpack 38 1 212133580429,
   unpack 38 1 53227134626,
   unpack 38 1 217237694307,
   unpack 79 1 80141423515703502894250,
   unpack 74 1 18266383898516515843164,
   unpack 70 1 206218298986118088704,
   unpack 66 1 68054738450411951014,
   unpack 63 1 1017483774772375496,
   unpack 60 1 1008004010816884536,
   unpack 57 1 3189694559549926,
   unpack 55 1 28793218521683936,
   unpack 52 1 236045376401004,
   unpack 50 1 872834495574909,
   unpack 47 1 15022508773148,
   unpack 43 1 8718369702086,
   unpack 43 1 1737942418468,
   unpack 40 1 863798225915,
   unpack 39 1 6740910271,
   unpack 40 1 900458270977,
   unpack 41 1 459368695331,
   unpack 40 1 856918761393,
   unpack 39 1 130109327663,
   unpack 38 1 211753396591,
   unpack 39 1 95110888838,
   unpack 39 1 414476517612,
   unpack 38 1 40934753685,
   unpack 35 1 28120178639,
   unpack 39 1 136688821387,
   unpack 81 1 452066026352879128979254,
   unpack 76 1 57334230340538757525456,
   unpack 70 1 76077529858508017646,
   unpack 67 1 138226095670421193632,
   unpack 64 1 2846050431253074850,
   unpack 61 1 1883375942930309540,
   unpack 58 1 44055257457533364,
   unpack 55 1 31827241299894598,
   unpack 52 1 586762014219260,
   unpack 50 1 952522438629474,
   unpack 48 1 65128525697809,
   unpack 44 1 16663829581531,
   unpack 44 1 3546921263095,
   unpack 42 1 3523962528612,
   unpack 40 1 253689812352,
   unpack 38 1 224167376617,
   unpack 40 1 112715127958,
   unpack 41 1 1652829498432,
   unpack 40 1 21893749704,
   unpack 38 1 241879168303,
   unpack 39 1 102076729309,
   unpack 40 1 898462780212,
   unpack 39 1 19595694260,
   unpack 39 1 443038004295,
   unpack 39 1 60377209313,
   unpack 40 1 1004440876721,
   unpack 83 1 1631576463299002395391929,
   unpack 77 1 120779534443822433249999,
   unpack 72 1 948200998545017965917,
   unpack 69 1 464519108749246611663,
   unpack 65 1 4233207201057421286,
   unpack 62 1 3610222532182012885,
   unpack 59 1 120253313776902619,
   unpack 55 1 33377734699525485,
   unpack 53 1 1509039228664272,
   unpack 51 1 1738140013293337,
   unpack 49 1 59706334989529,
   unpack 47 1 109858382224012,
   unpack 45 1 6523193409532,
   unpack 43 1 8274518857216,
   unpack 42 1 584127083405,
   unpack 41 1 1812455714212,
   unpack 42 1 763952202165,
   unpack 42 1 4088047340797,
   unpack 42 1 1016898404299,
   unpack 42 1 3569191613196,
   unpack 42 1 963365430897,
   unpack 41 1 2101800959715,
   unpack 42 1 925183549655,
   unpack 41 1 2124226920919,
   unpack 40 1 73369948165,
   unpack 39 1 469033765256,
   unpack 42 1 559256869680,
   unpack 85 1 7603835924981574868533300,
   unpack 78 1 267544784733328670590109,
   unpack 74 1 3981891834059262027185,
   unpack 70 1 1102057839666924111752,
   unpack 67 1 33656734644820573460,
   unpack 63 1 8081705125592095133,
   unpack 60 1 165637790216321098,
   unpack 57 1 115535295584322765,
   unpack 55 1 8766190376572731,
   unpack 52 1 4446264353209672,
   unpack 51 1 434578966193775,
   unpack 49 1 502495495143649,
   unpack 47 1 24660774413568,
   unpack 45 1 31842656838041,
   unpack 42 1 91028541100,
   unpack 42 1 4164226483100,
   unpack 42 1 3754769949851,
   unpack 42 1 4029674995683,
   unpack 39 1 464904359543,
   unpack 40 1 962713689274,
   unpack 41 1 250950002140,
   unpack 42 1 3547385004252,
   unpack 39 1 5396634282,
   unpack 39 1 46181156343,
   unpack 42 1 274585148513,
   unpack 43 1 7736286961562,
   unpack 42 1 4183431126096,
   unpack 43 1 7191228825300,
   unpack 86 1 3563618596667436005609292,
   unpack 80 1 927424851649711244674274,
   unpack 75 1 537714840135387343520,
   unpack 72 1 3907601594937977026913,
   unpack 68 1 13943667811207463498,
   unpack 65 1 32306551209230510703,
   unpack 62 1 668529906037397200,
   unpack 60 1 894064347449164670,
   unpack 57 1 22655358579850551,
   unpack 55 1 29637164261996716,
   unpack 54 1 4451679343644723,
   unpack 52 1 4124162363128615,
   unpack 51 1 390134824618328,
   unpack 50 1 894253080147805,
   unpack 50 1 277214051605082,
   unpack 49 1 503883585773995,
   unpack 49 1 68373641645234,
   unpack 49 1 475533523786534,
   unpack 49 1 58249156658805,
   unpack 49 1 482676112075310,
   unpack 49 1 78358684277558,
   unpack 49 1 483744432430250,
   unpack 49 1 79622042872715,
   unpack 49 1 473522323550641,
   unpack 49 1 66550446182756,
   unpack 49 1 528867994304747,
   unpack 49 1 68621859972120,
   unpack 49 1 473694762371321,
   unpack 48 1 59965365354873]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 29 62 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 29 62 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 29 62 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 29 62 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 29 62 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 29 62 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 29 62 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 29 62 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 29 62 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 29 62 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 29 62 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 29 62 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 29 62 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 29 62 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 29 62 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 29 62 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 29 62 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 29 62 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 29 62 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 29 62 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 29 62 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 29 62 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 29 62 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 29 62 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 29 62 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 29 62 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 29 62 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 29 62 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 29 62 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 29 62 d t 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 29 62 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29

end FermionOffset.Pt29s62

namespace FermionOffset.Pt29s63

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 131 1 2361129467683753853853498429727072845824

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 126 1 19361579012393533421671594610102980015,
   unpack 120 1 262983323265112436573216470090520412,
   unpack 115 1 31986098565468945332928616603248585,
   unpack 116 1 16650900753995628803765942415703723,
   unpack 109 1 527734249173234160674496874949256,
   unpack 102 1 402016799043264533764154656593,
   unpack 111 1 284085454415732199245938869050143,
   unpack 105 1 36692520356410535603094139659824,
   unpack 100 1 985412359980808745927112835782,
   unpack 98 1 250655593137781025238874884045,
   unpack 109 1 114076741534153092338796252192939,
   unpack 102 1 956169812155960164684599520138,
   unpack 98 1 40262192221112162464649323145,
   unpack 93 1 7888057313828453667775544801,
   unpack 89 1 12595938224570324629528706,
   unpack 105 1 3256133407960357413760444000971,
   unpack 98 1 302568220595284921363237613110,
   unpack 94 1 655839919109503539418559705,
   unpack 91 1 2194859573897798257887947312,
   unpack 82 1 1016948644499618794563288,
   unpack 83 1 7514499324986201374917242,
   unpack 104 1 2768459541709167590924386993016,
   unpack 94 1 222645073240098074139006512,
   unpack 93 1 1178165979718564360340416141,
   unpack 86 1 58906103433393779952767737,
   unpack 85 1 9103453426619176746675782,
   unpack 80 1 122766405859707452465415,
   unpack 77 1 36225598877248719872838,
   unpack 100 1 254471169325883436131358292,
   unpack 95 1 32072262197853767036324842079,
   unpack 90 1 289648132679100554317805203,
   unpack 86 1 70975663285544208605864337,
   unpack 81 1 1829231455518441701391599,
   unpack 77 1 147458416210083125551138,
   unpack 75 1 28687772098411098273745,
   unpack 73 1 8100163667394438933764,
   unpack 99 1 113054445894664137712229883301,
   unpack 92 1 4175745894169984135318658723,
   unpack 89 1 149098078194002116478483599,
   unpack 79 1 512674660147194691286218,
   unpack 79 1 130407547001972545094171,
   unpack 75 1 7677413359532354269512,
   unpack 72 1 1018149369163718376937,
   unpack 70 1 961347009398000171602,
   unpack 68 1 24206041844681850987,
   unpack 95 1 360587467764749864206456317,
   unpack 91 1 1938321417922162174441745081,
   unpack 85 1 6384414645360385123663275,
   unpack 81 1 1913650590602170906972308,
   unpack 76 1 56818124261755042595755,
   unpack 73 1 7833238501668793728166,
   unpack 70 1 890300154851537243214,
   unpack 69 1 532446338499019315406,
   unpack 62 1 3815444880559303447,
   unpack 65 1 29895933448230643448,
   unpack 93 1 2171884188355317756722201497,
   unpack 88 1 282185246098120195909561324,
   unpack 83 1 925104427790993925311929,
   unpack 77 1 139486033799352928263872,
   unpack 73 1 1475825169205919653612,
   unpack 71 1 574488701749953718224,
   unpack 69 1 80229344045069381647,
   unpack 65 1 36347143783282989776,
   unpack 65 1 7160674174352497912,
   unpack 61 1 2154743634178479102,
   unpack 61 1 276411006935043992,
   unpack 90 1 39488969894380072471654751,
   unpack 86 1 69051929049540993584124517,
   unpack 81 1 88981688215620215911832,
   unpack 76 1 61543853712337830076698,
   unpack 72 1 3839637888451295602898,
   unpack 68 1 265943190687442279596,
   unpack 66 1 3254836177186433301,
   unpack 65 1 30879984897164173261,
   unpack 62 1 829410065724338343,
   unpack 61 1 2019061727826646355,
   unpack 58 1 56782505013362749,
   unpack 57 1 123434945496661870,
   unpack 88 1 33469445831485901907320881,
   unpack 84 1 17760520435028446336259009,
   unpack 79 1 736124161885096079047,
   unpack 73 1 7327656650268941812739,
   unpack 68 1 258056316903221293674,
   unpack 66 1 67607356891886079350,
   unpack 65 1 3222556279115900936,
   unpack 63 1 7910705838490366295,
   unpack 61 1 73082631075227588,
   unpack 59 1 479976488116907822,
   unpack 58 1 61228423509464496,
   unpack 53 1 8567370833848441,
   unpack 54 1 3538770675073212,
   unpack 87 1 33741475089344946842491079,
   unpack 83 1 8169559033181345570196899,
   unpack 78 1 19185402323745327918798,
   unpack 69 1 117179395534414636599,
   unpack 67 1 30684482658295887058,
   unpack 65 1 35891646287297489368,
   unpack 64 1 2751007753177639645,
   unpack 62 1 4170567942164624179,
   unpack 60 1 268827654237858044,
   unpack 59 1 443891075969223525,
   unpack 55 1 1528821249928272,
   unpack 54 1 17692270808882104,
   unpack 51 1 345328501090066,
   unpack 51 1 2053797093707274,
   unpack 86 1 14012069948142217830089669,
   unpack 82 1 3885944189879223570763605,
   unpack 77 1 33199957338294285410794,
   unpack 69 1 498265742243066441054,
   unpack 66 1 5532726899394928730,
   unpack 65 1 31866906278835044962,
   unpack 63 1 376883663316512842,
   unpack 60 1 999467893910751030,
   unpack 59 1 37530417024738602,
   unpack 57 1 117641811649230668,
   unpack 55 1 3434964809317986,
   unpack 52 1 3982081787290511,
   unpack 52 1 797484820619286,
   unpack 48 1 217449623620923,
   unpack 49 1 52132582747379,
   unpack 85 1 6735701340670456294784398,
   unpack 80 1 1062240272229243723445339,
   unpack 75 1 9370926682057026602991,
   unpack 71 1 1779136493510445098973,
   unpack 66 1 13582115659700453480,
   unpack 65 1 32895236620693583494,
   unpack 62 1 796900695164302820,
   unpack 60 1 990847812441750114,
   unpack 58 1 48958044348054432,
   unpack 56 1 71994859704461716,
   unpack 54 1 4204276359482894,
   unpack 52 1 4114119046417003,
   unpack 50 1 178471086192223,
   unpack 49 1 501157084465663,
   unpack 47 1 18375712800416,
   unpack 47 1 134187344773223,
   unpack 85 1 5939631440303759832783287,
   unpack 79 1 519165504851058806729557,
   unpack 74 1 1880700833495433922721,
   unpack 67 1 131379216988760511063,
   unpack 67 1 7964089103070988359,
   unpack 64 1 16273832607076598103,
   unpack 62 1 686487422104518268,
   unpack 59 1 504662295028225176,
   unpack 58 1 51440855192465899,
   unpack 55 1 33268669793086293,
   unpack 54 1 3966569211658717,
   unpack 51 1 1793094838884171,
   unpack 50 1 122632981373962,
   unpack 46 1 69307370455821,
   unpack 47 1 12511331167251,
   unpack 44 1 14346297123361,
   unpack 45 1 3312646557397,
   unpack 83 1 1936321535440749957271646,
   unpack 79 1 487742218218465787090591,
   unpack 73 1 833838678312926218878,
   unpack 67 1 8374260163957577635,
   unpack 67 1 19466378955760123976,
   unpack 64 1 15121528926100538276,
   unpack 61 1 179416348922294175,
   unpack 59 1 548623935638614105,
   unpack 57 1 26953212027144629,
   unpack 55 1 35236507333937664,
   unpack 52 1 637355823782938,
   unpack 51 1 2103863138805458,
   unpack 48 1 33716898383310,
   unpack 48 1 235425288499299,
   unpack 45 1 4947228809717,
   unpack 45 1 35060019781457,
   unpack 43 1 7833078101300,
   unpack 43 1 7279592760851,
   unpack 82 1 866317889609095631247146,
   unpack 78 1 227869940092147246794373,
   unpack 72 1 539371629246433083926,
   unpack 68 1 293799384797000173313,
   unpack 66 1 1654669750756363946,
   unpack 63 1 8984707719549249219,
   unpack 61 1 358751076269102538,
   unpack 59 1 459513736064812365,
   unpack 57 1 28353849078217207,
   unpack 54 1 17512439477053566,
   unpack 52 1 108877523913588,
   unpack 50 1 937096201669781,
   unpack 49 1 110378144555025,
   unpack 46 1 60861541763116,
   unpack 46 1 14073498633995,
   unpack 43 1 8399302868617,
   unpack 43 1 442634178861,
   unpack 40 1 875070093866,
   unpack 41 1 517565734426,
   unpack 81 1 436760573346259821240281,
   unpack 76 1 60699405092505792900669,
   unpack 72 1 647516154618246122720,
   unpack 69 1 583727807553141796828,
   unpack 66 1 11505654802140718900,
   unpack 63 1 8061765602896545915,
   unpack 60 1 20010673233192749,
   unpack 58 1 281007525986217266,
   unpack 56 1 6384145117461091,
   unpack 54 1 15343579652062649,
   unpack 52 1 961665347086863,
   unpack 50 1 850433788810683,
   unpack 48 1 59859418610411,
   unpack 46 1 60918259637510,
   unpack 44 1 337721423554,
   unpack 43 1 8756598420843,
   unpack 40 1 127480946709,
   unpack 41 1 1869925494834,
   unpack 39 1 82924441965,
   unpack 39 1 526198346933,
   unpack 82 1 725834683770396613204249,
   unpack 76 1 72394787651506487940218,
   unpack 73 1 2324721020636159487422,
   unpack 69 1 508572727383997949205,
   unpack 66 1 13566846886598844366,
   unpack 63 1 6943822488870500200,
   unpack 60 1 61078356884546127,
   unpack 58 1 234048749031083170,
   unpack 56 1 11989461721150644,
   unpack 53 1 8674446678684149,
   unpack 51 1 77999879777909,
   unpack 49 1 436563118771965,
   unpack 47 1 12951089066648,
   unpack 45 1 29028355645040,
   unpack 45 1 7892018550761,
   unpack 40 1 81396536047,
   unpack 43 1 2139013015088,
   unpack 39 1 46048986810,
   unpack 41 1 404761666680,
   unpack 39 1 36524270630,
   unpack 40 1 127589284065,
   unpack 81 1 220639522930867295625300,
   unpack 77 1 126210938674833127287754,
   unpack 72 1 228335974134527590677,
   unpack 68 1 287812684667297720048,
   unpack 65 1 1133237168474752113,
   unpack 62 1 4271845914470644136,
   unpack 60 1 188911396772771775,
   unpack 58 1 226344572363554598,
   unpack 55 1 3471237868152110,
   unpack 53 1 8944765712368454,
   unpack 50 1 44465663795069,
   unpack 49 1 491474384236151,
   unpack 46 1 2043494198169,
   unpack 46 1 54067551113169,
   unpack 41 1 1950857470718,
   unpack 44 1 14739305846773,
   unpack 42 1 3651793628673,
   unpack 42 1 3954647765230,
   unpack 41 1 1981743669369,
   unpack 41 1 1770908498376,
   unpack 38 1 48672814759,
   unpack 39 1 513041404246,
   unpack 81 1 563508841970113587323514,
   unpack 76 1 72135364188912815853847,
   unpack 72 1 286893143527116435761,
   unpack 68 1 290100255304670154893,
   unpack 65 1 6005041454468622720,
   unpack 62 1 3992784320263476983,
   unpack 60 1 253267573542804369,
   unpack 57 1 141933751432493263,
   unpack 55 1 3894754160035944,
   unpack 53 1 6790749964812048,
   unpack 51 1 545177293028309,
   unpack 48 1 244407855035898,
   unpack 47 1 29535444079836,
   unpack 44 1 13656871643230,
   unpack 45 1 7060731378769,
   unpack 42 1 370129034108,
   unpack 43 1 1215096777836,
   unpack 39 1 462130442027,
   unpack 41 1 268595881162,
   unpack 38 1 40830487879,
   unpack 40 1 74205584974,
   unpack 37 1 130616014435,
   unpack 39 1 100310381035,
   unpack 80 1 233431068278405217871417,
   unpack 76 1 65214842081601628877594,
   unpack 72 1 56309186305760151410,
   unpack 69 1 467341448923977443520,
   unpack 65 1 6162194134328641884,
   unpack 62 1 3981990876229572021,
   unpack 60 1 231950561058787196,
   unpack 57 1 130707465805541306,
   unpack 55 1 6580505627110794,
   unpack 52 1 4035160599653454,
   unpack 50 1 232457193699292,
   unpack 48 1 224336687152201,
   unpack 44 1 1671502082323,
   unpack 45 1 27725250805530,
   unpack 43 1 1821473647572,
   unpack 44 1 14265357719396,
   unpack 43 1 1922012564202,
   unpack 42 1 4091640532572,
   unpack 42 1 1080571267740,
   unpack 41 1 2177395881199,
   unpack 41 1 176145764937,
   unpack 41 1 1721073725457,
   unpack 39 1 39808574023,
   unpack 41 1 1780905675829,
   unpack 83 1 1767269692518868049878894,
   unpack 77 1 148882173864141617196715,
   unpack 72 1 34621825678228659986,
   unpack 69 1 485274870913650668943,
   unpack 66 1 18212387574949206836,
   unpack 62 1 4278648725046943045,
   unpack 60 1 148952198240255738,
   unpack 57 1 128989191890737692,
   unpack 55 1 8391450061908979,
   unpack 52 1 3708049261555539,
   unpack 50 1 168258888696892,
   unpack 46 1 54038547666344,
   unpack 47 1 34978123121833,
   unpack 43 1 8530040854661,
   unpack 41 1 527202438886,
   unpack 41 1 1882738286854,
   unpack 44 1 4066769821939,
   unpack 43 1 6808162160289,
   unpack 41 1 526851302237,
   unpack 40 1 1062895608490,
   unpack 41 1 7034937455,
   unpack 42 1 3329262146873,
   unpack 40 1 13166728502,
   unpack 38 1 2942708704,
   unpack 41 1 115159844514,
   unpack 84 1 3221800710118963607127036,
   unpack 79 1 483165587081426991164694,
   unpack 73 1 2271331935240773062512,
   unpack 70 1 970697331903613497980,
   unpack 66 1 4959448556936219890,
   unpack 63 1 8278371221354955269,
   unpack 60 1 138687846573503286,
   unpack 57 1 140105483011580926,
   unpack 54 1 2280817660204753,
   unpack 53 1 6936566377278907,
   unpack 50 1 166263966114005,
   unpack 48 1 274392096589103,
   unpack 45 1 66260844801,
   unpack 45 1 28358915852045,
   unpack 44 1 4345417080619,
   unpack 42 1 3897262199369,
   unpack 43 1 1785948158836,
   unpack 43 1 8381821120973,
   unpack 43 1 1887443159321,
   unpack 42 1 3508820509423,
   unpack 42 1 1028562752937,
   unpack 42 1 3561996985738,
   unpack 42 1 843504000204,
   unpack 41 1 1651812209913,
   unpack 42 1 823054161052,
   unpack 42 1 3960052841336,
   unpack 86 1 7793157304689519472047477,
   unpack 80 1 974212489955024094412922,
   unpack 75 1 9046999133051548770083,
   unpack 72 1 3547182261871107972007,
   unpack 68 1 65549761971924772068,
   unpack 64 1 17842413050924981065,
   unpack 61 1 489427750007951644,
   unpack 58 1 243752809748429217,
   unpack 55 1 3428007447056766,
   unpack 54 1 14151439412239533,
   unpack 52 1 1043409002503001,
   unpack 50 1 903453752955575,
   unpack 48 1 50427157121303,
   unpack 46 1 62917904022647,
   unpack 46 1 15497438938937,
   unpack 45 1 27509306648236,
   unpack 45 1 6346599943468,
   unpack 45 1 31757397927315,
   unpack 45 1 6640066577279,
   unpack 45 1 28798945616588,
   unpack 45 1 6795575116927,
   unpack 45 1 26699036581547,
   unpack 45 1 8028617957371,
   unpack 44 1 16906046358344,
   unpack 44 1 4243360601094,
   unpack 44 1 14173616708737,
   unpack 45 1 6662613372033,
   unpack 88 1 66390259872469880451450102,
   unpack 81 1 2058586358276862688145790,
   unpack 77 1 29697023350335466266329,
   unpack 73 1 8384348438074370384604,
   unpack 69 1 14382188284913183111,
   unpack 66 1 62588195576197903751,
   unpack 62 1 77180703155637390,
   unpack 59 1 560325519865181880,
   unpack 58 1 71717970247368688,
   unpack 56 1 54179266174318473,
   unpack 54 1 4484934614094097,
   unpack 52 1 3845125221570136,
   unpack 50 1 25595087503562,
   unpack 49 1 430716795562307,
   unpack 47 1 4586850844230,
   unpack 45 1 31341839396077,
   unpack 42 1 3640481514392,
   unpack 41 1 1891724315038,
   unpack 44 1 512862454091,
   unpack 43 1 7922520556921,
   unpack 45 1 8597659575078,
   unpack 45 1 29505245025021,
   unpack 41 1 472006943493,
   unpack 44 1 15581187985340,
   unpack 46 1 11724250513171,
   unpack 45 1 30638276274357,
   unpack 45 1 30138248569657,
   unpack 46 1 17073370642259,
   unpack 89 1 55079036067405168829841278,
   unpack 82 1 4786112154101889962069817,
   unpack 79 1 143668362846601650688686,
   unpack 75 1 29523591302258147302113,
   unpack 71 1 217935144934249305249,
   unpack 68 1 234995354769802552578,
   unpack 65 1 7656353947357711452,
   unpack 62 1 3952353575241209131,
   unpack 60 1 126329257876481795,
   unpack 58 1 272875496055705410,
   unpack 57 1 34850036154691493,
   unpack 55 1 32396231148926337,
   unpack 54 1 1522957365182176,
   unpack 53 1 8935451126990662,
   unpack 53 1 1152242373229347,
   unpack 53 1 7212132724058310,
   unpack 52 1 146747743759626,
   unpack 52 1 4082542530561727,
   unpack 52 1 605750277673105,
   unpack 52 1 3720293079886542,
   unpack 52 1 957371092463512,
   unpack 52 1 3433251205902054,
   unpack 52 1 1118468487885427,
   unpack 51 1 2220783012777353,
   unpack 51 1 76396051940376,
   unpack 51 1 2128822378992567,
   unpack 51 1 321646759435940,
   unpack 51 1 1949378747763264,
   unpack 51 1 161957783508819]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 29 63 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 29 63 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 29 63 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 29 63 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 29 63 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 29 63 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 29 63 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 29 63 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 29 63 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 29 63 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 29 63 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 29 63 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 29 63 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 29 63 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 29 63 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 29 63 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 29 63 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 29 63 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 29 63 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 29 63 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 29 63 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 29 63 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 29 63 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 29 63 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 29 63 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 29 63 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 29 63 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 29 63 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 29 63 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 29 63 d t 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 29 63 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29

end FermionOffset.Pt29s63

namespace FermionOffset.Pt29s64

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 131 1 2361129467683753853853498429727072845824

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 126 1 20212214886712924373051207715827826171,
   unpack 120 1 192051291180352899648073695567599669,
   unpack 115 1 31598086981236326351581088821246068,
   unpack 116 1 17571765512594838874034175746547335,
   unpack 109 1 534596840130425122935302681757583,
   unpack 103 1 893705371145336991156676754967,
   unpack 111 1 360194980831603952410152198765395,
   unpack 105 1 35771721736207893280386615227152,
   unpack 100 1 957501436494946523878078875741,
   unpack 98 1 242308172614580266811000875225,
   unpack 109 1 105852839970508639806558992066516,
   unpack 102 1 755428101287947610740347977323,
   unpack 98 1 46266689927225992534725138533,
   unpack 92 1 4750482062381112251272957966,
   unpack 89 1 70160561660514222594030596,
   unpack 106 1 18540394037928756973700187309146,
   unpack 97 1 151437785700414195525777816989,
   unpack 94 1 235002015371158120287215982,
   unpack 91 1 1922425158583605400102052374,
   unpack 84 1 3214285493139710785395454,
   unpack 83 1 7827156126843004464524063,
   unpack 104 1 3384258621946809725263857558197,
   unpack 95 1 1668910895108686822434373518,
   unpack 93 1 1344687964559858716367345368,
   unpack 86 1 65566393246192994338992457,
   unpack 84 1 1581703495563252525048425,
   unpack 80 1 254577878406433453510420,
   unpack 76 1 6449318660147522373312,
   unpack 100 1 192026739430667158447328401690,
   unpack 95 1 33453406150359207723202837593,
   unpack 90 1 222060451121267693993697295,
   unpack 86 1 65491277760863466788982777,
   unpack 80 1 938904689012259320728696,
   unpack 77 1 122307636676407536265383,
   unpack 75 1 29678617070266247612225,
   unpack 73 1 7662316399455466333551,
   unpack 98 1 10304403962441383702164388351,
   unpack 92 1 4479400353494127939551675296,
   unpack 88 1 10672217944154069963135825,
   unpack 82 1 3823519283001918003093029,
   unpack 79 1 147644650882186338353863,
   unpack 75 1 4626285641975675058188,
   unpack 72 1 824197000581817881656,
   unpack 68 1 235793551148524304913,
   unpack 68 1 40387490512924700421,
   unpack 95 1 2116294146694236171889965179,
   unpack 91 1 1879525473010500337051305296,
   unpack 85 1 5324673141616391918902603,
   unpack 81 1 1999768151877368436391348,
   unpack 76 1 69383165493246781639830,
   unpack 73 1 7991691281567209949618,
   unpack 69 1 583545338844757857461,
   unpack 69 1 460947871638096159358,
   unpack 63 1 1112319342903687343,
   unpack 64 1 16821514861729977429,
   unpack 93 1 497990147982624872559826576,
   unpack 88 1 302566374996698637566373681,
   unpack 83 1 1673669919866143978277069,
   unpack 75 1 37470406387129523112712,
   unpack 74 1 1727808390271267654438,
   unpack 71 1 11246793366047744604,
   unpack 70 1 275239712756540795529,
   unpack 59 1 41654920264644904,
   unpack 65 1 6047309504309150806,
   unpack 60 1 872466186611764335,
   unpack 61 1 376554755195774342,
   unpack 91 1 363473072485248657470305250,
   unpack 86 1 68180549113406433815333486,
   unpack 80 1 67607733530080051562299,
   unpack 76 1 73358972912371193582069,
   unpack 73 1 7105647863131174157951,
   unpack 70 1 899973155547355808046,
   unpack 65 1 318240814988234789,
   unpack 65 1 32458669654189632743,
   unpack 62 1 309956192396625439,
   unpack 61 1 2013282356893460526,
   unpack 58 1 39913061255892757,
   unpack 57 1 128688525765272162,
   unpack 88 1 48899329266461385125719278,
   unpack 84 1 16022722838364046376941582,
   unpack 79 1 85725862217626431927796,
   unpack 74 1 15624988162477975391393,
   unpack 68 1 18046399229195953739,
   unpack 62 1 228550463858242669,
   unpack 66 1 14792272386454315516,
   unpack 63 1 7758039493146290597,
   unpack 61 1 2741039686147844,
   unpack 59 1 511269588064678457,
   unpack 58 1 70590740373116957,
   unpack 55 1 27888529942230708,
   unpack 54 1 4480013557842865,
   unpack 86 1 18559255409483317464249759,
   unpack 82 1 4261730853463250578562021,
   unpack 78 1 41302732377868615814707,
   unpack 73 1 7348459075053472795650,
   unpack 67 1 137015640649673486497,
   unpack 65 1 34662091294885930457,
   unpack 64 1 2262942740445859269,
   unpack 62 1 3600109039920128645,
   unpack 60 1 221778339375272083,
   unpack 58 1 268831664360294995,
   unpack 56 1 15229827431346619,
   unpack 54 1 14296211697243295,
   unpack 51 1 97669318394425,
   unpack 50 1 1008980146672982,
   unpack 84 1 378060720358022297142345,
   unpack 81 1 2078447159383989147765020,
   unpack 77 1 31183498562545940505148,
   unpack 69 1 32040861052949312159,
   unpack 66 1 56426071294522019278,
   unpack 66 1 62874995413573438251,
   unpack 62 1 729101435342931049,
   unpack 60 1 1152601604828729414,
   unpack 59 1 86088128950393451,
   unpack 57 1 119849068279667150,
   unpack 55 1 5865663031122392,
   unpack 52 1 4037389012681127,
   unpack 51 1 41949347938319,
   unpack 47 1 34840892503949,
   unpack 49 1 85128956484108,
   unpack 84 1 1061958459262084798019491,
   unpack 80 1 1173652742550764814876284,
   unpack 75 1 7006056767095605185843,
   unpack 71 1 479414081013593070054,
   unpack 68 1 62932447679828653563,
   unpack 65 1 29552467953412145465,
   unpack 61 1 70745407910895573,
   unpack 60 1 1019863556630190151,
   unpack 58 1 56821608791740971,
   unpack 56 1 71267770863437113,
   unpack 53 1 760639356975024,
   unpack 53 1 6820646643315608,
   unpack 48 1 46862263027825,
   unpack 49 1 520856719138526,
   unpack 45 1 6450600749423,
   unpack 47 1 119612121497971,
   unpack 85 1 6313555597089233204266865,
   unpack 79 1 532423025887336599787415,
   unpack 74 1 3284442324495910945694,
   unpack 68 1 261013951859757927366,
   unpack 67 1 7035769929826715479,
   unpack 63 1 8836844629566421775,
   unpack 62 1 873998504604150035,
   unpack 59 1 454238670487713577,
   unpack 58 1 58535094259544097,
   unpack 55 1 32328824947475498,
   unpack 53 1 54658340384341,
   unpack 51 1 1750168306413459,
   unpack 50 1 255042831634269,
   unpack 47 1 111997585431981,
   unpack 47 1 17572592542985,
   unpack 42 1 3827002691223,
   unpack 44 1 3020690952519,
   unpack 84 1 4089828156731249584898633,
   unpack 78 1 250470314969589847623864,
   unpack 71 1 149474037898242062566,
   unpack 70 1 1142696236038067312494,
   unpack 66 1 9252181256346801105,
   unpack 64 1 15112602678394522525,
   unpack 60 1 28648279729305946,
   unpack 59 1 481160403558888914,
   unpack 57 1 26977855332959075,
   unpack 55 1 30490606959062893,
   unpack 52 1 256027349479928,
   unpack 50 1 1102525790772085,
   unpack 48 1 26340486801301,
   unpack 47 1 114950591099263,
   unpack 45 1 4751932391242,
   unpack 45 1 27323044856040,
   unpack 41 1 1831019939007,
   unpack 42 1 3504341063162,
   unpack 83 1 1351020241079979117572682,
   unpack 78 1 228041269580750262231168,
   unpack 72 1 1060588428264704404729,
   unpack 69 1 572245698094790362185,
   unpack 66 1 3946299905415976469,
   unpack 63 1 7603915426086151797,
   unpack 61 1 544610504088450821,
   unpack 58 1 263441063408815569,
   unpack 57 1 31587237290532102,
   unpack 54 1 15742243503352557,
   unpack 52 1 390182481005953,
   unpack 49 1 520534554051191,
   unpack 48 1 47215988971234,
   unpack 45 1 32578950524817,
   unpack 45 1 1976129902298,
   unpack 41 1 28926689187,
   unpack 41 1 377860272959,
   unpack 39 1 429953448146,
   unpack 41 1 294945915326,
   unpack 82 1 441074198248313040609618,
   unpack 78 1 228347275181725983201490,
   unpack 72 1 486427618739844626990,
   unpack 69 1 464155415992803176918,
   unpack 66 1 11955245799934612326,
   unpack 62 1 4534498964897836279,
   unpack 60 1 190068336938883813,
   unpack 58 1 264703403729993543,
   unpack 56 1 12154044509515247,
   unpack 54 1 15633781370637551,
   unpack 51 1 302185338247207,
   unpack 50 1 890383690771609,
   unpack 46 1 15303618155182,
   unpack 46 1 66542290084287,
   unpack 42 1 483166326530,
   unpack 43 1 8035852689348,
   unpack 41 1 1828398512760,
   unpack 41 1 2177101365707,
   unpack 40 1 889280309421,
   unpack 41 1 1992030652965,
   unpack 82 1 818753065927754091167237,
   unpack 77 1 126310687190624674276328,
   unpack 73 1 2184759433555666681364,
   unpack 69 1 465335314534829435618,
   unpack 65 1 324583581642348565,
   unpack 62 1 3801183508031668595,
   unpack 60 1 194548459924239210,
   unpack 58 1 225100428960421845,
   unpack 56 1 16199871294464129,
   unpack 53 1 8835362274995539,
   unpack 51 1 182241641300139,
   unpack 48 1 238948465839027,
   unpack 47 1 11995151300564,
   unpack 45 1 26786313180659,
   unpack 45 1 8222419635654,
   unpack 41 1 525771396872,
   unpack 42 1 870851832708,
   unpack 39 1 44249579201,
   unpack 41 1 74527974647,
   unpack 38 1 217072696747,
   unpack 41 1 356280172056,
   unpack 80 1 251049301499785767524141,
   unpack 76 1 62452126191444330309568,
   unpack 72 1 233237745078580899166,
   unpack 69 1 477010927507848809611,
   unpack 65 1 5663254595217773282,
   unpack 62 1 3734839216788034360,
   unpack 60 1 285093672015867370,
   unpack 57 1 136320654844733520,
   unpack 55 1 2761181355994329,
   unpack 53 1 7762548337774283,
   unpack 51 1 523634542315499,
   unpack 48 1 263538900194765,
   unpack 46 1 9003923226563,
   unpack 45 1 29637489384547,
   unpack 43 1 634348922691,
   unpack 43 1 6836295754700,
   unpack 41 1 1729735078342,
   unpack 40 1 1098940001937,
   unpack 33 1 8034947109,
   unpack 39 1 485174499015,
   unpack 37 1 10360118905,
   unpack 39 1 543160449213,
   unpack 79 1 92881603606450160368697,
   unpack 75 1 36203520963395271172886,
   unpack 72 1 666770914444169375989,
   unpack 69 1 442989277686287236377,
   unpack 65 1 7746635769004888420,
   unpack 61 1 2177145782715350610,
   unpack 59 1 46016619120211496,
   unpack 57 1 126019508403796354,
   unpack 55 1 7464195392297830,
   unpack 53 1 6924255574892690,
   unpack 50 1 178638234578906,
   unpack 47 1 137040940391573,
   unpack 46 1 16727261147422,
   unpack 44 1 15764877038457,
   unpack 44 1 3485566863743,
   unpack 40 1 938357586531,
   unpack 41 1 351472500694,
   unpack 41 1 1706757687505,
   unpack 41 1 426524838282,
   unpack 40 1 856931230923,
   unpack 41 1 526458771072,
   unpack 36 1 869979166,
   unpack 39 1 119668767033,
   unpack 80 1 39662477789497151241408,
   unpack 76 1 69546759484211876695436,
   unpack 72 1 286719131906432463899,
   unpack 68 1 287833626007053451096,
   unpack 64 1 157036891329893952,
   unpack 62 1 3480129495425556434,
   unpack 59 1 43148374120888983,
   unpack 57 1 115298306406016006,
   unpack 54 1 1319011263207081,
   unpack 52 1 3996706385268837,
   unpack 49 1 58723307775113,
   unpack 46 1 63409642898003,
   unpack 45 1 7475710193238,
   unpack 44 1 15850733333228,
   unpack 44 1 2782382487466,
   unpack 43 1 8247479446668,
   unpack 43 1 1807860343957,
   unpack 43 1 6817367332763,
   unpack 42 1 128424693606,
   unpack 42 1 3781876623965,
   unpack 42 1 1009431885004,
   unpack 42 1 3486161112157,
   unpack 41 1 283276308028,
   unpack 41 1 1911825178649,
   unpack 83 1 2096424634999930595179818,
   unpack 77 1 142769287032734754979149,
   unpack 73 1 1861168899582213406690,
   unpack 69 1 485349055117609313517,
   unpack 65 1 4183481105186961194,
   unpack 62 1 4375818469053517087,
   unpack 60 1 271825920085838989,
   unpack 57 1 108982321555876207,
   unpack 54 1 2240750300219972,
   unpack 52 1 3787670036178556,
   unpack 49 1 85858186512327,
   unpack 46 1 59940428064991,
   unpack 46 1 17272200072856,
   unpack 42 1 4076443606585,
   unpack 43 1 783067421564,
   unpack 43 1 8192170667732,
   unpack 43 1 1879598160535,
   unpack 42 1 3850958652082,
   unpack 42 1 460006311705,
   unpack 41 1 2084079413137,
   unpack 42 1 1067960297059,
   unpack 41 1 1950995177661,
   unpack 42 1 1084972013230,
   unpack 41 1 1719914056334,
   unpack 42 1 962142670520,
   unpack 84 1 4353831067131467615929061,
   unpack 79 1 453780499824468721389301,
   unpack 73 1 283551851472191149937,
   unpack 70 1 890073645446150928237,
   unpack 66 1 9852079966813187494,
   unpack 63 1 7644326871765779798,
   unpack 60 1 89411037419011596,
   unpack 57 1 108445537457151966,
   unpack 54 1 3264251899425070,
   unpack 52 1 3863292346953438,
   unpack 50 1 170286814718516,
   unpack 48 1 222730476829956,
   unpack 45 1 6858146182566,
   unpack 45 1 31453543300207,
   unpack 43 1 1964081584032,
   unpack 40 1 840767915901,
   unpack 43 1 1877309976822,
   unpack 43 1 6915073111339,
   unpack 42 1 710863880562,
   unpack 42 1 3577453313158,
   unpack 41 1 363640373078,
   unpack 41 1 1845157084494,
   unpack 41 1 191970285862,
   unpack 41 1 1663308917541,
   unpack 40 1 234295392226,
   unpack 42 1 3718610577592,
   unpack 86 1 16066927879737139542982794,
   unpack 80 1 965175360895551162135917,
   unpack 75 1 7673694110031559523568,
   unpack 71 1 1913696819465115644491,
   unpack 67 1 28283868578266608005,
   unpack 64 1 14863040214526395815,
   unpack 60 1 46574494922707483,
   unpack 58 1 227714207748436227,
   unpack 55 1 7188186997619177,
   unpack 53 1 7770646500226701,
   unpack 51 1 334651856233309,
   unpack 50 1 964925018026674,
   unpack 46 1 2329471287537,
   unpack 47 1 109591638285290,
   unpack 44 1 580576717563,
   unpack 41 1 1876546043569,
   unpack 44 1 3783166675157,
   unpack 44 1 14130092392574,
   unpack 44 1 3327053806240,
   unpack 43 1 8218794586046,
   unpack 43 1 205845748174,
   unpack 43 1 7827300188889,
   unpack 43 1 366313032350,
   unpack 42 1 4285640295604,
   unpack 41 1 94016635617,
   unpack 41 1 1960748270330,
   unpack 43 1 738621120644,
   unpack 87 1 12079163992685289723284792,
   unpack 81 1 2059878187425856418235036,
   unpack 76 1 2636871320276552285663,
   unpack 73 1 7118562547882472367058,
   unpack 68 1 464809555524612717,
   unpack 65 1 34528681341705749500,
   unpack 62 1 761016127941315952,
   unpack 60 1 866930566860617799,
   unpack 57 1 30807342083722231,
   unpack 55 1 30232642925907998,
   unpack 53 1 927698801814655,
   unpack 52 1 3912869053262173,
   unpack 51 1 557054500867760,
   unpack 49 1 470376390037851,
   unpack 47 1 20548799700700,
   unpack 39 1 37844610677,
   unpack 44 1 17072591670830,
   unpack 40 1 21126301085,
   unpack 43 1 1198732693635,
   unpack 44 1 15114379775282,
   unpack 42 1 278465455141,
   unpack 38 1 68571107968,
   unpack 37 1 112711358863,
   unpack 43 1 8633557838031,
   unpack 46 1 17213185774712,
   unpack 46 1 54000472434469,
   unpack 45 1 30770124515995,
   unpack 46 1 836786426905,
   unpack 89 1 121520780503018179704768260,
   unpack 82 1 4299045678729090335305748,
   unpack 78 1 43835824911484316390292,
   unpack 74 1 16976552385250670264441,
   unpack 71 1 437254678042812548871,
   unpack 67 1 133405010476904702571,
   unpack 65 1 8042891429050760294,
   unpack 62 1 3584201838455542397,
   unpack 60 1 244757702720935504,
   unpack 58 1 226979032955371352,
   unpack 56 1 5488672420238405,
   unpack 55 1 31203137825473237,
   unpack 54 1 1359477725364454,
   unpack 54 1 13527426173319605,
   unpack 53 1 1458490548110365,
   unpack 52 1 4483680768515786,
   unpack 52 1 532389425492725,
   unpack 52 1 3605924514649007,
   unpack 51 1 12765738950712,
   unpack 51 1 2108604313706683,
   unpack 51 1 231158159271154,
   unpack 51 1 1950150402406497,
   unpack 51 1 357088728578779,
   unpack 51 1 1812796846768510,
   unpack 51 1 506388034012273,
   unpack 51 1 1738056549260561,
   unpack 50 1 64459541411879,
   unpack 50 1 882581499176791,
   unpack 47 1 910893682555]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 29 64 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 29 64 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 29 64 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 29 64 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 29 64 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 29 64 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 29 64 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 29 64 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 29 64 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 29 64 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 29 64 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 29 64 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 29 64 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 29 64 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 29 64 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 29 64 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 29 64 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 29 64 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 29 64 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 29 64 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 29 64 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 29 64 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 29 64 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 29 64 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 29 64 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 29 64 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 29 64 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 29 64 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 29 64 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 29 64 d t 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 29 64 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29

end FermionOffset.Pt29s64

namespace FermionOffset.Pt29s65

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 134 1 20889035741470030830827987437816582766592

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 129 1 119331781386711504267411543019367646105,
   unpack 123 1 299197360622485269425307309388111260,
   unpack 118 1 266572758243110051523806342573523712,
   unpack 119 1 110464819314480033819522055472083236,
   unpack 112 1 4857598425276947971233740682292351,
   unpack 107 1 32751042441921534596205242103134,
   unpack 114 1 534553432298304695178904635903609,
   unpack 109 1 500765872068838956793860994248832,
   unpack 103 1 8488062713111387579334082354140,
   unpack 101 1 2039271985777083776554456554277,
   unpack 112 1 269819736231567150628236954568134,
   unpack 105 1 430599151520054530116375956874,
   unpack 101 1 171197593551301597183286220822,
   unpack 95 1 38353898933604551987510210749,
   unpack 92 1 34927179367766000472818251,
   unpack 109 1 105068694762425815089551320750618,
   unpack 100 1 1067511946863780649525560636694,
   unpack 98 1 52725966786898876017357563446,
   unpack 94 1 15617849895043941174674366433,
   unpack 88 1 50956103684700683655741322,
   unpack 86 1 63027106442467625848002199,
   unpack 107 1 21304261223029579057918298572249,
   unpack 98 1 65889020188527403575421015813,
   unpack 96 1 7542238415769174829254797136,
   unpack 89 1 557784621231150210865268572,
   unpack 87 1 789620479424281236832423,
   unpack 83 1 2082854798814987834623118,
   unpack 79 1 53969629897407807928667,
   unpack 103 1 1098339948152660408268042059584,
   unpack 98 1 303970143978314538657107845944,
   unpack 93 1 1340200760449344367243655892,
   unpack 89 1 529440927662011478734243695,
   unpack 80 1 948250999772281056908225,
   unpack 80 1 1109517003548786500800398,
   unpack 78 1 276556276958031969016881,
   unpack 76 1 72475342307716411602863,
   unpack 102 1 1120583104028956689537244896859,
   unpack 95 1 35012416190814952902500942990,
   unpack 92 1 1194189402340843936500409106,
   unpack 86 1 58369859715079573522669252,
   unpack 82 1 909591900586925675948430,
   unpack 78 1 6627713268726835310518,
   unpack 76 1 18693871952279824724211,
   unpack 70 1 124664048458652204233,
   unpack 72 1 934896736879571515249,
   unpack 99 1 137715463896580829692156779589,
   unpack 94 1 16001862137062273333894338998,
   unpack 88 1 32294464712201920347087019,
   unpack 84 1 18937877493206507816908161,
   unpack 79 1 589917843907705033344287,
   unpack 76 1 69904621624580172701625,
   unpack 73 1 7759173682904194790842,
   unpack 72 1 4086753063260966465948,
   unpack 68 1 71439035445289376038,
   unpack 68 1 221895813643810881128,
   unpack 97 1 35616113958703737629922340393,
   unpack 92 1 3889115866567152159172925677,
   unpack 86 1 8083085973943859516777087,
   unpack 80 1 1133285988938595087207907,
   unpack 78 1 49225842661765388005116,
   unpack 75 1 5715880600789752525831,
   unpack 73 1 1675692641416567116394,
   unpack 62 1 4565824797154781237,
   unpack 68 1 21901262575946942590,
   unpack 63 1 8556188154071663636,
   unpack 64 1 2696792614153015706,
   unpack 94 1 2450205919038627926651035089,
   unpack 89 1 571020223976463917167566444,
   unpack 84 1 4451702573898825689725237,
   unpack 79 1 583388199849268068595881,
   unpack 76 1 60387685274894564178171,
   unpack 73 1 7709396779853696334566,
   unpack 69 1 39023583017507565121,
   unpack 68 1 275140034642087546211,
   unpack 66 1 16423850704546954543,
   unpack 64 1 16818350974986843535,
   unpack 61 1 288691847351235146,
   unpack 60 1 1040787718931981994,
   unpack 91 1 241300004945945788954551668,
   unpack 87 1 137867841853727612769324711,
   unpack 82 1 666877860366774043224150,
   unpack 73 1 2075548531326449098617,
   unpack 71 1 562304801935030314328,
   unpack 70 1 1065405128254680617006,
   unpack 69 1 117770448261202988790,
   unpack 66 1 69160465553178425286,
   unpack 65 1 6547635198462337878,
   unpack 62 1 4338026099524079394,
   unpack 61 1 479050382463567610,
   unpack 57 1 132327727230436380,
   unpack 57 1 28205176422267180,
   unpack 89 1 23273994370643804912698734,
   unpack 86 1 60892913501700525539388766,
   unpack 81 1 288281221769049254933964,
   unpack 73 1 8274830866017655714552,
   unpack 71 1 516736687443353401091,
   unpack 69 1 475202446153799672437,
   unpack 67 1 20262628510580311630,
   unpack 65 1 33200900527745478211,
   unpack 63 1 1901184881753148742,
   unpack 62 1 3521143160903386675,
   unpack 59 1 140381284374538086,
   unpack 57 1 131814387076629108,
   unpack 54 1 916823317601409,
   unpack 54 1 14995747287290310,
   unpack 87 1 35159657101896299181581327,
   unpack 83 1 9110534105857403957684805,
   unpack 79 1 33201882945058544451023,
   unpack 74 1 14768902005245588794379,
   unpack 68 1 17898576980910481284,
   unpack 69 1 444368098706840529131,
   unpack 66 1 16227488008406106480,
   unpack 64 1 13994147085186937026,
   unpack 62 1 719542544376989868,
   unpack 60 1 979189560047392136,
   unpack 58 1 56323225231329054,
   unpack 56 1 56545572687274011,
   unpack 54 1 1501294040974461,
   unpack 51 1 2186235292523718,
   unpack 52 1 949137862373063,
   unpack 79 1 119874639512521229466407,
   unpack 77 1 123540643972226280887760,
   unpack 75 1 6247164567801050567728,
   unpack 73 1 7605260241179575050805,
   unpack 70 1 40799332724189156206,
   unpack 68 1 232698529316089548388,
   unpack 65 1 6405855652799984033,
   unpack 63 1 7218325771227603672,
   unpack 61 1 295765516969740293,
   unpack 59 1 522197955485494914,
   unpack 57 1 24462625208881149,
   unpack 55 1 28935501625213651,
   unpack 53 1 1285102842839292,
   unpack 51 1 1921709393410520,
   unpack 50 1 151113251577135,
   unpack 49 1 492521263586316,
   unpack 87 1 15656593570696969761027230,
   unpack 80 1 1093570089189650143402954,
   unpack 77 1 29037136397205741168205,
   unpack 73 1 8060894698101575084299,
   unpack 70 1 53874633526363031205,
   unpack 67 1 113839107995571684454,
   unpack 64 1 474564129894296833,
   unpack 62 1 3914437062999049176,
   unpack 61 1 517577506787268807,
   unpack 58 1 276325085866861952,
   unpack 56 1 5888600735364866,
   unpack 54 1 16595000013363138,
   unpack 52 1 548858230982217,
   unpack 50 1 911007059889499,
   unpack 49 1 33981300775574,
   unpack 44 1 17195818463349,
   unpack 39 1 461786101755,
   unpack 86 1 14321730692435269897836355,
   unpack 81 1 2115695717241876615584629,
   unpack 76 1 6162490126187261273831,
   unpack 73 1 8350768198900397539269,
   unpack 70 1 276996922143226742685,
   unpack 67 1 114298914819554940545,
   unpack 64 1 4229723876868659892,
   unpack 62 1 3861868601138974764,
   unpack 60 1 192570359035077302,
   unpack 58 1 239698163888331506,
   unpack 56 1 17390491179780184,
   unpack 54 1 14305702007056136,
   unpack 51 1 464039623086582,
   unpack 50 1 924318340819171,
   unpack 48 1 67656043602736,
   unpack 47 1 131640868874653,
   unpack 46 1 63045286654963,
   unpack 43 1 7503606696147,
   unpack 86 1 15990562912892109338253855,
   unpack 81 1 1936455816078690202563973,
   unpack 76 1 18340785508044644018674,
   unpack 72 1 4155382797266165518387,
   unpack 69 1 15712250777942335968,
   unpack 66 1 62926549521779049613,
   unpack 64 1 3697908572666756952,
   unpack 61 1 2165538586866112517,
   unpack 60 1 257951092104868361,
   unpack 57 1 127100797046211793,
   unpack 55 1 1059943079532266,
   unpack 52 1 4211397146963327,
   unpack 51 1 303255848942816,
   unpack 46 1 60888934684509,
   unpack 48 1 38368717099752,
   unpack 44 1 2279731351060,
   unpack 44 1 133397376477,
   unpack 44 1 4021591185910,
   unpack 44 1 1433958418458,
   unpack 85 1 2857198865120264591034417,
   unpack 80 1 1194466365137216161415515,
   unpack 75 1 2784150377292127521608,
   unpack 72 1 3820169853523167774427,
   unpack 69 1 113308511079598108277,
   unpack 66 1 59202891503357052404,
   unpack 63 1 1019139105679695867,
   unpack 61 1 2067054006350093791,
   unpack 59 1 92617692623638680,
   unpack 57 1 127447408274291434,
   unpack 54 1 1509928607766283,
   unpack 53 1 7221875302454443,
   unpack 49 1 39277434388758,
   unpack 48 1 273455826974873,
   unpack 46 1 14473057718318,
   unpack 47 1 107414127285630,
   unpack 45 1 31209290156998,
   unpack 45 1 30351286867628,
   unpack 41 1 88409659533,
   unpack 44 1 16212152025478,
   unpack 85 1 5925452701908250403231405,
   unpack 80 1 1037105918541963955203377,
   unpack 76 1 13073896081752590100558,
   unpack 72 1 3856469479834286498202,
   unpack 68 1 9560190361131393996,
   unpack 65 1 31083030584414780371,
   unpack 63 1 1588347194899470068,
   unpack 61 1 1843042759503492536,
   unpack 59 1 122067299354244483,
   unpack 57 1 108130261718213085,
   unpack 54 1 1390830039839001,
   unpack 52 1 3884691602565863,
   unpack 50 1 250005328525980,
   unpack 45 1 29174524419798,
   unpack 47 1 1746839740230,
   unpack 45 1 530157735406,
   unpack 45 1 2149464056948,
   unpack 41 1 256620957811,
   unpack 44 1 174018664386,
   unpack 42 1 3618065000777,
   unpack 44 1 2485301310648,
   unpack 83 1 1543674602514148420212942,
   unpack 79 1 583835905945777078268996,
   unpack 76 1 15165717275297561744455,
   unpack 72 1 3935728790636044509433,
   unpack 68 1 46935763054712096641,
   unpack 65 1 28290185695893111657,
   unpack 63 1 2113315555111031484,
   unpack 61 1 1757953095110127216,
   unpack 58 1 22644002897527820,
   unpack 56 1 63252064453375462,
   unpack 54 1 2382269815378640,
   unpack 51 1 2149879740463807,
   unpack 49 1 126668748993025,
   unpack 48 1 227843621840793,
   unpack 44 1 16015558454405,
   unpack 46 1 68171955339942,
   unpack 45 1 30757220248771,
   unpack 44 1 16812412309932,
   unpack 43 1 6789068696272,
   unpack 43 1 7505917184051,
   unpack 38 1 240447639162,
   unpack 43 1 7593612555933,
   unpack 83 1 2290700838430566204957929,
   unpack 79 1 519266999634400324216413,
   unpack 75 1 518311621185819706811,
   unpack 72 1 3644641318140746018243,
   unpack 68 1 68120321375967949028,
   unpack 65 1 28528049924207952746,
   unpack 62 1 14792329440543340,
   unpack 60 1 1005074349160322526,
   unpack 58 1 49962171723475104,
   unpack 56 1 58308179935193757,
   unpack 53 1 943697498177770,
   unpack 51 1 1963201544140722,
   unpack 48 1 62302089413066,
   unpack 44 1 14116129054540,
   unpack 47 1 27529640799524,
   unpack 44 1 14447914667820,
   unpack 45 1 3774267743316,
   unpack 44 1 15061062424765,
   unpack 44 1 3446986645169,
   unpack 41 1 1767745422377,
   unpack 43 1 574032120465,
   unpack 40 1 1016804438511,
   unpack 42 1 621918756004,
   unpack 84 1 1893954711394245308421763,
   unpack 80 1 927331585662332572740496,
   unpack 75 1 2406086296363089189621,
   unpack 72 1 3596345396250081497606,
   unpack 68 1 66002481148180908072,
   unpack 65 1 30485661923520979431,
   unpack 62 1 503112250903972082,
   unpack 60 1 881240047658643837,
   unpack 57 1 13233365407165261,
   unpack 55 1 33560883989209967,
   unpack 51 1 189867280185919,
   unpack 51 1 1792946715740996,
   unpack 39 1 112752946308,
   unpack 46 1 61997045202528,
   unpack 47 1 10692003180733,
   unpack 47 1 106359893201147,
   unpack 46 1 7563617828102,
   unpack 46 1 54626170707112,
   unpack 45 1 2769178095363,
   unpack 45 1 28489965459793,
   unpack 44 1 939833786026,
   unpack 44 1 14397820748806,
   unpack 43 1 1072891476170,
   unpack 40 1 926802165545,
   unpack 86 1 13319482686457377095454232,
   unpack 80 1 1137623654741740066962324,
   unpack 76 1 18873962090882044746667,
   unpack 72 1 3890854776277449372948,
   unpack 69 1 146084669781013444243,
   unpack 65 1 32647760435157442489,
   unpack 62 1 259450681633211655,
   unpack 59 1 504394173080320164,
   unpack 57 1 34210832664261939,
   unpack 54 1 16813073468432666,
   unpack 53 1 2206549622130686,
   unpack 48 1 270807167670847,
   unpack 49 1 135684378330877,
   unpack 43 1 701120074841,
   unpack 46 1 7159892940283,
   unpack 45 1 34161291912194,
   unpack 46 1 11983631920119,
   unpack 45 1 27532780118462,
   unpack 45 1 5808314522368,
   unpack 44 1 16528993389817,
   unpack 45 1 8066777523260,
   unpack 44 1 13716078672721,
   unpack 45 1 8457624792406,
   unpack 44 1 14808660277831,
   unpack 44 1 2336681842562,
   unpack 87 1 33052182675337876862545206,
   unpack 81 1 2127629866344816219923207,
   unpack 76 1 8696428987495105111709,
   unpack 73 1 7142743887418865741796,
   unpack 69 1 69219164820715964461,
   unpack 66 1 56363578424451526729,
   unpack 63 1 2001921300717421553,
   unpack 60 1 888826586629990283,
   unpack 56 1 4598668799989110,
   unpack 55 1 29764317399875157,
   unpack 53 1 1170123916562845,
   unpack 51 1 2011892695111927,
   unpack 49 1 123681451578813,
   unpack 48 1 233115838974396,
   unpack 42 1 748492895220,
   unpack 46 1 69901221689455,
   unpack 46 1 11090403092847,
   unpack 46 1 68557583762837,
   unpack 46 1 15216223352419,
   unpack 46 1 58630332584577,
   unpack 46 1 16873825659665,
   unpack 45 1 33915562836954,
   unpack 45 1 1599809787921,
   unpack 45 1 31977975206606,
   unpack 45 1 2631053702428,
   unpack 45 1 35079730540434,
   unpack 89 1 131032116342673979756976034,
   unpack 82 1 4408861152615545374758429,
   unpack 77 1 2543853892033704543811,
   unpack 74 1 14699984818735239608810,
   unpack 70 1 292849165671436193521,
   unpack 67 1 112367564900648369727,
   unpack 63 1 1649534185421264243,
   unpack 61 1 1759978865930588066,
   unpack 58 1 37543567808342597,
   unpack 56 1 65416423474951238,
   unpack 53 1 684575966265757,
   unpack 53 1 8106143152713673,
   unpack 51 1 515958720727335,
   unpack 49 1 475651970489853,
   unpack 47 1 13590758975021,
   unpack 45 1 30598390221139,
   unpack 47 1 11519813905928,
   unpack 45 1 33045487444101,
   unpack 47 1 23610011631752,
   unpack 46 1 66242920171793,
   unpack 46 1 2713480574243,
   unpack 46 1 55626899787896,
   unpack 46 1 9915075646333,
   unpack 45 1 27053286651341,
   unpack 44 1 1327547619052,
   unpack 45 1 32166670009580,
   unpack 46 1 5865216099183,
   unpack 90 1 111956856830413757110161252,
   unpack 84 1 14784082092298605644926164,
   unpack 79 1 72163428275551004767163,
   unpack 75 1 34517998102115073722228,
   unpack 71 1 101683778912706790968,
   unpack 68 1 267954720652799520764,
   unpack 65 1 5406375777402804647,
   unpack 62 1 4344144711264417430,
   unpack 60 1 1589089354895626,
   unpack 58 1 230698110812830989,
   unpack 57 1 25655149648993387,
   unpack 55 1 29246161067370341,
   unpack 54 1 2911225250507392,
   unpack 52 1 4143163554042978,
   unpack 50 1 200425831718839,
   unpack 48 1 255414201860529,
   unpack 46 1 68796809303828,
   unpack 45 1 4487463315519,
   unpack 44 1 2957809763415,
   unpack 48 1 227710208893905,
   unpack 47 1 16952091065366,
   unpack 44 1 17308154366094,
   unpack 45 1 34814940779,
   unpack 47 1 139903598583845,
   unpack 49 1 121391714999105,
   unpack 48 1 219405048905680,
   unpack 49 1 452032569707272,
   unpack 50 1 69838809674742,
   unpack 92 1 1017526726276993481098355330,
   unpack 85 1 32132221297103835253035694,
   unpack 81 1 526581835473622897182068,
   unpack 77 1 125695975984996366573263,
   unpack 74 1 3588260570504419595739,
   unpack 70 1 1129176304907253032226,
   unpack 68 1 57088082362628556877,
   unpack 65 1 31415321508627204316,
   unpack 63 1 1251207262787716264,
   unpack 61 1 1974845778712798757,
   unpack 60 1 281306768678164683,
   unpack 58 1 272236968068925211,
   unpack 57 1 3241305271305997,
   unpack 57 1 115105454134182432,
   unpack 56 1 8137278763909265,
   unpack 55 1 34850817404786504,
   unpack 55 1 6267690527492757,
   unpack 55 1 27256866306928112,
   unpack 54 1 1198612538759891,
   unpack 54 1 15868284479828884,
   unpack 54 1 2822356011679560,
   unpack 54 1 14754639238671721,
   unpack 54 1 3514179062062611,
   unpack 54 1 14032219187157721,
   unpack 53 1 565550025038174,
   unpack 53 1 7389102149563007,
   unpack 53 1 2015273595162286,
   unpack 53 1 7103531437067383,
   unpack 52 1 596709881093137]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 29 65 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 29 65 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 29 65 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 29 65 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 29 65 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 29 65 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 29 65 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 29 65 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 29 65 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 29 65 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 29 65 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 29 65 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 29 65 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 29 65 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 29 65 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 29 65 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 29 65 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 29 65 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 29 65 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 29 65 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 29 65 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 29 65 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 29 65 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 29 65 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 29 65 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 29 65 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 29 65 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 29 65 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 29 65 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 29 65 d t 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 29 65 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29

end FermionOffset.Pt29s65

namespace FermionOffset.Pt29s66

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 131 1 2361129467683753853853498429727072845824

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 126 1 19254404911382872816683245604778128749,
   unpack 120 1 304262776895180937933148064850350467,
   unpack 115 1 31525950673237526433392249111356928,
   unpack 116 1 13925727464157577095022002599666991,
   unpack 109 1 493785742235871207863509132672803,
   unpack 104 1 2560092752115866869644987724299,
   unpack 111 1 74623905249039694379580147083566,
   unpack 106 1 64502477648852628724839681264582,
   unpack 100 1 1049575285377591872128587017361,
   unpack 98 1 238482260454329721795271164658,
   unpack 109 1 61610992976444576558392847659714,
   unpack 102 1 96144375856516478778152482583,
   unpack 98 1 54082043169492277821772617991,
   unpack 91 1 2372290281522131693420849858,
   unpack 89 1 36951998917943605627928422,
   unpack 105 1 5366965235759332168338526253836,
   unpack 97 1 134301587813441695277741215727,
   unpack 95 1 9042384633553209149797723911,
   unpack 90 1 1148391429288150176300906855,
   unpack 86 1 18487021032476043780219535,
   unpack 82 1 4296554321625886444743921,
   unpack 103 1 349726119841861691187231673308,
   unpack 94 1 15832421197350390163459705697,
   unpack 93 1 2364272994901898927917578357,
   unpack 86 1 66408769988309846946069411,
   unpack 84 1 1174257794284619307371388,
   unpack 78 1 1339865370742097910359,
   unpack 75 1 5201003141725626889380,
   unpack 99 1 39135004545995314852471079658,
   unpack 95 1 32433950752778392058771014410,
   unpack 90 1 209721165215012964574226612,
   unpack 85 1 36898397769456479742985567,
   unpack 80 1 90322654474724536031309,
   unpack 76 1 66018169343650444326626,
   unpack 75 1 29113120269838385698028,
   unpack 73 1 7962544118932676687183,
   unpack 98 1 66778784725919995708761929668,
   unpack 92 1 4111463883994168949725076047,
   unpack 88 1 43840438265102176690580800,
   unpack 83 1 7750845630314822930146115,
   unpack 79 1 134112196226777014194052,
   unpack 75 1 8789372854716117272473,
   unpack 72 1 1012621218029124463338,
   unpack 68 1 268279653743769462075,
   unpack 68 1 17186234681649621653,
   unpack 95 1 703722637481221091535729202,
   unpack 90 1 1235042265453144833713586684,
   unpack 85 1 8320322903672438255006763,
   unpack 81 1 2174842443065165648522119,
   unpack 76 1 64248117211618438730215,
   unpack 73 1 8016037625439473925707,
   unpack 70 1 898922010589597848266,
   unpack 69 1 479403588677228085041,
   unpack 64 1 4507307907543794297,
   unpack 64 1 16193392893565587353,
   unpack 94 1 275744500115725274733736545,
   unpack 88 1 240745626862088335980627947,
   unpack 83 1 1137511657531511137177410,
   unpack 77 1 23939267914074205949913,
   unpack 75 1 4805229770377141223182,
   unpack 72 1 858540091551118435878,
   unpack 70 1 264213703678461383117,
   unpack 63 1 1708028325393265371,
   unpack 65 1 6048823199799638198,
   unpack 57 1 130487663647517179,
   unpack 61 1 472060738380863060,
   unpack 92 1 1024985459349263083503813218,
   unpack 86 1 75071742874217935842074684,
   unpack 78 1 231672737591620849453588,
   unpack 77 1 128611047384602221588991,
   unpack 73 1 8211552763524301731189,
   unpack 70 1 1038507003113593887438,
   unpack 65 1 28009540348778897343,
   unpack 65 1 34003844734297865587,
   unpack 61 1 63616592710899743,
   unpack 61 1 1921370692915668499,
   unpack 57 1 20555190977939905,
   unpack 57 1 123614830702965763,
   unpack 89 1 107715535571325419212694058,
   unpack 85 1 29054190949536051200623657,
   unpack 78 1 42679566103213920540727,
   unpack 70 1 896021731447230331495,
   unpack 71 1 550642470589784885003,
   unpack 67 1 16450137432370093857,
   unpack 66 1 13361247829317743950,
   unpack 61 1 1939120839000665041,
   unpack 61 1 49826646966287661,
   unpack 58 1 241067161238962851,
   unpack 57 1 6547431296504489,
   unpack 53 1 8068161383435514,
   unpack 53 1 3253615393152,
   unpack 87 1 22150875068645992397651768,
   unpack 82 1 4347083281896027669367594,
   unpack 77 1 37078827339278801046277,
   unpack 72 1 4457684535693864455345,
   unpack 67 1 125059541910886841067,
   unpack 66 1 63084108806661106746,
   unpack 63 1 2223024565682151365,
   unpack 61 1 2275341988517283190,
   unpack 59 1 104211510636772320,
   unpack 58 1 232905163249260132,
   unpack 55 1 6779258704204392,
   unpack 54 1 13674069865270280,
   unpack 51 1 471940717810026,
   unpack 50 1 1043234846879308,
   unpack 85 1 8828077774461030361005127,
   unpack 81 1 1841591023296999239777858,
   unpack 76 1 18148086859634892424427,
   unpack 70 1 1003152880810560991194,
   unpack 67 1 9324615727541726429,
   unpack 65 1 27747867416428582211,
   unpack 62 1 517077760104382970,
   unpack 59 1 529043855718322135,
   unpack 58 1 4109557488974631,
   unpack 56 1 65525713675367351,
   unpack 54 1 512763299346270,
   unpack 52 1 3504077283010455,
   unpack 51 1 490338854756640,
   unpack 47 1 109935656418088,
   unpack 48 1 49315265298799,
   unpack 83 1 662232444594093370787083,
   unpack 79 1 592195188753781570767520,
   unpack 74 1 664410213775199441318,
   unpack 62 1 3586705865110309977,
   unpack 67 1 10344546619312617895,
   unpack 64 1 15619082972599536756,
   unpack 61 1 470631755871549860,
   unpack 59 1 559485471131844210,
   unpack 57 1 13692073917986372,
   unpack 56 1 58884032208482493,
   unpack 53 1 1090447524264998,
   unpack 52 1 3561032537001973,
   unpack 48 1 9495480461751,
   unpack 48 1 267417320382222,
   unpack 45 1 8438222768027,
   unpack 45 1 33033858187957,
   unpack 86 1 19199832270309658439769538,
   unpack 77 1 131535499333360738578236,
   unpack 74 1 3592924890308697390411,
   unpack 69 1 507020683943860997288,
   unpack 67 1 4501365165233628497,
   unpack 62 1 3733359243797019975,
   unpack 61 1 90509481666927011,
   unpack 58 1 227161237865686784,
   unpack 57 1 10568958462244014,
   unpack 55 1 28145676521853162,
   unpack 53 1 1442525341233324,
   unpack 50 1 1057781334482239,
   unpack 49 1 108004228495717,
   unpack 46 1 62686778690084,
   unpack 46 1 12919701557565,
   unpack 43 1 7169301490912,
   unpack 42 1 206273233963,
   unpack 84 1 4126490655681404673836068,
   unpack 77 1 136757917889219575872693,
   unpack 71 1 327203136475841202186,
   unpack 70 1 1105113025411194397979,
   unpack 66 1 16395620161747276375,
   unpack 63 1 9075444395204113319,
   unpack 60 1 238407946265567075,
   unpack 58 1 282230024450294841,
   unpack 56 1 5447656284731214,
   unpack 54 1 17596137835898465,
   unpack 52 1 626116720918651,
   unpack 50 1 913297304129447,
   unpack 47 1 6168182227947,
   unpack 46 1 63311615069601,
   unpack 43 1 330963492277,
   unpack 43 1 7309161432325,
   unpack 39 1 30413435418,
   unpack 41 1 1838978276715,
   unpack 83 1 1231418034202078474309158,
   unpack 77 1 142891103537480205866719,
   unpack 72 1 847593488383629931143,
   unpack 69 1 507173257058385413853,
   unpack 66 1 7654619987270503155,
   unpack 61 1 2290738270104331938,
   unpack 60 1 9902059547972281,
   unpack 58 1 216712141950680511,
   unpack 56 1 6847863359336516,
   unpack 54 1 13637728621743277,
   unpack 52 1 733320597020142,
   unpack 48 1 275820743515041,
   unpack 47 1 12783061838049,
   unpack 45 1 26440643812999,
   unpack 44 1 3199928602633,
   unpack 39 1 492009243479,
   unpack 41 1 81493029580,
   unpack 40 1 90192873885,
   unpack 41 1 319316019671,
   unpack 82 1 755095042395976313859071,
   unpack 77 1 130623175131198904134863,
   unpack 72 1 1034357932316720631989,
   unpack 68 1 276841379942406782632,
   unpack 65 1 652068820100515660,
   unpack 62 1 4100329100360928110,
   unpack 60 1 260606797874346989,
   unpack 58 1 230362028734890864,
   unpack 55 1 1742903728660017,
   unpack 54 1 14430619887698479,
   unpack 51 1 473104504622384,
   unpack 49 1 482653678517872,
   unpack 46 1 16726316107038,
   unpack 45 1 32745370870983,
   unpack 40 1 236883554303,
   unpack 42 1 4189898023260,
   unpack 37 1 128133762597,
   unpack 41 1 2029657399115,
   unpack 38 1 257479935718,
   unpack 41 1 1740235559184,
   unpack 81 1 550470544528379682628246,
   unpack 76 1 70273139046002226233962,
   unpack 72 1 799518739705560346988,
   unpack 68 1 265868342179950378462,
   unpack 65 1 7681139382683777606,
   unpack 61 1 2204140810645034869,
   unpack 59 1 6177772068224547,
   unpack 57 1 133628333731888164,
   unpack 55 1 3181693177825628,
   unpack 53 1 7753934267794737,
   unpack 51 1 414286772117148,
   unpack 48 1 235284058844566,
   unpack 46 1 3864080744179,
   unpack 43 1 8050375838988,
   unpack 43 1 125705380580,
   unpack 35 1 7602415168,
   unpack 41 1 152175678957,
   unpack 37 1 117498022694,
   unpack 41 1 447518950735,
   unpack 38 1 244487494465,
   unpack 40 1 97603742253,
   unpack 80 1 244467433341197474595692,
   unpack 76 1 60537650285927836359414,
   unpack 72 1 868267354612728224315,
   unpack 68 1 250225339315702058516,
   unpack 64 1 2193166453358419665,
   unpack 61 1 2076276872987080417,
   unpack 59 1 64112826657449844,
   unpack 57 1 117534932438000740,
   unpack 55 1 7092475726144429,
   unpack 53 1 7149787374259963,
   unpack 50 1 118200791253018,
   unpack 47 1 136847748535964,
   unpack 45 1 5092521919670,
   unpack 45 1 26508273022438,
   unpack 36 1 15285500905,
   unpack 42 1 4026924230053,
   unpack 38 1 61929343403,
   unpack 41 1 1658505844219,
   unpack 38 1 210625752383,
   unpack 40 1 859309896661,
   unpack 38 1 55282165214,
   unpack 39 1 482763520502,
   unpack 80 1 46717656035414938433610,
   unpack 76 1 69714845437731997324366,
   unpack 72 1 852433846856236762558,
   unpack 68 1 242449279329791332035,
   unpack 65 1 8445485296526170542,
   unpack 61 1 1983893623597276235,
   unpack 59 1 129747403635579755,
   unpack 57 1 112449099780358309,
   unpack 54 1 1080445234573170,
   unpack 52 1 3841447925502275,
   unpack 50 1 248636968926104,
   unpack 45 1 28668275128018,
   unpack 46 1 13404046737782,
   unpack 43 1 763292651067,
   unpack 44 1 3411574638243,
   unpack 40 1 1085923312039,
   unpack 42 1 799812882857,
   unpack 40 1 1079091751190,
   unpack 41 1 376213033710,
   unpack 39 1 473089656953,
   unpack 40 1 19761322709,
   unpack 38 1 216953451668,
   unpack 40 1 205351952623,
   unpack 83 1 1348433322971935433958261,
   unpack 77 1 128102807711549378138453,
   unpack 72 1 792852541561357501967,
   unpack 69 1 460351470090980188222,
   unpack 64 1 768370322624642610,
   unpack 61 1 2055045883005023594,
   unpack 59 1 64129866310178382,
   unpack 56 1 63970670652643865,
   unpack 54 1 3969316906871006,
   unpack 52 1 3961978616837961,
   unpack 41 1 297885782219,
   unpack 47 1 138153021933478,
   unpack 45 1 33409307418493,
   unpack 45 1 29408260866276,
   unpack 38 1 48928435173,
   unpack 43 1 8267423305155,
   unpack 42 1 847740056702,
   unpack 42 1 3871172310362,
   unpack 41 1 386565809773,
   unpack 41 1 1990577806735,
   unpack 41 1 494471898655,
   unpack 40 1 975616545230,
   unpack 40 1 180186169670,
   unpack 40 1 849261120941,
   unpack 84 1 3527902974620600614106867,
   unpack 77 1 144927953921007265170277,
   unpack 72 1 315931071675474541639,
   unpack 69 1 522933086619609775599,
   unpack 65 1 8400911355178460279,
   unpack 62 1 3804133624999064767,
   unpack 59 1 42659352070988306,
   unpack 56 1 64185647907790877,
   unpack 53 1 808705741401773,
   unpack 51 1 1900662522340131,
   unpack 50 1 211286263971226,
   unpack 46 1 8693409536183,
   unpack 45 1 7384321431806,
   unpack 43 1 7207397947801,
   unpack 43 1 1446194024238,
   unpack 42 1 3632072054310,
   unpack 42 1 422626862997,
   unpack 41 1 2065245787634,
   unpack 42 1 1097223959283,
   unpack 41 1 1764558571668,
   unpack 41 1 167374096132,
   unpack 40 1 935081117662,
   unpack 41 1 215059640865,
   unpack 40 1 951958148432,
   unpack 41 1 241576468445,
   unpack 83 1 1791380564268378615997510,
   unpack 78 1 242885274350970244367507,
   unpack 73 1 2321880739186442292771,
   unpack 69 1 551940033445719163506,
   unpack 65 1 1827509723141447065,
   unpack 62 1 4093812604801552166,
   unpack 59 1 94690546599090606,
   unpack 56 1 71240027412759700,
   unpack 54 1 2962139315642755,
   unpack 52 1 3654611732116142,
   unpack 49 1 7119630200419,
   unpack 47 1 130813954107646,
   unpack 46 1 3877547612801,
   unpack 44 1 3391955049855,
   unpack 44 1 4012616406798,
   unpack 42 1 3830440514894,
   unpack 42 1 530905961950,
   unpack 42 1 3951667005556,
   unpack 41 1 123863629435,
   unpack 41 1 2093396357263,
   unpack 41 1 255318998944,
   unpack 40 1 957833754378,
   unpack 40 1 207304678739,
   unpack 39 1 467900052915,
   unpack 40 1 273083578564,
   unpack 40 1 923873731206,
   unpack 85 1 6709050060987157281345097,
   unpack 79 1 491352955249983255116266,
   unpack 73 1 1907972591360740498494,
   unpack 70 1 887140771017292122096,
   unpack 66 1 13376991894572996757,
   unpack 62 1 4393792613021667640,
   unpack 60 1 268108623076577960,
   unpack 57 1 135375728219271444,
   unpack 55 1 6045678719728799,
   unpack 53 1 8104736388792271,
   unpack 50 1 53904024184281,
   unpack 50 1 879849242720641,
   unpack 47 1 12860727007323,
   unpack 45 1 34740869425149,
   unpack 42 1 6626600077,
   unpack 40 1 890344430471,
   unpack 36 1 52319994162,
   unpack 42 1 3637676359528,
   unpack 42 1 485356930834,
   unpack 41 1 1946502438029,
   unpack 42 1 1016933703827,
   unpack 39 1 531635770797,
   unpack 40 1 264897814868,
   unpack 39 1 72383996682,
   unpack 40 1 274342177578,
   unpack 40 1 876219853,
   unpack 42 1 3379051003327,
   unpack 86 1 8382122335832385069861991,
   unpack 80 1 1182990231522123071829701,
   unpack 74 1 166468053225435643160,
   unpack 71 1 1929752979512516078770,
   unpack 67 1 23754411522538576398,
   unpack 63 1 8888837170076504278,
   unpack 61 1 122238708185821392,
   unpack 59 1 478403072015645472,
   unpack 57 1 27827055345452122,
   unpack 55 1 31100019773825322,
   unpack 53 1 1101789073015284,
   unpack 52 1 3561562815038835,
   unpack 50 1 116969632461894,
   unpack 49 1 423916077512770,
   unpack 46 1 605513270546,
   unpack 44 1 15306349860069,
   unpack 37 1 133391079755,
   unpack 43 1 7126785520507,
   unpack 44 1 1666886494526,
   unpack 45 1 26459132049956,
   unpack 44 1 995593988320,
   unpack 43 1 8336280206473,
   unpack 43 1 70576015055,
   unpack 45 1 27313624743479,
   unpack 45 1 1673262401341,
   unpack 45 1 28272020484135,
   unpack 45 1 30035400055393,
   unpack 47 1 22323349667090,
   unpack 88 1 23451291967365132316546222,
   unpack 82 1 4151772950289179221979071,
   unpack 77 1 26305377011097506029416,
   unpack 73 1 7693344603432855243091,
   unpack 70 1 255772924566901948158,
   unpack 66 1 68535731269274720162,
   unpack 64 1 3166216415211280432,
   unpack 62 1 3540294894021288905,
   unpack 60 1 279924771160736341,
   unpack 58 1 219408470594089463,
   unpack 56 1 12745720840603209,
   unpack 55 1 27476778262801832,
   unpack 53 1 118772039422724,
   unpack 53 1 6893640997422276,
   unpack 52 1 815664412888287,
   unpack 51 1 2141362719594289,
   unpack 51 1 321998095173528,
   unpack 51 1 1785022407326541,
   unpack 50 1 18660095504212,
   unpack 50 1 1046104122159605,
   unpack 50 1 107468276200498,
   unpack 50 1 979850378869582,
   unpack 50 1 188571136019621,
   unpack 50 1 886869054533108,
   unpack 50 1 262839720656521,
   unpack 49 1 562754863211551,
   unpack 49 1 12230942316170,
   unpack 50 1 874791306813515,
   unpack 50 1 272933965331405]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 29 66 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 29 66 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 29 66 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 29 66 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 29 66 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 29 66 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 29 66 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 29 66 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 29 66 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 29 66 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 29 66 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 29 66 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 29 66 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 29 66 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 29 66 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 29 66 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 29 66 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 29 66 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 29 66 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 29 66 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 29 66 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 29 66 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 29 66 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 29 66 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 29 66 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 29 66 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 29 66 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 29 66 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 29 66 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 29 66 d t 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 29 66 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29

end FermionOffset.Pt29s66

namespace FermionOffset.Pt29s67

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 134 1 20889035741470030830827987437816582766592

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 129 1 104977522702011138502710999872171929521,
   unpack 123 1 1705474949792559956797351417888411076,
   unpack 118 1 273226865325817741967357823148458927,
   unpack 119 1 72658598560415114077327432209465023,
   unpack 112 1 4477751497513843535200842408104830,
   unpack 108 1 78914119054350888414399193253217,
   unpack 115 1 9490664134378746660325230647804039,
   unpack 109 1 548324985889152722144146861590921,
   unpack 103 1 8600271652863016859225634802471,
   unpack 101 1 2032467869971102228950570204642,
   unpack 113 1 2443706986877880946470010394863410,
   unpack 106 1 15009680255401558178473435847316,
   unpack 101 1 263027416301544204418462731103,
   unpack 93 1 7510575971311321337140785775,
   unpack 92 1 284087478551504565594843468,
   unpack 108 1 26087257677295070243103210190557,
   unpack 100 1 1091210410636776515225953901176,
   unpack 98 1 54718288567423930347429748712,
   unpack 93 1 9103090039809474939657828204,
   unpack 89 1 119050882645270376094881472,
   unpack 85 1 35722411994795943901716856,
   unpack 107 1 33914097026222930483846330271941,
   unpack 97 1 123352434417841951592109855854,
   unpack 96 1 13833950591849463984447959273,
   unpack 89 1 553578735009499973702341732,
   unpack 88 1 77313673454503059275490058,
   unpack 82 1 1186513945960166614538123,
   unpack 78 1 20164654035691877920318,
   unpack 103 1 2259763097037243054320590636339,
   unpack 98 1 280880088859302591483545347105,
   unpack 93 1 1236036187769263185472493909,
   unpack 89 1 486262323698799197164160104,
   unpack 83 1 1321290691995374716784000,
   unpack 80 1 917927327035442180702927,
   unpack 78 1 245743544237848780036432,
   unpack 76 1 67408445924803070758204,
   unpack 101 1 467551509283374232605349580962,
   unpack 95 1 39402778613549440181646761566,
   unpack 91 1 222285820970139090158973696,
   unpack 86 1 68383698645546092687499973,
   unpack 82 1 443122848984924795012570,
   unpack 78 1 35216708270760570775161,
   unpack 75 1 1998674163052416618157,
   unpack 71 1 1864564847753219425743,
   unpack 72 1 1080320979040657864923,
   unpack 99 1 98478344052036223986353370980,
   unpack 94 1 16494181115696363915200158862,
   unpack 88 1 67545992504900507136652785,
   unpack 85 1 30191043177780909123616706,
   unpack 80 1 951105102804999593744356,
   unpack 77 1 115540167185634894857963,
   unpack 73 1 7786192742903499190643,
   unpack 72 1 4311834522467456945946,
   unpack 66 1 6550993646838995470,
   unpack 68 1 226349889869976405272,
   unpack 98 1 67326372705206302091893307390,
   unpack 91 1 1892407997519856306417876897,
   unpack 86 1 4826908348155286197978407,
   unpack 80 1 22221458278833166321474,
   unpack 78 1 33558999213092135908851,
   unpack 75 1 6274002345699590639447,
   unpack 73 1 1770975526634930465539,
   unpack 66 1 8532424203180195828,
   unpack 68 1 39352427958657468303,
   unpack 63 1 8549969643953536971,
   unpack 64 1 3282147860532424156,
   unpack 95 1 5766585666180162399132707431,
   unpack 90 1 958392991301156052482541853,
   unpack 81 1 1838593767635932077860693,
   unpack 81 1 1822185608104058755774751,
   unpack 77 1 114983789037832287258227,
   unpack 73 1 9112363906803378477975,
   unpack 65 1 33102965414355475731,
   unpack 68 1 286914068202553617675,
   unpack 65 1 5619203539745824692,
   unpack 64 1 15559616331870633544,
   unpack 60 1 239644956695583480,
   unpack 60 1 945934647785576712,
   unpack 92 1 510638267423820735601222281,
   unpack 88 1 249890374798710399696934569,
   unpack 81 1 166065563727540503851838,
   unpack 72 1 82513287771517156990,
   unpack 74 1 2274854819375185839236,
   unpack 70 1 53801592268188004939,
   unpack 69 1 111565084931975137217,
   unpack 64 1 14042394118216554775,
   unpack 65 1 8991519048526185420,
   unpack 61 1 1818085152553662791,
   unpack 61 1 487797582846241442,
   unpack 56 1 70557140138229497,
   unpack 57 1 29765865223263422,
   unpack 89 1 131574197861886671368780037,
   unpack 85 1 33369914253215197791782454,
   unpack 81 1 598379984445399500765958,
   unpack 74 1 14737155339158676953298,
   unpack 70 1 114701239499417188740,
   unpack 68 1 236440080624750626309,
   unpack 66 1 9382648130100912120,
   unpack 64 1 18001341810918891047,
   unpack 62 1 747194777500016706,
   unpack 61 1 1861649399183966898,
   unpack 58 1 36450884849197972,
   unpack 57 1 116769521239996407,
   unpack 54 1 1624025723562951,
   unpack 53 1 8439173908845981,
   unpack 87 1 35140944614588473437594931,
   unpack 83 1 8618400656899101639438796,
   unpack 79 1 92806004582471170225695,
   unpack 73 1 9413794940439613229510,
   unpack 70 1 25466813631523128950,
   unpack 69 1 446847283307110665904,
   unpack 65 1 5793449572048911331,
   unpack 63 1 8376953748191097757,
   unpack 62 1 946141794174828193,
   unpack 60 1 898792594784564676,
   unpack 58 1 68433043073621993,
   unpack 55 1 28310343860895414,
   unpack 54 1 4304200391565642,
   unpack 50 1 878049394976253,
   unpack 51 1 327870440937624,
   unpack 86 1 9051878383838834891837657,
   unpack 82 1 4460012576917327557961277,
   unpack 77 1 13729218987140136718274,
   unpack 71 1 2073377654818526506988,
   unpack 71 1 522652111584266032959,
   unpack 67 1 142801387748296248311,
   unpack 64 1 1559283655734233198,
   unpack 63 1 7113343101195888582,
   unpack 60 1 10178169886385240,
   unpack 59 1 504241568056492574,
   unpack 56 1 1945708675180191,
   unpack 55 1 28942452886317037,
   unpack 52 1 780830874114685,
   unpack 51 1 1934131246759257,
   unpack 46 1 99461608997,
   unpack 48 1 230215945565970,
   unpack 89 1 123324671282985419381303257,
   unpack 80 1 1180891321134758197421443,
   unpack 77 1 12838991090366418758846,
   unpack 72 1 3971617857543897744351,
   unpack 71 1 503761264388847254902,
   unpack 64 1 16211957968917592023,
   unpack 64 1 1974977019003308183,
   unpack 61 1 1737822942883199635,
   unpack 60 1 67999454139634029,
   unpack 58 1 224229584867105104,
   unpack 56 1 7471517578458391,
   unpack 52 1 4116011287080932,
   unpack 52 1 698531874857503,
   unpack 50 1 924177511507519,
   unpack 49 1 74947715520510,
   unpack 46 1 57202801470559,
   unpack 45 1 3382751165159,
   unpack 86 1 4848870126825616971491496,
   unpack 81 1 2015819185547781681130249,
   unpack 76 1 16906144116257267644670,
   unpack 74 1 14380718171070909676619,
   unpack 69 1 128271228055580764943,
   unpack 66 1 63301446997554094844,
   unpack 63 1 1088149772434428941,
   unpack 62 1 3731801990543189868,
   unpack 59 1 12547055323016988,
   unpack 58 1 231742374437768192,
   unpack 55 1 2066292518866608,
   unpack 53 1 8405269233390210,
   unpack 51 1 209989571388829,
   unpack 49 1 488423240628103,
   unpack 46 1 9724549008961,
   unpack 45 1 32987060389572,
   unpack 44 1 15344378163763,
   unpack 45 1 29397814226763,
   unpack 86 1 5929996683482310158259016,
   unpack 81 1 1942017926322732378893923,
   unpack 76 1 15471701009185681828992,
   unpack 73 1 7145051583253877729648,
   unpack 69 1 30294414073259200291,
   unpack 64 1 18275181332355629843,
   unpack 64 1 4360009929676730373,
   unpack 61 1 1970304815252164526,
   unpack 60 1 275657457884372847,
   unpack 57 1 127027717596698516,
   unpack 55 1 539452204730528,
   unpack 52 1 4109632256787845,
   unpack 50 1 59838194608063,
   unpack 46 1 60504248746775,
   unpack 47 1 34236116002885,
   unpack 44 1 4235572306211,
   unpack 45 1 6524116674704,
   unpack 44 1 4020972131480,
   unpack 45 1 8588328065104,
   unpack 84 1 383617820778395653572943,
   unpack 80 1 1088805916104879279304418,
   unpack 75 1 2386765589566761855168,
   unpack 71 1 2085187968150331196397,
   unpack 68 1 944070923065150401,
   unpack 64 1 18155560020012516717,
   unpack 62 1 513275005721738034,
   unpack 60 1 994202780959943000,
   unpack 57 1 10611807529524235,
   unpack 56 1 58723972941707366,
   unpack 52 1 4050300837121490,
   unpack 50 1 279350532123866,
   unpack 47 1 119124547435785,
   unpack 49 1 463071041715749,
   unpack 47 1 30273101890210,
   unpack 45 1 33097812329401,
   unpack 44 1 16413443817308,
   unpack 45 1 27004162933864,
   unpack 37 1 23754705101,
   unpack 44 1 16087591264610,
   unpack 83 1 607519113022596628191662,
   unpack 79 1 544713816895228177627238,
   unpack 75 1 3206004294044221917969,
   unpack 71 1 2348984035973723398974,
   unpack 68 1 49277451252749000799,
   unpack 65 1 27869751102143901618,
   unpack 62 1 214453016832674251,
   unpack 60 1 1096892214342770244,
   unpack 58 1 13437164293630677,
   unpack 56 1 67534983181603657,
   unpack 54 1 1622462769666921,
   unpack 51 1 2086499839718272,
   unpack 50 1 259162664525891,
   unpack 46 1 60885532567758,
   unpack 44 1 2446041106116,
   unpack 42 1 4158213419870,
   unpack 45 1 5840799977016,
   unpack 43 1 797206445565,
   unpack 44 1 2518151065181,
   unpack 42 1 3850114768730,
   unpack 43 1 1638931564552,
   unpack 82 1 8383820465376596868589,
   unpack 79 1 470658806126974093024866,
   unpack 75 1 5420276916259022941704,
   unpack 71 1 2291516115452962662243,
   unpack 67 1 3921720796995200858,
   unpack 64 1 16118654746966436835,
   unpack 62 1 156596098633673897,
   unpack 60 1 1059121104580110053,
   unpack 58 1 41312940090695871,
   unpack 56 1 65722473655089088,
   unpack 54 1 3604513768636322,
   unpack 51 1 1979348707220722,
   unpack 49 1 45036264877414,
   unpack 47 1 116684245792265,
   unpack 45 1 3465407264699,
   unpack 45 1 29634819847218,
   unpack 43 1 7143727042992,
   unpack 44 1 16789417614239,
   unpack 39 1 436286030128,
   unpack 43 1 8698310349574,
   unpack 42 1 3787349574957,
   unpack 42 1 4220107865175,
   unpack 84 1 3370422065553614660369601,
   unpack 79 1 597816129775782548284754,
   unpack 75 1 7828373728472775944116,
   unpack 71 1 1943345095440925105368,
   unpack 67 1 4189819414726162788,
   unpack 63 1 8671650333723398942,
   unpack 62 1 880506775766022537,
   unpack 59 1 561821886560640763,
   unpack 57 1 3107613718383168,
   unpack 55 1 30362176079238009,
   unpack 53 1 1504002295958589,
   unpack 48 1 1782484846925,
   unpack 48 1 7317607105859,
   unpack 42 1 4220807859666,
   unpack 47 1 22537878688379,
   unpack 45 1 26534939556791,
   unpack 45 1 1477524287264,
   unpack 44 1 14289507015941,
   unpack 45 1 8565822706916,
   unpack 43 1 8219473148266,
   unpack 44 1 2706319852763,
   unpack 42 1 3647318131050,
   unpack 43 1 939670419670,
   unpack 86 1 6163648346790207124661842,
   unpack 80 1 1133080522037969899308488,
   unpack 75 1 5689011667730937561343,
   unpack 72 1 3929336919036197717006,
   unpack 68 1 51356606723497298953,
   unpack 64 1 14781959581043236515,
   unpack 61 1 436165890243167837,
   unpack 59 1 563833380335957172,
   unpack 55 1 7422363683273171,
   unpack 55 1 31221888811759063,
   unpack 52 1 3433141580600056,
   unpack 50 1 1002704366097745,
   unpack 47 1 139825037902048,
   unpack 48 1 248643425225557,
   unpack 46 1 65014764141051,
   unpack 47 1 124397750515095,
   unpack 44 1 3783137134362,
   unpack 46 1 60192298131588,
   unpack 42 1 106470793941,
   unpack 45 1 27867197769068,
   unpack 45 1 8710321570892,
   unpack 43 1 8217299225393,
   unpack 43 1 2083171611990,
   unpack 43 1 8588369731848,
   unpack 87 1 10271566843287870272262552,
   unpack 81 1 1888136254170652317615065,
   unpack 76 1 14749163547643067344181,
   unpack 73 1 7426941689634927927873,
   unpack 67 1 9471307256305262110,
   unpack 65 1 30137903853008880925,
   unpack 63 1 2067780525570517772,
   unpack 59 1 510216938385756273,
   unpack 57 1 35846236594126007,
   unpack 55 1 29126448023630158,
   unpack 53 1 1852534562921041,
   unpack 47 1 27190261353988,
   unpack 46 1 69641027383300,
   unpack 45 1 32061672519303,
   unpack 46 1 5275773381565,
   unpack 44 1 15884553498636,
   unpack 46 1 9242074646211,
   unpack 37 1 104479697522,
   unpack 44 1 2443388717133,
   unpack 45 1 29472898031107,
   unpack 42 1 653230823508,
   unpack 44 1 14373478200897,
   unpack 44 1 1936212564734,
   unpack 44 1 14585303671354,
   unpack 44 1 4243048530136,
   unpack 87 1 35215872809905496689019023,
   unpack 81 1 1966251415689733186057834,
   unpack 76 1 15661590617163097910166,
   unpack 73 1 7514329654505522683756,
   unpack 68 1 13399664339165067599,
   unpack 65 1 31739764130468069006,
   unpack 62 1 158018051592319638,
   unpack 57 1 139540104670835644,
   unpack 58 1 66788935765944654,
   unpack 54 1 13652052379564195,
   unpack 53 1 1055534468255974,
   unpack 50 1 218696546047589,
   unpack 49 1 115476853696532,
   unpack 47 1 108232533022605,
   unpack 47 1 1965819142574,
   unpack 45 1 6000581765016,
   unpack 45 1 1664111259509,
   unpack 44 1 16492083202076,
   unpack 45 1 8051452797347,
   unpack 45 1 34389754176379,
   unpack 45 1 29053075234029,
   unpack 45 1 28439258257101,
   unpack 44 1 4066078878627,
   unpack 43 1 1148134879411,
   unpack 42 1 3523215241642,
   unpack 45 1 27806867107050,
   unpack 88 1 5424426562180627093815669,
   unpack 82 1 3784007436352259963687320,
   unpack 76 1 14463294099998662725145,
   unpack 72 1 3572505823918698457520,
   unpack 69 1 116564148009682505545,
   unpack 64 1 15661990576670847312,
   unpack 60 1 76283284134160930,
   unpack 61 1 1920555904713780626,
   unpack 56 1 15427782660683244,
   unpack 57 1 110631911669031064,
   unpack 53 1 7254495477808846,
   unpack 53 1 7490451740090260,
   unpack 49 1 1233051646954,
   unpack 49 1 431583885412109,
   unpack 47 1 135866476499608,
   unpack 47 1 120763944390963,
   unpack 43 1 7655368633407,
   unpack 46 1 57086232872042,
   unpack 45 1 7810410396465,
   unpack 45 1 3717953876667,
   unpack 46 1 2801048173451,
   unpack 44 1 4289352299103,
   unpack 44 1 4196363082292,
   unpack 44 1 4116575872412,
   unpack 43 1 1754135129699,
   unpack 44 1 15051250124761,
   unpack 45 1 29722939107515,
   unpack 89 1 77174036824387049621544621,
   unpack 83 1 9562421929649252576659551,
   unpack 78 1 55011287086633477697051,
   unpack 73 1 8039505470984310648763,
   unpack 70 1 131927248168723218408,
   unpack 67 1 114521077141814525958,
   unpack 63 1 47204814816435611,
   unpack 63 1 6930181585545107293,
   unpack 60 1 129994772473533698,
   unpack 58 1 235804126124104157,
   unpack 57 1 26948594699577024,
   unpack 54 1 16393653786308685,
   unpack 54 1 4251755189346130,
   unpack 48 1 223504445264137,
   unpack 49 1 100925690160482,
   unpack 50 1 913171078897817,
   unpack 47 1 6435286197276,
   unpack 46 1 9454274694245,
   unpack 44 1 15102525018700,
   unpack 47 1 121690400888423,
   unpack 49 1 88825636963697,
   unpack 43 1 7762139675710,
   unpack 43 1 8070670756665,
   unpack 48 1 214865632958039,
   unpack 48 1 27374478638699,
   unpack 49 1 474543747474128,
   unpack 47 1 132326729890906,
   unpack 49 1 82261045105116,
   unpack 91 1 265567495234596336918828851,
   unpack 85 1 35316067944534878769623115,
   unpack 81 1 569667490456285997674627,
   unpack 77 1 143871128040546245958718,
   unpack 74 1 3489379884949637962618,
   unpack 70 1 1073597504293907588172,
   unpack 68 1 55838235301617439139,
   unpack 65 1 28889684723200678883,
   unpack 63 1 2201277179596818034,
   unpack 62 1 3720214690409613732,
   unpack 58 1 46137272808400566,
   unpack 57 1 135011853666013661,
   unpack 57 1 31009996541617008,
   unpack 56 1 56801735500767133,
   unpack 55 1 6210156725928370,
   unpack 54 1 18007380231266747,
   unpack 54 1 2204818578670096,
   unpack 54 1 13583535813948648,
   unpack 54 1 4437391716286181,
   unpack 53 1 8894805066222914,
   unpack 52 1 979585198398752,
   unpack 53 1 7654145216798597,
   unpack 53 1 1228019519012906,
   unpack 52 1 4349173997805501,
   unpack 52 1 886472621957278,
   unpack 53 1 7179302374944646,
   unpack 52 1 786263863461909,
   unpack 51 1 1987975627487125,
   unpack 56 1 13395552598143922]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 29 67 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 29 67 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 29 67 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 29 67 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 29 67 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 29 67 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 29 67 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 29 67 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 29 67 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 29 67 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 29 67 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 29 67 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 29 67 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 29 67 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 29 67 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 29 67 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 29 67 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 29 67 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 29 67 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 29 67 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 29 67 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 29 67 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 29 67 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 29 67 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 29 67 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 29 67 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 29 67 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 29 67 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 29 67 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 29 67 d t 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 29 67 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29

end FermionOffset.Pt29s67

namespace FermionOffset.Pt29s68

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 131 1 2361129467683753853853498429727072845824

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 126 1 19442079474893851598231082548297473252,
   unpack 120 1 323606861833273281184775537229337169,
   unpack 114 1 20103829311855497062920535771440527,
   unpack 116 1 9719620536084456032757903177577571,
   unpack 108 1 323022613845377061028518885649685,
   unpack 105 1 8495978531135901713884287129574,
   unpack 111 1 12442912912454012167365771909270,
   unpack 106 1 68052315902267735491245617834441,
   unpack 100 1 1035176056439572818792562604403,
   unpack 97 1 149199127813039514269384738174,
   unpack 109 1 47896403466808114411122337394022,
   unpack 103 1 2533144058295613598830977957437,
   unpack 98 1 53417252832614990398539761262,
   unpack 91 1 2378998144206041595984115494,
   unpack 89 1 37580312985912579360009916,
   unpack 104 1 2768178951379601723705165791008,
   unpack 97 1 136457373023620168933810770539,
   unpack 94 1 1710882923813929505696460161,
   unpack 90 1 986008410355983692163476762,
   unpack 86 1 14479222257628133929444026,
   unpack 82 1 3894809816798162853003686,
   unpack 103 1 1020938951462169338887328984947,
   unpack 95 1 39268552906168578731190334781,
   unpack 92 1 428918699907860420041053852,
   unpack 84 1 18703957512696924490582371,
   unpack 84 1 1450351104705712327742661,
   unpack 79 1 146001512184920600209707,
   unpack 75 1 7803131547995524401312,
   unpack 99 1 55712936688027760168731243793,
   unpack 95 1 31297632424642362910318150913,
   unpack 90 1 295298266105039174134816835,
   unpack 85 1 34456900404459738920672245,
   unpack 81 1 486988910380723956188137,
   unpack 76 1 74657490286093566683967,
   unpack 75 1 29929391163167322135689,
   unpack 73 1 8020156763266747244346,
   unpack 97 1 31773192572633935023227795145,
   unpack 92 1 3955426773042403718308989509,
   unpack 88 1 76350793645269915800986620,
   unpack 83 1 8429364514244388858476113,
   unpack 79 1 85946265448485859279691,
   unpack 75 1 7935163895417719191959,
   unpack 72 1 1167152553938561302165,
   unpack 69 1 539308479510649562570,
   unpack 68 1 28693168668770059231,
   unpack 95 1 1143446676982998432292793464,
   unpack 90 1 1128232721724431332366154057,
   unpack 84 1 3113571771993753681359450,
   unpack 82 1 3700198820755881836890336,
   unpack 76 1 66591244001161294776204,
   unpack 73 1 8140968131025908331166,
   unpack 69 1 537040006822699667134,
   unpack 69 1 450921567245970447215,
   unpack 65 1 8228224704194721161,
   unpack 63 1 9009057195636035561,
   unpack 94 1 903731087337255469189856200,
   unpack 87 1 132369602078263926980643549,
   unpack 83 1 1154414692887432118395277,
   unpack 68 1 257063053714275141436,
   unpack 75 1 5033928068561277160876,
   unpack 72 1 934080209515994944287,
   unpack 69 1 29006582130558197560,
   unpack 64 1 14582671827770656116,
   unpack 65 1 9024061731505322535,
   unpack 57 1 7201760950058271,
   unpack 60 1 130223063443953770,
   unpack 92 1 1055340114399274874484424893,
   unpack 86 1 71947445660966996765888943,
   unpack 79 1 538833159059337864036884,
   unpack 77 1 129969216797896261101587,
   unpack 73 1 8130766251661167838646,
   unpack 70 1 1022608020821985846921,
   unpack 65 1 30374486593138728754,
   unpack 65 1 31223641977647687081,
   unpack 61 1 370344209673660281,
   unpack 60 1 1095958985878751731,
   unpack 55 1 5090381845183773,
   unpack 57 1 108113057001477366,
   unpack 89 1 106379924680032315448657659,
   unpack 84 1 19234812031189167723738960,
   unpack 77 1 19762362907524511687031,
   unpack 73 1 432866237512974199336,
   unpack 71 1 369673138082233729964,
   unpack 67 1 33031635465278272370,
   unpack 65 1 3447474768181647060,
   unpack 59 1 521385125566175895,
   unpack 61 1 285860070792154622,
   unpack 53 1 341438643428111,
   unpack 57 1 21424361765991868,
   unpack 52 1 949758939596641,
   unpack 53 1 758925764759418,
   unpack 86 1 11571484101670412382046069,
   unpack 81 1 2303365298433423073752929,
   unpack 76 1 18111657234318817079174,
   unpack 70 1 1074927868802454026541,
   unpack 66 1 5082760216116283521,
   unpack 65 1 33099384067649342138,
   unpack 61 1 108167144897566140,
   unpack 61 1 1844076276141264346,
   unpack 58 1 46295579968144388,
   unpack 57 1 116206037280948301,
   unpack 54 1 3733762820116117,
   unpack 53 1 7493236328952660,
   unpack 50 1 151106010311042,
   unpack 50 1 863162343740787,
   unpack 81 1 28959604028510127223448,
   unpack 78 1 259400190131078740932414,
   unpack 74 1 2985029114168186089196,
   unpack 70 1 988432083799070068669,
   unpack 68 1 61590356021096429512,
   unpack 65 1 29859756893736679670,
   unpack 59 1 20154790937789559,
   unpack 59 1 440536243808717858,
   unpack 58 1 65990063112185913,
   unpack 56 1 55810269078294181,
   unpack 54 1 4006590016798186,
   unpack 51 1 2082685205586668,
   unpack 50 1 217248141790578,
   unpack 47 1 106898454149247,
   unpack 46 1 9777882644788,
   unpack 85 1 123321592579025298608065,
   unpack 77 1 127620619301182833290152,
   unpack 74 1 3280043098564977807728,
   unpack 70 1 1076464425114128390533,
   unpack 67 1 20715663436441882240,
   unpack 64 1 14803539181473558222,
   unpack 59 1 103453225933480433,
   unpack 59 1 476793258854012109,
   unpack 57 1 30931817343479248,
   unpack 55 1 32347130420754050,
   unpack 53 1 1881298620381245,
   unpack 51 1 2077378429195370,
   unpack 48 1 21290131304502,
   unpack 47 1 122850321829793,
   unpack 41 1 339297623563,
   unpack 40 1 848717012622,
   unpack 86 1 18931352737977873503628939,
   unpack 73 1 106047951437928653869,
   unpack 74 1 1953327929132737778729,
   unpack 69 1 556637590309970289213,
   unpack 67 1 13410302416725406688,
   unpack 61 1 1856888725037942705,
   unpack 61 1 420192803824286061,
   unpack 57 1 129055538977682548,
   unpack 57 1 28795259563637651,
   unpack 54 1 16279676836826976,
   unpack 53 1 2063781498403293,
   unpack 50 1 951337602691454,
   unpack 48 1 32135616177844,
   unpack 44 1 15747461817298,
   unpack 45 1 6725143985915,
   unpack 42 1 277429573625,
   unpack 42 1 698566242577,
   unpack 84 1 3691429948262418573253715,
   unpack 77 1 128650893688993427572730,
   unpack 72 1 619624303977148703896,
   unpack 70 1 983156706496587560054,
   unpack 65 1 3572536102264724956,
   unpack 63 1 8050568697163066779,
   unpack 59 1 47366241333372811,
   unpack 58 1 237799709581780576,
   unpack 56 1 14356225577496229,
   unpack 54 1 15053096180492224,
   unpack 52 1 999382013546387,
   unpack 50 1 876934950601407,
   unpack 46 1 1129739885000,
   unpack 45 1 33952227907677,
   unpack 43 1 6898304371173,
   unpack 40 1 1063706766450,
   unpack 39 1 520825855791,
   unpack 42 1 3418252146649,
   unpack 81 1 60237813443695348436292,
   unpack 77 1 133526740252131013343385,
   unpack 72 1 44741030221812466854,
   unpack 69 1 468466535505985453144,
   unpack 65 1 1105385600169339320,
   unpack 62 1 3776949425585455485,
   unpack 60 1 247624594224161047,
   unpack 57 1 127630872918263226,
   unpack 56 1 16864386772520066,
   unpack 53 1 8466001930530895,
   unpack 51 1 54914118894016,
   unpack 48 1 270063587705046,
   unpack 47 1 33304601343547,
   unpack 41 1 1981561027456,
   unpack 44 1 3978735406560,
   unpack 42 1 663660309805,
   unpack 42 1 1023060009871,
   unpack 38 1 44524111203,
   unpack 41 1 368297621960,
   unpack 81 1 459669407908670640034380,
   unpack 76 1 75393996969909929146095,
   unpack 72 1 717013932642537473604,
   unpack 68 1 238064290903979575777,
   unpack 65 1 5839169913087113679,
   unpack 62 1 3683698536781509306,
   unpack 59 1 62630701540206618,
   unpack 57 1 132010783284621688,
   unpack 55 1 6329520364468735,
   unpack 53 1 8486612572186578,
   unpack 51 1 539462934822722,
   unpack 49 1 442458176061273,
   unpack 45 1 1922467261837,
   unpack 44 1 17376757562398,
   unpack 43 1 6683538038461,
   unpack 41 1 2095152804492,
   unpack 36 1 10861364689,
   unpack 41 1 2016369601327,
   unpack 36 1 65167179721,
   unpack 40 1 969962241822,
   unpack 80 1 63279860406381682707200,
   unpack 75 1 37380915189494159536583,
   unpack 72 1 996003947145327385262,
   unpack 68 1 227937781323571107313,
   unpack 64 1 1957617315733910078,
   unpack 61 1 2097298007854978008,
   unpack 59 1 90201570154843635,
   unpack 57 1 113710780902939822,
   unpack 55 1 6826860940456658,
   unpack 53 1 7141029745664906,
   unpack 50 1 34279144060603,
   unpack 48 1 236311730775083,
   unpack 46 1 17424666692688,
   unpack 42 1 3784026859287,
   unpack 43 1 602234234370,
   unpack 40 1 193678866967,
   unpack 41 1 322077731566,
   unpack 36 1 56329558050,
   unpack 40 1 176435811810,
   unpack 36 1 12143319138,
   unpack 39 1 21591550349,
   unpack 79 1 80934906421926264779904,
   unpack 75 1 35020581396179894167594,
   unpack 71 1 25707387768920298586,
   unpack 67 1 139848760562771322759,
   unpack 63 1 295618062448353954,
   unpack 61 1 1888891391097737983,
   unpack 59 1 141037349490609346,
   unpack 56 1 64989592667071824,
   unpack 54 1 1484031835645229,
   unpack 52 1 3997430116375740,
   unpack 50 1 175878054992550,
   unpack 47 1 118239125354036,
   unpack 44 1 1509850948004,
   unpack 44 1 14872324556552,
   unpack 42 1 4178820787521,
   unpack 42 1 4048246079071,
   unpack 39 1 15483664340,
   unpack 41 1 1799000752462,
   unpack 34 1 13255091949,
   unpack 39 1 540518678579,
   unpack 38 1 12230338025,
   unpack 39 1 451177000251,
   unpack 82 1 1076038135633453659592180,
   unpack 76 1 63946666599126092941829,
   unpack 72 1 1175714057477121557090,
   unpack 68 1 225660284294516384916,
   unpack 64 1 596458033970523768,
   unpack 60 1 1147683721243025437,
   unpack 58 1 56158477107720761,
   unpack 55 1 34033409336563902,
   unpack 54 1 3059635782910002,
   unpack 51 1 2109940749224284,
   unpack 49 1 115284917663126,
   unpack 45 1 33173134539597,
   unpack 45 1 5662232323931,
   unpack 44 1 4007888443018,
   unpack 44 1 3762835290508,
   unpack 40 1 1085874655905,
   unpack 42 1 962279523731,
   unpack 40 1 1076371279210,
   unpack 41 1 424064895307,
   unpack 40 1 858033507325,
   unpack 40 1 48324336094,
   unpack 38 1 207095074602,
   unpack 40 1 237705102555,
   unpack 83 1 716076333634307548868964,
   unpack 76 1 75198630109823514044771,
   unpack 72 1 1109281236007530609179,
   unpack 68 1 281852649705281410854,
   unpack 64 1 484934149497703843,
   unpack 60 1 1090904943328363650,
   unpack 58 1 29987450134273008,
   unpack 56 1 54298413941944352,
   unpack 52 1 1023608836491434,
   unpack 51 1 2183927418572442,
   unpack 48 1 47098383688294,
   unpack 46 1 55762360029141,
   unpack 44 1 15831800761985,
   unpack 45 1 27082798855066,
   unpack 43 1 8640237805781,
   unpack 43 1 7697541432367,
   unpack 37 1 12984713230,
   unpack 42 1 3311890282310,
   unpack 34 1 127850489,
   unpack 41 1 1662270041090,
   unpack 39 1 103076162578,
   unpack 40 1 922747926654,
   unpack 36 1 56189018236,
   unpack 40 1 884494706374,
   unpack 84 1 3249894492197088978017245,
   unpack 77 1 117264120047989097164317,
   unpack 72 1 352358753173535166214,
   unpack 69 1 449822945444925247015,
   unpack 64 1 2772102885156449609,
   unpack 61 1 2008610281017938503,
   unpack 59 1 125533362721452659,
   unpack 55 1 29927855104222550,
   unpack 53 1 1171206532910622,
   unpack 51 1 1831824157812974,
   unpack 49 1 104044144496485,
   unpack 45 1 33364740410713,
   unpack 43 1 1987055612794,
   unpack 39 1 34260011736,
   unpack 43 1 799177006661,
   unpack 42 1 3520526411935,
   unpack 42 1 665252296528,
   unpack 41 1 2150550299800,
   unpack 41 1 51183047329,
   unpack 41 1 1857224434569,
   unpack 41 1 230886105881,
   unpack 40 1 973198401769,
   unpack 41 1 401386619414,
   unpack 40 1 972063854069,
   unpack 40 1 60486615103,
   unpack 84 1 3343761837738137134524015,
   unpack 77 1 123385313387599535550461,
   unpack 72 1 467044651478534400079,
   unpack 69 1 456129883774376662435,
   unpack 64 1 636060998426162448,
   unpack 62 1 3764098679997051280,
   unpack 58 1 42342725725035926,
   unpack 56 1 59271882123523547,
   unpack 54 1 3826680369381632,
   unpack 52 1 3567094953574499,
   unpack 49 1 98897225855697,
   unpack 48 1 215734215822264,
   unpack 46 1 14481200846688,
   unpack 43 1 1801684994022,
   unpack 43 1 1549435384152,
   unpack 43 1 7307663177726,
   unpack 42 1 134514489959,
   unpack 42 1 3938922845993,
   unpack 42 1 980681993540,
   unpack 41 1 2022101495933,
   unpack 41 1 116302775716,
   unpack 40 1 969291136491,
   unpack 40 1 242717770325,
   unpack 39 1 515281895379,
   unpack 40 1 121006697575,
   unpack 39 1 519110668728,
   unpack 84 1 696281143768118071882321,
   unpack 78 1 247105205013872748599878,
   unpack 72 1 1164500839651253601647,
   unpack 69 1 463463882924460300954,
   unpack 65 1 5190677419429880345,
   unpack 62 1 3527031365161137363,
   unpack 59 1 84113102589676257,
   unpack 57 1 123368402842933201,
   unpack 55 1 7107744518295126,
   unpack 53 1 7068416272090117,
   unpack 50 1 37946842927082,
   unpack 49 1 491316948486411,
   unpack 47 1 20691523855356,
   unpack 45 1 28242849498646,
   unpack 42 1 458964624528,
   unpack 40 1 21613430678,
   unpack 41 1 1737043391560,
   unpack 38 1 252125718150,
   unpack 40 1 259691046438,
   unpack 38 1 241626850712,
   unpack 40 1 177274959729,
   unpack 38 1 220454545936,
   unpack 37 1 126169026858,
   unpack 39 1 29878857572,
   unpack 41 1 410981030034,
   unpack 40 1 133490017833,
   unpack 41 1 2104177457589,
   unpack 86 1 18725768792385369487674918,
   unpack 80 1 918941273458075943279381,
   unpack 73 1 1344485392926060262734,
   unpack 70 1 976550518808819788653,
   unpack 67 1 35895832608189675717,
   unpack 63 1 7898503285089754706,
   unpack 61 1 431527893317412546,
   unpack 59 1 434010256094639595,
   unpack 57 1 34997437413343693,
   unpack 55 1 27623742745195439,
   unpack 53 1 1653301291390525,
   unpack 51 1 2202315473521486,
   unpack 50 1 194944663685632,
   unpack 48 1 253623287641096,
   unpack 45 1 2774313648976,
   unpack 43 1 7297664858814,
   unpack 43 1 8185576078042,
   unpack 42 1 3963597937093,
   unpack 44 1 4129851501557,
   unpack 44 1 14762606566607,
   unpack 44 1 3874710309138,
   unpack 43 1 7636883685264,
   unpack 43 1 1320984215658,
   unpack 44 1 14348325893945,
   unpack 44 1 2155429605979,
   unpack 44 1 14568543178304,
   unpack 43 1 7781234971991,
   unpack 46 1 17422740695064,
   unpack 87 1 13086669426536621093600563,
   unpack 81 1 2168295093191332460996647,
   unpack 76 1 9956268320689488059350,
   unpack 72 1 4321024709758438793948,
   unpack 69 1 85752521554876218371,
   unpack 66 1 62369123352485668671,
   unpack 64 1 4536306290374492259,
   unpack 61 1 2013533601447286503,
   unpack 59 1 53798111293653712,
   unpack 57 1 127796763625232240,
   unpack 55 1 358650249970409,
   unpack 54 1 15485247671608625,
   unpack 53 1 1590251381225873,
   unpack 52 1 3491479587879156,
   unpack 51 1 465215791012652,
   unpack 50 1 1033953571885841,
   unpack 50 1 144160240862098,
   unpack 50 1 914769621645457,
   unpack 50 1 280979712070599,
   unpack 49 1 528889146501156,
   unpack 49 1 46119762382819,
   unpack 49 1 498554502477319,
   unpack 49 1 105466963861627,
   unpack 48 1 268798285324639,
   unpack 48 1 29980002294712,
   unpack 48 1 272179406828966,
   unpack 49 1 104063074037094,
   unpack 49 1 544617175044563,
   unpack 50 1 225483603203403]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 29 68 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 29 68 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 29 68 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 29 68 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 29 68 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 29 68 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 29 68 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 29 68 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 29 68 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 29 68 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 29 68 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 29 68 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 29 68 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 29 68 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 29 68 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 29 68 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 29 68 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 29 68 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 29 68 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 29 68 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 29 68 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 29 68 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 29 68 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 29 68 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 29 68 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 29 68 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 29 68 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 29 68 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 29 68 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 29 68 d t 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 29 68 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29

end FermionOffset.Pt29s68

namespace FermionOffset.Pt29s69

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 134 1 20889035741470030830827987437816582766592

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 129 1 110261537959889527820242852969150677301,
   unpack 123 1 1919445013818004471799459645232871117,
   unpack 118 1 259075098355710506878849990583649565,
   unpack 119 1 1390674632448183119043684158645299,
   unpack 112 1 4028465241422894617065196855313636,
   unpack 108 1 13119027381392647471770246126163,
   unpack 115 1 8154554823943107086719431691158171,
   unpack 109 1 628048506016681882814801026573714,
   unpack 103 1 7777099122259937552983257569623,
   unpack 100 1 1184869816282058065272832011392,
   unpack 113 1 2330835874595141580984670440615792,
   unpack 106 1 13691385387154366799469409413699,
   unpack 101 1 302713240518368429920044627151,
   unpack 93 1 8740660857566667595848302176,
   unpack 93 1 2279824667143608529720934772,
   unpack 106 1 3307974320693813461441400941061,
   unpack 101 1 1973131910578568193515615404255,
   unpack 97 1 14840754614338072245124255069,
   unpack 93 1 8451991949092759754756459608,
   unpack 89 1 95948538367500995534835868,
   unpack 84 1 15442035620081220226527330,
   unpack 106 1 234659399230823205177410919371,
   unpack 100 1 951660331843346762437622238296,
   unpack 95 1 1349203936801889354737234081,
   unpack 88 1 2303827699734757758037307,
   unpack 88 1 64496974041236131340805079,
   unpack 82 1 804686679802548340714149,
   unpack 78 1 36085862383784950930927,
   unpack 102 1 313247769597959437245447892880,
   unpack 98 1 255522357593335508037477219036,
   unpack 93 1 2406596959400274813666924063,
   unpack 88 1 280447542091690702366964290,
   unpack 84 1 897753731793628909300,
   unpack 80 1 1156752323744495268129701,
   unpack 78 1 253463271140883773100569,
   unpack 76 1 66982142551493322406153,
   unpack 100 1 276067430617732285613695931191,
   unpack 95 1 32030891552346276207995929505,
   unpack 91 1 586933213883144311853431569,
   unpack 86 1 76563202906831523319243748,
   unpack 83 1 2380157362297695164095672,
   unpack 78 1 68453839706658329827500,
   unpack 74 1 278772053708773333817,
   unpack 73 1 7186059031896016927159,
   unpack 71 1 138162509483941788739,
   unpack 99 1 121665412763963007520064517609,
   unpack 93 1 9802132731156251376402783710,
   unpack 87 1 31431435211685680078185372,
   unpack 85 1 34811811169628242632340245,
   unpack 79 1 560181254420701321993206,
   unpack 76 1 73451373107555580767159,
   unpack 73 1 7477246282890198416832,
   unpack 72 1 3808305853329038960878,
   unpack 68 1 41494915130016489621,
   unpack 66 1 66898820711633225263,
   unpack 98 1 75155578332804105773848442092,
   unpack 90 1 1097222240666383591416493576,
   unpack 86 1 1570415746952495253512980,
   unpack 79 1 578623342783605840420798,
   unpack 78 1 9054810466103023826416,
   unpack 75 1 6353820396525357224334,
   unpack 72 1 304704845872565835627,
   unpack 67 1 122675628336502012010,
   unpack 68 1 68775902541736968342,
   unpack 62 1 544772920698296360,
   unpack 63 1 777827025096137235,
   unpack 95 1 6006272293218874102605853880,
   unpack 89 1 615876142074916502652499881,
   unpack 83 1 8288131682405100408957269,
   unpack 80 1 1177623232290007045996553,
   unpack 76 1 65998147603676939947571,
   unpack 73 1 8422120391279568783086,
   unpack 69 1 500412844908876583438,
   unpack 68 1 259159249979303239143,
   unpack 63 1 1498353476029055333,
   unpack 63 1 8623711506008848740,
   unpack 57 1 31232286311367274,
   unpack 59 1 570631122970896807,
   unpack 92 1 736941187100650683174440109,
   unpack 88 1 235163061095245437456695071,
   unpack 79 1 7359467548528823936176,
   unpack 77 1 35624040697125686801461,
   unpack 74 1 1530465113678871352182,
   unpack 70 1 216863467577532518671,
   unpack 68 1 35053344270008805121,
   unpack 61 1 369967473667308773,
   unpack 64 1 2661352665418236712,
   unpack 59 1 36259951054402027,
   unpack 60 1 177441014623063995,
   unpack 55 1 8265618129296020,
   unpack 56 1 7537546864384210,
   unpack 88 1 7639615071971818272585671,
   unpack 85 1 29210642629504617796734272,
   unpack 79 1 62858178187900168433757,
   unpack 74 1 3306613919355154529365,
   unpack 72 1 634854475485511497567,
   unpack 68 1 222311564494654610295,
   unpack 62 1 3793209056360172993,
   unpack 64 1 15678474992929760348,
   unpack 60 1 106446896781769335,
   unpack 60 1 917743943856574463,
   unpack 56 1 7025104704401949,
   unpack 56 1 63630964312712134,
   unpack 51 1 173367282239136,
   unpack 52 1 3967303708373802,
   unpack 87 1 15850108743621402994801631,
   unpack 83 1 7843741529011593288102126,
   unpack 77 1 6691627056244027456107,
   unpack 74 1 18140746490673457063371,
   unpack 72 1 1139350307598464816461,
   unpack 66 1 66038020385923552602,
   unpack 64 1 3462585241151796056,
   unpack 61 1 1850955550770845748,
   unpack 61 1 530597714074965240,
   unpack 58 1 256101138556078766,
   unpack 57 1 26577518312738740,
   unpack 54 1 16041248442320234,
   unpack 53 1 2109544612754774,
   unpack 49 1 554511060322830,
   unpack 47 1 7069069608900,
   unpack 89 1 97341063612819974505700390,
   unpack 79 1 485590076944510339998073,
   unpack 78 1 65096469367122467323118,
   unpack 74 1 15275554958161242022847,
   unpack 70 1 29215555941985556259,
   unpack 66 1 67611718578676845249,
   unpack 62 1 156696132129899291,
   unpack 62 1 3783954960341963637,
   unpack 59 1 74510445487839711,
   unpack 58 1 254354710479898684,
   unpack 56 1 13616003571632516,
   unpack 54 1 16049648319434670,
   unpack 51 1 77337027938335,
   unpack 49 1 522934288123339,
   unpack 46 1 58013151457777,
   unpack 45 1 27551183672192,
   unpack 89 1 138760139534011596907683514,
   unpack 81 1 371066945811475791699396,
   unpack 78 1 67874828064577793489748,
   unpack 72 1 4584844771301155703673,
   unpack 70 1 119504907061420330561,
   unpack 64 1 16849894821127491305,
   unpack 64 1 4030608026346179182,
   unpack 60 1 1141511320827581281,
   unpack 59 1 31421570456840727,
   unpack 57 1 130919859958358444,
   unpack 56 1 14455242558415518,
   unpack 53 1 8311135803929568,
   unpack 51 1 477261051187068,
   unpack 47 1 128270982328349,
   unpack 47 1 23170062163665,
   unpack 43 1 1656157391915,
   unpack 45 1 290227839759,
   unpack 87 1 22480938236853810860755817,
   unpack 79 1 522712427597713855387798,
   unpack 76 1 11157656310455468144033,
   unpack 72 1 4671475447049872972588,
   unpack 68 1 37719337571834552606,
   unpack 66 1 61298460317440627096,
   unpack 63 1 1796722623951898527,
   unpack 61 1 1823589635317517723,
   unpack 59 1 125627952874006672,
   unpack 57 1 122136632657662901,
   unpack 55 1 6014179385116621,
   unpack 53 1 7460834672340754,
   unpack 50 1 231687236537181,
   unpack 48 1 251316559462728,
   unpack 45 1 34759363219239,
   unpack 45 1 32445322406077,
   unpack 43 1 8253672423307,
   unpack 45 1 29347032998408,
   unpack 84 1 202327894344826268641174,
   unpack 80 1 1127772337733784638514260,
   unpack 76 1 16928129440653037506212,
   unpack 71 1 2174184549048932559277,
   unpack 68 1 34453305614693402289,
   unpack 65 1 32286313718215410854,
   unpack 63 1 1780050131632537769,
   unpack 60 1 1093270467083311918,
   unpack 58 1 4081108726411328,
   unpack 56 1 71101776837013820,
   unpack 55 1 7265071228044485,
   unpack 52 1 3534526564090518,
   unpack 50 1 174388074114357,
   unpack 45 1 8451941278510,
   unpack 47 1 29098409511240,
   unpack 43 1 1905170183281,
   unpack 45 1 4575671777009,
   unpack 41 1 398956814720,
   unpack 44 1 3296547018841,
   unpack 83 1 304512538140503622233859,
   unpack 80 1 911348520352812095636927,
   unpack 75 1 5183170245539458706907,
   unpack 70 1 1098197861430548055836,
   unpack 68 1 61708367936300559255,
   unpack 65 1 30362129177154730749,
   unpack 62 1 404621432037898482,
   unpack 60 1 1006778109637926726,
   unpack 58 1 36446167092735353,
   unpack 56 1 69001181703457218,
   unpack 54 1 2989090433027201,
   unpack 52 1 3815307882312466,
   unpack 48 1 19015118005230,
   unpack 48 1 212751422525739,
   unpack 45 1 26946868203463,
   unpack 45 1 34911540732678,
   unpack 38 1 49544786968,
   unpack 44 1 17212793240221,
   unpack 40 1 1814302528,
   unpack 43 1 7046944114345,
   unpack 83 1 817731051093743204200862,
   unpack 78 1 299158270355638559093970,
   unpack 74 1 37084935847040318372,
   unpack 70 1 996711376288451776747,
   unpack 67 1 30405227405793236482,
   unpack 64 1 16705693171405393851,
   unpack 62 1 886826903323341161,
   unpack 60 1 900381504985845916,
   unpack 58 1 57538400732262070,
   unpack 56 1 59093823469145696,
   unpack 54 1 3697824618415106,
   unpack 51 1 1945860084507521,
   unpack 49 1 106016755033731,
   unpack 44 1 16050250898642,
   unpack 46 1 6206704084091,
   unpack 43 1 7819506990598,
   unpack 44 1 375796651345,
   unpack 33 1 1329643316,
   unpack 43 1 2067782515894,
   unpack 41 1 491669777322,
   unpack 41 1 285578927089,
   unpack 83 1 1368474369144419187303236,
   unpack 79 1 466266829021032621828845,
   unpack 74 1 1449591808535068823610,
   unpack 70 1 1018246534308683170679,
   unpack 66 1 11429813226423638354,
   unpack 64 1 14383174292084475016,
   unpack 61 1 96191391874549458,
   unpack 59 1 516748180527037006,
   unpack 57 1 12220772816867124,
   unpack 55 1 34469699322227405,
   unpack 53 1 964841240200391,
   unpack 51 1 1710331545577226,
   unpack 47 1 19785694952053,
   unpack 47 1 120502821887250,
   unpack 44 1 17547451155890,
   unpack 46 1 53160070497770,
   unpack 41 1 484264674225,
   unpack 44 1 14231213823411,
   unpack 41 1 398047020666,
   unpack 42 1 3749879308260,
   unpack 40 1 256464461973,
   unpack 41 1 1681361615098,
   unpack 85 1 2830831900227038357951345,
   unpack 79 1 490786918839935846321524,
   unpack 75 1 8612600245963959126593,
   unpack 71 1 1891682297133894273398,
   unpack 67 1 629135638982694146,
   unpack 63 1 8517908194063012094,
   unpack 61 1 415069719518629880,
   unpack 58 1 261055041905697563,
   unpack 57 1 20436708410289604,
   unpack 55 1 28079954752256672,
   unpack 52 1 474216392488600,
   unpack 49 1 503116191336498,
   unpack 48 1 17708097078770,
   unpack 46 1 2727268089704,
   unpack 46 1 3931430373342,
   unpack 44 1 17406455915894,
   unpack 45 1 7271589563834,
   unpack 43 1 7159778050907,
   unpack 44 1 3997191245585,
   unpack 41 1 1709139737767,
   unpack 43 1 1748473585242,
   unpack 36 1 1954180482,
   unpack 42 1 968364997200,
   unpack 87 1 38352329085808789863440535,
   unpack 79 1 457887914719723358423325,
   unpack 75 1 4643243283310467121881,
   unpack 72 1 3691733545786939024310,
   unpack 68 1 62900348212499445498,
   unpack 63 1 9119328373791778444,
   unpack 60 1 173316389599159785,
   unpack 59 1 440691869837029334,
   unpack 56 1 3343417406849410,
   unpack 54 1 16714848707661728,
   unpack 51 1 120649688270674,
   unpack 50 1 876181753658297,
   unpack 46 1 60687220708144,
   unpack 47 1 127582575838145,
   unpack 45 1 34993853503901,
   unpack 46 1 60823910061647,
   unpack 40 1 979211800667,
   unpack 45 1 27228216819560,
   unpack 42 1 763695598778,
   unpack 43 1 8242735441712,
   unpack 41 1 543521235573,
   unpack 42 1 3566077714512,
   unpack 38 1 6539382309,
   unpack 39 1 414682377230,
   unpack 87 1 17272110082539499217057557,
   unpack 78 1 259528186729317550533986,
   unpack 76 1 15681455516424469962599,
   unpack 72 1 3730527892927046217172,
   unpack 67 1 28160411833175227629,
   unpack 63 1 8685153295208707982,
   unpack 61 1 299602475199953673,
   unpack 59 1 444575515395284268,
   unpack 56 1 1669684827525786,
   unpack 54 1 15190729060156531,
   unpack 52 1 231539322922567,
   unpack 50 1 875959424263540,
   unpack 47 1 30866109835513,
   unpack 42 1 1063686379619,
   unpack 47 1 35019539622460,
   unpack 45 1 32495013231199,
   unpack 46 1 15713769188601,
   unpack 45 1 31855377582726,
   unpack 45 1 5220681429440,
   unpack 44 1 17380019504264,
   unpack 45 1 8545869622243,
   unpack 44 1 14353479702621,
   unpack 44 1 3188988282131,
   unpack 44 1 13298766237124,
   unpack 42 1 1059212352576,
   unpack 87 1 7743144496484160904629512,
   unpack 79 1 470507749965055132782617,
   unpack 76 1 16825969058019071103036,
   unpack 71 1 2258842201137500090623,
   unpack 68 1 73431272936086161468,
   unpack 64 1 17031002109820775362,
   unpack 61 1 131900558416084022,
   unpack 59 1 450263698109999292,
   unpack 57 1 20776577429470415,
   unpack 55 1 32293832641518032,
   unpack 53 1 1845163875193314,
   unpack 51 1 1793343923398208,
   unpack 49 1 117212343370092,
   unpack 47 1 121212468730161,
   unpack 46 1 16213804840383,
   unpack 46 1 69988559869363,
   unpack 46 1 17499471044644,
   unpack 46 1 53310668647717,
   unpack 45 1 6220897856728,
   unpack 44 1 15725358520896,
   unpack 43 1 617785952046,
   unpack 38 1 270367996655,
   unpack 41 1 418933228737,
   unpack 40 1 210341275940,
   unpack 43 1 1715692414893,
   unpack 43 1 7401292863411,
   unpack 88 1 61881087981377473922506492,
   unpack 80 1 1116198409216774456706179,
   unpack 75 1 5536688419527677424784,
   unpack 72 1 3819106999941166588955,
   unpack 68 1 18638360833389959363,
   unpack 64 1 16804372417782281497,
   unpack 62 1 937458334696637207,
   unpack 60 1 953609274950777828,
   unpack 58 1 41432882703819380,
   unpack 56 1 61766505317443048,
   unpack 54 1 3034321634987468,
   unpack 52 1 3943098763244112,
   unpack 50 1 62226238052482,
   unpack 48 1 228358894323778,
   unpack 46 1 8703462293073,
   unpack 44 1 552232907617,
   unpack 44 1 15011402089001,
   unpack 44 1 3292858686288,
   unpack 43 1 1544172628955,
   unpack 43 1 7864296308169,
   unpack 43 1 1378393692040,
   unpack 42 1 836189138959,
   unpack 43 1 6902530131101,
   unpack 40 1 946618531111,
   unpack 43 1 1690968827772,
   unpack 41 1 1660109412961,
   unpack 43 1 6682560356498,
   unpack 89 1 135677565225968822650358648,
   unpack 82 1 4061066658995407047325776,
   unpack 76 1 1078856115968319728518,
   unpack 73 1 9415616670570481163816,
   unpack 69 1 23529513039082517010,
   unpack 66 1 69427964875357665910,
   unpack 63 1 654286764853678527,
   unpack 62 1 3486045335210178917,
   unpack 60 1 274711912869375665,
   unpack 58 1 226881807488883921,
   unpack 56 1 11404125362665994,
   unpack 54 1 16886649379287987,
   unpack 52 1 1716749553527,
   unpack 51 1 1718547279674829,
   unpack 47 1 18647886838435,
   unpack 43 1 8048285347785,
   unpack 46 1 69500621737466,
   unpack 43 1 1977518305850,
   unpack 45 1 4740347440416,
   unpack 46 1 61199794016579,
   unpack 45 1 2047951006720,
   unpack 40 1 180042431150,
   unpack 42 1 3438195278536,
   unpack 46 1 57393010407828,
   unpack 47 1 31036655059545,
   unpack 46 1 61037910936240,
   unpack 47 1 129315121686398,
   unpack 49 1 98557792969478,
   unpack 90 1 189153315399615528427174455,
   unpack 83 1 9613184210360091942188248,
   unpack 79 1 38874589644039675471037,
   unpack 76 1 57561253978235773671599,
   unpack 72 1 553635383948443763306,
   unpack 69 1 522392635558980572255,
   unpack 66 1 5469722635004420329,
   unpack 64 1 16201542315519388254,
   unpack 62 1 676209830066822742,
   unpack 60 1 1011973404040058106,
   unpack 58 1 10607131766581823,
   unpack 57 1 120001181501068370,
   unpack 56 1 17132232395862148,
   unpack 54 1 16425244822549207,
   unpack 53 1 619003310052457,
   unpack 53 1 7441761676754728,
   unpack 53 1 1842843899259476,
   unpack 53 1 6834159827855601,
   unpack 52 1 242517336248563,
   unpack 52 1 4085896468084668,
   unpack 52 1 542342952049030,
   unpack 52 1 3765903006668237,
   unpack 52 1 1004665156206326,
   unpack 51 1 2093861062985109,
   unpack 51 1 245669162870762,
   unpack 51 1 2183104721382536,
   unpack 52 1 717625215725433,
   unpack 52 1 4460452996416888,
   unpack 53 1 1780553608888061]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 29 69 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 29 69 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 29 69 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 29 69 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 29 69 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 29 69 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 29 69 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 29 69 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 29 69 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 29 69 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 29 69 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 29 69 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 29 69 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 29 69 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 29 69 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 29 69 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 29 69 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 29 69 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 29 69 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 29 69 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 29 69 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 29 69 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 29 69 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 29 69 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 29 69 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 29 69 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 29 69 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 29 69 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 29 69 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 29 69 d t 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 29 69 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29

end FermionOffset.Pt29s69

namespace FermionOffset.Pt29s70

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 134 1 20889035741470030830827987437816582766592

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 129 1 113335822571421943878942294171123523526,
   unpack 123 1 855813551488511954574173824069446260,
   unpack 118 1 265022469639617081576855847370419131,
   unpack 119 1 82977375571611636038734697921010444,
   unpack 109 1 589742481149485231491200848121519,
   unpack 108 1 43632781278070509173155278299224,
   unpack 115 1 9839412487286427321927381284853450,
   unpack 110 1 1002458970727998438944174600695036,
   unpack 102 1 212301281550203447694277228415,
   unpack 99 1 601351919397756323900877361996,
   unpack 112 1 454512004297581351227084886210750,
   unpack 105 1 1112649110857928625924352287781,
   unpack 101 1 571903711449775441125907050835,
   unpack 91 1 2210995070123008276468190604,
   unpack 92 1 728453950555694580085637569,
   unpack 109 1 154072791177996285368278117539028,
   unpack 101 1 397191157481029890456769341723,
   unpack 98 1 73738408420041506094451819115,
   unpack 91 1 2379230219415167499757044850,
   unpack 89 1 78203734567343444526261753,
   unpack 85 1 29123258663944235549814906,
   unpack 107 1 30319393236288748280012425248293,
   unpack 99 1 580368084869297650403522387850,
   unpack 96 1 18076889235114971133316849199,
   unpack 89 1 54339273530649776991571804,
   unpack 88 1 60404734630654447292419361,
   unpack 82 1 866198303293712239706217,
   unpack 78 1 593022455286484171985,
   unpack 103 1 2055564471711217044901795117037,
   unpack 98 1 272438510213429546816138922178,
   unpack 92 1 368476567106568158230895206,
   unpack 88 1 243750737915972489211068387,
   unpack 85 1 7842090642080228877998278,
   unpack 81 1 1938413129872517416997151,
   unpack 78 1 300087497642007953462063,
   unpack 77 1 114543975046914319990178,
   unpack 101 1 615337195913186826382207055788,
   unpack 95 1 36091015289208446688265950255,
   unpack 90 1 99291774599795452751768312,
   unpack 86 1 63237277995484007103207606,
   unpack 83 1 1441206297356352726040279,
   unpack 79 1 149552214440473827986333,
   unpack 75 1 4440341623313618081976,
   unpack 72 1 3582939860755545296162,
   unpack 72 1 736541815092610648222,
   unpack 98 1 54100992119027087258140831967,
   unpack 93 1 8658373828969458387319806042,
   unpack 88 1 61027887657912440671729027,
   unpack 84 1 18809435724313863293718255,
   unpack 79 1 89978265711406587268610,
   unpack 76 1 57343111932999524244138,
   unpack 73 1 7977211501494873549859,
   unpack 71 1 2350001642812304382662,
   unpack 68 1 36303823605942895115,
   unpack 67 1 121408661317844525523,
   unpack 95 1 9168208254875452653420337639,
   unpack 91 1 1907553287688482837876586019,
   unpack 86 1 12138798012543618766860671,
   unpack 81 1 2347462240820755269749009,
   unpack 77 1 1168120938291404180030,
   unpack 72 1 300639136746012804224,
   unpack 70 1 99950093584379743373,
   unpack 69 1 496048138281984875718,
   unpack 67 1 4701976711844275062,
   unpack 63 1 7021633585745313701,
   unpack 63 1 1649782502741654869,
   unpack 92 1 433618276416418369221141102,
   unpack 88 1 291941917602647832287884161,
   unpack 84 1 3634756404724996236197345,
   unpack 79 1 460455507797890744423560,
   unpack 74 1 2008153445017529972092,
   unpack 70 1 894654492536799852336,
   unpack 67 1 1999611849794462509,
   unpack 68 1 222383213343218074370,
   unpack 65 1 9079238101079294282,
   unpack 63 1 7542919836548889284,
   unpack 59 1 86139746924123231,
   unpack 59 1 496561576806337783,
   unpack 90 1 201586524636450440383949714,
   unpack 86 1 69813087669503573139878177,
   unpack 81 1 79441272347744498021655,
   unpack 76 1 16016555951331266071646,
   unpack 71 1 159171121222487743604,
   unpack 70 1 1174798168478526392809,
   unpack 65 1 34919061027139740215,
   unpack 65 1 34404676176197405878,
   unpack 63 1 340338318050655493,
   unpack 56 1 64490276639269270,
   unpack 59 1 12868481761946462,
   unpack 55 1 5213830142163106,
   unpack 56 1 15784532909459206,
   unpack 89 1 144986581889454161058466851,
   unpack 85 1 29870375778126088781143689,
   unpack 79 1 117434235991920244438268,
   unpack 75 1 7447736734353873426369,
   unpack 72 1 216557416569850194044,
   unpack 68 1 233207687500409202217,
   unpack 64 1 15930973617570890418,
   unpack 64 1 15845791977847729609,
   unpack 59 1 82695174267784535,
   unpack 60 1 917096291931179788,
   unpack 54 1 2926951185947055,
   unpack 56 1 57545233156588385,
   unpack 49 1 43589929656324,
   unpack 52 1 3451495782056164,
   unpack 88 1 6209886440384983450126224,
   unpack 84 1 16788608422664047950000442,
   unpack 78 1 70772422676526754032833,
   unpack 73 1 8238388931724841114604,
   unpack 71 1 23456278234552584205,
   unpack 66 1 4071463367705234564,
   unpack 64 1 3090367550004813580,
   unpack 57 1 118001507770857325,
   unpack 61 1 481226352701273818,
   unpack 52 1 4141072783704820,
   unpack 57 1 27224935815556915,
   unpack 52 1 3742927355750495,
   unpack 53 1 1777512447820799,
   unpack 49 1 135409205654997,
   unpack 48 1 43117089279095,
   unpack 88 1 58268355912324176891613635,
   unpack 83 1 8191673807512119487221430,
   unpack 77 1 26004078099967180584191,
   unpack 73 1 8800757991934391961374,
   unpack 69 1 78229781231391133962,
   unpack 66 1 68630023246791217828,
   unpack 62 1 4605758791002900299,
   unpack 62 1 3642192224602462835,
   unpack 57 1 1703803587716665,
   unpack 58 1 237806354701837084,
   unpack 54 1 369027446622481,
   unpack 54 1 15962047940058997,
   unpack 50 1 228294746580751,
   unpack 50 1 954964231610997,
   unpack 48 1 230907976895686,
   unpack 47 1 114473060052636,
   unpack 87 1 19819596250512369264701072,
   unpack 81 1 1833165525377738151909577,
   unpack 77 1 28018436585357412180837,
   unpack 71 1 2043008112221704835793,
   unpack 69 1 119927993981822674843,
   unpack 65 1 29498508124812554234,
   unpack 63 1 2267793716020908638,
   unpack 60 1 1014999089498302347,
   unpack 59 1 88666866422184087,
   unpack 57 1 110622273565005884,
   unpack 55 1 2187630355040051,
   unpack 53 1 6806291220113555,
   unpack 51 1 197057860487970,
   unpack 47 1 33258227873209,
   unpack 47 1 20076321358066,
   unpack 43 1 1188420573109,
   unpack 46 1 11632479796638,
   unpack 86 1 5382004332462875129220956,
   unpack 78 1 274777541490959822663706,
   unpack 76 1 17407608466286471161767,
   unpack 70 1 1041975592973709477739,
   unpack 68 1 28041793974999421956,
   unpack 64 1 17645315005130224109,
   unpack 62 1 535694265614754237,
   unpack 60 1 1125145041697689335,
   unpack 58 1 26078998591705742,
   unpack 57 1 115731478526259686,
   unpack 54 1 1310842104327715,
   unpack 53 1 6761616699399253,
   unpack 50 1 147401483360792,
   unpack 47 1 130658281244231,
   unpack 45 1 33563296542355,
   unpack 45 1 34973766572810,
   unpack 42 1 683744997415,
   unpack 44 1 14815250604531,
   unpack 85 1 1554549394589280037403452,
   unpack 79 1 591119915609228242457625,
   unpack 75 1 5994186402743615314471,
   unpack 69 1 547933692622409073326,
   unpack 68 1 56472670154691443199,
   unpack 64 1 15354945669121586596,
   unpack 62 1 493698225629970561,
   unpack 60 1 1050281764340375284,
   unpack 58 1 17008430806457363,
   unpack 56 1 62430913049004560,
   unpack 54 1 823256299732018,
   unpack 52 1 3447041665609008,
   unpack 50 1 197273929171400,
   unpack 44 1 3456810984537,
   unpack 45 1 1359303349564,
   unpack 44 1 14605613655674,
   unpack 44 1 118949866195,
   unpack 38 1 247121879045,
   unpack 42 1 988282930736,
   unpack 84 1 2783210113116104482689508,
   unpack 79 1 590583346173573663528776,
   unpack 74 1 3021838681295695624683,
   unpack 70 1 899846947843342501065,
   unpack 67 1 20100242636608090329,
   unpack 64 1 17420348778299861010,
   unpack 62 1 882604878890022328,
   unpack 60 1 1042613935462007714,
   unpack 58 1 55138797535053220,
   unpack 56 1 64447803793442031,
   unpack 54 1 4285471927375903,
   unpack 52 1 3754930733446776,
   unpack 49 1 127104850811929,
   unpack 47 1 128026086376097,
   unpack 44 1 13812440120128,
   unpack 45 1 32037631110145,
   unpack 42 1 203795701550,
   unpack 43 1 8256321957642,
   unpack 39 1 527321391656,
   unpack 41 1 2069050573977,
   unpack 82 1 416339964917926518557702,
   unpack 78 1 275245907001771273668519,
   unpack 74 1 2976879644436344372596,
   unpack 69 1 560872178039533486888,
   unpack 66 1 1975510296007920545,
   unpack 64 1 15452896019641123363,
   unpack 62 1 1138812929401934882,
   unpack 60 1 907149387170087008,
   unpack 58 1 63146439587648362,
   unpack 56 1 55696422770964377,
   unpack 54 1 4113075068274682,
   unpack 51 1 2014527316596743,
   unpack 49 1 61412505680043,
   unpack 45 1 31419266295286,
   unpack 46 1 12420477714977,
   unpack 44 1 16145307460586,
   unpack 44 1 789087923714,
   unpack 42 1 3758865275716,
   unpack 43 1 2014935302509,
   unpack 41 1 2108886020446,
   unpack 42 1 836406897758,
   unpack 81 1 409448343676821180952424,
   unpack 77 1 137247941720734418120008,
   unpack 73 1 335341212715812855909,
   unpack 69 1 572357452537312544195,
   unpack 66 1 14875659101617427667,
   unpack 63 1 8122177552231556486,
   unpack 61 1 315771529350356870,
   unpack 59 1 500279822635376558,
   unpack 57 1 15030460151597635,
   unpack 55 1 32662856546693660,
   unpack 53 1 903215833581680,
   unpack 51 1 1775436556503239,
   unpack 48 1 58975560241507,
   unpack 46 1 66541566525671,
   unpack 43 1 1449565665697,
   unpack 45 1 30635488849024,
   unpack 43 1 345881111013,
   unpack 43 1 7815843665627,
   unpack 42 1 1081267378401,
   unpack 41 1 2045344287026,
   unpack 41 1 479372851495,
   unpack 41 1 1814941394883,
   unpack 83 1 2245445995327770005139688,
   unpack 78 1 270880858469684233486502,
   unpack 73 1 912305448549931601874,
   unpack 69 1 577617449570023701180,
   unpack 66 1 8963006333206065838,
   unpack 62 1 4057466452365259809,
   unpack 61 1 514250825589235506,
   unpack 58 1 250371115088561262,
   unpack 57 1 33874273499660468,
   unpack 54 1 17288034803378562,
   unpack 52 1 155321795939049,
   unpack 50 1 867447944229544,
   unpack 47 1 8583429196632,
   unpack 45 1 6419912845434,
   unpack 45 1 5342039476801,
   unpack 43 1 7475993104750,
   unpack 44 1 2957667162206,
   unpack 41 1 1957898439033,
   unpack 42 1 376561156518,
   unpack 40 1 874520012457,
   unpack 41 1 288102181159,
   unpack 35 1 7253032559,
   unpack 40 1 83523023988,
   unpack 84 1 1580554303343634023544299,
   unpack 79 1 491838640572291799597919,
   unpack 73 1 393717231733232097504,
   unpack 70 1 1014245681895258407165,
   unpack 66 1 3417615765065884922,
   unpack 62 1 4235888464651779388,
   unpack 60 1 267245603297429427,
   unpack 58 1 221993789949601069,
   unpack 56 1 9219393045267038,
   unpack 53 1 7127926362280205,
   unpack 52 1 684144334773486,
   unpack 48 1 227374399191215,
   unpack 46 1 13964369608794,
   unpack 45 1 29414492545659,
   unpack 40 1 857983214721,
   unpack 45 1 27354039121554,
   unpack 41 1 131039667128,
   unpack 43 1 7092829261555,
   unpack 40 1 145676844954,
   unpack 41 1 1729235770162,
   unpack 38 1 42816263052,
   unpack 39 1 444524516086,
   unpack 38 1 235891267952,
   unpack 38 1 14329372698,
   unpack 86 1 17299531374402719159167937,
   unpack 79 1 485180277746962903290838,
   unpack 74 1 2160121041031992977018,
   unpack 70 1 1147203777795645642719,
   unpack 66 1 1130675804189058933,
   unpack 62 1 3558095016452151997,
   unpack 60 1 205556113061978090,
   unpack 57 1 130238945475929081,
   unpack 56 1 5237925151618489,
   unpack 53 1 6992582675500873,
   unpack 52 1 863591786486676,
   unpack 49 1 557203082667714,
   unpack 47 1 25039454719694,
   unpack 43 1 7209504203752,
   unpack 46 1 9933528298297,
   unpack 45 1 29691846515542,
   unpack 45 1 3790946728454,
   unpack 45 1 26553391290946,
   unpack 44 1 2716112702165,
   unpack 44 1 13487172316254,
   unpack 43 1 181975639389,
   unpack 43 1 7997749692010,
   unpack 43 1 160891479161,
   unpack 43 1 7433457180661,
   unpack 43 1 2147141478455,
   unpack 87 1 31172960023675315434147952,
   unpack 79 1 468877252448038545606529,
   unpack 75 1 5128862198323770685982,
   unpack 71 1 1935857778123079414695,
   unpack 67 1 36850134291051742269,
   unpack 63 1 8230488706232794660,
   unpack 60 1 222986621557645744,
   unpack 59 1 440752600944330433,
   unpack 56 1 14131679024235801,
   unpack 55 1 28104852007505503,
   unpack 51 1 318310105678512,
   unpack 50 1 1067647510343840,
   unpack 47 1 31689613779892,
   unpack 46 1 57665206893901,
   unpack 40 1 129033004297,
   unpack 45 1 27917216198853,
   unpack 44 1 3111761348397,
   unpack 43 1 8082840297919,
   unpack 42 1 235068897163,
   unpack 36 1 56775973580,
   unpack 40 1 237238820897,
   unpack 42 1 957247542050,
   unpack 41 1 2099316915171,
   unpack 39 1 500942985966,
   unpack 41 1 292203007254,
   unpack 43 1 7933141135760,
   unpack 88 1 65694099508573219092789713,
   unpack 80 1 960623616145158341522232,
   unpack 76 1 8304113524538701706670,
   unpack 72 1 3696157551692091966514,
   unpack 68 1 31987843058024632649,
   unpack 65 1 32534223688679851194,
   unpack 62 1 1020053752933799078,
   unpack 60 1 1051945562830444612,
   unpack 58 1 64648573638193852,
   unpack 56 1 61632829505589679,
   unpack 53 1 1357671610449601,
   unpack 52 1 3558060286424814,
   unpack 50 1 248937955929013,
   unpack 49 1 448163735428825,
   unpack 47 1 19214075930827,
   unpack 44 1 3905954179226,
   unpack 44 1 15829991735596,
   unpack 43 1 1405503962185,
   unpack 43 1 6987374105621,
   unpack 38 1 257843545897,
   unpack 43 1 1296517429128,
   unpack 43 1 7093317451297,
   unpack 43 1 6691428846062,
   unpack 43 1 1333314151975,
   unpack 42 1 167927473517,
   unpack 35 1 29267214521,
   unpack 44 1 3796613523562,
   unpack 88 1 2996126647874019669613176,
   unpack 81 1 2322962082003536937576610,
   unpack 77 1 15414402177920514310981,
   unpack 73 1 8490258899440745022733,
   unpack 70 1 142095955479652987724,
   unpack 67 1 126790941560918229462,
   unpack 64 1 2270448819053811343,
   unpack 62 1 3813162739359037018,
   unpack 60 1 255155885569863000,
   unpack 58 1 241416066841495315,
   unpack 56 1 14537374124707446,
   unpack 54 1 16336591978213337,
   unpack 52 1 181756613726192,
   unpack 50 1 1074439291978263,
   unpack 48 1 37981086504574,
   unpack 45 1 3196408043282,
   unpack 47 1 117228782283573,
   unpack 46 1 10364171769538,
   unpack 43 1 6827582428833,
   unpack 45 1 31468395342836,
   unpack 45 1 5975483559953,
   unpack 43 1 577560091025,
   unpack 45 1 28649105663847,
   unpack 41 1 518343190583,
   unpack 45 1 7280148738024,
   unpack 42 1 3674305645173,
   unpack 45 1 28037412423436,
   unpack 48 1 231128034914565,
   unpack 89 1 65569395590929042758444640,
   unpack 83 1 7726615775148689818238251,
   unpack 78 1 28275846657941845769239,
   unpack 75 1 30241172817155311011686,
   unpack 72 1 1012679937810675998538,
   unpack 69 1 457013669325293556239,
   unpack 66 1 12542675208856378460,
   unpack 64 1 14663087373030274344,
   unpack 62 1 787538054503914911,
   unpack 60 1 1011976476337427305,
   unpack 58 1 13286858551138202,
   unpack 57 1 122135045739493309,
   unpack 56 1 15549499499645658,
   unpack 54 1 16869043688661554,
   unpack 53 1 1252816222266539,
   unpack 52 1 4150641271862158,
   unpack 52 1 624522662547386,
   unpack 52 1 3707633681849435,
   unpack 52 1 946113493724841,
   unpack 52 1 3513915417049406,
   unpack 52 1 989087522559896,
   unpack 52 1 3443882014653647,
   unpack 51 1 137215259381714,
   unpack 51 1 1817288128039135,
   unpack 50 1 80683099870130,
   unpack 50 1 1117049273315794,
   unpack 51 1 246585963561788,
   unpack 53 1 7297179213634037,
   unpack 54 1 995665204502154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 29 70 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 29 70 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 29 70 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 29 70 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 29 70 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 29 70 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 29 70 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 29 70 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 29 70 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 29 70 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 29 70 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 29 70 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 29 70 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 29 70 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 29 70 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 29 70 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 29 70 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 29 70 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 29 70 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 29 70 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 29 70 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 29 70 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 29 70 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 29 70 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 29 70 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 29 70 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 29 70 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 29 70 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 29 70 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 29 70 d t 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 29 70 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29

end FermionOffset.Pt29s70

namespace FermionOffset.Pt29s71

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 131 1 2361129467683753853853498429727072845824

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 126 1 19043409706106363542656625205160645212,
   unpack 119 1 2660864879462696218913443364164312,
   unpack 114 1 18920647956837343889246095158674288,
   unpack 116 1 10297119651022131017744794465594939,
   unpack 108 1 259089654851354591735009814994001,
   unpack 105 1 1757744036133088446686231305106,
   unpack 111 1 68244656060710122779266778273577,
   unpack 106 1 75788050667441314012458961298328,
   unpack 98 1 301056346400805556293441861487,
   unpack 96 1 60033035956254014687950371499,
   unpack 109 1 62336837570891479464560274421701,
   unpack 102 1 712110224725340102060366042080,
   unpack 97 1 9874121878418098830865460239,
   unpack 91 1 269190459651556863425958461,
   unpack 89 1 54152047885027487002144424,
   unpack 103 1 94280498321280039618557337833,
   unpack 96 1 74207670850623042168527759338,
   unpack 94 1 4691362506324097529084421867,
   unpack 89 1 558692920610945759138311544,
   unpack 86 1 9334182652514585956269030,
   unpack 82 1 3935382053842333604854656,
   unpack 103 1 1383110365392967816954304014220,
   unpack 97 1 120046455609832571092743469574,
   unpack 92 1 942432517358251012708699388,
   unpack 86 1 14131883430702122514405603,
   unpack 85 1 9004575805580915769238183,
   unpack 78 1 47176998729281915708189,
   unpack 76 1 7947108334445068213721,
   unpack 99 1 88905134883950225975881082312,
   unpack 94 1 19244197127574203265867543794,
   unpack 89 1 101532488573320304977625506,
   unpack 85 1 30632391001717926833678376,
   unpack 81 1 162104818615800089945177,
   unpack 78 1 250714604963539923344285,
   unpack 75 1 28491984182882869766919,
   unpack 72 1 4419167983076316989243,
   unpack 98 1 79034175828382131244207926374,
   unpack 91 1 2189875107577272145656050419,
   unpack 87 1 29366913084377954067297032,
   unpack 83 1 7349564438372042585375565,
   unpack 80 1 260415593128719923755933,
   unpack 75 1 7135191565300695206617,
   unpack 72 1 742955737884894743508,
   unpack 67 1 2817299698951775521,
   unpack 68 1 51346525255027787649,
   unpack 95 1 7926188603441524003377099067,
   unpack 89 1 595169377258401340281842344,
   unpack 83 1 229801106176228069984800,
   unpack 82 1 3668869089878700868979387,
   unpack 73 1 7952800915540412310012,
   unpack 73 1 8781982090688740706683,
   unpack 68 1 290020691667538661677,
   unpack 66 1 64816240320177994197,
   unpack 65 1 3642473264291034128,
   unpack 62 1 3801305210755839572,
   unpack 94 1 4434987334043583451634221209,
   unpack 87 1 133849601113617349461956250,
   unpack 82 1 483035972533831229921377,
   unpack 78 1 268399289322872665969906,
   unpack 75 1 6020874381171431195541,
   unpack 70 1 102396367083189573340,
   unpack 67 1 7220347656955815794,
   unpack 63 1 6962937831453923013,
   unpack 64 1 3569330189036733346,
   unpack 57 1 26331898333365295,
   unpack 59 1 40742267987503328,
   unpack 91 1 99352700364488380699395820,
   unpack 86 1 61245306017482361562587533,
   unpack 80 1 963562877083599364427182,
   unpack 77 1 142851965604178542766385,
   unpack 72 1 3985684109557652772031,
   unpack 69 1 541750061855206935984,
   unpack 66 1 57139585336974242666,
   unpack 64 1 18066187044120715858,
   unpack 60 1 191984067768018666,
   unpack 59 1 563324447066999022,
   unpack 55 1 3100727831502917,
   unpack 55 1 31467629792871440,
   unpack 88 1 35679015460840451611644815,
   unpack 84 1 14994916640974109627844750,
   unpack 76 1 18519876626409402866591,
   unpack 71 1 2246109785808226724884,
   unpack 71 1 346560358477758981690,
   unpack 67 1 30737332311434264235,
   unpack 64 1 591123334388337699,
   unpack 59 1 436412315728365731,
   unpack 60 1 61373774283550043,
   unpack 54 1 16642318257804049,
   unpack 56 1 12188787700680188,
   unpack 48 1 59030481574538,
   unpack 51 1 191145893529861,
   unpack 87 1 8559425980561122679567027,
   unpack 82 1 3641756070739702854135798,
   unpack 76 1 73050279329306232358694,
   unpack 73 1 8201360227489488743411,
   unpack 68 1 230282153544268776530,
   unpack 66 1 59262474773667586938,
   unpack 62 1 3876552713391221569,
   unpack 61 1 1744753986228638849,
   unpack 57 1 2825180364707508,
   unpack 56 1 61121307385876585,
   unpack 53 1 2030569033824094,
   unpack 52 1 3841667735208205,
   unpack 46 1 54105886921483,
   unpack 47 1 137864961964530,
   unpack 87 1 18549350471781272549738387,
   unpack 79 1 33532233431176396928896,
   unpack 76 1 18007854607371458793366,
   unpack 68 1 255318061701704740299,
   unpack 68 1 41977097563315027039,
   unpack 63 1 1337036868441092239,
   unpack 60 1 69224873224894404,
   unpack 57 1 140742830560007198,
   unpack 57 1 25510611604836298,
   unpack 53 1 8788087358982884,
   unpack 53 1 1363078369348556,
   unpack 49 1 512235958321426,
   unpack 48 1 33378178284359,
   unpack 44 1 17240571919198,
   unpack 44 1 13642558295667,
   unpack 84 1 679154551019802748258698,
   unpack 76 1 17869145709733007073663,
   unpack 74 1 2777832692137849948693,
   unpack 69 1 581141746741170070893,
   unpack 66 1 13923433429937428143,
   unpack 60 1 975687703299730685,
   unpack 58 1 8343126229264901,
   unpack 57 1 124967170728731732,
   unpack 55 1 7464078981150708,
   unpack 54 1 14237174440960549,
   unpack 52 1 1109092500437638,
   unpack 49 1 550289527917610,
   unpack 47 1 4461885961550,
   unpack 44 1 15872276345518,
   unpack 43 1 6597545310341,
   unpack 43 1 7321909234228,
   unpack 81 1 286840257716831210349537,
   unpack 77 1 137918941388621981374545,
   unpack 73 1 1833186769200605533628,
   unpack 68 1 273202994702227892396,
   unpack 64 1 1570002011562401957,
   unpack 61 1 1864220389563440874,
   unpack 59 1 133926279328091727,
   unpack 55 1 35834039991429410,
   unpack 55 1 6982598397143659,
   unpack 53 1 7465605057406248,
   unpack 51 1 239853796426750,
   unpack 49 1 474319591396301,
   unpack 47 1 9036126483461,
   unpack 42 1 257845478873,
   unpack 43 1 1409799991492,
   unpack 41 1 25291364757,
   unpack 42 1 523343571259,
   unpack 83 1 1606559717871151768538214,
   unpack 77 1 118687321000345078249100,
   unpack 73 1 2108616696287501149439,
   unpack 66 1 71663012915060496112,
   unpack 64 1 4070073493306106895,
   unpack 61 1 2187084309629757891,
   unpack 58 1 37433005763314367,
   unpack 57 1 110410283456638093,
   unpack 54 1 896972689127383,
   unpack 53 1 7778710351149399,
   unpack 50 1 4971980268439,
   unpack 49 1 506244186468432,
   unpack 46 1 15649898517004,
   unpack 45 1 32153287996670,
   unpack 42 1 3328477034633,
   unpack 43 1 6925530908201,
   unpack 40 1 1079516673875,
   unpack 40 1 1007478218474,
   unpack 83 1 1477430307632738442368475,
   unpack 76 1 69963036329732880102704,
   unpack 72 1 370825373800714015122,
   unpack 64 1 16935344940783518304,
   unpack 64 1 1750363675590298369,
   unpack 59 1 450280268402680496,
   unpack 59 1 74939744694531799,
   unpack 56 1 70997883306896796,
   unpack 55 1 7570118483607034,
   unpack 52 1 4311987740684818,
   unpack 51 1 459075263571732,
   unpack 48 1 245898951020235,
   unpack 47 1 25154528448666,
   unpack 42 1 4010517850042,
   unpack 43 1 1524924478176,
   unpack 39 1 508871572059,
   unpack 42 1 1038250279669,
   unpack 37 1 29623037577,
   unpack 40 1 260586252979,
   unpack 80 1 155740354978651490304485,
   unpack 76 1 62041807273732978528621,
   unpack 71 1 173821414096177128251,
   unpack 66 1 57715207503354737027,
   unpack 61 1 117708816229028335,
   unpack 61 1 1832767195496167779,
   unpack 59 1 136821093662561573,
   unpack 56 1 69260313716534955,
   unpack 54 1 943016094232368,
   unpack 52 1 4450834428577903,
   unpack 50 1 156197990505807,
   unpack 48 1 257366671781074,
   unpack 45 1 6450995761101,
   unpack 44 1 15757367963982,
   unpack 37 1 23115014878,
   unpack 42 1 3488887456285,
   unpack 39 1 458081858434,
   unpack 40 1 825708281581,
   unpack 35 1 34310780931,
   unpack 39 1 429532114460,
   unpack 79 1 50166393025434496194031,
   unpack 75 1 35738899207379283643321,
   unpack 71 1 291209672415648630079,
   unpack 66 1 55917313358436435410,
   unpack 62 1 1040030364206375190,
   unpack 60 1 1083985062390707033,
   unpack 58 1 34187381534970251,
   unpack 56 1 64655424410886383,
   unpack 54 1 2089008841085479,
   unpack 52 1 3887360180916949,
   unpack 50 1 178227110523393,
   unpack 48 1 213774985620873,
   unpack 46 1 14324128263004,
   unpack 40 1 199853430745,
   unpack 42 1 329501164626,
   unpack 38 1 31194343523,
   unpack 41 1 318717800208,
   unpack 36 1 55401165496,
   unpack 39 1 63836066122,
   unpack 30 1 827452185,
   unpack 38 1 50636237045,
   unpack 80 1 192094216388763431944091,
   unpack 76 1 57523164264813234038490,
   unpack 71 1 349115240618897277882,
   unpack 66 1 56224139653360582144,
   unpack 62 1 934284197426384003,
   unpack 60 1 1028996286969190542,
   unpack 58 1 58434350798079007,
   unpack 56 1 55952366297664357,
   unpack 54 1 3685205145854827,
   unpack 52 1 3664804510398173,
   unpack 50 1 280966900298171,
   unpack 48 1 218622212047024,
   unpack 43 1 508755136808,
   unpack 44 1 15404137419556,
   unpack 36 1 57481083840,
   unpack 42 1 3660618323970,
   unpack 39 1 446544307558,
   unpack 40 1 887878347719,
   unpack 37 1 115589744891,
   unpack 39 1 434682806770,
   unpack 37 1 119642742844,
   unpack 38 1 228166724372,
   unpack 82 1 19573704674633285490688,
   unpack 76 1 57421928093855992452962,
   unpack 71 1 369499919091945304214,
   unpack 66 1 65723549733704669916,
   unpack 63 1 1380968447000056819,
   unpack 53 1 516449373916385,
   unpack 58 1 53114591592200511,
   unpack 55 1 28381027071073021,
   unpack 53 1 174619502307051,
   unpack 51 1 1949020657587129,
   unpack 49 1 28977416460407,
   unpack 46 1 69743453251972,
   unpack 46 1 17288075869363,
   unpack 41 1 338811029781,
   unpack 42 1 64527120064,
   unpack 39 1 127637567999,
   unpack 41 1 350719457550,
   unpack 37 1 33505200458,
   unpack 39 1 66521244311,
   unpack 38 1 42985721507,
   unpack 37 1 16378759269,
   unpack 36 1 1913150030,
   unpack 38 1 65305517235,
   unpack 82 1 256361562188281032219587,
   unpack 75 1 33046241461491365853181,
   unpack 70 1 182215419129953180358,
   unpack 67 1 123834963412352830864,
   unpack 63 1 551852276902593697,
   unpack 60 1 917891816912864067,
   unpack 55 1 524669144632933,
   unpack 55 1 29344908571952010,
   unpack 53 1 624408814750417,
   unpack 50 1 1024239869583121,
   unpack 48 1 9861557601616,
   unpack 47 1 124485387093008,
   unpack 44 1 14209523728323,
   unpack 44 1 14264023579931,
   unpack 41 1 1938736760761,
   unpack 41 1 1907780728837,
   unpack 39 1 534968065202,
   unpack 39 1 537042682042,
   unpack 38 1 36133368185,
   unpack 38 1 219092104701,
   unpack 35 1 839166089,
   unpack 36 1 16184244043,
   unpack 38 1 64887133276,
   unpack 35 1 30703372503,
   unpack 83 1 2195810780254549550952024,
   unpack 75 1 32011382834616481351775,
   unpack 70 1 24647244134038953371,
   unpack 67 1 132488512137306023272,
   unpack 62 1 1077587212567060921,
   unpack 59 1 476885938469191428,
   unpack 57 1 5109790908935369,
   unpack 55 1 33882420958132231,
   unpack 53 1 1292724358885827,
   unpack 50 1 1073987137273469,
   unpack 49 1 92407395077235,
   unpack 46 1 60917060830779,
   unpack 45 1 7768610794532,
   unpack 41 1 412496259718,
   unpack 42 1 949102028974,
   unpack 39 1 499552281787,
   unpack 41 1 144647255190,
   unpack 40 1 936733843966,
   unpack 40 1 254412851010,
   unpack 38 1 273382484631,
   unpack 38 1 26846311884,
   unpack 38 1 262665389791,
   unpack 39 1 95795856103,
   unpack 38 1 207241621007,
   unpack 33 1 1173994005,
   unpack 83 1 2190705365722037332470805,
   unpack 76 1 58574013147145714625622,
   unpack 71 1 318025016560530150919,
   unpack 68 1 229273923845963709045,
   unpack 63 1 1120691481994587829,
   unpack 60 1 1059486684476868086,
   unpack 58 1 19327812014277658,
   unpack 56 1 57050622478437024,
   unpack 54 1 4399834588911641,
   unpack 51 1 2203865840286179,
   unpack 49 1 62638258346210,
   unpack 47 1 114443518998251,
   unpack 45 1 8485227224656,
   unpack 42 1 4274231451493,
   unpack 40 1 957634620510,
   unpack 41 1 1912532933570,
   unpack 38 1 229621627391,
   unpack 40 1 989696393794,
   unpack 39 1 96592022526,
   unpack 38 1 219637730150,
   unpack 37 1 115844864062,
   unpack 36 1 2698654253,
   unpack 36 1 64285624747,
   unpack 38 1 209122706537,
   unpack 38 1 30536383120,
   unpack 39 1 462265466100,
   unpack 84 1 3987563889931060935349062,
   unpack 76 1 67911532549023941745543,
   unpack 71 1 572843406258719702824,
   unpack 68 1 284824354883198152656,
   unpack 65 1 8651087383021838065,
   unpack 62 1 3588107465608348478,
   unpack 59 1 117582811492747675,
   unpack 56 1 71288773022127575,
   unpack 54 1 40942671555270,
   unpack 52 1 3917618627793097,
   unpack 50 1 114103600258953,
   unpack 48 1 243612274253787,
   unpack 47 1 31075054937727,
   unpack 43 1 7423130429496,
   unpack 43 1 922179753626,
   unpack 40 1 5047607502,
   unpack 40 1 924989128092,
   unpack 41 1 408676504128,
   unpack 39 1 136157964144,
   unpack 40 1 1029855881846,
   unpack 38 1 12683758123,
   unpack 39 1 135384826321,
   unpack 35 1 6122280573,
   unpack 33 1 1871437510,
   unpack 38 1 30066020823,
   unpack 36 1 66525549454,
   unpack 40 1 138748694830,
   unpack 84 1 1250063702589843738643897,
   unpack 77 1 141560575266720747184895,
   unpack 72 1 351822728249392457881,
   unpack 70 1 962825573660172318918,
   unpack 66 1 6544942043726684888,
   unpack 64 1 14059248050628900442,
   unpack 61 1 561631964412747048,
   unpack 58 1 240899882626672283,
   unpack 56 1 16152533594662857,
   unpack 54 1 13839448478590239,
   unpack 52 1 1046920616339227,
   unpack 50 1 951444132474842,
   unpack 48 1 10204078800056,
   unpack 47 1 127059816390348,
   unpack 45 1 490098449347,
   unpack 44 1 14173378347156,
   unpack 41 1 1995311078283,
   unpack 42 1 280609542731,
   unpack 42 1 3838019362835,
   unpack 34 1 15512500851,
   unpack 42 1 925973621255,
   unpack 41 1 1960985085838,
   unpack 39 1 534410223425,
   unpack 42 1 1032082145926,
   unpack 38 1 14625113024,
   unpack 42 1 3408317423036,
   unpack 43 1 1983011549927,
   unpack 43 1 7824374696678,
   unpack 86 1 14170822052672624503009118,
   unpack 79 1 562461173306358907471453,
   unpack 75 1 713465596335750711762,
   unpack 72 1 4135710660475702382870,
   unpack 69 1 90747841749406584265,
   unpack 66 1 62299857511573460320,
   unpack 63 1 1575163965484692375,
   unpack 60 1 968326390565468345,
   unpack 58 1 61532596101520986,
   unpack 56 1 59323760278223686,
   unpack 54 1 2450273676158257,
   unpack 53 1 6805343071611783,
   unpack 52 1 1107068678368826,
   unpack 50 1 1036790057618164,
   unpack 49 1 82899805674374,
   unpack 48 1 247236461855807,
   unpack 48 1 59189822851461,
   unpack 48 1 215853994052354,
   unpack 48 1 57108036843741,
   unpack 48 1 229759601429041,
   unpack 48 1 54377736611894,
   unpack 48 1 223787556995526,
   unpack 48 1 63105041011064,
   unpack 47 1 135075932919050,
   unpack 47 1 15283196269367,
   unpack 47 1 139048046396646,
   unpack 48 1 23879865853011,
   unpack 49 1 461403865775780,
   unpack 50 1 221554792519236]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 29 71 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 29 71 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 29 71 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 29 71 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 29 71 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 29 71 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 29 71 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 29 71 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 29 71 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 29 71 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 29 71 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 29 71 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 29 71 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 29 71 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 29 71 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 29 71 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 29 71 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 29 71 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 29 71 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 29 71 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 29 71 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 29 71 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 29 71 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 29 71 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 29 71 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 29 71 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 29 71 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 29 71 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 29 71 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 29 71 d t 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 29 71 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29

end FermionOffset.Pt29s71

