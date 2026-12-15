import Binary73.Heavy71C.Comp38









namespace Binary73.Heavy71C

set_option maxHeartbeats 0
set_option maxRecDepth 100000


def lin (c0 c1 c2 c3 x : ℕ) : ℕ :=
  (if x.testBit 0 then c0 else 0) ^^^ (if x.testBit 1 then c1 else 0) ^^^
    (if x.testBit 2 then c2 else 0) ^^^ (if x.testBit 3 then c3 else 0)


def valid11 (m : ℕ) : Bool :=
  cnt m == 11 && !m.testBit 0 && (List.range 15).all (fun i => 5 ≤ ones m (i + 1))


def tab11 : List (ℕ × ℕ) :=
  [(8182, 63589), (8186, 59429), (8188, 55393), (12278, 43109), (12282, 47141), (12284, 51297),
   (14302, 63109), (14318, 57989), (14332, 54913), (15326, 42629), (15342, 45701), (15356, 50817),
   (15742, 32389), (15806, 27269), (15868, 24193), (15998, 11909), (16062, 14981), (16124, 20097),
   (16252, 28033), (16316, 27777), (16348, 58753), (16364, 58497), (16372, 59473), (16376, 59457),
   (20470, 39013), (20474, 51237), (20476, 47201), (22462, 63064), (22510, 57944), (22522, 54808),
   (23422, 32344), (23518, 27224), (23546, 24088), (23998, 42584), (24046, 45656), (24058, 50712),
   (24190, 11864), (24286, 14936), (24314, 19992), (24442, 27928), (24506, 58648), (24538, 27672),
   (24554, 58392), (24562, 59413), (24568, 59412), (26494, 30424), (26606, 25304), (26614, 22168),
   (27582, 65240), (27614, 60120), (27638, 56984), (28094, 44760), (28126, 47832), (28150, 52888),
   (28286, 9944), (28398, 13016), (28406, 18072), (28534, 26008), (28598, 60824), (28630, 60568),
   (28646, 25752), (28658, 43077), (28660, 43092), (29662, 38533), (29678, 49797), (29692, 46721),
   (30142, 38488), (30190, 49752), (30202, 46616), (30334, 5848), (30446, 17112), (30454, 13976),
   (30574, 25048), (30638, 57688), (30670, 57733), (30694, 25032), (30698, 57672), (30700, 57732),
   (31166, 40664), (31198, 51928), (31222, 48792), (31358, 7768), (31454, 19032), (31482, 15896),
   (31582, 26968), (31646, 59864), (31694, 42117), (31702, 59848), (31706, 26952), (31708, 42372),
   (31870, 7813), (31934, 19077), (31996, 16001), (32062, 27013), (32158, 44248), (32174, 42072),
   (32182, 44488), (32186, 42312), (32188, 27012), (32318, 11397), (32350, 11352), (32366, 9432),
   (32374, 9672), (32378, 11592), (32380, 11652), (32572, 31361), (32602, 31256), (32614, 29336),
   (32662, 64152), (32682, 61976), (32716, 62081), (32752, 63521), (36854, 51301), (36858, 38949),
   (36860, 43105), (38846, 32472), (38878, 27352), (38902, 24216), (39806, 63192), (39918, 58072),
   (39926, 54936), (40318, 42712), (40430, 45784), (40438, 50840), (40638, 11992), (40670, 15064),
   (40694, 20120), (40822, 58776), (40886, 28056), (40918, 27800), (40934, 58520), (40946, 59461),
   (40948, 59476), (42878, 65112), (42974, 59992), (43002, 56856), (43966, 30296), (44014, 25176),
   (44026, 22040), (44414, 44632), (44510, 47704), (44538, 52760), (44734, 9816), (44782, 12888),
   (44794, 17944), (44922, 60696), (44986, 25880), (45018, 60440), (45034, 25624), (45042, 43029),
   (45048, 43028), (46046, 50821), (46062, 37509), (46076, 42625), (46462, 40536), (46558, 51800),
   (46586, 48664), (46782, 7896), (46814, 19160), (46838, 16024), (46942, 59736), (47006, 27096),
   (47054, 58501), (47062, 27080), (47066, 59720), (47068, 58756), (47486, 38616), (47598, 49880),
   (47606, 46744), (47806, 5720), (47854, 16984), (47866, 13848), (47982, 57816), (48046, 24920),
   (48078, 41349), (48102, 57800), (48106, 24904), (48108, 41348), (48254, 20101), (48318, 6789),
   (48380, 11905), (48446, 27781), (48478, 44120), (48494, 42200), (48502, 42440), (48506, 44360),
   (48508, 28036), (48702, 10629), (48798, 11480), (48814, 9304), (48822, 11720), (48826, 9544),
   (48828, 10628), (48956, 27265), (48986, 64024), (48998, 62104), (49046, 31384), (49066, 29208),
   (49100, 57985), (49136, 59425), (51070, 65157), (51134, 60037), (51196, 56961), (52094, 44677),
   (52158, 47749), (52220, 52865), (52702, 30341), (52718, 25221), (52732, 22145), (52958, 9861),
   (52974, 12933), (52988, 18049), (53116, 60801), (53180, 60545), (53212, 25985), (53228, 25729),
   (53236, 43089), (53240, 43073), (54142, 40581), (54206, 51845), (54268, 48769), (54718, 50776),
   (54766, 37464), (54778, 42520), (54974, 20184), (55006, 6872), (55030, 11928), (55102, 59781),
   (55198, 27864), (55214, 58456), (55222, 28104), (55226, 58696), (55228, 59780), (55678, 50904),
   (55790, 37592), (55798, 42648), (55934, 20056), (56030, 6744), (56058, 11800), (56126, 44165),
   (56158, 27736), (56174, 58584), (56182, 58824), (56186, 27976), (56188, 44420), (56542, 5765),
   (56558, 17029), (56572, 13953), (56686, 41432), (56750, 41304), (56782, 24965), (56806, 41416),
   (56810, 41288), (56812, 24964), (56926, 10584), (56990, 10712), (57038, 9349), (57046, 10696),
   (57050, 10568), (57052, 9604), (57148, 64129), (57178, 27160), (57190, 58008), (57238, 27288),
   (57258, 57880), (57292, 29313), (57328, 55329), (58238, 52869), (58302, 39557), (58364, 44673),
   (58750, 52824), (58846, 39512), (58874, 44568), (59006, 18136), (59118, 4824), (59126, 9880),
   (59198, 60549), (59230, 60504), (59246, 25816), (59254, 26056), (59258, 60744), (59260, 60804),
   (59838, 52952), (59870, 39640), (59894, 44696), (60094, 18008), (60142, 4696), (60154, 9752),
   (60222, 43397), (60318, 60632), (60334, 25688), (60342, 60872), (60346, 25928), (60348, 43396),
   (60638, 18053), (60654, 4741), (60668, 9857), (60766, 43352), (60830, 43480), (60878, 25733),
   (60886, 43464), (60890, 43336), (60892, 25988), (61038, 8664), (61102, 8536), (61134, 8581),
   (61158, 8648), (61162, 8520), (61164, 8580), (61244, 60033), (61274, 59928), (61286, 25240),
   (61334, 60056), (61354, 25112), (61388, 25217), (61424, 51233), (61942, 30821), (61946, 26661),
   (61948, 22625), (62198, 10341), (62202, 14373), (62204, 18529), (62332, 44417), (62396, 44161),
   (62428, 42369), (62444, 42113), (62452, 26705), (62456, 26689), (62710, 6245), (62714, 18469),
   (62716, 14433), (62842, 44312), (62906, 42264), (62938, 44056), (62954, 42008), (62962, 26645),
   (62968, 26644), (63094, 9624), (63158, 11672), (63190, 11416), (63206, 9368), (63218, 10309),
   (63220, 10324), (63292, 55937), (63322, 55832), (63334, 21144), (63382, 23192), (63402, 53784),
   (63436, 53889), (63472, 30753), (63734, 18533), (63738, 6181), (63740, 10337), (63862, 42392),
   (63926, 44440), (63958, 44184), (63974, 42136), (63986, 26693), (63988, 26708), (64122, 11544),
   (64186, 9496), (64218, 11288), (64234, 9240), (64242, 10261), (64248, 10260), (64316, 51841),
   (64346, 23064), (64358, 53912), (64406, 55960), (64426, 21016), (64460, 49793), (64496, 26657),
   (64636, 11649), (64700, 11393), (64732, 9601), (64748, 9345), (64756, 10321), (64760, 10305),
   (64828, 23169), (64858, 51736), (64870, 49816), (64918, 51864), (64938, 49688), (64972, 21121),
   (65008, 22561), (65084, 19073), (65114, 18968), (65126, 17048), (65174, 19096), (65194, 16920),
   (65228, 17025), (65264, 18465), (65302, 34661), (65306, 34341), (65308, 34145), (65318, 33381),
   (65322, 33573), (65324, 33889), (65332, 34385), (65336, 34369), (65350, 33125), (65354, 33829),
   (65356, 33633), (65362, 34325), (65368, 34324), (65378, 33349), (65380, 33364), (65392, 34593),
   (65414, 33893), (65418, 33061), (65420, 33377), (65426, 34373), (65428, 34388), (65442, 33301),
   (65448, 33300), (65456, 34337), (65476, 33361), (65480, 33345), (65488, 34081), (65504, 33825)]

def wit11 (m : ℕ) : ℕ := (tab11.lookup m).getD 0


def okWit (m w : ℕ) : Bool :=
  (List.range 15).all (fun i => lin (w % 16) (w / 16 % 16) (w / 256 % 16) (w / 4096) (i + 1) != 0) &&
  (List.range 16).all (fun x =>
    R0m.testBit (lin (w % 16) (w / 16 % 16) (w / 256 % 16) (w / 4096) x) == m.testBit x)

def chk11 (m : ℕ) : Bool := !valid11 m || okWit m (wit11 m)

def chunk11 (k : ℕ) : Bool := (List.range 1024).all (fun lo => chk11 (k * 1024 + lo))


def onesSh (m τ y : ℕ) : ℕ :=
  (List.range 16).countP (fun x => m.testBit (x ^^^ τ) && par4 (x &&& y))

def tauOK (m τ : ℕ) : Bool := r5.all (fun y => onesSh m τ y == 5)

def chkTau (m : ℕ) : Bool := !(cnt m == 9 && singleB m) || (List.range 16).any (tauOK m)

def chunkTau (k : ℕ) : Bool := (List.range 1024).all (fun lo => chkTau (k * 1024 + lo))


def fl (b : Bool) (n c : ℕ) : ℕ := if b then n - c else c


def wform (al be : Bool) (mA mB mC y : ℕ) : ℕ :=
  r y + fl (al ^^ be) 9 (ones mA y) + fl al 9 (ones mB y) + fl be 9 (ones mC y)

def tops : List (Bool × Bool) := [(false, false), (true, false), (false, true), (true, true)]

def allGE (mA mB mC : ℕ) : Bool :=
  (List.range 16).all fun y => tops.all fun p =>
    (y == 0 && !p.1 && !p.2) || decide (18 ≤ wform p.1 p.2 mA mB mC y)

def has32 (mA mB mC : ℕ) : Bool :=
  (List.range 16).any fun y => tops.any fun p => wform p.1 p.2 mA mB mC y == 32

def tri (mA : ℕ) : Bool :=
  LstarM.all fun mB => LstarM.all fun mC => !allGE mA mB mC || has32 mA mB mC

private theorem chunk11_0 : chunk11 0 = true := by decide +kernel
private theorem chunk11_1 : chunk11 1 = true := by decide +kernel
private theorem chunk11_2 : chunk11 2 = true := by decide +kernel
private theorem chunk11_3 : chunk11 3 = true := by decide +kernel
private theorem chunk11_4 : chunk11 4 = true := by decide +kernel
private theorem chunk11_5 : chunk11 5 = true := by decide +kernel
private theorem chunk11_6 : chunk11 6 = true := by decide +kernel
private theorem chunk11_7 : chunk11 7 = true := by decide +kernel
private theorem chunk11_8 : chunk11 8 = true := by decide +kernel
private theorem chunk11_9 : chunk11 9 = true := by decide +kernel
private theorem chunk11_10 : chunk11 10 = true := by decide +kernel
private theorem chunk11_11 : chunk11 11 = true := by decide +kernel
private theorem chunk11_12 : chunk11 12 = true := by decide +kernel
private theorem chunk11_13 : chunk11 13 = true := by decide +kernel
private theorem chunk11_14 : chunk11 14 = true := by decide +kernel
private theorem chunk11_15 : chunk11 15 = true := by decide +kernel
private theorem chunk11_16 : chunk11 16 = true := by decide +kernel
private theorem chunk11_17 : chunk11 17 = true := by decide +kernel
private theorem chunk11_18 : chunk11 18 = true := by decide +kernel
private theorem chunk11_19 : chunk11 19 = true := by decide +kernel
private theorem chunk11_20 : chunk11 20 = true := by decide +kernel
private theorem chunk11_21 : chunk11 21 = true := by decide +kernel
private theorem chunk11_22 : chunk11 22 = true := by decide +kernel
private theorem chunk11_23 : chunk11 23 = true := by decide +kernel
private theorem chunk11_24 : chunk11 24 = true := by decide +kernel
private theorem chunk11_25 : chunk11 25 = true := by decide +kernel
private theorem chunk11_26 : chunk11 26 = true := by decide +kernel
private theorem chunk11_27 : chunk11 27 = true := by decide +kernel
private theorem chunk11_28 : chunk11 28 = true := by decide +kernel
private theorem chunk11_29 : chunk11 29 = true := by decide +kernel
private theorem chunk11_30 : chunk11 30 = true := by decide +kernel
private theorem chunk11_31 : chunk11 31 = true := by decide +kernel
private theorem chunk11_32 : chunk11 32 = true := by decide +kernel
private theorem chunk11_33 : chunk11 33 = true := by decide +kernel
private theorem chunk11_34 : chunk11 34 = true := by decide +kernel
private theorem chunk11_35 : chunk11 35 = true := by decide +kernel
private theorem chunk11_36 : chunk11 36 = true := by decide +kernel
private theorem chunk11_37 : chunk11 37 = true := by decide +kernel
private theorem chunk11_38 : chunk11 38 = true := by decide +kernel
private theorem chunk11_39 : chunk11 39 = true := by decide +kernel
private theorem chunk11_40 : chunk11 40 = true := by decide +kernel
private theorem chunk11_41 : chunk11 41 = true := by decide +kernel
private theorem chunk11_42 : chunk11 42 = true := by decide +kernel
private theorem chunk11_43 : chunk11 43 = true := by decide +kernel
private theorem chunk11_44 : chunk11 44 = true := by decide +kernel
private theorem chunk11_45 : chunk11 45 = true := by decide +kernel
private theorem chunk11_46 : chunk11 46 = true := by decide +kernel
private theorem chunk11_47 : chunk11 47 = true := by decide +kernel
private theorem chunk11_48 : chunk11 48 = true := by decide +kernel
private theorem chunk11_49 : chunk11 49 = true := by decide +kernel
private theorem chunk11_50 : chunk11 50 = true := by decide +kernel
private theorem chunk11_51 : chunk11 51 = true := by decide +kernel
private theorem chunk11_52 : chunk11 52 = true := by decide +kernel
private theorem chunk11_53 : chunk11 53 = true := by decide +kernel
private theorem chunk11_54 : chunk11 54 = true := by decide +kernel
private theorem chunk11_55 : chunk11 55 = true := by decide +kernel
private theorem chunk11_56 : chunk11 56 = true := by decide +kernel
private theorem chunk11_57 : chunk11 57 = true := by decide +kernel
private theorem chunk11_58 : chunk11 58 = true := by decide +kernel
private theorem chunk11_59 : chunk11 59 = true := by decide +kernel
private theorem chunk11_60 : chunk11 60 = true := by decide +kernel
private theorem chunk11_61 : chunk11 61 = true := by decide +kernel
private theorem chunk11_62 : chunk11 62 = true := by decide +kernel
private theorem chunk11_63 : chunk11 63 = true := by decide +kernel
private theorem chunkTau_0 : chunkTau 0 = true := by decide +kernel
private theorem chunkTau_1 : chunkTau 1 = true := by decide +kernel
private theorem chunkTau_2 : chunkTau 2 = true := by decide +kernel
private theorem chunkTau_3 : chunkTau 3 = true := by decide +kernel
private theorem chunkTau_4 : chunkTau 4 = true := by decide +kernel
private theorem chunkTau_5 : chunkTau 5 = true := by decide +kernel
private theorem chunkTau_6 : chunkTau 6 = true := by decide +kernel
private theorem chunkTau_7 : chunkTau 7 = true := by decide +kernel
private theorem chunkTau_8 : chunkTau 8 = true := by decide +kernel
private theorem chunkTau_9 : chunkTau 9 = true := by decide +kernel
private theorem chunkTau_10 : chunkTau 10 = true := by decide +kernel
private theorem chunkTau_11 : chunkTau 11 = true := by decide +kernel
private theorem chunkTau_12 : chunkTau 12 = true := by decide +kernel
private theorem chunkTau_13 : chunkTau 13 = true := by decide +kernel
private theorem chunkTau_14 : chunkTau 14 = true := by decide +kernel
private theorem chunkTau_15 : chunkTau 15 = true := by decide +kernel
private theorem chunkTau_16 : chunkTau 16 = true := by decide +kernel
private theorem chunkTau_17 : chunkTau 17 = true := by decide +kernel
private theorem chunkTau_18 : chunkTau 18 = true := by decide +kernel
private theorem chunkTau_19 : chunkTau 19 = true := by decide +kernel
private theorem chunkTau_20 : chunkTau 20 = true := by decide +kernel
private theorem chunkTau_21 : chunkTau 21 = true := by decide +kernel
private theorem chunkTau_22 : chunkTau 22 = true := by decide +kernel
private theorem chunkTau_23 : chunkTau 23 = true := by decide +kernel
private theorem chunkTau_24 : chunkTau 24 = true := by decide +kernel
private theorem chunkTau_25 : chunkTau 25 = true := by decide +kernel
private theorem chunkTau_26 : chunkTau 26 = true := by decide +kernel
private theorem chunkTau_27 : chunkTau 27 = true := by decide +kernel
private theorem chunkTau_28 : chunkTau 28 = true := by decide +kernel
private theorem chunkTau_29 : chunkTau 29 = true := by decide +kernel
private theorem chunkTau_30 : chunkTau 30 = true := by decide +kernel
private theorem chunkTau_31 : chunkTau 31 = true := by decide +kernel
private theorem chunkTau_32 : chunkTau 32 = true := by decide +kernel
private theorem chunkTau_33 : chunkTau 33 = true := by decide +kernel
private theorem chunkTau_34 : chunkTau 34 = true := by decide +kernel
private theorem chunkTau_35 : chunkTau 35 = true := by decide +kernel
private theorem chunkTau_36 : chunkTau 36 = true := by decide +kernel
private theorem chunkTau_37 : chunkTau 37 = true := by decide +kernel
private theorem chunkTau_38 : chunkTau 38 = true := by decide +kernel
private theorem chunkTau_39 : chunkTau 39 = true := by decide +kernel
private theorem chunkTau_40 : chunkTau 40 = true := by decide +kernel
private theorem chunkTau_41 : chunkTau 41 = true := by decide +kernel
private theorem chunkTau_42 : chunkTau 42 = true := by decide +kernel
private theorem chunkTau_43 : chunkTau 43 = true := by decide +kernel
private theorem chunkTau_44 : chunkTau 44 = true := by decide +kernel
private theorem chunkTau_45 : chunkTau 45 = true := by decide +kernel
private theorem chunkTau_46 : chunkTau 46 = true := by decide +kernel
private theorem chunkTau_47 : chunkTau 47 = true := by decide +kernel
private theorem chunkTau_48 : chunkTau 48 = true := by decide +kernel
private theorem chunkTau_49 : chunkTau 49 = true := by decide +kernel
private theorem chunkTau_50 : chunkTau 50 = true := by decide +kernel
private theorem chunkTau_51 : chunkTau 51 = true := by decide +kernel
private theorem chunkTau_52 : chunkTau 52 = true := by decide +kernel
private theorem chunkTau_53 : chunkTau 53 = true := by decide +kernel
private theorem chunkTau_54 : chunkTau 54 = true := by decide +kernel
private theorem chunkTau_55 : chunkTau 55 = true := by decide +kernel
private theorem chunkTau_56 : chunkTau 56 = true := by decide +kernel
private theorem chunkTau_57 : chunkTau 57 = true := by decide +kernel
private theorem chunkTau_58 : chunkTau 58 = true := by decide +kernel
private theorem chunkTau_59 : chunkTau 59 = true := by decide +kernel
private theorem chunkTau_60 : chunkTau 60 = true := by decide +kernel
private theorem chunkTau_61 : chunkTau 61 = true := by decide +kernel
private theorem chunkTau_62 : chunkTau 62 = true := by decide +kernel
private theorem chunkTau_63 : chunkTau 63 = true := by decide +kernel

theorem chk11_all (m : ℕ) (hm : m < 65536) : chk11 m = true := by
  have h : chunk11 (m / 1024) = true := by
    have hk : m / 1024 < 64 := by omega
    interval_cases (m / 1024)
    · exact chunk11_0
    · exact chunk11_1
    · exact chunk11_2
    · exact chunk11_3
    · exact chunk11_4
    · exact chunk11_5
    · exact chunk11_6
    · exact chunk11_7
    · exact chunk11_8
    · exact chunk11_9
    · exact chunk11_10
    · exact chunk11_11
    · exact chunk11_12
    · exact chunk11_13
    · exact chunk11_14
    · exact chunk11_15
    · exact chunk11_16
    · exact chunk11_17
    · exact chunk11_18
    · exact chunk11_19
    · exact chunk11_20
    · exact chunk11_21
    · exact chunk11_22
    · exact chunk11_23
    · exact chunk11_24
    · exact chunk11_25
    · exact chunk11_26
    · exact chunk11_27
    · exact chunk11_28
    · exact chunk11_29
    · exact chunk11_30
    · exact chunk11_31
    · exact chunk11_32
    · exact chunk11_33
    · exact chunk11_34
    · exact chunk11_35
    · exact chunk11_36
    · exact chunk11_37
    · exact chunk11_38
    · exact chunk11_39
    · exact chunk11_40
    · exact chunk11_41
    · exact chunk11_42
    · exact chunk11_43
    · exact chunk11_44
    · exact chunk11_45
    · exact chunk11_46
    · exact chunk11_47
    · exact chunk11_48
    · exact chunk11_49
    · exact chunk11_50
    · exact chunk11_51
    · exact chunk11_52
    · exact chunk11_53
    · exact chunk11_54
    · exact chunk11_55
    · exact chunk11_56
    · exact chunk11_57
    · exact chunk11_58
    · exact chunk11_59
    · exact chunk11_60
    · exact chunk11_61
    · exact chunk11_62
    · exact chunk11_63
  unfold chunk11 at h
  rw [List.all_eq_true] at h
  have := h (m % 1024) (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
  rwa [Nat.div_add_mod' m 1024] at this

theorem chkTau_all (m : ℕ) (hm : m < 65536) : chkTau m = true := by
  have h : chunkTau (m / 1024) = true := by
    have hk : m / 1024 < 64 := by omega
    interval_cases (m / 1024)
    · exact chunkTau_0
    · exact chunkTau_1
    · exact chunkTau_2
    · exact chunkTau_3
    · exact chunkTau_4
    · exact chunkTau_5
    · exact chunkTau_6
    · exact chunkTau_7
    · exact chunkTau_8
    · exact chunkTau_9
    · exact chunkTau_10
    · exact chunkTau_11
    · exact chunkTau_12
    · exact chunkTau_13
    · exact chunkTau_14
    · exact chunkTau_15
    · exact chunkTau_16
    · exact chunkTau_17
    · exact chunkTau_18
    · exact chunkTau_19
    · exact chunkTau_20
    · exact chunkTau_21
    · exact chunkTau_22
    · exact chunkTau_23
    · exact chunkTau_24
    · exact chunkTau_25
    · exact chunkTau_26
    · exact chunkTau_27
    · exact chunkTau_28
    · exact chunkTau_29
    · exact chunkTau_30
    · exact chunkTau_31
    · exact chunkTau_32
    · exact chunkTau_33
    · exact chunkTau_34
    · exact chunkTau_35
    · exact chunkTau_36
    · exact chunkTau_37
    · exact chunkTau_38
    · exact chunkTau_39
    · exact chunkTau_40
    · exact chunkTau_41
    · exact chunkTau_42
    · exact chunkTau_43
    · exact chunkTau_44
    · exact chunkTau_45
    · exact chunkTau_46
    · exact chunkTau_47
    · exact chunkTau_48
    · exact chunkTau_49
    · exact chunkTau_50
    · exact chunkTau_51
    · exact chunkTau_52
    · exact chunkTau_53
    · exact chunkTau_54
    · exact chunkTau_55
    · exact chunkTau_56
    · exact chunkTau_57
    · exact chunkTau_58
    · exact chunkTau_59
    · exact chunkTau_60
    · exact chunkTau_61
    · exact chunkTau_62
    · exact chunkTau_63
  unfold chunkTau at h
  rw [List.all_eq_true] at h
  have := h (m % 1024) (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
  rwa [Nat.div_add_mod' m 1024] at this

theorem tri_all : LstarM.all tri = true := by decide +kernel

end Binary73.Heavy71C

#print axioms Binary73.Heavy71C.chk11_all
#print axioms Binary73.Heavy71C.chkTau_all
#print axioms Binary73.Heavy71C.tri_all
