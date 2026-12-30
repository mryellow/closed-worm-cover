module

public import TwoCuts.Certificate.Part0
public import TwoCuts.Certificate.Part1
public import TwoCuts.Certificate.Part2
public import TwoCuts.Certificate.Part3
public import TwoCuts.Certificate.Part4
public import TwoCuts.Certificate.Part5
public import TwoCuts.Certificate.Part6
public import TwoCuts.Certificate.Part7
public import TwoCuts.Certificate.Part8
public import TwoCuts.Certificate.Part9
public import TwoCuts.Certificate.Part10
public import TwoCuts.Certificate.Part11
public import TwoCuts.Certificate.Part12
public import TwoCuts.Certificate.Part13
public import TwoCuts.Certificate.Part14
public import TwoCuts.Certificate.Part15
public import TwoCuts.Certificate.Part16
public import TwoCuts.Certificate.Part17
public import TwoCuts.Certificate.Part18
public import TwoCuts.Certificate.Part19
public import TwoCuts.Certificate.Part20
public import TwoCuts.Certificate.Part21
public import TwoCuts.Certificate.Part22
public import TwoCuts.Certificate.Part23
public import TwoCuts.Certificate.Part24
public import TwoCuts.Certificate.Part25
public import TwoCuts.Certificate.Part26
public import TwoCuts.Certificate.Part27
public import TwoCuts.Certificate.Part28
public import TwoCuts.Certificate.Part29
public import TwoCuts.Certificate.Part30
public import TwoCuts.Certificate.Part31
public import TwoCuts.Certificate.Part32
public import TwoCuts.Certificate.Part33
public import TwoCuts.Certificate.Part34
public import TwoCuts.Certificate.Part35
public import TwoCuts.Certificate.Part36
public import TwoCuts.Certificate.Part37
public import TwoCuts.Certificate.Part38
public import TwoCuts.Certificate.Part39
public import TwoCuts.Certificate.Part40
public import TwoCuts.Certificate.Part41
public import TwoCuts.Certificate.Part42
public import TwoCuts.Certificate.Part43
public import TwoCuts.Certificate.Part44
public import TwoCuts.Certificate.Part45
public import TwoCuts.Certificate.Part46
public import TwoCuts.Certificate.Part47

@[expose] public section

/-! Written by `certificate_two_cuts.py`. -/

namespace TwoCuts

set_option maxRecDepth 100000

/-- The empty path is closed. -/
theorem root_closed : Closed [] :=
 (close_turn 0 false
 (close_start false _)
 (close_turn 0 true
 (close_start true _)
 (close_turn 240 true
 (close_turn 144 true
 (close_turn 80 true
 part0
 part1
 part2
 part3
 part4
 part5)
 (close_turn 192 true
 (close_turn 832 false
 (close_turn 848 false
 (close_turn 880 false
 (close_turn 1056 false
 part6
 (close_turn 896 false
 (close_turn 912 false
 part7
 part8
 part9
 part10
 part11
 part12)
 (close_turn 176 true
 part13
 part14
 part15
 part16
 part17
 part18)
 part19
 part20
 part21
 part22)
 part23
 part24
 part25
 part26)
 part27
 part28
 part29
 part30
 part31)
 part32
 part33
 part34
 part35
 part36)
 part37
 part38
 part39
 part40
 part41)
 (close_turn 880 false
 (close_turn 912 false
 (close_turn 944 false
 (close_turn 976 false
 part42
 (close_turn 224 true
 (close_turn 1120 false
 part43
 part44
 part45
 part46
 part47
 part48)
 (close_turn 960 false
 part49
 (close_turn 950 false
 part50
 (close_turn 235 true
 (close_turn 231 true
 part51
 part52
 part53
 part54
 part55
 part56)
 part57
 part58
 part59
 part60
 part61)
 part62
 part63
 part64
 part65)
 part66
 part67
 part68
 part69)
 part70
 part71
 part72
 part73)
 part74
 part75
 part76
 part77)
 (close_turn 224 true
 (close_turn 928 false
 (close_turn 208 true
 part78
 (close_turn 218 true
 (close_turn 933 false
 (close_turn 937 false
 part79
 part80
 part81
 part82
 part83
 part84)
 (close_turn 214 true
 part85
 (close_turn 930 false
 part86
 part87
 part88
 part89
 part90
 part91)
 part92
 part93
 part94
 part95)
 part96
 part97
 part98
 part99)
 (close_turn 933 false
 (close_turn 937 false
 (close_turn 940 false
 part100
 part101
 part102
 part103
 part104
 part105)
 (close_turn 222 true
 part106
 part107
 part108
 part109
 part110
 part111)
 part112
 part113
 part114
 part115)
 (close_turn 222 true
 (close_turn 930 false
 part116
 part117
 part118
 part119
 part120
 part121)
 part122
 part123
 part124
 part125
 part126)
 part127
 part128
 part129
 part130)
 part131
 part132
 part133
 part134)
 part135
 part136
 part137
 part138)
 (close_turn 208 true
 (close_turn 202 true
 part139
 (close_turn 917 false
 (close_turn 921 false
 part140
 part141
 part142
 part143
 part144
 part145)
 part146
 part147
 part148
 part149
 part150)
 part151
 part152
 part153
 part154)
 (close_turn 218 true
 (close_turn 918 false
 (close_turn 922 false
 (close_turn 214 true
 (close_turn 212 true
 part155
 part156
 part157
 part158
 part159
 part160)
 part161
 part162
 part163
 part164
 part165)
 (close_turn 214 true
 part166
 part167
 part168
 part169
 part170
 part171)
 part172
 part173
 part174
 part175)
 (close_turn 214 true
 part176
 part177
 part178
 part179
 part180
 part181)
 part182
 part183
 part184
 part185)
 (close_turn 918 false
 (close_turn 922 false
 (close_turn 222 true
 part186
 part187
 part188
 part189
 part190
 part191)
 part192
 part193
 part194
 part195
 part196)
 part197
 part198
 part199
 part200
 part201)
 part202
 part203
 part204
 part205)
 part206
 part207
 part208
 part209)
 part210
 part211
 part212
 part213)
 (close_turn 928 false
 (close_turn 234 true
 (close_turn 934 false
 (close_turn 938 false
 (close_turn 230 true
 (close_turn 228 true
 part214
 part215
 part216
 part217
 part218
 part219)
 part220
 part221
 part222
 part223
 part224)
 (close_turn 230 true
 part225
 part226
 part227
 part228
 part229
 part230)
 part231
 part232
 part233
 part234)
 (close_turn 230 true
 (close_turn 930 false
 part235
 part236
 part237
 part238
 part239
 part240)
 part241
 part242
 part243
 part244
 part245)
 part246
 part247
 part248
 part249)
 (close_turn 934 false
 (close_turn 938 false
 part250
 part251
 part252
 part253
 part254
 part255)
 part256
 part257
 part258
 part259
 part260)
 part261
 part262
 part263
 part264)
 (close_turn 233 true
 (close_turn 918 false
 (close_turn 922 false
 (close_turn 229 true
 part265
 part266
 part267
 part268
 part269
 part270)
 part271
 part272
 part273
 part274
 part275)
 part276
 part277
 part278
 part279
 part280)
 part281
 part282
 part283
 part284
 part285)
 part286
 part287
 part288
 part289)
 part290
 part291
 part292
 part293)
 part294
 part295
 part296
 part297)
 (close_turn 896 false
 (close_turn 208 true
 (close_turn 902 false
 (close_turn 202 true
 part298
 part299
 part300
 part301
 part302
 part303)
 part304
 part305
 part306
 part307
 part308)
 (close_turn 224 true
 (close_turn 903 false
 (close_turn 218 true
 (close_turn 214 true
 part309
 part310
 part311
 part312
 part313
 part314)
 part315
 part316
 part317
 part318
 part319)
 part320
 part321
 part322
 part323
 part324)
 part325
 part326
 part327
 part328
 part329)
 part330
 part331
 part332
 part333)
 (close_turn 208 true
 part334
 part335
 part336
 part337
 part338
 part339)
 part340
 part341
 part342
 part343)
 part344
 part345
 part346
 part347)
 part348
 part349
 part350
 part351
 part352)
 part353
 part354
 part355
 part356)
 part357
 part358
 part359
 part360)
 (close_turn 368 true
 (close_turn 976 false
 (close_turn 1024 false
 part361
 (close_turn 288 true
 part362
 part363
 part364
 part365
 part366
 part367)
 part368
 part369
 part370
 part371)
 (close_turn 272 true
 (close_turn 944 false
 (close_turn 256 true
 (close_turn 960 false
 part372
 (close_turn 950 false
 (close_turn 250 true
 part373
 part374
 part375
 part376
 part377
 part378)
 part379
 part380
 part381
 part382
 part383)
 part384
 part385
 part386
 part387)
 (close_turn 960 false
 part388
 part389
 part390
 part391
 part392
 part393)
 part394
 part395
 part396
 part397)
 (close_turn 256 true
 (close_turn 928 false
 (close_turn 935 false
 (close_turn 250 true
 part398
 part399
 part400
 part401
 part402
 part403)
 part404
 part405
 part406
 part407
 part408)
 part409
 part410
 part411
 part412
 part413)
 part414
 part415
 part416
 part417
 part418)
 part419
 part420
 part421
 part422)
 part423
 part424
 part425
 part426
 part427)
 part428
 part429
 part430
 part431)
 part432
 part433
 part434
 part435
 part436)
 part437
 part438
 part439
 part440)
 (close_turn 976 false
 (close_turn 1024 false
 part441
 (close_turn 128 true
 part442
 (close_turn 272 true
 (close_turn 256 true
 part443
 part444
 part445
 part446
 part447
 part448)
 part449
 part450
 part451
 part452
 part453)
 part454
 part455
 part456
 part457)
 part458
 part459
 part460
 part461)
 (close_turn 224 true
 (close_turn 928 false
 (close_turn 64 true
 part462
 (close_turn 208 true
 (close_turn 944 false
 part463
 part464
 part465
 part466
 part467
 part468)
 (close_turn 944 false
 part469
 (close_turn 934 false
 (close_turn 219 true
 (close_turn 215 true
 part470
 part471
 part472
 part473
 part474
 part475)
 (close_turn 939 false
 part476
 part477
 part478
 part479
 part480
 part481)
 part482
 part483
 part484
 part485)
 part486
 part487
 part488
 part489
 part490)
 part491
 part492
 part493
 part494)
 part495
 part496
 part497
 part498)
 part499
 part500
 part501
 part502)
 (close_turn 208 true
 (close_turn 192 true
 (close_turn 912 false
 part503
 part504
 part505
 part506
 part507
 part508)
 part509
 part510
 part511
 part512
 part513)
 part514
 part515
 part516
 part517
 part518)
 part519
 part520
 part521
 part522)
 (close_turn 960 false
 (close_turn 256 true
 (close_turn 240 true
 part523
 (close_turn 250 true
 part524
 part525
 part526
 part527
 part528
 part529)
 part530
 part531
 part532
 part533)
 part534
 part535
 part536
 part537
 part538)
 (close_turn 240 true
 (close_turn 944 false
 (close_turn 234 true
 (close_turn 949 false
 (close_turn 953 false
 part539
 part540
 part541
 part542
 part543
 part544)
 (close_turn 230 true
 part545
 part546
 part547
 part548
 part549
 part550)
 part551
 part552
 part553
 part554)
 (close_turn 952 false
 part555
 part556
 part557
 part558
 part559
 part560)
 part561
 part562
 part563
 part564)
 part565
 part566
 part567
 part568
 part569)
 part570
 part571
 part572
 part573
 part574)
 part575
 part576
 part577
 part578)
 part579
 part580
 part581
 part582)
 part583
 part584
 part585
 part586)
 (close_turn 976 false
 part587
 part588
 part589
 part590
 part591
 part592)
 part593
 part594)
 (close_turn 0 true
 (close_start true _)
 (close_turn 176 true
 (close_turn 128 true
 part595
 (close_turn 1024 false
 part596
 (close_turn 880 false
 (close_turn 896 false
 part597
 part598
 part599
 part600
 part601
 part602)
 part603
 part604
 part605
 part606
 part607)
 part608
 part609
 part610
 part611)
 part612
 part613
 part614
 part615)
 (close_turn 928 false
 (close_turn 224 true
 (close_turn 1088 false
 part616
 (close_turn 944 false
 (close_turn 960 false
 part617
 (close_turn 208 true
 part618
 part619
 part620
 part621
 part622
 part623)
 part624
 part625
 part626
 part627)
 (close_turn 208 true
 part628
 (close_turn 218 true
 (close_turn 933 false
 (close_turn 937 false
 part629
 part630
 part631
 part632
 part633
 part634)
 (close_turn 213 true
 part635
 part636
 part637
 part638
 part639
 part640)
 part641
 part642
 part643
 part644)
 part645
 part646
 part647
 part648
 part649)
 part650
 part651
 part652
 part653)
 part654
 part655
 part656
 part657)
 part658
 part659
 part660
 part661)
 (close_turn 944 false
 (close_turn 960 false
 (close_turn 240 true
 part662
 part663
 part664
 part665
 part666
 part667)
 part668
 part669
 part670
 part671
 part672)
 part673
 part674
 part675
 part676
 part677)
 part678
 part679
 part680
 part681)
 (close_turn 192 true
 (close_turn 896 false
 (close_turn 912 false
 part682
 (close_turn 902 false
 part683
 part684
 part685
 part686
 part687
 part688)
 part689
 part690
 part691
 part692)
 part693
 part694
 part695
 part696
 part697)
 (close_turn 912 false
 (close_turn 208 true
 (close_turn 202 true
 (close_turn 917 false
 (close_turn 921 false
 part698
 part699
 part700
 part701
 part702
 part703)
 part704
 part705
 part706
 part707
 part708)
 (close_turn 917 false
 (close_turn 921 false
 (close_turn 924 false
 part709
 part710
 part711
 part712
 part713
 part714)
 part715
 part716
 part717
 part718
 part719)
 part720
 part721
 part722
 part723
 part724)
 part725
 part726
 part727
 part728)
 part729
 part730
 part731
 part732
 part733)
 part734
 part735
 part736
 part737
 part738)
 part739
 part740
 part741
 part742)
 part743
 part744
 part745
 part746)
 part747
 part748
 part749
 part750)
 (close_turn 224 true
 (close_turn 1088 false
 part751
 (close_turn 928 false
 (close_turn 64 true
 part752
 (close_turn 944 false
 (close_turn 1120 false
 part753
 (close_turn 48 true
 part754
 (close_turn 208 true
 part755
 (close_turn 949 false
 part756
 part757
 part758
 part759
 part760
 part761)
 part762
 part763
 part764
 part765)
 part766
 part767
 part768
 part769)
 (close_turn 1104 false
 part770
 (close_turn 48 true
 part771
 part772
 part773
 part774
 part775
 part776)
 part777
 part778
 part779
 part780)
 part781
 part782
 part783)
 (close_turn 208 true
 (close_turn 32 true
 part784
 (close_turn 1104 false
 part785
 (close_turn 203 true
 part786
 part787
 part788
 part789
 part790
 part791)
 part792
 part793
 part794
 part795)
 (close_turn 48 true
 part796
 (close_turn 1104 false
 part797
 part798
 part799
 part800
 part801
 part802)
 part803
 part804
 part805
 part806)
 part807
 part808
 part809)
 (close_turn 934 false
 (close_turn 218 true
 (close_turn 937 false
 (close_turn 215 true
 (close_turn 213 true
 part810
 part811
 part812
 part813
 part814
 part815)
 part816
 part817
 part818
 part819
 part820)
 (close_turn 215 true
 part821
 part822
 part823
 part824
 part825
 part826)
 part827
 part828
 part829
 part830)
 (close_turn 939 false
 part831
 part832
 part833
 part834
 part835
 part836)
 part837
 part838
 part839
 part840)
 (close_turn 213 true
 part841
 part842
 part843
 part844
 part845
 part846)
 part847
 part848
 part849
 part850)
 part851
 part852
 part853
 part854)
 part855
 part856
 part857
 part858)
 part859
 (close_turn 960 false
 part860
 (close_turn 1104 false
 part861
 part862
 part863
 part864
 part865
 part866)
 part867
 part868
 part869
 part870)
 part871
 part872)
 (close_turn 192 true
 (close_turn 16 true
 part873
 (close_turn 912 false
 part874
 part875
 part876
 part877
 part878
 part879)
 part880
 part881
 part882
 part883)
 (close_turn 208 true
 (close_turn 203 true
 (close_turn 921 false
 (close_turn 199 true
 part884
 part885
 part886
 part887
 part888
 part889)
 part890
 part891
 part892
 part893
 part894)
 part895
 part896
 part897
 part898
 part899)
 part900
 part901
 part902
 part903
 part904)
 part905
 part906
 part907
 part908)
 part909
 part910
 part911
 part912)
 (close_turn 608 false
 (close_turn 576 false
 (close_turn 48 true
 part913
 (close_turn 16 true
 part914
 (close_turn 176 true
 part915
 part916
 part917
 part918
 part919
 part920)
 part921
 part922
 part923
 part924)
 part925
 (close_turn 528 true
 (close_turn 544 false
 (close_turn 928 false
 (close_turn 1056 false
 part926
 part927
 part928
 (close_turn 144 true
 part929
 part930
 part931
 part932
 part933
 part934)
 part935
 part936)
 part937
 part938
 part939
 part940
 part941)
 part942
 part943
 part944
 part945
 part946)
 part947
 part948
 part949
 part950
 part951)
 part952
 part953)
 part954
 part955
 part956
 part957
 part958)
 part959
 part960
 part961
 part962
 part963)
 (close_turn 64 true
 part964
 (close_turn 928 false
 (close_turn 192 true
 part965
 (close_turn 208 true
 part966
 part967
 part968
 part969
 part970
 part971)
 part972
 part973
 part974
 part975)
 (close_turn 16 true
 part976
 part977
 part978
 part979
 part980
 part981)
 part982
 part983
 part984
 part985)
 (close_turn 544 true
 (close_turn 576 true
 (close_turn 608 false
 (close_turn 1120 false
 part986
 part987
 part988
 part989
 part990
 part991)
 part992
 part993
 part994
 part995
 part996)
 part997
 part998
 part999
 part1000
 part1001)
 part1002
 part1003
 part1004
 part1005
 part1006)
 (close_turn 1072 true
 part1007
 part1008
 (close_turn 592 false
 (close_turn 176 true
 (close_turn 960 false
 part1009
 part1010
 part1011
 part1012
 part1013
 part1014)
 part1015
 part1016
 (close_turn 576 false
 part1017
 part1018
 part1019
 part1020
 part1021
 part1022)
 part1023
 part1024)
 part1025
 part1026
 part1027
 part1028
 part1029)
 (close_turn 592 false
 (close_turn 192 true
 (close_turn 976 false
 part1030
 part1031
 part1032
 part1033
 part1034
 part1035)
 part1036
 part1037
 part1038
 part1039
 part1040)
 part1041
 part1042
 part1043
 part1044
 part1045)
 part1046
 part1047)
 part1048
 part1049)
 part1050
 part1051)
 (close_turn 960 false
 (close_turn 1136 false
 part1052
 (close_turn 240 true
 (close_turn 976 false
 part1053
 (close_turn 64 true
 part1054
 part1055
 part1056
 part1057
 part1058
 part1059)
 part1060
 part1061
 part1062
 part1063)
 part1064
 part1065
 part1066
 part1067
 part1068)
 part1069
 part1070
 part1071
 part1072)
 (close_turn 944 false
 (close_turn 949 false
 (close_turn 231 true
 (close_turn 953 false
 part1073
 part1074
 part1075
 part1076
 part1077
 part1078)
 part1079
 part1080
 part1081
 part1082
 part1083)
 part1084
 part1085
 part1086
 part1087
 part1088)
 part1089
 part1090
 part1091
 part1092
 part1093)
 part1094
 part1095
 part1096
 part1097)
 part1098
 (close_turn 656 false
 (close_turn 624 false
 part1099
 part1100
 part1101
 part1102
 part1103
 part1104)
 part1105
 part1106
 part1107
 part1108
 part1109)
 part1110
 part1111)
 (close_turn 912 false
 (close_turn 224 true
 (close_turn 1088 false
 part1112
 part1113
 part1114
 part1115
 part1116
 part1117)
 part1118
 part1119
 part1120
 part1121
 part1122)
 part1123
 part1124
 part1125
 part1126
 part1127)
 part1128
 part1129)
 (close_turn 0 true
 (close_start true _)
 (close_turn 176 true
 part1130
 part1131
 part1132
 part1133
 part1134
 part1135)
 (close_turn 240 true
 (close_turn 928 false
 (close_turn 64 true
 part1136
 part1137
 part1138
 (close_turn 992 false
 part1139
 part1140
 part1141
 part1142
 part1143
 part1144)
 part1145
 part1146)
 part1147
 part1148
 part1149
 part1150
 part1151)
 part1152
 part1153
 part1154
 part1155
 part1156)
 (close_turn 928 false
 (close_turn 240 true
 (close_turn 176 true
 (close_turn 112 false
 (close_turn 720 false
 (close_turn 432 false
 (close_turn 1056 false
 (close_turn 656 false
 (close_turn 1120 false
 (close_turn 208 false
 part1157
 part1158
 part1159
 part1160
 part1161
 part1162)
 part1163
 part1164
 part1165
 part1166
 part1167)
 part1168
 part1169
 part1170
 part1171
 part1172)
 part1173
 part1174
 part1175
 part1176
 part1177)
 part1178
 part1179
 part1180
 part1181
 part1182)
 part1183
 part1184
 part1185
 part1186
 part1187)
 part1188
 part1189
 (close_turn 1008 false
 part1190
 part1191
 part1192
 (close_turn 704 false
 (close_turn 112 true
 part1193
 part1194
 part1195
 part1196
 part1197
 part1198)
 part1199
 part1200
 part1201
 part1202
 part1203)
 part1204
 part1205)
 part1206
 part1207)
 part1208
 part1209
 (close_turn 96 false
 (close_turn 688 false
 part1210
 part1211
 part1212
 part1213
 part1214
 part1215)
 part1216
 part1217
 part1218
 part1219
 part1220)
 part1221
 part1222)
 part1223
 part1224
 (close_turn 720 true
 (close_turn 672 false
 (close_turn 176 false
 (close_turn 976 false
 part1225
 part1226
 part1227
 part1228
 part1229
 part1230)
 part1231
 part1232
 part1233
 part1234
 part1235)
 part1236
 part1237
 part1238
 part1239
 part1240)
 part1241
 part1242
 (close_turn 112 true
 part1243
 part1244
 part1245
 part1246
 part1247
 part1248)
 part1249
 part1250)
 part1251
 part1252)
 part1253
 part1254
 (close_turn 1008 false
 (close_turn 704 false
 (close_turn 480 false
 (close_turn 208 false
 (close_turn 752 false
 part1255
 part1256
 part1257
 part1258
 part1259
 part1260)
 part1261
 part1262
 part1263
 part1264
 part1265)
 part1266
 part1267
 (close_turn 464 true
 part1268
 part1269
 part1270
 part1271
 part1272
 part1273)
 part1274
 part1275)
 part1276
 part1277
 (close_turn 224 true
 part1278
 part1279
 part1280
 (close_turn 208 false
 part1281
 part1282
 part1283
 part1284
 part1285
 part1286)
 part1287
 part1288)
 part1289
 part1290)
 part1291
 part1292
 (close_turn 464 false
 part1293
 part1294
 part1295
 part1296
 part1297
 part1298)
 part1299
 part1300)
 part1301
 part1302)
 part1303
 part1304)
 (close_turn 0 true
 (close_start true _)
 part1305
 part1306
 part1307
 part1308
 part1309)
 (close_turn 0 true
 (close_start true _)
 part1310
 part1311
 part1312
 part1313
 part1314))

end TwoCuts
