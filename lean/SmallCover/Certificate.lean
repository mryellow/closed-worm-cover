module

public import SmallCover.Certificate.Part0
public import SmallCover.Certificate.Part1
public import SmallCover.Certificate.Part2
public import SmallCover.Certificate.Part3
public import SmallCover.Certificate.Part4
public import SmallCover.Certificate.Part5
public import SmallCover.Certificate.Part6
public import SmallCover.Certificate.Part7
public import SmallCover.Certificate.Part8
public import SmallCover.Certificate.Part9
public import SmallCover.Certificate.Part10
public import SmallCover.Certificate.Part11
public import SmallCover.Certificate.Part12
public import SmallCover.Certificate.Part13
public import SmallCover.Certificate.Part14
public import SmallCover.Certificate.Part15
public import SmallCover.Certificate.Part16
public import SmallCover.Certificate.Part17
public import SmallCover.Certificate.Part18
public import SmallCover.Certificate.Part19

@[expose] public section

/-! Written by `certificate_cover.py`. -/

namespace SmallCover

set_option maxRecDepth 100000

/-- The empty path is good. -/
theorem root_good : Good [] :=
 (good_turn false 0 4096 (by decide)
 (good_turn true 1 3736 (by decide)
 (good_turn false 2 2715 (by decide)
 (good_turn false 2 4044 (by decide)
 (good_turn true 1 3126 (by decide)
 part0
 part1
 part2
 part3)
 (good_turn true 3 4351 (by decide)
 part4
 part5
 part6
 part7)
 (good_turn false 1 5474 (by decide)
 part8
 part9
 part10
 part11)
 (good_turn true 2 5078 (by decide)
 part12
 part13
 part14
 partTop15))
 (good_turn false 2 4360 (by decide)
 (good_turn false 3 4194 (by decide)
 part15
 part16
 part17
 part18)
 (good_turn true 2 2427 (by decide)
 part19
 part20
 part21
 part22)
 (good_turn true 2 5428 (by decide)
 part23
 part24
 part25
 part26)
 (good_turn true 2 5111 (by decide)
 part27
 part28
 part29
 part30))
 (good_turn true 2 5590 (by decide)
 (good_turn true 0 3643 (by decide)
 part31
 part32
 part33
 part34)
 (good_turn false 1 2743 (by decide)
 part35
 part36
 part37
 part38)
 (good_turn true 1 5740 (by decide)
 part39
 part40
 part41
 part42)
 (good_turn true 3 2648 (by decide)
 part43
 part44
 part45
 part46))
 (good_turn false 0 2473 (by decide)
 (good_turn false 3 5095 (by decide)
 part47
 part48
 part49
 partTop51)
 (good_turn true 0 4262 (by decide)
 part50
 part51
 part52
 part53)
 (good_turn false 3 5097 (by decide)
 part54
 part55
 partTop58
 partTop59)
 (good_turn false 0 2979 (by decide)
 partTop60
 part56
 part57
 part58)))
 (good_turn false 1 3565 (by decide)
 (good_turn false 2 4509 (by decide)
 (good_turn false 3 4267 (by decide)
 part59
 part60
 part61
 part62)
 (good_turn true 1 5768 (by decide)
 part63
 part64
 part65
 part66)
 (good_turn true 2 5273 (by decide)
 part67
 part68
 part69
 part70)
 (good_turn true 2 4627 (by decide)
 part71
 part72
 part73
 partTop79))
 (good_turn true 2 5300 (by decide)
 (good_turn false 1 5106 (by decide)
 part74
 part75
 part76
 part77)
 (good_turn true 1 5111 (by decide)
 part78
 part79
 part80
 part81)
 (good_turn false 2 4337 (by decide)
 part82
 part83
 part84
 part85)
 (good_turn true 0 4511 (by decide)
 part86
 part87
 part88
 part89))
 (good_turn true 3 4852 (by decide)
 (good_turn false 3 4155 (by decide)
 part90
 part91
 part92
 part93)
 (good_turn true 0 2832 (by decide)
 part94
 part95
 part96
 part97)
 (good_turn false 3 4979 (by decide)
 part98
 part99
 part100
 part101)
 (good_turn true 1 5204 (by decide)
 part102
 part103
 part104
 part105))
 (good_turn false 3 3466 (by decide)
 (good_turn false 1 4287 (by decide)
 part106
 part107
 part108
 part109)
 (good_turn false 2 5759 (by decide)
 part110
 part111
 part112
 part113)
 (good_turn true 1 4528 (by decide)
 part114
 part115
 partTop122
 part116)
 (good_turn false 3 3852 (by decide)
 partTop124
 part117
 part118
 part119)))
 (good_turn true 1 2660 (by decide)
 (good_turn true 0 4811 (by decide)
 (good_turn false 1 2985 (by decide)
 part120
 part121
 part122
 part123)
 (good_turn false 1 3365 (by decide)
 part124
 part125
 part126
 partTop135)
 (good_turn true 0 4151 (by decide)
 part127
 part128
 part129
 partTop139)
 (good_turn false 0 3232 (by decide)
 partTop140
 partTop141
 partTop142
 partTop143))
 (good_turn false 3 4719 (by decide)
 (good_turn false 1 2784 (by decide)
 part130
 part131
 part132
 part133)
 (good_turn true 0 4012 (by decide)
 part134
 part135
 part136
 part137)
 (good_turn true 3 4151 (by decide)
 part138
 part139
 part140
 part141)
 (good_turn false 3 5161 (by decide)
 part142
 part143
 part144
 part145))
 (good_turn false 0 2566 (by decide)
 (good_turn false 1 3287 (by decide)
 part146
 part147
 part148
 partTop163)
 (good_turn true 0 4292 (by decide)
 part149
 part150
 part151
 part152)
 (good_turn false 3 5394 (by decide)
 part153
 part154
 partTop170
 part155)
 (good_turn true 2 5485 (by decide)
 part156
 partTop173
 part157
 part158))
 (good_turn true 3 2791 (by decide)
 (good_turn false 0 3222 (by decide)
 part159
 part160
 part161
 partTop179)
 (good_turn false 1 3268 (by decide)
 part162
 part163
 part164
 part165)
 (good_turn true 2 5369 (by decide)
 part166
 part167
 part168
 part169)
 (good_turn false 3 5048 (by decide)
 part170
 partTop189
 part171
 part172)))
 (good_turn false 1 3382 (by decide)
 (good_turn false 2 4082 (by decide)
 (good_turn true 0 5558 (by decide)
 part173
 part174
 part175
 part176)
 (good_turn false 1 2840 (by decide)
 part177
 part178
 part179
 part180)
 (good_turn true 0 4973 (by decide)
 part181
 part182
 part183
 partTop203)
 (good_turn false 2 4885 (by decide)
 part184
 partTop205
 partTop206
 partTop207))
 (good_turn true 3 3464 (by decide)
 (good_turn false 0 2779 (by decide)
 part185
 part186
 part187
 partTop211)
 (good_turn true 1 5221 (by decide)
 part188
 part189
 part190
 part191)
 (good_turn false 0 2463 (by decide)
 part192
 part193
 part194
 partTop219)
 (good_turn true 3 4153 (by decide)
 partTop220
 part195
 part196
 part197))
 (good_turn false 1 3008 (by decide)
 (good_turn true 2 2546 (by decide)
 part198
 part199
 part200
 partTop227)
 (good_turn false 3 4275 (by decide)
 part201
 part202
 partTop230
 partTop231)
 (good_turn true 1 5302 (by decide)
 partTop232
 part203
 partTop234
 part204)
 (good_turn false 1 3253 (by decide)
 partTop236
 partTop237
 part205
 part206))
 (good_turn true 1 4431 (by decide)
 (good_turn false 3 4811 (by decide)
 part207
 partTop241
 partTop242
 part208)
 (good_turn true 1 5045 (by decide)
 partTop244
 partTop245
 partTop246
 partTop247)
 (good_turn false 3 4357 (by decide)
 part209
 partTop249
 part210
 part211)
 (good_turn true 3 4675 (by decide)
 part212
 partTop253
 part213
 part214))))
 (good_turn false 1 3510 (by decide)
 (good_turn true 2 3166 (by decide)
 (good_turn false 1 2841 (by decide)
 (good_turn true 3 4176 (by decide)
 part215
 part216
 part217
 part218)
 (good_turn true 3 4096 (by decide)
 part219
 part220
 part221
 part222)
 part223
 part224)
 (good_turn false 1 5683 (by decide)
 part225
 part226
 part227
 part228)
 (good_turn false 2 5335 (by decide)
 part229
 part230
 part231
 part232)
 (good_turn true 0 3060 (by decide)
 part233
 part234
 part235
 part236))
 (good_turn false 1 4826 (by decide)
 (good_turn false 3 5351 (by decide)
 part237
 part238
 part239
 part240)
 (good_turn true 0 4719 (by decide)
 part241
 part242
 part243
 part244)
 (good_turn true 3 3666 (by decide)
 part245
 part246
 part247
 part248)
 (good_turn false 3 4600 (by decide)
 part249
 part250
 part251
 part252))
 (good_turn false 0 5460 (by decide)
 (good_turn false 3 3418 (by decide)
 part253
 part254
 part255
 part256)
 (good_turn true 3 5000 (by decide)
 part257
 part258
 part259
 part260)
 (good_turn true 0 3065 (by decide)
 part261
 part262
 part263
 part264)
 (good_turn false 3 2423 (by decide)
 part265
 part266
 part267
 part268))
 (good_turn true 1 3674 (by decide)
 (good_turn true 2 3547 (by decide)
 part269
 part270
 part271
 part272)
 (good_turn false 3 3181 (by decide)
 part273
 part274
 part275
 part276)
 (good_turn true 1 2945 (by decide)
 part277
 part278
 partTop320
 part279)
 (good_turn false 1 4175 (by decide)
 part280
 part281
 part282
 part283)))
 (good_turn false 0 2524 (by decide)
 (good_turn true 3 3826 (by decide)
 (good_turn false 2 4118 (by decide)
 part284
 part285
 part286
 part287)
 (good_turn true 1 5653 (by decide)
 part288
 part289
 part290
 part291)
 (good_turn true 3 3480 (by decide)
 part292
 part293
 part294
 part295)
 (good_turn false 3 4324 (by decide)
 part296
 part297
 part298
 part299))
 (good_turn true 0 4593 (by decide)
 (good_turn false 1 3274 (by decide)
 part300
 part301
 part302
 part303)
 (good_turn true 1 5660 (by decide)
 part304
 part305
 part306
 part307)
 (good_turn true 0 4047 (by decide)
 part308
 part309
 part310
 part311)
 (good_turn true 2 4809 (by decide)
 part312
 part313
 part314
 part315))
 (good_turn false 3 4993 (by decide)
 (good_turn true 3 4293 (by decide)
 part316
 part317
 part318
 part319)
 (good_turn false 2 2908 (by decide)
 part320
 part321
 part322
 part323)
 (good_turn true 3 4029 (by decide)
 part324
 part325
 part326
 part327)
 (good_turn true 3 2957 (by decide)
 part328
 part329
 part330
 part331))
 (good_turn false 2 2983 (by decide)
 (good_turn true 1 3109 (by decide)
 part332
 part333
 part334
 part335)
 (good_turn true 0 4590 (by decide)
 part336
 part337
 part338
 part339)
 (good_turn false 1 5702 (by decide)
 part340
 part341
 part342
 part343)
 (good_turn true 0 4852 (by decide)
 part344
 part345
 part346
 part347)))
 (good_turn true 2 2863 (by decide)
 (good_turn false 1 3431 (by decide)
 (good_turn false 2 2977 (by decide)
 part348
 part349
 part350
 part351)
 (good_turn true 3 3454 (by decide)
 part352
 part353
 part354
 part355)
 (good_turn true 3 4654 (by decide)
 part356
 part357
 partTop400
 part358)
 (good_turn true 3 4400 (by decide)
 part359
 partTop403
 part360
 part361))
 (good_turn false 2 3928 (by decide)
 (good_turn true 0 5616 (by decide)
 part362
 part363
 part364
 part365)
 (good_turn false 3 4836 (by decide)
 part366
 part367
 part368
 part369)
 (good_turn true 0 5313 (by decide)
 part370
 part371
 part372
 partTop417)
 (good_turn true 0 3868 (by decide)
 part373
 part374
 part375
 part376))
 (good_turn false 1 3180 (by decide)
 (good_turn false 0 5263 (by decide)
 part377
 part378
 part379
 part380)
 (good_turn false 1 3803 (by decide)
 part381
 part382
 part383
 part384)
 (good_turn true 2 2413 (by decide)
 partTop430
 part385
 part386
 part387)
 (good_turn true 1 4827 (by decide)
 partTop434
 part388
 part389
 part390))
 (good_turn true 2 3655 (by decide)
 (good_turn false 2 5596 (by decide)
 partTop438
 partTop439
 partTop440
 part391)
 (good_turn false 2 3578 (by decide)
 part392
 partTop443
 partTop444
 part393)
 (good_turn false 2 5145 (by decide)
 part394
 partTop447
 part395
 part396)
 (good_turn true 0 3968 (by decide)
 part397
 partTop451
 part398
 part399))))

end SmallCover
