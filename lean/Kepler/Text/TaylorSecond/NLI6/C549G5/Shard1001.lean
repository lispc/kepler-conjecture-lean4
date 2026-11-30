/-
Kepler.Text.TaylorSecond.NLI6.C549G5.Shard1001 — lane `c549-g5-assembly-w1`
(2026-12-01).  Generated whole-file by `work/gen_g5.py`; do not
patch by hand.

The shard's 186 G4 fleet leaves (`C549NLI1218`..
`C549NLI1403`, in `CoverTree1983.Shard1001.leafB` order):
each gets `0 < C549Align.F549cert x` on its leaf box via the
generic root alignment `AlignGen.sRoot_f_eq_F549cert_gen`
(every per-leaf input is `rfl`), and `shard_leaves` bundles the
family in the shape `CoverTree1983.Root.root_covers_full`
consumes.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`;
no `set_option`.
-/
import Kepler.Text.TaylorSecond.NLI6.CoverTree1983.Shard1001
import Kepler.Text.TaylorSecond.NLI6.C549G5.AlignGen
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1218
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1219
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1220
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1221
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1222
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1223
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1224
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1225
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1226
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1227
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1228
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1229
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1230
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1231
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1232
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1233
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1234
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1235
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1236
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1237
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1238
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1239
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1240
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1241
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1242
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1243
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1244
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1245
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1246
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1247
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1248
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1249
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1250
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1251
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1252
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1253
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1254
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1255
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1256
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1257
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1258
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1259
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1260
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1261
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1262
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1263
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1264
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1265
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1266
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1267
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1268
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1269
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1270
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1271
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1272
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1273
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1274
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1275
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1276
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1277
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1278
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1279
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1280
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1281
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1282
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1283
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1284
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1285
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1286
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1287
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1288
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1289
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1290
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1291
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1292
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1293
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1294
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1295
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1296
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1297
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1298
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1299
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1300
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1301
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1302
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1303
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1304
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1305
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1306
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1307
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1308
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1309
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1310
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1311
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1312
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1313
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1314
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1315
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1316
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1317
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1318
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1319
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1320
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1321
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1322
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1323
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1324
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1325
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1326
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1327
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1328
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1329
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1330
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1331
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1332
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1333
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1334
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1335
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1336
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1337
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1338
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1339
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1340
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1341
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1342
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1343
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1344
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1345
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1346
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1347
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1348
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1349
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1350
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1351
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1352
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1353
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1354
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1355
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1356
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1357
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1358
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1359
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1360
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1361
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1362
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1363
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1364
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1365
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1366
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1367
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1368
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1369
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1370
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1371
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1372
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1373
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1374
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1375
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1376
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1377
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1378
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1379
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1380
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1381
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1382
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1383
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1384
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1385
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1386
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1387
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1388
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1389
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1390
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1391
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1392
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1393
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1394
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1395
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1396
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1397
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1398
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1399
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1400
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1401
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1402
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1403

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace C549G5
namespace Shard1001

open Kepler.Text.TaylorSecond.NLI6.CoverTree1983
open Kepler.Text.TaylorSecond.NLI6.C549Align
open Kepler.Text.TaylorSecond.NLI6.C549G5.AlignGen

set_option autoImplicit false
/-- Leaf `1218` (= `leafB 0`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf0 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 0).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1218.ctxC.D := hx
  have hsrc : (pnodes ⟨(63883207854627 : Int), 999999999999⟩ ⟨(15970801963657 : Int), 249999999999⟩ ⟨(52463432552233 : Int), 999999999999⟩ ⟨(14710155317239 : Int), 199999999999⟩).map PNode6.src = C549NLI1218.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1218.c549Cert C549NLI1218.ctxC
      C549NLI1218.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1218.c549Cert C549NLI1218.ctxC
      C549NLI1218.sStepC C549NLI1218.preC C549NLI1218.hstepC
      C549NLI1218.c549Check
      (hpre610_of_preC C549NLI1218.piLit C549NLI1218.preC fun _ => rfl)
      C549NLI1218.piSJet rfl (fun _ _ => rfl) ⟨(63883207854627 : Int), 999999999999⟩ ⟨(15970801963657 : Int), 249999999999⟩ ⟨(52463432552233 : Int), 999999999999⟩ ⟨(14710155317239 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1218.leaf_pos x hmem

/-- Leaf `1219` (= `leafB 1`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf1 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 1).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1219.ctxC.D := hx
  have hsrc : (pnodes ⟨(66581566625167 : Int), 999999999999⟩ ⟨(4161347914073 : Int), 62499999999⟩ ⟨(13801044218721 : Int), 249999999999⟩ ⟨(76280462007579 : Int), 999999999999⟩).map PNode6.src = C549NLI1219.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1219.c549Cert C549NLI1219.ctxC
      C549NLI1219.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1219.c549Cert C549NLI1219.ctxC
      C549NLI1219.sStepC C549NLI1219.preC C549NLI1219.hstepC
      C549NLI1219.c549Check
      (hpre610_of_preC C549NLI1219.piLit C549NLI1219.preC fun _ => rfl)
      C549NLI1219.piSJet rfl (fun _ _ => rfl) ⟨(66581566625167 : Int), 999999999999⟩ ⟨(4161347914073 : Int), 62499999999⟩ ⟨(13801044218721 : Int), 249999999999⟩ ⟨(76280462007579 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1219.leaf_pos x hmem

/-- Leaf `1220` (= `leafB 2`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf2 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 2).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1220.ctxC.D := hx
  have hsrc : (pnodes ⟨(66581566625167 : Int), 999999999999⟩ ⟨(4161347914073 : Int), 62499999999⟩ ⟨(13801044218721 : Int), 249999999999⟩ ⟨(76280462007579 : Int), 999999999999⟩).map PNode6.src = C549NLI1220.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1220.c549Cert C549NLI1220.ctxC
      C549NLI1220.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1220.c549Cert C549NLI1220.ctxC
      C549NLI1220.sStepC C549NLI1220.preC C549NLI1220.hstepC
      C549NLI1220.c549Check
      (hpre610_of_preC C549NLI1220.piLit C549NLI1220.preC fun _ => rfl)
      C549NLI1220.piSJet rfl (fun _ _ => rfl) ⟨(66581566625167 : Int), 999999999999⟩ ⟨(4161347914073 : Int), 62499999999⟩ ⟨(13801044218721 : Int), 249999999999⟩ ⟨(76280462007579 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1220.leaf_pos x hmem

/-- Leaf `1221` (= `leafB 3`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf3 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 3).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1221.ctxC.D := hx
  have hsrc : (pnodes ⟨(17336199878447 : Int), 249999999999⟩ ⟨(69344799513789 : Int), 999999999999⟩ ⟨(57985375526571 : Int), 999999999999⟩ ⟨(39544590857213 : Int), 499999999999⟩).map PNode6.src = C549NLI1221.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1221.c549Cert C549NLI1221.ctxC
      C549NLI1221.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1221.c549Cert C549NLI1221.ctxC
      C549NLI1221.sStepC C549NLI1221.preC C549NLI1221.hstepC
      C549NLI1221.c549Check
      (hpre610_of_preC C549NLI1221.piLit C549NLI1221.preC fun _ => rfl)
      C549NLI1221.piSJet rfl (fun _ _ => rfl) ⟨(17336199878447 : Int), 249999999999⟩ ⟨(69344799513789 : Int), 999999999999⟩ ⟨(57985375526571 : Int), 999999999999⟩ ⟨(39544590857213 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1221.leaf_pos x hmem

/-- Leaf `1222` (= `leafB 4`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf4 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 4).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1222.ctxC.D := hx
  have hsrc : (pnodes ⟨(63068193639163 : Int), 999999999999⟩ ⟨(15767048409791 : Int), 249999999999⟩ ⟨(53274232369309 : Int), 999999999999⟩ ⟨(8941695049803 : Int), 124999999999⟩).map PNode6.src = C549NLI1222.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1222.c549Cert C549NLI1222.ctxC
      C549NLI1222.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1222.c549Cert C549NLI1222.ctxC
      C549NLI1222.sStepC C549NLI1222.preC C549NLI1222.hstepC
      C549NLI1222.c549Check
      (hpre610_of_preC C549NLI1222.piLit C549NLI1222.preC fun _ => rfl)
      C549NLI1222.piSJet rfl (fun _ _ => rfl) ⟨(63068193639163 : Int), 999999999999⟩ ⟨(15767048409791 : Int), 249999999999⟩ ⟨(53274232369309 : Int), 999999999999⟩ ⟨(8941695049803 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1222.leaf_pos x hmem

/-- Leaf `1223` (= `leafB 5`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf5 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 5).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1223.ctxC.D := hx
  have hsrc : (pnodes ⟨(31976837431327 : Int), 499999999999⟩ ⟨(12790734972531 : Int), 199999999999⟩ ⟨(54745927629671 : Int), 999999999999⟩ ⟨(71993252911943 : Int), 999999999999⟩).map PNode6.src = C549NLI1223.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1223.c549Cert C549NLI1223.ctxC
      C549NLI1223.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1223.c549Cert C549NLI1223.ctxC
      C549NLI1223.sStepC C549NLI1223.preC C549NLI1223.hstepC
      C549NLI1223.c549Check
      (hpre610_of_preC C549NLI1223.piLit C549NLI1223.preC fun _ => rfl)
      C549NLI1223.piSJet rfl (fun _ _ => rfl) ⟨(31976837431327 : Int), 499999999999⟩ ⟨(12790734972531 : Int), 199999999999⟩ ⟨(54745927629671 : Int), 999999999999⟩ ⟨(71993252911943 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1223.leaf_pos x hmem

/-- Leaf `1224` (= `leafB 6`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf6 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 6).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1224.ctxC.D := hx
  have hsrc : (pnodes ⟨(32842630202929 : Int), 499999999999⟩ ⟨(65685260405859 : Int), 999999999999⟩ ⟨(56666585164417 : Int), 999999999999⟩ ⟨(73607098808299 : Int), 999999999999⟩).map PNode6.src = C549NLI1224.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1224.c549Cert C549NLI1224.ctxC
      C549NLI1224.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1224.c549Cert C549NLI1224.ctxC
      C549NLI1224.sStepC C549NLI1224.preC C549NLI1224.hstepC
      C549NLI1224.c549Check
      (hpre610_of_preC C549NLI1224.piLit C549NLI1224.preC fun _ => rfl)
      C549NLI1224.piSJet rfl (fun _ _ => rfl) ⟨(32842630202929 : Int), 499999999999⟩ ⟨(65685260405859 : Int), 999999999999⟩ ⟨(56666585164417 : Int), 999999999999⟩ ⟨(73607098808299 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1224.leaf_pos x hmem

/-- Leaf `1225` (= `leafB 7`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf7 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 7).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1225.ctxC.D := hx
  have hsrc : (pnodes ⟨(6698589224821 : Int), 99999999999⟩ ⟨(66985892248211 : Int), 999999999999⟩ ⟨(2212119145023 : Int), 39999999999⟩ ⟨(76914238445927 : Int), 999999999999⟩).map PNode6.src = C549NLI1225.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1225.c549Cert C549NLI1225.ctxC
      C549NLI1225.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1225.c549Cert C549NLI1225.ctxC
      C549NLI1225.sStepC C549NLI1225.preC C549NLI1225.hstepC
      C549NLI1225.c549Check
      (hpre610_of_preC C549NLI1225.piLit C549NLI1225.preC fun _ => rfl)
      C549NLI1225.piSJet rfl (fun _ _ => rfl) ⟨(6698589224821 : Int), 99999999999⟩ ⟨(66985892248211 : Int), 999999999999⟩ ⟨(2212119145023 : Int), 39999999999⟩ ⟨(76914238445927 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1225.leaf_pos x hmem

/-- Leaf `1226` (= `leafB 8`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf8 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 8).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1226.ctxC.D := hx
  have hsrc : (pnodes ⟨(6698589224821 : Int), 99999999999⟩ ⟨(66985892248211 : Int), 999999999999⟩ ⟨(2212119145023 : Int), 39999999999⟩ ⟨(76914238445927 : Int), 999999999999⟩).map PNode6.src = C549NLI1226.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1226.c549Cert C549NLI1226.ctxC
      C549NLI1226.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1226.c549Cert C549NLI1226.ctxC
      C549NLI1226.sStepC C549NLI1226.preC C549NLI1226.hstepC
      C549NLI1226.c549Check
      (hpre610_of_preC C549NLI1226.piLit C549NLI1226.preC fun _ => rfl)
      C549NLI1226.piSJet rfl (fun _ _ => rfl) ⟨(6698589224821 : Int), 99999999999⟩ ⟨(66985892248211 : Int), 999999999999⟩ ⟨(2212119145023 : Int), 39999999999⟩ ⟨(76914238445927 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1226.leaf_pos x hmem

/-- Leaf `1227` (= `leafB 9`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf9 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 9).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1227.ctxC.D := hx
  have hsrc : (pnodes ⟨(13999394556827 : Int), 199999999999⟩ ⟨(8749621598017 : Int), 124999999999⟩ ⟨(14590261489101 : Int), 249999999999⟩ ⟨(79957117961821 : Int), 999999999999⟩).map PNode6.src = C549NLI1227.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1227.c549Cert C549NLI1227.ctxC
      C549NLI1227.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1227.c549Cert C549NLI1227.ctxC
      C549NLI1227.sStepC C549NLI1227.preC C549NLI1227.hstepC
      C549NLI1227.c549Check
      (hpre610_of_preC C549NLI1227.piLit C549NLI1227.preC fun _ => rfl)
      C549NLI1227.piSJet rfl (fun _ _ => rfl) ⟨(13999394556827 : Int), 199999999999⟩ ⟨(8749621598017 : Int), 124999999999⟩ ⟨(14590261489101 : Int), 249999999999⟩ ⟨(79957117961821 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1227.leaf_pos x hmem

/-- Leaf `1228` (= `leafB 10`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf10 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 10).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1228.ctxC.D := hx
  have hsrc : (pnodes ⟨(66581566625167 : Int), 999999999999⟩ ⟨(4161347914073 : Int), 62499999999⟩ ⟨(13801044218721 : Int), 249999999999⟩ ⟨(76280462007579 : Int), 999999999999⟩).map PNode6.src = C549NLI1228.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1228.c549Cert C549NLI1228.ctxC
      C549NLI1228.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1228.c549Cert C549NLI1228.ctxC
      C549NLI1228.sStepC C549NLI1228.preC C549NLI1228.hstepC
      C549NLI1228.c549Check
      (hpre610_of_preC C549NLI1228.piLit C549NLI1228.preC fun _ => rfl)
      C549NLI1228.piSJet rfl (fun _ _ => rfl) ⟨(66581566625167 : Int), 999999999999⟩ ⟨(4161347914073 : Int), 62499999999⟩ ⟨(13801044218721 : Int), 249999999999⟩ ⟨(76280462007579 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1228.leaf_pos x hmem

/-- Leaf `1229` (= `leafB 11`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf11 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 11).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1229.ctxC.D := hx
  have hsrc : (pnodes ⟨(34619439314049 : Int), 499999999999⟩ ⟨(69238878628099 : Int), 999999999999⟩ ⟨(14472964158767 : Int), 249999999999⟩ ⟨(15794400986043 : Int), 199999999999⟩).map PNode6.src = C549NLI1229.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1229.c549Cert C549NLI1229.ctxC
      C549NLI1229.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1229.c549Cert C549NLI1229.ctxC
      C549NLI1229.sStepC C549NLI1229.preC C549NLI1229.hstepC
      C549NLI1229.c549Check
      (hpre610_of_preC C549NLI1229.piLit C549NLI1229.preC fun _ => rfl)
      C549NLI1229.piSJet rfl (fun _ _ => rfl) ⟨(34619439314049 : Int), 499999999999⟩ ⟨(69238878628099 : Int), 999999999999⟩ ⟨(14472964158767 : Int), 249999999999⟩ ⟨(15794400986043 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1229.leaf_pos x hmem

/-- Leaf `1230` (= `leafB 12`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf12 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 12).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1230.ctxC.D := hx
  have hsrc : (pnodes ⟨(70798123413129 : Int), 999999999999⟩ ⟨(7079812341313 : Int), 99999999999⟩ ⟨(56822441653103 : Int), 999999999999⟩ ⟨(82437604782169 : Int), 999999999999⟩).map PNode6.src = C549NLI1230.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1230.c549Cert C549NLI1230.ctxC
      C549NLI1230.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1230.c549Cert C549NLI1230.ctxC
      C549NLI1230.sStepC C549NLI1230.preC C549NLI1230.hstepC
      C549NLI1230.c549Check
      (hpre610_of_preC C549NLI1230.piLit C549NLI1230.preC fun _ => rfl)
      C549NLI1230.piSJet rfl (fun _ _ => rfl) ⟨(70798123413129 : Int), 999999999999⟩ ⟨(7079812341313 : Int), 99999999999⟩ ⟨(56822441653103 : Int), 999999999999⟩ ⟨(82437604782169 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1230.leaf_pos x hmem

/-- Leaf `1231` (= `leafB 13`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf13 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 13).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1231.ctxC.D := hx
  have hsrc : (pnodes ⟨(6698589224821 : Int), 99999999999⟩ ⟨(66985892248211 : Int), 999999999999⟩ ⟨(2212119145023 : Int), 39999999999⟩ ⟨(76914238445927 : Int), 999999999999⟩).map PNode6.src = C549NLI1231.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1231.c549Cert C549NLI1231.ctxC
      C549NLI1231.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1231.c549Cert C549NLI1231.ctxC
      C549NLI1231.sStepC C549NLI1231.preC C549NLI1231.hstepC
      C549NLI1231.c549Check
      (hpre610_of_preC C549NLI1231.piLit C549NLI1231.preC fun _ => rfl)
      C549NLI1231.piSJet rfl (fun _ _ => rfl) ⟨(6698589224821 : Int), 99999999999⟩ ⟨(66985892248211 : Int), 999999999999⟩ ⟨(2212119145023 : Int), 39999999999⟩ ⟨(76914238445927 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1231.leaf_pos x hmem

/-- Leaf `1232` (= `leafB 14`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf14 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 14).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1232.ctxC.D := hx
  have hsrc : (pnodes ⟨(34977756588877 : Int), 499999999999⟩ ⟨(13991102635551 : Int), 199999999999⟩ ⟨(58340163265943 : Int), 999999999999⟩ ⟨(79899768447907 : Int), 999999999999⟩).map PNode6.src = C549NLI1232.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1232.c549Cert C549NLI1232.ctxC
      C549NLI1232.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1232.c549Cert C549NLI1232.ctxC
      C549NLI1232.sStepC C549NLI1232.preC C549NLI1232.hstepC
      C549NLI1232.c549Check
      (hpre610_of_preC C549NLI1232.piLit C549NLI1232.preC fun _ => rfl)
      C549NLI1232.piSJet rfl (fun _ _ => rfl) ⟨(34977756588877 : Int), 499999999999⟩ ⟨(13991102635551 : Int), 199999999999⟩ ⟨(58340163265943 : Int), 999999999999⟩ ⟨(79899768447907 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1232.leaf_pos x hmem

/-- Leaf `1233` (= `leafB 15`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf15 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 15).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1233.ctxC.D := hx
  have hsrc : (pnodes ⟨(700286688751 : Int), 9999999999⟩ ⟨(70028668875101 : Int), 999999999999⟩ ⟨(29198508192467 : Int), 499999999999⟩ ⟨(79986357625377 : Int), 999999999999⟩).map PNode6.src = C549NLI1233.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1233.c549Cert C549NLI1233.ctxC
      C549NLI1233.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1233.c549Cert C549NLI1233.ctxC
      C549NLI1233.sStepC C549NLI1233.preC C549NLI1233.hstepC
      C549NLI1233.c549Check
      (hpre610_of_preC C549NLI1233.piLit C549NLI1233.preC fun _ => rfl)
      C549NLI1233.piSJet rfl (fun _ _ => rfl) ⟨(700286688751 : Int), 9999999999⟩ ⟨(70028668875101 : Int), 999999999999⟩ ⟨(29198508192467 : Int), 499999999999⟩ ⟨(79986357625377 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1233.leaf_pos x hmem

/-- Leaf `1234` (= `leafB 16`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf16 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 16).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1234.ctxC.D := hx
  have hsrc : (pnodes ⟨(73035840277047 : Int), 999999999999⟩ ⟨(9129480034631 : Int), 124999999999⟩ ⟨(30720839705937 : Int), 499999999999⟩ ⟨(20756607323027 : Int), 249999999999⟩).map PNode6.src = C549NLI1234.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1234.c549Cert C549NLI1234.ctxC
      C549NLI1234.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1234.c549Cert C549NLI1234.ctxC
      C549NLI1234.sStepC C549NLI1234.preC C549NLI1234.hstepC
      C549NLI1234.c549Check
      (hpre610_of_preC C549NLI1234.piLit C549NLI1234.preC fun _ => rfl)
      C549NLI1234.piSJet rfl (fun _ _ => rfl) ⟨(73035840277047 : Int), 999999999999⟩ ⟨(9129480034631 : Int), 124999999999⟩ ⟨(30720839705937 : Int), 499999999999⟩ ⟨(20756607323027 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1234.leaf_pos x hmem

/-- Leaf `1235` (= `leafB 17`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf17 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 17).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1235.ctxC.D := hx
  have hsrc : (pnodes ⟨(66581566625167 : Int), 999999999999⟩ ⟨(4161347914073 : Int), 62499999999⟩ ⟨(13801044218721 : Int), 249999999999⟩ ⟨(76280462007579 : Int), 999999999999⟩).map PNode6.src = C549NLI1235.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1235.c549Cert C549NLI1235.ctxC
      C549NLI1235.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1235.c549Cert C549NLI1235.ctxC
      C549NLI1235.sStepC C549NLI1235.preC C549NLI1235.hstepC
      C549NLI1235.c549Check
      (hpre610_of_preC C549NLI1235.piLit C549NLI1235.preC fun _ => rfl)
      C549NLI1235.piSJet rfl (fun _ _ => rfl) ⟨(66581566625167 : Int), 999999999999⟩ ⟨(4161347914073 : Int), 62499999999⟩ ⟨(13801044218721 : Int), 249999999999⟩ ⟨(76280462007579 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1235.leaf_pos x hmem

/-- Leaf `1236` (= `leafB 18`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf18 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 18).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1236.ctxC.D := hx
  have hsrc : (pnodes ⟨(17336199878447 : Int), 249999999999⟩ ⟨(69344799513789 : Int), 999999999999⟩ ⟨(57985375526571 : Int), 999999999999⟩ ⟨(39544590857213 : Int), 499999999999⟩).map PNode6.src = C549NLI1236.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1236.c549Cert C549NLI1236.ctxC
      C549NLI1236.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1236.c549Cert C549NLI1236.ctxC
      C549NLI1236.sStepC C549NLI1236.preC C549NLI1236.hstepC
      C549NLI1236.c549Check
      (hpre610_of_preC C549NLI1236.piLit C549NLI1236.preC fun _ => rfl)
      C549NLI1236.piSJet rfl (fun _ _ => rfl) ⟨(17336199878447 : Int), 249999999999⟩ ⟨(69344799513789 : Int), 999999999999⟩ ⟨(57985375526571 : Int), 999999999999⟩ ⟨(39544590857213 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1236.leaf_pos x hmem

/-- Leaf `1237` (= `leafB 19`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf19 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 19).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1237.ctxC.D := hx
  have hsrc : (pnodes ⟨(70738428449367 : Int), 999999999999⟩ ⟨(8842303556171 : Int), 124999999999⟩ ⟨(28371382477147 : Int), 499999999999⟩ ⟨(20597495515709 : Int), 249999999999⟩).map PNode6.src = C549NLI1237.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1237.c549Cert C549NLI1237.ctxC
      C549NLI1237.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1237.c549Cert C549NLI1237.ctxC
      C549NLI1237.sStepC C549NLI1237.preC C549NLI1237.hstepC
      C549NLI1237.c549Check
      (hpre610_of_preC C549NLI1237.piLit C549NLI1237.preC fun _ => rfl)
      C549NLI1237.piSJet rfl (fun _ _ => rfl) ⟨(70738428449367 : Int), 999999999999⟩ ⟨(8842303556171 : Int), 124999999999⟩ ⟨(28371382477147 : Int), 499999999999⟩ ⟨(20597495515709 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1237.leaf_pos x hmem

/-- Leaf `1238` (= `leafB 20`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf20 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 20).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1238.ctxC.D := hx
  have hsrc : (pnodes ⟨(6698589224821 : Int), 99999999999⟩ ⟨(66985892248211 : Int), 999999999999⟩ ⟨(2212119145023 : Int), 39999999999⟩ ⟨(76914238445927 : Int), 999999999999⟩).map PNode6.src = C549NLI1238.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1238.c549Cert C549NLI1238.ctxC
      C549NLI1238.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1238.c549Cert C549NLI1238.ctxC
      C549NLI1238.sStepC C549NLI1238.preC C549NLI1238.hstepC
      C549NLI1238.c549Check
      (hpre610_of_preC C549NLI1238.piLit C549NLI1238.preC fun _ => rfl)
      C549NLI1238.piSJet rfl (fun _ _ => rfl) ⟨(6698589224821 : Int), 99999999999⟩ ⟨(66985892248211 : Int), 999999999999⟩ ⟨(2212119145023 : Int), 39999999999⟩ ⟨(76914238445927 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1238.leaf_pos x hmem

/-- Leaf `1239` (= `leafB 21`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf21 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 21).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1239.ctxC.D := hx
  have hsrc : (pnodes ⟨(700286688751 : Int), 9999999999⟩ ⟨(70028668875101 : Int), 999999999999⟩ ⟨(29198508192467 : Int), 499999999999⟩ ⟨(79986357625377 : Int), 999999999999⟩).map PNode6.src = C549NLI1239.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1239.c549Cert C549NLI1239.ctxC
      C549NLI1239.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1239.c549Cert C549NLI1239.ctxC
      C549NLI1239.sStepC C549NLI1239.preC C549NLI1239.hstepC
      C549NLI1239.c549Check
      (hpre610_of_preC C549NLI1239.piLit C549NLI1239.preC fun _ => rfl)
      C549NLI1239.piSJet rfl (fun _ _ => rfl) ⟨(700286688751 : Int), 9999999999⟩ ⟨(70028668875101 : Int), 999999999999⟩ ⟨(29198508192467 : Int), 499999999999⟩ ⟨(79986357625377 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1239.leaf_pos x hmem

/-- Leaf `1240` (= `leafB 22`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf22 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 22).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1240.ctxC.D := hx
  have hsrc : (pnodes ⟨(34977756588877 : Int), 499999999999⟩ ⟨(13991102635551 : Int), 199999999999⟩ ⟨(58340163265943 : Int), 999999999999⟩ ⟨(79899768447907 : Int), 999999999999⟩).map PNode6.src = C549NLI1240.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1240.c549Cert C549NLI1240.ctxC
      C549NLI1240.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1240.c549Cert C549NLI1240.ctxC
      C549NLI1240.sStepC C549NLI1240.preC C549NLI1240.hstepC
      C549NLI1240.c549Check
      (hpre610_of_preC C549NLI1240.piLit C549NLI1240.preC fun _ => rfl)
      C549NLI1240.piSJet rfl (fun _ _ => rfl) ⟨(34977756588877 : Int), 499999999999⟩ ⟨(13991102635551 : Int), 199999999999⟩ ⟨(58340163265943 : Int), 999999999999⟩ ⟨(79899768447907 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1240.leaf_pos x hmem

/-- Leaf `1241` (= `leafB 23`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf23 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 23).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1241.ctxC.D := hx
  have hsrc : (pnodes ⟨(73035840277047 : Int), 999999999999⟩ ⟨(9129480034631 : Int), 124999999999⟩ ⟨(30720839705937 : Int), 499999999999⟩ ⟨(20756607323027 : Int), 249999999999⟩).map PNode6.src = C549NLI1241.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1241.c549Cert C549NLI1241.ctxC
      C549NLI1241.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1241.c549Cert C549NLI1241.ctxC
      C549NLI1241.sStepC C549NLI1241.preC C549NLI1241.hstepC
      C549NLI1241.c549Check
      (hpre610_of_preC C549NLI1241.piLit C549NLI1241.preC fun _ => rfl)
      C549NLI1241.piSJet rfl (fun _ _ => rfl) ⟨(73035840277047 : Int), 999999999999⟩ ⟨(9129480034631 : Int), 124999999999⟩ ⟨(30720839705937 : Int), 499999999999⟩ ⟨(20756607323027 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1241.leaf_pos x hmem

/-- Leaf `1242` (= `leafB 24`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf24 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 24).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1242.ctxC.D := hx
  have hsrc : (pnodes ⟨(70798123413129 : Int), 999999999999⟩ ⟨(7079812341313 : Int), 99999999999⟩ ⟨(56822441653103 : Int), 999999999999⟩ ⟨(82437604782169 : Int), 999999999999⟩).map PNode6.src = C549NLI1242.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1242.c549Cert C549NLI1242.ctxC
      C549NLI1242.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1242.c549Cert C549NLI1242.ctxC
      C549NLI1242.sStepC C549NLI1242.preC C549NLI1242.hstepC
      C549NLI1242.c549Check
      (hpre610_of_preC C549NLI1242.piLit C549NLI1242.preC fun _ => rfl)
      C549NLI1242.piSJet rfl (fun _ _ => rfl) ⟨(70798123413129 : Int), 999999999999⟩ ⟨(7079812341313 : Int), 99999999999⟩ ⟨(56822441653103 : Int), 999999999999⟩ ⟨(82437604782169 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1242.leaf_pos x hmem

/-- Leaf `1243` (= `leafB 25`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf25 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 25).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1243.ctxC.D := hx
  have hsrc : (pnodes ⟨(18400919244207 : Int), 249999999999⟩ ⟨(73603676976829 : Int), 999999999999⟩ ⟨(2980018553229 : Int), 49999999999⟩ ⟨(4266965636721 : Int), 49999999999⟩).map PNode6.src = C549NLI1243.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1243.c549Cert C549NLI1243.ctxC
      C549NLI1243.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1243.c549Cert C549NLI1243.ctxC
      C549NLI1243.sStepC C549NLI1243.preC C549NLI1243.hstepC
      C549NLI1243.c549Check
      (hpre610_of_preC C549NLI1243.piLit C549NLI1243.preC fun _ => rfl)
      C549NLI1243.piSJet rfl (fun _ _ => rfl) ⟨(18400919244207 : Int), 249999999999⟩ ⟨(73603676976829 : Int), 999999999999⟩ ⟨(2980018553229 : Int), 49999999999⟩ ⟨(4266965636721 : Int), 49999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1243.leaf_pos x hmem

/-- Leaf `1244` (= `leafB 26`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf26 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 26).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1244.ctxC.D := hx
  have hsrc : (pnodes ⟨(13999394556827 : Int), 199999999999⟩ ⟨(8749621598017 : Int), 124999999999⟩ ⟨(14590261489101 : Int), 249999999999⟩ ⟨(79957117961821 : Int), 999999999999⟩).map PNode6.src = C549NLI1244.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1244.c549Cert C549NLI1244.ctxC
      C549NLI1244.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1244.c549Cert C549NLI1244.ctxC
      C549NLI1244.sStepC C549NLI1244.preC C549NLI1244.hstepC
      C549NLI1244.c549Check
      (hpre610_of_preC C549NLI1244.piLit C549NLI1244.preC fun _ => rfl)
      C549NLI1244.piSJet rfl (fun _ _ => rfl) ⟨(13999394556827 : Int), 199999999999⟩ ⟨(8749621598017 : Int), 124999999999⟩ ⟨(14590261489101 : Int), 249999999999⟩ ⟨(79957117961821 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1244.leaf_pos x hmem

/-- Leaf `1245` (= `leafB 27`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf27 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 27).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1245.ctxC.D := hx
  have hsrc : (pnodes ⟨(73035840277047 : Int), 999999999999⟩ ⟨(9129480034631 : Int), 124999999999⟩ ⟨(30720839705937 : Int), 499999999999⟩ ⟨(20756607323027 : Int), 249999999999⟩).map PNode6.src = C549NLI1245.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1245.c549Cert C549NLI1245.ctxC
      C549NLI1245.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1245.c549Cert C549NLI1245.ctxC
      C549NLI1245.sStepC C549NLI1245.preC C549NLI1245.hstepC
      C549NLI1245.c549Check
      (hpre610_of_preC C549NLI1245.piLit C549NLI1245.preC fun _ => rfl)
      C549NLI1245.piSJet rfl (fun _ _ => rfl) ⟨(73035840277047 : Int), 999999999999⟩ ⟨(9129480034631 : Int), 124999999999⟩ ⟨(30720839705937 : Int), 499999999999⟩ ⟨(20756607323027 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1245.leaf_pos x hmem

/-- Leaf `1246` (= `leafB 28`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf28 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 28).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1246.ctxC.D := hx
  have hsrc : (pnodes ⟨(74664431006309 : Int), 999999999999⟩ ⟨(7466443100631 : Int), 99999999999⟩ ⟨(12054359441237 : Int), 199999999999⟩ ⟨(86699855689201 : Int), 999999999999⟩).map PNode6.src = C549NLI1246.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1246.c549Cert C549NLI1246.ctxC
      C549NLI1246.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1246.c549Cert C549NLI1246.ctxC
      C549NLI1246.sStepC C549NLI1246.preC C549NLI1246.hstepC
      C549NLI1246.c549Check
      (hpre610_of_preC C549NLI1246.piLit C549NLI1246.preC fun _ => rfl)
      C549NLI1246.piSJet rfl (fun _ _ => rfl) ⟨(74664431006309 : Int), 999999999999⟩ ⟨(7466443100631 : Int), 99999999999⟩ ⟨(12054359441237 : Int), 199999999999⟩ ⟨(86699855689201 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1246.leaf_pos x hmem

/-- Leaf `1247` (= `leafB 29`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf29 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 29).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1247.ctxC.D := hx
  have hsrc : (pnodes ⟨(665475869523 : Int), 9999999999⟩ ⟨(66547586952301 : Int), 999999999999⟩ ⟨(1128135901547 : Int), 19999999999⟩ ⟨(75335490490537 : Int), 999999999999⟩).map PNode6.src = C549NLI1247.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1247.c549Cert C549NLI1247.ctxC
      C549NLI1247.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1247.c549Cert C549NLI1247.ctxC
      C549NLI1247.sStepC C549NLI1247.preC C549NLI1247.hstepC
      C549NLI1247.c549Check
      (hpre610_of_preC C549NLI1247.piLit C549NLI1247.preC fun _ => rfl)
      C549NLI1247.piSJet rfl (fun _ _ => rfl) ⟨(665475869523 : Int), 9999999999⟩ ⟨(66547586952301 : Int), 999999999999⟩ ⟨(1128135901547 : Int), 19999999999⟩ ⟨(75335490490537 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1247.leaf_pos x hmem

/-- Leaf `1248` (= `leafB 30`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf30 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 30).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1248.ctxC.D := hx
  have hsrc : (pnodes ⟨(68062619884461 : Int), 999999999999⟩ ⟨(34031309942231 : Int), 499999999999⟩ ⟨(14368052065607 : Int), 249999999999⟩ ⟨(77213895954767 : Int), 999999999999⟩).map PNode6.src = C549NLI1248.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1248.c549Cert C549NLI1248.ctxC
      C549NLI1248.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1248.c549Cert C549NLI1248.ctxC
      C549NLI1248.sStepC C549NLI1248.preC C549NLI1248.hstepC
      C549NLI1248.c549Check
      (hpre610_of_preC C549NLI1248.piLit C549NLI1248.preC fun _ => rfl)
      C549NLI1248.piSJet rfl (fun _ _ => rfl) ⟨(68062619884461 : Int), 999999999999⟩ ⟨(34031309942231 : Int), 499999999999⟩ ⟨(14368052065607 : Int), 249999999999⟩ ⟨(77213895954767 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1248.leaf_pos x hmem

/-- Leaf `1249` (= `leafB 31`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf31 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 31).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1249.ctxC.D := hx
  have hsrc : (pnodes ⟨(14098529799459 : Int), 199999999999⟩ ⟨(4405790562331 : Int), 62499999999⟩ ⟨(29246653396371 : Int), 499999999999⟩ ⟨(80727691567157 : Int), 999999999999⟩).map PNode6.src = C549NLI1249.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1249.c549Cert C549NLI1249.ctxC
      C549NLI1249.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1249.c549Cert C549NLI1249.ctxC
      C549NLI1249.sStepC C549NLI1249.preC C549NLI1249.hstepC
      C549NLI1249.c549Check
      (hpre610_of_preC C549NLI1249.piLit C549NLI1249.preC fun _ => rfl)
      C549NLI1249.piSJet rfl (fun _ _ => rfl) ⟨(14098529799459 : Int), 199999999999⟩ ⟨(4405790562331 : Int), 62499999999⟩ ⟨(29246653396371 : Int), 499999999999⟩ ⟨(80727691567157 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1249.leaf_pos x hmem

/-- Leaf `1250` (= `leafB 32`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf32 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 32).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1250.ctxC.D := hx
  have hsrc : (pnodes ⟨(14098529799459 : Int), 199999999999⟩ ⟨(4405790562331 : Int), 62499999999⟩ ⟨(29246653396371 : Int), 499999999999⟩ ⟨(80727691567157 : Int), 999999999999⟩).map PNode6.src = C549NLI1250.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1250.c549Cert C549NLI1250.ctxC
      C549NLI1250.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1250.c549Cert C549NLI1250.ctxC
      C549NLI1250.sStepC C549NLI1250.preC C549NLI1250.hstepC
      C549NLI1250.c549Check
      (hpre610_of_preC C549NLI1250.piLit C549NLI1250.preC fun _ => rfl)
      C549NLI1250.piSJet rfl (fun _ _ => rfl) ⟨(14098529799459 : Int), 199999999999⟩ ⟨(4405790562331 : Int), 62499999999⟩ ⟨(29246653396371 : Int), 499999999999⟩ ⟨(80727691567157 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1250.leaf_pos x hmem

/-- Leaf `1251` (= `leafB 33`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf33 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 33).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1251.ctxC.D := hx
  have hsrc : (pnodes ⟨(36847358518929 : Int), 499999999999⟩ ⟨(73694717037859 : Int), 999999999999⟩ ⟨(30875784048637 : Int), 499999999999⟩ ⟨(83955741174191 : Int), 999999999999⟩).map PNode6.src = C549NLI1251.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1251.c549Cert C549NLI1251.ctxC
      C549NLI1251.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1251.c549Cert C549NLI1251.ctxC
      C549NLI1251.sStepC C549NLI1251.preC C549NLI1251.hstepC
      C549NLI1251.c549Check
      (hpre610_of_preC C549NLI1251.piLit C549NLI1251.preC fun _ => rfl)
      C549NLI1251.piSJet rfl (fun _ _ => rfl) ⟨(36847358518929 : Int), 499999999999⟩ ⟨(73694717037859 : Int), 999999999999⟩ ⟨(30875784048637 : Int), 499999999999⟩ ⟨(83955741174191 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1251.leaf_pos x hmem

/-- Leaf `1252` (= `leafB 34`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf34 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 34).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1252.ctxC.D := hx
  have hsrc : (pnodes ⟨(64622316076867 : Int), 999999999999⟩ ⟨(16155579019217 : Int), 249999999999⟩ ⟨(710242949281 : Int), 12499999999⟩ ⟨(559215626817 : Int), 7812499999⟩).map PNode6.src = C549NLI1252.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1252.c549Cert C549NLI1252.ctxC
      C549NLI1252.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1252.c549Cert C549NLI1252.ctxC
      C549NLI1252.sStepC C549NLI1252.preC C549NLI1252.hstepC
      C549NLI1252.c549Check
      (hpre610_of_preC C549NLI1252.piLit C549NLI1252.preC fun _ => rfl)
      C549NLI1252.piSJet rfl (fun _ _ => rfl) ⟨(64622316076867 : Int), 999999999999⟩ ⟨(16155579019217 : Int), 249999999999⟩ ⟨(710242949281 : Int), 12499999999⟩ ⟨(559215626817 : Int), 7812499999⟩ hsrc
  rw [← hgen]
  exact C549NLI1252.leaf_pos x hmem

/-- Leaf `1253` (= `leafB 35`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf35 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 35).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1253.ctxC.D := hx
  have hsrc : (pnodes ⟨(31633786654591 : Int), 499999999999⟩ ⟨(63267573309183 : Int), 999999999999⟩ ⟨(56279869197001 : Int), 999999999999⟩ ⟨(34778398425007 : Int), 499999999999⟩).map PNode6.src = C549NLI1253.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1253.c549Cert C549NLI1253.ctxC
      C549NLI1253.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1253.c549Cert C549NLI1253.ctxC
      C549NLI1253.sStepC C549NLI1253.preC C549NLI1253.hstepC
      C549NLI1253.c549Check
      (hpre610_of_preC C549NLI1253.piLit C549NLI1253.preC fun _ => rfl)
      C549NLI1253.piSJet rfl (fun _ _ => rfl) ⟨(31633786654591 : Int), 499999999999⟩ ⟨(63267573309183 : Int), 999999999999⟩ ⟨(56279869197001 : Int), 999999999999⟩ ⟨(34778398425007 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1253.leaf_pos x hmem

/-- Leaf `1254` (= `leafB 36`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf36 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 36).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1254.ctxC.D := hx
  have hsrc : (pnodes ⟨(16300055898747 : Int), 249999999999⟩ ⟨(65200223594989 : Int), 999999999999⟩ ⟨(29184248612861 : Int), 499999999999⟩ ⟨(71381067835133 : Int), 999999999999⟩).map PNode6.src = C549NLI1254.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1254.c549Cert C549NLI1254.ctxC
      C549NLI1254.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1254.c549Cert C549NLI1254.ctxC
      C549NLI1254.sStepC C549NLI1254.preC C549NLI1254.hstepC
      C549NLI1254.c549Check
      (hpre610_of_preC C549NLI1254.piLit C549NLI1254.preC fun _ => rfl)
      C549NLI1254.piSJet rfl (fun _ _ => rfl) ⟨(16300055898747 : Int), 249999999999⟩ ⟨(65200223594989 : Int), 999999999999⟩ ⟨(29184248612861 : Int), 499999999999⟩ ⟨(71381067835133 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1254.leaf_pos x hmem

/-- Leaf `1255` (= `leafB 37`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf37 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 37).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1255.ctxC.D := hx
  have hsrc : (pnodes ⟨(66344244732327 : Int), 999999999999⟩ ⟨(8293030591541 : Int), 124999999999⟩ ⟨(58005901418951 : Int), 999999999999⟩ ⟨(73745732207233 : Int), 999999999999⟩).map PNode6.src = C549NLI1255.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1255.c549Cert C549NLI1255.ctxC
      C549NLI1255.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1255.c549Cert C549NLI1255.ctxC
      C549NLI1255.sStepC C549NLI1255.preC C549NLI1255.hstepC
      C549NLI1255.c549Check
      (hpre610_of_preC C549NLI1255.piLit C549NLI1255.preC fun _ => rfl)
      C549NLI1255.piSJet rfl (fun _ _ => rfl) ⟨(66344244732327 : Int), 999999999999⟩ ⟨(8293030591541 : Int), 124999999999⟩ ⟨(58005901418951 : Int), 999999999999⟩ ⟨(73745732207233 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1255.leaf_pos x hmem

/-- Leaf `1256` (= `leafB 38`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf38 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 38).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1256.ctxC.D := hx
  have hsrc : (pnodes ⟨(67300310427713 : Int), 999999999999⟩ ⟨(33650155213857 : Int), 499999999999⟩ ⟨(28840176689367 : Int), 499999999999⟩ ⟨(3785379902149 : Int), 49999999999⟩).map PNode6.src = C549NLI1256.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1256.c549Cert C549NLI1256.ctxC
      C549NLI1256.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1256.c549Cert C549NLI1256.ctxC
      C549NLI1256.sStepC C549NLI1256.preC C549NLI1256.hstepC
      C549NLI1256.c549Check
      (hpre610_of_preC C549NLI1256.piLit C549NLI1256.preC fun _ => rfl)
      C549NLI1256.piSJet rfl (fun _ _ => rfl) ⟨(67300310427713 : Int), 999999999999⟩ ⟨(33650155213857 : Int), 499999999999⟩ ⟨(28840176689367 : Int), 499999999999⟩ ⟨(3785379902149 : Int), 49999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1256.leaf_pos x hmem

/-- Leaf `1257` (= `leafB 39`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf39 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 39).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1257.ctxC.D := hx
  have hsrc : (pnodes ⟨(65836730414307 : Int), 999999999999⟩ ⟨(16459182603577 : Int), 249999999999⟩ ⟨(28773358704369 : Int), 499999999999⟩ ⟨(18298438216777 : Int), 249999999999⟩).map PNode6.src = C549NLI1257.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1257.c549Cert C549NLI1257.ctxC
      C549NLI1257.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1257.c549Cert C549NLI1257.ctxC
      C549NLI1257.sStepC C549NLI1257.preC C549NLI1257.hstepC
      C549NLI1257.c549Check
      (hpre610_of_preC C549NLI1257.piLit C549NLI1257.preC fun _ => rfl)
      C549NLI1257.piSJet rfl (fun _ _ => rfl) ⟨(65836730414307 : Int), 999999999999⟩ ⟨(16459182603577 : Int), 249999999999⟩ ⟨(28773358704369 : Int), 499999999999⟩ ⟨(18298438216777 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1257.leaf_pos x hmem

/-- Leaf `1258` (= `leafB 40`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf40 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 40).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1258.ctxC.D := hx
  have hsrc : (pnodes ⟨(62981601666979 : Int), 999999999999⟩ ⟨(3149080083349 : Int), 49999999999⟩ ⟨(14346017620359 : Int), 249999999999⟩ ⟨(17030180474781 : Int), 249999999999⟩).map PNode6.src = C549NLI1258.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1258.c549Cert C549NLI1258.ctxC
      C549NLI1258.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1258.c549Cert C549NLI1258.ctxC
      C549NLI1258.sStepC C549NLI1258.preC C549NLI1258.hstepC
      C549NLI1258.c549Check
      (hpre610_of_preC C549NLI1258.piLit C549NLI1258.preC fun _ => rfl)
      C549NLI1258.piSJet rfl (fun _ _ => rfl) ⟨(62981601666979 : Int), 999999999999⟩ ⟨(3149080083349 : Int), 49999999999⟩ ⟨(14346017620359 : Int), 249999999999⟩ ⟨(17030180474781 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1258.leaf_pos x hmem

/-- Leaf `1259` (= `leafB 41`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf41 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 41).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1259.ctxC.D := hx
  have hsrc : (pnodes ⟨(62418912439161 : Int), 999999999999⟩ ⟨(31209456219581 : Int), 499999999999⟩ ⟨(58279686057741 : Int), 999999999999⟩ ⟨(6630022212019 : Int), 99999999999⟩).map PNode6.src = C549NLI1259.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1259.c549Cert C549NLI1259.ctxC
      C549NLI1259.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1259.c549Cert C549NLI1259.ctxC
      C549NLI1259.sStepC C549NLI1259.preC C549NLI1259.hstepC
      C549NLI1259.c549Check
      (hpre610_of_preC C549NLI1259.piLit C549NLI1259.preC fun _ => rfl)
      C549NLI1259.piSJet rfl (fun _ _ => rfl) ⟨(62418912439161 : Int), 999999999999⟩ ⟨(31209456219581 : Int), 499999999999⟩ ⟨(58279686057741 : Int), 999999999999⟩ ⟨(6630022212019 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1259.leaf_pos x hmem

/-- Leaf `1260` (= `leafB 42`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf42 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 42).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1260.ctxC.D := hx
  have hsrc : (pnodes ⟨(60765421002367 : Int), 999999999999⟩ ⟨(474729851581 : Int), 7812499999⟩ ⟨(5792496185793 : Int), 99999999999⟩ ⟨(31739453259891 : Int), 499999999999⟩).map PNode6.src = C549NLI1260.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1260.c549Cert C549NLI1260.ctxC
      C549NLI1260.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1260.c549Cert C549NLI1260.ctxC
      C549NLI1260.sStepC C549NLI1260.preC C549NLI1260.hstepC
      C549NLI1260.c549Check
      (hpre610_of_preC C549NLI1260.piLit C549NLI1260.preC fun _ => rfl)
      C549NLI1260.piSJet rfl (fun _ _ => rfl) ⟨(60765421002367 : Int), 999999999999⟩ ⟨(474729851581 : Int), 7812499999⟩ ⟨(5792496185793 : Int), 99999999999⟩ ⟨(31739453259891 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1260.leaf_pos x hmem

/-- Leaf `1261` (= `leafB 43`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf43 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 43).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1261.ctxC.D := hx
  have hsrc : (pnodes ⟨(1207960045369 : Int), 19999999999⟩ ⟨(60398002268451 : Int), 999999999999⟩ ⟨(29157116696807 : Int), 499999999999⟩ ⟨(7801529837709 : Int), 124999999999⟩).map PNode6.src = C549NLI1261.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1261.c549Cert C549NLI1261.ctxC
      C549NLI1261.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1261.c549Cert C549NLI1261.ctxC
      C549NLI1261.sStepC C549NLI1261.preC C549NLI1261.hstepC
      C549NLI1261.c549Check
      (hpre610_of_preC C549NLI1261.piLit C549NLI1261.preC fun _ => rfl)
      C549NLI1261.piSJet rfl (fun _ _ => rfl) ⟨(1207960045369 : Int), 19999999999⟩ ⟨(60398002268451 : Int), 999999999999⟩ ⟨(29157116696807 : Int), 499999999999⟩ ⟨(7801529837709 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1261.leaf_pos x hmem

/-- Leaf `1262` (= `leafB 44`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf44 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 44).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1262.ctxC.D := hx
  have hsrc : (pnodes ⟨(1190123250833 : Int), 19999999999⟩ ⟨(59506162541651 : Int), 999999999999⟩ ⟨(29035012592701 : Int), 499999999999⟩ ⟨(6090844716321 : Int), 99999999999⟩).map PNode6.src = C549NLI1262.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1262.c549Cert C549NLI1262.ctxC
      C549NLI1262.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1262.c549Cert C549NLI1262.ctxC
      C549NLI1262.sStepC C549NLI1262.preC C549NLI1262.hstepC
      C549NLI1262.c549Check
      (hpre610_of_preC C549NLI1262.piLit C549NLI1262.preC fun _ => rfl)
      C549NLI1262.piSJet rfl (fun _ _ => rfl) ⟨(1190123250833 : Int), 19999999999⟩ ⟨(59506162541651 : Int), 999999999999⟩ ⟨(29035012592701 : Int), 499999999999⟩ ⟨(6090844716321 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1262.leaf_pos x hmem

/-- Leaf `1263` (= `leafB 45`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf45 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 45).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1263.ctxC.D := hx
  have hsrc : (pnodes ⟨(14824656384073 : Int), 249999999999⟩ ⟨(59298625536293 : Int), 999999999999⟩ ⟨(58251076129153 : Int), 999999999999⟩ ⟨(12065597557987 : Int), 199999999999⟩).map PNode6.src = C549NLI1263.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1263.c549Cert C549NLI1263.ctxC
      C549NLI1263.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1263.c549Cert C549NLI1263.ctxC
      C549NLI1263.sStepC C549NLI1263.preC C549NLI1263.hstepC
      C549NLI1263.c549Check
      (hpre610_of_preC C549NLI1263.piLit C549NLI1263.preC fun _ => rfl)
      C549NLI1263.piSJet rfl (fun _ _ => rfl) ⟨(14824656384073 : Int), 249999999999⟩ ⟨(59298625536293 : Int), 999999999999⟩ ⟨(58251076129153 : Int), 999999999999⟩ ⟨(12065597557987 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1263.leaf_pos x hmem

/-- Leaf `1264` (= `leafB 46`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf46 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 46).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1264.ctxC.D := hx
  have hsrc : (pnodes ⟨(59156952829273 : Int), 999999999999⟩ ⟨(29578476414637 : Int), 499999999999⟩ ⟨(29050565139301 : Int), 499999999999⟩ ⟨(6019425883287 : Int), 99999999999⟩).map PNode6.src = C549NLI1264.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1264.c549Cert C549NLI1264.ctxC
      C549NLI1264.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1264.c549Cert C549NLI1264.ctxC
      C549NLI1264.sStepC C549NLI1264.preC C549NLI1264.hstepC
      C549NLI1264.c549Check
      (hpre610_of_preC C549NLI1264.piLit C549NLI1264.preC fun _ => rfl)
      C549NLI1264.piSJet rfl (fun _ _ => rfl) ⟨(59156952829273 : Int), 999999999999⟩ ⟨(29578476414637 : Int), 499999999999⟩ ⟨(29050565139301 : Int), 499999999999⟩ ⟨(6019425883287 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1264.leaf_pos x hmem

/-- Leaf `1265` (= `leafB 47`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf47 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 47).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1265.ctxC.D := hx
  have hsrc : (pnodes ⟨(5954113732497 : Int), 99999999999⟩ ⟨(59541137324971 : Int), 999999999999⟩ ⟨(116834483669 : Int), 1999999999⟩ ⟨(60644207673541 : Int), 999999999999⟩).map PNode6.src = C549NLI1265.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1265.c549Cert C549NLI1265.ctxC
      C549NLI1265.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1265.c549Cert C549NLI1265.ctxC
      C549NLI1265.sStepC C549NLI1265.preC C549NLI1265.hstepC
      C549NLI1265.c549Check
      (hpre610_of_preC C549NLI1265.piLit C549NLI1265.preC fun _ => rfl)
      C549NLI1265.piSJet rfl (fun _ _ => rfl) ⟨(5954113732497 : Int), 99999999999⟩ ⟨(59541137324971 : Int), 999999999999⟩ ⟨(116834483669 : Int), 1999999999⟩ ⟨(60644207673541 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1265.leaf_pos x hmem

/-- Leaf `1266` (= `leafB 48`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf48 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 48).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1266.ctxC.D := hx
  have hsrc : (pnodes ⟨(59697487634539 : Int), 999999999999⟩ ⟨(2984874381727 : Int), 49999999999⟩ ⟨(233652473483 : Int), 3999999999⟩ ⟨(60954800155169 : Int), 999999999999⟩).map PNode6.src = C549NLI1266.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1266.c549Cert C549NLI1266.ctxC
      C549NLI1266.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1266.c549Cert C549NLI1266.ctxC
      C549NLI1266.sStepC C549NLI1266.preC C549NLI1266.hstepC
      C549NLI1266.c549Check
      (hpre610_of_preC C549NLI1266.piLit C549NLI1266.preC fun _ => rfl)
      C549NLI1266.piSJet rfl (fun _ _ => rfl) ⟨(59697487634539 : Int), 999999999999⟩ ⟨(2984874381727 : Int), 49999999999⟩ ⟨(233652473483 : Int), 3999999999⟩ ⟨(60954800155169 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1266.leaf_pos x hmem

/-- Leaf `1267` (= `leafB 49`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf49 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 49).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1267.ctxC.D := hx
  have hsrc : (pnodes ⟨(30068995657917 : Int), 499999999999⟩ ⟨(12027598263167 : Int), 199999999999⟩ ⟨(11735254367729 : Int), 199999999999⟩ ⟨(480976682871 : Int), 7812499999⟩).map PNode6.src = C549NLI1267.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1267.c549Cert C549NLI1267.ctxC
      C549NLI1267.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1267.c549Cert C549NLI1267.ctxC
      C549NLI1267.sStepC C549NLI1267.preC C549NLI1267.hstepC
      C549NLI1267.c549Check
      (hpre610_of_preC C549NLI1267.piLit C549NLI1267.preC fun _ => rfl)
      C549NLI1267.piSJet rfl (fun _ _ => rfl) ⟨(30068995657917 : Int), 499999999999⟩ ⟨(12027598263167 : Int), 199999999999⟩ ⟨(11735254367729 : Int), 199999999999⟩ ⟨(480976682871 : Int), 7812499999⟩ hsrc
  rw [← hgen]
  exact C549NLI1267.leaf_pos x hmem

/-- Leaf `1268` (= `leafB 50`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf50 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 50).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1268.ctxC.D := hx
  have hsrc : (pnodes ⟨(60444453858119 : Int), 999999999999⟩ ⟨(1511111346453 : Int), 24999999999⟩ ⟨(58663662444609 : Int), 999999999999⟩ ⟨(31087130428031 : Int), 499999999999⟩).map PNode6.src = C549NLI1268.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1268.c549Cert C549NLI1268.ctxC
      C549NLI1268.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1268.c549Cert C549NLI1268.ctxC
      C549NLI1268.sStepC C549NLI1268.preC C549NLI1268.hstepC
      C549NLI1268.c549Check
      (hpre610_of_preC C549NLI1268.piLit C549NLI1268.preC fun _ => rfl)
      C549NLI1268.piSJet rfl (fun _ _ => rfl) ⟨(60444453858119 : Int), 999999999999⟩ ⟨(1511111346453 : Int), 24999999999⟩ ⟨(58663662444609 : Int), 999999999999⟩ ⟨(31087130428031 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1268.leaf_pos x hmem

/-- Leaf `1269` (= `leafB 51`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf51 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 51).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1269.ctxC.D := hx
  have hsrc : (pnodes ⟨(15219265345219 : Int), 249999999999⟩ ⟨(60877061380877 : Int), 999999999999⟩ ⟨(5864244007861 : Int), 99999999999⟩ ⟨(63032510868351 : Int), 999999999999⟩).map PNode6.src = C549NLI1269.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1269.c549Cert C549NLI1269.ctxC
      C549NLI1269.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1269.c549Cert C549NLI1269.ctxC
      C549NLI1269.sStepC C549NLI1269.preC C549NLI1269.hstepC
      C549NLI1269.c549Check
      (hpre610_of_preC C549NLI1269.piLit C549NLI1269.preC fun _ => rfl)
      C549NLI1269.piSJet rfl (fun _ _ => rfl) ⟨(15219265345219 : Int), 249999999999⟩ ⟨(60877061380877 : Int), 999999999999⟩ ⟨(5864244007861 : Int), 99999999999⟩ ⟨(63032510868351 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1269.leaf_pos x hmem

/-- Leaf `1270` (= `leafB 52`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf52 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 52).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1270.ctxC.D := hx
  have hsrc : (pnodes ⟨(61179862771437 : Int), 999999999999⟩ ⟨(30589931385719 : Int), 499999999999⟩ ⟨(58625374242623 : Int), 999999999999⟩ ⟨(6214051211 : Int), 97656249⟩).map PNode6.src = C549NLI1270.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1270.c549Cert C549NLI1270.ctxC
      C549NLI1270.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1270.c549Cert C549NLI1270.ctxC
      C549NLI1270.sStepC C549NLI1270.preC C549NLI1270.hstepC
      C549NLI1270.c549Check
      (hpre610_of_preC C549NLI1270.piLit C549NLI1270.preC fun _ => rfl)
      C549NLI1270.piSJet rfl (fun _ _ => rfl) ⟨(61179862771437 : Int), 999999999999⟩ ⟨(30589931385719 : Int), 499999999999⟩ ⟨(58625374242623 : Int), 999999999999⟩ ⟨(6214051211 : Int), 97656249⟩ hsrc
  rw [← hgen]
  exact C549NLI1270.leaf_pos x hmem

/-- Leaf `1271` (= `leafB 53`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf53 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 53).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1271.ctxC.D := hx
  have hsrc : (pnodes ⟨(12398079378409 : Int), 199999999999⟩ ⟨(30995198446023 : Int), 499999999999⟩ ⟨(7382291584811 : Int), 124999999999⟩ ⟨(8098738284163 : Int), 124999999999⟩).map PNode6.src = C549NLI1271.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1271.c549Cert C549NLI1271.ctxC
      C549NLI1271.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1271.c549Cert C549NLI1271.ctxC
      C549NLI1271.sStepC C549NLI1271.preC C549NLI1271.hstepC
      C549NLI1271.c549Check
      (hpre610_of_preC C549NLI1271.piLit C549NLI1271.preC fun _ => rfl)
      C549NLI1271.piSJet rfl (fun _ _ => rfl) ⟨(12398079378409 : Int), 199999999999⟩ ⟨(30995198446023 : Int), 499999999999⟩ ⟨(7382291584811 : Int), 124999999999⟩ ⟨(8098738284163 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1271.leaf_pos x hmem

/-- Leaf `1272` (= `leafB 54`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf54 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 54).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1272.ctxC.D := hx
  have hsrc : (pnodes ⟨(15643338295781 : Int), 249999999999⟩ ⟨(100117365093 : Int), 1599999999⟩ ⟨(59006085648703 : Int), 999999999999⟩ ⟨(65947940935089 : Int), 999999999999⟩).map PNode6.src = C549NLI1272.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1272.c549Cert C549NLI1272.ctxC
      C549NLI1272.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1272.c549Cert C549NLI1272.ctxC
      C549NLI1272.sStepC C549NLI1272.preC C549NLI1272.hstepC
      C549NLI1272.c549Check
      (hpre610_of_preC C549NLI1272.piLit C549NLI1272.preC fun _ => rfl)
      C549NLI1272.piSJet rfl (fun _ _ => rfl) ⟨(15643338295781 : Int), 249999999999⟩ ⟨(100117365093 : Int), 1599999999⟩ ⟨(59006085648703 : Int), 999999999999⟩ ⟨(65947940935089 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1272.leaf_pos x hmem

/-- Leaf `1273` (= `leafB 55`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf55 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 55).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1273.ctxC.D := hx
  have hsrc : (pnodes ⟨(63356512426929 : Int), 999999999999⟩ ⟨(6335651242693 : Int), 99999999999⟩ ⟨(58917981134817 : Int), 999999999999⟩ ⟨(13500765656517 : Int), 199999999999⟩).map PNode6.src = C549NLI1273.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1273.c549Cert C549NLI1273.ctxC
      C549NLI1273.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1273.c549Cert C549NLI1273.ctxC
      C549NLI1273.sStepC C549NLI1273.preC C549NLI1273.hstepC
      C549NLI1273.c549Check
      (hpre610_of_preC C549NLI1273.piLit C549NLI1273.preC fun _ => rfl)
      C549NLI1273.piSJet rfl (fun _ _ => rfl) ⟨(63356512426929 : Int), 999999999999⟩ ⟨(6335651242693 : Int), 99999999999⟩ ⟨(58917981134817 : Int), 999999999999⟩ ⟨(13500765656517 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1273.leaf_pos x hmem

/-- Leaf `1274` (= `leafB 56`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf56 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 56).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1274.ctxC.D := hx
  have hsrc : (pnodes ⟨(12785464692493 : Int), 199999999999⟩ ⟨(31963661731233 : Int), 499999999999⟩ ⟨(58844871970353 : Int), 999999999999⟩ ⟨(13726888085713 : Int), 199999999999⟩).map PNode6.src = C549NLI1274.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1274.c549Cert C549NLI1274.ctxC
      C549NLI1274.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1274.c549Cert C549NLI1274.ctxC
      C549NLI1274.sStepC C549NLI1274.preC C549NLI1274.hstepC
      C549NLI1274.c549Check
      (hpre610_of_preC C549NLI1274.piLit C549NLI1274.preC fun _ => rfl)
      C549NLI1274.piSJet rfl (fun _ _ => rfl) ⟨(12785464692493 : Int), 199999999999⟩ ⟨(31963661731233 : Int), 499999999999⟩ ⟨(58844871970353 : Int), 999999999999⟩ ⟨(13726888085713 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1274.leaf_pos x hmem

/-- Leaf `1275` (= `leafB 57`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf57 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 57).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1275.ctxC.D := hx
  have hsrc : (pnodes ⟨(65298122881207 : Int), 999999999999⟩ ⟨(8162265360151 : Int), 124999999999⟩ ⟨(59345532925507 : Int), 999999999999⟩ ⟨(3537583011537 : Int), 49999999999⟩).map PNode6.src = C549NLI1275.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1275.c549Cert C549NLI1275.ctxC
      C549NLI1275.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1275.c549Cert C549NLI1275.ctxC
      C549NLI1275.sStepC C549NLI1275.preC C549NLI1275.hstepC
      C549NLI1275.c549Check
      (hpre610_of_preC C549NLI1275.piLit C549NLI1275.preC fun _ => rfl)
      C549NLI1275.piSJet rfl (fun _ _ => rfl) ⟨(65298122881207 : Int), 999999999999⟩ ⟨(8162265360151 : Int), 124999999999⟩ ⟨(59345532925507 : Int), 999999999999⟩ ⟨(3537583011537 : Int), 49999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1275.leaf_pos x hmem

/-- Leaf `1276` (= `leafB 58`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf58 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 58).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1276.ctxC.D := hx
  have hsrc : (pnodes ⟨(66363707937299 : Int), 999999999999⟩ ⟨(663637079373 : Int), 9999999999⟩ ⟨(14779950884099 : Int), 249999999999⟩ ⟨(4555702252823 : Int), 62499999999⟩).map PNode6.src = C549NLI1276.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1276.c549Cert C549NLI1276.ctxC
      C549NLI1276.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1276.c549Cert C549NLI1276.ctxC
      C549NLI1276.sStepC C549NLI1276.preC C549NLI1276.hstepC
      C549NLI1276.c549Check
      (hpre610_of_preC C549NLI1276.piLit C549NLI1276.preC fun _ => rfl)
      C549NLI1276.piSJet rfl (fun _ _ => rfl) ⟨(66363707937299 : Int), 999999999999⟩ ⟨(663637079373 : Int), 9999999999⟩ ⟨(14779950884099 : Int), 249999999999⟩ ⟨(4555702252823 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1276.leaf_pos x hmem

/-- Leaf `1277` (= `leafB 59`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf59 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 59).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1277.ctxC.D := hx
  have hsrc : (pnodes ⟨(13563004861923 : Int), 199999999999⟩ ⟨(4238439019351 : Int), 62499999999⟩ ⟨(59693938081403 : Int), 999999999999⟩ ⟨(75062565907123 : Int), 999999999999⟩).map PNode6.src = C549NLI1277.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1277.c549Cert C549NLI1277.ctxC
      C549NLI1277.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1277.c549Cert C549NLI1277.ctxC
      C549NLI1277.sStepC C549NLI1277.preC C549NLI1277.hstepC
      C549NLI1277.c549Check
      (hpre610_of_preC C549NLI1277.piLit C549NLI1277.preC fun _ => rfl)
      C549NLI1277.piSJet rfl (fun _ _ => rfl) ⟨(13563004861923 : Int), 199999999999⟩ ⟨(4238439019351 : Int), 62499999999⟩ ⟨(59693938081403 : Int), 999999999999⟩ ⟨(75062565907123 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1277.leaf_pos x hmem

/-- Leaf `1278` (= `leafB 60`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf60 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 60).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1278.ctxC.D := hx
  have hsrc : (pnodes ⟨(33188236593867 : Int), 499999999999⟩ ⟨(13275294637547 : Int), 199999999999⟩ ⟨(5912165985557 : Int), 99999999999⟩ ⟨(3645648680827 : Int), 49999999999⟩).map PNode6.src = C549NLI1278.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1278.c549Cert C549NLI1278.ctxC
      C549NLI1278.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1278.c549Cert C549NLI1278.ctxC
      C549NLI1278.sStepC C549NLI1278.preC C549NLI1278.hstepC
      C549NLI1278.c549Check
      (hpre610_of_preC C549NLI1278.piLit C549NLI1278.preC fun _ => rfl)
      C549NLI1278.piSJet rfl (fun _ _ => rfl) ⟨(33188236593867 : Int), 499999999999⟩ ⟨(13275294637547 : Int), 199999999999⟩ ⟨(5912165985557 : Int), 99999999999⟩ ⟨(3645648680827 : Int), 49999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1278.leaf_pos x hmem

/-- Leaf `1279` (= `leafB 61`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf61 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 61).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1279.ctxC.D := hx
  have hsrc : (pnodes ⟨(34221857327781 : Int), 499999999999⟩ ⟨(68443714655563 : Int), 999999999999⟩ ⟨(12270847764431 : Int), 199999999999⟩ ⟨(74864821713927 : Int), 999999999999⟩).map PNode6.src = C549NLI1279.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1279.c549Cert C549NLI1279.ctxC
      C549NLI1279.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1279.c549Cert C549NLI1279.ctxC
      C549NLI1279.sStepC C549NLI1279.preC C549NLI1279.hstepC
      C549NLI1279.c549Check
      (hpre610_of_preC C549NLI1279.piLit C549NLI1279.preC fun _ => rfl)
      C549NLI1279.piSJet rfl (fun _ _ => rfl) ⟨(34221857327781 : Int), 499999999999⟩ ⟨(68443714655563 : Int), 999999999999⟩ ⟨(12270847764431 : Int), 199999999999⟩ ⟨(74864821713927 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1279.leaf_pos x hmem

/-- Leaf `1280` (= `leafB 62`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf62 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 62).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1280.ctxC.D := hx
  have hsrc : (pnodes ⟨(13563004861923 : Int), 199999999999⟩ ⟨(4238439019351 : Int), 62499999999⟩ ⟨(59693938081403 : Int), 999999999999⟩ ⟨(75062565907123 : Int), 999999999999⟩).map PNode6.src = C549NLI1280.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1280.c549Cert C549NLI1280.ctxC
      C549NLI1280.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1280.c549Cert C549NLI1280.ctxC
      C549NLI1280.sStepC C549NLI1280.preC C549NLI1280.hstepC
      C549NLI1280.c549Check
      (hpre610_of_preC C549NLI1280.piLit C549NLI1280.preC fun _ => rfl)
      C549NLI1280.piSJet rfl (fun _ _ => rfl) ⟨(13563004861923 : Int), 199999999999⟩ ⟨(4238439019351 : Int), 62499999999⟩ ⟨(59693938081403 : Int), 999999999999⟩ ⟨(75062565907123 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1280.leaf_pos x hmem

/-- Leaf `1281` (= `leafB 63`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf63 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 63).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1281.ctxC.D := hx
  have hsrc : (pnodes ⟨(66363707937299 : Int), 999999999999⟩ ⟨(663637079373 : Int), 9999999999⟩ ⟨(29561232282077 : Int), 499999999999⟩ ⟨(72889077688189 : Int), 999999999999⟩).map PNode6.src = C549NLI1281.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1281.c549Cert C549NLI1281.ctxC
      C549NLI1281.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1281.c549Cert C549NLI1281.ctxC
      C549NLI1281.sStepC C549NLI1281.preC C549NLI1281.hstepC
      C549NLI1281.c549Check
      (hpre610_of_preC C549NLI1281.piLit C549NLI1281.preC fun _ => rfl)
      C549NLI1281.piSJet rfl (fun _ _ => rfl) ⟨(66363707937299 : Int), 999999999999⟩ ⟨(663637079373 : Int), 9999999999⟩ ⟨(29561232282077 : Int), 499999999999⟩ ⟨(72889077688189 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1281.leaf_pos x hmem

/-- Leaf `1282` (= `leafB 64`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf64 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 64).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1282.ctxC.D := hx
  have hsrc : (pnodes ⟨(427836211521 : Int), 6249999999⟩ ⟨(68453793843361 : Int), 999999999999⟩ ⟨(15346895747597 : Int), 249999999999⟩ ⟨(14971183570709 : Int), 199999999999⟩).map PNode6.src = C549NLI1282.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1282.c549Cert C549NLI1282.ctxC
      C549NLI1282.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1282.c549Cert C549NLI1282.ctxC
      C549NLI1282.sStepC C549NLI1282.preC C549NLI1282.hstepC
      C549NLI1282.c549Check
      (hpre610_of_preC C549NLI1282.piLit C549NLI1282.preC fun _ => rfl)
      C549NLI1282.piSJet rfl (fun _ _ => rfl) ⟨(427836211521 : Int), 6249999999⟩ ⟨(68453793843361 : Int), 999999999999⟩ ⟨(15346895747597 : Int), 249999999999⟩ ⟨(14971183570709 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1282.leaf_pos x hmem

/-- Leaf `1283` (= `leafB 65`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf65 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 65).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1283.ctxC.D := hx
  have hsrc : (pnodes ⟨(69664122998461 : Int), 999999999999⟩ ⟨(34832061499231 : Int), 499999999999⟩ ⟨(1905578998307 : Int), 31249999999⟩ ⟨(38690435497193 : Int), 499999999999⟩).map PNode6.src = C549NLI1283.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1283.c549Cert C549NLI1283.ctxC
      C549NLI1283.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1283.c549Cert C549NLI1283.ctxC
      C549NLI1283.sStepC C549NLI1283.preC C549NLI1283.hstepC
      C549NLI1283.c549Check
      (hpre610_of_preC C549NLI1283.piLit C549NLI1283.preC fun _ => rfl)
      C549NLI1283.piSJet rfl (fun _ _ => rfl) ⟨(69664122998461 : Int), 999999999999⟩ ⟨(34832061499231 : Int), 499999999999⟩ ⟨(1905578998307 : Int), 31249999999⟩ ⟨(38690435497193 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1283.leaf_pos x hmem

/-- Leaf `1284` (= `leafB 66`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf66 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 66).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1284.ctxC.D := hx
  have hsrc : (pnodes ⟨(34890368799681 : Int), 499999999999⟩ ⟨(69780737599363 : Int), 999999999999⟩ ⟨(11851419679121 : Int), 199999999999⟩ ⟨(39456618486497 : Int), 499999999999⟩).map PNode6.src = C549NLI1284.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1284.c549Cert C549NLI1284.ctxC
      C549NLI1284.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1284.c549Cert C549NLI1284.ctxC
      C549NLI1284.sStepC C549NLI1284.preC C549NLI1284.hstepC
      C549NLI1284.c549Check
      (hpre610_of_preC C549NLI1284.piLit C549NLI1284.preC fun _ => rfl)
      C549NLI1284.piSJet rfl (fun _ _ => rfl) ⟨(34890368799681 : Int), 499999999999⟩ ⟨(69780737599363 : Int), 999999999999⟩ ⟨(11851419679121 : Int), 199999999999⟩ ⟨(39456618486497 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1284.leaf_pos x hmem

/-- Leaf `1285` (= `leafB 67`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf67 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 67).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1285.ctxC.D := hx
  have hsrc : (pnodes ⟨(17587454333981 : Int), 249999999999⟩ ⟨(2813992693437 : Int), 39999999999⟩ ⟨(30262290243183 : Int), 499999999999⟩ ⟨(39480909169323 : Int), 499999999999⟩).map PNode6.src = C549NLI1285.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1285.c549Cert C549NLI1285.ctxC
      C549NLI1285.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1285.c549Cert C549NLI1285.ctxC
      C549NLI1285.sStepC C549NLI1285.preC C549NLI1285.hstepC
      C549NLI1285.c549Check
      (hpre610_of_preC C549NLI1285.piLit C549NLI1285.preC fun _ => rfl)
      C549NLI1285.piSJet rfl (fun _ _ => rfl) ⟨(17587454333981 : Int), 249999999999⟩ ⟨(2813992693437 : Int), 39999999999⟩ ⟨(30262290243183 : Int), 499999999999⟩ ⟨(39480909169323 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1285.leaf_pos x hmem

/-- Leaf `1286` (= `leafB 68`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf68 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 68).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1286.ctxC.D := hx
  have hsrc : (pnodes ⟨(18085256159563 : Int), 249999999999⟩ ⟨(72341024638253 : Int), 999999999999⟩ ⟨(31364115066199 : Int), 499999999999⟩ ⟨(2020460472869 : Int), 24999999999⟩).map PNode6.src = C549NLI1286.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1286.c549Cert C549NLI1286.ctxC
      C549NLI1286.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1286.c549Cert C549NLI1286.ctxC
      C549NLI1286.sStepC C549NLI1286.preC C549NLI1286.hstepC
      C549NLI1286.c549Check
      (hpre610_of_preC C549NLI1286.piLit C549NLI1286.preC fun _ => rfl)
      C549NLI1286.piSJet rfl (fun _ _ => rfl) ⟨(18085256159563 : Int), 249999999999⟩ ⟨(72341024638253 : Int), 999999999999⟩ ⟨(31364115066199 : Int), 499999999999⟩ ⟨(2020460472869 : Int), 24999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1286.leaf_pos x hmem

/-- Leaf `1287` (= `leafB 69`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf69 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 69).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1287.ctxC.D := hx
  have hsrc : (pnodes ⟨(34890368799681 : Int), 499999999999⟩ ⟨(69780737599363 : Int), 999999999999⟩ ⟨(11851419679121 : Int), 199999999999⟩ ⟨(39456618486497 : Int), 499999999999⟩).map PNode6.src = C549NLI1287.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1287.c549Cert C549NLI1287.ctxC
      C549NLI1287.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1287.c549Cert C549NLI1287.ctxC
      C549NLI1287.sStepC C549NLI1287.preC C549NLI1287.hstepC
      C549NLI1287.c549Check
      (hpre610_of_preC C549NLI1287.piLit C549NLI1287.preC fun _ => rfl)
      C549NLI1287.piSJet rfl (fun _ _ => rfl) ⟨(34890368799681 : Int), 499999999999⟩ ⟨(69780737599363 : Int), 999999999999⟩ ⟨(11851419679121 : Int), 199999999999⟩ ⟨(39456618486497 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1287.leaf_pos x hmem

/-- Leaf `1288` (= `leafB 70`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf70 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 70).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1288.ctxC.D := hx
  have hsrc : (pnodes ⟨(70336911402737 : Int), 999999999999⟩ ⟨(35168455701369 : Int), 499999999999⟩ ⟨(60514769679597 : Int), 999999999999⟩ ⟨(78946341663047 : Int), 999999999999⟩).map PNode6.src = C549NLI1288.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1288.c549Cert C549NLI1288.ctxC
      C549NLI1288.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1288.c549Cert C549NLI1288.ctxC
      C549NLI1288.sStepC C549NLI1288.preC C549NLI1288.hstepC
      C549NLI1288.c549Check
      (hpre610_of_preC C549NLI1288.piLit C549NLI1288.preC fun _ => rfl)
      C549NLI1288.piSJet rfl (fun _ _ => rfl) ⟨(70336911402737 : Int), 999999999999⟩ ⟨(35168455701369 : Int), 499999999999⟩ ⟨(60514769679597 : Int), 999999999999⟩ ⟨(78946341663047 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1288.leaf_pos x hmem

/-- Leaf `1289` (= `leafB 71`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf71 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 71).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1289.ctxC.D := hx
  have hsrc : (pnodes ⟨(9043653029299 : Int), 124999999999⟩ ⟨(72349224234393 : Int), 999999999999⟩ ⟨(62773395127181 : Int), 999999999999⟩ ⟨(40399014093303 : Int), 499999999999⟩).map PNode6.src = C549NLI1289.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1289.c549Cert C549NLI1289.ctxC
      C549NLI1289.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1289.c549Cert C549NLI1289.ctxC
      C549NLI1289.sStepC C549NLI1289.preC C549NLI1289.hstepC
      C549NLI1289.c549Check
      (hpre610_of_preC C549NLI1289.piLit C549NLI1289.preC fun _ => rfl)
      C549NLI1289.piSJet rfl (fun _ _ => rfl) ⟨(9043653029299 : Int), 124999999999⟩ ⟨(72349224234393 : Int), 999999999999⟩ ⟨(62773395127181 : Int), 999999999999⟩ ⟨(40399014093303 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1289.leaf_pos x hmem

/-- Leaf `1290` (= `leafB 72`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf72 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 72).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1290.ctxC.D := hx
  have hsrc : (pnodes ⟨(37054787519229 : Int), 499999999999⟩ ⟨(74109575038459 : Int), 999999999999⟩ ⟨(6184461844381 : Int), 99999999999⟩ ⟨(21153754681943 : Int), 249999999999⟩).map PNode6.src = C549NLI1290.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1290.c549Cert C549NLI1290.ctxC
      C549NLI1290.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1290.c549Cert C549NLI1290.ctxC
      C549NLI1290.sStepC C549NLI1290.preC C549NLI1290.hstepC
      C549NLI1290.c549Check
      (hpre610_of_preC C549NLI1290.piLit C549NLI1290.preC fun _ => rfl)
      C549NLI1290.piSJet rfl (fun _ _ => rfl) ⟨(37054787519229 : Int), 499999999999⟩ ⟨(74109575038459 : Int), 999999999999⟩ ⟨(6184461844381 : Int), 99999999999⟩ ⟨(21153754681943 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1290.leaf_pos x hmem

/-- Leaf `1291` (= `leafB 73`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf73 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 73).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1291.ctxC.D := hx
  have hsrc : (pnodes ⟨(14098529799459 : Int), 199999999999⟩ ⟨(4405790562331 : Int), 62499999999⟩ ⟨(29246653396371 : Int), 499999999999⟩ ⟨(80727691567157 : Int), 999999999999⟩).map PNode6.src = C549NLI1291.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1291.c549Cert C549NLI1291.ctxC
      C549NLI1291.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1291.c549Cert C549NLI1291.ctxC
      C549NLI1291.sStepC C549NLI1291.preC C549NLI1291.hstepC
      C549NLI1291.c549Check
      (hpre610_of_preC C549NLI1291.piLit C549NLI1291.preC fun _ => rfl)
      C549NLI1291.piSJet rfl (fun _ _ => rfl) ⟨(14098529799459 : Int), 199999999999⟩ ⟨(4405790562331 : Int), 62499999999⟩ ⟨(29246653396371 : Int), 499999999999⟩ ⟨(80727691567157 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1291.leaf_pos x hmem

/-- Leaf `1292` (= `leafB 74`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf74 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 74).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1292.ctxC.D := hx
  have hsrc : (pnodes ⟨(36808865795147 : Int), 499999999999⟩ ⟨(14723546318059 : Int), 199999999999⟩ ⟨(30845410693131 : Int), 499999999999⟩ ⟨(3354610765067 : Int), 39999999999⟩).map PNode6.src = C549NLI1292.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1292.c549Cert C549NLI1292.ctxC
      C549NLI1292.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1292.c549Cert C549NLI1292.ctxC
      C549NLI1292.sStepC C549NLI1292.preC C549NLI1292.hstepC
      C549NLI1292.c549Check
      (hpre610_of_preC C549NLI1292.piLit C549NLI1292.preC fun _ => rfl)
      C549NLI1292.piSJet rfl (fun _ _ => rfl) ⟨(36808865795147 : Int), 499999999999⟩ ⟨(14723546318059 : Int), 199999999999⟩ ⟨(30845410693131 : Int), 499999999999⟩ ⟨(3354610765067 : Int), 39999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1292.leaf_pos x hmem

/-- Leaf `1293` (= `leafB 75`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf75 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 75).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1293.ctxC.D := hx
  have hsrc : (pnodes ⟨(37672547132117 : Int), 499999999999⟩ ⟨(15069018852847 : Int), 199999999999⟩ ⟨(60492697854433 : Int), 999999999999⟩ ⟨(4385886445653 : Int), 49999999999⟩).map PNode6.src = C549NLI1293.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1293.c549Cert C549NLI1293.ctxC
      C549NLI1293.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1293.c549Cert C549NLI1293.ctxC
      C549NLI1293.sStepC C549NLI1293.preC C549NLI1293.hstepC
      C549NLI1293.c549Check
      (hpre610_of_preC C549NLI1293.piLit C549NLI1293.preC fun _ => rfl)
      C549NLI1293.piSJet rfl (fun _ _ => rfl) ⟨(37672547132117 : Int), 499999999999⟩ ⟨(15069018852847 : Int), 199999999999⟩ ⟨(60492697854433 : Int), 999999999999⟩ ⟨(4385886445653 : Int), 49999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1293.leaf_pos x hmem

/-- Leaf `1294` (= `leafB 76`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf76 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 76).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1294.ctxC.D := hx
  have hsrc : (pnodes ⟨(34890368799681 : Int), 499999999999⟩ ⟨(69780737599363 : Int), 999999999999⟩ ⟨(11851419679121 : Int), 199999999999⟩ ⟨(39456618486497 : Int), 499999999999⟩).map PNode6.src = C549NLI1294.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1294.c549Cert C549NLI1294.ctxC
      C549NLI1294.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1294.c549Cert C549NLI1294.ctxC
      C549NLI1294.sStepC C549NLI1294.preC C549NLI1294.hstepC
      C549NLI1294.c549Check
      (hpre610_of_preC C549NLI1294.piLit C549NLI1294.preC fun _ => rfl)
      C549NLI1294.piSJet rfl (fun _ _ => rfl) ⟨(34890368799681 : Int), 499999999999⟩ ⟨(69780737599363 : Int), 999999999999⟩ ⟨(11851419679121 : Int), 199999999999⟩ ⟨(39456618486497 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1294.leaf_pos x hmem

/-- Leaf `1295` (= `leafB 77`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf77 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 77).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1295.ctxC.D := hx
  have hsrc : (pnodes ⟨(14069516200979 : Int), 199999999999⟩ ⟨(2198361906403 : Int), 31249999999⟩ ⟨(30264889455299 : Int), 499999999999⟩ ⟨(15790769672837 : Int), 199999999999⟩).map PNode6.src = C549NLI1295.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1295.c549Cert C549NLI1295.ctxC
      C549NLI1295.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1295.c549Cert C549NLI1295.ctxC
      C549NLI1295.sStepC C549NLI1295.preC C549NLI1295.hstepC
      C549NLI1295.c549Check
      (hpre610_of_preC C549NLI1295.piLit C549NLI1295.preC fun _ => rfl)
      C549NLI1295.piSJet rfl (fun _ _ => rfl) ⟨(14069516200979 : Int), 199999999999⟩ ⟨(2198361906403 : Int), 31249999999⟩ ⟨(30264889455299 : Int), 499999999999⟩ ⟨(15790769672837 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1295.leaf_pos x hmem

/-- Leaf `1296` (= `leafB 78`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf78 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 78).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1296.ctxC.D := hx
  have hsrc : (pnodes ⟨(72343199346379 : Int), 999999999999⟩ ⟨(3617159967319 : Int), 49999999999⟩ ⟨(62722976333521 : Int), 999999999999⟩ ⟨(4041319469927 : Int), 49999999999⟩).map PNode6.src = C549NLI1296.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1296.c549Cert C549NLI1296.ctxC
      C549NLI1296.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1296.c549Cert C549NLI1296.ctxC
      C549NLI1296.sStepC C549NLI1296.preC C549NLI1296.hstepC
      C549NLI1296.c549Check
      (hpre610_of_preC C549NLI1296.piLit C549NLI1296.preC fun _ => rfl)
      C549NLI1296.piSJet rfl (fun _ _ => rfl) ⟨(72343199346379 : Int), 999999999999⟩ ⟨(3617159967319 : Int), 49999999999⟩ ⟨(62722976333521 : Int), 999999999999⟩ ⟨(4041319469927 : Int), 49999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1296.leaf_pos x hmem

/-- Leaf `1297` (= `leafB 79`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf79 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 79).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1297.ctxC.D := hx
  have hsrc : (pnodes ⟨(14819876437133 : Int), 199999999999⟩ ⟨(37049691092833 : Int), 499999999999⟩ ⟨(6185961120253 : Int), 99999999999⟩ ⟨(84586200898647 : Int), 999999999999⟩).map PNode6.src = C549NLI1297.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1297.c549Cert C549NLI1297.ctxC
      C549NLI1297.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1297.c549Cert C549NLI1297.ctxC
      C549NLI1297.sStepC C549NLI1297.preC C549NLI1297.hstepC
      C549NLI1297.c549Check
      (hpre610_of_preC C549NLI1297.piLit C549NLI1297.preC fun _ => rfl)
      C549NLI1297.piSJet rfl (fun _ _ => rfl) ⟨(14819876437133 : Int), 199999999999⟩ ⟨(37049691092833 : Int), 499999999999⟩ ⟨(6185961120253 : Int), 99999999999⟩ ⟨(84586200898647 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1297.leaf_pos x hmem

/-- Leaf `1298` (= `leafB 80`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf80 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 80).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1298.ctxC.D := hx
  have hsrc : (pnodes ⟨(37054787519229 : Int), 499999999999⟩ ⟨(74109575038459 : Int), 999999999999⟩ ⟨(6184461844381 : Int), 99999999999⟩ ⟨(21153754681943 : Int), 249999999999⟩).map PNode6.src = C549NLI1298.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1298.c549Cert C549NLI1298.ctxC
      C549NLI1298.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1298.c549Cert C549NLI1298.ctxC
      C549NLI1298.sStepC C549NLI1298.preC C549NLI1298.hstepC
      C549NLI1298.c549Check
      (hpre610_of_preC C549NLI1298.piLit C549NLI1298.preC fun _ => rfl)
      C549NLI1298.piSJet rfl (fun _ _ => rfl) ⟨(37054787519229 : Int), 499999999999⟩ ⟨(74109575038459 : Int), 999999999999⟩ ⟨(6184461844381 : Int), 99999999999⟩ ⟨(21153754681943 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1298.leaf_pos x hmem

/-- Leaf `1299` (= `leafB 81`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf81 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 81).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1299.ctxC.D := hx
  have hsrc : (pnodes ⟨(15523207452119 : Int), 199999999999⟩ ⟨(19404009315149 : Int), 249999999999⟩ ⟨(13086780598979 : Int), 199999999999⟩ ⟨(22032508395169 : Int), 249999999999⟩).map PNode6.src = C549NLI1299.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1299.c549Cert C549NLI1299.ctxC
      C549NLI1299.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1299.c549Cert C549NLI1299.ctxC
      C549NLI1299.sStepC C549NLI1299.preC C549NLI1299.hstepC
      C549NLI1299.c549Check
      (hpre610_of_preC C549NLI1299.piLit C549NLI1299.preC fun _ => rfl)
      C549NLI1299.piSJet rfl (fun _ _ => rfl) ⟨(15523207452119 : Int), 199999999999⟩ ⟨(19404009315149 : Int), 249999999999⟩ ⟨(13086780598979 : Int), 199999999999⟩ ⟨(22032508395169 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1299.leaf_pos x hmem

/-- Leaf `1300` (= `leafB 82`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf82 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 82).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1300.ctxC.D := hx
  have hsrc : (pnodes ⟨(14098529799459 : Int), 199999999999⟩ ⟨(4405790562331 : Int), 62499999999⟩ ⟨(29246653396371 : Int), 499999999999⟩ ⟨(80727691567157 : Int), 999999999999⟩).map PNode6.src = C549NLI1300.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1300.c549Cert C549NLI1300.ctxC
      C549NLI1300.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1300.c549Cert C549NLI1300.ctxC
      C549NLI1300.sStepC C549NLI1300.preC C549NLI1300.hstepC
      C549NLI1300.c549Check
      (hpre610_of_preC C549NLI1300.piLit C549NLI1300.preC fun _ => rfl)
      C549NLI1300.piSJet rfl (fun _ _ => rfl) ⟨(14098529799459 : Int), 199999999999⟩ ⟨(4405790562331 : Int), 62499999999⟩ ⟨(29246653396371 : Int), 499999999999⟩ ⟨(80727691567157 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1300.leaf_pos x hmem

/-- Leaf `1301` (= `leafB 83`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf83 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 83).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1301.ctxC.D := hx
  have hsrc : (pnodes ⟨(736613616351 : Int), 9999999999⟩ ⟨(73661361635101 : Int), 999999999999⟩ ⟨(3857105592411 : Int), 62499999999⟩ ⟨(83925043502021 : Int), 999999999999⟩).map PNode6.src = C549NLI1301.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1301.c549Cert C549NLI1301.ctxC
      C549NLI1301.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1301.c549Cert C549NLI1301.ctxC
      C549NLI1301.sStepC C549NLI1301.preC C549NLI1301.hstepC
      C549NLI1301.c549Check
      (hpre610_of_preC C549NLI1301.piLit C549NLI1301.preC fun _ => rfl)
      C549NLI1301.piSJet rfl (fun _ _ => rfl) ⟨(736613616351 : Int), 9999999999⟩ ⟨(73661361635101 : Int), 999999999999⟩ ⟨(3857105592411 : Int), 62499999999⟩ ⟨(83925043502021 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1301.leaf_pos x hmem

/-- Leaf `1302` (= `leafB 84`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf84 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 84).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1302.ctxC.D := hx
  have hsrc : (pnodes ⟨(75315612940677 : Int), 999999999999⟩ ⟨(37657806470339 : Int), 499999999999⟩ ⟨(3780629061267 : Int), 62499999999⟩ ⟨(1095861187031 : Int), 12499999999⟩).map PNode6.src = C549NLI1302.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1302.c549Cert C549NLI1302.ctxC
      C549NLI1302.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1302.c549Cert C549NLI1302.ctxC
      C549NLI1302.sStepC C549NLI1302.preC C549NLI1302.hstepC
      C549NLI1302.c549Check
      (hpre610_of_preC C549NLI1302.piLit C549NLI1302.preC fun _ => rfl)
      C549NLI1302.piSJet rfl (fun _ _ => rfl) ⟨(75315612940677 : Int), 999999999999⟩ ⟨(37657806470339 : Int), 499999999999⟩ ⟨(3780629061267 : Int), 62499999999⟩ ⟨(1095861187031 : Int), 12499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1302.leaf_pos x hmem

/-- Leaf `1303` (= `leafB 85`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf85 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 85).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1303.ctxC.D := hx
  have hsrc : (pnodes ⟨(34890368799681 : Int), 499999999999⟩ ⟨(69780737599363 : Int), 999999999999⟩ ⟨(11851419679121 : Int), 199999999999⟩ ⟨(39456618486497 : Int), 499999999999⟩).map PNode6.src = C549NLI1303.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1303.c549Cert C549NLI1303.ctxC
      C549NLI1303.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1303.c549Cert C549NLI1303.ctxC
      C549NLI1303.sStepC C549NLI1303.preC C549NLI1303.hstepC
      C549NLI1303.c549Check
      (hpre610_of_preC C549NLI1303.piLit C549NLI1303.preC fun _ => rfl)
      C549NLI1303.piSJet rfl (fun _ _ => rfl) ⟨(34890368799681 : Int), 499999999999⟩ ⟨(69780737599363 : Int), 999999999999⟩ ⟨(11851419679121 : Int), 199999999999⟩ ⟨(39456618486497 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1303.leaf_pos x hmem

/-- Leaf `1304` (= `leafB 86`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf86 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 86).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1304.ctxC.D := hx
  have hsrc : (pnodes ⟨(8814580558243 : Int), 124999999999⟩ ⟨(14103328893189 : Int), 199999999999⟩ ⟨(15119282573311 : Int), 249999999999⟩ ⟨(79295088151579 : Int), 999999999999⟩).map PNode6.src = C549NLI1304.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1304.c549Cert C549NLI1304.ctxC
      C549NLI1304.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1304.c549Cert C549NLI1304.ctxC
      C549NLI1304.sStepC C549NLI1304.preC C549NLI1304.hstepC
      C549NLI1304.c549Check
      (hpre610_of_preC C549NLI1304.piLit C549NLI1304.preC fun _ => rfl)
      C549NLI1304.piSJet rfl (fun _ _ => rfl) ⟨(8814580558243 : Int), 124999999999⟩ ⟨(14103328893189 : Int), 199999999999⟩ ⟨(15119282573311 : Int), 249999999999⟩ ⟨(79295088151579 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1304.leaf_pos x hmem

/-- Leaf `1305` (= `leafB 87`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf87 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 87).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1305.ctxC.D := hx
  have hsrc : (pnodes ⟨(9022301793831 : Int), 124999999999⟩ ⟨(72178414350649 : Int), 999999999999⟩ ⟨(6235175017583 : Int), 99999999999⟩ ⟨(40409486034713 : Int), 499999999999⟩).map PNode6.src = C549NLI1305.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1305.c549Cert C549NLI1305.ctxC
      C549NLI1305.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1305.c549Cert C549NLI1305.ctxC
      C549NLI1305.sStepC C549NLI1305.preC C549NLI1305.hstepC
      C549NLI1305.c549Check
      (hpre610_of_preC C549NLI1305.piLit C549NLI1305.preC fun _ => rfl)
      C549NLI1305.piSJet rfl (fun _ _ => rfl) ⟨(9022301793831 : Int), 124999999999⟩ ⟨(72178414350649 : Int), 999999999999⟩ ⟨(6235175017583 : Int), 99999999999⟩ ⟨(40409486034713 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1305.leaf_pos x hmem

/-- Leaf `1306` (= `leafB 88`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf88 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 88).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1306.ctxC.D := hx
  have hsrc : (pnodes ⟨(37054787519229 : Int), 499999999999⟩ ⟨(74109575038459 : Int), 999999999999⟩ ⟨(6184461844381 : Int), 99999999999⟩ ⟨(21153754681943 : Int), 249999999999⟩).map PNode6.src = C549NLI1306.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1306.c549Cert C549NLI1306.ctxC
      C549NLI1306.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1306.c549Cert C549NLI1306.ctxC
      C549NLI1306.sStepC C549NLI1306.preC C549NLI1306.hstepC
      C549NLI1306.c549Check
      (hpre610_of_preC C549NLI1306.piLit C549NLI1306.preC fun _ => rfl)
      C549NLI1306.piSJet rfl (fun _ _ => rfl) ⟨(37054787519229 : Int), 499999999999⟩ ⟨(74109575038459 : Int), 999999999999⟩ ⟨(6184461844381 : Int), 99999999999⟩ ⟨(21153754681943 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1306.leaf_pos x hmem

/-- Leaf `1307` (= `leafB 89`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf89 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 89).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1307.ctxC.D := hx
  have hsrc : (pnodes ⟨(14819876437133 : Int), 199999999999⟩ ⟨(37049691092833 : Int), 499999999999⟩ ⟨(6185961120253 : Int), 99999999999⟩ ⟨(84586200898647 : Int), 999999999999⟩).map PNode6.src = C549NLI1307.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1307.c549Cert C549NLI1307.ctxC
      C549NLI1307.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1307.c549Cert C549NLI1307.ctxC
      C549NLI1307.sStepC C549NLI1307.preC C549NLI1307.hstepC
      C549NLI1307.c549Check
      (hpre610_of_preC C549NLI1307.piLit C549NLI1307.preC fun _ => rfl)
      C549NLI1307.piSJet rfl (fun _ _ => rfl) ⟨(14819876437133 : Int), 199999999999⟩ ⟨(37049691092833 : Int), 499999999999⟩ ⟨(6185961120253 : Int), 99999999999⟩ ⟨(84586200898647 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1307.leaf_pos x hmem

/-- Leaf `1308` (= `leafB 90`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf90 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 90).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1308.ctxC.D := hx
  have hsrc : (pnodes ⟨(15523207452119 : Int), 199999999999⟩ ⟨(19404009315149 : Int), 249999999999⟩ ⟨(13086780598979 : Int), 199999999999⟩ ⟨(22032508395169 : Int), 249999999999⟩).map PNode6.src = C549NLI1308.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1308.c549Cert C549NLI1308.ctxC
      C549NLI1308.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1308.c549Cert C549NLI1308.ctxC
      C549NLI1308.sStepC C549NLI1308.preC C549NLI1308.hstepC
      C549NLI1308.c549Check
      (hpre610_of_preC C549NLI1308.piLit C549NLI1308.preC fun _ => rfl)
      C549NLI1308.piSJet rfl (fun _ _ => rfl) ⟨(15523207452119 : Int), 199999999999⟩ ⟨(19404009315149 : Int), 249999999999⟩ ⟨(13086780598979 : Int), 199999999999⟩ ⟨(22032508395169 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1308.leaf_pos x hmem

/-- Leaf `1309` (= `leafB 91`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf91 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 91).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1309.ctxC.D := hx
  have hsrc : (pnodes ⟨(36847358518929 : Int), 499999999999⟩ ⟨(73694717037859 : Int), 999999999999⟩ ⟨(30875784048637 : Int), 499999999999⟩ ⟨(83955741174191 : Int), 999999999999⟩).map PNode6.src = C549NLI1309.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1309.c549Cert C549NLI1309.ctxC
      C549NLI1309.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1309.c549Cert C549NLI1309.ctxC
      C549NLI1309.sStepC C549NLI1309.preC C549NLI1309.hstepC
      C549NLI1309.c549Check
      (hpre610_of_preC C549NLI1309.piLit C549NLI1309.preC fun _ => rfl)
      C549NLI1309.piSJet rfl (fun _ _ => rfl) ⟨(36847358518929 : Int), 499999999999⟩ ⟨(73694717037859 : Int), 999999999999⟩ ⟨(30875784048637 : Int), 499999999999⟩ ⟨(83955741174191 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1309.leaf_pos x hmem

/-- Leaf `1310` (= `leafB 92`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf92 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 92).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1310.ctxC.D := hx
  have hsrc : (pnodes ⟨(38429657947939 : Int), 499999999999⟩ ⟨(76859315895879 : Int), 999999999999⟩ ⟨(16239520316027 : Int), 249999999999⟩ ⟨(5446887212569 : Int), 62499999999⟩).map PNode6.src = C549NLI1310.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1310.c549Cert C549NLI1310.ctxC
      C549NLI1310.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1310.c549Cert C549NLI1310.ctxC
      C549NLI1310.sStepC C549NLI1310.preC C549NLI1310.hstepC
      C549NLI1310.c549Check
      (hpre610_of_preC C549NLI1310.piLit C549NLI1310.preC fun _ => rfl)
      C549NLI1310.piSJet rfl (fun _ _ => rfl) ⟨(38429657947939 : Int), 499999999999⟩ ⟨(76859315895879 : Int), 999999999999⟩ ⟨(16239520316027 : Int), 249999999999⟩ ⟨(5446887212569 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1310.leaf_pos x hmem

/-- Leaf `1311` (= `leafB 93`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf93 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 93).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1311.ctxC.D := hx
  have hsrc : (pnodes ⟨(19643291112731 : Int), 249999999999⟩ ⟨(3142926578037 : Int), 39999999999⟩ ⟨(3188267670169 : Int), 49999999999⟩ ⟨(18200509936819 : Int), 199999999999⟩).map PNode6.src = C549NLI1311.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1311.c549Cert C549NLI1311.ctxC
      C549NLI1311.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1311.c549Cert C549NLI1311.ctxC
      C549NLI1311.sStepC C549NLI1311.preC C549NLI1311.hstepC
      C549NLI1311.c549Check
      (hpre610_of_preC C549NLI1311.piLit C549NLI1311.preC fun _ => rfl)
      C549NLI1311.piSJet rfl (fun _ _ => rfl) ⟨(19643291112731 : Int), 249999999999⟩ ⟨(3142926578037 : Int), 39999999999⟩ ⟨(3188267670169 : Int), 49999999999⟩ ⟨(18200509936819 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1311.leaf_pos x hmem

/-- Leaf `1312` (= `leafB 94`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf94 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 94).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1312.ctxC.D := hx
  have hsrc : (pnodes ⟨(37054787519229 : Int), 499999999999⟩ ⟨(74109575038459 : Int), 999999999999⟩ ⟨(6184461844381 : Int), 99999999999⟩ ⟨(21153754681943 : Int), 249999999999⟩).map PNode6.src = C549NLI1312.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1312.c549Cert C549NLI1312.ctxC
      C549NLI1312.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1312.c549Cert C549NLI1312.ctxC
      C549NLI1312.sStepC C549NLI1312.preC C549NLI1312.hstepC
      C549NLI1312.c549Check
      (hpre610_of_preC C549NLI1312.piLit C549NLI1312.preC fun _ => rfl)
      C549NLI1312.piSJet rfl (fun _ _ => rfl) ⟨(37054787519229 : Int), 499999999999⟩ ⟨(74109575038459 : Int), 999999999999⟩ ⟨(6184461844381 : Int), 99999999999⟩ ⟨(21153754681943 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1312.leaf_pos x hmem

/-- Leaf `1313` (= `leafB 95`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf95 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 95).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1313.ctxC.D := hx
  have hsrc : (pnodes ⟨(15523207452119 : Int), 199999999999⟩ ⟨(19404009315149 : Int), 249999999999⟩ ⟨(13086780598979 : Int), 199999999999⟩ ⟨(22032508395169 : Int), 249999999999⟩).map PNode6.src = C549NLI1313.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1313.c549Cert C549NLI1313.ctxC
      C549NLI1313.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1313.c549Cert C549NLI1313.ctxC
      C549NLI1313.sStepC C549NLI1313.preC C549NLI1313.hstepC
      C549NLI1313.c549Check
      (hpre610_of_preC C549NLI1313.piLit C549NLI1313.preC fun _ => rfl)
      C549NLI1313.piSJet rfl (fun _ _ => rfl) ⟨(15523207452119 : Int), 199999999999⟩ ⟨(19404009315149 : Int), 249999999999⟩ ⟨(13086780598979 : Int), 199999999999⟩ ⟨(22032508395169 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1313.leaf_pos x hmem

/-- Leaf `1314` (= `leafB 96`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf96 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 96).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1314.ctxC.D := hx
  have hsrc : (pnodes ⟨(15894612816541 : Int), 199999999999⟩ ⟨(39736532041353 : Int), 499999999999⟩ ⟨(6421081917377 : Int), 99999999999⟩ ⟨(46121867184723 : Int), 499999999999⟩).map PNode6.src = C549NLI1314.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1314.c549Cert C549NLI1314.ctxC
      C549NLI1314.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1314.c549Cert C549NLI1314.ctxC
      C549NLI1314.sStepC C549NLI1314.preC C549NLI1314.hstepC
      C549NLI1314.c549Check
      (hpre610_of_preC C549NLI1314.piLit C549NLI1314.preC fun _ => rfl)
      C549NLI1314.piSJet rfl (fun _ _ => rfl) ⟨(15894612816541 : Int), 199999999999⟩ ⟨(39736532041353 : Int), 499999999999⟩ ⟨(6421081917377 : Int), 99999999999⟩ ⟨(46121867184723 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1314.leaf_pos x hmem

/-- Leaf `1315` (= `leafB 97`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf97 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 97).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1315.ctxC.D := hx
  have hsrc : (pnodes ⟨(13913369523713 : Int), 199999999999⟩ ⟨(34783423809283 : Int), 499999999999⟩ ⟨(56335874673501 : Int), 999999999999⟩ ⟨(5040988943751 : Int), 62499999999⟩).map PNode6.src = C549NLI1315.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1315.c549Cert C549NLI1315.ctxC
      C549NLI1315.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1315.c549Cert C549NLI1315.ctxC
      C549NLI1315.sStepC C549NLI1315.preC C549NLI1315.hstepC
      C549NLI1315.c549Check
      (hpre610_of_preC C549NLI1315.piLit C549NLI1315.preC fun _ => rfl)
      C549NLI1315.piSJet rfl (fun _ _ => rfl) ⟨(13913369523713 : Int), 199999999999⟩ ⟨(34783423809283 : Int), 499999999999⟩ ⟨(56335874673501 : Int), 999999999999⟩ ⟨(5040988943751 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1315.leaf_pos x hmem

/-- Leaf `1316` (= `leafB 98`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf98 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 98).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1316.ctxC.D := hx
  have hsrc : (pnodes ⟨(72460165941387 : Int), 999999999999⟩ ⟨(18115041485347 : Int), 249999999999⟩ ⟨(14810380651481 : Int), 249999999999⟩ ⟨(20903637984569 : Int), 249999999999⟩).map PNode6.src = C549NLI1316.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1316.c549Cert C549NLI1316.ctxC
      C549NLI1316.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1316.c549Cert C549NLI1316.ctxC
      C549NLI1316.sStepC C549NLI1316.preC C549NLI1316.hstepC
      C549NLI1316.c549Check
      (hpre610_of_preC C549NLI1316.piLit C549NLI1316.preC fun _ => rfl)
      C549NLI1316.piSJet rfl (fun _ _ => rfl) ⟨(72460165941387 : Int), 999999999999⟩ ⟨(18115041485347 : Int), 249999999999⟩ ⟨(14810380651481 : Int), 249999999999⟩ ⟨(20903637984569 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1316.leaf_pos x hmem

/-- Leaf `1317` (= `leafB 99`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf99 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 99).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1317.ctxC.D := hx
  have hsrc : (pnodes ⟨(34697244457849 : Int), 499999999999⟩ ⟨(69394488915699 : Int), 999999999999⟩ ⟨(57739030065273 : Int), 999999999999⟩ ⟨(39678062549927 : Int), 499999999999⟩).map PNode6.src = C549NLI1317.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1317.c549Cert C549NLI1317.ctxC
      C549NLI1317.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1317.c549Cert C549NLI1317.ctxC
      C549NLI1317.sStepC C549NLI1317.preC C549NLI1317.hstepC
      C549NLI1317.c549Check
      (hpre610_of_preC C549NLI1317.piLit C549NLI1317.preC fun _ => rfl)
      C549NLI1317.piSJet rfl (fun _ _ => rfl) ⟨(34697244457849 : Int), 499999999999⟩ ⟨(69394488915699 : Int), 999999999999⟩ ⟨(57739030065273 : Int), 999999999999⟩ ⟨(39678062549927 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1317.leaf_pos x hmem

/-- Leaf `1318` (= `leafB 100`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf100 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 100).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1318.ctxC.D := hx
  have hsrc : (pnodes ⟨(17817155510539 : Int), 249999999999⟩ ⟨(71268622042157 : Int), 999999999999⟩ ⟨(930952694483 : Int), 15624999999⟩ ⟨(81292931413843 : Int), 999999999999⟩).map PNode6.src = C549NLI1318.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1318.c549Cert C549NLI1318.ctxC
      C549NLI1318.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1318.c549Cert C549NLI1318.ctxC
      C549NLI1318.sStepC C549NLI1318.preC C549NLI1318.hstepC
      C549NLI1318.c549Check
      (hpre610_of_preC C549NLI1318.piLit C549NLI1318.preC fun _ => rfl)
      C549NLI1318.piSJet rfl (fun _ _ => rfl) ⟨(17817155510539 : Int), 249999999999⟩ ⟨(71268622042157 : Int), 999999999999⟩ ⟨(930952694483 : Int), 15624999999⟩ ⟨(81292931413843 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1318.leaf_pos x hmem

/-- Leaf `1319` (= `leafB 101`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf101 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 101).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1319.ctxC.D := hx
  have hsrc : (pnodes ⟨(1469238711381 : Int), 19999999999⟩ ⟨(73461935569051 : Int), 999999999999⟩ ⟨(14961902596827 : Int), 249999999999⟩ ⟨(42460497777439 : Int), 499999999999⟩).map PNode6.src = C549NLI1319.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1319.c549Cert C549NLI1319.ctxC
      C549NLI1319.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1319.c549Cert C549NLI1319.ctxC
      C549NLI1319.sStepC C549NLI1319.preC C549NLI1319.hstepC
      C549NLI1319.c549Check
      (hpre610_of_preC C549NLI1319.piLit C549NLI1319.preC fun _ => rfl)
      C549NLI1319.piSJet rfl (fun _ _ => rfl) ⟨(1469238711381 : Int), 19999999999⟩ ⟨(73461935569051 : Int), 999999999999⟩ ⟨(14961902596827 : Int), 249999999999⟩ ⟨(42460497777439 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1319.leaf_pos x hmem

/-- Leaf `1320` (= `leafB 102`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf102 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 102).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1320.ctxC.D := hx
  have hsrc : (pnodes ⟨(18022789198493 : Int), 249999999999⟩ ⟨(72091156793973 : Int), 999999999999⟩ ⟨(11768514090731 : Int), 199999999999⟩ ⟨(83257562288317 : Int), 999999999999⟩).map PNode6.src = C549NLI1320.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1320.c549Cert C549NLI1320.ctxC
      C549NLI1320.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1320.c549Cert C549NLI1320.ctxC
      C549NLI1320.sStepC C549NLI1320.preC C549NLI1320.hstepC
      C549NLI1320.c549Check
      (hpre610_of_preC C549NLI1320.piLit C549NLI1320.preC fun _ => rfl)
      C549NLI1320.piSJet rfl (fun _ _ => rfl) ⟨(18022789198493 : Int), 249999999999⟩ ⟨(72091156793973 : Int), 999999999999⟩ ⟨(11768514090731 : Int), 199999999999⟩ ⟨(83257562288317 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1320.leaf_pos x hmem

/-- Leaf `1321` (= `leafB 103`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf103 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 103).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1321.ctxC.D := hx
  have hsrc : (pnodes ⟨(75118009485957 : Int), 999999999999⟩ ⟨(37559004742979 : Int), 499999999999⟩ ⟨(30911924890821 : Int), 499999999999⟩ ⟨(21597514753499 : Int), 249999999999⟩).map PNode6.src = C549NLI1321.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1321.c549Cert C549NLI1321.ctxC
      C549NLI1321.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1321.c549Cert C549NLI1321.ctxC
      C549NLI1321.sStepC C549NLI1321.preC C549NLI1321.hstepC
      C549NLI1321.c549Check
      (hpre610_of_preC C549NLI1321.piLit C549NLI1321.preC fun _ => rfl)
      C549NLI1321.piSJet rfl (fun _ _ => rfl) ⟨(75118009485957 : Int), 999999999999⟩ ⟨(37559004742979 : Int), 499999999999⟩ ⟨(30911924890821 : Int), 499999999999⟩ ⟨(21597514753499 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1321.leaf_pos x hmem

/-- Leaf `1322` (= `leafB 104`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf104 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 104).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1322.ctxC.D := hx
  have hsrc : (pnodes ⟨(14649923610133 : Int), 199999999999⟩ ⟨(36624809025333 : Int), 499999999999⟩ ⟨(29819642315487 : Int), 499999999999⟩ ⟨(84700465275241 : Int), 999999999999⟩).map PNode6.src = C549NLI1322.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1322.c549Cert C549NLI1322.ctxC
      C549NLI1322.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1322.c549Cert C549NLI1322.ctxC
      C549NLI1322.sStepC C549NLI1322.preC C549NLI1322.hstepC
      C549NLI1322.c549Check
      (hpre610_of_preC C549NLI1322.piLit C549NLI1322.preC fun _ => rfl)
      C549NLI1322.piSJet rfl (fun _ _ => rfl) ⟨(14649923610133 : Int), 199999999999⟩ ⟨(36624809025333 : Int), 499999999999⟩ ⟨(29819642315487 : Int), 499999999999⟩ ⟨(84700465275241 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1322.leaf_pos x hmem

/-- Leaf `1323` (= `leafB 105`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf105 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 105).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1323.ctxC.D := hx
  have hsrc : (pnodes ⟨(38214198411397 : Int), 499999999999⟩ ⟨(15285679364559 : Int), 199999999999⟩ ⟨(15711011634489 : Int), 249999999999⟩ ⟨(5496172495097 : Int), 62499999999⟩).map PNode6.src = C549NLI1323.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1323.c549Cert C549NLI1323.ctxC
      C549NLI1323.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1323.c549Cert C549NLI1323.ctxC
      C549NLI1323.sStepC C549NLI1323.preC C549NLI1323.hstepC
      C549NLI1323.c549Check
      (hpre610_of_preC C549NLI1323.piLit C549NLI1323.preC fun _ => rfl)
      C549NLI1323.piSJet rfl (fun _ _ => rfl) ⟨(38214198411397 : Int), 499999999999⟩ ⟨(15285679364559 : Int), 199999999999⟩ ⟨(15711011634489 : Int), 249999999999⟩ ⟨(5496172495097 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1323.leaf_pos x hmem

/-- Leaf `1324` (= `leafB 106`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf106 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 106).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1324.ctxC.D := hx
  have hsrc : (pnodes ⟨(72460165941387 : Int), 999999999999⟩ ⟨(18115041485347 : Int), 249999999999⟩ ⟨(59240293793819 : Int), 999999999999⟩ ⟨(83615422547093 : Int), 999999999999⟩).map PNode6.src = C549NLI1324.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1324.c549Cert C549NLI1324.ctxC
      C549NLI1324.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1324.c549Cert C549NLI1324.ctxC
      C549NLI1324.sStepC C549NLI1324.preC C549NLI1324.hstepC
      C549NLI1324.c549Check
      (hpre610_of_preC C549NLI1324.piLit C549NLI1324.preC fun _ => rfl)
      C549NLI1324.piSJet rfl (fun _ _ => rfl) ⟨(72460165941387 : Int), 999999999999⟩ ⟨(18115041485347 : Int), 249999999999⟩ ⟨(59240293793819 : Int), 999999999999⟩ ⟨(83615422547093 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1324.leaf_pos x hmem

/-- Leaf `1325` (= `leafB 107`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf107 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 107).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1325.ctxC.D := hx
  have hsrc : (pnodes ⟨(75374910968847 : Int), 999999999999⟩ ⟨(4710931935553 : Int), 62499999999⟩ ⟨(31035963113279 : Int), 499999999999⟩ ⟨(43329638763923 : Int), 499999999999⟩).map PNode6.src = C549NLI1325.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1325.c549Cert C549NLI1325.ctxC
      C549NLI1325.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1325.c549Cert C549NLI1325.ctxC
      C549NLI1325.sStepC C549NLI1325.preC C549NLI1325.hstepC
      C549NLI1325.c549Check
      (hpre610_of_preC C549NLI1325.piLit C549NLI1325.preC fun _ => rfl)
      C549NLI1325.piSJet rfl (fun _ _ => rfl) ⟨(75374910968847 : Int), 999999999999⟩ ⟨(4710931935553 : Int), 62499999999⟩ ⟨(31035963113279 : Int), 499999999999⟩ ⟨(43329638763923 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1325.leaf_pos x hmem

/-- Leaf `1326` (= `leafB 108`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf108 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 108).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1326.ctxC.D := hx
  have hsrc : (pnodes ⟨(73537416607057 : Int), 999999999999⟩ ⟨(36768708303529 : Int), 499999999999⟩ ⟨(29957877579219 : Int), 499999999999⟩ ⟨(21250890519979 : Int), 249999999999⟩).map PNode6.src = C549NLI1326.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1326.c549Cert C549NLI1326.ctxC
      C549NLI1326.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1326.c549Cert C549NLI1326.ctxC
      C549NLI1326.sStepC C549NLI1326.preC C549NLI1326.hstepC
      C549NLI1326.c549Check
      (hpre610_of_preC C549NLI1326.piLit C549NLI1326.preC fun _ => rfl)
      C549NLI1326.piSJet rfl (fun _ _ => rfl) ⟨(73537416607057 : Int), 999999999999⟩ ⟨(36768708303529 : Int), 499999999999⟩ ⟨(29957877579219 : Int), 499999999999⟩ ⟨(21250890519979 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1326.leaf_pos x hmem

/-- Leaf `1327` (= `leafB 109`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf109 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 109).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1327.ctxC.D := hx
  have hsrc : (pnodes ⟨(76637486239559 : Int), 999999999999⟩ ⟨(1915937155989 : Int), 24999999999⟩ ⟨(3938312023471 : Int), 62499999999⟩ ⟨(2204536712401 : Int), 24999999999⟩).map PNode6.src = C549NLI1327.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1327.c549Cert C549NLI1327.ctxC
      C549NLI1327.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1327.c549Cert C549NLI1327.ctxC
      C549NLI1327.sStepC C549NLI1327.preC C549NLI1327.hstepC
      C549NLI1327.c549Check
      (hpre610_of_preC C549NLI1327.piLit C549NLI1327.preC fun _ => rfl)
      C549NLI1327.piSJet rfl (fun _ _ => rfl) ⟨(76637486239559 : Int), 999999999999⟩ ⟨(1915937155989 : Int), 24999999999⟩ ⟨(3938312023471 : Int), 62499999999⟩ ⟨(2204536712401 : Int), 24999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1327.leaf_pos x hmem

/-- Leaf `1328` (= `leafB 110`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf110 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 110).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1328.ctxC.D := hx
  have hsrc : (pnodes ⟨(75118009485957 : Int), 999999999999⟩ ⟨(37559004742979 : Int), 499999999999⟩ ⟨(30910478643637 : Int), 499999999999⟩ ⟨(86392128914327 : Int), 999999999999⟩).map PNode6.src = C549NLI1328.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1328.c549Cert C549NLI1328.ctxC
      C549NLI1328.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1328.c549Cert C549NLI1328.ctxC
      C549NLI1328.sStepC C549NLI1328.preC C549NLI1328.hstepC
      C549NLI1328.c549Check
      (hpre610_of_preC C549NLI1328.piLit C549NLI1328.preC fun _ => rfl)
      C549NLI1328.piSJet rfl (fun _ _ => rfl) ⟨(75118009485957 : Int), 999999999999⟩ ⟨(37559004742979 : Int), 499999999999⟩ ⟨(30910478643637 : Int), 499999999999⟩ ⟨(86392128914327 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1328.leaf_pos x hmem

/-- Leaf `1329` (= `leafB 111`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf111 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 111).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1329.ctxC.D := hx
  have hsrc : (pnodes ⟨(78183798004999 : Int), 999999999999⟩ ⟨(15636759601 : Int), 199999999⟩ ⟨(64827233874573 : Int), 999999999999⟩ ⟨(89570320358613 : Int), 999999999999⟩).map PNode6.src = C549NLI1329.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1329.c549Cert C549NLI1329.ctxC
      C549NLI1329.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1329.c549Cert C549NLI1329.ctxC
      C549NLI1329.sStepC C549NLI1329.preC C549NLI1329.hstepC
      C549NLI1329.c549Check
      (hpre610_of_preC C549NLI1329.piLit C549NLI1329.preC fun _ => rfl)
      C549NLI1329.piSJet rfl (fun _ _ => rfl) ⟨(78183798004999 : Int), 999999999999⟩ ⟨(15636759601 : Int), 199999999⟩ ⟨(64827233874573 : Int), 999999999999⟩ ⟨(89570320358613 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1329.leaf_pos x hmem

/-- Leaf `1330` (= `leafB 112`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf112 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 112).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1330.ctxC.D := hx
  have hsrc : (pnodes ⟨(19117984398067 : Int), 249999999999⟩ ⟨(76471937592269 : Int), 999999999999⟩ ⟨(62875556417919 : Int), 999999999999⟩ ⟨(10998990637901 : Int), 124999999999⟩).map PNode6.src = C549NLI1330.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1330.c549Cert C549NLI1330.ctxC
      C549NLI1330.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1330.c549Cert C549NLI1330.ctxC
      C549NLI1330.sStepC C549NLI1330.preC C549NLI1330.hstepC
      C549NLI1330.c549Check
      (hpre610_of_preC C549NLI1330.piLit C549NLI1330.preC fun _ => rfl)
      C549NLI1330.piSJet rfl (fun _ _ => rfl) ⟨(19117984398067 : Int), 249999999999⟩ ⟨(76471937592269 : Int), 999999999999⟩ ⟨(62875556417919 : Int), 999999999999⟩ ⟨(10998990637901 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1330.leaf_pos x hmem

/-- Leaf `1331` (= `leafB 113`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf113 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 113).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1331.ctxC.D := hx
  have hsrc : (pnodes ⟨(19925798699551 : Int), 249999999999⟩ ⟨(15940638959641 : Int), 199999999999⟩ ⟨(66114728843901 : Int), 999999999999⟩ ⟨(91290969717593 : Int), 999999999999⟩).map PNode6.src = C549NLI1331.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1331.c549Cert C549NLI1331.ctxC
      C549NLI1331.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1331.c549Cert C549NLI1331.ctxC
      C549NLI1331.sStepC C549NLI1331.preC C549NLI1331.hstepC
      C549NLI1331.c549Check
      (hpre610_of_preC C549NLI1331.piLit C549NLI1331.preC fun _ => rfl)
      C549NLI1331.piSJet rfl (fun _ _ => rfl) ⟨(19925798699551 : Int), 249999999999⟩ ⟨(15940638959641 : Int), 199999999999⟩ ⟨(66114728843901 : Int), 999999999999⟩ ⟨(91290969717593 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1331.leaf_pos x hmem

/-- Leaf `1332` (= `leafB 114`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf114 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 114).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1332.ctxC.D := hx
  have hsrc : (pnodes ⟨(74080657553167 : Int), 999999999999⟩ ⟨(4630041097073 : Int), 62499999999⟩ ⟨(2402418912393 : Int), 39999999999⟩ ⟨(8584070859959 : Int), 99999999999⟩).map PNode6.src = C549NLI1332.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1332.c549Cert C549NLI1332.ctxC
      C549NLI1332.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1332.c549Cert C549NLI1332.ctxC
      C549NLI1332.sStepC C549NLI1332.preC C549NLI1332.hstepC
      C549NLI1332.c549Check
      (hpre610_of_preC C549NLI1332.piLit C549NLI1332.preC fun _ => rfl)
      C549NLI1332.piSJet rfl (fun _ _ => rfl) ⟨(74080657553167 : Int), 999999999999⟩ ⟨(4630041097073 : Int), 62499999999⟩ ⟨(2402418912393 : Int), 39999999999⟩ ⟨(8584070859959 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1332.leaf_pos x hmem

/-- Leaf `1333` (= `leafB 115`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf115 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 115).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1333.ctxC.D := hx
  have hsrc : (pnodes ⟨(15477430017177 : Int), 199999999999⟩ ⟨(38693575042943 : Int), 499999999999⟩ ⟨(12675921503031 : Int), 199999999999⟩ ⟨(44611005783483 : Int), 499999999999⟩).map PNode6.src = C549NLI1333.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1333.c549Cert C549NLI1333.ctxC
      C549NLI1333.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1333.c549Cert C549NLI1333.ctxC
      C549NLI1333.sStepC C549NLI1333.preC C549NLI1333.hstepC
      C549NLI1333.c549Check
      (hpre610_of_preC C549NLI1333.piLit C549NLI1333.preC fun _ => rfl)
      C549NLI1333.piSJet rfl (fun _ _ => rfl) ⟨(15477430017177 : Int), 199999999999⟩ ⟨(38693575042943 : Int), 499999999999⟩ ⟨(12675921503031 : Int), 199999999999⟩ ⟨(44611005783483 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1333.leaf_pos x hmem

/-- Leaf `1334` (= `leafB 116`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf116 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 116).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1334.ctxC.D := hx
  have hsrc : (pnodes ⟨(18369854571721 : Int), 249999999999⟩ ⟨(14695883657377 : Int), 199999999999⟩ ⟨(7648767188757 : Int), 124999999999⟩ ⟨(83989385609483 : Int), 999999999999⟩).map PNode6.src = C549NLI1334.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1334.c549Cert C549NLI1334.ctxC
      C549NLI1334.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1334.c549Cert C549NLI1334.ctxC
      C549NLI1334.sStepC C549NLI1334.preC C549NLI1334.hstepC
      C549NLI1334.c549Check
      (hpre610_of_preC C549NLI1334.piLit C549NLI1334.preC fun _ => rfl)
      C549NLI1334.piSJet rfl (fun _ _ => rfl) ⟨(18369854571721 : Int), 249999999999⟩ ⟨(14695883657377 : Int), 199999999999⟩ ⟨(7648767188757 : Int), 124999999999⟩ ⟨(83989385609483 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1334.leaf_pos x hmem

/-- Leaf `1335` (= `leafB 117`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf117 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 117).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1335.ctxC.D := hx
  have hsrc : (pnodes ⟨(75774878350039 : Int), 999999999999⟩ ⟨(1894371958751 : Int), 24999999999⟩ ⟨(31754891726239 : Int), 499999999999⟩ ⟨(17262875523789 : Int), 199999999999⟩).map PNode6.src = C549NLI1335.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1335.c549Cert C549NLI1335.ctxC
      C549NLI1335.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1335.c549Cert C549NLI1335.ctxC
      C549NLI1335.sStepC C549NLI1335.preC C549NLI1335.hstepC
      C549NLI1335.c549Check
      (hpre610_of_preC C549NLI1335.piLit C549NLI1335.preC fun _ => rfl)
      C549NLI1335.piSJet rfl (fun _ _ => rfl) ⟨(75774878350039 : Int), 999999999999⟩ ⟨(1894371958751 : Int), 24999999999⟩ ⟨(31754891726239 : Int), 499999999999⟩ ⟨(17262875523789 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1335.leaf_pos x hmem

/-- Leaf `1336` (= `leafB 118`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf118 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 118).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1336.ctxC.D := hx
  have hsrc : (pnodes ⟨(9777772095657 : Int), 124999999999⟩ ⟨(78222176765257 : Int), 999999999999⟩ ⟨(63756322778169 : Int), 999999999999⟩ ⟨(11300269065931 : Int), 124999999999⟩).map PNode6.src = C549NLI1336.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1336.c549Cert C549NLI1336.ctxC
      C549NLI1336.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1336.c549Cert C549NLI1336.ctxC
      C549NLI1336.sStepC C549NLI1336.preC C549NLI1336.hstepC
      C549NLI1336.c549Check
      (hpre610_of_preC C549NLI1336.piLit C549NLI1336.preC fun _ => rfl)
      C549NLI1336.piSJet rfl (fun _ _ => rfl) ⟨(9777772095657 : Int), 124999999999⟩ ⟨(78222176765257 : Int), 999999999999⟩ ⟨(63756322778169 : Int), 999999999999⟩ ⟨(11300269065931 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1336.leaf_pos x hmem

/-- Leaf `1337` (= `leafB 119`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf119 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 119).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1337.ctxC.D := hx
  have hsrc : (pnodes ⟨(38542142540241 : Int), 499999999999⟩ ⟨(77084285080483 : Int), 999999999999⟩ ⟨(2523506024443 : Int), 39999999999⟩ ⟨(44452003197587 : Int), 499999999999⟩).map PNode6.src = C549NLI1337.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1337.c549Cert C549NLI1337.ctxC
      C549NLI1337.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1337.c549Cert C549NLI1337.ctxC
      C549NLI1337.sStepC C549NLI1337.preC C549NLI1337.hstepC
      C549NLI1337.c549Check
      (hpre610_of_preC C549NLI1337.piLit C549NLI1337.preC fun _ => rfl)
      C549NLI1337.piSJet rfl (fun _ _ => rfl) ⟨(38542142540241 : Int), 499999999999⟩ ⟨(77084285080483 : Int), 999999999999⟩ ⟨(2523506024443 : Int), 39999999999⟩ ⟨(44452003197587 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1337.leaf_pos x hmem

/-- Leaf `1338` (= `leafB 120`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf120 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 120).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1338.ctxC.D := hx
  have hsrc : (pnodes ⟨(80475295228733 : Int), 999999999999⟩ ⟨(40237647614367 : Int), 499999999999⟩ ⟨(13299383805553 : Int), 199999999999⟩ ⟨(23090455338893 : Int), 249999999999⟩).map PNode6.src = C549NLI1338.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1338.c549Cert C549NLI1338.ctxC
      C549NLI1338.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1338.c549Cert C549NLI1338.ctxC
      C549NLI1338.sStepC C549NLI1338.preC C549NLI1338.hstepC
      C549NLI1338.c549Check
      (hpre610_of_preC C549NLI1338.piLit C549NLI1338.preC fun _ => rfl)
      C549NLI1338.piSJet rfl (fun _ _ => rfl) ⟨(80475295228733 : Int), 999999999999⟩ ⟨(40237647614367 : Int), 499999999999⟩ ⟨(13299383805553 : Int), 199999999999⟩ ⟨(23090455338893 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1338.leaf_pos x hmem

/-- Leaf `1339` (= `leafB 121`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf121 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 121).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1339.ctxC.D := hx
  have hsrc : (pnodes ⟨(9760011328609 : Int), 124999999999⟩ ⟨(78080090628873 : Int), 999999999999⟩ ⟨(12730759644251 : Int), 199999999999⟩ ⟨(90228571291103 : Int), 999999999999⟩).map PNode6.src = C549NLI1339.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1339.c549Cert C549NLI1339.ctxC
      C549NLI1339.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1339.c549Cert C549NLI1339.ctxC
      C549NLI1339.sStepC C549NLI1339.preC C549NLI1339.hstepC
      C549NLI1339.c549Check
      (hpre610_of_preC C549NLI1339.piLit C549NLI1339.preC fun _ => rfl)
      C549NLI1339.piSJet rfl (fun _ _ => rfl) ⟨(9760011328609 : Int), 124999999999⟩ ⟨(78080090628873 : Int), 999999999999⟩ ⟨(12730759644251 : Int), 199999999999⟩ ⟨(90228571291103 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1339.leaf_pos x hmem

/-- Leaf `1340` (= `leafB 122`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf122 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 122).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1340.ctxC.D := hx
  have hsrc : (pnodes ⟨(16332985973943 : Int), 199999999999⟩ ⟨(20416232467429 : Int), 249999999999⟩ ⟨(13461568449317 : Int), 199999999999⟩ ⟨(46925408664603 : Int), 499999999999⟩).map PNode6.src = C549NLI1340.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1340.c549Cert C549NLI1340.ctxC
      C549NLI1340.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1340.c549Cert C549NLI1340.ctxC
      C549NLI1340.sStepC C549NLI1340.preC C549NLI1340.hstepC
      C549NLI1340.c549Check
      (hpre610_of_preC C549NLI1340.piLit C549NLI1340.preC fun _ => rfl)
      C549NLI1340.piSJet rfl (fun _ _ => rfl) ⟨(16332985973943 : Int), 199999999999⟩ ⟨(20416232467429 : Int), 249999999999⟩ ⟨(13461568449317 : Int), 199999999999⟩ ⟨(46925408664603 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1340.leaf_pos x hmem

/-- Leaf `1341` (= `leafB 123`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf123 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 123).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1341.ctxC.D := hx
  have hsrc : (pnodes ⟨(15461543512901 : Int), 199999999999⟩ ⟨(38653858782253 : Int), 499999999999⟩ ⟨(12661531802883 : Int), 199999999999⟩ ⟨(891353280141 : Int), 9999999999⟩).map PNode6.src = C549NLI1341.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1341.c549Cert C549NLI1341.ctxC
      C549NLI1341.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1341.c549Cert C549NLI1341.ctxC
      C549NLI1341.sStepC C549NLI1341.preC C549NLI1341.hstepC
      C549NLI1341.c549Check
      (hpre610_of_preC C549NLI1341.piLit C549NLI1341.preC fun _ => rfl)
      C549NLI1341.piSJet rfl (fun _ _ => rfl) ⟨(15461543512901 : Int), 199999999999⟩ ⟨(38653858782253 : Int), 499999999999⟩ ⟨(12661531802883 : Int), 199999999999⟩ ⟨(891353280141 : Int), 9999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1341.leaf_pos x hmem

/-- Leaf `1342` (= `leafB 124`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf124 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 124).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1342.ctxC.D := hx
  have hsrc : (pnodes ⟨(2016237761491 : Int), 24999999999⟩ ⟨(80649510459641 : Int), 999999999999⟩ ⟨(4165143604747 : Int), 62499999999⟩ ⟨(289252323403 : Int), 3124999999⟩).map PNode6.src = C549NLI1342.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1342.c549Cert C549NLI1342.ctxC
      C549NLI1342.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1342.c549Cert C549NLI1342.ctxC
      C549NLI1342.sStepC C549NLI1342.preC C549NLI1342.hstepC
      C549NLI1342.c549Check
      (hpre610_of_preC C549NLI1342.piLit C549NLI1342.preC fun _ => rfl)
      C549NLI1342.piSJet rfl (fun _ _ => rfl) ⟨(2016237761491 : Int), 24999999999⟩ ⟨(80649510459641 : Int), 999999999999⟩ ⟨(4165143604747 : Int), 62499999999⟩ ⟨(289252323403 : Int), 3124999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1342.leaf_pos x hmem

/-- Leaf `1343` (= `leafB 125`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf125 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 125).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1343.ctxC.D := hx
  have hsrc : (pnodes ⟨(9777772095657 : Int), 124999999999⟩ ⟨(78222176765257 : Int), 999999999999⟩ ⟨(63756322778169 : Int), 999999999999⟩ ⟨(11300269065931 : Int), 124999999999⟩).map PNode6.src = C549NLI1343.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1343.c549Cert C549NLI1343.ctxC
      C549NLI1343.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1343.c549Cert C549NLI1343.ctxC
      C549NLI1343.sStepC C549NLI1343.preC C549NLI1343.hstepC
      C549NLI1343.c549Check
      (hpre610_of_preC C549NLI1343.piLit C549NLI1343.preC fun _ => rfl)
      C549NLI1343.piSJet rfl (fun _ _ => rfl) ⟨(9777772095657 : Int), 124999999999⟩ ⟨(78222176765257 : Int), 999999999999⟩ ⟨(63756322778169 : Int), 999999999999⟩ ⟨(11300269065931 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1343.leaf_pos x hmem

/-- Leaf `1344` (= `leafB 126`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf126 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 126).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1344.ctxC.D := hx
  have hsrc : (pnodes ⟨(81791555088677 : Int), 999999999999⟩ ⟨(40895777544339 : Int), 499999999999⟩ ⟨(67376795386779 : Int), 999999999999⟩ ⟨(4701086154033 : Int), 49999999999⟩).map PNode6.src = C549NLI1344.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1344.c549Cert C549NLI1344.ctxC
      C549NLI1344.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1344.c549Cert C549NLI1344.ctxC
      C549NLI1344.sStepC C549NLI1344.preC C549NLI1344.hstepC
      C549NLI1344.c549Check
      (hpre610_of_preC C549NLI1344.piLit C549NLI1344.preC fun _ => rfl)
      C549NLI1344.piSJet rfl (fun _ _ => rfl) ⟨(81791555088677 : Int), 999999999999⟩ ⟨(40895777544339 : Int), 499999999999⟩ ⟨(67376795386779 : Int), 999999999999⟩ ⟨(4701086154033 : Int), 49999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1344.leaf_pos x hmem

/-- Leaf `1345` (= `leafB 127`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf127 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 127).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1345.ctxC.D := hx
  have hsrc : (pnodes ⟨(80429475070539 : Int), 999999999999⟩ ⟨(4021473753527 : Int), 49999999999⟩ ⟨(66463538686333 : Int), 999999999999⟩ ⟨(92306007093447 : Int), 999999999999⟩).map PNode6.src = C549NLI1345.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1345.c549Cert C549NLI1345.ctxC
      C549NLI1345.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1345.c549Cert C549NLI1345.ctxC
      C549NLI1345.sStepC C549NLI1345.preC C549NLI1345.hstepC
      C549NLI1345.c549Check
      (hpre610_of_preC C549NLI1345.piLit C549NLI1345.preC fun _ => rfl)
      C549NLI1345.piSJet rfl (fun _ _ => rfl) ⟨(80429475070539 : Int), 999999999999⟩ ⟨(4021473753527 : Int), 49999999999⟩ ⟨(66463538686333 : Int), 999999999999⟩ ⟨(92306007093447 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1345.leaf_pos x hmem

/-- Leaf `1346` (= `leafB 128`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf128 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 128).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1346.ctxC.D := hx
  have hsrc : (pnodes ⟨(10484463866761 : Int), 124999999999⟩ ⟨(83875710934089 : Int), 999999999999⟩ ⟨(1747285879199 : Int), 24999999999⟩ ⟨(1497512346337 : Int), 15624999999⟩).map PNode6.src = C549NLI1346.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1346.c549Cert C549NLI1346.ctxC
      C549NLI1346.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1346.c549Cert C549NLI1346.ctxC
      C549NLI1346.sStepC C549NLI1346.preC C549NLI1346.hstepC
      C549NLI1346.c549Check
      (hpre610_of_preC C549NLI1346.piLit C549NLI1346.preC fun _ => rfl)
      C549NLI1346.piSJet rfl (fun _ _ => rfl) ⟨(10484463866761 : Int), 124999999999⟩ ⟨(83875710934089 : Int), 999999999999⟩ ⟨(1747285879199 : Int), 24999999999⟩ ⟨(1497512346337 : Int), 15624999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1346.leaf_pos x hmem

/-- Leaf `1347` (= `leafB 129`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf129 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 129).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1347.ctxC.D := hx
  have hsrc : (pnodes ⟨(16332985973943 : Int), 199999999999⟩ ⟨(20416232467429 : Int), 249999999999⟩ ⟨(13461568449317 : Int), 199999999999⟩ ⟨(46925408664603 : Int), 499999999999⟩).map PNode6.src = C549NLI1347.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1347.c549Cert C549NLI1347.ctxC
      C549NLI1347.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1347.c549Cert C549NLI1347.ctxC
      C549NLI1347.sStepC C549NLI1347.preC C549NLI1347.hstepC
      C549NLI1347.c549Check
      (hpre610_of_preC C549NLI1347.piLit C549NLI1347.preC fun _ => rfl)
      C549NLI1347.piSJet rfl (fun _ _ => rfl) ⟨(16332985973943 : Int), 199999999999⟩ ⟨(20416232467429 : Int), 249999999999⟩ ⟨(13461568449317 : Int), 199999999999⟩ ⟨(46925408664603 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1347.leaf_pos x hmem

/-- Leaf `1348` (= `leafB 130`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf130 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 130).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1348.ctxC.D := hx
  have hsrc : (pnodes ⟨(5332200383777 : Int), 62499999999⟩ ⟨(85315206140433 : Int), 999999999999⟩ ⟨(70966401236493 : Int), 999999999999⟩ ⟨(97576322400007 : Int), 999999999999⟩).map PNode6.src = C549NLI1348.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1348.c549Cert C549NLI1348.ctxC
      C549NLI1348.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1348.c549Cert C549NLI1348.ctxC
      C549NLI1348.sStepC C549NLI1348.preC C549NLI1348.hstepC
      C549NLI1348.c549Check
      (hpre610_of_preC C549NLI1348.piLit C549NLI1348.preC fun _ => rfl)
      C549NLI1348.piSJet rfl (fun _ _ => rfl) ⟨(5332200383777 : Int), 62499999999⟩ ⟨(85315206140433 : Int), 999999999999⟩ ⟨(70966401236493 : Int), 999999999999⟩ ⟨(97576322400007 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1348.leaf_pos x hmem

/-- Leaf `1349` (= `leafB 131`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf131 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 131).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1349.ctxC.D := hx
  have hsrc : (pnodes ⟨(17549867627941 : Int), 249999999999⟩ ⟨(14039894102353 : Int), 199999999999⟩ ⟨(56164050629521 : Int), 999999999999⟩ ⟨(40931438825031 : Int), 499999999999⟩).map PNode6.src = C549NLI1349.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1349.c549Cert C549NLI1349.ctxC
      C549NLI1349.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1349.c549Cert C549NLI1349.ctxC
      C549NLI1349.sStepC C549NLI1349.preC C549NLI1349.hstepC
      C549NLI1349.c549Check
      (hpre610_of_preC C549NLI1349.piLit C549NLI1349.preC fun _ => rfl)
      C549NLI1349.piSJet rfl (fun _ _ => rfl) ⟨(17549867627941 : Int), 249999999999⟩ ⟨(14039894102353 : Int), 199999999999⟩ ⟨(56164050629521 : Int), 999999999999⟩ ⟨(40931438825031 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1349.leaf_pos x hmem

/-- Leaf `1350` (= `leafB 132`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf132 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 132).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1350.ctxC.D := hx
  have hsrc : (pnodes ⟨(71847451421091 : Int), 999999999999⟩ ⟨(17961862855273 : Int), 249999999999⟩ ⟨(57692089906047 : Int), 999999999999⟩ ⟨(2091012809873 : Int), 24999999999⟩).map PNode6.src = C549NLI1350.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1350.c549Cert C549NLI1350.ctxC
      C549NLI1350.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1350.c549Cert C549NLI1350.ctxC
      C549NLI1350.sStepC C549NLI1350.preC C549NLI1350.hstepC
      C549NLI1350.c549Check
      (hpre610_of_preC C549NLI1350.piLit C549NLI1350.preC fun _ => rfl)
      C549NLI1350.piSJet rfl (fun _ _ => rfl) ⟨(71847451421091 : Int), 999999999999⟩ ⟨(17961862855273 : Int), 249999999999⟩ ⟨(57692089906047 : Int), 999999999999⟩ ⟨(2091012809873 : Int), 24999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1350.leaf_pos x hmem

/-- Leaf `1351` (= `leafB 133`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf133 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 133).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1351.ctxC.D := hx
  have hsrc : (pnodes ⟨(34697244457849 : Int), 499999999999⟩ ⟨(69394488915699 : Int), 999999999999⟩ ⟨(57739030065273 : Int), 999999999999⟩ ⟨(39678062549927 : Int), 499999999999⟩).map PNode6.src = C549NLI1351.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1351.c549Cert C549NLI1351.ctxC
      C549NLI1351.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1351.c549Cert C549NLI1351.ctxC
      C549NLI1351.sStepC C549NLI1351.preC C549NLI1351.hstepC
      C549NLI1351.c549Check
      (hpre610_of_preC C549NLI1351.piLit C549NLI1351.preC fun _ => rfl)
      C549NLI1351.piSJet rfl (fun _ _ => rfl) ⟨(34697244457849 : Int), 499999999999⟩ ⟨(69394488915699 : Int), 999999999999⟩ ⟨(57739030065273 : Int), 999999999999⟩ ⟨(39678062549927 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1351.leaf_pos x hmem

/-- Leaf `1352` (= `leafB 134`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf134 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 134).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1352.ctxC.D := hx
  have hsrc : (pnodes ⟨(72437412308361 : Int), 999999999999⟩ ⟨(36218706154181 : Int), 499999999999⟩ ⟨(60802148291483 : Int), 999999999999⟩ ⟨(82446686816413 : Int), 999999999999⟩).map PNode6.src = C549NLI1352.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1352.c549Cert C549NLI1352.ctxC
      C549NLI1352.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1352.c549Cert C549NLI1352.ctxC
      C549NLI1352.sStepC C549NLI1352.preC C549NLI1352.hstepC
      C549NLI1352.c549Check
      (hpre610_of_preC C549NLI1352.piLit C549NLI1352.preC fun _ => rfl)
      C549NLI1352.piSJet rfl (fun _ _ => rfl) ⟨(72437412308361 : Int), 999999999999⟩ ⟨(36218706154181 : Int), 499999999999⟩ ⟨(60802148291483 : Int), 999999999999⟩ ⟨(82446686816413 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1352.leaf_pos x hmem

/-- Leaf `1353` (= `leafB 135`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf135 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 135).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1353.ctxC.D := hx
  have hsrc : (pnodes ⟨(36444049138643 : Int), 499999999999⟩ ⟨(72888098277287 : Int), 999999999999⟩ ⟨(58412404604903 : Int), 999999999999⟩ ⟨(16986277672559 : Int), 199999999999⟩).map PNode6.src = C549NLI1353.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1353.c549Cert C549NLI1353.ctxC
      C549NLI1353.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1353.c549Cert C549NLI1353.ctxC
      C549NLI1353.sStepC C549NLI1353.preC C549NLI1353.hstepC
      C549NLI1353.c549Check
      (hpre610_of_preC C549NLI1353.piLit C549NLI1353.preC fun _ => rfl)
      C549NLI1353.piSJet rfl (fun _ _ => rfl) ⟨(36444049138643 : Int), 499999999999⟩ ⟨(72888098277287 : Int), 999999999999⟩ ⟨(58412404604903 : Int), 999999999999⟩ ⟨(16986277672559 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1353.leaf_pos x hmem

/-- Leaf `1354` (= `leafB 136`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf136 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 136).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1354.ctxC.D := hx
  have hsrc : (pnodes ⟨(584443853231 : Int), 7999999999⟩ ⟨(18263870413469 : Int), 249999999999⟩ ⟨(59015106675539 : Int), 999999999999⟩ ⟨(16960452804609 : Int), 199999999999⟩).map PNode6.src = C549NLI1354.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1354.c549Cert C549NLI1354.ctxC
      C549NLI1354.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1354.c549Cert C549NLI1354.ctxC
      C549NLI1354.sStepC C549NLI1354.preC C549NLI1354.hstepC
      C549NLI1354.c549Check
      (hpre610_of_preC C549NLI1354.piLit C549NLI1354.preC fun _ => rfl)
      C549NLI1354.piSJet rfl (fun _ _ => rfl) ⟨(584443853231 : Int), 7999999999⟩ ⟨(18263870413469 : Int), 249999999999⟩ ⟨(59015106675539 : Int), 999999999999⟩ ⟨(16960452804609 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1354.leaf_pos x hmem

/-- Leaf `1355` (= `leafB 137`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf137 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 137).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1355.ctxC.D := hx
  have hsrc : (pnodes ⟨(37406445249693 : Int), 499999999999⟩ ⟨(74812890499387 : Int), 999999999999⟩ ⟨(15154151232051 : Int), 249999999999⟩ ⟨(43357710896461 : Int), 499999999999⟩).map PNode6.src = C549NLI1355.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1355.c549Cert C549NLI1355.ctxC
      C549NLI1355.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1355.c549Cert C549NLI1355.ctxC
      C549NLI1355.sStepC C549NLI1355.preC C549NLI1355.hstepC
      C549NLI1355.c549Check
      (hpre610_of_preC C549NLI1355.piLit C549NLI1355.preC fun _ => rfl)
      C549NLI1355.piSJet rfl (fun _ _ => rfl) ⟨(37406445249693 : Int), 499999999999⟩ ⟨(74812890499387 : Int), 999999999999⟩ ⟨(15154151232051 : Int), 249999999999⟩ ⟨(43357710896461 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1355.leaf_pos x hmem

/-- Leaf `1356` (= `leafB 138`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf138 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 138).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1356.ctxC.D := hx
  have hsrc : (pnodes ⟨(74109110505581 : Int), 999999999999⟩ ⟨(37054555252791 : Int), 499999999999⟩ ⟨(14923528690717 : Int), 249999999999⟩ ⟨(43072419198759 : Int), 499999999999⟩).map PNode6.src = C549NLI1356.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1356.c549Cert C549NLI1356.ctxC
      C549NLI1356.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1356.c549Cert C549NLI1356.ctxC
      C549NLI1356.sStepC C549NLI1356.preC C549NLI1356.hstepC
      C549NLI1356.c549Check
      (hpre610_of_preC C549NLI1356.piLit C549NLI1356.preC fun _ => rfl)
      C549NLI1356.piSJet rfl (fun _ _ => rfl) ⟨(74109110505581 : Int), 999999999999⟩ ⟨(37054555252791 : Int), 499999999999⟩ ⟨(14923528690717 : Int), 249999999999⟩ ⟨(43072419198759 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1356.leaf_pos x hmem

/-- Leaf `1357` (= `leafB 139`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf139 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 139).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1357.ctxC.D := hx
  have hsrc : (pnodes ⟨(38049687289017 : Int), 499999999999⟩ ⟨(15219874915607 : Int), 199999999999⟩ ⟨(1540684069341 : Int), 24999999999⟩ ⟨(22057166890693 : Int), 249999999999⟩).map PNode6.src = C549NLI1357.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1357.c549Cert C549NLI1357.ctxC
      C549NLI1357.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1357.c549Cert C549NLI1357.ctxC
      C549NLI1357.sStepC C549NLI1357.preC C549NLI1357.hstepC
      C549NLI1357.c549Check
      (hpre610_of_preC C549NLI1357.piLit C549NLI1357.preC fun _ => rfl)
      C549NLI1357.piSJet rfl (fun _ _ => rfl) ⟨(38049687289017 : Int), 499999999999⟩ ⟨(15219874915607 : Int), 199999999999⟩ ⟨(1540684069341 : Int), 24999999999⟩ ⟨(22057166890693 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1357.leaf_pos x hmem

/-- Leaf `1358` (= `leafB 140`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf140 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 140).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1358.ctxC.D := hx
  have hsrc : (pnodes ⟨(569032110637 : Int), 7812499999⟩ ⟨(72836110161537 : Int), 999999999999⟩ ⟨(58739042602947 : Int), 999999999999⟩ ⟨(84616326799361 : Int), 999999999999⟩).map PNode6.src = C549NLI1358.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1358.c549Cert C549NLI1358.ctxC
      C549NLI1358.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1358.c549Cert C549NLI1358.ctxC
      C549NLI1358.sStepC C549NLI1358.preC C549NLI1358.hstepC
      C549NLI1358.c549Check
      (hpre610_of_preC C549NLI1358.piLit C549NLI1358.preC fun _ => rfl)
      C549NLI1358.piSJet rfl (fun _ _ => rfl) ⟨(569032110637 : Int), 7812499999⟩ ⟨(72836110161537 : Int), 999999999999⟩ ⟨(58739042602947 : Int), 999999999999⟩ ⟨(84616326799361 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1358.leaf_pos x hmem

/-- Leaf `1359` (= `leafB 141`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf141 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 141).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1359.ctxC.D := hx
  have hsrc : (pnodes ⟨(74380993276671 : Int), 999999999999⟩ ⟨(290550754987 : Int), 3906249999⟩ ⟨(60084319523907 : Int), 999999999999⟩ ⟨(43170993933999 : Int), 499999999999⟩).map PNode6.src = C549NLI1359.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1359.c549Cert C549NLI1359.ctxC
      C549NLI1359.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1359.c549Cert C549NLI1359.ctxC
      C549NLI1359.sStepC C549NLI1359.preC C549NLI1359.hstepC
      C549NLI1359.c549Check
      (hpre610_of_preC C549NLI1359.piLit C549NLI1359.preC fun _ => rfl)
      C549NLI1359.piSJet rfl (fun _ _ => rfl) ⟨(74380993276671 : Int), 999999999999⟩ ⟨(290550754987 : Int), 3906249999⟩ ⟨(60084319523907 : Int), 999999999999⟩ ⟨(43170993933999 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1359.leaf_pos x hmem

/-- Leaf `1360` (= `leafB 142`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf142 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 142).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1360.ctxC.D := hx
  have hsrc : (pnodes ⟨(36968950492019 : Int), 499999999999⟩ ⟨(73937900984039 : Int), 999999999999⟩ ⟨(11903700545417 : Int), 199999999999⟩ ⟨(42985969330053 : Int), 499999999999⟩).map PNode6.src = C549NLI1360.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1360.c549Cert C549NLI1360.ctxC
      C549NLI1360.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1360.c549Cert C549NLI1360.ctxC
      C549NLI1360.sStepC C549NLI1360.preC C549NLI1360.hstepC
      C549NLI1360.c549Check
      (hpre610_of_preC C549NLI1360.piLit C549NLI1360.preC fun _ => rfl)
      C549NLI1360.piSJet rfl (fun _ _ => rfl) ⟨(36968950492019 : Int), 499999999999⟩ ⟨(73937900984039 : Int), 999999999999⟩ ⟨(11903700545417 : Int), 199999999999⟩ ⟨(42985969330053 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1360.leaf_pos x hmem

/-- Leaf `1361` (= `leafB 143`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf143 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 143).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1361.ctxC.D := hx
  have hsrc : (pnodes ⟨(37874048010503 : Int), 499999999999⟩ ⟨(75748096021007 : Int), 999999999999⟩ ⟨(2448969383159 : Int), 39999999999⟩ ⟨(87904159183931 : Int), 999999999999⟩).map PNode6.src = C549NLI1361.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1361.c549Cert C549NLI1361.ctxC
      C549NLI1361.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1361.c549Cert C549NLI1361.ctxC
      C549NLI1361.sStepC C549NLI1361.preC C549NLI1361.hstepC
      C549NLI1361.c549Check
      (hpre610_of_preC C549NLI1361.piLit C549NLI1361.preC fun _ => rfl)
      C549NLI1361.piSJet rfl (fun _ _ => rfl) ⟨(37874048010503 : Int), 499999999999⟩ ⟨(75748096021007 : Int), 999999999999⟩ ⟨(2448969383159 : Int), 39999999999⟩ ⟨(87904159183931 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1361.leaf_pos x hmem

/-- Leaf `1362` (= `leafB 144`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf144 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 144).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1362.ctxC.D := hx
  have hsrc : (pnodes ⟨(18955355086989 : Int), 249999999999⟩ ⟨(75821420347957 : Int), 999999999999⟩ ⟨(15420555952607 : Int), 249999999999⟩ ⟨(1370471843729 : Int), 15624999999⟩).map PNode6.src = C549NLI1362.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1362.c549Cert C549NLI1362.ctxC
      C549NLI1362.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1362.c549Cert C549NLI1362.ctxC
      C549NLI1362.sStepC C549NLI1362.preC C549NLI1362.hstepC
      C549NLI1362.c549Check
      (hpre610_of_preC C549NLI1362.piLit C549NLI1362.preC fun _ => rfl)
      C549NLI1362.piSJet rfl (fun _ _ => rfl) ⟨(18955355086989 : Int), 249999999999⟩ ⟨(75821420347957 : Int), 999999999999⟩ ⟨(15420555952607 : Int), 249999999999⟩ ⟨(1370471843729 : Int), 15624999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1362.leaf_pos x hmem

/-- Leaf `1363` (= `leafB 145`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf145 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 145).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1363.ctxC.D := hx
  have hsrc : (pnodes ⟨(77501831178607 : Int), 999999999999⟩ ⟨(4843864448663 : Int), 62499999999⟩ ⟨(6315236901171 : Int), 99999999999⟩ ⟨(44790752282931 : Int), 499999999999⟩).map PNode6.src = C549NLI1363.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1363.c549Cert C549NLI1363.ctxC
      C549NLI1363.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1363.c549Cert C549NLI1363.ctxC
      C549NLI1363.sStepC C549NLI1363.preC C549NLI1363.hstepC
      C549NLI1363.c549Check
      (hpre610_of_preC C549NLI1363.piLit C549NLI1363.preC fun _ => rfl)
      C549NLI1363.piSJet rfl (fun _ _ => rfl) ⟨(77501831178607 : Int), 999999999999⟩ ⟨(4843864448663 : Int), 62499999999⟩ ⟨(6315236901171 : Int), 99999999999⟩ ⟨(44790752282931 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1363.leaf_pos x hmem

/-- Leaf `1364` (= `leafB 146`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf146 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 146).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1364.ctxC.D := hx
  have hsrc : (pnodes ⟨(19283560693129 : Int), 249999999999⟩ ⟨(77134242772517 : Int), 999999999999⟩ ⟨(6271024505707 : Int), 99999999999⟩ ⟨(22314244303053 : Int), 249999999999⟩).map PNode6.src = C549NLI1364.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1364.c549Cert C549NLI1364.ctxC
      C549NLI1364.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1364.c549Cert C549NLI1364.ctxC
      C549NLI1364.sStepC C549NLI1364.preC C549NLI1364.hstepC
      C549NLI1364.c549Check
      (hpre610_of_preC C549NLI1364.piLit C549NLI1364.preC fun _ => rfl)
      C549NLI1364.piSJet rfl (fun _ _ => rfl) ⟨(19283560693129 : Int), 249999999999⟩ ⟨(77134242772517 : Int), 999999999999⟩ ⟨(6271024505707 : Int), 99999999999⟩ ⟨(22314244303053 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1364.leaf_pos x hmem

/-- Leaf `1365` (= `leafB 147`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf147 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 147).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1365.ctxC.D := hx
  have hsrc : (pnodes ⟨(79062412637527 : Int), 999999999999⟩ ⟨(9882801579691 : Int), 124999999999⟩ ⟨(12904431155801 : Int), 199999999999⟩ ⟨(356703333363 : Int), 3906249999⟩).map PNode6.src = C549NLI1365.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1365.c549Cert C549NLI1365.ctxC
      C549NLI1365.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1365.c549Cert C549NLI1365.ctxC
      C549NLI1365.sStepC C549NLI1365.preC C549NLI1365.hstepC
      C549NLI1365.c549Check
      (hpre610_of_preC C549NLI1365.piLit C549NLI1365.preC fun _ => rfl)
      C549NLI1365.piSJet rfl (fun _ _ => rfl) ⟨(79062412637527 : Int), 999999999999⟩ ⟨(9882801579691 : Int), 124999999999⟩ ⟨(12904431155801 : Int), 199999999999⟩ ⟨(356703333363 : Int), 3906249999⟩ hsrc
  rw [← hgen]
  exact C549NLI1365.leaf_pos x hmem

/-- Leaf `1366` (= `leafB 148`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf148 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 148).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1366.ctxC.D := hx
  have hsrc : (pnodes ⟨(14605467465761 : Int), 199999999999⟩ ⟨(36513668664403 : Int), 499999999999⟩ ⟨(15264451282099 : Int), 249999999999⟩ ⟨(8329422805677 : Int), 99999999999⟩).map PNode6.src = C549NLI1366.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1366.c549Cert C549NLI1366.ctxC
      C549NLI1366.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1366.c549Cert C549NLI1366.ctxC
      C549NLI1366.sStepC C549NLI1366.preC C549NLI1366.hstepC
      C549NLI1366.c549Check
      (hpre610_of_preC C549NLI1366.piLit C549NLI1366.preC fun _ => rfl)
      C549NLI1366.piSJet rfl (fun _ _ => rfl) ⟨(14605467465761 : Int), 199999999999⟩ ⟨(36513668664403 : Int), 499999999999⟩ ⟨(15264451282099 : Int), 249999999999⟩ ⟨(8329422805677 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1366.leaf_pos x hmem

/-- Leaf `1367` (= `leafB 149`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf149 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 149).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1367.ctxC.D := hx
  have hsrc : (pnodes ⟨(76294010464891 : Int), 999999999999⟩ ⟨(19073502616223 : Int), 249999999999⟩ ⟨(64357209738303 : Int), 999999999999⟩ ⟨(43300408832753 : Int), 499999999999⟩).map PNode6.src = C549NLI1367.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1367.c549Cert C549NLI1367.ctxC
      C549NLI1367.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1367.c549Cert C549NLI1367.ctxC
      C549NLI1367.sStepC C549NLI1367.preC C549NLI1367.hstepC
      C549NLI1367.c549Check
      (hpre610_of_preC C549NLI1367.piLit C549NLI1367.preC fun _ => rfl)
      C549NLI1367.piSJet rfl (fun _ _ => rfl) ⟨(76294010464891 : Int), 999999999999⟩ ⟨(19073502616223 : Int), 249999999999⟩ ⟨(64357209738303 : Int), 999999999999⟩ ⟨(43300408832753 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1367.leaf_pos x hmem

/-- Leaf `1368` (= `leafB 150`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf150 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 150).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1368.ctxC.D := hx
  have hsrc : (pnodes ⟨(76751883862617 : Int), 999999999999⟩ ⟨(38375941931309 : Int), 499999999999⟩ ⟨(6180009342789 : Int), 99999999999⟩ ⟨(8923257143681 : Int), 99999999999⟩).map PNode6.src = C549NLI1368.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1368.c549Cert C549NLI1368.ctxC
      C549NLI1368.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1368.c549Cert C549NLI1368.ctxC
      C549NLI1368.sStepC C549NLI1368.preC C549NLI1368.hstepC
      C549NLI1368.c549Check
      (hpre610_of_preC C549NLI1368.piLit C549NLI1368.preC fun _ => rfl)
      C549NLI1368.piSJet rfl (fun _ _ => rfl) ⟨(76751883862617 : Int), 999999999999⟩ ⟨(38375941931309 : Int), 499999999999⟩ ⟨(6180009342789 : Int), 99999999999⟩ ⟨(8923257143681 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1368.leaf_pos x hmem

/-- Leaf `1369` (= `leafB 151`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf151 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 151).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1369.ctxC.D := hx
  have hsrc : (pnodes ⟨(18369854571721 : Int), 249999999999⟩ ⟨(14695883657377 : Int), 199999999999⟩ ⟨(7648767188757 : Int), 124999999999⟩ ⟨(83989385609483 : Int), 999999999999⟩).map PNode6.src = C549NLI1369.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1369.c549Cert C549NLI1369.ctxC
      C549NLI1369.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1369.c549Cert C549NLI1369.ctxC
      C549NLI1369.sStepC C549NLI1369.preC C549NLI1369.hstepC
      C549NLI1369.c549Check
      (hpre610_of_preC C549NLI1369.piLit C549NLI1369.preC fun _ => rfl)
      C549NLI1369.piSJet rfl (fun _ _ => rfl) ⟨(18369854571721 : Int), 249999999999⟩ ⟨(14695883657377 : Int), 199999999999⟩ ⟨(7648767188757 : Int), 124999999999⟩ ⟨(83989385609483 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1369.leaf_pos x hmem

/-- Leaf `1370` (= `leafB 152`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf152 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 152).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1370.ctxC.D := hx
  have hsrc : (pnodes ⟨(7699247099663 : Int), 99999999999⟩ ⟨(76992470996631 : Int), 999999999999⟩ ⟨(32382635771747 : Int), 499999999999⟩ ⟨(87527942865303 : Int), 999999999999⟩).map PNode6.src = C549NLI1370.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1370.c549Cert C549NLI1370.ctxC
      C549NLI1370.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1370.c549Cert C549NLI1370.ctxC
      C549NLI1370.sStepC C549NLI1370.preC C549NLI1370.hstepC
      C549NLI1370.c549Check
      (hpre610_of_preC C549NLI1370.piLit C549NLI1370.preC fun _ => rfl)
      C549NLI1370.piSJet rfl (fun _ _ => rfl) ⟨(7699247099663 : Int), 99999999999⟩ ⟨(76992470996631 : Int), 999999999999⟩ ⟨(32382635771747 : Int), 499999999999⟩ ⟨(87527942865303 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1370.leaf_pos x hmem

/-- Leaf `1371` (= `leafB 153`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf153 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 153).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1371.ctxC.D := hx
  have hsrc : (pnodes ⟨(75774878350039 : Int), 999999999999⟩ ⟨(1894371958751 : Int), 24999999999⟩ ⟨(31754891726239 : Int), 499999999999⟩ ⟨(17262875523789 : Int), 199999999999⟩).map PNode6.src = C549NLI1371.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1371.c549Cert C549NLI1371.ctxC
      C549NLI1371.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1371.c549Cert C549NLI1371.ctxC
      C549NLI1371.sStepC C549NLI1371.preC C549NLI1371.hstepC
      C549NLI1371.c549Check
      (hpre610_of_preC C549NLI1371.piLit C549NLI1371.preC fun _ => rfl)
      C549NLI1371.piSJet rfl (fun _ _ => rfl) ⟨(75774878350039 : Int), 999999999999⟩ ⟨(1894371958751 : Int), 24999999999⟩ ⟨(31754891726239 : Int), 499999999999⟩ ⟨(17262875523789 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1371.leaf_pos x hmem

/-- Leaf `1372` (= `leafB 154`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf154 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 154).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1372.ctxC.D := hx
  have hsrc : (pnodes ⟨(39659863290379 : Int), 499999999999⟩ ⟨(79319726580759 : Int), 999999999999⟩ ⟨(67090454057561 : Int), 999999999999⟩ ⟨(5618784421489 : Int), 62499999999⟩).map PNode6.src = C549NLI1372.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1372.c549Cert C549NLI1372.ctxC
      C549NLI1372.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1372.c549Cert C549NLI1372.ctxC
      C549NLI1372.sStepC C549NLI1372.preC C549NLI1372.hstepC
      C549NLI1372.c549Check
      (hpre610_of_preC C549NLI1372.piLit C549NLI1372.preC fun _ => rfl)
      C549NLI1372.piSJet rfl (fun _ _ => rfl) ⟨(39659863290379 : Int), 499999999999⟩ ⟨(79319726580759 : Int), 999999999999⟩ ⟨(67090454057561 : Int), 999999999999⟩ ⟨(5618784421489 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1372.leaf_pos x hmem

/-- Leaf `1373` (= `leafB 155`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf155 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 155).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1373.ctxC.D := hx
  have hsrc : (pnodes ⟨(4872328403357 : Int), 62499999999⟩ ⟨(77957254453713 : Int), 999999999999⟩ ⟨(31539518986563 : Int), 499999999999⟩ ⟨(90419588653713 : Int), 999999999999⟩).map PNode6.src = C549NLI1373.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1373.c549Cert C549NLI1373.ctxC
      C549NLI1373.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1373.c549Cert C549NLI1373.ctxC
      C549NLI1373.sStepC C549NLI1373.preC C549NLI1373.hstepC
      C549NLI1373.c549Check
      (hpre610_of_preC C549NLI1373.piLit C549NLI1373.preC fun _ => rfl)
      C549NLI1373.piSJet rfl (fun _ _ => rfl) ⟨(4872328403357 : Int), 62499999999⟩ ⟨(77957254453713 : Int), 999999999999⟩ ⟨(31539518986563 : Int), 499999999999⟩ ⟨(90419588653713 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1373.leaf_pos x hmem

/-- Leaf `1374` (= `leafB 156`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf156 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 156).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1374.ctxC.D := hx
  have hsrc : (pnodes ⟨(80037183678141 : Int), 999999999999⟩ ⟨(40018591839071 : Int), 499999999999⟩ ⟨(32539854906821 : Int), 499999999999⟩ ⟨(92609572468667 : Int), 999999999999⟩).map PNode6.src = C549NLI1374.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1374.c549Cert C549NLI1374.ctxC
      C549NLI1374.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1374.c549Cert C549NLI1374.ctxC
      C549NLI1374.sStepC C549NLI1374.preC C549NLI1374.hstepC
      C549NLI1374.c549Check
      (hpre610_of_preC C549NLI1374.piLit C549NLI1374.preC fun _ => rfl)
      C549NLI1374.piSJet rfl (fun _ _ => rfl) ⟨(80037183678141 : Int), 999999999999⟩ ⟨(40018591839071 : Int), 499999999999⟩ ⟨(32539854906821 : Int), 499999999999⟩ ⟨(92609572468667 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1374.leaf_pos x hmem

/-- Leaf `1375` (= `leafB 157`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf157 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 157).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1375.ctxC.D := hx
  have hsrc : (pnodes ⟨(7699247099663 : Int), 99999999999⟩ ⟨(76992470996631 : Int), 999999999999⟩ ⟨(32382635771747 : Int), 499999999999⟩ ⟨(87527942865303 : Int), 999999999999⟩).map PNode6.src = C549NLI1375.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1375.c549Cert C549NLI1375.ctxC
      C549NLI1375.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1375.c549Cert C549NLI1375.ctxC
      C549NLI1375.sStepC C549NLI1375.preC C549NLI1375.hstepC
      C549NLI1375.c549Check
      (hpre610_of_preC C549NLI1375.piLit C549NLI1375.preC fun _ => rfl)
      C549NLI1375.piSJet rfl (fun _ _ => rfl) ⟨(7699247099663 : Int), 99999999999⟩ ⟨(76992470996631 : Int), 999999999999⟩ ⟨(32382635771747 : Int), 499999999999⟩ ⟨(87527942865303 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1375.leaf_pos x hmem

/-- Leaf `1376` (= `leafB 158`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf158 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 158).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1376.ctxC.D := hx
  have hsrc : (pnodes ⟨(644283018391 : Int), 7999999999⟩ ⟨(20133844324719 : Int), 249999999999⟩ ⟨(2734486389527 : Int), 39999999999⟩ ⟨(91096153098123 : Int), 999999999999⟩).map PNode6.src = C549NLI1376.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1376.c549Cert C549NLI1376.ctxC
      C549NLI1376.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1376.c549Cert C549NLI1376.ctxC
      C549NLI1376.sStepC C549NLI1376.preC C549NLI1376.hstepC
      C549NLI1376.c549Check
      (hpre610_of_preC C549NLI1376.piLit C549NLI1376.preC fun _ => rfl)
      C549NLI1376.piSJet rfl (fun _ _ => rfl) ⟨(644283018391 : Int), 7999999999⟩ ⟨(20133844324719 : Int), 249999999999⟩ ⟨(2734486389527 : Int), 39999999999⟩ ⟨(91096153098123 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1376.leaf_pos x hmem

/-- Leaf `1377` (= `leafB 159`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf159 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 159).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1377.ctxC.D := hx
  have hsrc : (pnodes ⟨(81202975796761 : Int), 999999999999⟩ ⟨(40601487898381 : Int), 499999999999⟩ ⟨(4116810273441 : Int), 62499999999⟩ ⟨(94069793710077 : Int), 999999999999⟩).map PNode6.src = C549NLI1377.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1377.c549Cert C549NLI1377.ctxC
      C549NLI1377.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1377.c549Cert C549NLI1377.ctxC
      C549NLI1377.sStepC C549NLI1377.preC C549NLI1377.hstepC
      C549NLI1377.c549Check
      (hpre610_of_preC C549NLI1377.piLit C549NLI1377.preC fun _ => rfl)
      C549NLI1377.piSJet rfl (fun _ _ => rfl) ⟨(81202975796761 : Int), 999999999999⟩ ⟨(40601487898381 : Int), 499999999999⟩ ⟨(4116810273441 : Int), 62499999999⟩ ⟨(94069793710077 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1377.leaf_pos x hmem

/-- Leaf `1378` (= `leafB 160`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf160 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 160).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1378.ctxC.D := hx
  have hsrc : (pnodes ⟨(19456097708627 : Int), 249999999999⟩ ⟨(77824390834509 : Int), 999999999999⟩ ⟨(62968750069841 : Int), 999999999999⟩ ⟨(18053485128547 : Int), 199999999999⟩).map PNode6.src = C549NLI1378.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1378.c549Cert C549NLI1378.ctxC
      C549NLI1378.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1378.c549Cert C549NLI1378.ctxC
      C549NLI1378.sStepC C549NLI1378.preC C549NLI1378.hstepC
      C549NLI1378.c549Check
      (hpre610_of_preC C549NLI1378.piLit C549NLI1378.preC fun _ => rfl)
      C549NLI1378.piSJet rfl (fun _ _ => rfl) ⟨(19456097708627 : Int), 249999999999⟩ ⟨(77824390834509 : Int), 999999999999⟩ ⟨(62968750069841 : Int), 999999999999⟩ ⟨(18053485128547 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1378.leaf_pos x hmem

/-- Leaf `1379` (= `leafB 161`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf161 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 161).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1379.ctxC.D := hx
  have hsrc : (pnodes ⟨(19936095999283 : Int), 249999999999⟩ ⟨(79744383997133 : Int), 999999999999⟩ ⟨(64763476424593 : Int), 999999999999⟩ ⟨(46162825085683 : Int), 499999999999⟩).map PNode6.src = C549NLI1379.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1379.c549Cert C549NLI1379.ctxC
      C549NLI1379.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1379.c549Cert C549NLI1379.ctxC
      C549NLI1379.sStepC C549NLI1379.preC C549NLI1379.hstepC
      C549NLI1379.c549Check
      (hpre610_of_preC C549NLI1379.piLit C549NLI1379.preC fun _ => rfl)
      C549NLI1379.piSJet rfl (fun _ _ => rfl) ⟨(19936095999283 : Int), 249999999999⟩ ⟨(79744383997133 : Int), 999999999999⟩ ⟨(64763476424593 : Int), 999999999999⟩ ⟨(46162825085683 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1379.leaf_pos x hmem

/-- Leaf `1380` (= `leafB 162`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf162 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 162).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1380.ctxC.D := hx
  have hsrc : (pnodes ⟨(78764056986527 : Int), 999999999999⟩ ⟨(2461376780829 : Int), 31249999999⟩ ⟨(6350834853517 : Int), 99999999999⟩ ⟨(91510890129477 : Int), 999999999999⟩).map PNode6.src = C549NLI1380.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1380.c549Cert C549NLI1380.ctxC
      C549NLI1380.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1380.c549Cert C549NLI1380.ctxC
      C549NLI1380.sStepC C549NLI1380.preC C549NLI1380.hstepC
      C549NLI1380.c549Check
      (hpre610_of_preC C549NLI1380.piLit C549NLI1380.preC fun _ => rfl)
      C549NLI1380.piSJet rfl (fun _ _ => rfl) ⟨(78764056986527 : Int), 999999999999⟩ ⟨(2461376780829 : Int), 31249999999⟩ ⟨(6350834853517 : Int), 99999999999⟩ ⟨(91510890129477 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1380.leaf_pos x hmem

/-- Leaf `1381` (= `leafB 163`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf163 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 163).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1381.ctxC.D := hx
  have hsrc : (pnodes ⟨(40495145047231 : Int), 499999999999⟩ ⟨(80990290094463 : Int), 999999999999⟩ ⟨(8210838328639 : Int), 124999999999⟩ ⟨(93830223016847 : Int), 999999999999⟩).map PNode6.src = C549NLI1381.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1381.c549Cert C549NLI1381.ctxC
      C549NLI1381.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1381.c549Cert C549NLI1381.ctxC
      C549NLI1381.sStepC C549NLI1381.preC C549NLI1381.hstepC
      C549NLI1381.c549Check
      (hpre610_of_preC C549NLI1381.piLit C549NLI1381.preC fun _ => rfl)
      C549NLI1381.piSJet rfl (fun _ _ => rfl) ⟨(40495145047231 : Int), 499999999999⟩ ⟨(80990290094463 : Int), 999999999999⟩ ⟨(8210838328639 : Int), 124999999999⟩ ⟨(93830223016847 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1381.leaf_pos x hmem

/-- Leaf `1382` (= `leafB 164`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf164 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 164).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1382.ctxC.D := hx
  have hsrc : (pnodes ⟨(40578566594597 : Int), 499999999999⟩ ⟨(16231426637839 : Int), 199999999999⟩ ⟨(3314819243689 : Int), 49999999999⟩ ⟨(5855602915039 : Int), 62499999999⟩).map PNode6.src = C549NLI1382.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1382.c549Cert C549NLI1382.ctxC
      C549NLI1382.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1382.c549Cert C549NLI1382.ctxC
      C549NLI1382.sStepC C549NLI1382.preC C549NLI1382.hstepC
      C549NLI1382.c549Check
      (hpre610_of_preC C549NLI1382.piLit C549NLI1382.preC fun _ => rfl)
      C549NLI1382.piSJet rfl (fun _ _ => rfl) ⟨(40578566594597 : Int), 499999999999⟩ ⟨(16231426637839 : Int), 199999999999⟩ ⟨(3314819243689 : Int), 49999999999⟩ ⟨(5855602915039 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1382.leaf_pos x hmem

/-- Leaf `1383` (= `leafB 165`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf165 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 165).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1383.ctxC.D := hx
  have hsrc : (pnodes ⟨(5198240040709 : Int), 62499999999⟩ ⟨(16634368130269 : Int), 199999999999⟩ ⟨(3407607301103 : Int), 49999999999⟩ ⟨(47933274317673 : Int), 499999999999⟩).map PNode6.src = C549NLI1383.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1383.c549Cert C549NLI1383.ctxC
      C549NLI1383.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1383.c549Cert C549NLI1383.ctxC
      C549NLI1383.sStepC C549NLI1383.preC C549NLI1383.hstepC
      C549NLI1383.c549Check
      (hpre610_of_preC C549NLI1383.piLit C549NLI1383.preC fun _ => rfl)
      C549NLI1383.piSJet rfl (fun _ _ => rfl) ⟨(5198240040709 : Int), 62499999999⟩ ⟨(16634368130269 : Int), 199999999999⟩ ⟨(3407607301103 : Int), 49999999999⟩ ⟨(47933274317673 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1383.leaf_pos x hmem

/-- Leaf `1384` (= `leafB 166`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf166 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 166).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1384.ctxC.D := hx
  have hsrc : (pnodes ⟨(10293979928093 : Int), 124999999999⟩ ⟨(16470367884949 : Int), 199999999999⟩ ⟨(33552200938323 : Int), 499999999999⟩ ⟨(47593723751287 : Int), 499999999999⟩).map PNode6.src = C549NLI1384.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1384.c549Cert C549NLI1384.ctxC
      C549NLI1384.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1384.c549Cert C549NLI1384.ctxC
      C549NLI1384.sStepC C549NLI1384.preC C549NLI1384.hstepC
      C549NLI1384.c549Check
      (hpre610_of_preC C549NLI1384.piLit C549NLI1384.preC fun _ => rfl)
      C549NLI1384.piSJet rfl (fun _ _ => rfl) ⟨(10293979928093 : Int), 124999999999⟩ ⟨(16470367884949 : Int), 199999999999⟩ ⟨(33552200938323 : Int), 499999999999⟩ ⟨(47593723751287 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1384.leaf_pos x hmem

/-- Leaf `1385` (= `leafB 167`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf167 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 167).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1385.ctxC.D := hx
  have hsrc : (pnodes ⟨(1693046923481 : Int), 19999999999⟩ ⟨(84652346174051 : Int), 999999999999⟩ ⟨(110955313819 : Int), 1599999999⟩ ⟨(97585978246261 : Int), 999999999999⟩).map PNode6.src = C549NLI1385.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1385.c549Cert C549NLI1385.ctxC
      C549NLI1385.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1385.c549Cert C549NLI1385.ctxC
      C549NLI1385.sStepC C549NLI1385.preC C549NLI1385.hstepC
      C549NLI1385.c549Check
      (hpre610_of_preC C549NLI1385.piLit C549NLI1385.preC fun _ => rfl)
      C549NLI1385.piSJet rfl (fun _ _ => rfl) ⟨(1693046923481 : Int), 19999999999⟩ ⟨(84652346174051 : Int), 999999999999⟩ ⟨(110955313819 : Int), 1599999999⟩ ⟨(97585978246261 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1385.leaf_pos x hmem

/-- Leaf `1386` (= `leafB 168`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf168 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 168).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1386.ctxC.D := hx
  have hsrc : (pnodes ⟨(18949356535717 : Int), 249999999999⟩ ⟨(75797426142869 : Int), 999999999999⟩ ⟨(15087128756993 : Int), 249999999999⟩ ⟨(3543683135651 : Int), 39999999999⟩).map PNode6.src = C549NLI1386.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1386.c549Cert C549NLI1386.ctxC
      C549NLI1386.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1386.c549Cert C549NLI1386.ctxC
      C549NLI1386.sStepC C549NLI1386.preC C549NLI1386.hstepC
      C549NLI1386.c549Check
      (hpre610_of_preC C549NLI1386.piLit C549NLI1386.preC fun _ => rfl)
      C549NLI1386.piSJet rfl (fun _ _ => rfl) ⟨(18949356535717 : Int), 249999999999⟩ ⟨(75797426142869 : Int), 999999999999⟩ ⟨(15087128756993 : Int), 249999999999⟩ ⟨(3543683135651 : Int), 39999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1386.leaf_pos x hmem

/-- Leaf `1387` (= `leafB 169`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf169 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 169).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1387.ctxC.D := hx
  have hsrc : (pnodes ⟨(75979827833771 : Int), 999999999999⟩ ⟨(18994956958443 : Int), 249999999999⟩ ⟨(15581510791703 : Int), 249999999999⟩ ⟨(3501161594321 : Int), 39999999999⟩).map PNode6.src = C549NLI1387.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1387.c549Cert C549NLI1387.ctxC
      C549NLI1387.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1387.c549Cert C549NLI1387.ctxC
      C549NLI1387.sStepC C549NLI1387.preC C549NLI1387.hstepC
      C549NLI1387.c549Check
      (hpre610_of_preC C549NLI1387.piLit C549NLI1387.preC fun _ => rfl)
      C549NLI1387.piSJet rfl (fun _ _ => rfl) ⟨(75979827833771 : Int), 999999999999⟩ ⟨(18994956958443 : Int), 249999999999⟩ ⟨(15581510791703 : Int), 249999999999⟩ ⟨(3501161594321 : Int), 39999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1387.leaf_pos x hmem

/-- Leaf `1388` (= `leafB 170`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf170 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 170).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1388.ctxC.D := hx
  have hsrc : (pnodes ⟨(78002234340319 : Int), 999999999999⟩ ⟨(487513964627 : Int), 6249999999⟩ ⟨(8033749276549 : Int), 124999999999⟩ ⟨(560345351383 : Int), 6249999999⟩).map PNode6.src = C549NLI1388.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1388.c549Cert C549NLI1388.ctxC
      C549NLI1388.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1388.c549Cert C549NLI1388.ctxC
      C549NLI1388.sStepC C549NLI1388.preC C549NLI1388.hstepC
      C549NLI1388.c549Check
      (hpre610_of_preC C549NLI1388.piLit C549NLI1388.preC fun _ => rfl)
      C549NLI1388.piSJet rfl (fun _ _ => rfl) ⟨(78002234340319 : Int), 999999999999⟩ ⟨(487513964627 : Int), 6249999999⟩ ⟨(8033749276549 : Int), 124999999999⟩ ⟨(560345351383 : Int), 6249999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1388.leaf_pos x hmem

/-- Leaf `1389` (= `leafB 171`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf171 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 171).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1389.ctxC.D := hx
  have hsrc : (pnodes ⟨(9834145045467 : Int), 124999999999⟩ ⟨(78673160363737 : Int), 999999999999⟩ ⟨(63109683690009 : Int), 999999999999⟩ ⟨(91630235991093 : Int), 999999999999⟩).map PNode6.src = C549NLI1389.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1389.c549Cert C549NLI1389.ctxC
      C549NLI1389.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1389.c549Cert C549NLI1389.ctxC
      C549NLI1389.sStepC C549NLI1389.preC C549NLI1389.hstepC
      C549NLI1389.c549Check
      (hpre610_of_preC C549NLI1389.piLit C549NLI1389.preC fun _ => rfl)
      C549NLI1389.piSJet rfl (fun _ _ => rfl) ⟨(9834145045467 : Int), 124999999999⟩ ⟨(78673160363737 : Int), 999999999999⟩ ⟨(63109683690009 : Int), 999999999999⟩ ⟨(91630235991093 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1389.leaf_pos x hmem

/-- Leaf `1390` (= `leafB 172`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf172 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 172).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1390.ctxC.D := hx
  have hsrc : (pnodes ⟨(80208290756199 : Int), 999999999999⟩ ⟨(401041453781 : Int), 4999999999⟩ ⟨(32168219654749 : Int), 499999999999⟩ ⟨(23355355902123 : Int), 249999999999⟩).map PNode6.src = C549NLI1390.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1390.c549Cert C549NLI1390.ctxC
      C549NLI1390.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1390.c549Cert C549NLI1390.ctxC
      C549NLI1390.sStepC C549NLI1390.preC C549NLI1390.hstepC
      C549NLI1390.c549Check
      (hpre610_of_preC C549NLI1390.piLit C549NLI1390.preC fun _ => rfl)
      C549NLI1390.piSJet rfl (fun _ _ => rfl) ⟨(80208290756199 : Int), 999999999999⟩ ⟨(401041453781 : Int), 4999999999⟩ ⟨(32168219654749 : Int), 499999999999⟩ ⟨(23355355902123 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1390.leaf_pos x hmem

/-- Leaf `1391` (= `leafB 173`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf173 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 173).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1391.ctxC.D := hx
  have hsrc : (pnodes ⟨(9834145045467 : Int), 124999999999⟩ ⟨(78673160363737 : Int), 999999999999⟩ ⟨(63109683690009 : Int), 999999999999⟩ ⟨(91630235991093 : Int), 999999999999⟩).map PNode6.src = C549NLI1391.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1391.c549Cert C549NLI1391.ctxC
      C549NLI1391.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1391.c549Cert C549NLI1391.ctxC
      C549NLI1391.sStepC C549NLI1391.preC C549NLI1391.hstepC
      C549NLI1391.c549Check
      (hpre610_of_preC C549NLI1391.piLit C549NLI1391.preC fun _ => rfl)
      C549NLI1391.piSJet rfl (fun _ _ => rfl) ⟨(9834145045467 : Int), 124999999999⟩ ⟨(78673160363737 : Int), 999999999999⟩ ⟨(63109683690009 : Int), 999999999999⟩ ⟨(91630235991093 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1391.leaf_pos x hmem

/-- Leaf `1392` (= `leafB 174`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf174 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 174).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1392.ctxC.D := hx
  have hsrc : (pnodes ⟨(80208290756199 : Int), 999999999999⟩ ⟨(401041453781 : Int), 4999999999⟩ ⟨(32168219654749 : Int), 499999999999⟩ ⟨(23355355902123 : Int), 249999999999⟩).map PNode6.src = C549NLI1392.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1392.c549Cert C549NLI1392.ctxC
      C549NLI1392.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1392.c549Cert C549NLI1392.ctxC
      C549NLI1392.sStepC C549NLI1392.preC C549NLI1392.hstepC
      C549NLI1392.c549Check
      (hpre610_of_preC C549NLI1392.piLit C549NLI1392.preC fun _ => rfl)
      C549NLI1392.piSJet rfl (fun _ _ => rfl) ⟨(80208290756199 : Int), 999999999999⟩ ⟨(401041453781 : Int), 4999999999⟩ ⟨(32168219654749 : Int), 499999999999⟩ ⟨(23355355902123 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1392.leaf_pos x hmem

/-- Leaf `1393` (= `leafB 175`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf175 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 175).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1393.ctxC.D := hx
  have hsrc : (pnodes ⟨(20431943858839 : Int), 249999999999⟩ ⟨(81727775435357 : Int), 999999999999⟩ ⟨(66069272718699 : Int), 999999999999⟩ ⟨(47417585761103 : Int), 499999999999⟩).map PNode6.src = C549NLI1393.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1393.c549Cert C549NLI1393.ctxC
      C549NLI1393.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1393.c549Cert C549NLI1393.ctxC
      C549NLI1393.sStepC C549NLI1393.preC C549NLI1393.hstepC
      C549NLI1393.c549Check
      (hpre610_of_preC C549NLI1393.piLit C549NLI1393.preC fun _ => rfl)
      C549NLI1393.piSJet rfl (fun _ _ => rfl) ⟨(20431943858839 : Int), 249999999999⟩ ⟨(81727775435357 : Int), 999999999999⟩ ⟨(66069272718699 : Int), 999999999999⟩ ⟨(47417585761103 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1393.leaf_pos x hmem

/-- Leaf `1394` (= `leafB 176`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf176 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 176).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1394.ctxC.D := hx
  have hsrc : (pnodes ⟨(83494304710091 : Int), 999999999999⟩ ⟨(20873576177523 : Int), 249999999999⟩ ⟨(67526795624991 : Int), 999999999999⟩ ⟨(19372898297017 : Int), 199999999999⟩).map PNode6.src = C549NLI1394.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1394.c549Cert C549NLI1394.ctxC
      C549NLI1394.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1394.c549Cert C549NLI1394.ctxC
      C549NLI1394.sStepC C549NLI1394.preC C549NLI1394.hstepC
      C549NLI1394.c549Check
      (hpre610_of_preC C549NLI1394.piLit C549NLI1394.preC fun _ => rfl)
      C549NLI1394.piSJet rfl (fun _ _ => rfl) ⟨(83494304710091 : Int), 999999999999⟩ ⟨(20873576177523 : Int), 249999999999⟩ ⟨(67526795624991 : Int), 999999999999⟩ ⟨(19372898297017 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1394.leaf_pos x hmem

/-- Leaf `1395` (= `leafB 177`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf177 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 177).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1395.ctxC.D := hx
  have hsrc : (pnodes ⟨(81273149348037 : Int), 999999999999⟩ ⟨(40636574674019 : Int), 499999999999⟩ ⟨(64893379204443 : Int), 999999999999⟩ ⟨(5929105561143 : Int), 62499999999⟩).map PNode6.src = C549NLI1395.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1395.c549Cert C549NLI1395.ctxC
      C549NLI1395.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1395.c549Cert C549NLI1395.ctxC
      C549NLI1395.sStepC C549NLI1395.preC C549NLI1395.hstepC
      C549NLI1395.c549Check
      (hpre610_of_preC C549NLI1395.piLit C549NLI1395.preC fun _ => rfl)
      C549NLI1395.piSJet rfl (fun _ _ => rfl) ⟨(81273149348037 : Int), 999999999999⟩ ⟨(40636574674019 : Int), 499999999999⟩ ⟨(64893379204443 : Int), 999999999999⟩ ⟨(5929105561143 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1395.leaf_pos x hmem

/-- Leaf `1396` (= `leafB 178`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf178 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 178).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1396.ctxC.D := hx
  have hsrc : (pnodes ⟨(16230929920277 : Int), 199999999999⟩ ⟨(40577324800693 : Int), 499999999999⟩ ⟨(33347185143853 : Int), 499999999999⟩ ⟨(46701218602339 : Int), 499999999999⟩).map PNode6.src = C549NLI1396.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1396.c549Cert C549NLI1396.ctxC
      C549NLI1396.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1396.c549Cert C549NLI1396.ctxC
      C549NLI1396.sStepC C549NLI1396.preC C549NLI1396.hstepC
      C549NLI1396.c549Check
      (hpre610_of_preC C549NLI1396.piLit C549NLI1396.preC fun _ => rfl)
      C549NLI1396.piSJet rfl (fun _ _ => rfl) ⟨(16230929920277 : Int), 199999999999⟩ ⟨(40577324800693 : Int), 499999999999⟩ ⟨(33347185143853 : Int), 499999999999⟩ ⟨(46701218602339 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1396.leaf_pos x hmem

/-- Leaf `1397` (= `leafB 179`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf179 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 179).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1397.ctxC.D := hx
  have hsrc : (pnodes ⟨(20889010751537 : Int), 249999999999⟩ ⟨(83556043006149 : Int), 999999999999⟩ ⟨(69052258629667 : Int), 999999999999⟩ ⟨(95890615932073 : Int), 999999999999⟩).map PNode6.src = C549NLI1397.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1397.c549Cert C549NLI1397.ctxC
      C549NLI1397.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1397.c549Cert C549NLI1397.ctxC
      C549NLI1397.sStepC C549NLI1397.preC C549NLI1397.hstepC
      C549NLI1397.c549Check
      (hpre610_of_preC C549NLI1397.piLit C549NLI1397.preC fun _ => rfl)
      C549NLI1397.piSJet rfl (fun _ _ => rfl) ⟨(20889010751537 : Int), 249999999999⟩ ⟨(83556043006149 : Int), 999999999999⟩ ⟨(69052258629667 : Int), 999999999999⟩ ⟨(95890615932073 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1397.leaf_pos x hmem

/-- Leaf `1398` (= `leafB 180`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf180 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 180).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1398.ctxC.D := hx
  have hsrc : (pnodes ⟨(84516361670391 : Int), 999999999999⟩ ⟨(10564545208799 : Int), 124999999999⟩ ⟨(4255812583557 : Int), 62499999999⟩ ⟨(6139451684639 : Int), 62499999999⟩).map PNode6.src = C549NLI1398.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1398.c549Cert C549NLI1398.ctxC
      C549NLI1398.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1398.c549Cert C549NLI1398.ctxC
      C549NLI1398.sStepC C549NLI1398.preC C549NLI1398.hstepC
      C549NLI1398.c549Check
      (hpre610_of_preC C549NLI1398.piLit C549NLI1398.preC fun _ => rfl)
      C549NLI1398.piSJet rfl (fun _ _ => rfl) ⟨(84516361670391 : Int), 999999999999⟩ ⟨(10564545208799 : Int), 124999999999⟩ ⟨(4255812583557 : Int), 62499999999⟩ ⟨(6139451684639 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1398.leaf_pos x hmem

/-- Leaf `1399` (= `leafB 181`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf181 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 181).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1399.ctxC.D := hx
  have hsrc : (pnodes ⟨(17197051074901 : Int), 199999999999⟩ ⟨(42992627687253 : Int), 499999999999⟩ ⟨(69129154868489 : Int), 999999999999⟩ ⟨(100040432979903 : Int), 999999999999⟩).map PNode6.src = C549NLI1399.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1399.c549Cert C549NLI1399.ctxC
      C549NLI1399.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1399.c549Cert C549NLI1399.ctxC
      C549NLI1399.sStepC C549NLI1399.preC C549NLI1399.hstepC
      C549NLI1399.c549Check
      (hpre610_of_preC C549NLI1399.piLit C549NLI1399.preC fun _ => rfl)
      C549NLI1399.piSJet rfl (fun _ _ => rfl) ⟨(17197051074901 : Int), 199999999999⟩ ⟨(42992627687253 : Int), 499999999999⟩ ⟨(69129154868489 : Int), 999999999999⟩ ⟨(100040432979903 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1399.leaf_pos x hmem

/-- Leaf `1400` (= `leafB 182`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf182 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 182).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1400.ctxC.D := hx
  have hsrc : (pnodes ⟨(84516361670391 : Int), 999999999999⟩ ⟨(10564545208799 : Int), 124999999999⟩ ⟨(4255812583557 : Int), 62499999999⟩ ⟨(6139451684639 : Int), 62499999999⟩).map PNode6.src = C549NLI1400.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1400.c549Cert C549NLI1400.ctxC
      C549NLI1400.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1400.c549Cert C549NLI1400.ctxC
      C549NLI1400.sStepC C549NLI1400.preC C549NLI1400.hstepC
      C549NLI1400.c549Check
      (hpre610_of_preC C549NLI1400.piLit C549NLI1400.preC fun _ => rfl)
      C549NLI1400.piSJet rfl (fun _ _ => rfl) ⟨(84516361670391 : Int), 999999999999⟩ ⟨(10564545208799 : Int), 124999999999⟩ ⟨(4255812583557 : Int), 62499999999⟩ ⟨(6139451684639 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1400.leaf_pos x hmem

/-- Leaf `1401` (= `leafB 183`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf183 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 183).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1401.ctxC.D := hx
  have hsrc : (pnodes ⟨(17197051074901 : Int), 199999999999⟩ ⟨(42992627687253 : Int), 499999999999⟩ ⟨(69129154868489 : Int), 999999999999⟩ ⟨(100040432979903 : Int), 999999999999⟩).map PNode6.src = C549NLI1401.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1401.c549Cert C549NLI1401.ctxC
      C549NLI1401.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1401.c549Cert C549NLI1401.ctxC
      C549NLI1401.sStepC C549NLI1401.preC C549NLI1401.hstepC
      C549NLI1401.c549Check
      (hpre610_of_preC C549NLI1401.piLit C549NLI1401.preC fun _ => rfl)
      C549NLI1401.piSJet rfl (fun _ _ => rfl) ⟨(17197051074901 : Int), 199999999999⟩ ⟨(42992627687253 : Int), 499999999999⟩ ⟨(69129154868489 : Int), 999999999999⟩ ⟨(100040432979903 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1401.leaf_pos x hmem

/-- Leaf `1402` (= `leafB 184`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf184 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 184).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1402.ctxC.D := hx
  have hsrc : (pnodes ⟨(2747756162113 : Int), 31249999999⟩ ⟨(87928197187617 : Int), 999999999999⟩ ⟨(7142342816011 : Int), 99999999999⟩ ⟨(50895553909911 : Int), 499999999999⟩).map PNode6.src = C549NLI1402.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1402.c549Cert C549NLI1402.ctxC
      C549NLI1402.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1402.c549Cert C549NLI1402.ctxC
      C549NLI1402.sStepC C549NLI1402.preC C549NLI1402.hstepC
      C549NLI1402.c549Check
      (hpre610_of_preC C549NLI1402.piLit C549NLI1402.preC fun _ => rfl)
      C549NLI1402.piSJet rfl (fun _ _ => rfl) ⟨(2747756162113 : Int), 31249999999⟩ ⟨(87928197187617 : Int), 999999999999⟩ ⟨(7142342816011 : Int), 99999999999⟩ ⟨(50895553909911 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1402.leaf_pos x hmem

/-- Leaf `1403` (= `leafB 185`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf185 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB 185).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1403.ctxC.D := hx
  have hsrc : (pnodes ⟨(11208152153207 : Int), 124999999999⟩ ⟨(89665217225657 : Int), 999999999999⟩ ⟨(3639775244723 : Int), 49999999999⟩ ⟨(51914633841069 : Int), 499999999999⟩).map PNode6.src = C549NLI1403.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1403.c549Cert C549NLI1403.ctxC
      C549NLI1403.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1403.c549Cert C549NLI1403.ctxC
      C549NLI1403.sStepC C549NLI1403.preC C549NLI1403.hstepC
      C549NLI1403.c549Check
      (hpre610_of_preC C549NLI1403.piLit C549NLI1403.preC fun _ => rfl)
      C549NLI1403.piSJet rfl (fun _ _ => rfl) ⟨(11208152153207 : Int), 124999999999⟩ ⟨(89665217225657 : Int), 999999999999⟩ ⟨(3639775244723 : Int), 49999999999⟩ ⟨(51914633841069 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1403.leaf_pos x hmem

/- The shard's leaf family, in the `root_covers_full` input shape.

`maxRecDepth` is an elaboration-resource bump only (the 186-way
`Fin` dispatch of the match compiler); the statement and the kernel-checked
proof term are unchanged — same device as `LpIneqProps.lpIneqTable_length`
(`maxRecDepth 2048 in`) and `PackIneqTskXLLIPLSClose` (`maxRecDepth
1000000`, 6,612-leaf assembly). -/
set_option maxRecDepth 10000 in
theorem shard_leaves (j : Fin 186) (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1001.leafB j).mem x) :
    0 < C549Align.F549cert x := by
  match j, hx with
  | ⟨0, _⟩, hx => exact lf0 x hx
  | ⟨1, _⟩, hx => exact lf1 x hx
  | ⟨2, _⟩, hx => exact lf2 x hx
  | ⟨3, _⟩, hx => exact lf3 x hx
  | ⟨4, _⟩, hx => exact lf4 x hx
  | ⟨5, _⟩, hx => exact lf5 x hx
  | ⟨6, _⟩, hx => exact lf6 x hx
  | ⟨7, _⟩, hx => exact lf7 x hx
  | ⟨8, _⟩, hx => exact lf8 x hx
  | ⟨9, _⟩, hx => exact lf9 x hx
  | ⟨10, _⟩, hx => exact lf10 x hx
  | ⟨11, _⟩, hx => exact lf11 x hx
  | ⟨12, _⟩, hx => exact lf12 x hx
  | ⟨13, _⟩, hx => exact lf13 x hx
  | ⟨14, _⟩, hx => exact lf14 x hx
  | ⟨15, _⟩, hx => exact lf15 x hx
  | ⟨16, _⟩, hx => exact lf16 x hx
  | ⟨17, _⟩, hx => exact lf17 x hx
  | ⟨18, _⟩, hx => exact lf18 x hx
  | ⟨19, _⟩, hx => exact lf19 x hx
  | ⟨20, _⟩, hx => exact lf20 x hx
  | ⟨21, _⟩, hx => exact lf21 x hx
  | ⟨22, _⟩, hx => exact lf22 x hx
  | ⟨23, _⟩, hx => exact lf23 x hx
  | ⟨24, _⟩, hx => exact lf24 x hx
  | ⟨25, _⟩, hx => exact lf25 x hx
  | ⟨26, _⟩, hx => exact lf26 x hx
  | ⟨27, _⟩, hx => exact lf27 x hx
  | ⟨28, _⟩, hx => exact lf28 x hx
  | ⟨29, _⟩, hx => exact lf29 x hx
  | ⟨30, _⟩, hx => exact lf30 x hx
  | ⟨31, _⟩, hx => exact lf31 x hx
  | ⟨32, _⟩, hx => exact lf32 x hx
  | ⟨33, _⟩, hx => exact lf33 x hx
  | ⟨34, _⟩, hx => exact lf34 x hx
  | ⟨35, _⟩, hx => exact lf35 x hx
  | ⟨36, _⟩, hx => exact lf36 x hx
  | ⟨37, _⟩, hx => exact lf37 x hx
  | ⟨38, _⟩, hx => exact lf38 x hx
  | ⟨39, _⟩, hx => exact lf39 x hx
  | ⟨40, _⟩, hx => exact lf40 x hx
  | ⟨41, _⟩, hx => exact lf41 x hx
  | ⟨42, _⟩, hx => exact lf42 x hx
  | ⟨43, _⟩, hx => exact lf43 x hx
  | ⟨44, _⟩, hx => exact lf44 x hx
  | ⟨45, _⟩, hx => exact lf45 x hx
  | ⟨46, _⟩, hx => exact lf46 x hx
  | ⟨47, _⟩, hx => exact lf47 x hx
  | ⟨48, _⟩, hx => exact lf48 x hx
  | ⟨49, _⟩, hx => exact lf49 x hx
  | ⟨50, _⟩, hx => exact lf50 x hx
  | ⟨51, _⟩, hx => exact lf51 x hx
  | ⟨52, _⟩, hx => exact lf52 x hx
  | ⟨53, _⟩, hx => exact lf53 x hx
  | ⟨54, _⟩, hx => exact lf54 x hx
  | ⟨55, _⟩, hx => exact lf55 x hx
  | ⟨56, _⟩, hx => exact lf56 x hx
  | ⟨57, _⟩, hx => exact lf57 x hx
  | ⟨58, _⟩, hx => exact lf58 x hx
  | ⟨59, _⟩, hx => exact lf59 x hx
  | ⟨60, _⟩, hx => exact lf60 x hx
  | ⟨61, _⟩, hx => exact lf61 x hx
  | ⟨62, _⟩, hx => exact lf62 x hx
  | ⟨63, _⟩, hx => exact lf63 x hx
  | ⟨64, _⟩, hx => exact lf64 x hx
  | ⟨65, _⟩, hx => exact lf65 x hx
  | ⟨66, _⟩, hx => exact lf66 x hx
  | ⟨67, _⟩, hx => exact lf67 x hx
  | ⟨68, _⟩, hx => exact lf68 x hx
  | ⟨69, _⟩, hx => exact lf69 x hx
  | ⟨70, _⟩, hx => exact lf70 x hx
  | ⟨71, _⟩, hx => exact lf71 x hx
  | ⟨72, _⟩, hx => exact lf72 x hx
  | ⟨73, _⟩, hx => exact lf73 x hx
  | ⟨74, _⟩, hx => exact lf74 x hx
  | ⟨75, _⟩, hx => exact lf75 x hx
  | ⟨76, _⟩, hx => exact lf76 x hx
  | ⟨77, _⟩, hx => exact lf77 x hx
  | ⟨78, _⟩, hx => exact lf78 x hx
  | ⟨79, _⟩, hx => exact lf79 x hx
  | ⟨80, _⟩, hx => exact lf80 x hx
  | ⟨81, _⟩, hx => exact lf81 x hx
  | ⟨82, _⟩, hx => exact lf82 x hx
  | ⟨83, _⟩, hx => exact lf83 x hx
  | ⟨84, _⟩, hx => exact lf84 x hx
  | ⟨85, _⟩, hx => exact lf85 x hx
  | ⟨86, _⟩, hx => exact lf86 x hx
  | ⟨87, _⟩, hx => exact lf87 x hx
  | ⟨88, _⟩, hx => exact lf88 x hx
  | ⟨89, _⟩, hx => exact lf89 x hx
  | ⟨90, _⟩, hx => exact lf90 x hx
  | ⟨91, _⟩, hx => exact lf91 x hx
  | ⟨92, _⟩, hx => exact lf92 x hx
  | ⟨93, _⟩, hx => exact lf93 x hx
  | ⟨94, _⟩, hx => exact lf94 x hx
  | ⟨95, _⟩, hx => exact lf95 x hx
  | ⟨96, _⟩, hx => exact lf96 x hx
  | ⟨97, _⟩, hx => exact lf97 x hx
  | ⟨98, _⟩, hx => exact lf98 x hx
  | ⟨99, _⟩, hx => exact lf99 x hx
  | ⟨100, _⟩, hx => exact lf100 x hx
  | ⟨101, _⟩, hx => exact lf101 x hx
  | ⟨102, _⟩, hx => exact lf102 x hx
  | ⟨103, _⟩, hx => exact lf103 x hx
  | ⟨104, _⟩, hx => exact lf104 x hx
  | ⟨105, _⟩, hx => exact lf105 x hx
  | ⟨106, _⟩, hx => exact lf106 x hx
  | ⟨107, _⟩, hx => exact lf107 x hx
  | ⟨108, _⟩, hx => exact lf108 x hx
  | ⟨109, _⟩, hx => exact lf109 x hx
  | ⟨110, _⟩, hx => exact lf110 x hx
  | ⟨111, _⟩, hx => exact lf111 x hx
  | ⟨112, _⟩, hx => exact lf112 x hx
  | ⟨113, _⟩, hx => exact lf113 x hx
  | ⟨114, _⟩, hx => exact lf114 x hx
  | ⟨115, _⟩, hx => exact lf115 x hx
  | ⟨116, _⟩, hx => exact lf116 x hx
  | ⟨117, _⟩, hx => exact lf117 x hx
  | ⟨118, _⟩, hx => exact lf118 x hx
  | ⟨119, _⟩, hx => exact lf119 x hx
  | ⟨120, _⟩, hx => exact lf120 x hx
  | ⟨121, _⟩, hx => exact lf121 x hx
  | ⟨122, _⟩, hx => exact lf122 x hx
  | ⟨123, _⟩, hx => exact lf123 x hx
  | ⟨124, _⟩, hx => exact lf124 x hx
  | ⟨125, _⟩, hx => exact lf125 x hx
  | ⟨126, _⟩, hx => exact lf126 x hx
  | ⟨127, _⟩, hx => exact lf127 x hx
  | ⟨128, _⟩, hx => exact lf128 x hx
  | ⟨129, _⟩, hx => exact lf129 x hx
  | ⟨130, _⟩, hx => exact lf130 x hx
  | ⟨131, _⟩, hx => exact lf131 x hx
  | ⟨132, _⟩, hx => exact lf132 x hx
  | ⟨133, _⟩, hx => exact lf133 x hx
  | ⟨134, _⟩, hx => exact lf134 x hx
  | ⟨135, _⟩, hx => exact lf135 x hx
  | ⟨136, _⟩, hx => exact lf136 x hx
  | ⟨137, _⟩, hx => exact lf137 x hx
  | ⟨138, _⟩, hx => exact lf138 x hx
  | ⟨139, _⟩, hx => exact lf139 x hx
  | ⟨140, _⟩, hx => exact lf140 x hx
  | ⟨141, _⟩, hx => exact lf141 x hx
  | ⟨142, _⟩, hx => exact lf142 x hx
  | ⟨143, _⟩, hx => exact lf143 x hx
  | ⟨144, _⟩, hx => exact lf144 x hx
  | ⟨145, _⟩, hx => exact lf145 x hx
  | ⟨146, _⟩, hx => exact lf146 x hx
  | ⟨147, _⟩, hx => exact lf147 x hx
  | ⟨148, _⟩, hx => exact lf148 x hx
  | ⟨149, _⟩, hx => exact lf149 x hx
  | ⟨150, _⟩, hx => exact lf150 x hx
  | ⟨151, _⟩, hx => exact lf151 x hx
  | ⟨152, _⟩, hx => exact lf152 x hx
  | ⟨153, _⟩, hx => exact lf153 x hx
  | ⟨154, _⟩, hx => exact lf154 x hx
  | ⟨155, _⟩, hx => exact lf155 x hx
  | ⟨156, _⟩, hx => exact lf156 x hx
  | ⟨157, _⟩, hx => exact lf157 x hx
  | ⟨158, _⟩, hx => exact lf158 x hx
  | ⟨159, _⟩, hx => exact lf159 x hx
  | ⟨160, _⟩, hx => exact lf160 x hx
  | ⟨161, _⟩, hx => exact lf161 x hx
  | ⟨162, _⟩, hx => exact lf162 x hx
  | ⟨163, _⟩, hx => exact lf163 x hx
  | ⟨164, _⟩, hx => exact lf164 x hx
  | ⟨165, _⟩, hx => exact lf165 x hx
  | ⟨166, _⟩, hx => exact lf166 x hx
  | ⟨167, _⟩, hx => exact lf167 x hx
  | ⟨168, _⟩, hx => exact lf168 x hx
  | ⟨169, _⟩, hx => exact lf169 x hx
  | ⟨170, _⟩, hx => exact lf170 x hx
  | ⟨171, _⟩, hx => exact lf171 x hx
  | ⟨172, _⟩, hx => exact lf172 x hx
  | ⟨173, _⟩, hx => exact lf173 x hx
  | ⟨174, _⟩, hx => exact lf174 x hx
  | ⟨175, _⟩, hx => exact lf175 x hx
  | ⟨176, _⟩, hx => exact lf176 x hx
  | ⟨177, _⟩, hx => exact lf177 x hx
  | ⟨178, _⟩, hx => exact lf178 x hx
  | ⟨179, _⟩, hx => exact lf179 x hx
  | ⟨180, _⟩, hx => exact lf180 x hx
  | ⟨181, _⟩, hx => exact lf181 x hx
  | ⟨182, _⟩, hx => exact lf182 x hx
  | ⟨183, _⟩, hx => exact lf183 x hx
  | ⟨184, _⟩, hx => exact lf184 x hx
  | ⟨185, _⟩, hx => exact lf185 x hx
  | ⟨j + 186, hj⟩, _ => exact absurd hj (by omega)  -- unreachable (isLt)

#print axioms shard_leaves

end Shard1001
end C549G5
end NLI6
end Kepler.Text.TaylorSecond
