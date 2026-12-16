# P0 小批 p0m4 DELIVERY — PA25 去 PA10 `RVFXZBU`，改接 PA14 `RVFXZBU_p14`

- 工作目录：`/tmp/p0m4`（热克隆，主仓 HEAD `ec40617c`，含 SF-49 + B6，已跑 fix_pkg_origins）
- Lean 工程根：`/tmp/p0m4/lean`（`.lake` 未手工改动，仅由 `lake build` 正常更新）
- 主仓交付文件：`~/repos/kepler-conjecture-lean4/lean/Kepler/Text/PackingAuto25.lean`（仅此文件被修改）
- 快照：`~/c17_backup/lane_snapshots/p0m4/PA25.lean`
- 未 git add / 未 gate / 未 commit

## 1. 改接点

| 位置（PA25） | 原 | 现 | 类型 |
|---|---|---|---|
| :2742（`MCELL4_LEAF3`） | `RVFXZBU (i := 4) ...` | `RVFXZBU_p14 (i := 4) ...` | term |
| :3298（`MCELL4_BARV_FI`） | `RVFXZBU (i := 4) ...` | `RVFXZBU_p14 (i := 4) ...` | term |
| :2681（`MCELL4_LEAF3` docstring） | `RVFXZBU`（PA10，i=4 支已证） | `RVFXZBU_p14`（PA14，i=4 支已证） | docstring |
| :3183（`MCELL4_BARV_FI` docstring） | `RVFXZBU`（PA10，i=4 支已证） | `RVFXZBU_p14`（PA14，i=4 支已证） | docstring |

- `RVFXZBU_p14` 与 PA10 `RVFXZBU` binder 名/顺序完全一致：`(hi) (hsat) (hpack) (hbar) (hperm) (hfix)`；保留 `(i := 4)`，未需调整隐式参数。
- 改接后 PA25 内 `grep -nE "RVFXZBU([^_]|$)"` 为空；`grep -n "RVFXZBU (i := 4)"` 为空；只剩 4 处 `RVFXZBU_p14`。
- `#print`（`pp.proofs true`）证明项检查：`MCELL4_BARV_FI` / `MCELL4_LEAF3` 的项中裸 `RVFXZBU` 出现 0 次，`RVFXZBU_p14` 出现 2 次（每个声明 1 次），`YIFVQDV_1` 2 次。

## 2. diff（git diff，主仓工作树）

```diff
diff --git a/lean/Kepler/Text/PackingAuto25.lean b/lean/Kepler/Text/PackingAuto25.lean
index e8a5129c..65ea06ec 100644
--- a/lean/Kepler/Text/PackingAuto25.lean
+++ b/lean/Kepler/Text/PackingAuto25.lean
@@ -2678,7 +2678,7 @@ theorem MCELL4_CARD4 (V : Set V3) (ul : List V3) (hp : Packing V) (hs : saturate
 
 /-- HOL `MCELL4_LEAF3`.
 2026-10-12 转真（装配级）：对换置换 `Equiv.swap 2 3` 的显式装配——
-`YIFVQDV_1`（PA7:1936，具名桩）给置换后 `barV V 3`，`RVFXZBU`（PA10，i=4 支
+`YIFVQDV_1`（PA7:1936，具名桩）给置换后 `barV V 3`，`RVFXZBU_p14`（PA14，i=4 支
 已证）给 `mcell4` 不变性，套 `MCELL4_LEAF2` 后经四点表 `[EL 0, EL 1, EL 3,
 EL 2] = leftActionList (swap 2 3) ul` 换回。债走账本：闭包含 YIFVQDV_1 的
 上游桩债（PA7 具名桩，非本波引入）。 -/
@@ -2739,7 +2739,7 @@ theorem MCELL4_LEAF3 (V : Set V3) (ul : List V3) (hp : Packing V) (hs : saturate
     have hbP : barV V 3 (leftActionList (Equiv.swap (2:ℕ) 3) ul) :=
       YIFVQDV_1 V ul 3 (Equiv.swap (2:ℕ) 3) hp hb hlt hperm
     have hmc : mcell 4 V (leftActionList (Equiv.swap (2:ℕ) 3) ul)
-        = mcell 4 V ul := RVFXZBU (i := 4) (by simp) hs hp hb hperm hfix
+        = mcell 4 V ul := RVFXZBU_p14 (i := 4) (by simp) hs hp hb hperm hfix
     have hn4 : ¬ nullSet (mcell4 V (leftActionList (Equiv.swap (2:ℕ) 3) ul)) := by
       rw [show mcell4 V (leftActionList (Equiv.swap (2:ℕ) 3) ul)
             = mcell 4 V (leftActionList (Equiv.swap (2:ℕ) 3) ul) from rfl,
@@ -3180,7 +3180,7 @@ private theorem p25_list4_eq (ul : List V3) (h : ul.length = 4) :
 2026-10-12 转真（装配级）：由 `MCELL4_FI_EL`（本波转真）的两序两案——
 `el 2 = f i` 时表即 `ul`（`p25_list4_eq`）零成本；`el 2 = f (i+1)` 时表是
 `leftActionList (Equiv.swap 2 3) ul`（同 `MCELL4_LEAF3` 的 swap 套件），经
-`YIFVQDV_1`（PA7 具名桩）+ `RVFXZBU`（PA10，i=4 支已证）搬移。 -/
+`YIFVQDV_1`（PA7 具名桩）+ `RVFXZBU_p14`（PA14，i=4 支已证）搬移。 -/
 theorem MCELL4_BARV_FI (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
     (i : ℕ) (hp : Packing V) (hs : saturated V)
     (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f) (hb : barV V 3 ul)
@@ -3295,7 +3295,7 @@ theorem MCELL4_BARV_FI (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ
     rw [show mcell4 V ul = mcell 4 V ul from rfl,
         show mcell4 V (leftActionList (Equiv.swap (2:ℕ) 3) ul)
           = mcell 4 V (leftActionList (Equiv.swap (2:ℕ) 3) ul) from rfl,
-        RVFXZBU (i := 4) (by simp) hs hp hb hperm hfix]
+        RVFXZBU_p14 (i := 4) (by simp) hs hp hb hperm hfix]
 
 /-- HOL `MCELL4_AZIM_LT_PI`. -/
 theorem MCELL4_AZIM_LT_PI (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
```

## 3. Build（无 -j/-K，单发串行）

### 3.1 `lake build Kepler.Text.PackingAuto25`

```
Build completed successfully (8711 jobs).
real 60.60
user 117.91
sys 11.93
```

- 模块的 olean 实际重编译（时间戳 19:31，源改动后）。
- 日志中 245 条 `declaration uses sorry` 均为 PA25 既有债务；改动涉及的 `MCELL4_LEAF3`（:2685）/ `MCELL4_BARV_FI`（:3184）**没有** sorry 警告。
- 无 error。

### 3.2 `lake build Kepler.Text.PackingConcl`（收口）

```
Build completed successfully (8715 jobs).
real 11.34
user 7.44
sys 6.04
```

- 无 error；输出中的 `sorryAx` 行是 PackingConcl 文件内既有 `#print axioms` 诊断（OXLZLEZ_concl 等），非本批引入。
- 内存：构建期间 `memory_pressure -Q` 报 system-wide free 79%，swap 用量 ~552 MB，未触发 >50% 停止线。

## 4. 探针（`lake env lean`，probe 文件在 /tmp，不入库）

```
'Kepler.Text.MCELL4_BARV_FI' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Kepler.Text.MCELL4_LEAF3' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Kepler.Text.RVFXZBU_p14' depends on axioms: [propext, Classical.choice, Quot.sound]
```

依赖逐一探针：

```
'Kepler.Text.YIFVQDV_1' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Kepler.Text.MCELL4_FI_EL' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Kepler.Text.MCELL4_CARD4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.MCELL4_CONVEX_HULL' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.MCELL4_LEAF2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.BARV_3_EXPLICIT' depends on axioms: [propext, Classical.choice, Quot.sound]
```

结论（重要，与任务预期不同）：`MCELL4_BARV_FI` / `MCELL4_LEAF3` **仍带 `sorryAx`**，但来源不再是 PA10 `RVFXZBU`。`RVFXZBU_p14` 本身是标准三、零 sorryAx；残留 `sorryAx` 来自 PA7 `YIFVQDV_1`（`PackingAuto7.lean:2697-2702`，显式 `sorry`），它在 PA25:2740 与 :3294 直接使用。PA25 范围内无法清零；需 PA7 车道补 `YIFVQDV_1`（或其上游）才能让这两个声明达到标准三。

`pp.proofs true #print` 证明项检查：裸 `RVFXZBU` 0 次、`RVFXZBU_p14` 2 次、`YIFVQDV_1` 2 次 → PA25 的 proof term 不再引用 PA10 `RVFXZBU`。

## 5. 全仓 PA10 `RVFXZBU` 消费点清单

### 5.1 term 级（真正的消费）

| 文件:行 | 声明 | 状态 |
|---|---|---|
| `PackingAuto25.lean:2742` | `MCELL4_LEAF3` | 本批已改接 `RVFXZBU_p14` |
| `PackingAuto25.lean:3298` | `MCELL4_BARV_FI` | 本批已改接 `RVFXZBU_p14` |
| `PackingAuto20.lean:818` | `private theorem p20k_perm_wit` | **仍消费 PA10**；跨文件，未改 |
| `PackingAuto20.lean:2114` | `private theorem p20g_perm_wit3` | **仍消费 PA10**；跨文件，未改 |
| `PackingAuto10.lean:413` | `theorem RVFXZBU` 本身 | 定义点 |

### 5.2 同名/前缀不同的声明（不是 PA10 消费点，避免误报）

- `PackingAuto2.lean:5489/5496/5507`：`RVFXZBU1_concl` / `RVFXZBU2_concl` / `RVFXZBU3_concl`（PA2 接口）。
- `PackingAuto24.lean:4688`：`RVFXZBU2_concl`。
- `PackingAuto17.lean:849`：`RVFXZBU_p14`。
- `PackingConcl.lean:380/388/400`：`RVFXZBU1_concl_discharged` / `RVFXZBU2_concl_discharged` / `RVFXZBU3_concl_discharged`。

### 5.3 仅 docstring / 注释提及（grep 审计会误报）

`PackingAuto10`（:6/:39/:176/:285/:344/:384-387/:389/:391/:575）、`PackingAuto13`（:40/:819）、`PackingAuto14`（:694/:847/:1082/:1085/:1100/:1972）、`PackingAuto17`（:40/:73/:673/:810/:815/:823/:867/:901/:927）、`PackingAuto20`（:1174/:1612/:2336）、`PackingAuto24`（:80/:1618/:3311/:4554/:4559/:4565/:4655/:4658/:4687/:4750/:4919/:6794）、`PackingAuto4`（:1372/:1385/:1398/:1411/:1424/:1437/:1450/:1463/:1497）、`PackingConcl`（:61/:69/:377/:379/:386/:395/:396）。

## 6. 新雷区 #360-#369

- **#360 探针预期修正**：`MCELL4_BARV_FI`/`MCELL4_LEAF3` 的 `sorryAx` 在改接后仍存在，唯一来源是 PA7 `YIFVQDV_1`（显式 `sorry`）；任务书"必须零 sorryAx"在 PA25 单文件范围内不可达。不要把该残留误判为本批回归。
- **#361 PA20 暗消费**：`p20k_perm_wit`(:818) / `p20g_perm_wit3`(:2114) 仍使用 PA10 `RVFXZBU`；"全仓 PA10 零消费"必须另开 PA20 小批，不能只凭 PA25 收工。
- **#362 地图父边不完整**：e2e 地图只记 `MCELL4_BARV_FI`(:3184/使用点 :5455)，实际 `MCELL4_LEAF3`(:2742) 也消费；只改一处会留下同文件第二根线。
- **#363 隐式 import 路径**：PA25 不直接 import PA14，`RVFXZBU_p14` 经 PA18→PA17→PA14（或 PA21→PA17→PA14）解析；后续若裁 PA17/PA18/PA21 的 import，此名会断。
- **#364 参数形**：`RVFXZBU_p14` 与 PA10 `RVFXZBU` binder 名/顺序一致，保留 `(i := 4)` 即可；不需要显式 `@` 或重排位置参数。
- **#365 sorry 警告计数不可用作回归信号**：PA25 构建固定带 245 条既有 `declaration uses sorry`；判断本批应看目标声明行号（:2685/:3184 无警告）或 `#print axioms`。
- **#366 Concl 诊断噪声**：`PackingConcl` 构建会打印 `OXLZLEZ_concl_discharged` 等的 `sorryAx` `#print axioms` info 行；这是文件内既有探针，不是本批新增债务。
- **#367 单点 `#print axioms` 无法定位 sorry 来源**：需逐依赖 probe；本次用 `YIFVQDV_1` / `MCELL4_FI_EL` / `MCELL4_LEAF2` / `RVFXZBU_p14` 分探针 + `pp.proofs true` 证明项 grep 才分清"PA10 已移除、PA7 桩仍在"。
- **#368 注释误报**：全仓仍有大量 docstring/注释形式的 "RVFXZBU（PA10）"（PA13/PA17/PA20/PA24/PackingConcl/PA4）；term 级审计必须过滤注释/反引号。
- **#369 前缀混淆**：`RVFXZBU2_concl`（PA2:5496 / PA24:4688）与 `RVFXZBU_p14` 共享前缀但不同定理；`grep RVFXZBU` 会混入 PA2 接口与 PA24 的 shim，勿计为 PA10 消费点。

## 7. 交付物 / 校验

| 项 | 值 |
|---|---|
| 主仓文件 | `~/repos/kepler-conjecture-lean4/lean/Kepler/Text/PackingAuto25.lean`（唯一修改，4 行） |
| 主仓 `git status` | `M lean/Kepler/Text/PackingAuto25.lean` |
| 快照 | `~/c17_backup/lane_snapshots/p0m4/PA25.lean` |
| md5（主仓/快照/热克隆一致） | `0c642fd2c974fb714e90779d00e323ed` |
| olean md5 | `2029c4ef770d8fcb7006764b5807910b` |
| build 日志 | `~/c17_backup/lane_snapshots/p0m4/build_pa25.log`、`build_concl.log` |
| 探针日志 | `probe_axioms.log`、`probe_deps.log`、`proofterm.log` |
| diff | `pa25.diff` |

## 8. 剩余风险

1. `MCELL4_BARV_FI` / `MCELL4_LEAF3` 仍有 `sorryAx`（PA7 `YIFVQDV_1` 桩），本批只完成了"去 PA10"这一半；零 sorryAx 需 PA7 车道。
2. PA20 两处 PA10 `RVFXZBU` term 消费仍在；若审计目标是"全仓 PA10 零消费"，尚未达成。
3. PA10 `RVFXZBU` 本身 `i=3` 仍 `sorry`，但已不在 PA25 的证明项锥内（仅作为可导入声明存在）。
4. 主仓只写了工作树，未 commit；后续若有人改 PA25 的这 4 行，需重新对 md5。
