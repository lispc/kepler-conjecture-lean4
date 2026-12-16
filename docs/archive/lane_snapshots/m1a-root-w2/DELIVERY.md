# DELIVERY — 车道 `m1a-root-w2`（M1a 第二波：根件真证）

- 开工 HEAD：`f977018b`；打包时 HEAD：`5fe9b91f`；**收工复核时 HEAD：`da9b5fd4069d50e9bee16c2c75ab47a7ecffcf1b`**（飞行中又推进 2 次）
- **kit 基座 = `f977018b`**（三件目标文件在 `f977018b..da9b5fd4` 之间 **零改动**，`git diff --stat` 为空；四份 kit 在 `da9b5fd4` 上重跑 `git apply --check -p1` 全过，见 Evidence §1/§6）
- 施工目录 `/tmp/m1a-root-w2/`（shadow lib + shadow src）；**本车道对主仓零写入**（主仓当前唯一 ` M` 是并发车道 capstone-refresh-w2 的 `LocalConcl.lean` 增量插入，非本车道所为，见 Evidence §1）
- 纪律：只用 standalone lean（`nice -n 19 lean`，见 Evidence §2）；未跑 `lake build` / `auto_gate.sh` / 官方地图仪器；自有 lean 并发 = 1

---

## 0. 一句话结论

**闭 4 件 35 根件成员（`sgtrnaf_p12`、`AQICLXA`、`FZIOTEF`、`MXQTIED_p26`），另闭 4 件同族辅助 sorry（`AQICLXA_SLICE`、`FUNOUYH_SLICE`、`MXQTIED_PRIME_p26`、`MXQTIED_PRIME2_p26`），共 8 个声明；`#print axioms` 全部恰 `[propext, Classical.choice, Quot.sound]`。** 交付 3 份 per-file kit + 2 个新上游 kernel 模块（纯新增），全部 `git apply --check -p1` 通过、roundtrip 逐字节复现。

---

## 1. 闭件表

| # | 件名（35 根件表序） | 文件:行（收工文件） | 证明路径 | axioms |
|---|---|---|---|---|
| 1 | `sgtrnaf_p12`（表 #34） | `lean/Kepler/Text/LocalAuto12.lean:282` | `SGTRNAF_krnl`（新 `SgtrnafKernel`：LocalAuto24 Section C 的 k=3..6 minimiser 案库逐字搬运 + LA27 的 `UXCKFPE2`/`SGTRNAF` body） | propext, Classical.choice, Quot.sound |
| 2 | `AQICLXA_SLICE`（辅助，非 35 表） | `lean/Kepler/Text/LocalAuto20.lean:1347` | `LKGRQUI_krnl`（新 `LkgrquiKernel`）+ 4 份 `isScsSliceV39` 半切片记录 bash | 标准三 |
| 3 | `AQICLXA`（表 #1） | `lean/Kepler/Text/LocalAuto20.lean:1398` | `w2AQICLXA_modulo AQICLXA_SLICE`（LA20 既有 `w1*` 装配的私有副本，`YXIONXL3` 半箭头） | 标准三 |
| 4 | `FUNOUYH_SLICE`（辅助，非 35 表） | `lean/Kepler/Text/LocalAuto20.lean:1405` | `LKGRQUI_krnl` + 半切片记录 bash | 标准三 |
| 5 | `FZIOTEF`（表 #2） | `lean/Kepler/Text/LocalAuto20.lean:1437` | `w2FZIOTEF_modulo FUNOUYH_SLICE` | 标准三 |
| 6 | `MXQTIED_PRIME_p26`（辅助） | `lean/Kepler/Text/LocalAuto26.lean:1239` | LA26 既有 `MXQTIED_TAU`（值传递）+ `MXQTIED_BB`（窗口嵌套） | 标准三 |
| 7 | `MXQTIED_PRIME2_p26`（辅助） | `lean/Kepler/Text/LocalAuto26.lean:1258` | `PRIME` + HOL `MIN_LEAST` 论证（`minNum` 取到性 + `MXQTIED_INDEX`） | 标准三 |
| 8 | `MXQTIED_p26`（表 #7） | `lean/Kepler/Text/LocalAuto26.lean:1316` | `PRIME2` + `unadorned_MMs_concl` 转换 | 标准三 |

新模块：`Work_SgtrnafKernel.lean`（1580 行，imports LA23 + LA36）、`Work_LkgrquiKernel.lean`（101 行，imports SgtrnafKernel + LA35）。两者 axiom 面实测标准三（Evidence §3）。

---

## 2. 每件与孪生体的差异与搬运手法

### 2.1 `sgtrnaf_p12` ← `SGTRNAF_p27`（首波判定的 3 个「精确同陈述真证」之一）

- **首波结论的更正**：`SGTRNAF_p27` 本身 axiom 面实测**已是标准三**，不是 sorryAx；它的真深度在 `UXCKFPE2_p27 → UXCKFPE_p24`（LA24 Section C），而 LA24 的 9 条 `XWITCCN_CASE_*_IS_SCS_p24`/`UXCKFPE_p24` 也**已全部真证且标准三**（首波把这层标为「case lemmas remain sorry in that lane」是 docstring 过时信息）。
- **锁死的只是 import 方向**：LA12 只 import LA1/PackingAuto2；真证在 LA24（LA24→LA20→LA12 环）与 LA27（→LA24）。故不能 import，只能搬 proof body。
- **搬运手法**：新模块 `SgtrnafKernel` 只 import **LA23 + LA36**（两者闭包均不含 LA12/LA20，已用 import-graph 脚本实测），把 LA24 的 **Section C 整段 1724–3230 行逐字搬运**（k=3 的 `w1*` 私有 kit、4/5/6 的 `aR*/bR*`、`flatten_mem_B_SY1_*`、`NOT_EMPTY_CASE_*`、`IN_NOT_EMPTY_B1_SY_*`、`HDPLYGY_CASE_30`、`TAUSTAR_EQ_TAU_STAR_3`、`XWITCCN_CASE_*`、`UXCKFPE`），仅做**声明重命名 `_p24 → _krnl`**（避免与 LocalAuto24 在 LocalConcl 内重名）；随后逐字搬运 LA27 的 `UXCKFPE2`/`SGTRNAF` body（`unadorned_MMs` 转换内联）。
- **statement 冻结**：LA12 的签名行逐字不动，只把 `:= sorry` 换成 `:= SGTRNAF_krnl s vv hs hu hBB hta`；`#check` 新旧 olean 输出逐字节相同（Evidence §4）。

### 2.2 `AQICLXA` / `FZIOTEF` ← `l20es_AQICLXA` / `l20es_FZIOTEF`（private，LocalConcl）

- 这两个 body 的真实依赖面：`l20es_SLICE_6I1_02/03`（`LKGRQUI_p27` 实例）+ `YXIONXL3_discharged`（= LA12 的 `YXIONXL3`，LA20 已可 import）+ `FZIOTEF_TRANS` 代数。
- `LKGRQUI_p27` 的真依赖面只有：LA35 四件引擎（`SCS_HALF_SLICE_IS_A_SCS_p35`、`SCS_SLICE_SYM_p35`、`QKNVMLB1_p35`、`QKNVMLB3_p35`，实测标准三）+ `SGTRNAF_krnl` + 3 个小引理。**LA35 的闭包不含 LA12/LA20**（实测），故新模块 `LkgrquiKernel`（imports SgtrnafKernel + LA35）把 LA27 Section H 逐字搬运为 `_krnl`。
- LA20 侧：把 LocalConcl 的 4 份 `l20es_half_6I1_*` 半切片记录 bash + 9 个表小引理搬为 `w2*` 私有件；`w1rot3/5/4`、`w1half3/5/4`、pair-union/lift、`w1propEqu_propEqu_mkUnadorned` 的**私有副本**（`w2*`）插在 `AQICLXA` 声明之前（原件在文件后段、声明顺序不可前向引用），随后 `AQICLXA_SLICE` / `FUNOUYH_SLICE` 用 `LKGRQUI_krnl` 补 `isScsSliceV39` 七分量，`AQICLXA := w2AQICLXA_modulo AQICLXA_SLICE`、`FZIOTEF := w2FZIOTEF_modulo FUNOUYH_SLICE`。
- **statement 冻结**：四个声明的签名行逐字不动（`:= by` 保留，仅 body 换 `exact …`）；`#check` 新旧输出逐字节相同（Evidence §4）。

### 2.3 `MXQTIED_p26`（LA26，无真孪生；用文件内既有已证 kit）

- HOL `PPBTYDQ.hl:231-560` 的三段式：`MXQTIED_PRIME`（BBprime 值传递）→ `MXQTIED_PRIME2`（index 最小性，`MIN_LEAST` 归谬）→ `MXQTIED`（+ `unadorned_MMs`）。
- LA26 已有 **proved** 的 `MXQTIED_TAU_p26` / `MXQTIED_BB_p26` / `MXQTIED_INDEX_p26`；本车道补 3 个 body + 1 个私有 `w2minNum_spec`（`LocalAuto1.la1minNum_spec` 的私有克隆，取到性与下界）。
- 归谬链：若 `BBindexMinV39 s' < BBindexV39 s' v`，取到 `w ∈ BBprime s'`；用 `w` 的 s'-极小性夹 `taustar s w ≤ taustar s v`、再用 `v` 的 s-极小性夹到任意 `BBs s u`，故 `w ∈ BBprime s`；`MXQTIED_INDEX` 给出 `BBindex s w < BBindex s v = BBindexMin s`，与 `minNum` 下界矛盾。
- **statement 冻结**：签名行逐字不动；`#check` 新旧输出逐字节相同。

---

## 3. 失败件清单与原因

**无「试了没过」件（2-strike 记录 = 0）。** 侦察后主动排除的候选（均记录理由，未消耗证明预算）：

| 候选 | 排除理由 |
|---|---|
| `VPWSHTO_p15` | HOL 1978– 的几何 capstone；其上游 `VPWSHTO1/200/2` 全为 sorry，PRIME 是反向消费者（首波已勘）；真证需先造 HOL 1978 前的直链几何，非浅件 |
| `URRPHBZ2`（PA13） | HOL 215–972 的 GIANT；依赖 `CLOSED_MCELL`、`ROGERS_INTER_V_LEMMA`、`EVENTUALLY_RADIAL_*` 等未闭根；同章 `DDZUPHJ` 模板不能覆盖 |
| `PQCSXWG1_p11` | `mkSimplex1` 距离实现恒等式（HOL PQCSXWG.hl:130 起），代数巨件 |
| `XWITCCN`（LA36） | 其 8 个 case lemma 在各具体系统上；本车道的通用 minimiser kernel 是 **LA36 的下游**（kernel imports LA36），无法回喂 LA36；若要闭需把 1507 行案库复制进 LA36 并解决 `SCS_*_IS_TRI_STABLE` 的声明顺序，成本/风险不划算 |
| `ASSWPOW_p25` / `AURSIPD_p18` / `general_482_deformation_p21` | 首波已勘为几何巨人（HOL 数百至 1600 行） |

---

## 4. per-file kit 与删除面核对

| kit | 增/删 | 删除面（逐行核对） | apply-check |
|---|---|---|---|
| `kit-LocalAuto12.diff` | +10 / −6 | 5 行过时 NEEDS docstring + 1 行 `MMsV39 s ≠ ∅ := sorry`（statement 行携带 sorry，冻结要求下唯一删除点） | ✅ `git apply --check -p1` @ `5fe9b91f` |
| `kit-LocalAuto20.diff` | +452 / −42 | 4 行 `sorry` + 4 段过时 NEEDS 注释（37 行）；**无其它删除** | ✅ |
| `kit-LocalAuto26.diff` | +73 / −3 | 3 行 `sorry`；**无其它删除** | ✅ |
| `kit-newfiles.diff`（`Work_SgtrnafKernel.lean` + `Work_LkgrquiKernel.lean`） | 纯新增 | 0 | ✅（创建两个新文件） |

- roundtrip：四份 kit 依次 apply 到 `f977018b` 的三份原件上，重建结果与 `Work_*.lean` **逐字节相同**（Evidence §5）。
- 新声明全部为 `private`（LA20 的 `w2*`、LA26 的 `w2minNum_spec`）；kernel 中公共名一律 `_krnl` 后缀，LocalConcl 内与 LA24/LA27 无重名。
- 新增 `sorry` = 0（kernel 两文件 `grep sorry` = 0；三文件 sorry 计数 6→4 / 15→8 / 14→11，减少量 = 本车道闭件数，新增 = 0）。

**应用顺序（给集成者）**：`kit-newfiles.diff` → `kit-LocalAuto12.diff` → `kit-LocalAuto20.diff` → `kit-LocalAuto26.diff`，随后 `lake build`；并跑一次改动件的 `#print axioms`（预期见表 1）。

---

## 5. 集成验证（shadow，全部 standalone lean）

在 `/tmp/m1a-root-w2/shadowlib`（仓 `.lake/build/lib/lean` 的逐文件 symlink 影子，改写模块落真 olean；仓 `.lake` 零触碰）上重编：

- 改动模块：`SgtrnafKernel` ✅、`LkgrquiKernel` ✅、`LocalAuto12` ✅、`LocalAuto20` ✅、`LocalAuto26` ✅（均 EXIT=0）
- 直接消费者全量：`LocalAuto24`（3m00s）✅、`LocalAuto33`（16s）✅、`LocalAuto16` ✅、`LocalAuto29` ✅、`LocalAuto32` ✅、`LocalConcl`（11.5k 行，EXIT=0）✅
- **名字冲突/import 环/statement 依赖：零失败**。

---

## 6. 预算自报

- 工具调用：约 **95 次**（估；含 11 次 standalone lean 全文件编译、5 次 axiom/statement probe、kit 生成与 4 次 apply-check/roundtrip）。低于 ~120 上限。
- 墙钟：约 **2 h 30 m**（23:12–23:45）。
- 自有并发：1（lean 前台串行；LocalConcl 后台编译期间只做只读/kit 准备，未再起 lean）。
- 2-strike：0 次。

---

## 7. 风险与给下一手的注记

1. **import 面加宽**：LA12 闭包新增 LA23+LA36，LA20 闭包新增 LA35（经 LkgrquiKernel）。有向无环已实测（LA35/LA36 闭包不含 LA12/LA20）；代价是 `lake build` 这些文件的编译时间上升（LA12 从秒级到导入 LA36 的分钟级量级）。若将来要减重，可把 SgtrnafKernel 的 k=3..6 案库上移到一个更小的共同上游（LA23）——本波不做。
2. **代码重复**：LA24 的 Section C 与 `SgtrnafKernel` 现在各存一份（LA24 因 import 环不能改为 import kernel 的逆序，但 LA24 已经 LA20→LkgrquiKernel 传递 import 到 kernel，重复声明因 `_krnl` 后缀而不冲突）。后续若 LA24 Section C 修 statement，需要镜像到 kernel（statement 必须保持与 root 件逐字一致）。
3. **LocalConcl 并发改动**：收工时主仓 `LocalConcl.lean` 有另一车道（capstone-refresh-w2）的 817 行增量插入；本车道 kit 不触碰 LocalConcl，但集成者须在其上重编以确认与 `_krnl` 名无冲突（按当前源码分析为不同名）。
4. **axiom 面复核**：本车道所有 `#print axioms` 都在 shadow（基于 `5fe9b91f` 的既有 oleans）测得标准三；正式落库后建议对表 1 八件重跑一次。
5. **假孪生纪律**：本波未消费首波列出的 9 组假孪生（`VPWSHTO_PRIME_p15` 等）；`SGTRNAF_p27`/`LKGRQUI_p27` 是首波标注的「真证但在下游」，本车道只搬其 proof body，不 import、不消费其 sorryAx 面（它们本身实测标准三）。
