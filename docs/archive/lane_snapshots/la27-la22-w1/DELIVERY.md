# DELIVERY — la27-la22-w1

车道：la27-la22-w1（LA27 战役波 3：**LA22 生成器 + 三 R 件 + s_init_list_alt**，账面 −4，BKOSSGE 半闭红利）
日期：2026-11-01｜基线：main @ `aa5be461`（续 159；仓库工作树只读未触；head22/head23 从该 HEAD 提取）
探针口径：`LEAN_PATH="$(cat /tmp/leanpath_pm12.txt)"`（/tmp/pm12_oleans 快照），`lean -M 16000`，禁 lake 子命令，未触 `.lake/`、`/tmp/lfainteg/`、`/tmp/pm12_oleans`。

## 0. 结论速览

1. **五件全闭，五件全净**：生成器 `is_scs_funlist_basic_p22`（翻案件，HEAD 仍 sorry —— recon 警告对 `aa5be461` 实测成立）+ 三 R 件 `is_scs_3T1_p22` / `is_scs_3T5_p22` / `is_scs_3M1_p22` + LA23 `s_init_list_alt_p23`。五件 `#print axioms`（全文件语境）全部 **[propext, Classical.choice, Quot.sound]**，零新 sorry/admit/native_decide，零 `open Classical`。
2. **sorry 本体刻度**：LA22 80→76（−4），LA23 41→40（−1），合计 −5。
3. **⚠ 闭法翻案（对 WORKORDER 波 3 ②）**：`is_scs_3T1/3T5_p22` 的"生成器直套"**不可行**——生成器结论型 `mkUnadornedV39 k d (funlistV39 a0 d k) …` 的 funlist 表默认 = `d`，而注册表 T/M 行的表默认是 `2`/`2 * h0 ≠ d`，unify 不动（实测报错）。三 R 件改走 **LA20:209 `SCS_3M1_IS_SCS` 孪生技法**（LA22 侧私有 kit 直接验证；LA20 import LA22，不能反向引，kit 私有复制）。生成器本体仍按单独立真证交付。件面、账面不受影响。
4. **红利精确口径**：`BKOSSGE_p16`（LA16:254，HEAD 已是 real 体）消费三 R 件；HEAD 态探针 `sorryAx` 实测，其残余 sorryAx 根 = `XWNHLMD_MM_p26`（LA26，`sorryAx` 实测；`MMS_IMP_BBS_p28` 已 CLEAN）。即本 kit 落地后 BKOSSGE_p16 的 **isScs 半**（3T1/3T5/3M1 三槽）即刻转净；全净还差 LA26 XWNHLMD 件——"半闭红利"坐实。

## 1. 前置实测表（HEAD = `aa5be461` 逐件实核）

| # | 件 | HEAD 位置 | HEAD 态 | 闭后 axiom 面 | 闭法 |
|---|---|---|---|---|---|
| 1 | `is_scs_funlist_basic_p22`（翻案件） | LA22:1333（sorry :1343） | **sorry（翻案确认）** | 标准三 | 私有 kit 五件 + 21 槽 refine，见 §2.1 |
| 2 | `is_scs_3T1_p22` | LA22:1669 | sorry | 标准三 | 直接验证（LA20 孪生技法），§2.2 |
| 3 | `is_scs_3T5_p22` | LA22:1689 | sorry | 标准三 | 同上 |
| 4 | `is_scs_3M1_p22` | LA22:1704 | sorry | 标准三 | 同上（WORKORDER 原案即 LA20:209 移植，58 行技法落地） |
| 5 | `s_init_list_alt_p23` | LA23:318（sorry :321） | sorry | 标准三 | JOTSWIX.hl:216-257 直译，§2.3 |

注：LA20:209 `SCS_3M1_IS_SCS` 本体在 HEAD 为 real（核对作为技法来源，不引用——LA20 依赖 LA22，反向 import 成环）。

## 2. 逐件闭法

### 2.1 生成器 `is_scs_funlist_basic_p22`（LA22 +251 行：私有 kit 5 件 + 真体）

- **私有支撑（新增，全部 private，置于生成器之前）**：
  - `la22psort_swap`：`psort k (j,i) = psort k (i,j)`（trichotomy 分支 + `if_pos/if_neg`）；
  - `la22p2mod_fun`：`Periodic2 f n → f (i%n) (j%n) = f i j`（LA22:1421 已有 `la22periodic2_mod` 的同型复制——原件在生成器之后定义，前移会动既有文件结构，按"只新增私有支撑"纪律改为改名复制）；
  - `la22funlist_periodic2`：`Periodic2 (funlistV39 data d k) k`（= LA20 `periodic2_funlist_p20` 移植）；
  - `la22funlist_sym`：funlist 对称（经 `la22psort_swap`）；
  - `la22funlist_edge_mod`：`funlistV39 data d k i (i+1) = funlistV39 data d k (i%k) (i%k+1)`（JOTSWIX.hl:241-257 mod 归约的 Lean 版；0<k 分两支：严格内 / `i%k+1 = k` 走第二坐标周期）。
- **真体**：`unfold isScsV39; dsimp only [mkUnadornedV39]` 后 21 槽 refine（复用 `is_scs_adj_p22` 槽型）：4×`periodic_empty`、a/am 用 `pa`、bm/b 用 `pb`、J 周期 `⟨rfl,rfl⟩`、对称槽 = `la22funlist_sym` ×4 + `rfl`、**链中槽 `a ≤ bm` 是唯一实质槽**（`hchain` 只给 `i<j<k` 窗，经 `la22p2mod_fun` 残差归约 + 表对称三明治全域化；两侧 `le_refl` 槽来自 unadorned 的 a=am、bm=b）、对角零 `simp [funlistV39]`、hb3/hbk 槽经 `la22funlist_edge_mod` 归约到 `(i%k, succ (i%k))`（k=3 时 subst 后查 hb3；`3<k` 时查 hbk）、J 两槽 `False.elim`、card 槽 `exact hcard`（`Nat.succ i` 与 `i+1` 定义等价直通）。
- 注意：本版 Mathlib 的 `simp only [mkUnadornedV39]` 会以 simproc 把 `False = False` 清成 `True`、把 `fa ≤ fa` 吸收——改用 `dsimp only [mkUnadornedV39]` 保槽型原文。

### 2.2 三 R 件（各 ~40 行，直接 `isScsV39` 逐槽验证）

- 骨架（LA20:209 同型）：`unfold isScsV39 scs3T1|scs3T5|scs3M1 mkUnadornedV39; dsimp only` → 21 槽 refine：周期槽 `la22funlist_periodic2`、对称槽 kit、对角零 simp、**链中槽**：残差归约（`la22p2mod_fun`）+ `interval_cases i%3 <;> interval_cases j%3` 9 case + 数值 simp 原子、a≥2 槽：`interval_cases i <;> interval_cases j` + `simp_all`（对角矛盾 case 由 `hne` 消）、b<4 槽：`la22funlist_edge_mod` + 3 case、b≤cstab 槽：`k=3` 矛盾消、card 槽：`key r ↔ r = 0` 三 case + `hS = {0}`（`rw [key (i%3) …]; omega`）+ `Set.ncard_singleton`。
- 三件的数值差：3T1 槽 (0,1) 值 √8（链 √8≤cstab、card 2*h0<cstab）；3T5 槽 (0,1) 值 2*h0/√8（链 2*h0≤√8、card 2*h0<√8）；3M1 槽 (0,1) 值 2*h0/cstab（纯小数）。card 集全为 `{0}`。
- **数值原子 10 件**（private，`la22two_le_sqrt8` … `la22two_le_two_h0`）：本版 Mathlib `norm_num` **不能**裁 `Real.sqrt 8` 对小数（probe 实测 4 例全败），全部经 LA22 既有 `sqrt8_flyspeck_p22`（2.828427<√8<2.828428）作小数拐杖 + `le_trans/lt_trans`。

### 2.3 `s_init_list_alt_p23`（LA23 +72 行）

- JOTSWIX.hl:216-257 直译。`sInitListV39` 前六 entries 与 `scs6I1…scs4I2` 逐字同构（`upperbd` zeta 为 6）——`simp only [sInitListV39, scs6I1, …, scs4I3]` 后 rfl。
- **7/8 entries（scs5I3/scs4I3）**：`a_pro ↔ funlist_v39` 两个函数等式
  - `key5`：`aPro-lambda@5 p q r = funlistV39 [(0,1)↦p; (0,2),(0,3),(1,3),(1,4),(2,4)↦r] q 5`（p=p 槽、q=funlist 默认=余圈边、r=对角）——25 残差 case；
  - `key4`：同型 3-entry 表 @4——16 case；
  - case-bash 前 `rw [← Nat.mod_add_mod i k 1]` 归一 `(i+1)%k`，`interval_cases` 判 `{a,b}={0,1}` 用 private `la23pair01`（`{a,b} = {0,1} ↔ (a=0∧b=1) ∨ (a=1∧b=0)`，ncard-free 双向构造）。
- 主证收尾：`rw [key5 (2*h0) 2 (2*h0), key5 √8 (2*h0) 6, key4 (2*h0) 2 √8, key4 √8 (2*h0) 6]`（rw 尾部自动 rfl 闭合）。
- 语法坑实录：本 Lean 的 `A ∨ B ↔ r = 0` 解析为 `A ∨ (B ↔ r = 0)`（`↔` 结合面比直觉宽），`intro r hr` 会炸——key 陈述必须加显式括号 `((A ∨ B) ↔ r = 0)`。

## 3. 全文件核算（每文件直译 + 审计探针，日志在案）

| 文件 | 直译 | 审计（+#print axioms 探针副本） | sorry 本体 | 行数 |
|---|---|---|---|---|
| LA22 | `log22_full.txt` **EXIT=0** | `log22_audit.txt` EXIT=0 | 80 → **76**（−4） | 1938 → 2229（+291） |
| LA23 | `log23_full.txt` **EXIT=0** | `log23_audit.txt` EXIT=0 | 41 → **40**（−1） | 970 → 1043（+73） |

`#print axioms`（全文件语境，五目标）：全部 `[propext, Classical.choice, Quot.sound]`。
陈述冻结核验：两 diff 的 `+/-` 行中**零条**既有 theorem 陈述行（仅 4+1 个 sorry 体、4+1 条 NEEDS 文档串按实更正、新增 private 支撑）。

## 4. M0 核算

- recon 口径：波 3 e2e 账面 **−4**；本车道实闭 **5 件**（LA22 −4、LA23 −1 sorry 本体；LA22 生成器在 e2e 账本中若不计直源则差额 1 件交编排者对账）。
- 红利：`BKOSSGE_p16` isScs 半即刻真化（HEAD 态 sorryAx 探针 + 消费边静态分析双证；残余根 `XWNHLMD_MM_p26`，LA26）。下游 `JEJTVGB_assume_v39` 的 a23 槽同面受益。
- 传递面：三 R 件闭后，LA16/LA1 侧凡以 `is_scs_3T1_p22`/`is_scs_3T5_p22`/`is_scs_3M1_p22` 为唯一 sorry 源的槽位零改动转净（LA16 未重编，见 §5.2）。

## 5. 诚实边界

1. **闭法与 WORKORDER 波 3 ② 的偏差**：`is_scs_3T1/3T5_p22` 非生成器直套（类型不可 unify，见 §0.3），改 LA20 孪生技法直接验证；生成器本体独立真证交付。波 3 工单的闭法描述需按此更正，件面/账面无差。
2. **LA16 未重编**（主仓只读 + 无 lake）：BKOSSGE_p16 红利为静态消费边 + HEAD 探针双证，未实测 kit 落地后 LA16 重编的 axiom 面（LA22 消费边均为具名件，无陈述改动，预期零漂移）。
3. **未动残债**：LA22 其余 76 sorry（含 OCBICBY_p22 :1936、`stab_diag_basic_p22` :1330、azim/sol kit 等）、LA23 其余 40 sorry（stableSy、TAUSTAR 三桥、LFLACKU 等）不在本波面。
4. `simp only` simproc 行为（§2.1 注）与 `↔` 结合面（§2.3 语法坑）为本工具链实测，复刻本 kit 时需留意。

## 6. 预算自报（2×）

- 调用：≈55 / 110。
- 墙钟：≈75 min / 2 h。
- 全文件直译：LA22 ×3（full EXIT=0；audit 尾块首次忘 namespace 限定词失败重跑一次——文件本体两次均过）、LA23 ×2（均 EXIT=0）；截断副本迭代 iter22/iter23 若干次（配额外探针）。

## 7. 文件清单（本目录）

- `kit-la22.diff`（353 行，git 风格头 `a/lean/Kepler/Text/LocalAuto22.lean` ↔ `b/…`）
- `kit-la23.diff`（94 行，同上 LA23）
- `log22_full.txt` / `log23_full.txt`（两 artifact 全文件直译日志）
- `log22_audit.txt` / `log23_audit.txt`（+#print axioms 审计日志）
