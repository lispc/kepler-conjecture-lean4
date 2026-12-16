# DELIVERY — cases-swap-p12-w1（Cases 置换 P1+P2 批产执行）

车道：`cases-swap-p12-w1`（2026-11-20 用户裁 A 批产）。照
`cases-swap-prep-w1/PREP.md` §1/§2 规格执行两案；P0
（`4b5e7958`，CQITNPEA）同款模式。工作区 `/tmp/cases-swap-p12-w1/`
（岛池复制式，0 symlink，PR-36/9 审计通过）。**本车道不做根面 /
K_REACH 级验收**（编排者池完成后补验）。

## 一句话

P1（CFWGKMBZ）605-shard 重放树（205,418 叶）与 P2（C4717061266）
553-shard 重放树（55,668 叶）各置换为 **1 张 729 系数 x-空间 Bernstein
证书 + 纯多项式桥**（16,348 / 16,350 行，−96.13% / −86.64%），两案
6 件全 RC=0 ∧ error 0，文件尾自审计 + 消费者探针 = **恰标准三**
`[propext, Classical.choice, Quot.sound]`；两桥均 **一次过零改动**
（PREP §4 预留的 1 行级微调未动用）。

## 1. 新旧行数对照（wc -l 本车道实测 2026-11-20）

### P1 = CFWGKMBZ

| 件 | 旧 | 新 |
|---|---|---|
| 顶层 `CFWGKMBZ.lean` | 638 | 225（桥） |
| `Shard1..605.lean` | 422,331 行 / 605 文件 | **整删**（patch 内 605 个 deletion） |
| `Base.lean` | 19 | 19（**字节不动**，不在 patch） |
| `CertD.lean`（729 系数，(2,2,2,2,2,2)） | — | 16,104（新增） |
| **合计** | **422,988 行 / 607 模块** | **16,348 行 / 3 模块（−96.13%）** |

### P2 = C4717061266

| 件 | 旧 | 新 |
|---|---|---|
| 顶层 `C4717061266.lean` | 586 | 228（桥） |
| `Shard1..553.lean` | 121,843 行 / 553 文件 | **整删**（patch 内 553 个 deletion） |
| `Base.lean` | 19 | 19（**字节不动**，不在 patch） |
| `CertD.lean`（729 系数，(2,2,2,2,2,2)） | — | 16,103（新增） |
| **合计** | **122,448 行 / 555 模块** | **16,350 行 / 3 模块（−86.64%）** |

与 PREP §1.4/§2.4 全部逐项一致（含删除清单：`git ls-files` 实数
605/553 与 PREP `work/deletions_*.txt` **字节一致**，sort -V diff
零差异）。P1+P2 合计 545,436 → 32,698 行（**−94.0%**）。

## 2. 编译验收（岛协议串行，3 槽信号量 + orch_guard，单槽单 lean）

岛池：45 个 Kepler olean 闭包复制式（SphereKit + CertBool 闭包；
`work/build_pool.py`；find -type l = 0）。编译顺序 = Base → CertD →
桥（两案），全串行。

| 文件 | RC | error | wall | 峰值 RSS | 文件尾自审计 `#print axioms` |
|---|---|---|---|---|---|
| `CFWGKMBZ/Base.lean` | 0 | 0 | 6.8 s | 5.1 GB | （无声明，def-only） |
| `CFWGKMBZ/CertD.lean` | 0 | 0 | 92.3 s | 8.7 GB | peel2 / pos_of_pos_mul / certD_pos = 恰标准三 |
| `CFWGKMBZ.lean`（桥） | 0 | 0 | 6.0 s | 5.3 GB | `evalReal_eq_yOfX` / `dyadic_toReal_pos` / `CFWGKMBZ_pos` = 恰标准三 |
| `C4717061266/Base.lean` | 0 | 0 | 4.4 s | 5.1 GB | （无声明，def-only） |
| `C4717061266/CertD.lean` | 0 | 0 | 77.9 s | 8.3 GB | peel2 / pos_of_pos_mul / certD_pos = 恰标准三 |
| `C4717061266.lean`（桥） | 0 | 0 | 5.1 s | 5.3 GB | `evalReal_eq_deltaY` / `dyadic_toReal_pos` / `C4717061266_pos` = 恰标准三 |

合计 ≈ 192 s（预算 ~180 s，量级一致；峰值 8.7 GB ≪ 24 GB 护栏，
全程 pressure < 2，guard 日志 `[guard] go` 见 `logs/`）。

**诚实账（编译工具偏离）**：派单指定 `/tmp/land-batch-w1/orch_compile.sh`，
但该脚本 `cd $REPO` 无 `-R`，对 /tmp 绝对路径源报
`input file must be contained in root directory`（实测，Base 小件试错
RC=1，未烧大件）。改用 P0 车道同款 `work/lane_olen.sh`（`-R 岛根` +
岛内相对路径；**同一套** 3 槽信号量 `/tmp/lean_slot{1,2,3}.d` +
`orch_guard` GUARD_LEAN_MAX=3/24GB/pressure<2，与恢复链共享槽）。
模块名经 -R 岛根派生正确——消费者探针（§5）import 新 olen 全通过即为证。

**诚实账（桥零改动）**：PREP stage/ 两桥模板**逐字节**编译一次过，
未动用 PREP §4 预留的 1 行级微调；patch 内容 = 编译内容（§4 字节比对）。

## 3. 出口清单逐名核验（PR-18，rg 全仓 2026-11-20 本车道实测）

### P1 = CFWGKMBZ：外部消费者全集 = 仅 `lean/Kepler/Assembly.lean`

| 名字 | 消费点 | 处置 | 状态 |
|---|---|---|---|
| `CFWGKMBZExpr` / `CFWGKMBZBox` | Assembly:1506 hmem、:1551 heq（类型面）；Base def | Base 字节不动 | ✅ 零改动 |
| `CFWGKMBZ_pos` | Assembly:1556（`nliRestFWGKMBZ : bank_FWGKMBZ` :1499 的具名前提槽；PA21:610 def `bank_FWGKMBZ`、PA25 三处消费经 Assembly 槽转接） | 同名同签名重证 | ✅ 陈述行 byte-equal（docstring + binder + 结论行三分节，仅 `:=` 后证明体不同——旧件 :631-633 vs 新桥 ：72-74） |
| `CFWGKMBZTree` / `_covers` / `_sub` / `Shard1..605` | rg 全仓零外部消费（排除本树；2026-11-20 复核） | **删除** | ✅ 与旧顶模块同笔删除 |

### P2 = C4717061266：外部代码消费者全集 = 仅 `lean/Kepler/T11Glue.lean`

| 名字 | 消费点 | 处置 | 状态 |
|---|---|---|---|
| `C4717061266Expr` / `C4717061266Box` | T11Glue:762-767 私有 eval 恒等式、:773 hmem；Base def | Base 字节不动 | ✅ 零改动 |
| `C4717061266_pos` | T11Glue:788（`glue_C4717061266 : Kepler.Text.mainEstimate_4717061266` :769 的具名前提槽；:813 在树探针） | 同名同签名重证 | ✅ 陈述行 byte-equal（旧件 :579-581 vs 新桥 :76-78） |
| `C4717061266Tree` / `_covers` / `_sub` / `Shard1..553` | rg 全仓零外部消费 | **删除** | ✅ 同笔删除 |
| （注释提及） | Assembly:381/1925、Text/LocalAuto1:2150 | 非代码依赖 | ✅ 不动（零命中代码行） |

`CFWGKMBZ`/`C4717061266` 名字 rg 全仓（排除本树）代码命中恰为上述
两文件；其余命中全在 docs/*.md / *.tsv（历史文档，非代码面）。
Base.lean 与 PREP stage 副本字节一致（diff 零差异）；**本家族不在
根 proof-term 依赖里由 PREP 轨 1 已核**（P2；P1 经 Assembly 槽，
根面记账归编排者）。

## 4. 删除面与 patch 形态

- 删除清单：`deletions_CFWGKMBZ.txt`（605 条）、
  `deletions_C4717061266.txt`（553 条）——与 `git ls-files` 实数
  **字节一致**（sort -V diff 零差异），快照内已附副本。
- **patch 形态（对 P0 的唯一增强，照派单「以删除呈现」）**：删除以
  **标准 git 全内容 deletion** 进入 patch（每 shard 一节
  `deleted file mode` + 全行 `-`）。曾试 `--irreversible-delete`
  紧凑形态（1.8 MB），`git apply --check` 拒收（`removal patch
  leaves file contents`，实测）——全内容形态是自包含 patch 的唯一
  可 apply 形态。P1 patch 160 MB / 607 节；P2 patch 37 MB / 555 节。
- 预期落库后 `git status`（每笔）：**D × 605（或 553）+ M × 1（顶层）
  + A × 1（CertD）**，Base 不出现。模拟仓实测逐项一致
  （`patchbuild/sim`，见 §5）。
- patch 头双侧 `a/lean/... b/lean/...`（PR-26）：两 patch 607/555 节
  头全部合规、**零 rename 头**（`--no-renames` 生成 + grep 复核）。

## 5. patch 审计与 apply 实证

1. **生成**：`git archive HEAD <两案路径>` 抽取 pristine 基树
   （1162 文件 = 605+553 shard + 2 Base + 2 顶层，主仓零改动、
   零 worktree 元数据），scratch 仓 base commit → `git rm` 删除清单
   → cp 新件 → `git add` → `git diff --cached --no-renames`。
2. **`git apply --check` PASS**（两 patch 各自在第二个 pristine
   抽取仓实测）。
3. **全量 apply PASS + 字节比对**：pristine 仓真 apply 后，
   `diff` patch 产物 vs 本车道**已编译**的 stage 件 =
   **逐字节一致**（CertD 与桥，两案四件）；apply 后 case 目录恰余
   Base + CertD 两文件。
4. **零 native 触碰**：两 patch 中 `native_decide` 恰 1 命中——新桥
   docstring 英文句「No sorry, no native_decide, no new axioms」
   （`+` 行注释，非代码）；**删除行 0 命中** ⇒ 本家族旧面零
   native_decide（585 信任基座零触碰，与 PREP 轨 2 一致）。
   `sorry` 同口径：`+` 行恰 1 命中（同一句注释），删除行 0——
   旧面零 sorry，新面编译自审计零 `sorryAx`。
5. 编译件即 patch 件：patch 中的 CertD/桥与岛池 RC=0 编译源同一文件
   （cp 而来），不存在「编译一套、patch 一套」的漂移。

## 6. 编排者落库与验收建议（两笔分开，AGENTS §4 三件套口径）

1. **P1 一笔**：`git apply patch_P1_CFWGKMBZ.diff`（或先
   `git apply --check`；无需 `git rm`——删除已内含）→ 模块级
   `lake build Kepler.Interval.Cases.CFWGKMBZ`（shard 已删，
   闭包 = Base+CertD+桥 3 模块，无 12 路扇出风险；CertD 峰值
   8.7 GB 单占）→ commit（605 D + 1 M + 1 A）。
2. **P2 一笔**：同法 `patch_P2_C4717061266.diff` → 模块级
   `lake build Kepler.Interval.Cases.C4717061266` → commit
   （553 D + 1 M + 1 A）。两笔顺序任意（树不相交）。
3. **编排者亲跑 `#print axioms`**（不许转述）：
   - `Kepler.Interval.Cases.CFWGKMBZ_pos` → 预期恰
     `[propext, Classical.choice, Quot.sound]`；
   - `Kepler.nliRestFWGKMBZ`（Assembly:1499 槽链）→ 预期恰标准三；
   - `Kepler.Interval.Cases.C4717061266_pos` 与
     `Terminal11W1.glue_C4717061266`（T11Glue:813 在树探针）→
     预期恰标准三。
   - 根面 `Final.lean:22` 585+标准三逐条不变（本 diff 不可能触碰
     585 面，§5-4；根面/K_REACH 记账为编排者池后补验，非本车道面）。
4. **`.lake` 回灌**：两案旧 shard olean 已被池恢复清空（本车道实测
   11-20：`Cases/CFWGKMBZ/`、`Cases/C4717061266/` 目录空、旧顶层
   olean 不存在——无孤儿可清）；新 6 件 olean（Base×2 / CertD×2 /
   顶层×2）在快照 `stage/Kepler/Interval/Cases/` 下可直cp 回灌
   （与 RC=0 编译件同字节），或落库后重编。Assembly/T11Glue olean
   旧件按名字引用旧模块仍可加载（旧面亦标准三），但建议随池恢复
   重编以对齐新源。
5. 岛协议独立复核（可选）：本车道 `logs/` 7 份编译日志
   （CertD×2 / 桥×2 / P2 Base / 探针×2）+ P1 Base console 运行记录
   （§2 表内数值）。

## 7. 数学摘要（系数与推导出处 = PREP，本车道只做执行）

- P1：`deltaX > 0` 于 x-盒 [2576980377²/2⁶⁰, 711568707²/2⁵⁶] ×
  [4, 759250125²/2⁵⁶]⁵，729 系数全正，EXACT min =
  10234856878274327997044398258505164743857718774984375 /
  187072209578355573530071658587684226515959365500928 ≈
  **+54.7107285542** @ 角点 (H,L,L,H,L,L) = 全盒真 min（64 角精确
  枚举同一 Fraction；float64 侦察 +54.71 逐位复现）。
- P2：`deltaX > 0`（≡deltaY 于平方长度，T11Glue:762 恒等式）于
  x-盒 [4, 2705829397²/2⁶⁰]⁶，729 系数全正，EXACT min = **128 恰**
  @ 全 lo 角点（闭式 deltaX(4,…,4) = 128）。
- 精确推导 + 三重交叉验证（364 节点恒等式 / 独立张量 / 随机点合成）
  出处：`cases-swap-prep-w1`（`logs_p1p2.txt` + `work/tasks_p1p2.py`
  Fraction 管线，PREP §1.2/§2.2）；本车道 Evidence §2 只引用不重抄。
- 语义锚：P1 桥 `evalReal_eq_yOfX` 证式逐字取自在树已证
  Assembly:1550-1555 heq；P2 桥 `evalReal_eq_deltaY` 逐字取自
  T11Glue:762-767（本车道逐行核对原文一致）。

## 8. 消费者零感知探针（本车道新增，P0 先例之外加强）

对每案在岛内编了一个 **consumer-shape probe**（`stage/Kepler/
ProbeP{1,2}Consumer.lean`）：import 新顶层 olen，**逐字复刻**真实
消费者的完整使用脚本（P1 = Assembly:1550-1559 的 heq + `CFWGKMBZ_pos
![hminus,y1..y6] hmem` + rw；P2 = T11Glue:762-767 私有恒等式 +
:788 `C4717061266_pos ![y1..y6] hmem` + rw）。两探针 RC=0 且
`consumer_shape` = 恰标准三 ⇒ 消费者脚本对新证明体**零改可过**，
同名同签名同应用形状实证（超出 P0 的「陈述 byte-equal」纸面论证）。

## 9. 车道工具与复现

- `work/build_pool.py`（岛池 45 olean 闭包复制 + 源 staging +
  symlink 审计）、`work/lane_olen.sh`（3 槽信号量岛编译，P0 同款）、
  `work/closure_check.py`（闭包可用性预检）。
- 复现：`python3 work/build_pool.py`；逐件
  `bash work/lane_olen.sh Kepler/Interval/Cases/CFWGKMBZ/CertD.lean
  …/CertD.olean`（Base/CertD/桥/probe 同法，顺序 §2）。
- 预算执行：发射 0 min（PREP 已发射）+ 岛池 ~1 min + 编译 ~4 min +
  patch/审计 ~10 min —— 两案合计约 20 min 车道时，远小于 2 h 预算。
