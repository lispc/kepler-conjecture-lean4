# DELIVERY — jlxfdmj-w4（fresh 接管 jlxfdmj-w2/w3）

- 日期：2026-11-13
- 主仓：`~/repos/kepler-conjecture-lean4`
- 基线 HEAD：`68808f525fa1a9e64c495d08a0e3fc8c2bdd4ef6`（tracked 零改动；本车道只在 /tmp 与 ~/c17_backup 写）
- 工作区：`/tmp/jlxfdmj-w4/`
- 目标：`lean/Kepler/Text/LocalAuto27.lean:1804` `JLXFDMJ_p27`（LA27，保持 `sorry`）的 k≥4 主引理 `jlxfdmj_ge4`

## 0. 结论

**完成**。段1+段2+段3 已拼接进基线文件，整文件直编 **RC=0、error=0、零新增 sorry**；
主私有引理 `jlxfdmj_ge4` 的 axioms = **`[propext, Classical.choice, Quot.sound]`**（标准三，零 `sorryAx`）。

- patch：**1 文件、+1235 行、0 删除**（`git apply --check` 通过，见 §2.4）。
- `JLXFDMJ_p27` 本体**未改、仍 sorry**（k=3 缺口按 PLAN 判 BLOCKED；SF 提案见 §5）。
- 该 sorry 的 axiom face 与基线逐字一致：`[propext, sorryAx, Classical.choice, Quot.sound]`（§2.3）。

## 1. 交付物（均在 `~/c17_backup/lane_snapshots/jlxfdmj-w4/`）

| 路径 | 内容 |
|---|---|
| `patch.diff` | 相对 HEAD `68808f52`，只含 LA27 新增私有件 + 段头 FILE MAP 注记；sha256 `2e4ec8c3…` |
| `DELIVERY.md` | 本文件 |
| `Evidence.md` | 原始输出（编译日志/`#print axioms`/patch stat） |
| `b/LocalAuto27.baseline.lean` | 起点基线副本（111,630 B, sha256 `d3ceacbe…`） |
| `b/LocalAuto27.delivered.lean` | 交付全文（3,494 行, sha256 `245b4e22…`） |
| `b/LocalAuto27.delivered.olean` | 岛协议产物（sha256 `9b1c0db6…`；正式产物在 `/tmp/jlxfdmj-w4/island/Kepler/Text/LocalAuto27.olean`） |
| `b/Dev1.segment1.lean` / `b/DevAll.segment2.lean` | 上代段1/段2 全绿原件 |
| `b/DevAll3.lean.WIP` / `b/DevAll3.lean.WIP2` | 段3 起点与第一次修复后的 WIP |
| `probes/DevAll3.PASS.lean` | 段3 全绿源（1232 行，sha256 `f7da5a31…`） |
| `probes/arith.lean.PASS` | 5 条模算术引理的独立探针（sha256 `08e46871…`） |
| `probes/LocalAuto27_axcheck.lean` | 交付全文副本 + 末尾 `#print axioms` 探针（§2.2） |
| `probes/SFWiring.lean` | SF 接线验证（§5.3） |
| `logs/` | 全部编译日志 + `leanpath.txt`（完整 LEAN_PATH） |

## 2. 验证（机器证据，原文见 Evidence.md）

### 2.1 段3（DevAll3.lean）——错误清零

- 起点：4 条 error（`:1079` omega、`:1089` unsolved goals、`:1094` omega、`:1097` 结构断裂）+ `#print axioms` 带 `sorryAx`。
- 修复后：**RC=0、error=0**，`#print axioms Kepler.Text.jlxfdmj_ge4` =
  `'_private._stdin.0.Kepler.Text.jlxfdmj_ge4' depends on axioms: [propext, Classical.choice, Quot.sound]`
  （日志 `logs/devall3_v3.log`）。

修复明细：

1. **`:1097` 结构断裂**：`have hdbk` 缩进丢失（顶格）导致定理在 1096 行提前结束；
   恢复 6 空格缩进（重写为多行 `by rw [...]; exact ...`）。
2. **`:1079` 前向弧 `harc` 的 omega 卡点**（i0/r0/df/dr 是 `set` 局部定义，omega 对
   `(i0+l)%k = x` 与 `df = (x+k-i0)%k` 之间的模唯一性无能为力）：
   新增 `jlx_fwd_dist_unique`（`(a+l)%k = b → l%k = (b+k-a)%k`），
   得 `l % k = df`，配 `Nat.mod_le`（`l%k ≤ l`）与 `l ≤ dr < df` 交给 omega 收口。
3. **`:1094` `hdf1` 的 omega 卡点**：改为 `by_contra` + `jlx_fwd_dist_spec`
   （`(i0+df)%k = x`；若 `df = 0` 则 `i0 = x`，与 `hi_ne_x` 矛盾）。
4. **反向弧 `hbound`（`:1098-1128`，结构修复后才暴露）**：原内联 omega 链在
   `db = k - dr`、`m = k - df` 处不可判。重写为显式引理装配：
   `jlx_bwd_of_fwd`（`(a+k-b)%k = k - (b+k-a)%k`，即反向距离 = k−前向距离）、
   `jlx_bwd_dist_spec`（`(a+k-(a+k-b)%k)%k = b`）、
   `jlx_bwd_dist_unique`（`(a+k-m)%k = b → m = (a+k-b)%k`，`1 ≤ m ≤ k`）；
   再由纯线性 `omega` 得 `l+1 = db`，与 `edb`（`(i0+k-db)%k = r0`）撞 `hr_ne_x`。

新增 5 条模算术引理（全部私有、自足、零 Mathlib 新依赖）：
`jlx_fwd_dist_spec` / `jlx_fwd_dist_unique` / `jlx_bwd_dist_spec` /
`jlx_bwd_of_fwd` / `jlx_bwd_dist_unique`（独立探针 `probes/arith.lean.PASS`
全部 `[propext, Quot.sound]`）。

### 2.2 整文件（岛协议，§4 合规）

命令（`-R` 设包根；LEAN_PATH 首个含 `Kepler/` 的 entry = 本车道镜像岛）：

```
cd /tmp/jlxfdmj-w4/src
LEAN_PATH="$(cat /tmp/jlxfdmj-w4/logs/leanpath.txt)" nice -n 19 lean \
  -R /tmp/jlxfdmj-w4/src \
  -o /tmp/jlxfdmj-w4/island/Kepler/Text/LocalAuto27.olean \
  -i /tmp/jlxfdmj-w4/island/Kepler/Text/LocalAuto27.ilean \
  Kepler/Text/LocalAuto27.lean
```

结果：**EXITCODE=0、error=0**（`logs/assemble_v3.log`，12.8 s）。
warning 仅两类且**全部来自基线**：`Set.mem_diff`/`push_neg` deprecated（行号 < 插入点）
与 `declaration uses sorry`（`JLXFDMJ_p27`，行 3039，本体未动）。

### 2.3 交付文件级 `#print axioms`（探针副本，非交付内容）

`probes/LocalAuto27_axcheck.lean` = 交付全文 + 末尾两行 `#print axioms` / `#check`：

```
'_private.LocalAuto27_axcheck.0.Kepler.Text.jlxfdmj_ge4' depends on axioms: [propext, choice, Quot.sound]
```

（`choice` = `Classical.choice`；RC=0、error=0。）

`JLXFDMJ_p27` 基线 vs 交付后（同一探针，分别走主仓 .lake 与镜像岛）：

```
'Kepler.Text.JLXFDMJ_p27' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]   -- 基线
'Kepler.Text.JLXFDMJ_p27' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]   -- 交付后（island）
```

⇒ 既有声明的信任面**逐字未变**；新增面零 `sorryAx`。

### 2.4 patch 面

```
$ git apply --stat /tmp/jlxfdmj-w4/patch.diff
 lean/Kepler/Text/LocalAuto27.lean | 1235 +++++++++++++++++++++++++++++++++++++
 1 file changed, 1235 insertions(+)
$ git apply --check /tmp/jlxfdmj-w4/patch.diff   # rc=0
```

删除面 = **0**（diff 中 `^-` 只匹配 `--- a/lean/...` 文件头）。新增段插在
`JLXFDMJ_p27` 文档注释之前（第 1801/1802 行之间）——该点之后出现的声明一个都未被
新增段引用（脚本核过：最新依赖是 `SCS_M_EQ_1_p27`，:1782）。

## 3. 禁造边自检（新增 1236 行逐行）

- `axiom` 0、`admit` 0、`native_decide` 0、新增 `sorry` 0（文本命中仅段头注释里的
  "unfilled proof" 措辞，无 `sorry` 字面）。
- 删除面 0 ⇒ 没有"删 sorry 假装关闭"。
- 上游假桩检查：本段只消费基线内**已证**件（`TFITSKC_p27`、`MMS_IMP_BBS_p28`、
  `SCS_A_2_p27`、`SCS_M_EQ_1_p27`、`FINITE_SCS_M_p27` 等），无新消费 sorry 通道。

## 4. 与工单的差异 / 勘误（以机器证据为准）

1. **`lake env lean` 无法编译包外源文件**（`input file ... must be contained in root
   directory (.../lean/)`）。§4 岛协议必须用**裸 `lean`** + `-R <srcroot>` + 完整
   `LEAN_PATH`（`logs/leanpath.txt`），不能用 `lake env lean`。已按此执行。
2. **本树无 `le_or_lt` / `lt_or_ge`**（与 §7.1-8 的"无 Mathlib tactic"同类）：
   所有分情形改用 `by_cases`。
3. **HOL 正本路径勘误**：工单/PLAN 写的 `lean/scripts/packing/JLXFDMJ.hl:214-818`
   不存在；实际为 **`lean/scripts/local/JLXFDMJ.hl`**，`JLXFDMJ_concl` 在 **:214-224**，
   其第一条前提即 `3< scs_k_v39 s /\`（与 SF 依据一致）。
4. 段3 原 WIP 的两处 omega 卡点并非"let 绑定不可见"单一原因：`set` 的局部定义
   omega **能** zeta 展开（从 err log 的 `where f := ↑(r0 + s.k - i0) % ↑s.k` 可见），
   真正缺的是**模唯一性/补距离**推理；因此用 5 条模算术引理补，而不是只做 `set → have`。
5. 新增段位置选择：为保证 patch **删除面严格为 0**（避免文件尾无换行伪影撞闸的
   signature-freeze），把整段插在 `JLXFDMJ_p27` 之前，而不是文件尾追加。

## 5. SF 提案草稿（**不要**直接写入 `docs/statement-fix-proposals.md`）

### 5.1 标题（编号由编排者分配）

`JLXFDMJ_p27`（LA27:1804）/ `JLXFDMJ_concl`（LA1:4080）补 `3 < s.k` 前提

### 5.2 依据

- **HOL 正本** `lean/scripts/local/JLXFDMJ.hl:214-224`：`JLXFDMJ_concl` 的第一条前提
  是 `3< scs_k_v39 s /\`。
- 注册表摘要 `appendix.hl:1357` 丢失该前提（与 CQAOQLR 同型的摘要失真；SF-72 已为
  同类失真立过修复先例）。
- Lean LA27/LA1 两形均忠实于**失真的注册表**，都缺 `3 < s.k`；而本文件内
  `TFITSKCv1_p27`（:1131）/ `TFITSKC_p27`（:1405）都带该前提。
- k=3 是实质情形、非空集（`scs3T5` 类系统满足全部其余前提），而 `scsDiag 3 i j`
  恒假 ⇒ TFITSKC 的对角线/四边形分离路线结构性不可用：e 步无 HOL 背书路线。

### 5.3 拟改（LA27 本体；LA1 孪生形与 LocalConcl 转接形另案）

```diff
 theorem JLXFDMJ_p27 :
     main_nonlinear_terminal_v11 →
       ∀ (s : ScsV39) (v : ℕ → V3) (i : ℕ),
+        3 < s.k →
         isScsV39 s → v ∈ MMsV39 s → scsGeneric v → scsBasicV39 s →
```

证明（SF 通过后一行接线，**已于探针 `probes/SFWiring.lean` 按同形副本验证**）：

```lean
  exact jlxfdmj_ge4
```

探针输出（`logs/sfwiring.log`，RC=0）：

```
'_private.SFWiring.0.Kepler.Text.jlxfdmj_ge4' depends on axioms: [propext, choice, Quot.sound]
'_private.SFWiring.0.Kepler.Text.JLXFDMJ_p27_sf_test' depends on axioms: [propext, choice, Quot.sound]
```

⇒ SF 若获批，`JLXFDMJ_p27` 可从"带 `3 < s.k` 的陈述"直接真证到标准三；
**k=3 情形仍需另立件**（HOL 无背书；本车道不猜测）。

## 6. 后续建议（编排者）

1. `git apply --check` 已过；落库时注意 §5 的闸：模块级 build + 岛协议 + **编排者亲跑**
   `#print axioms`（本车道已给可复现命令与完整 LEAN_PATH）。
2. SF 提案走 `docs/statement-fix-proposals.md` 通道（本车道只交草稿，未改该文件）。
3. 若 SF 通过：在 LA27 用 `exact jlxfdmj_ge4` 接线，删除 `JLXFDMJ_p27` 的 sorry，
   并同步 LA1 孪生形 / LocalConcl 转接形的 SF（各自独立闸）。
