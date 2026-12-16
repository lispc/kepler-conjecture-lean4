# W11-rev 交付：W12(b2b-ii-b3c 前) — `FF'rev` 侧轨道闭合（`p12j_face_rev`）

- 基线 HEAD **`9237e57e`**（W12M 落库后，2026-11-09）。
- 新文件 `lean/Kepler/Text/LocalAuto7W12N.lean`（**149 行**，import `Kepler.Text.LocalAuto7W12M`）。
- W12E–M、LA7 及主仓所有 tracked 文件**零改动**（`git status --short` 空；`git diff --stat HEAD` 空）。

## 1. 件数 / 行数

7 件 = **5 公开 + 2 私**。单件最大 `p12n_pre_orbit_any` 29 行。

| # | 件 | 可见性 | 行号 | 陈述 |
|---|----|--------|------|------|
| 1 | `p12n_R_iter_mem` | private | 22–32 | `∀ n, (p12b_R FF v)^[n] w0 ∈ p12b_V V v` |
| 2 | `p12n_pre_iter_mem` | private | 34–44 | `w ∈ V' → (p12e_pre hcl hedge hv)^[n] w ∈ V'` |
| 3 | `p12m_pre_rho_iter` | public | 46–60 | `(pre)^[n] ((p12b_R FF v)^[n] w) = w`（`w ∈ V'`） |
| 4 | `p12n_pre_orbit_any` | public（**新增，见 §5**） | 62–90 | `∀ z ∈ V', ∀ w ∈ V', ∃ n, (pre)^[n] z = w` |
| 5 | `p12m_pre_orbit` | public | 92–98 | `∀ w ∈ V', ∃ n, (pre)^[n] w0 = w`（`hcard3` 前提） |
| 6 | `p12m_ff_rev_iter` | public | 100–119 | `ff^[n] (r w, w) = (r ((pre)^[n] w), (pre)^[n] w)`（`w ∈ V'`） |
| 7 | `p12j_face_rev` | public | 121–139 | `∀ x ∈ p12f_FFrev V FF v, orbitF_p3 ff x = p12f_FFrev V FF v`（`hcard3` 前提） |

§68 四件全部落地：第 3/5/6/7 件即 §68 的 `p12m_pre_rho_iter` / `p12m_pre_orbit` /
`p12m_ff_rev_iter` / `p12j_face_rev`。

## 2. 验收（唯一语言 `#print axioms`）

### 2.1 岛编译（单文件，RC=0，3.71 s，0 error / 0 warning）

```
'Kepler.Text.p12m_pre_rho_iter' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p12n_pre_orbit_any' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p12m_pre_orbit' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p12m_ff_rev_iter' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p12j_face_rev' depends on axioms: [propext, choice, Quot.sound]
```

（`logs/compile_w12n3.log`；`/usr/bin/time -l` 同次记录：3.71 s、峰值 RSS 5.75 GB、0 swaps。）

### 2.2 独立 olean 审计（symlink farm 新环境，RC=0）

`LEAN_PATH=/tmp/w11-rev/farm`（全树 farm + 覆盖本车道新 olean），探针 `audit_w12n.lean`
只 import 模块：**5/5 标准三，零 `sorryAx`**

```
'Kepler.Text.p12m_pre_rho_iter' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.p12n_pre_orbit_any' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.p12m_pre_orbit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.p12m_ff_rev_iter' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.p12j_face_rev' depends on axioms: [propext, Classical.choice, Quot.sound]
```

（`logs/audit_w12n.log`。）

## 3. 自查

- **禁词**：`sorry` = 0、`admit` = 0、`native_decide` = 0；`axiom` 的 6 处命中
  **全部是 `#print axioms` 探针行（5）与探针节标题（1）**，无 `axiom` 声明。
- **comment-depth**：token 扫描 max depth **1**、final **0**、无负深度；
  `-/` 共 9 处，全部是 9 个注释块的闭合符（无正文内提前闭合）。
- **起编并发**：三次编译前 `ps aux | grep 'bin/lean'` 均为 **0**；主仓零写入。
- **规模**：149 行 < 450；无 `lake build` / `auto_gate.sh` / 地图仪器调用。

## 4. patch

- `patch_w12n.diff`：new file，**+149 / −0**（零删除），路径带 `lean/` 前缀。
- 主仓 `git apply --check -v` **PASS（RC=0）**；`git apply --stat` = `1 file changed, 149 insertions(+)`。
- sha256：源文件 `23b4f686e315403103ef700b356078e37e181b16166d166a1b6cbc34864b4e67`
  （快照副本 / 编译源 / patchroot 三处一致）；patch `0330d82be2677125c89553668ca648d86cd9368e4b313991b70e32756652732b`。
- 逐字节复现：patch 由快照源文件经 `git diff --no-index /dev/null` 生成，三份文件哈希相同。

## 5. 与 §68 预写的偏差（DIFFERS，全部为"更强 / 共享件"）

1. **`p12j_face_rev` 去掉 `w0`/`hw0` 参数**。§68 只给了目标式（未指定基点）；`p12i_face_eq`
   的签名带 `w0`，但本件双向证明都不需要它：⊆ 对任意 `x = (r w, w)` 由 `p12m_ff_rev_iter`
   直接成立，⊇ 由任意基点覆盖件 `p12n_pre_orbit_any`（取 `z := w`）成立。
   ⇒ 比"带 `w0` 的对称签名"**少一个前提（更强）**；b3c 调用方无需提供 `w0`。
   若编排者要求与 `p12i_face_eq` 签名严格对称，加回一个未用参数即可（一行），但那会引入
   unused-variable 警告或需 `_hw0` 命名。
2. **新增公开件 `p12n_pre_orbit_any`（29 行）**：`p12m_pre_orbit` 的任意基点推广。
   证明骨架与 §68 第 2 步一字不差（`p12d_orbit_splice_V` 的基点本来就任意），只把 `w0` 换成 `z`；
   `p12m_pre_orbit` 因此退化为 1 行特例。加它是因为 `p12j_face_rev` 的 ⊇ 方向需要对
   **任意** reverse dart 的基点做覆盖，`w0` 版不够用。若不允许额外公开名，可把它改为
   private（`p12m_pre_orbit` 仍可一行转出），但 b3c 侧大概率还要用同一形状。
3. **新增私件 2 件** `p12n_R_iter_mem`（12 行）/ `p12n_pre_iter_mem`（12 行）：
   W12G 的 `p12g_R_iter_mem`（及 W12E 的 `p12e_R_iter_mem`）都是 `private`，**不可跨模块复用**；
   而"`pre` 迭代保 V'"树内没有现成件（W12E 只有单步 `p12e_pre_spec`）——故两件均为本地副本/新证。
4. **规模 149 行 vs §68 估 70–90**。差额 = 2 个私件副本（24 行）+ 任意基点推广（29 行）+
   探针段（8 行）+ 文件头/分节注释。数学内容未超预估（四件证明本体 ~90 行）。
5. **`p12m_pre_orbit` 与 `p12j_face_rev` 均带 `hcard3 : 3 ≤ (p12b_V V v).ncard`**（经
   `p12m_r_iter_mod`）。§68 未明说，但 `p12m_r_iter_mod` 已是该前提，属既有口径。

## 6. 落库建议

```bash
cd ~/repos/kepler-conjecture-lean4
git apply --check ~/c17_backup/lane_snapshots/w11-rev/patch_w12n.diff   # RC=0
git apply        ~/c17_backup/lane_snapshots/w11-rev/patch_w12n.diff
cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto7W12N.lean p12j_face_rev
```

建议 commit message：
`LocalAuto7W12N 落库: b3c 前置 FF′rev 侧轨道闭合 149 行 (p12j_face_rev 四件 + 任意基点覆盖; 5/5 标准三; RC=0 0 error/warning)`

## 7. 交班（b3c 可用接口）

- `p12j_face_rev hcl hedge hv hcard3 : ∀ x ∈ p12f_FFrev V FF v, orbitF_p3 ff x = p12f_FFrev V FF v`
  —— FF′rev 侧 `cyclic_on` 的 orbit 形，直接消费；无需 `w0`。
- `p12m_pre_orbit` / `p12n_pre_orbit_any`：`pre`-轨道覆盖（`w0` 基点 / 任意基点）。
- `p12m_ff_rev_iter`：`ff` 在 reverse dart 上的迭代公式（收 `node '' FF' = FF'rev` 时也用得上，
  与 `p12e_nn_fwd`/`p12e_nn_back` 单步互补）。

---

# 续：W12(b2b-ii-b3c) — face `hasOrders k` 与 `darts = S ∪ node''S`（新文件 163 行）—— 2026-11-09

- 基线 HEAD **`3a6b46b6`**（W12N 已落库于 **`05dceacf`**；`git show 05dceacf:lean/Kepler/Text/LocalAuto7W12N.lean`
  的 sha256 = `23b4f686…`，与上一批交付源一致 ⇒ 本批编译所用 W12N olean 与落库源同源）。
- 新文件 `lean/Kepler/Text/LocalAuto7W12O.lean`（**163 行**，import `Kepler.Text.LocalAuto7W12N`）。
- W12E–N、LA7、主仓 tracked 零改动（`git status --short` 空；`git diff --stat HEAD` 空）。

## O1. 件数 / 行数

6 件 = **5 公开 + 1 私**。单件最大 `p12o_ff_hasOrders`（38 行）。

| # | 件 | 可见性 | 行号 | 陈述 |
|---|----|--------|------|------|
| 1 | `p12o_period_on_orbit` | private | 20–28 | `f^[k] x0 = x0 → ∀ d ∈ orbitF_p3 f x0, f^[k] d = d`（周期沿轨道传播） |
| 2 | `p12o_nn_image_FF` | public | 30–47 | `nnOfHyp_p3 0 V' E' '' p12b_FF V FF v = p12f_FFrev V FF v` |
| 3 | `p12o_nn_image_FFrev` | public | 49–66 | `nnOfHyp_p3 0 V' E' '' p12f_FFrev V FF v = p12b_FF V FF v` |
| 4 | `p12o_ff_hasOrders` | public | 68–105 | `hasOrders_p3 (ffOfHyp_p3 0 V' E') V'.ncard` |
| 5 | `p12o_face_hasOrders` | public（**新增包装**，见 §O5） | 107–118 | `H.faceMap = ffOfHyp → hasOrders_p3 (H.faceMap : α→α) V'.ncard` |
| 6 | `p12o_darts_cover` | public | 120–153 | `∀ x ∈ H.darts, (↑H.darts : Set (V3×V3)) = H.face x ∪ (H.nodeMap : α→α) '' H.face x` |

`p12o_darts_cover` 的陈述与 `dih2k_p3` 第二合取**逐字同形**（含 `(↑H.darts : Set …)` 与
`(H.nodeMap : α → α) '' …`）；`p12o_face_hasOrders` 与 `p12l_edge_hasOrders`/`p12l_node_hasOrders`
同形（收 H + 映射等式）。

## O2. 验收（唯一语言 `#print axioms`）

### O2.1 岛编译（单文件，RC=0，3.18 s，0 error / 0 warning）

```
'Kepler.Text.p12o_nn_image_FF' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p12o_nn_image_FFrev' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p12o_ff_hasOrders' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p12o_face_hasOrders' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p12o_darts_cover' depends on axioms: [propext, choice, Quot.sound]
```

（`logs/compile_w12o6.log`；`/usr/bin/time -l` 同次：3.18 s、峰值 RSS 5.74 GB、**0 swaps**。）

### O2.2 独立 olean 审计（symlink farm 新环境，RC=0）

`LEAN_PATH=/tmp/w11-rev/farm`（主仓 .lake 全树 + 覆盖本车道 W12N/W12O olean），探针只 import
模块：**5/5 标准三，零 `sorryAx`**

```
'Kepler.Text.p12o_nn_image_FF' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.p12o_nn_image_FFrev' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.p12o_ff_hasOrders' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.p12o_face_hasOrders' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.p12o_darts_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
```

（`logs/audit_w12o.log`。）

## O3. 自查

- **禁词**：`sorry` = 0、`admit` = 0、`native_decide` = 0；`axiom` 的 6 处命中全部是
  `#print axioms` 探针行（5）+ 探针节标题（1），无声明。
- **comment-depth**：max **1** / final **0** / 无负深度；无正文内提前闭合。
- **起编并发**：全部 6 次编译前 `ps aux | grep 'bin/lean'` = **0**；主仓零写入。
- **规模**：163 行 < 450；无 `lake build` / `auto_gate.sh` / 地图仪器。

## O4. patch

- `patch_w12o.diff`：new file，**+163 / −0**（零删除），路径带 `lean/` 前缀。
- 主仓 `git apply --check -v` **PASS（RC=0）**；`--stat` = `1 file changed, 163 insertions(+)`。
- sha256：源文件 `5d2e7bf3b0eedc877bc365fbe2992885055394a12e75bc3ea1f945dfad89a2a0`
  （快照/编译源/patchroot 三处一致）；patch `951219a611d6f1df7a3717f3e6a10adbd154d129cf3fd1cafa33b1967d846b3c`。

## O5. 与工单的偏差（DIFFERS）

1. **新增公开包装件 `p12o_face_hasOrders`（12 行）**：工单只要求"face `hasOrders k`"；实测
   `dih2k_p3` 第三合取形如 `hasOrders_p3 (H.faceMap : α→α) k`，而 `p12l_edge/node` 两件都是
   "收 H + 映射等式"形。故拆为 `p12o_ff_hasOrders`（函数形，`p11w2_ff_hasOrders` 同形）+ 一层
   `rw [hfaceM]` 包装。两者都带探针；若不想要包装件，c 侧内联 `rw [hfaceM]` 即可，语义不变。
2. **`p12o_ff_hasOrders` 的路线微调**：第二合取（`ff^[k] = id`）分三支——
   `FF'` 支用 `p12d_FF_orbit`（`FF' = orbit x0` 的**起点形**）+ 私件 `p12o_period_on_orbit`；
   `FF'rev` 支用 `p12j_face_rev`（落库 Orbit 形）+ 同一私件（基点 `(r w0, w0)`，
   `ff^[k] y0 = y0` 由 `p12m_ff_rev_iter` + `pre^[k] w0 = w0` 给出）；
   darts 外支用 `if_neg` + `Function.iterate_fixed`。
   工单写"正向 `p12h_ff_period` + `p12i_face_eq`"——`p12h_ff_period` 已用（无小周期 + `ff^[k] x0 = x0`）；
   `p12i_face_eq` 给的是 `x ∈ FF' ⇒ orbit x = FF'`（成员→轨道），而本证明需要
   `d ∈ FF' ⇒ d ∈ orbit x0`（轨道→成员），**恰是 `p12d_FF_orbit` 的形状**，故未直接消费
   `p12i_face_eq`（等价信息，少一次反向周期绕行）。
3. **`p12o_darts_cover` 用现成公开桥 `p12d_face_eq_orbit`**（`H.face = orbitF ff`），
   不自造 orbitMap 桥（`p11w2` 的桥在 LocalAuto7 是 private）。其余与工单路线一致
   （`p12f_darts_eq` + `p12i_face_eq`/`p12j_face_rev` + 两条 node 像等式，最后一步 `Set.union_comm`）。
4. **规模 163 行 vs 工单估 90–110**：差额 = 包装件 12 行 + `p12o_period_on_orbit` 9 行 +
   探针/注释约 20 行 + 长签名换行。
5. **`k = V'.ncard` 口径**：两件 hasOrders 都用 `V'.ncard`（工单口径）。c 的 `dih2k H FF.ncard`
   第三合取需要 `(p12b_FF V FF v).ncard`——用 `p12f_FF_card` 一行改写即可（两个方向都现成）。

## O6. 落库建议

```bash
cd ~/repos/kepler-conjecture-lean4
git apply --check ~/c17_backup/lane_snapshots/w11-rev/patch_w12o.diff   # RC=0
git apply        ~/c17_backup/lane_snapshots/w11-rev/patch_w12o.diff
cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto7W12O.lean p12o_darts_cover
```

建议 commit message：
`LocalAuto7W12O 落库: b3c 163 行 6 件 (face hasOrders k + darts=face∪node''face + nn 像两向; 5/5 标准三; RC=0 0 error/warning)`

## O7. 交班（c 组装可用接口）

- 第一合取：`p12f_darts_card`（已有）。
- 第二合取：`p12o_darts_cover hcl hedge hv hw0 hcard3 hdarts hfaceM hnodeM`（逐字同形）。
- 第三合取：`p12o_face_hasOrders hcl hedge hv hw0 hcard3 hfaceM`（k = V'.ncard；
  `p12b_FF V FF v).ncard` 用 `p12f_FF_card` 换）。
- 第四/五合取：`p12l_edge_hasOrders` / `p12l_node_hasOrders`（已有，同形）。
- 余下 c = `dih2k_p3` 五合取拼装 + `localFan_p3` 存在性 + `LocalFan.of_localFan_p3`。

---

# 续：W12(b2b-ii-c) — straight 支封顶组装（新文件 74 行）—— 2026-11-09

- 基线 HEAD **`59ee9944`**（W12O 已落库；W12E–O、LA7、AzimBridge **零改动**）。
- 新文件 `lean/Kepler/Text/LocalAuto7W12P.lean`（**74 行**，import `Kepler.Text.LocalAuto7W12O`）。
- 主仓 tracked 零改动（`git status --short` 空）。

## P1. 件数 / 行数

**3 件，全公开，零私有 helper**（纯组装，无新数学）：

| # | 件 | 行号 | 陈述 |
|---|----|------|------|
| 1 | `p12p_dih2k_p3` | 20–40 | `dih2k_p3 H (p12b_FF V FF v).ncard`（收 H + 四条映射等式 `hdarts`/`hedgeM`/`hnodeM`/`hfaceM`） |
| 2 | `p12p_localFan_p3` | 42–54 | `localFan_p3 (p12b_V V v) (p12b_E V FF v) (p12b_FF V FF v)` |
| 3 | `p12p_LocalFan` | 56–66 | `LocalFan (p12b_V V v) (p12b_E V FF v) (p12b_FF V FF v)` |

**七合取/五合取全部对上，无一缺**（工单预留的"报哪条缺"分支未触发）。

## P2. 验收（唯一语言 `#print axioms`）

### P2.1 岛编译（单文件，RC=0，3.15 s，0 error / 0 warning）

```
'Kepler.Text.p12p_dih2k_p3' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p12p_localFan_p3' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p12p_LocalFan' depends on axioms: [propext, choice, Quot.sound]
```

（`logs/compile_w12p2.log`；`/usr/bin/time -l`：3.15 s、峰值 RSS 5.73 GB、**0 swaps**。）

### P2.2 独立 olean 审计（symlink farm 新环境，RC=0）：3/3 标准三

```
'Kepler.Text.p12p_dih2k_p3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.p12p_localFan_p3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.p12p_LocalFan' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### P2.3 上游 11 件 axioms 复核（本批消费前先验，全标准三）

`LocalFan.of_localFan_p3` / `localFanLA3TwoNbr_p35` / `exists_hypHyp_of_fan` / `p12c_FAN` /
`p12d_face_orbit` / `p12f_darts_card` / `p12f_FF_card` / `p12l_edge_hasOrders` /
`p12l_node_hasOrders` / `p12o_darts_cover` / `p12o_face_hasOrders` **11/11** =
`[propext, Classical.choice, Quot.sound]`（`logs/probe_upstream.log`，RC=0）。

## P3. 自查

- 禁词：`sorry`/`admit`/`native_decide` = 0；`axiom` 4 处 = 3 探针 + 1 节标题。
- comment-depth：max 1 / final 0 / 无负深度。74 行 < 450。
- 起编前 `ps aux | grep 'bin/lean'` 均 0；无 `lake build` / `auto_gate.sh` / 地图仪器。

## P4. patch

- `patch_w12p.diff`：new file，**+74 / −0**，`lean/` 前缀；主仓 `git apply --check -v` **PASS（RC=0）**。
- sha256：源 `beabeecb615f284294b4d82771aa1e41b74228b28de920622dd0ecc116690ad4`（三处一致）；
  patch `de6ab5315b58437824329b3840c95b5d297616ca1ece768994f79d9c84a17015`。

## P5. 接口对照表

### P5.1 `dih2k_p3 H k`（`k := (p12b_FF V FF v).ncard`）

| 合取 | 陈述 | 由谁给 |
|---|---|---|
| 1 | `H.darts.card = 2*k` | `p12f_darts_card` |
| 2 | `∀ x ∈ H.darts, (↑H.darts) = H.face x ∪ node '' H.face x` | `p12o_darts_cover` |
| 3 | `hasOrders_p3 H.faceMap k` | `p12o_face_hasOrders` + `p12f_FF_card`（`V'.ncard → FF'.ncard`） |
| 4 | `hasOrders_p3 H.edgeMap 2` | `p12l_edge_hasOrders`（收 `hedgeM`） |
| 5 | `hasOrders_p3 H.nodeMap 2` | `p12l_node_hasOrders`（收 `hnodeM` + `hcard3`） |

### P5.2 `localFan_p3 V' E' FF'`（八项）

| 项 | 陈述 | 由谁给 |
|---|---|---|
| 0 | 见证 `H` | `exists_hypHyp_of_fan`（`p12c_FAN` 供 `FAN`） |
| 1 | `↑H.darts = dartsOfHyp_p3 E' V'` | 同上（第一分量） |
| 2 | `H.edgeMap = eeOfHyp_p3 0 V' E'` | 同上 |
| 3 | `H.nodeMap = nnOfHyp_p3 0 V' E'` | 同上 |
| 4 | `H.faceMap = ffOfHyp_p3 0 V' E'` | 同上 |
| 5 | `FAN 0 V' E'` | `p12c_FAN` |
| 6 | `∃ x ∈ H.darts, FF' = H.face x` | `p12d_face_orbit` |
| 7 | `dih2k_p3 H FF'.ncard` | `p12p_dih2k_p3` |

### P5.3 `LocalFan V E FF`（LA1 的五部）

| 部 | 陈述 | 由谁给 |
|---|---|---|
| 0 | `∃ hfan : FAN 0 V E` | `LocalFan.of_localFan_p3`（内部取 `localFan_p3` 见证的 FAN） |
| 1 | `∃ x ∈ (hypermapOfFan …).darts` | 同上 |
| 2 | `FF = orbitMap faceMap x` | 同上（`hFF` 转写） |
| 3 | `Dih2k (hypermapOfFan …) FF.ncard` | 同上（`dih2k_p3 → Dih2k` 逐合取搬运） |
| 4 | `∀ u ∈ V, (ee u E).ncard = 2` | 同上（`localFanLA3TwoNbr_p35` 吃 `localFan_p3` 本体） |
| 前提 | `hno : dartsOfHyp_p3 E' V' = dart1OfFan V' E'` | 本件：`p12f_darts_eq` + `← p12f_ordPairs_eq` + `rfl`（`dart1OfFan` 与 `ordPairs_p3` 同体） |

## P6. 与工单的偏差（DIFFERS）

1. **`LocalFan.of_localFan_p3` 树内已存在**（`Kepler/Text/AzimBridge.lean:1028`，证明完整、标准三），
   ⇒ 工单第 3 项"或按树内真实接口名"命中：真实名就是 `LocalFan.of_localFan_p3`，本批只交
   **调用件** `p12p_LocalFan` + `hno` 组装，不新造构造。
2. **`p12p_dih2k_p3` 多收一个 `hedgeM`**（`H.edgeMap = eeOfHyp`）：第四合取 `p12l_edge_hasOrders`
   需要；顺序与 `exists_hypHyp_of_fan` 的输出同序（`hdarts, hedgeM, hnodeM, hfaceM`）。
3. **`hno` 路线**：走 `p12f_darts_eq` + `← p12f_ordPairs_eq`（与 polar 支已落库的
   `p11w2_polar_LocalFan` **同款**），不用 `p12f_selfPairs_empty` 直算 ∪∅。
4. **规模 74 行 vs 估 80–120**：全部为组装（无新数学、无私有 helper），比下限还少；
   上游 11 件 axioms 已逐一复核（P2.3），非"未量"。
5. 前提口径：三件继承 `p12c_FAN` 的全套前提（`hcl`/`hedge`/`hg`/`hv`/`hpi`/`hcard`）
   + `hw0 : w0 ∈ V'` + `hcard3 : 3 ≤ V'.ncard`；`hcard3` 是递归扇的真前提（非可导），照旧保留。

## P7. straight 支封顶后与 `WSEWPCH_final` 的接线

**本批已交（straight 支 local-fan 层全闭）**：

- `LocalFan V' E' FF'`（`p12p_LocalFan`）——`WSEWPCH` straight 支递归调用所需的 local-fan 前提；
- `localFan_p3 V' E' FF'`（`p12p_localFan_p3`）——p3 层同内容（供 `_p3` 消费者）；
- `dih2k_p3 H FF'.ncard`（`p12p_dih2k_p3`）——五合取独立可验（H 任意，便于换 H 复用）；
- `FAN 0 V' E'`（`p12c_FAN`，已落）。

**straight 支仍缺（实测 grep 零命中，2026-11-09）**——三项，均不在本批范围：

1. `ConvexLocalFan V' E' FF'` 的 **convex 半**：`∀ x ∈ FF', azimInFan x E' ≤ π ∧ V' ⊆ wedgeInFanGe x E'`
   （polar 支对应件 `p11w2_polar_convex` 已落；straight 支 `ConvexLocalFan (p12b_V …)` = **0 命中**）；
2. `Generic V' E'`（straight 支 = **0 命中**）——递归调用 `WSEWPCH` 的前提之一；
3. **perimeter 拆分/不变**：`fanPerimeter V' E' FF'` 与 `fanPerimeter V E FF` 的关系
   （`fanPerimeter` 在 W12 全系 = **0 命中**，仅 W12C 头注"拆分+IH 留 c"提及；该"c"的
   本批只覆盖 local-fan 层）。

**W13 装配（五分支）**：CARD≤2（W8 ✅）/ lunar（W10 ✅）/ circular（W9 ✅）/
generic（W11 ✅ 但被上游 `NKEZBFC` 的 `:= sorry`（LA2:1606）锁住，非 W12 范围）/
straight（本批交 local-fan 层）→ 按 CIZMRRH 三分 + `hia` 分叉在 LA14/LA7 共同下游新文件
拼 `WSEWPCH_final`（LA7 不能 import LA14，见 `SCOUT.md` §0 第 5 条）。

**消费形状（c 之后直呼）**：

```lean
p12p_LocalFan hcl hedge hg hv hpi hcard hw0 hcard3
  : LocalFan (p12b_V V v) (p12b_E V FF v) (p12b_FF V FF v)
```

## P8. 落库建议

```bash
cd ~/repos/kepler-conjecture-lean4
git apply --check ~/c17_backup/lane_snapshots/w11-rev/patch_w12p.diff   # RC=0
git apply        ~/c17_backup/lane_snapshots/w11-rev/patch_w12p.diff
cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto7W12P.lean p12p_LocalFan
```

建议 commit message：
`LocalAuto7W12P 落库: W12 straight 封顶 74 行 3 件 (dih2k_p3 五合取 + localFan_p3 七合取 + LocalFan 收口; 3/3 标准三; RC=0 0 error/warning)`

---

# 续：W13a — `ConvexLocalFan V' E' FF'` 开工前报告 + 分解基座（新文件 122 行）—— 2026-11-09

- 基线 HEAD **`ff4a44dc`**（W12P 已落库；W12E–P、LA7 零改动）。
- 新文件 `lean/Kepler/Text/LocalAuto7W13A.lean`（**122 行**，import `Kepler.Text.LocalAuto7W12P`）。
- 主仓 tracked 零改动（`git status --short` 空；唯一未跟踪件属 AQ 车道）。

## A1. 目标形（**先报后写**）

```
ConvexLocalFan V' E' FF' := LocalFan V' E' FF' ∧
  ∀ x ∈ FF', azimInFan x E' ≤ Real.pi ∧ V' ⊆ wedgeInFanGe x E'
```

**拆 3 块**（`hcl.2` 的形状：`∀ x ∈ FF, azimInFan x E ≤ π ∧ V ⊆ wedgeInFanGe x E`）：

| 块 | 陈述 | 来源 |
|---|---|---|
| L | `LocalFan V' E' FF'` | **`p12p_LocalFan`（已落库，W12P）**，本批不重复 |
| A（azim 半） | `∀ x ∈ FF', azimInFan x E' ≤ π` | 本批 4 件分解 + W13a-ii 收口（见 A6） |
| W（wedge 半） | `∀ x ∈ FF', V' ⊆ wedgeInFanGe x E'` | 本批 4 件分解 + W13a-ii 收口（见 A6） |

装配形（W13a-ii）：
`⟨p12p_LocalFan hcl hedge hg hv hpi hcard hw0 hcard3, fun x hx => ⟨p13a_azim_le_pi … x hx, p13a_wedge … x hx⟩⟩`

**`x ∈ FF'` 的拆解**（两半共用）：`x = (w, r w)`，`w ∈ V'`（`p12b_FF` 直取）。故两半都只需对
`w ∈ V'` 逐点证，且共用本批 4 件。

## A2. 本批件（4 公开 + 1 私，122 行）

| # | 件 | 可见性 | 行 | 陈述 | 两半中的用途 |
|---|---|---|---|---|---|
| 1 | `p13a_epsilon_fixed` | private | 23–27 | epsilon 唯一性坍塌 | 第 2 件工具 |
| 2 | `p13a_ivs_FF'` | public | 29–46 | `ivsRhoNode1 FF' w = pre w` | **W**：把 `wedgeGe 0 w (r w) (ι_{FF'} w)` 的 `ι` 换成 `pre` |
| 3 | `p13a_r_ne_pre` | public | 48–58 | `r w ≠ pre w` | **A/W**：第 4 件与 `ncard = 2` 的判别 |
| 4 | `p13a_EE_card` | public | 60–70 | `(ee w E').ncard = 2` | **A**：`azimInFan` 的 `if 1 < ncard` 正向 |
| 5 | `p13a_azimInFan_FF'` | public | 72–113 | `azimInFan (w, r w) E' = azim 0 w (r w) (pre w)` | **A/W**：两半的换算起点 |

## A3. 验收

岛编译 RC=0（0 error / 0 warning），4/4 标准三：
```
'Kepler.Text.p13a_ivs_FF'' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p13a_r_ne_pre' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p13a_EE_card' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p13a_azimInFan_FF'' depends on axioms: [propext, choice, Quot.sound]
```
（`logs/compile_w13a2.log`。）禁词：`sorry`/`admit`/`native_decide` = 0；`axiom` 5 处 =
4 探针 + 1 节标题。comment-depth max 1 / final 0。

## A4. patch

`patch_w13a.diff`：new file **+122 / −0**；主仓 `git apply --check -v` **PASS（RC=0）**。
sha256 源 `3e62779f…`（两处一致）、patch `0e6f71f3…`。

## A5. 与工单偏差 / 止损（**本体未交，机器证据如下**）

按工单"估 80–150"开工，实测**本体需 150–210**，超上限，按 AGENTS §7 止损：本批只交
两半共用的分解件（全绿），本体留 W13a-ii。证据：

1. **凸半的两个必需桥不在 LA1 词汇内**：
   - `azim ≤ π` 唯一现成件 `IN_V_IMP_AZIM_LESS_PI`（LocalAuto9:1389）吃 `convexLocalFan_p2`；
     LA1→p2 的桥 `w6a9_clf2` 是 **private**（LocalAuto7:1895），**不可跨模块**。公开替代
     `p13w_convexLocalFan_p2_of_clf`（LocalFanPerimeterGeneric:55）需新增 import（该文件只
     import LocalAuto7，与 W12P 无环，可行）。
   - `wedge` 唯一现成件 `WEDGE_IN_FAN_RHOND_IVS_RHOND`（LocalAuto6:4139）是 **p2 词汇**
     （`wedgeInFanGe_p2`/`wedgeGe_p2`），而目标是 LA1 的 `wedgeInFanGe`/`wedgeGe`；另有
     `sigmaFan`（LA1 定义）↔ `azimCycle` 的换算 ⇒ 需 `azimInFan_eq_azimInFan_p3` /
     `wedgeInFanGe_eq_wedgeInFanGe_p3`（AzimBridge）各配 `hfan`/`hsub` 参数。
2. **两半共同的几何核** `p13a_azim_same : ∀ z, azim 0 w (r w) z = azim 0 w (ρw) z`
   （仅 `w = ιv` 时非平凡）**不需要新几何件**——工单 ① 的触发条件**未命中**：
   `AZIM_SAME_WITHIN_AFF_GE`（LocalAuto7:863）的 hmem 前提正是
   `ρv ∈ affGe {0}{ιv, ρv}` 的对称形，而 `v ∈ affGe {0}{ιv, ρv}` 已有现成件
   **`p12b_straight_mem`（W12B:162）**；两非共线前提由 `LOCAL_FAN_CHARACTER_OF_RHO_NODE2`
   （LocalAuto5:7352）+ `COLLINEAR_WITHIN_AFF_GE_COLLINEAR` 转移。
3. 分批估算（W13a-ii）：`p13a_azim_same` ~40–60；`p13a_azim_le_pi`（含 p2 桥 + 换算）~50–70；
   `p13a_wedge`（`wedgeGe` 集合相等 + `ρv = u` 两例拆分 + 旧凸性）~90–120；`p13a_convex`
   装配 ~10 ⇒ **合计 150–210**。HOL 锚：polar_fan.hl:3255–3460（`CONV_TAC ... SIMP_TAC
   [azim_in_fan; wedge_in_fan_ge]` → `CARD (EE u E') = 2` → `d = r' u` → `azim_same` → 两例）。

## A6. ② `Generic V' E'` — **只报路线**

- 定义（LA1:117）：`Generic V E := ∀ v w u, {v,w} ∈ E → u ∈ V → affGe {0}{v,w} ∩ affLt {0}{u} = ∅`。
- **polar 侧怎么来的**：`p11w2_polar_generic`（LA7，BGMIFTE 结论 2）——逐边把 `polarE` 的
  每条边 `{Pv, Pρv}` 用两个旧锥的并展开，再由原 `Generic V E` 逐项为零。**不是**从
  `p13w_generic_perimeter` 的 `hg` 槽来（那是 generic 分支的**输入**假设；straight 支的
  `Generic V'` 必须**新证**，无法继承 `hg`）。
- **straight 侧路线（可由 V' 构造 + 原 Generic 推出，无需新几何）**：
  `E'` 的元素是 `{w, r w}`（`p12b_E`）。两例：
  1. `r w = ρw` ⇒ 边 = `{w, ρw} ∈ E`（`LOCAL_RHO_NODE_PAIR_E`）⇒ 原 `Generic V E` 直接
     适用（`u ∈ V' ⊆ V`）；
  2. `r w ≠ ρw` ⇒ 唯一可能 `w = ιv`（`r` 只在 `ρu = v` 即 `u = ιv` 处偏离 `ρ`），边 =
     `{ιv, ρv}`（**合并边**）。用 `UNION_AFF_GE_1_2`（LA7:995，W12C 已消费）：
     `affGe {0}{ιv, ρv} = affGe {0}{ιv, v} ∪ affGe {0}{v, ρv}`（hmem = `p12b_straight_mem`，
     另需三点 ≠ 0，由 `fan2` 给），两块各被原 `Generic` 在 `{ιv,v}`、`{v,ρv}`（均 ∈ E）上杀空。
- **估**：40–60 行（2–3 件：`p12b_R_eq_rho_of_ne`（w ≠ ιv ⇒ r w = ρw，经 ρ 单射）/ `p13b_generic_edge` /
  `p13b_generic`）。HOL 锚 polar_fan.hl:2834–2880。
- **结论：不需要新件族，可直接排 W13b。**

## A7. ③ perimeter 拆分/不变 — **只报路线**

- **需要的恒等式**：`fanPerimeter V E FF = fanPerimeter V' E' FF'`（删 straight 点保周长）。
  等价 `sum` 形（HOL 2711 直接用）：`sum V (fun w => arcV 0 w (ρ_FF w))
  = sum V' (fun w => arcV 0 w (ρ_{FF'} w))`。
- **树内件**：`fanPerimeter`（LA7:3817）、`FAN_PERIMETER`（LA7:3969，把 `fanPerimeter`
  写成 `sum V (arcV 0 w (ρw))`）、`ANGLES_ADD_AFF_GE`（LA7:767）、`arcV`（LuneVolume:30）。
- **路线（HOL 2711–2760 逐段）**：
  1. 两边 `FAN_PERIMETER` 展开为 `sum`；
  2. `V = insert v V'`（`p12b_V = V \ {v}` + `v ∈ V`）⇒ 提出 `arcV 0 v (ρv)` 一项；
  3. `V' = insert ιv (V' \ {ιv})`（`IVS_RHO_NODE1_IN_V` + `IVS_RHO_NODE_DIFF_ID`）⇒ 提出
     `arcV 0 ιv (ρ ιv)` 一项；
  4. 其余点 `sum` 逐点相等：`w ≠ ιv ⇒ r w = ρw`（同上小件）且 `w ∉ {ιv}` 时 `pre/ι` 不动；
  5. **唯一实质项**：`arcV 0 v (ρv) + arcV 0 ιv (ρ ιv) = arcV 0 ιv (r ιv)`。`r ιv = ρv`
     （`ρ(ιv) = v`）⇒ 即 `ANGLES_ADD_AFF_GE`（`v ∈ affGe {0}{ιv, ρ ιv}` 形，由
     `LOCAL_FAN_CHARACTER_OF_RHO_NODE` 的 ordPairs/非共线 + `p12b_straight_mem` 供）——
     HOL 2735–2760 就是这一步。
- **估**：70–110 行（含 `sum` 重组 3 件 + 角度加法 1 件）；无新几何件（角度加法的 affGe
  前提若 `LOCAL_FAN_CHARACTER_OF_RHO_NODE` 不够，可能 +20–30 补一条成员性）。
- **结论**：可排 W13c；与 ② 无共享件，彼此独立。

## A8. 落库建议

```bash
cd ~/repos/kepler-conjecture-lean4
git apply --check ~/c17_backup/lane_snapshots/w11-rev/patch_w13a.diff   # RC=0
git apply        ~/c17_backup/lane_snapshots/w11-rev/patch_w13a.diff
cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto7W13A.lean p13a_azimInFan_FF'
```

建议 commit message：
`LocalAuto7W13A 落库: W13a 分解基座 122 行 5 件 (ivs/r≠pre/EE_card/azimInFan 换算; 4/4 标准三; RC=0); convex 半本体 W13a-ii (150-210, 附 Generic/perimeter 路线报告)`

## A9. W13a-ii 计划（据本报告可直接派）

1. `p13a_azim_same`（~40–60）：`∀ z, azim 0 w (r w) z = azim 0 w (ρw) z`；
   两例：`r w = ρw`（rfl）/ `w = ιv`（`AZIM_SAME_WITHIN_AFF_GE` + `p12b_straight_mem` + 非共线转移）。
2. `p13a_azim_le_pi`（~50–70）：`p13a_azimInFan_FF'` → `p13a_azim_same` →
   `IN_V_IMP_AZIM_LESS_PI`（新 import `LocalFanPerimeterGeneric` 取
   `p13w_convexLocalFan_p2_of_clf`）+ p1/p2 `azimInFan` 换算。
3. `p13a_wedge`（~90–120）：`wedgeGe` 集合相等（`p13a_azim_same` + `p13a_ivs_FF'`）→ 旧凸性
   `hcl.2` 在 dart `(w, ρw)` → `V' ⊆ V`；`ρv = u` 两例。
4. `p13a_convex`（~10）：A1 装配形。

## A10. W13a-ii 开工侦察（2026-11-09，**未交文件**：上下文预算耗尽，按 §7 止损）

`p13a_azim_le_pi` 的逐点拆解比 A9 估的多**一个真分支**，须先入档：

`azimInFan (w, r w) E' = azim 0 w (r w) (pre w)`（`p13a_azimInFan_FF'`）
→ 用 `p13a_azim_same` 换成 `azim 0 w (ρw) (pre w)`。此时 `pre w` 有两支：

* **支 1：`pre w = ιw`**（一般情形，`ρv ≠ w`）⇒ 目标 = 旧扇内角
  `azim 0 w (ρw) (ιw) ≤ π`，由 `hcl.2` 在 dart `(w, ρw)` 的 azim 半 + p2 展开
  （`IN_V_IMP_AZIM_LESS_PI` 的证明即此形：`LOFA_DETERMINE_AZIM_IN_FA`）；
* **支 2：`pre w = ιv`（当且仅当 `w = ρv`）** ⇒ 目标 = `azim 0 (ρv) (ρ(ρv)) (ιv) ≤ π`。
  需先证 `azim 0 (ρv) (ρ(ρv)) (ιv) = azim 0 (ρv) (ρ(ρv)) v`（新子目标），依据：
  `interiorAngle1 0 FF v = π` ⇒ `ιv, v, ρv` 共线且 `v` 在 `ιv` 与 `ρv` 之间 ⇒ 从 `ρv` 看
  `v` 与 `ιv` 同向。树内可用：`p12a_azim_pi_alt`（`azim = π ↔ affLt` 刻画）+ 射线同向的
  `azim` 不变性（需 `#check` 定位，候选 `AZIM_SAME_RAY`/`AZIM_SAME_WITHIN_AFF_GE`），
  约 **+30–50 行**（含"v 在 ιv 与 ρv 之间"的抽取）。

⇒ 修正估算：`p13a_azim_same` 40–70、`p13a_azim_le_pi` 60–100（含支 2）、`p13a_wedge` 90–120、
`p13a_convex` 10 ⇒ **200–300**。建议按工单"若总估 >300 拆"的边界，仍作**单文件 W13B**，
但支 2 先以 `#check` 定位射线同向件再动笔；若该件不存在需自证，则拆
`W13B`（azim_same + 支 1 的 azim_le_pi 前置）/ `W13C`（支 2 + wedge + convex）。

**本轮 0 行新代码、0 patch**（W13B 未创建）；W13A 的 122 行仍为唯一在案交付。




