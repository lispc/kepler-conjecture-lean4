# DELIVERY — lane `pa22-10-chain`（2026-11-06）

## 0. 结论

W1（DEF-FIX）+ W2（真 `weak_saturation`）+ W3（`#10 EXISTS_M_POLYHEDRON`）**全部完成且绿**：

| 件 | 改前 | 改后 |
|---|---|---|
| `weak_saturation`（PA22:6894） | `trivial` 填 `True` 桩（假绿） | 基数极大化真证，陈述逐字不动 |
| `SATURATE_BALL_ANNULUS` | 消费假绿 | 随真证转真 |
| `EXISTS_M_POLYHEDRON`（`#10`） | `sorry`（桩语义下陈述为假） | 真证，陈述逐字不动 |
| `DLWCHEM_full` / `XULJEPR_full` | 带 `sorryAx`（唯一来源 #10） | **标准三** |
| PA22 `declaration uses sorry` | 5 | **4** |

主验收（`#print axioms` 原样，证据见 `Evidence.md` §2）：

```
'Kepler.Text.weak_saturation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.SATURATE_BALL_ANNULUS' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.EXISTS_M_POLYHEDRON' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.DLWCHEM_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.XULJEPR_full' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`patch.diff` 相对 `HEAD = da8c2df2`，`git apply --check` **通过**，
应用后与 `PackingAuto22.patched.lean` **逐字节相同**。

## 1. 交付物

```
~/c17_backup/lane_snapshots/pa22-10-chain/
  patch.diff                       # 8 hunk, +307 / -16, 相对 da8c2df2
  DELIVERY.md  Evidence.md
  charter-draft-DEF-FIX.md         # DEF-FIX 闸门章程草稿（含 §2.1 围栏）
  PackingAuto22.patched.lean       # 最终整文件（16611 行）
  Ws.lean                          # W0 开发模块（weak_saturation_w10 真证，126 行）
  M.lean / MAx.lean                # W3 开发模块（EXISTS_M_POLYHEDRON_w10，233 行）+ axioms 探针
  logs/                            # 9 份编译/探针日志（原始 RC/墙钟/输出）
  snapshots/                       # 可编译中间态 + 探针源文件
```

## 2. W1：走的是 (i) 别名，附带 1 处真实撞名

- **(i) 别名**（工单优先路线）：`import Kepler.Text.PackingAuto3` +
  `def weaklySaturatedP22 (V) (r c) := weakly_saturated V r c`。单一真源，零 body 复制。
- **环检查（机器证据）**：`PackingAuto3` 只 import `Polytope` / `Statement` / `Mathlib`；
  `import Kepler.Text.PackingAuto22` 全仓只出现在 `Assembly.lean:30` 与
  `LocalBridge.lean:37`，均不在 P3 的闭包里 ⇒ **无环**。`snapshots/probe_alias.lean`
  两模块同文件导入通过；加 import 后 PA22 内可见 `half_spaces` / `TARJJUW`
  （`snapshots/probe_only22.lean` 对照：不加 import 时不可见）。
- **撞名（真实、唯一）**：PackingAuto3:476 有公开 `Kepler.Text.BIJ_SUM`（Finset 版），
  PA22:14517 有 `private theorem BIJ_SUM`（Set 版，**零消费者**，`grep` 只有声明与
  一处别件 doc 提及）。Lean 拒绝"非 private 已存在时再声明同名 private"
  ⇒ W1 首跑 `RC=1`（`logs_PA22_w1.txt`）。修法：把 PA22 的私有件改名
  **`BIJ_SUM_p22`**（纯改名，无消费者、无陈述改动、docstring 记明原因）。
  这是 (i) 的代价；退回 (ii) 逐字抄体可完全避免，但会引入 TWIN 漂移，
  而撞名修复只涉及一个死私有件，故仍选 (i)。
- **下游暴露面**：Assembly 本来就经 `PackingAuto25` / `PackingConcl` 引入 P3
  ⇒ Assembly 环境新增名字 = 0；唯一新增暴露面是 `LocalBridge`，已 standalone
  编译 **RC=0 / 0 error**（`logs_LocalBridge.txt`，其 :139 的 sorry 是原有）。
  结构上还做了名字集合比对：`LocalBridge` 9 个声明 vs P3 169 个声明 **零交集**。

## 3. W0/W2：真 `weak_saturation`（75 行）

HOL `counting_spheres.hl:1527-1663` 的**基数极大化**，逐条对应：

1. `WW := {V | W ⊆ V ∧ packing V ∧ V ⊆ ball_annulus ∧ S-分离保持}`；
2. `card_packing_annulus` 给 `∀ V ∈ WW, V.Finite ∧ V.ncard ≤ n`；
3. `ncard '' WW` 有限（⊆ `Iic n`）非空（`W ∈ WW`），`FINITE_MAX_EXISTS`
   （**树内已有**，HOL 同名）取最大基数 `a` 与见证 `x`；
4. 证 `x` 弱饱和：任取环内 `v`，反设 `x` 里没有 `< r` 的点；
   `y = insert v x` 经 `PACKING_INSERT` 仍是 packing，`v` 在环内、`S`-分离保持
   ⇒ `y ∈ WW`，但 `y.ncard = x.ncard + 1 = a + 1` 撞最大性。
5. 细节：`x ⊆ ballAnnulus` 自动给 `x` 的点非零（`ckq_in_ball_annulus`），
   `S ⊆ W ⊆ x` 用于分离子句。

W0 在 `Ws.lean`（`wsReal` 本地替身，与 `PackingAuto3:35` 逐字等价，
`p22w10_wsReal_eq : wsReal = weakly_saturated := rfl`）开发到全绿后，
原样搬进 PA22（陈述逐字不动）。**被替换的只是证明项**：
`exact ⟨W, hW, hP, trivial, fat_lemma1 W hP hW, le_refl W, hsep⟩` 删除。

## 4. W3：`#10 EXISTS_M_POLYHEDRON`（净增 208 行）

HOL `counting_spheres.hl:5888-6153` 的 Lean 版。四个见证：
`b v = ‖v‖ cos θv`，`h v = {p | v·p ≤ b v}`，`P = ⋂ v ∈ V, h v`，
`f v = P ∩ {p | v·p = b v}`。各合取：

- `polyhedron P`：`F := h '' V`（有限，半空间法向 `v ≠ 0`）；
- `IsBounded P`：**`TARJJUW`**（PackingAuto3:388，已标准三），
  前提 `V ⊆ univ \ ball 0 2` 由 `ballAnnulus` 给；
- `0 ∈ interior P`：`Set.exists_min_image` 取有限非空 `V` 上
  `min b v / ‖v‖` 作球半径，Cauchy–Schwarz 逐约束验证；
- `BijOn f V {c | FacetOf c P}`：**`FACET_OF_POLYHEDRON_EXPLICIT_ALT`**
  （PA22 已证），严格分离见证 `(b v / (v·v)) • v`（`rcone_refl` +
  `rcone_gt_facet`），再经 `V ≃ {(v, b v)}` 把 `BijOn` 搬运到 `f`；
- `rconeGt 0 v (cos θv) ⊆ fchanged (f v)`：对 `x ∈ rconeGt` 取
  `s = b v / (x·v)`，`s • x` 由 **`RELATIVE_INTERIOR_POLYHEDRON_EXPLICIT_ALT`**
  （Polytope.lean:1846）落在相对内部（其它约束用 `rcone_gt_facet` 严格）；
- `0 < cos θv < 1`：`cos_bounds_0_Pi2`。

陈述**逐字不动**；`hws` 现在吃的是真 `weaklySaturatedP22`（DEF-FIX 后
与 `weakly_saturated` 定义相等，直接喂 `TARJJUW`）。
三个 helper 全部 `private`、前缀 `p22w10_`， axioms 均标准三。

## 5. 落库指引（编排者）

**必须用 `GATE_MODE=DEF-FIX`**：默认规则 2 会拒（删除了 def body、一个私有声明头、
与假证行；且默认模式要求删除行是 sorry-bearing）。建议：

```
GATE_MODE=DEF-FIX \
DF_PATCH=docs/def-fix-charters/pa22-10-chain/gate-PackingAuto22.md \
DF_NAMES="weaklySaturatedP22 weak_saturation EXISTS_M_POLYHEDRON \
          p22w10_v_scale_lt p22w10_x_scale_lt p22w10_v_scale_tight BIJ_SUM" \
DF_SORRY_NET=-1 \
LANE_FILES=Kepler/Text/PackingAuto22.lean \
bash scripts/auto_gate.sh Kepler/Text/PackingAuto22.lean EXISTS_M_POLYHEDRON
```

- 章程草稿：`charter-draft-DEF-FIX.md`（已含 §2.1 围栏 + 默认 `DF_ANCHORS`
  三串 `polytope1.ml:1506` / `polytope1.ml:2546` / `sphere.hl:290`）。
  按仓库惯例请放到 `docs/def-fix-charters/pa22-10-chain/`。
- `DF_SORRY_NET=-1`：5 → 4（只消费 `EXISTS_M_POLYHEDRON` 的 `sorry`）。
- 围栏**不含** `---`/`+++`/`diff --git` 头。
- patch 只动 `lean/Kepler/Text/PackingAuto22.lean` 一个文件；docs 未改
  （对表 `docs/priority-queue.md` §1/§8 由编排者补）。
- 建议 commit message 要点：PA22 1 文件 / 5 件（DEF-FIX + weak_saturation +
  #10 + 2 下游转标准三）/ 相对 `da8c2df2` / sorry 5→4 / `DF_SORRY_NET=-1`。

## 6. 未做 / 风险 / 披露

1. **#8 那一对**（`BIJ_EDGES_DART_FACE` / `BIJ_DART_POLYEDGE`，零消费者）
   和 `insert_v` / `vol_solid_triangle_ortho` **未碰**——按工单 §(d)。
2. **Assembly 未构建**（AGENTS §4 永久禁；岛协议由编排者跑）。本车道只做了
   `LocalBridge` standalone 复核。
3. **`.lake` olean 事故（已恢复）**：搭 mirror 时一次 `cp` 沿符号链接覆盖了
   `lean/.lake/build/lib/lean/Kepler/Text/PackingAuto22.olean`（非 tracked 构建产物）。
   已用 HEAD 源重编恢复（RC=0 / 103 s，`logs_PA22_restore.txt`）；此后所有证据
   走 `/tmp/pa22w10/mirror`，未再触碰 `.lake`。主仓 tracked 零改动
   （`git status --porcelain` 只剩编排者原有的 ` M docs/priority-queue.md`）。
4. **方法论坑**：`env LEAN_PATH=... lake env lean` 会被 `lake env` 覆盖
   （实测），所有"预置 LEAN_PATH"的探针都必须直接调 `lean` 二进制。
   本车道早期一次探针因此无效，已作废重做（见 `Evidence.md` §0）。
5. 数字均见 `Evidence.md`（实测，2026-11-06，HEAD `da8c2df2`）；此处只引用不另抄。
