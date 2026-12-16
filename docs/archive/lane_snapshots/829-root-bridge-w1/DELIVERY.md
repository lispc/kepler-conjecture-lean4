# DELIVERY — lane `829-root-bridge-w1`

> 2026-12-04。829 根桥（x-space 陈述 ↔ y-space Hess829 语义），**不含叶场**。
> 状态：**DONE**（2 新文件，纯新增；`patch.diff` `git apply --check` PASS；
> 全部定理 `#print axioms` = `[propext, Classical.choice, Quot.sound]`）。
> 基线 HEAD `0c3201b89`；主仓 tracked 零改动。

## 1. 落了什么

| 文件 | 行 | 内容 |
|---|---|---|
| `lean/Kepler/Text/TaylorSecond/Hess829/RootBridge.lean` | 313 | L1–L8 根桥：11 定理 + `sq`/`rootBox829`/`Cover829` 定义 |
| `lean/Kepler/Assembly/Hess829RootBridge.lean` | 48 | `lpIneq099_of_cover : (∀ x ∈ rootBox829.set, Cover829 x) → lpIneqStatement_099` |

`patch.diff` 两新文件，头 `a/lean/... b/lean/...`，主仓 `git apply --check --verbose` PASS；
`git status --porcelain` 空。

## 2. 定理清单（全部标准三；逐条 `#print axioms` 见 Evidence §3.3/3.4）

- **L1** `eval_deltaT` / `eval_d4T` / `deltaX_perm`：表 ↔ SphereKit 多项式对齐
  （22 项 Δ、三张 10 项 Δ₄、三个旋转 Δ 不变式）。
- **L1d** `dihF_sq`：`GoodAt i (sq y) → dihF i (sq y) = dihY (y (σ_i))`
  —— 域条件只有 `Δ>0 ∧ y_ax>0`（`atn2` 右半平面桥，无 `d4²<P`）。
- **L2** `rhoF_sq`：`0<y → rhoF (y*y) = (1+const1r) − const1r*ly y`。
- **L3** `const1r_eq_const1`：`HOL26.const1r = Kepler.Text.const1`（`sol0r_eq` +
  `T11Pilot.const1_arctan`，~10 行胶水；池 olean 已含，无需本地重证）。
- **L5** `f1F_sq` + `f1_bridge`：
  `4·x1DeltaY < 0.833·delta4SquaredY ↔ f1F (sq y) < 0`（纯代数）。
- **L6** `f2F_sq` + `f2_bridge`：
  `GoodAll (sq y) → 0<y0,y1,y2 → f2F (sq y) = −taum y − 0.026`，
  以及 `< 0 ↔ taum y > −0.026`。
- **L7** `rootBox829`（`[4,3969/625]^4 × [90601/10000,1521/100] × [4,3969/625]`）+
  `sq_mem_rootBox829`（`lpIneqStatement_099` 的六个盒前提 → `sq y ∈ rootBox829.set`）。
- **L8** `Cover829 x := f1F x < 0 ∨ (f2F x < 0 ∧ GoodAll x)`；
  `lpIneq099_of_cover`（封面 → LP 语句）。

## 3. 验收 / 成本

- `RC=0` ×3（两个交付模块 + 一个 fresh-process audit；0 error 0 warning）。
- `#print axioms`：11 + 1 条定理全部 `[propext, Classical.choice, Quot.sound]`。
- wall/RSS：RootBridge 5.42 s / 5.84 GB；Assembly 4.35 s / 5.75 GB；
  Audit 4.06 s / 5.59 GB（`/usr/bin/time -l`，nice -n 19，单进程，共享槽协议下）。
- 无 `axiom` / `sorry` / `admit` / `native_decide`；无既有陈述/定义改动。

## 4. 编排者接线（下一步，不在本车道）

1. `git apply patch.diff`；闸按 §4：模块级 `lake build`（或 shard 口径）+ 编排者亲跑
   `#print axioms`（探针见新模块内 `#print axioms` 段）。
2. 叶场（后续车道）：产出 `hcover : ∀ x ∈ rootBox829.set, Cover829 x`
   （333 子盒树 + f1/f2 叶证书，payload 已定：`f1F < 0 ∨ (f2F < 0 ∧ GoodAll)`）。
   之后 `nliLp_8293089898` 只需
   `unfold CertifiedIneqHolds lpIneqProp; rw [if_pos (by decide : ...)]; exact lpIneq099_of_cover hcover`
   （形状同 `Nli.lean:5383` 的 5490182221）。
3. 注意：`NegCtl.rootBox` 是 **subbox 0**，不是根盒；根盒用 `rootBox829`。

## 5. 偏差 / ERRATA（详见 Evidence §4）

- **E-1**：任务书字面接口 `(∀ x ∈ rootBox, f1F<0 ∨ f2F<0) → …` **不是本桥可证的形态**：
  f2 支转换（L6）需要 `GoodAll`，而根盒含 Δ≤0 点（实测 `Δ(4,4,4,4,12,4)=0`、
  `Δ(4,4,4,4,15.21,4)=−195.2964`），那里 `f2F = −taum − 0.026` 不成立。接口采用
  MAP §L8.4 的带 guard payload（叶合约本来就带 guard）。无 guard 形态在 Δ=0 边界上
  是否侥幸为真未测（UNRESOLVED，不影响交付）。
- **E-2**：`NegCtl.rootBox` = subbox 0；根盒新建 `rootBox829`。
- MAP §5-R6 的 UNRESOLVED（Common olean 是否含 `const1_eq_arctan`）**已关闭**：含。

## 6. UNRESOLVED（带限定）

- 叶场（333 子盒树、精确有理重放、叶数/成本）不在本车道；`hcover` 尚未有生产者。
  ——限定：当前表示/当前车道范围；不构成数学否证。
- 与 `nliLp_8293089898` 的实际接线未做（任务书边界）。

## 7. 复现

- 源：`src/Kepler/...`；池：`rsync -a --update` 的 174 个 closure oleans（609 MB），
  清单 `scripts/closure_files.txt`；编译 `scripts/compile.sh <Module>`（PPID 自检 +
  `/tmp/lean_slot_829.d` 共享槽 + guard）。
- 日志：`logs/`（两份交付 + audit + 池探针）。
