# DELIVERY — lane `829-f2c-checker-w1` (2026-12-04)

**判词：DONE。** aware f2c 通道的 Lean 侧检查器已落地：带假设 `0 ≤ f1F x` 的
`checkF2C` + `checkF2C_sound`（`∀ x ∈ bx.set, 0 ≤ f1F x → f2F x < 0`），
20 张真实 aware f2c 叶（引擎最紧的 20 张，含余量 −1.559e−6）逐叶 `decide +kernel` 闭合，
3 个负控全部 `none` 且带 `f1F < 0` 的内核见证。全部 `#print axioms` = 标准三，
零 `sorry`/`axiom`/`admit`/`native_decide`，主仓零改动。

## 1. 交付物

```
patch/patch.diff          # 相对 HEAD 5c8167c68，三文件全新增，git apply --check PASS
lean/Kepler/Text/TaylorSecond/Hess829/CheckF2C.lean     (946 行)
lean/Kepler/Text/TaylorSecond/Hess829/LeafF2C.lean      (665 行, 20 叶)
lean/Kepler/Text/TaylorSecond/Hess829/NegCtlF2C.lean    (137 行, 3 负控)
PLAN.md / Evidence.md / DELIVERY.md
scripts/mirror_f2c.py     # 精确有理镜像（op-for-op）
scripts/gen_leafF2C.py    # 叶发射器
scripts/gen_negctlF2C.py  # 负控发射器
out/*.json logs/*.log     # 样本与 kernel 原文
```

## 2. 落库步骤（编排者）

1. `git apply --check patch/patch.diff && git apply patch/patch.diff`（三文件全新增，
   零删除面 ⇒ 按 §5.2 的 NOTES-LANE 规则 5 不适用；`git add -N` 三文件）。
2. 岛编译三件（本车道已做，日志在 `logs/`）：
   `CheckF2C`（6 s 级）→ `LeafF2C`（**115.98 s / 7.73 GB**，20 叶 kernel 复放）→
   `NegCtlF2C`（含 3 个 `decide +kernel` 拒绝）。
3. 编排者亲跑 `#print axioms Kepler.Text.TaylorSecond.Hess829.checkF2C_sound`
   = `[propext, Classical.choice, Quot.sound]`。
4. 一落库一 commit；pq §1/§8 记账。

## 3. 关键数字（详见 Evidence.md）

| 项 | 值 |
|---|---|
| `checkF2C_sound` axioms | `[propext, Classical.choice, Quot.sound]` |
| 真实叶 | 20/20 闭（`check_i` = `[propext, Quot.sound]`；`sound_i` 标准三） |
| 引擎最紧 20 叶（精确镜像） | 20/20 闭，余量 −6.79e−3 … −1.08e−1（含 −1.559e−6 那张：−0.269） |
| 2000 叶样本（交付配置 fuel=1/Δ-fuel=2） | **1998/2000 闭**，0 拒绝，2 张超界（+0.0126 / +0.0055）**各切一刀后 2/2 闭** ⇒ fallback ≈0.1%/千叶 |
| 单叶 kernel 成本 | **≈5.8 s/叶**（20 叶模块 115.98 s，峰值 7.73 GB）；对照 f2 叶 29.89 s ⇒ ≈5.2× 便宜 |
| op 计数 | 3,450 `qi_mul` + 395 `qi_add` + 3 `atanBrack` + 6 sqrt（对照 f2 的 45,315 op） |
| 负控 | 3/3 `checkF2C = none`（`[propext, Quot.sound]`）+ 3 个 `f1F p < 0` 见证 |

## 4. 与 free-form 数字/预设的偏差（必须写清楚）

1. **余量量级与引擎不同**：本检查器的余量是 −0.29 量级（不是 −1.6e−6）。原因是
   **符号区通道**（`δ4_k ≤ 0 ⇒ dih_k ≥ π/2 + atan(−d4hi/√(4·xhi·Dhi))`）——
   引擎 `scan_aware_m4.aware_upper` 只在 `d4lo > 0` 时用 signed 界，符号区不给界。
   这是**更紧**（aware 叶集 ⊆ 本通道叶集），不是放宽；镜像与 kernel 一致。
2. **第一版符号分支不 sound（已自行发现并修掉）**：拿 `lb`/`Dlo` 代进 `δ4 ≤ 0` 分支
   在数学上是错的（反例见 Evidence §2.2）。修正后余量从 −0.55..−0.18 退到
   −0.40..−0.0068（仍远优于引擎 −1.6e−6）；**没有**为了保住数字而保留错误分支。
3. **2000 叶里 2 张超界**（245/LRLRRL、242/LRRRRRRRRL，+0.0126/+0.0055）是真的
   超界，不是表示差异：升 fuel 无效、余量 ≫ ulp；切一刀即闭（两半 −0.104/−0.076、
   −0.052/−0.034）。发射器 fallback 设计 = 超界即二分一次。
4. **Δ 原子用 `pevT1D 2`（T1 of T1）**：Δ-fuel=1 时多一张超界（243/LRRLLRRL
   +0.0041 → −0.0035），换来 1.68× 的 op 成本。

## 5. 未做 / 不做

- 不跑全车队、不写发射器（样本量与全量投影标 `[PROJECTION]`）。
- 不碰 `Checker.lean`/`CheckF1*`/`Leaf*`/`NegCtl*`（新增文件独立；仅 import 复用）。
- 不碰 certtm / Mono* / D 证书层。
- statement 侧 `GoodAll` guard（pq E-1）不在本车道（cover payload 由发射器拼）。

## 6. 复现

```bash
cd /tmp/829-f2c-checker-w1
python3 scripts/mirror_f2c.py sample --fuel 1 --n 200          # 镜像 200 叶
#   （2000 叶/最紧 20 叶/切一刀实验见 Evidence §4 的脚本调用记录）
bash scripts/gen_leafF2C.py src/.../LeafF2C.lean 225:LLRRRRRRLR ...
bash scripts/compile.sh Kepler.Text.TaylorSecond.Hess829.CheckF2C
bash scripts/compile.sh Kepler.Text.TaylorSecond.Hess829.LeafF2C
bash scripts/gen_negctlF2C.py src/.../NegCtlF2C.lean
bash scripts/compile.sh Kepler.Text.TaylorSecond.Hess829.NegCtlF2C
```
