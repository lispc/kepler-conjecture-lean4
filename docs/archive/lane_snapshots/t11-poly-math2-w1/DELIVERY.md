# DELIVERY — lane `t11-poly-math2-w1`（SORRIED 462→460，两件 0-证书纯代数 T11 闭合）

日期：2026-12-01。基线 HEAD：`b80c25c401d8cd6f213871936f2f5ffaaaab61ff`（开工单时为
`4a4b94a2`；期间 Nli.lean 零改动，patch 对当前 HEAD `git apply --check` PASS）。
Lean 4.32.2（`leanprover--lean4---v4.32.2`）；池 = `/tmp/kc-t0-atoms-w1/pool432c`
（编排者指路的验收池，13,713 oleans，0 symlink；本车道只读使用）。

## 0. 一句话

`nliT11_5744538693`（Nli.lean:3879）与 `nliT11_1834976363`（Nli.lean:4434）两条
`: sorry` 已换真证；**wired `Nli.lean` 岛编译 rc=0**（0 error，430 条既有 sorry
warning 与基线口径一致）；`#print axioms` 两件均 = **标准三，零 `sorryAx`**。

## 1. 交付物

- `patch.diff`：单文件 `lean/Kepler/Nli/Assembly/Nli.lean`，2 个 hunk，双侧
  `a/lean/` `b/lean/` 头（§7.1-15），`git apply --check` PASS（对 HEAD `b80c25c4`）。
  两处陈述行逐字冻结（`theorem nliT11_5744538693 : mainEstimate_5744538693 := by` /
  `theorem nliT11_1834976363 : mainEstimate_1834976363 := by`），仅 `:= sorry` →
  `:= by …` 真证 + docstring 注记。`: sorry` 行数 435 → 433（−2，恰为这两件）。
- `Evidence.md`：机器证据全录（编译日志、探针逐字节、sympy 证书、file:line 对表）。
- `logs/`：编译日志（nli_main4 / nli_main4.out）、axioms 探针输出、statement-shape
  探针、sympy 证书验算、车道脚本、patched Nli.lean 参考副本。

## 2. 证明路线（recon 推导成立，经 sympy 精确验证后落 Lean）

### 2.1 `nliT11_5744538693`（~25 行，Gram 恒等式）

陈述（LocalAuto1.lean:1645，冻结）：`delta4SquaredX_t11 = deltaX4² > 0 ∨ deltaX > 0`
on `[4,8]×[4,7]²×[8,28]×[4,7]²`。

- 精确 Gram 恒等式（`unfold deltaX deltaX4 upsX; ring` 一行闭合）：
  `4·x1·deltaX + deltaX4² = upsX(x1,x2,x6)·upsX(x1,x3,x5)`。
- 角点证书（精确有理恒等式，`ring` 验证）：
  `upsX a b c − 48 = (a−4)(2b+2c−a−4) + 5(b−4) + (b−4)(7−b) + 5(c−4) + (c−4)(7−c) + 2(b−4)(c−4)`，
  六项在盒上全部 ≥ 0（`mul_nonneg` 逐项 + linarith）⇒ `upsX ≥ 48`（实际盒内最小 48，
  在 (4,4,4)；recon log 的 63 口径是逐点取样下界，不矛盾）。
- `deltaX4 = 0` 支：`4·x1·deltaX = 48²=2304 > 0`，`x1 ≥ 4 > 0` ⇒ `deltaX > 0`；
  `deltaX4 ≠ 0` 支：`sq_pos_of_ne_zero` ⇒ 左支。

### 2.2 `nliT11_1834976363`（~75 行，trichotomy + 恒等式 + 32 顶点单调性证书）

陈述（LocalAuto1.lean:1843，冻结）：`num1 > 0 ∨ num1 < 0 ∨ dnum1 < 0` on
`[1,1+sol0/π]³ × [(2/h0)²,15.53] × [(2/h0)²,16]²`（h0 = 1.26，PackingAuto2.lean）。

- `lt_trichotomy` 三支：`< 0` / `> 0` 直收；`num1 = 0` 支证 `dnum1 < 0`。
- 恒等式（`unfold num1 dnum1; ring`）：`(x4 − a_lo)·dnum1 = (num1(x4) − num1(a_lo))/4
  − x1·(x4 − a_lo)²`（a_lo = (2/h0)² = 10000/3969）。
- **`num1(a_lo) > 0` 证书**（recon 的 32 顶点枚举改写成单调性分解，一条 nlinarith 都
  不需要）：令 f = −num1(a_lo)/4，则精确恒等式（ring）
  `f = k1·x1 + a_lo(8−a_lo)(x2+x3) + (x5−a_lo)(x2(8−a_lo)−8x3) + (x6−a_lo)((8−a_lo)x3−8x2)`；
  两括号在 e-盒上 ≤ 1.2·(8−a_lo) − 8 = −9416/6615 < 0（norm_num 精确），x5,x6 ≥ a_lo
  ⇒ 两个乘积项 ≤ 0 ⇒ f ≤ k1 + 2.4·a_lo(8−a_lo) = −1856000/2250423 < 0（norm_num）
  ⇒ num1(a_lo) ≥ −4·0.8247 = 3.2989 > 0（recon 顶点值 5.508 是 e≤1.18 口径，本证用
  模板同款保守 e ≤ 1.2，`sol0/π < 1/5` 沿用同文件 nliT11_6843920790 的 arccos 链）。
- 收口：`num1(x4) = 0` + `num1(a_lo) > 0` + x1 ≥ 1 ⇒ 乘积 < 0；`x4 ≥ a_lo` 且
  `x4 ≠ a_lo` ⇒ `x4 − a_lo > 0` ⇒ `dnum1 < 0`。

## 3. 机器证据（编排者可复跑）

1. **编译**：`lean -j 1 --threads=1 -o <out>/Nli.olean <lane>/src/Kepler/Nli/Assembly/Nli.lean`
   → **rc=0**，0 error，430 条 `declaration uses sorry` warning（= 432 基线 − 本件 2，
   与其余未闭债一致）；344.07 s wall / 峰值 RSS 11.8 GB（护栏内，`orch_guard.sh`
   guard_wait 3 槽全程）。
2. **`#print axioms`**（编排者亲跑口径的探针，`logs/probe_axioms.lean`）：
   ```
   'Kepler.Assembly.nliT11_5744538693' depends on axioms: [propext, Classical.choice, Quot.sound]
   'Kepler.Assembly.nliT11_1834976363' depends on axioms: [propext, Classical.choice, Quot.sound]
   ```
   零 `sorryAx`。探针消费的是**打过补丁的** `Nli.olean`（已 cp 进 pool432c 的
   `Kepler/Nli/Assembly/Nli.olean`，原池 olean 备份于
   `logs/Nli.olean.pool432c-orig.bak`；对照实验：探针在未打补丁的池 olean 上给出
   `sorryAx`（logs/axioms_probe_staleolean_NEGATIVE.log），打补丁后变为标准三，
   证明探针确证的是补丁态）。
3. **补丁可应用性**：`git apply --check` PASS（对 HEAD `b80c25c4`）。
4. sympy 精确证书验算：`logs/sympy_certificates.txt`（4 条恒等式全 True + 两条
   有理数不等式）。

## 4. 环境/池注记（供编排者复核）

- 编排者中途指路（有回执）：放弃主仓 `.lake-432` 自回填路线（缺整个 NLI 证书层，
  kc-t0 车道已坐实），改用 `/tmp/kc-t0-atoms-w1/pool432c`。本车道按 §7.1-19 复制式
  纪律使用该池（只读 import 解析；唯一写入 = 经编排者明示的 patched `Nli.olean`
  cp 覆盖，原件有备份）。
- 主仓 tracked 文件零改动（`git status --porcelain` = 0 行）。
- 负结果存档：主池自回填路线在合并 lineages 时产生
  `unknown module prefix 'Wt0MatanData'` 型断裂（998df1ec 去重删 shim 后，kc-wave
  旧 lineage olean 的 import 名与主池新路径不互认）——后续车道勿再走
  fill_pool/closure 回填路（脚本留档 logs/fill_pool*.py 仅为证据）。

## 5. 落库后动作建议（编排者）

- 落库 commit 后 pq §1/§8 记账：SORRIED 462→460（T11 直挂支 −2），本 lane 交付。
- pool432c 中被我覆盖的 `Nli.olean` 可保留（= HEAD+本 patch 态），或用备份还原后
  由编排者按岛协议重编（本车道 patch 即其源）。
