# DELIVERY — `nli-unknown-w3`（三条 per-decl 银行真证）

日期：2026-11-05。结果：**三条全部 DONE**（无 GAP、无 `sorry`/`axiom`/`native_decide`）。

## 0. 落库方式

新模块（4 个，均 `-o .lake/build/lib/lean/Kepler/<Name>.olean` 编过）：

| 文件 | 行数 | 内容 |
|---|---|---|
| `lean/Kepler/NliBanks5.lean` | 434 | 宽盒（`x3 ≥ 4`）`H_mono` 6 条、`dX_box_ge_wide`（≥50）、`nliRestMKFKQWUhalfwt`、`nliRestZTGIJCF4_0_1_1_1` |
| `lean/Kepler/NliBanks6.lean` | 378 | `gckbP` 定义 + 32 条顶点线 Bernstein 证书 |
| `lean/Kepler/NliBanks7.lean` | 317 | `hminus ≥ 1.23175`、`tan 0.606 < 0.6936`、`gckbP` 在 `x2…x6` 的凹性 5 条 |
| `lean/Kepler/NliBanks8.lean` | 342 | `gckbP > 0`（凹性归约 32 顶点）、`dihXf` 分支引理 3 条、`nliRestGCKBQEA` |

`patch.diff`：Assembly 仅 +2 行 import（`NliBanks5`/`NliBanks8`）+ 3 行转发
（`nliRestMKFKQWUhalfwt`、`nliRestZTGIJCF4_0_1_1_1`、`nliRestGCKBQEA`），
陈述逐字未动；`git apply --check` 通过。

## 1. 逐条结论

1. **`nliRestZTGIJCF4_0_1_1_1` DONE**（`Kepler.NliBanks5`）。W2 卡点
   `H_mono` 的 `x3 ≥ 5.76` 分支已消除：`x3−5.76 = (x3−4) − 1.76`，常数
   `14.08 = 8·1.76`、`3.52 = 2·1.76` 精确吸收，宽盒 `x3 ≥ 4` 上 `H` 仍逐轴单调。
   角点 `H(6.0650528,4,4,6.0650528,6.0650528,6.0650528) = 69.1892823686`，证 `69 ≤`。
2. **`nliRestMKFKQWUhalfwt` DONE**（`Kepler.NliBanks5`）。角点
   `H(6.0650528,7.02674064,4,6.0650528,4,4) = 8.85524589658`，证 `8 ≤`；
   `deltaX ≥ 50`（宽盒 64 角点 `norm_num`）。
3. **`nliRestGCKBQEA` DONE**（`Kepler.NliBanks6/7/8`）。路线：
   - `hminus ≥ 1.23175`（W2 证书形状加固；真根 1.2317544，余量 4.4e-6）⇒
     `x1 = y1² ≥ 4·1.23175² = 6.06883225`；
   - `tan(0.606) < 0.6936`：`0.606 = 4·0.1515`，`Real.sin_bound`/`Real.cos_bound`
     给 `tan 0.1515 ≤ 0.1527`，四倍角公式后三次 Bernstein 夹逼；
   - `gckbP = 4·x1·Delta − 0.6936²·Delta4² > 0` 于盒上：`gckbP` 对 `x2…x6`
     严格凹（二阶导 `−A_k`，`A_k ≥ 200`），凹性归约到 32 条顶点线；每条线
     `gckbP = P(end) + d·Q(d)`，三次 `Q` 的 Bernstein 控制点全正（最小 ≈498）；
     全局最小 `P = 0.0355810165` 在顶点 `(4,8,4,4,8)`、`x1 = 6.06883225`；
   - 分支：`Delta4 < 0 ⇒ dihY > pi/2`；`0 ≤ Delta4 ≤ X ⇒ dihY ≥ pi/4`；
     `X < Delta4 ⇒ dihY = arctan(X/Delta4) > arctan(0.6936) > 0.606`
     （`tan 0.606 < 0.6936 < X/Delta4`）。

## 2. Axioms（实测）

三条均仅 `[propext, Classical.choice, Quot.sound]`（无 `sorryAx`）：

```
'Kepler.NliBanks5.nliRestMKFKQWUhalfwt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.NliBanks5.nliRestZTGIJCF4_0_1_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.NliBanks8.nliRestGCKBQEA' depends on axioms: [propext, Classical.choice, Quot.sound]
```

另：`ForwardCheck.log` 用 Assembly 同型转发语句复核三条类型（同样公理集）。

## 3. RC / 墙钟 / 行数

单文件 `nice -n 19 lake env lean -R /tmp/nliunk3 … -o …`，全部 RC=0：

| 模块 | 墙钟 | 备注 |
|---|---|---|
| NliBanks5 | 15.7 s | 含 6 条宽 `H_mono` + 2 目标 + `#print axioms` |
| NliBanks6 | 11.5 s | 32 条顶点线 |
| NliBanks7 | 9.9 s | hminus 加固 + tan + 凹性 |
| NliBanks8 | 7.6 s | 归约 + 分支 + 终定理 |

## 4. sorry 净变化

- `patch.diff`：Assembly `sorry` **−3**（1669/1735/1797 三行，行号为当前工作树）。
- 新模块：`sorry`/`axiom`/`admit`/`native_decide` **0**。

## 5. 下一波起手点

- `Assembly` 落 `patch.diff` 后，`nliPackNonlinearRest` 的 62 枚组件中这 3 枚即闭合；
  剩余 59 枚中 `nliRestMKFKQWU`/`ZTGIJCF4_1_*` 等已在 `NliBanks3/4` 在库。
- 若后续要更强的 `hminus` 包络（如 `1.2317544`），把
  `NliBanks7.marchalQuartic_lt_lmfun_123175` 的 `1.23175` 改成目标值即可复用；
  本波已验证该证书形状在 `1.23175`（根外 4.4e-6）仍可 `nlinarith` 过。
