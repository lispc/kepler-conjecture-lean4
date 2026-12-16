# DELIVERY — ztgmain-w2（ztgG_box5 (c) 路线 + NliBanksZTGIJCF4Dih 四箱收口）

## 0. 一句话

**`ztgG_box5` (c) 路线一轮成型**（逐叶 Jensen 链 + 32 条显式角点假设，零 defeq 爆炸）；
**`NliBanksZTGIJCF4Dih.lean` 四箱收口完成**：`ztg_dihY_1_1_0_0` / `0_1_1_0` / `0_1_0_1`
≥ 1.008、`ztg_dihY_0_0_1_1` ≥ 0.875 全部落地；**整文件 RC=0、0 error、143/143 声明
逐条 `#print axioms` 恰 `[propext, Classical.choice, Quot.sound]`、零 `sorry`**。

## 1. 交付物

| 文件 | 状态 | 内容 |
|---|---|---|
| `patch.diff` | ✅ 可落库 | 仅新文件 `lean/Kepler/NliBanksZTGIJCF4Dih.lean`（6199 行 / 508 KB；`git apply --check` 对主仓 HEAD `0234bfce` 通过 ✓，头部 `a/lean/… b/lean/…` ✓ §7.1-26） |
| `NliBanksZTGIJCF4Dih.lean` | ✅ RC=0 冻结 | 143 声明 = 128 vertex-line 证书 + 4 箱 `ztg_dihY_*` + 私有 `ztgG_box5` + 5 quad + 5 step |
| `b/gen2.py` | 工具 | 生成器（w1 `gen_dih.py` 的修复版，见 §3 勘误） |
| `logs/full7_RC0.log` | 证据 | 最终编译 RC=0 + 143 条 axioms 原文（`logs/axioms_143.txt` 为去折行清单） |
| `b/verify_math.py` / `feas.py` | 证据 | 5 条插值恒等式 exact 随机点验证 + 128 线 Bernstein 可行性（0 失败） |

编译实测：probe（machinery+box5）5.4 s / 5.9 GB；整文件 **179.8 s / 峰值 RSS 11.35 GB**，
单 lean、`nice -n 19`、LEAN_PATH farm 沿用 w1 模式。

## 2. `ztgG_box5` 的 (c) 路线形态（本单主攻件）

- **零 ztgG、零 ite、零 conjunction 投影**：box5 全部以展开形
  `4*x1*deltaX x1 … - q*(deltaX4 x1 …)^2` 陈述；32 条角点假设 `h_lllll … h_hhhhh`
  逐条**显式命名**（消灭 w1 路线 (a)/(b) 的 unification 爆炸面）。
- **每坐标一次性符号化**：`ztdih_quad2..6`（插值恒等式 `(b-a)*g(t) = (b-t)*g(a) +
  (t-a)*g(b) + 残差*(t-a)*(b-t)*(b-a)`，`unfold deltaX deltaX4; ring`）+
  `ztdih_step2..6`（min-步，纯 linarith + `le_of_mul_le_mul_left`）。
- **残差系数（deltaX 在 x4/x5/x6 与 x2/x3 也有二次项，w1 未见档案）**：
  j=2: `4x1·x5 + q·R2²`；j=3: `4x1·x6 + q·R3²`；j=4: `4x1²(1+q)`；
  j=5: `4x1·x2 + q·R5²`；j=6: `4x1·x3 + q·R6²`；R2=x1-x3+x5, R3=x1-x2+x6,
  R5=x1+x2-x6, R6=x1+x3-x5。已 exact 随机点验证（`b/verify_math.py`，60 点/坐标）。
- **31 步 Jensen 链**全 term-mode 显式应用（16 e5 + 8 e4 + 4 e3 + 2 e2 + final），
  每步 = `w` 显式 + `hw` 逐因子 `mul_nonneg` + `hid := ztdih_quadK …` + 两端事实。

## 3. 对 w1 交接包的勘误（DELIVERY §3/§5 与 gen_dih.py）

1. **箱角点修正（w1 的字面角点不可证）**：w1 用 regular 上角 6.0691（=2.46352²）
   与 critical 下角 6.0688 直接从 `mi_hminus_prop`（只有 1.2 ≤ hminus < 1.3）出发——
   2.46352 与 6.0691 均不可证。本单改用树内已证事实：
   **`Kepler.NliBanks7.hminus_ge_123175`（1.23175 ≤ hminus ⇒ critical 下角 6.0688 可证）**
   与 **`mi_hminus_lt_h0`（hminus < h0 = 1.26 ⇒ regular 上角 6.3504 = 4·1.26² 可证）**。
   ZTGDihKit 的 import 闭包已含 NliBanks7（经 NliBanks8），**零新 import** ✓。
2. **修好的数值面**：整箱 exact 扫描在修正角点下仍全过（trio 最坏线 +1218.2、
   `0011` +45.9——比 w1 的 +684.5 薄但为正）；128/128 线单端 Bernstein 证书可行
   （lo 端 94 + hi 端 6，见 `b/feas.py` / `verify_math.py`）。
3. **w1 gen_dih.py 的 hi 端 bug**：其线模板 `hd : 0 ≤ x1 - E` 只对 lo 端成立
   （hi 端须 `E - x1`），而新箱需要 6 条 hi 端线——模板已改 sgn-aware。
4. **w1 组装块的三处 latent bug**（WIP 未编译故未暴露）：`deltaY (y1*y1) …`
   （应为 `deltaY y1 … y6`，与 Kit A 签名逐字对齐）；`mi_hminus_prop.2.2` 当下界用
   （那是 marchalQuartic 等式，应为 `.1`/hminus_ge_123175）；`h2h`/`mi_hminus_prop`
   推 `y ≤ 2.46352`（不可证，改 2.52 = 2×1.26）。
5. **ERRATA（w1 attempt 25 教训的落实）**：本轮 axioms 探针 = 143 条逐条打印、
   程序化去折行解析（`logs/axioms_143.txt`），无截断。

## 4. 双检验收（编排者可直接复核）

```
$ cd /tmp/ztgmain-w2 && LEAN_PATH=$(cat leanpath.txt) nice -n 19 lean \
    -o lp/Kepler/NliBanksZTGIJCF4Dih.olean lean/Kepler/NliBanksZTGIJCF4Dih.lean
RC=0；grep -c " error: " = 0；grep -c "declaration uses" = 0
$ #print axioms 四箱（原文，全文件 143 条逐条见 logs/axioms_143.txt）
'Kepler.NliBanksZTGIJCF4Dih.ztg_dihY_1_1_0_0' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.NliBanksZTGIJCF4Dih.ztg_dihY_0_1_1_0' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.NliBanksZTGIJCF4Dih.ztg_dihY_0_1_0_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.NliBanksZTGIJCF4Dih.ztg_dihY_0_0_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
```
私有件（ztgG_box5、ztdih_quad2..6、ztdih_step2..6、128 条 ztgline）亦全标准三。

## 5. 已知留痕（非债）

- 1 条 linter warning：box5 的 `ha4` 未被引用（quad4 的残差 `4x1²(1+q)` 确实不含
  a4——数学正确，仅为美学；改名属表述变化，留编排者裁量）。
- `0011` 箱的 Bernstein 薄证（最坏线 +45.9）：Exact 算术 + 区间扫描已核，无精度风险；
  若后续要在 `0011` 上加紧度，需先收紧 hminus 上界（h0 = 1.26 是当前树内最优）。

## 6. 合规声明

- 零 `sorry`/`axiom`/`admit`/`native_decide`（探针副本也无；143/143 标准三 ✓）；
- 陈述零改动：`ZTGDihKit`/`ztgF`/`ztgG`/`deltaX`/`deltaX4` 等共享声明一字未动；
- 主仓 tracked 零改动（`git status --porcelain` 空 ✓ HEAD `0234bfce`）；
- 单 lean、`nice -n 19`、自锁纪律（发编译前 guard：lean ≤ 2 ∧ RSS ≤ 20 GB ∧ pressure < 2，
  每轮均 GO）；新 import 零（NliBanks7 经 ZTGDihKit 闭包可达）。

## 7. 下一车道

- γ4 侧（Kit B）与 Assembly 接线（`ztg_of_global_bounds` 消费 `dihY ≥ 1.008/0.875`
  + `γ4 ≥ 0.05/0.065`）按原工单 gating 等编排者/用户裁决。
