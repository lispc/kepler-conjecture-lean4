# DELIVERY — fat1-g3-exact-w1（2026-11-19）

## 一句话结论

**G3 的「1e−15 数值临界」被证明是双重假象**：(i) w2 审计归因的精确锚失败
−5.15e−5 实为 `g3_compare.py` 被 60-dps 舍入伪影（−7.8e−62 < 0）误导、误选了
'b'（下界型）变体；精确锚下的 'a' 变体是有效上界，只是在切点**结构性触零**；
(ii) 真正稳健的替代分解是**交错 Taylor 精确界**（Flyspeck `atn.hl`
`atn_poly_bound` 同思路，积分余项版）：已交付一条 205 行通用 Lean 引理
（`∀ m, ∀ t ≤ 0, arctan t ≤ S_{2m+1}(t)`）+ G3 的 m=9 显示实例，
RC=0 / 0 error / axioms 恰标准三，**不需要任何锚点、端点 arctan 夹逼或误差预算**。

## 研究问题回答

问题：能否以精确有理锚、真实 t̂ enclosure 与稳健代数估计证明 G3？

回答：**有理锚根本不需要**。`S_{2m+1}` 界对一切 `t ≤ 0` 精确成立
（余项 `R_{2m+1}(−t) = ∫₀^{−t} u^{4m+4}/(1+u²) du ≥ 0`），系数全有理。
w2 锚区间机制的原始动机是 Hermite 包络只在 `[A,B]` 上被验证；
换成交错界后，证书在全负半轴有效，`t̂` 的区间 enclosure 不再是证书义务，
只作为最终 G 正性区间求值的策略输入。依赖链严格变短：
证书（本车道已落）∥ t̂ 方向/夹逼（树内 `g4v_div_sqrt_pos_mem/neg_mem` 形）∥
G 正性 checkPos（Phase-1 ③，未闭合）。

## 对 w2 审计的勘误（机器证据）

`logs/g3_instr.log`：`grid-min ea-atan = -7.77876909732642713393008e-62 < 0` 触发
`eu = eb`，于是 `extendedAnchorMin = −5.15e−5` 是 **'b' 变体**的值
（与 rounded-minB 同型同值）。在 80/60 dps 下对精确锚
`[-0.8111116604, -0.6138423651]` 直接扫描：'a' 变体 `min(u−atan) = 0.0`
（切点触零，Hermite 三次插值亦同）。故：
- 「精确锚失败」≠ 该组不可救，是脚本在浮点噪声下选错了变体；
- 但「rounded 1e−6 锚 minA = +1.4e−15」**也不是**可消费余量——包络在切点
  处 gap 结构性为 0，任何需要严格正商的 SOS/符号隔离证书都会在切点卡死。
  两个方向的 1e±15 数字都是包络族的人造产物，与不等式真实余量无关。

## 精确证明（Lean pilot，主仓候选）

新文件 `lean/Kepler/Text/NliQitnpea12ArctanSeries.lean`（205 行，`patch.diff`，
`git apply --check` PASS，双侧 `a/lean/... b/lean/...`）：

- `nliq12_arctan_le_alt_series_neg (m : ℕ) (t : ℝ) (ht : t ≤ 0)`：
  `arctan t ≤ ∑ i ∈ range(2m+2), (-1)ⁱ t^{2i+1}/(2i+1)`。
  证明：`(arctan − S)' = t^{4m+4}/(1+t²) ≥ 0`（几何级数归纳 +
  `deriv_fun_sum`/`deriv_pow_field`），FTC（`integral_deriv_eq_sub'`）。
- `nliq12_g3_arctan_le_S39`：m = 9 的显示 degree-39 形（G3 消费形）。
- `nliq12_g3_arctan_le_S39_of_mem`：带 `t̂ ∈ [-811112/10⁶, -613842/10⁶]`
  有理括号假设的消费形（括号是 w2 的 1e−6 锚；留此形以便下游插入
  未来 enclosure 引理，界本身不依赖括号）。
- 消费探针 `example` 实例化 of_mem 形。

验证（`logs/compile_final.log`，锁内 `nice -n 19 lake env lean`）：
RC=0、0 error、`#print axioms` 三条均恰 `[propext, Classical.choice, Quot.sound]`。

性质：m=1 即 w2 已验收的 `nliq12_arctan_le_t7_neg`（本引理是它的 m-推广；
正半侧 T5 = 偶数截断同族，可后续一并统一，本车道不动已验收件）。

## 数值 ESTIMATE（导航，非证书）

- `scripts/alt_margin.py` + `logs/alt_margin.log`：G3 bracket 上
  dense-min(S₁₉ − atan) ≈ +3.7e−11 ≥ 0；余项界 `R₁₉ ≤ x_hi⁴¹/41 = 4.57e−6`，
  ×|cs|max 1.9314 ≈ 8.8e−6（这只是余量记录——界是精确的，不消耗预算）。
  另给出每组最省 m 表（G3 甚至 m=5 就够）。
- `scripts/bBplus_spot.py` + `logs/bBplus_spot.log`（用 ERRATA-1 **修正后**
  系数 `cs' = 2·C_SOL + C_MUL·lmfun(y_a/2)` + 常数 `8mm1 + (π/2)Σcs'`，
  对 `gamma4fgcy` 重建到 1e−61）：两半区 n=4 网格
  **min G ≈ 0.0798**（阈值 0.0114，7× 余量），slack γ4−G ≥ +7e−4 全网格非负。
  ⇒ 整个 bB± 的精确下界装配在数值上活着，G3 不再是特判。
- 注：`m12_reco.py`/`g3_compare.py` 里的 `cs = 2*C_SOL + coeff_dih` 是
  **ERRATA-1 未修的旧口径**（多计一个 C_SOL），任何后续使用者须用修正口径
  （见 `logs/bBplus_spot.log` 与 w2 REPAIRED_LEDGER §6.1）。

## 已考虑否证的路线

1. **Hermite（二次 'a'/'b' 或三次）+ 锚点**：否证为证书路线——切点/端点
   结构性触零（gap≡0），无严格正余量；三次 Hermite 虽由 `f⁗<0` 自动为上界，
   但系数含 atan(A)/atan(B) 无理数，需端点夹逼，严格劣于 S₁₉。弃。
2. **r5 朴素 enclosure 扩叶**：w2 已证 6001 叶后仍负，本车道未重开。
3. **1e3–1e4 叶一阶 Taylor 农场**：未验证估计，本车道无授权量产，不进入。

## 未闭合义务（本车道未承包）

- G(y) = s_lo(Δ)/12 + 8mm1 + (π/2)Σcs_g + Σ cs_g·S₁₉(t̂_g) 的
  **checkPos/IExpr 正性**（Phase-1 ③；唯一 √ 节点 + 19 次多项式合成，
  朴素区间法在 w2 r5 已示警，需好结构或细分——这是下一个 pilot）。
- t_g ≤ t̂_g 方向件的正式化消费（树内 `g4v_div_sqrt_pos_mem/neg_mem`）。
- slab/Δ>0 多项式件、覆盖引理、Assembly 接线、bank 其余组。
- S₁₉ 的**显式式**在下游 IExpr 里的注册（可用同一生成器从 Σ 形展开）。

## 跨车道协调（只记录，不要求改向）

ORCHESTRATOR_NOTE（2026-11-19）：并行 B 车道数值发现 QITNPEA1 六族并盒
min γ4 ≈ 0.016989，候选共享下界 γ4 ≥ 23/2000 = 0.0115，可服务 1_2 主支
（需 γ4 > 0.0114）。若将来重启 fat1 bank，先比较「共享下界路线」与
「G3/S₁₉ 单盒路线」的形式化成本，避免重复量产。本车道的 S₁₉ 证书层
与共享下界路线不冲突：前者给出逐实例精确证书，后者若成可整体替代。

## 纪律自查

主仓 tracked 零改动（`git status` 与本车道无关的 docs 修改均为前置状态）；
无 axiom/sorry/admit/native_decide（含 /tmp 探针）；锁 + 护栏全程使用；
单件 205 行 < 450；未跑 lake build/auto_gate/地图仪器；未 commit/push。

## 可重启入口

1. 落库 patch.diff → 模块级 build → 岛协议 → 编排者亲跑 `#print axioms`。
2. Phase-1 下一步：G 的 checkPos pilot（本快照 `bBplus_spot.py` 是数值预演）。
3. 若改走共享下界路线：本引理仍可用于盒内 atan 项（或完全不用）。
