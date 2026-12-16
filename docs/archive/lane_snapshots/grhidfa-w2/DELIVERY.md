# GRHIDFA W2 交付（章内小结含 MTMLSRF，PackingAuto3，2026-10-23）

## 状态
- 工作区 /tmp/p4pS（clone 自主仓 @365467c0；PA3 最后入仓 18e274ee）。
- 基线：PA3 1,034 行 / md5 898bae825ba60b45dbab653a41a2044b。
- 交付：PA3 2,023 行 / md5 1c47726d291dc5c1f6b3ce787ed4786d，**+989/−0 纯追加**
  （W1 区块尾 p3g_SUM_NUMSEG4 之后、`end Kepler.Text` 之前续插自有区块）。
- 终验：`source /tmp/kepler_build_lock.sh && lock_build nice -n 19 lake build
  Kepler.Text.PackingAuto3` 自然退出 **EXIT=0**（Build completed successfully,
  8687 jobs），0 error。
- PA3 文件级 bare sorry **9 → 9**（九大结论桩 :671-:720 原位未动；W2 不消费结论桩，
  与 WAVES 收益对账一致）。

## 件清单（7 正件 + 20 私有助手，全部真证、零新增 sorry）
新前缀 `p3h_*`，全部 public（私有助手 `p3h_sum_le_sum_of_subset` 等同文件可见）：

| # | 件 | HOL 锚 | 折算 | 证法一句话 |
|---|---|---|---|---|
| 1 | p3h_LXDEYBO | OXLZLEZ2.hl:403（=OXLZLEZ1.hl:142 concl；PA3:681 桩签名含 _hp） | 121 | 4cell 集 ss 上 spine 线性界 + gg3a/gg3b/qy 非负 + 5·0.0560305 > 0.0445813·2π（π<3.1416）反证 |
| 2 | p3h_MTMLSRF | OXLZLEZ2.hl:564（checkpoint 2a，九大件之首） | 510 | 取反结论后 S=1..nn 上六集划分（ss/sa/sb/saa/sbb/sab）+ 循环移位双对应（∑saa gg3a = ∑sa gg3a(i+1)、∑sbb gg3b = ∑sb gg3b(i-1)，映射 u i = if i = nn then 1 else i+1）+ real_model 12/13 行非负 ⇒ ∑₁..nn gg ≥ 0，与 periodic_sum 移位后的 hsum<0 矛盾 |
| 3 | p3h_WKR_COMPTED | OXLZLEZ2.hl:1100 | 95 | MTMLSRF 见证的三循环残基；card=2 用 azim<2.8 ×2 与 Σazim=2π>5.6 矛盾，card≥3 用 THREE_MOD_CONSECUTIVES |
| 4 | p3h_oxl6142 | OXLZLEZ2.hl:1195（=CHQSQEY_concl OXLZLEZ1.hl:135） | 30 | {i,j,k} 三元集 card 3 ≤ filter 4cell card |
| 5 | p3h_CHQSQEY | OXLZLEZ2.hl:1225（= oxl6142 别名） | 3 | 一行转发 |
| 6 | p3h_THREE_LE_CC_CARD | OXLZLEZ2.hl:1228（**W2 验收锚**） | 27 | size 4cell ≥ 3 且 filter ⊆ Icc，card Icc = card |
| 7 | p3h_UNPNFVW | OXLZLEZ2.hl:1322（W2 收官件） | 413 | sz=3：第四 4cell 残基强逼 card=3（qy 空）或 card=4（bool_prep 传 ¬qy(i+3)→恰一 qy 残基）；sz=4：qy 二元子集贡献 ≥2·0.606·0.008，4 个 4cell 权重 spine 界 ≥4a+b(2π−1.212)>0，与 hsum<0 矛盾 |

私有助手（同文件可见，W3 直接复用）：
- `p3h_sum_le_sum_of_subset`：HOL SUM_SUBSET_SIMPLE 的 Finset 版（子集和单调，差集非负）。
- `p3h_sum_const_real`：SUM_CONST（card • a = card * a）。
- `p3h_rm_*` ×15：cc_real_model_v11 的 33 合取之 1/2/3/4/5/6/7/12/13/14/18/26/27/28/29 逐条
  访问器（obtain 定位，替代 HOL ASM_SEARCH）。
- `p3h_bm_periodic_4cell`、`p3h_pf_qu`、`p3h_pf_qy`：bool_model/periodic_fn 周期性访问器。

## 三分类统计
- 机械可填（已填）：7/7 正件 + 18 助手全部闭合，`#print axioms` 全部
  `[propext, Classical.choice, Quot.sound]`（探针 /tmp/p4pS/axprobe.lean 实测七行）。
- 卡具名桥或外部锚：0。
- 疑似假陈述：0（七件陈述与 HOL/PA3 冻结桩逐前提一致；LXDEYBO 的 _hp 在 HOL 证明中
  同样未消费，照冻结签名保留）。

## 陈述问题
无新发现。两处编码注记（非问题）：
1. p3h_WKR_COMPTED 的 HOL 独立假设 `indSet = 0..cc_card_v11 cc - 1` 是纯缩写，
   Lean 版直接内联 `Finset.Icc 0 (cc_card_v11 cc - 1)`（docstring 已记）。
2. 数值常数全部走 PA3 既有 `a_spine5`/`b_spine5`/`cc_eps` 定义与 `p3g_PI_BOUNDS`
   （3.14159 < π < 3.1416）；关键不等式余量：LXDEYBO 5a−|b|·2π ≈ 3.93e-5 > 0、
   UNPNFVW 0.009696+4a−|b|(2π−1.212) ≈ 7.74e-3 > 0，norm_num 精确有理验证。

## 给 W3 的接口说明
1. **消费面**（WAVES §W3）：IPVICGW_C33 ← p3h_LXDEYBO + p3h_CHQSQEY；
   IPVICGW_C43_C44 ← p3h_CHQSQEY + p3h_LXDEYBO；UNIQUE_QY(2) ← p3h_UNPNFVW；
   EXISTS_QY_CARD5 / CC_CARD_LESS_THAN_5 ← p3h_LXDEYBO。全部 public 直接引。
2. **周期移位习语**：UNPNFVW/MTMLSRF 里的 `e_*_nn0/e_*_nn1` 重写
   （`have h := hp 0; rwa [Nat.zero_add] at h` / `have h := hp 1; rwa [Nat.add_comm] at h`）
   是 UNIQUE_QY 要用的模式；W2 未导出（证明内 have），W3 照抄三行即可。
3. **mod 论证习语**：本波实测本 toolchain 的 `Nat.modEq_iff_dvd' (h : a ≤ b)` 吃
   `a ≡ b [MOD n]`（即 `a % n = b % n`）方向——证 `n ∣ b - a` 时喂 `.mp (heq : a%n = b%n)`
   且 a ≤ b 由 omega 供；配 `Nat.le_of_dvd (0 < b - a)` 收 `n ≤ b - a`。
4. **Set→Finset 翻译纪律**（本波踩过的坑，W3 省时）：
   - `Finset.sum_sdiff h : ∑ (t\s) f + ∑ s f = ∑ t f`（方向与直觉相反）；
   - `Finset.eq_of_subset_of_card_le (h : s ⊆ t) (hcard : t.card ≤ s.card) : s = t`
     ——结论方向由 subset 决定，注意 .symm；
   - `mul_le_mul_of_nonpos_left/right`、`mul_lt_mul_of_neg_left/right` 的乘子位置
     （left=乘子在左）；
   - image 成员必须先 `rw [Finset.mem_image]` 才能匿名构造/rintro；
   - 巨物和的 linarith 原子必须预先同一化：先 `rw` 掉 Nat.cast（↑4 vs 4 不被
     linarith 折叠），card*常数的乘积必须先用 card 等式改写成数字。
5. **编译环境**：/tmp/p4pS 的 env-lean 与 lake build 一致性良好（本波所有修复都被
   两者同步暴露；终验必须 lake build）。

## 本波教训（供编排者 §6）
- 多段 python 拼接脚本曾把整个 lane 文件误当 chunk 变量再拼一次（文件翻倍）——
  已从翻倍副本完整恢复；拼接脚本必须对 chunk 与 lane 分开命名变量并断言行数增量。
- `Finset.card_Icc` 本 toolchain 不存在（W1 的 THREE_LE_CC_CARD 路线用
  `Icc 0 (n-1) = range n` + `Finset.card_range` 替代）。
- 环境注意：/tmp 车道克隆的 lake build 全量重跑 8687 jobs ≈ 6 分钟（锁内），正常。
