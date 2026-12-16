# DELIVERY — ztg-joint6-sign-pilot-w1（UNRESOLVED；主目标 0/2，辅助恒等式 4/4）

日期 2026-11-20。车道 `/tmp/ztg-joint6-sign-pilot-w1/`，快照同名。起点 HEAD
`25dc8ca3e710bc69ead8c77cbd3ed0de57dd5fa2`；收线时主仓已前进至
`d2bf953c45347747fd6143c295f0aba1c5100662`，再次 `git apply --check` 仍 PASS。

## 0. 判词

**两条主目标均未闭合，不具备任何 `SORRIED` 减件或 Assembly 接线条件。** 本次真实成果是
y1 主槽与 y2 非主槽二阶导的两条紧凑恒等式，以及对应的正分母分子符号桥，共四条定理。
它们都独立 RC=0、error=0、公理恰标准三。没有创建两条主目标的占位声明，没有用假设、
采样、FD、float64 或假定理补洞。

- y1 左片：`ztgDMainSecond_y1 … (-1/(h0-1)) ≤ 0` **未证**，不能直接消费
  `ztg_concave_y1_left_of_nonpos`。
- y2 全片：`ztgDMainSecond_y2 … (-1/(h0-1)) ≤ 0` **未证**，不能直接消费
  `ztg_concave_y2_whole_of_nonpos`。
- 主目标证书数 **0**，R1 正式片切/叶数 **0**。没有 Assembly 改动，没有宣称 SORRIED −1。
- 未新增 axiom/sorry/admit/native_decide，未改既有定义/陈述，未触碰 certtm、585 或其它 hold。

## 1. 已真实完成的精确辅助件

新模块 `lean/Kepler/Text/ZTGJoint0000SignPilot.lean`（快照根目录同名文件），149 行。

记 `D = deltaX x₁…x₆`、`U = upsX x₁ x₂ x₆`、`V = upsX x₁ x₃ x₅`，其中 `xᵢ = yᵢ²`。

1. `ztgDihY2_y2_compact`：
   `ztgDihY2_y2 = 2*y₁*√D*N₂/(D²*U²)`，其中 `N₂ = ztgSignN2` 是显式低次多项式
   （不再把原始商式通分成旧探针的高次 `N,D`）。
2. `ztgDihY2_y2_nonpos_of_signN2`：在 `y₁>0`、`D>0`、`U>0` 下，`N₂≤0` 推出原二阶导非正。
3. `ztgDihY2_y1_compact`：
   `ztgDihY2_y1 = √D*N₁/(2*y₁*D²*U²*V²)`，`N₁ = ztgSignN1` 为显式多项式。
4. `ztgDihY2_y1_nonpos_of_signN1`：在正性前提下，`N₁≤0` 推出原二阶导非正。

这些是**单个二面角项**的符号入口，不是六项 `ztgDMainSecond` 的全盒符号证书。
全部证明只使用商式代数、`Real.sq_sqrt` 与正性，未使用任何数值探针作为证明输入。

## 2. 两片的精确路线与止损点

### y1 左片

- 紧凑分子路线已落到 `N₁` 及其符号桥。
- 选路探针显示去掉棱二阶项后的核心在五个基坐标上呈固定方向，且粗上界替换保留负余量；
  但这些单调性只有采样/差分证据，**没有三阶符号证书，不能用于正式覆盖**。
- 旧 `N,D` 的 1-D Bernstein 方向探针经统一次数和固定点归一化后，y4 的 319 个系数方向统一，
  其余四个非主短坐标的系数均出现混合。故不能声称全基坐标角点归约。

### y2 全片

- 紧凑分子路线已落到 `N₂` 及其符号桥。
- 核心方向探针在 y3 的一处片端、y6 的另一处片端出现混合；粗上界替换在选路网格上比零高约
  `0.01077`，说明需要更紧的精确界或 R1 片切，不能把粗界当成证明。
- 尚未得到覆盖全盒的分子符号/区间证书，故未消费 `of_nonpos`。

### 三轮结构止损

1. 旧高次 `N,D` 的裸单调性及归一化 Bernstein 系数角点路线不成立（归一化日志为准；初版次数
   对齐和裸尺度比较已作废，不作为数学反例）。
2. 紧凑原式的朴素区间上界整盒达 `10^5` 量级；有界中点探针两片均 **0/64** 子盒闭合。
   因此朴素区间不是可用路线，未继续细分或启动农场。
3. 核心角点/单调路线只有数值方向证据；树内 `MonoCorner/MonoTree` 需要新的导数符号证书，
   其现成组装又依赖 hold 中 CertTM。没有合法的三阶证书供给，停止，不以三点采样覆盖。

没有发现精确反例；本轮是**未决**，不是命题为假。

## 3. 编译与公理证据

| 项目 | RC/error | 墙钟 | 峰值 RSS | 结果 |
|---|---|---:|---:|---|
| 签名探针 | 0 / 0 | 12.59 s | 5,579,849,728 B | 实际签名、of_nonpos 接口确认 |
| `ZTGJoint0000SignPilot.lean`（attempt7） | 0 / 0 | 5.29 s | 5,829,296,128 B | 4/4 恰标准三；2 个 unused-simp warnings |

最终公理输出原文：

```text
'Kepler.Text.ztgDihY2_y2_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.ztgDihY2_y2_nonpos_of_signN2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.ztgDihY2_y1_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.ztgDihY2_y1_nonpos_of_signN1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

由于主目标未证，没有其 `#print axioms` 输出；不得把上述辅助定理的输出冒充主目标验收。

## 4. 复制到其余五片的真实差异

- **y1 右片**：同一主槽代数可复用，但 `L=0` 改变交叉项，区间改为 `(2.52,2hplus)`；本次未证明
  右支符号，不能仅替换常数就宣称完成。
- **y3/y5/y6**：与 y2 有置换对称性，但需分别建立 `N₃/N₅/N₆` 或通用非主槽引理，并证明
  `ztgBox`/`deltaY`/`upsX` 的置换适配。本 patch 没有这些适配，也没有全盒符号证书。
- **y4**：分母和链式形态不同；选路中得到 `2*y₁*√D*(D+x₄*g4sP44)/D²`，但本 patch 未将其
  形式化，不能把它与 `N₂` 混用。
- 因而下一道闸不是 Assembly，而是先完成剩余槽的紧凑恒等式及**整段 `ztgDMainSecond` 的
  精确符号证书**（必要的少量 R1 覆盖须逐盒证明）。每条主目标独立 RC=0 + 标准三后，才可
  消费对应 `of_nonpos`；七条全闭前不接 Assembly。

## 5. 原版考古与探针边界

`reference/flyspeck/text_formalization/nonlinear/ineq.hl:487-493` 对该族只有
`Cfsqp/Flypaper/Xconvert/Penalty/Branching/Split` 外部验证标签，没有可移植的凹性定理；
`reference/afp-flyspeck-tame` 同对象检索零命中。未照抄不存在的结果。

`compact_probe`、`route_probe`、`coarse_probe`、区间和方向脚本仅用于选路/发现公式错误，
不是 Lean 证据。完整脚本、日志和失败编译均保留在快照。

## 6. patch 与交付边界

- `patch.diff`：仅新增 `ZTGJoint0000SignPilot.lean`，155 diff 行，双侧 `a/lean`、`b/lean` 头。
- 起点及收线 HEAD 上 `git apply --check` 均 PASS；空 scratch 应用后 `cmp` 得 `PATCH_VERIFY_OK`。
- 主仓 tracked 零改动，`.lake` 只读，island `find stage -type l | wc -l = 0`；未 commit/push。
- 主仓其它车道的 untracked 文件未触碰。没有 lake build、auto_gate、地图、农场或超时设置。
