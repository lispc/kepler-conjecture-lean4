# DELIVERY — la2027-scout

基线 `1bd6a3fd`；主仓零写入、零构建；产出全在本目录。

## 交付清单
- `la2027-scout.md` — 侦察报告正本（清点对账 / 过时注记核实 / 逐条锚定分级 /
  枢纽件 / 三波方案 / 首发建议 / 未决问题）。
- `la2027-dep-map.tsv` — 14 条全量表（Lean 锚 / HOL 锚 / HOL 证明形态 /
  上游缺件 / 下游消费者 / 分级 / 波次 / 预估行数）。
- `PROGRESS.md` — 两次快照。

## 清点对账
e2e-reachability-map.tsv LA20–27 直源 **14 行 = triage :137-150 14 行**，
逐名对应零差（LA20×3、LA22×4、LA23×2、LA24×4、LA27×1；LA21/25/26 无直源）。
14 条现状全部 sorry。triage 行号全精确；唯一锚错误是 PROP_EQU_IS_SCS 行号
424→579 漂移（triage:137 与 LA20 NEEDS 同错）。

## 分级分布（D = 0）
| 级 | 条数 | 条目 |
|---|---|---|
| R 记录展开 | 3 | is_scs_3T1_p22、is_scs_3T5_p22、is_scs_3M1_p22（LA22:1668/1688/1703） |
| S 重写链/装配 | 4 | s_init_list_alt_p23、EAPGLE_p27、AQICLXA、FZIOTEF |
| M 真数学 | 4 | XWITCCN_CASE_3/4/5/6_IS_SCS_p24 |
| X 外部依赖 | 3 | SCS_6I1_BERAK_BY_CSTAB、OCBICBY_p22、LFLACKU_p23 |
| D 陈述SF候选 | 0 | ——（14 条陈述与 HOL 同形） |

## 关键结论（三条内）
1. **LA20 四处 NEEDS 过时确认并加码**：AQICLXA/FZIOTEF 的半箭头阻塞件
   YXIONXL3/PROP_EQU_IS_SCS 已证于 LA12(:1220/:579)，另有 PEDSLGV2(:2362)、
   MXQTIED(:1891) 也已证——mnt11「四 concl」实为三（RRCWNSJ/JCYFMRP/JLXFDMJ）；
   反向地，LA23 头注称 s_init_list_alt_p23「(proved)」实为 sorry。勿抄任何
   头注，以 git + 证明体现状为准。
2. **枢纽结构**：OEHDBEN(LA20:1480,已证) 恰等 3 个直源子件；EAPGLE 的
   ZITHLQN 八 CASE 在 LA25 全证、只差总装；AQICLXA_SLICE/FUNOUYH_SLICE
   被 QKNVMLB kit（LA1+LA35 全 sorry，HOL 10,699 行）挡住——**修正 bola1
   波 1 定位：LKGRQUI→AQICLXA/FUNOUYH 不是 W1 装配**。
3. **波次**：波 1（首发）= LA22 三 R 件 + s_init_list_alt_p23（≤550 行，
   e2e 直源 −4，红利 BKOSSGE_p16 半闭）；波 2 = XWITCCN×4（CASE_4 立模板）
   + EAPGLE/ZITHLQN 总装（−9）；波 3 = 三 X 件随 mnt11/terminal 银行合并
   立项 + AQICLXA/FZIOTEF 待 QKNVMLB。

## 首发波建议
下一编译窗首发**波 1 四件**（机械、零 mnt11、HOL 脚本完备）；窗口有裕量
加插 EAPGLE_p27（S 级总装，输入全✓）。
