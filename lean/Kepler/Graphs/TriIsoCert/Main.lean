/-
Auto-generated top-level Iso-DAG assembly for p=0 (5 shards, 89 roots, 4115 splits).
Zero `sorry`, zero `native_decide`, pure Standard Three.
-/
import Kepler.Graphs.ProdCert.Sound
import Kepler.Graphs.TriIsoCert.Roots
import Kepler.Graphs.TriIsoCert.S000
import Kepler.Graphs.TriIsoCert.S001
import Kepler.Graphs.TriIsoCert.S002
import Kepler.Graphs.TriIsoCert.S003
import Kepler.Graphs.TriIsoCert.S004

namespace Kepler.Graphs.TriIsoCert
open Kepler.Graphs Kepler.Graphs.KernCert Kepler.Graphs.IsoDag Kepler.Graphs.ProdCert Kepler.Graphs.TriIsoCert.Roots

private theorem arch_subset_Archive : ∀ a ∈ TriData, a ∈ Archive := fun _ ha =>
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ha))

private theorem safe_0 : CachedSafe 0 (unpackGraph pg_0) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_0] at h)
    S000.valid_0 S000.ok_0

private theorem safe_1 : CachedSafe 0 (unpackGraph pg_1) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_1] at h)
    S000.valid_1 S000.ok_1

private theorem safe_2 : CachedSafe 0 (unpackGraph pg_2) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_2] at h)
    S000.valid_2 S000.ok_2

private theorem safe_3 : CachedSafe 0 (unpackGraph pg_3) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S004.seeds_3, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl
        · exact safe_2
    )
    S004.valid_3 S004.ok_3

private theorem safe_4 : CachedSafe 0 (unpackGraph pg_4) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_4] at h)
    S000.valid_4 S000.ok_4

private theorem safe_5 : CachedSafe 0 (unpackGraph pg_5) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S004.seeds_5, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · exact safe_1
        · exact safe_3
        · exact safe_4
    )
    S004.valid_5 S004.ok_5

private theorem safe_6 : CachedSafe 0 (unpackGraph pg_6) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_6] at h)
    S000.valid_6 S000.ok_6

private theorem safe_7 : CachedSafe 0 (unpackGraph pg_7) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S004.seeds_7, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl
        · exact safe_2
    )
    S004.valid_7 S004.ok_7

private theorem safe_8 : CachedSafe 0 (unpackGraph pg_8) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_8] at h)
    S000.valid_8 S000.ok_8

private theorem safe_9 : CachedSafe 0 (unpackGraph pg_9) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S004.seeds_9, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact safe_5
        · exact safe_6
        · exact safe_7
        · exact safe_8
    )
    S004.valid_9 S004.ok_9

private theorem safe_10 : CachedSafe 0 (unpackGraph pg_10) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_10] at h)
    S000.valid_10 S000.ok_10

private theorem safe_11 : CachedSafe 0 (unpackGraph pg_11) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_11] at h)
    S000.valid_11 S000.ok_11

private theorem safe_12 : CachedSafe 0 (unpackGraph pg_12) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_12] at h)
    S000.valid_12 S000.ok_12

private theorem safe_13 : CachedSafe 0 (unpackGraph pg_13) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S004.seeds_13, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · exact safe_10
        · exact safe_3
        · exact safe_12
    )
    S004.valid_13 S004.ok_13

private theorem safe_14 : CachedSafe 0 (unpackGraph pg_14) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S004.seeds_14, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl
        · exact safe_12
    )
    S004.valid_14 S004.ok_14

private theorem safe_15 : CachedSafe 0 (unpackGraph pg_15) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S004.seeds_15, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · exact safe_11
        · exact safe_7
        · exact safe_14
    )
    S004.valid_15 S004.ok_15

private theorem safe_16 : CachedSafe 0 (unpackGraph pg_16) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S004.seeds_16, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl
        · exact safe_10
        · exact safe_11
        · exact safe_0
        · exact safe_13
        · exact safe_15
    )
    S004.valid_16 S004.ok_16

private theorem safe_17 : CachedSafe 0 (unpackGraph pg_17) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S004.seeds_17, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact safe_4
        · exact safe_8
    )
    S004.valid_17 S004.ok_17

private theorem safe_18 : CachedSafe 0 (unpackGraph pg_18) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_18] at h)
    S000.valid_18 S000.ok_18

private theorem safe_19 : CachedSafe 0 (unpackGraph pg_19) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_19] at h)
    S000.valid_19 S000.ok_19

private theorem safe_20 : CachedSafe 0 (unpackGraph pg_20) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_20] at h)
    S000.valid_20 S000.ok_20

private theorem safe_21 : CachedSafe 0 (unpackGraph pg_21) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_21] at h)
    S000.valid_21 S000.ok_21

private theorem safe_22 : CachedSafe 0 (unpackGraph pg_22) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S002.seeds_22, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl
        · exact safe_21
    )
    S002.valid_22 S002.ok_22

private theorem safe_23 : CachedSafe 0 (unpackGraph pg_23) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_23] at h)
    S000.valid_23 S000.ok_23

private theorem safe_24 : CachedSafe 0 (unpackGraph pg_24) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S003.seeds_24, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact safe_20
        · exact safe_22
        · exact safe_23
        · exact safe_21
    )
    S003.valid_24 S003.ok_24

private theorem safe_25 : CachedSafe 0 (unpackGraph pg_25) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_25] at h)
    S000.valid_25 S000.ok_25

private theorem safe_26 : CachedSafe 0 (unpackGraph pg_26) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S003.seeds_26, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact safe_1
        · exact safe_5
        · exact safe_3
        · exact safe_18
        · exact safe_19
        · exact safe_4
        · exact safe_24
        · exact safe_25
    )
    S003.valid_26 S003.ok_26

private theorem safe_27 : CachedSafe 0 (unpackGraph pg_27) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_27] at h)
    S000.valid_27 S000.ok_27

private theorem safe_28 : CachedSafe 0 (unpackGraph pg_28) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_28] at h)
    S000.valid_28 S000.ok_28

private theorem safe_29 : CachedSafe 0 (unpackGraph pg_29) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S002.seeds_29, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact safe_24
        · exact safe_28
    )
    S002.valid_29 S002.ok_29

private theorem safe_30 : CachedSafe 0 (unpackGraph pg_30) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_30] at h)
    S000.valid_30 S000.ok_30

private theorem safe_31 : CachedSafe 0 (unpackGraph pg_31) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S003.seeds_31, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact safe_6
        · exact safe_13
        · exact safe_7
        · exact safe_18
        · exact safe_27
        · exact safe_8
        · exact safe_29
        · exact safe_25
        · exact safe_30
    )
    S003.valid_31 S003.ok_31

private theorem safe_32 : CachedSafe 0 (unpackGraph pg_32) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S003.seeds_32, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · exact safe_4
        · exact safe_19
        · exact safe_25
    )
    S003.valid_32 S003.ok_32

private theorem safe_33 : CachedSafe 0 (unpackGraph pg_33) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S004.seeds_33, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact safe_9
        · exact safe_26
        · exact safe_31
        · exact safe_32
    )
    S004.valid_33 S004.ok_33

private theorem safe_34 : CachedSafe 0 (unpackGraph pg_34) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S003.seeds_34, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl
        · exact safe_11
        · exact safe_7
        · exact safe_15
        · exact safe_14
        · exact safe_29
        · exact safe_28
    )
    S003.valid_34 S003.ok_34

private theorem safe_35 : CachedSafe 0 (unpackGraph pg_35) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S001.seeds_35, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · exact safe_8
        · exact safe_25
        · exact safe_30
    )
    S001.valid_35 S001.ok_35

private theorem safe_36 : CachedSafe 0 (unpackGraph pg_36) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S003.seeds_36, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl
        · exact safe_16
        · exact safe_0
        · exact safe_31
        · exact safe_34
        · exact safe_35
    )
    S003.valid_36 S003.ok_36

private theorem safe_37 : CachedSafe 0 (unpackGraph pg_37) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_37] at h)
    S000.valid_37 S000.ok_37

private theorem safe_38 : CachedSafe 0 (unpackGraph pg_38) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S003.seeds_38, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact safe_17
        · exact safe_32
        · exact safe_35
        · exact safe_37
    )
    S003.valid_38 S003.ok_38

private theorem safe_39 : CachedSafe 0 (unpackGraph pg_39) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S003.seeds_39, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact safe_0
        · exact safe_9
        · exact safe_16
        · exact safe_17
        · exact safe_33
        · exact safe_36
        · exact safe_38
    )
    S003.valid_39 S003.ok_39

private theorem safe_40 : CachedSafe 0 (unpackGraph pg_40) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_40] at h)
    S000.valid_40 S000.ok_40

private theorem safe_41 : CachedSafe 0 (unpackGraph pg_41) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_41] at h)
    S000.valid_41 S000.ok_41

private theorem safe_42 : CachedSafe 0 (unpackGraph pg_42) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S004.seeds_42, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl
        · exact safe_41
    )
    S004.valid_42 S004.ok_42

private theorem safe_43 : CachedSafe 0 (unpackGraph pg_43) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_43] at h)
    S000.valid_43 S000.ok_43

private theorem safe_44 : CachedSafe 0 (unpackGraph pg_44) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_44] at h)
    S000.valid_44 S000.ok_44

private theorem safe_45 : CachedSafe 0 (unpackGraph pg_45) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_45] at h)
    S000.valid_45 S000.ok_45

private theorem safe_46 : CachedSafe 0 (unpackGraph pg_46) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_46] at h)
    S000.valid_46 S000.ok_46

private theorem safe_47 : CachedSafe 0 (unpackGraph pg_47) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S002.seeds_47, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl
        · exact safe_46
    )
    S002.valid_47 S002.ok_47

private theorem safe_48 : CachedSafe 0 (unpackGraph pg_48) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_48] at h)
    S000.valid_48 S000.ok_48

private theorem safe_49 : CachedSafe 0 (unpackGraph pg_49) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_49] at h)
    S000.valid_49 S000.ok_49

private theorem safe_50 : CachedSafe 0 (unpackGraph pg_50) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_50] at h)
    S000.valid_50 S000.ok_50

private theorem safe_51 : CachedSafe 0 (unpackGraph pg_51) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_51] at h)
    S000.valid_51 S000.ok_51

private theorem safe_52 : CachedSafe 0 (unpackGraph pg_52) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_52] at h)
    S000.valid_52 S000.ok_52

private theorem safe_53 : CachedSafe 0 (unpackGraph pg_53) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_53] at h)
    S000.valid_53 S000.ok_53

private theorem safe_54 : CachedSafe 0 (unpackGraph pg_54) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_54] at h)
    S000.valid_54 S000.ok_54

private theorem safe_55 : CachedSafe 0 (unpackGraph pg_55) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S004.seeds_55, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl
        · exact safe_52
    )
    S004.valid_55 S004.ok_55

private theorem safe_56 : CachedSafe 0 (unpackGraph pg_56) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_56] at h)
    S000.valid_56 S000.ok_56

private theorem safe_57 : CachedSafe 0 (unpackGraph pg_57) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S003.seeds_57, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl
        · exact safe_53
        · exact safe_51
        · exact safe_54
        · exact safe_55
        · exact safe_56
    )
    S003.valid_57 S003.ok_57

private theorem safe_58 : CachedSafe 0 (unpackGraph pg_58) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S003.seeds_58, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl
        · exact safe_55
    )
    S003.valid_58 S003.ok_58

private theorem safe_59 : CachedSafe 0 (unpackGraph pg_59) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_59] at h)
    S000.valid_59 S000.ok_59

private theorem safe_60 : CachedSafe 0 (unpackGraph pg_60) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_60] at h)
    S000.valid_60 S000.ok_60

private theorem safe_61 : CachedSafe 0 (unpackGraph pg_61) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S004.seeds_61, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl
        · exact safe_53
    )
    S004.valid_61 S004.ok_61

private theorem safe_62 : CachedSafe 0 (unpackGraph pg_62) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_62] at h)
    S000.valid_62 S000.ok_62

private theorem safe_63 : CachedSafe 0 (unpackGraph pg_63) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S003.seeds_63, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl
        · exact safe_54
    )
    S003.valid_63 S003.ok_63

private theorem safe_64 : CachedSafe 0 (unpackGraph pg_64) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S004.seeds_64, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · exact safe_62
        · exact safe_57
        · exact safe_63
    )
    S004.valid_64 S004.ok_64

private theorem safe_65 : CachedSafe 0 (unpackGraph pg_65) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S004.seeds_65, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl
        · exact safe_56
    )
    S004.valid_65 S004.ok_65

private theorem safe_66 : CachedSafe 0 (unpackGraph pg_66) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S001.seeds_66, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact safe_44
        · exact safe_20
        · exact safe_45
        · exact safe_47
        · exact safe_48
        · exact safe_49
        · exact safe_50
        · exact safe_46
        · exact safe_51
        · exact safe_52
        · exact safe_57
        · exact safe_58
        · exact safe_59
        · exact safe_60
        · exact safe_61
        · exact safe_64
        · exact safe_65
    )
    S001.valid_66 S001.ok_66

private theorem safe_67 : CachedSafe 0 (unpackGraph pg_67) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_67] at h)
    S000.valid_67 S000.ok_67

private theorem safe_68 : CachedSafe 0 (unpackGraph pg_68) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_68] at h)
    S000.valid_68 S000.ok_68

private theorem safe_69 : CachedSafe 0 (unpackGraph pg_69) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_69] at h)
    S000.valid_69 S000.ok_69

private theorem safe_70 : CachedSafe 0 (unpackGraph pg_70) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_70] at h)
    S000.valid_70 S000.ok_70

private theorem safe_71 : CachedSafe 0 (unpackGraph pg_71) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_71] at h)
    S000.valid_71 S000.ok_71

private theorem safe_72 : CachedSafe 0 (unpackGraph pg_72) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S004.seeds_72, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact safe_65
        · exact safe_71
    )
    S004.valid_72 S004.ok_72

private theorem safe_73 : CachedSafe 0 (unpackGraph pg_73) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S003.seeds_73, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact safe_67
        · exact safe_48
        · exact safe_68
        · exact safe_70
        · exact safe_58
        · exact safe_69
        · exact safe_72
    )
    S003.valid_73 S003.ok_73

private theorem safe_74 : CachedSafe 0 (unpackGraph pg_74) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S002.seeds_74, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact safe_60
        · exact safe_67
        · exact safe_44
        · exact safe_62
        · exact safe_22
        · exact safe_47
        · exact safe_61
        · exact safe_68
        · exact safe_45
        · exact safe_64
        · exact safe_63
        · exact safe_69
        · exact safe_73
        · exact safe_50
        · exact safe_59
    )
    S002.valid_74 S002.ok_74

private theorem safe_75 : CachedSafe 0 (unpackGraph pg_75) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S004.seeds_75, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl
        · exact safe_59
    )
    S004.valid_75 S004.ok_75

private theorem safe_76 : CachedSafe 0 (unpackGraph pg_76) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S003.seeds_76, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact safe_49
        · exact safe_75
    )
    S003.valid_76 S003.ok_76

private theorem safe_77 : CachedSafe 0 (unpackGraph pg_77) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S002.seeds_77, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact safe_67
        · exact safe_23
        · exact safe_27
        · exact safe_48
        · exact safe_70
        · exact safe_68
        · exact safe_73
        · exact safe_72
        · exact safe_71
    )
    S002.valid_77 S002.ok_77

private theorem safe_78 : CachedSafe 0 (unpackGraph pg_78) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S003.seeds_78, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact safe_50
        · exact safe_75
    )
    S003.valid_78 S003.ok_78

private theorem safe_79 : CachedSafe 0 (unpackGraph pg_79) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S002.seeds_79, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl
        · exact safe_41
        · exact safe_31
        · exact safe_74
        · exact safe_77
        · exact safe_78
    )
    S002.valid_79 S002.ok_79

private theorem safe_80 : CachedSafe 0 (unpackGraph pg_80) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_80] at h)
    S000.valid_80 S000.ok_80

private theorem safe_81 : CachedSafe 0 (unpackGraph pg_81) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S003.seeds_81, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact safe_32
        · exact safe_76
        · exact safe_78
        · exact safe_80
    )
    S003.valid_81 S003.ok_81

private theorem safe_82 : CachedSafe 0 (unpackGraph pg_82) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S002.seeds_82, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact safe_40
        · exact safe_42
        · exact safe_43
        · exact safe_26
        · exact safe_66
        · exact safe_74
        · exact safe_76
        · exact safe_79
        · exact safe_81
    )
    S002.valid_82 S002.ok_82

private theorem safe_83 : CachedSafe 0 (unpackGraph pg_83) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_83] at h)
    S000.valid_83 S000.ok_83

private theorem safe_84 : CachedSafe 0 (unpackGraph pg_84) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_84] at h)
    S000.valid_84 S000.ok_84

private theorem safe_85 : CachedSafe 0 (unpackGraph pg_85) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro _ h; simp [S000.seeds_85] at h)
    S000.valid_85 S000.ok_85

private theorem safe_86 : CachedSafe 0 (unpackGraph pg_86) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S003.seeds_86, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact safe_35
        · exact safe_78
        · exact safe_84
        · exact safe_85
    )
    S003.valid_86 S003.ok_86

private theorem safe_87 : CachedSafe 0 (unpackGraph pg_87) :=
  cached_safe_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S001.seeds_87, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact safe_0
        · exact safe_36
        · exact safe_83
        · exact safe_79
        · exact safe_34
        · exact safe_77
        · exact safe_84
        · exact safe_86
    )
    S001.valid_87 S001.ok_87

theorem same_0_tame : ∀ g : Graph, TameEnumP 0 g → tame g → inIso g.fgraph Archive :=
  same_p_tame_of_packed_isodag arch_subset_Archive
    (by intro e he; simp only [S002.seeds_88, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact safe_39
        · exact safe_40
        · exact safe_42
        · exact safe_33
        · exact safe_82
        · exact safe_87
        · exact safe_43
        · exact safe_83
        · exact safe_38
        · exact safe_81
        · exact safe_86
        · exact safe_37
        · exact safe_80
        · exact safe_85
    )
    S002.ok_88

end Kepler.Graphs.TriIsoCert
