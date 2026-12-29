import ClaudeLean.Span.C_stapleton_0
import ClaudeLean.Span.C_stapleton_1
import ClaudeLean.Span.C_stapleton_2
import ClaudeLean.Span.C_stapleton_3
import ClaudeLean.Span.C_stapleton_4
import ClaudeLean.Span.C_stapleton_5
import ClaudeLean.Span.C_stapleton_6
import ClaudeLean.Span.C_stapleton_7
import ClaudeLean.Span.C_stapleton_8
import ClaudeLean.Span.C_stapleton_9
import ClaudeLean.Span.C_stapleton_10
import ClaudeLean.Span.C_stapleton_11
import ClaudeLean.Span.C_stapleton_12
import ClaudeLean.Span.C_stapleton_13
import ClaudeLean.Span.C_stapleton_14
import ClaudeLean.Span.C_stapleton_15
import ClaudeLean.Span.C_stapleton_16
import ClaudeLean.Span.C_stapleton_17
import ClaudeLean.Span.C_stapleton_18
import ClaudeLean.Span.C_stapleton_19
import ClaudeLean.Span.C_stapleton_20
import ClaudeLean.Span.C_stapleton_21
import ClaudeLean.Span.C_stapleton_22
import ClaudeLean.Span.C_stapleton_23
import ClaudeLean.Span.C_stapleton_24
import ClaudeLean.Span.C_stapleton_25
import ClaudeLean.Span.C_stapleton_26
import ClaudeLean.Span.C_stapleton_27
import ClaudeLean.Span.C_stapleton_28
import ClaudeLean.Span.C_stapleton_29
import ClaudeLean.Span.C_stapleton_30
import ClaudeLean.Span.C_stapleton_31
import ClaudeLean.Span.C_stapleton_32
import ClaudeLean.Span.C_stapleton_33
import ClaudeLean.Span.C_stapleton_34
import ClaudeLean.Span.C_stapleton_35
import ClaudeLean.Span.C_stapleton_36
import ClaudeLean.Span.C_stapleton_37
import ClaudeLean.Span.C_stapleton_38
import ClaudeLean.Span.C_stapleton_39
import ClaudeLean.Span.C_stapleton_40
import ClaudeLean.Span.C_stapleton_41
import ClaudeLean.Span.C_stapleton_42
import ClaudeLean.Span.C_stapleton_43
import ClaudeLean.Span.C_stapleton_44
import ClaudeLean.Span.C_stapleton_45
import ClaudeLean.Span.C_stapleton_46
import ClaudeLean.Span.C_stapleton_47
import ClaudeLean.Span.C_stapleton_48
import ClaudeLean.Span.C_stapleton_49
import ClaudeLean.Span.C_stapleton_50
import ClaudeLean.Span.C_stapleton_51
import ClaudeLean.Span.C_stapleton_52
import ClaudeLean.Span.C_stapleton_53
import ClaudeLean.Span.C_stapleton_54
import ClaudeLean.Span.C_stapleton_55
import ClaudeLean.Span.C_stapleton_56
import ClaudeLean.Span.C_stapleton_57
import ClaudeLean.Span.C_stapleton_58
import ClaudeLean.Span.C_stapleton_59
import ClaudeLean.Span.C_stapleton_60
import ClaudeLean.Span.C_stapleton_61
import ClaudeLean.Span.C_stapleton_62
import ClaudeLean.Span.C_stapleton_63
import ClaudeLean.Span.C_stapleton_64
import ClaudeLean.Span.C_stapleton_65
import ClaudeLean.Span.C_stapleton_66
import ClaudeLean.Span.C_stapleton_67
import ClaudeLean.Span.C_stapleton_68
import ClaudeLean.Span.C_stapleton_69
import ClaudeLean.Span.C_stapleton_70
import ClaudeLean.Span.C_stapleton_71
import ClaudeLean.Span.C_stapleton_72
import ClaudeLean.Span.C_stapleton_73
import ClaudeLean.Span.C_stapleton_74
import ClaudeLean.Span.C_stapleton_75
import ClaudeLean.Span.C_stapleton_76
import ClaudeLean.Span.C_stapleton_77
import ClaudeLean.Span.C_stapleton_78
import ClaudeLean.Span.C_stapleton_79
import ClaudeLean.Span.C_stapleton_80
import ClaudeLean.Span.C_stapleton_81
import ClaudeLean.Span.C_stapleton_82
import ClaudeLean.Span.C_stapleton_83
import ClaudeLean.Span.C_stapleton_84
import ClaudeLean.Span.C_stapleton_85
import ClaudeLean.Span.C_stapleton_86
import ClaudeLean.Span.C_stapleton_87
import ClaudeLean.Span.C_stapleton_88
import ClaudeLean.Span.C_stapleton_89
import ClaudeLean.Span.C_stapleton_90
import ClaudeLean.Span.C_stapleton_91
import ClaudeLean.Span.C_stapleton_92
import ClaudeLean.Span.C_stapleton_93
import ClaudeLean.Span.C_stapleton_94
import ClaudeLean.Span.C_stapleton_95
import ClaudeLean.Span.C_stapleton_96
import ClaudeLean.Span.C_stapleton_97
import ClaudeLean.Span.C_stapleton_98
import ClaudeLean.Span.C_stapleton_99
import ClaudeLean.Span.C_stapleton_100
import ClaudeLean.Span.C_stapleton_101
import ClaudeLean.Span.C_stapleton_102
import ClaudeLean.Span.C_stapleton_103
import ClaudeLean.Span.C_stapleton_104
import ClaudeLean.Span.C_stapleton_105
import ClaudeLean.Span.Sound
import ClaudeLean.Span.G_stapleton

/-! Steps 1 and 2 of BOUND.md for `stapleton`, assembled from 106 kernel-checked chunks. -/
namespace Span
set_option maxRecDepth 2000000

theorem stapleton_final : finalOK2 93 4264 stapletoncomp stapletonpiv stapletonF = true := by decide +kernel

noncomputable def stapletonAll : List RowData := stapletonrd0 ++ (stapletonrd1 ++ (stapletonrd2 ++ (stapletonrd3 ++ (stapletonrd4 ++ (stapletonrd5 ++ (stapletonrd6 ++ (stapletonrd7 ++ (stapletonrd8 ++ (stapletonrd9 ++ (stapletonrd10 ++ (stapletonrd11 ++ (stapletonrd12 ++ (stapletonrd13 ++ (stapletonrd14 ++ (stapletonrd15 ++ (stapletonrd16 ++ (stapletonrd17 ++ (stapletonrd18 ++ (stapletonrd19 ++ (stapletonrd20 ++ (stapletonrd21 ++ (stapletonrd22 ++ (stapletonrd23 ++ (stapletonrd24 ++ (stapletonrd25 ++ (stapletonrd26 ++ (stapletonrd27 ++ (stapletonrd28 ++ (stapletonrd29 ++ (stapletonrd30 ++ (stapletonrd31 ++ (stapletonrd32 ++ (stapletonrd33 ++ (stapletonrd34 ++ (stapletonrd35 ++ (stapletonrd36 ++ (stapletonrd37 ++ (stapletonrd38 ++ (stapletonrd39 ++ (stapletonrd40 ++ (stapletonrd41 ++ (stapletonrd42 ++ (stapletonrd43 ++ (stapletonrd44 ++ (stapletonrd45 ++ (stapletonrd46 ++ (stapletonrd47 ++ (stapletonrd48 ++ (stapletonrd49 ++ (stapletonrd50 ++ (stapletonrd51 ++ (stapletonrd52 ++ (stapletonrd53 ++ (stapletonrd54 ++ (stapletonrd55 ++ (stapletonrd56 ++ (stapletonrd57 ++ (stapletonrd58 ++ (stapletonrd59 ++ (stapletonrd60 ++ (stapletonrd61 ++ (stapletonrd62 ++ (stapletonrd63 ++ (stapletonrd64 ++ (stapletonrd65 ++ (stapletonrd66 ++ (stapletonrd67 ++ (stapletonrd68 ++ (stapletonrd69 ++ (stapletonrd70 ++ (stapletonrd71 ++ (stapletonrd72 ++ (stapletonrd73 ++ (stapletonrd74 ++ (stapletonrd75 ++ (stapletonrd76 ++ (stapletonrd77 ++ (stapletonrd78 ++ (stapletonrd79 ++ (stapletonrd80 ++ (stapletonrd81 ++ (stapletonrd82 ++ (stapletonrd83 ++ (stapletonrd84 ++ (stapletonrd85 ++ (stapletonrd86 ++ (stapletonrd87 ++ (stapletonrd88 ++ (stapletonrd89 ++ (stapletonrd90 ++ (stapletonrd91 ++ (stapletonrd92 ++ (stapletonrd93 ++ (stapletonrd94 ++ (stapletonrd95 ++ (stapletonrd96 ++ (stapletonrd97 ++ (stapletonrd98 ++ (stapletonrd99 ++ (stapletonrd100 ++ (stapletonrd101 ++ (stapletonrd102 ++ (stapletonrd103 ++ (stapletonrd104 ++ (stapletonrd105)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem stapleton_all_len : stapletonAll.length = 4264 := by decide +kernel

theorem stapleton_all : chunkOK 93 4264 stapletonU stapletonV stapletonF stapletontau 0 stapletonAll = true :=
  (chunkOK_append_true stapleton_chunk0 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk1 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk2 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk3 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk4 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk5 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk6 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk7 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk8 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk9 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk10 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk11 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk12 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk13 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk14 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk15 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk16 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk17 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk18 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk19 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk20 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk21 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk22 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk23 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk24 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk25 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk26 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk27 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk28 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk29 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk30 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk31 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk32 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk33 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk34 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk35 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk36 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk37 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk38 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk39 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk40 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk41 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk42 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk43 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk44 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk45 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk46 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk47 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk48 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk49 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk50 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk51 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk52 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk53 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk54 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk55 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk56 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk57 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk58 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk59 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk60 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk61 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk62 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk63 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk64 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk65 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk66 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk67 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk68 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk69 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk70 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk71 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk72 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk73 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk74 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk75 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk76 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk77 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk78 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk79 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk80 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk81 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk82 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk83 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk84 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk85 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk86 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk87 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk88 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk89 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk90 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk91 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk92 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk93 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk94 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk95 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk96 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk97 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk98 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk99 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk100 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk101 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk102 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk103 (by decide +kernel)
    (chunkOK_append_true stapleton_chunk104 (by decide +kernel)
    stapleton_chunk105)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

/-- **Step 1 for `stapleton`.** If `Σ c_i u_i v_iᵀ` has all 2×2 minors zero (rank ≤ 1),
then `c_i c_j = 0` for every pair of products in different components. -/
theorem stapleton_span_forcing (c : ℕ → ZMod 3)
    (hX : ∀ a b d e, X 93 stapletonU stapletonV c a d * X 93 stapletonU stapletonV c b e -
      X 93 stapletonU stapletonV c a e * X 93 stapletonU stapletonV c b d = 0) :
    ∀ i j, i < j → j < 93 → stapletoncomp.getD i 0 ≠ stapletoncomp.getD j 0 → c i * c j = 0 :=
  span_forcing 93 4264 stapletonU stapletonV stapletonF stapletontau stapletoncomp stapletonpiv stapletonAll
    stapleton_all_len stapleton_all stapleton_final c hX

/-- **Rank gate for `stapleton`.** Keep the input pairs outside `S`, give every kept term any new
output, and add `m = |S| - 1` arbitrary new terms. If this equals the original tensor, then the
removed output rows have rank `< m`, that is, at most `|S| - 2`. -/
theorem stapleton_gate (S : Finset (Fin 93)) {m : ℕ} (w' : Fin 93 → Fin 25 → ZMod 3)
    (a b z : Fin m → Fin 25 → ZMod 3)
    (hT : Gate.HT (GateL.uF stapletonU) (GateL.uF stapletonV) (GateL.uF stapletonW) S w' a b z)
    (hk : m + 1 = S.card) :
    (Gate.WS (GateL.uF stapletonW) S).rank < m :=
  GateL.gate_lists stapletonU stapletonV stapletonW stapletoncomp stapletonPsi stapletonY stapleton_psiOK stapleton_yOK
    stapleton_lenU stapleton_lenV stapleton_span_forcing S w' a b z hT hk
end Span
