import AdS5CFT4.Localization.SurfaceCPOPairings

/-! The off-block condition removes the crossed quartic Wick graph.
We derive the actual full cycle integral by repeated-vertex analysis,
including the all-alternating two-color cycle with its exact fourth
Gaussian moment. -/
noncomputable section
open MeasureTheory Finset Complex
namespace AdS5CFT4.Localization.SurfaceCPO
open AdS5CFT4.Protected.Gaussian
variable {I : Type*} [Fintype I] [LinearOrder I]

def cycle (i j k l : I) : List (Edge I) := [(i,j),(j,k),(k,l),(l,i)]

theorem raw_cycle {i j k l : I} (A : i≠j) (B : j≠k) (C : k≠l) (D : l≠i) :
    (∫z,rawWord z (cycle i j k l) ∂ensemble (Edge I)) =
      (if i=k then 1 else 0)+(if j=l then 1 else 0) := by
  by_cases IK:i=k
  · subst k
    change (∫z,rawWord z ([(i,j),(j,i)]++[(i,l),(l,i)]) ∂ensemble (Edge I))=_
    rw [raw_double_pair A C]
    have E:key (i,j)=key (i,l) ↔ j=l:=by
      rw [key_eq_iff]
      simp only [Prod.swap_prod_mk,Prod.mk.injEq,true_and]
      constructor
      · rintro (Q|⟨Q,R⟩)
        · exact Q
        · exact False.elim (A R.symm)
      · exact Or.inl
    simp only [E,ite_true]
    split_ifs <;> norm_num
  · by_cases JL:j=l
    · subst l
      have E : (∫z,rawWord z (cycle i j k j) ∂ensemble (Edge I)) =
        ∫z,rawWord z ([(j,k),(k,j)]++[(j,i),(i,j)]) ∂ensemble (Edge I) := by
        apply integral_congr_ae
        filter_upwards with z
        simp [rawWord,cycle];ring
      rw [E,raw_double_pair B A.symm]
      have F:key (j,k)≠key (j,i):=by
        simp only [ne_eq,key_eq_iff,Prod.swap_prod_mk,Prod.mk.injEq]
        aesop
      simp [IK,F]
    · have Q1:key (j,k)≠key (i,j):=by simp only [ne_eq,key_eq_iff,Prod.swap_prod_mk,Prod.mk.injEq];aesop
      have Q2:key (k,l)≠key (i,j):=by simp only [ne_eq,key_eq_iff,Prod.swap_prod_mk,Prod.mk.injEq];aesop
      have Q3:key (l,i)≠key (i,j):=by simp only [ne_eq,key_eq_iff,Prod.swap_prod_mk,Prod.mk.injEq];aesop
      have K : ∀e∈([(j,k),(k,l),(l,i)]:List (Edge I)),key e≠key (i,j) := by
        intro e he
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl
        · exact Q1
        · exact Q2
        · exact Q3
      unfold cycle
      rw [unique_key_zero _ _ K]
      simp [IK,JL]

def off {L : Type*} [DecidableEq L] (b : I→L) (i j : I) : ℂ := if b i=b j then 0 else 1

theorem off_symm {L : Type*} [DecidableEq L] (b : I→L) (i j : I) :
    off b i j=off b j i := by simp [off,eq_comm]

theorem measured_cycle {L : Type*} [DecidableEq L] (b : I→L) (σ : ℂ) (i j k l : I) :
    (∫z,maskedWord b σ z (cycle i j k l) ∂ensemble (Edge I)) =
      σ^4*((if i=k then off b i j*off b i l else 0)+
           (if j=l then off b j i*off b j k else 0)) := by
  simp_rw [masked_word_read]
  by_cases H:allOff b (cycle i j k l)
  · have A:b i≠b j:=H (i,j) (by simp [cycle])
    have B:b j≠b k:=H (j,k) (by simp [cycle])
    have C:b k≠b l:=H (k,l) (by simp [cycle])
    have D:b l≠b i:=H (l,i) (by simp [cycle])
    simp only [if_pos H]
    rw [integral_const_mul,raw_cycle
      (fun E↦A (congrArg b E)) (fun E↦B (congrArg b E))
      (fun E↦C (congrArg b E)) (fun E↦D (congrArg b E))]
    change σ^4*_ =_
    simp [off,A,A.symm,B,D.symm]
  · simp only [if_neg H,integral_zero]
    by_cases IK:i=k
    · subst k
      by_cases A:b i=b j
      · have O:off b i j=0:=by simp [off,A]
        have O':off b j i=0:=(off_symm b i j).symm.trans O
        simp [O,O']
      · have B:b i=b l:=by
          by_contra C
          apply H
          intro e E
          simp only [cycle,List.mem_cons,List.not_mem_nil,or_false] at E
          rcases E with rfl|rfl|rfl|rfl
          · exact A
          · exact fun T ↦A T.symm
          · exact C
          · exact fun T ↦C T.symm
        have JL:j≠l:=by intro E;exact A (B.trans (congrArg b E.symm))
        simp [off,B,JL]
    · by_cases JL:j=l
      · subst l
        by_cases A:b j=b i
        · simp [off,A,IK]
        · have B:b j=b k:=by
            by_contra C
            apply H
            intro e E
            simp only [cycle,List.mem_cons,List.not_mem_nil,or_false] at E
            rcases E with rfl|rfl|rfl|rfl
            · exact fun T ↦A T.symm
            · exact C
            · exact fun T ↦C T.symm
            · exact A
          simp [off,B,IK]
      · simp [IK,JL]

def fluctMatrix {L : Type*} [DecidableEq L] (b : I→L) (σ : ℂ) (z : State I) : Matrix I I ℂ :=
  fun i j ↦fluct b σ z i j

theorem trace_four_expand {L : Type*} [DecidableEq L] (b : I→L) (σ : ℂ) (z : State I) :
    Matrix.trace ((fluctMatrix b σ z)^4)=
      ∑i,∑j,∑k,∑l,maskedWord b σ z (cycle i j k l) := by
  rw [show (fluctMatrix b σ z)^4=(fluctMatrix b σ z)*
    ((fluctMatrix b σ z)*((fluctMatrix b σ z)*(fluctMatrix b σ z))) by noncomm_ring]
  simp [Matrix.trace,Matrix.mul_apply,Finset.mul_sum,fluctMatrix,maskedWord,cycle,mul_assoc]

theorem trace_four_i {L : Type*} [DecidableEq L] (b : I→L) (σ : ℂ) :
    Integrable (fun z ↦Matrix.trace ((fluctMatrix b σ z)^4)) (ensemble (Edge I)) := by
  simp_rw [trace_four_expand]
  exact integrable_finsetSum _ (fun i _ ↦integrable_finsetSum _ (fun j _ ↦integrable_finsetSum _
    (fun k _ ↦integrable_finsetSum _ (fun l _ ↦masked_word_i b σ (cycle i j k l)))))

def offDegree {L : Type*} [DecidableEq L] (b : I→L) (i : I) : ℂ := ∑j,off b i j

theorem trace_four_exact {L : Type*} [DecidableEq L] (b : I→L) (σ : ℂ) :
    (∫z,Matrix.trace ((fluctMatrix b σ z)^4) ∂ensemble (Edge I))=
      2*σ^4*(∑i,(offDegree b i)^2) := by
  simp_rw [trace_four_expand]
  rw [integral_finsetSum _ (fun i _ ↦integrable_finsetSum _ (fun j _ ↦integrable_finsetSum _
    (fun k _ ↦integrable_finsetSum _ (fun l _ ↦masked_word_i b σ (cycle i j k l)))))]
  simp_rw [integral_finsetSum _ (fun j _ ↦integrable_finsetSum _
    (fun k _ ↦integrable_finsetSum _ (fun l _ ↦masked_word_i b σ (cycle _ j k l)))),
    integral_finsetSum _ (fun k _ ↦integrable_finsetSum _ (fun l _ ↦masked_word_i b σ (cycle _ _ k l))),
    integral_finsetSum _ (fun l _ ↦masked_word_i b σ (cycle _ _ _ l)),
    measured_cycle,←mul_sum,Finset.sum_add_distrib]
  have P : (∑ i:I,∑j:I,∑k:I,∑l:I,if i=k then off b i j*off b i l else 0)=
      ∑i,(offDegree b i)^2 := by
    apply sum_congr rfl;intro i _
    unfold offDegree
    rw [pow_two,sum_mul]
    apply sum_congr rfl;intro j _
    rw [mul_sum,sum_comm]
    apply sum_congr rfl;intro l _
    rw [sum_eq_single i]
    · simp
    · intro k _ hk;simp [hk.symm]
    · simp
  have Q : (∑ i:I,∑j:I,∑k:I,∑l:I,if j=l then off b j i*off b j k else 0)=
      ∑i,(offDegree b i)^2 := by
    rw [sum_comm]
    apply sum_congr rfl;intro j _
    unfold offDegree
    rw [pow_two,sum_mul]
    apply sum_congr rfl;intro i _
    rw [mul_sum]
    apply sum_congr rfl;intro k _
    rw [sum_eq_single j]
    · simp
    · intro l _ hl;simp [hl.symm]
    · simp
  rw [P,Q];ring

#print axioms raw_cycle
#print axioms measured_cycle
#print axioms trace_four_exact
end AdS5CFT4.Localization.SurfaceCPO
