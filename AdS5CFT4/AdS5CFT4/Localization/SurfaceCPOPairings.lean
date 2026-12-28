import AdS5CFT4.Localization.SurfaceCPOGaussian

/-! Actual conjugate Gaussian pair moments and absence of a single
unpaired color edge. These are exact finite-color statements about the
original measure, with no large-N factorization assumption. -/
noncomputable section
open MeasureTheory Finset Complex
open scoped ComplexConjugate
namespace AdS5CFT4.Localization.SurfaceCPO
open AdS5CFT4.Protected.Gaussian

variable {I : Type*} [Fintype I] [LinearOrder I]

theorem plus_append (a b : List (Edge I)) : plus (a++b)=plus a+plus b := by
  induction a with
  | nil=>simp [plus]
  | cons e a ih=>simp [plus,ih,add_assoc]
theorem minus_append (a b : List (Edge I)) : minus (a++b)=minus a+minus b := by
  induction a with
  | nil=>simp [minus]
  | cons e a ih=>simp [minus,ih,add_assoc]

theorem pair_exponents {i j : I} (H : i≠j) :
    plus [(i,j),(j,i)]=Finsupp.single (key (i,j)) 1 ∧
      minus [(i,j),(j,i)]=Finsupp.single (key (i,j)) 1 := by
  rcases lt_or_gt_of_ne H with h|h
  · simp [plus,minus,upper,h,h.not_gt,key_reverse H]
  · simp [plus,minus,upper,h,h.not_gt,key_reverse H]

theorem mult_single (e : Edge I) (m : ℕ) :
    AdS5CFT4.Protected.Gaussian.multiplicity (Finsupp.single e m)=m.factorial := by
  unfold AdS5CFT4.Protected.Gaussian.multiplicity
  rw [prod_eq_single e]
  · simp
  · intro f _ H;simp [Finsupp.single_eq_of_ne H]
  · simp

theorem raw_pair {i j : I} (H : i≠j) :
    (∫z,rawWord z [(i,j),(j,i)] ∂ensemble (Edge I))=1 := by
  rw [word_moment,(pair_exponents H).1,(pair_exponents H).2]
  simp [mult_single]

theorem mult_two (e f : Edge I) :
    AdS5CFT4.Protected.Gaussian.multiplicity (Finsupp.single e 1+Finsupp.single f 1)=if e=f then 2 else 1 := by
  by_cases H:e=f
  · subst f;rw [←Finsupp.single_add,mult_single];norm_num
  · rw [if_neg H]
    unfold AdS5CFT4.Protected.Gaussian.multiplicity
    apply prod_eq_one
    intro a _
    by_cases A:a=e
    · subst a;simp [Finsupp.single_eq_of_ne H]
    · by_cases B:a=f
      · subst a;rw [Finsupp.add_apply,Finsupp.single_eq_of_ne A,Finsupp.single_eq_same];norm_num
      · simp [Finsupp.single_eq_of_ne A,Finsupp.single_eq_of_ne B]

theorem raw_double_pair {i j k l : I} (H : i≠j) (K : k≠l) :
    (∫z,rawWord z ([(i,j),(j,i)]++[(k,l),(l,k)]) ∂ensemble (Edge I))=
      if key (i,j)=key (k,l) then 2 else 1 := by
  rw [word_moment,plus_append,minus_append]
  simp_rw [(pair_exponents H).1,(pair_exponents H).2,(pair_exponents K).1,(pair_exponents K).2]
  simp only [ite_true]
  rw [mult_two]
  split_ifs <;> norm_num

theorem absent_key {q : Edge I} {w : List (Edge I)} (H : ∀e∈w,key e≠q) :
    plus w q=0 ∧ minus w q=0 := by
  induction w with
  | nil => simp [plus,minus]
  | cons e w ih =>
    have K:=H e (by simp)
    have R:=ih (fun f hf ↦H f (by simp [hf]))
    simp only [plus,minus,Finsupp.add_apply,R.1,R.2,add_zero]
    split_ifs <;>simp [Finsupp.single_eq_of_ne K.symm]

theorem unique_key_zero (e : Edge I) (w : List (Edge I))
    (H : ∀f∈w,key f≠key e) :
    (∫z,rawWord z (e::w) ∂ensemble (Edge I))=0 := by
  rw [word_moment,if_neg]
  intro T
  have E:=congrArg (fun p:Edge I→₀ℕ ↦ p (key e)) T
  have K:=absent_key H
  simp only [plus,minus,Finsupp.add_apply,K.1,K.2,add_zero] at E
  split_ifs at E <;> simp at E

theorem same_edge_zero (e : Edge I) :
    (∫z,rawWord z [e,e] ∂ensemble (Edge I))=0 := by
  rw [word_moment,if_neg]
  intro T
  have E:=congrArg (fun p:Edge I→₀ℕ ↦ p (key e)) T
  simp only [plus,minus,Finsupp.add_apply,Finsupp.zero_apply,add_zero] at E
  split_ifs at E <;> simp at E

theorem raw_two {i j k l : I} (H : i≠j) :
    (∫z,rawWord z [(i,j),(k,l)] ∂ensemble (Edge I)) =
      if i=l ∧ j=k then 1 else 0 := by
  by_cases P:key (i,j)=key (k,l)
  · rcases (key_eq_iff _ _).mp P with T|T
    · simp only [Prod.mk.injEq] at T
      rcases T with ⟨rfl,rfl⟩
      simp [same_edge_zero,H]
    · simp only [Prod.swap_prod_mk,Prod.mk.injEq] at T
      rcases T with ⟨rfl,rfl⟩
      simp [raw_pair H]
  · have K:∀ e∈([(k,l)]:List (Edge I)),key e≠key (i,j):=by
      intro e he
      simp only [List.mem_singleton] at he
      subst e
      exact fun T ↦P T.symm
    rw [unique_key_zero _ _ K,if_neg]
    intro E
    apply P
    rcases E with ⟨rfl,rfl⟩
    exact key_reverse H

theorem measured_covariance {L : Type*} [DecidableEq L] (b : I→L) (σ : ℂ) (i j k l : I) :
    (∫z,fluct b σ z i j*fluct b σ z k l ∂ensemble (Edge I)) =
      if i=l ∧ j=k ∧ b i≠b j then σ^2 else 0 := by
  have W : (fun z:State I ↦fluct b σ z i j*fluct b σ z k l)=
      fun z ↦maskedWord b σ z [(i,j),(k,l)] := by funext z;simp [maskedWord]
  rw [W]
  simp_rw [masked_word_read]
  by_cases H:b i=b j
  · simp [allOff,H]
  · by_cases K:b k=b l
    · have E:¬ (i=l ∧ j=k ∧ b i≠b j):=by rintro ⟨rfl,rfl,R⟩;exact R K.symm
      rw [if_neg E]
      simp [allOff,H,K]
    · have Q:allOff b [(i,j),(k,l)]:=by simp [allOff,H,K]
      simp only [if_pos Q,List.length_cons,List.length_nil]
      rw [integral_const_mul,raw_two (fun E ↦H (congrArg b E))]
      by_cases E:i=l ∧ j=k
      · rw [if_pos E,if_pos ⟨E.1,E.2,H⟩,mul_one]
      · rw [if_neg E,if_neg (fun T ↦ E ⟨T.1,T.2.1⟩),mul_zero]

#print axioms raw_double_pair
#print axioms unique_key_zero
#print axioms measured_covariance
end AdS5CFT4.Localization.SurfaceCPO
