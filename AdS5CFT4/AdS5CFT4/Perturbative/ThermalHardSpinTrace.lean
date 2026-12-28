import AdS5CFT4.SUSY.SchurIIBTenGamma

/-! Actual 10d Euclidean gamma matrices for the dimensionally
reduced SYM thermal fermion loop. Wick rotate just the original
timelike gamma; no independent 4d spinor trace substitution.
The Majorana half-weight is stated at the subsequent graph
rather than conflated with the complex 16-dimensional Weyl
trace. -/
noncomputable section
namespace AdS5CFT4.Perturbative.ThermalHard
open Matrix Finset
open AdS5CFT4.SUSY.IIBSpin
abbrev E10:=Fin 5⊕Fin 5

def euPhase(i:Fin 5):ℂ:=if i=0 then Complex.I else 1
def euGamma:E10→M32
  | Sum.inl i=>euPhase i • GA i
  | Sum.inr j=>GS j
def eδ(i j:E10):ℂ:=if i=j then 1 else 0

theorem eu_cliff(i j:E10):
    euGamma i*euGamma j+euGamma j*euGamma i=(2*eδ i j) • (1:M32):=by
  rcases i with i|i <;>rcases j with j|j
  · simp only [euGamma,smul_mul_assoc,mul_smul_comm,smul_smul,eδ,Sum.inl.injEq]
    rw [mul_comm (euPhase j) (euPhase i),←smul_add,aCliff]
    by_cases H:i=j
    · subst j;by_cases J:i=0 <;>simp [J,euPhase,smul_smul,Complex.I_mul_I]
    · simp [H]
  · simp only [euGamma,smul_mul_assoc,mul_smul_comm,←smul_add,crossCliff,eδ,Sum.inl_ne_inr,ite_false,zero_smul,mul_zero,smul_zero]
  · simp only [euGamma,smul_mul_assoc,mul_smul_comm,←smul_add,eδ,Sum.inr_ne_inl,ite_false,zero_smul,mul_zero]
    rw [add_comm (GS i*GA j),crossCliff,smul_zero]
  · simp only [euGamma,sCliff,eδ,Sum.inr.injEq]
    by_cases H:i=j <;>simp [H]

theorem eu_square(i:E10):euGamma i*euGamma i=1:=by
  have H:=eu_cliff i i
  simp [eδ] at H
  apply Matrix.ext;intro a b
  have J:=congrArg (fun X:M32=>X a b) H
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at J
  linear_combination J/2

theorem eu_exchange(i j:E10)(H:i≠j):euGamma i*euGamma j= -(euGamma j*euGamma i):=by
  have E:=eu_cliff i j
  simp [eδ,H] at E
  exact eq_neg_of_add_eq_zero_left E

theorem gamma_flip(i j:E10):euGamma i*euGamma j*euGamma i=
    if i=j then euGamma j else -euGamma j:=by
  by_cases H:i=j
  · subst j;simp [eu_square]
  · rw [eu_exchange i j H,neg_mul,Matrix.mul_assoc,eu_square,Matrix.mul_one,if_neg H]

theorem sum_gamma_flip(j:E10):(∑i:E10,euGamma i*euGamma j*euGamma i)=(-8:ℂ) • euGamma j:=by
  simp_rw [gamma_flip]
  have E(i:E10):(if i=j then euGamma j else -euGamma j)=
      (if i=j then (2:ℂ) else 0) • euGamma j-euGamma j:=by
    by_cases H:i=j <;>simp [H,two_smul]
  simp_rw [E,Finset.sum_sub_distrib]
  simp only [←Finset.sum_smul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_sum,Fintype.card_fin]
  rw [←Nat.cast_smul_eq_nsmul ℂ,←sub_smul]
  norm_num

theorem gamma_trace_pair(i j:E10):(euGamma i*euGamma j).trace=32*eδ i j:=by
  by_cases H:i=j
  · subst j;rw [eu_square];simp [eδ,S32,S16,AdS5CFT4.SUSY.SchurKK.Spin]
  · have E:=congrArg Matrix.trace (eu_exchange i j H)
    rw [Matrix.trace_neg,Matrix.trace_mul_comm (euGamma j) (euGamma i)] at E
    simp only [eδ,if_neg H,mul_zero]
    linear_combination E/2

theorem chiral_anticomm(i:E10):chirality*euGamma i= -(euGamma i*chirality):=by
  rcases i with i|i
  · simp [euGamma,GA,chirality,oddA,Matrix.fromBlocks_multiply,smul_mul_assoc,mul_smul_comm,
      Matrix.fromBlocks_neg,Matrix.fromBlocks_smul]
  · simp [euGamma,GS,chirality,oddS,Matrix.fromBlocks_multiply,smul_mul_assoc,mul_smul_comm,
      Matrix.fromBlocks_neg,Matrix.fromBlocks_smul]

theorem trace_chiral_pair(i j:E10)(k:E10)(H:k≠i)(J:k≠j):
    (chirality*(euGamma i*euGamma j)).trace=0:=by
  let A:=euGamma k
  let B:=euGamma i*euGamma j
  have K:A*B=B*A:=by
    dsimp [A,B]
    rw [←Matrix.mul_assoc,eu_exchange k i H,neg_mul,Matrix.mul_assoc,
      eu_exchange k j J,mul_neg,neg_neg,←Matrix.mul_assoc]
  have L:A*chirality=-(chirality*A):=by
    have E:=chiral_anticomm k
    rw [E,neg_neg]
  have S:A*A=1:=eu_square k
  have E:(A*(chirality*B)*A).trace=(chirality*B).trace:=by
    rw [Matrix.mul_assoc A (chirality*B) A,Matrix.trace_mul_comm A ((chirality*B)*A),
      Matrix.mul_assoc (chirality*B) A A,S,Matrix.mul_one]
  have F:A*(chirality*B)*A= -(chirality*B):=by
    rw [←Matrix.mul_assoc A chirality B,L,neg_mul,neg_mul,
      Matrix.mul_assoc chirality A B,K,←Matrix.mul_assoc chirality B A,
      Matrix.mul_assoc (chirality*B) A A,S,Matrix.mul_one]
  rw [F,Matrix.trace_neg] at E
  change (chirality*B).trace=0
  linear_combination -E/2

theorem third_direction(i j:E10):∃k:E10,k≠i ∧ k≠j:=by
  by_cases A:(Sum.inl (0:Fin 5):E10)=i
  · subst i
    by_cases B:(Sum.inl (1:Fin 5):E10)=j
    · subst j;exact ⟨Sum.inl 2,by decide,by decide⟩
    · exact ⟨Sum.inl 1,by decide,B⟩
  · by_cases B:(Sum.inl (0:Fin 5):E10)=j
    · subst j
      by_cases C:(Sum.inl (1:Fin 5):E10)=i
      · subst i;exact ⟨Sum.inl 2,by decide,by decide⟩
      · exact ⟨Sum.inl 1,C,by decide⟩
    · exact ⟨Sum.inl 0,A,B⟩

def weylProj:M32:=(1/2:ℂ) • (1+chirality)
def mwTrace(A:M32):ℂ:=((weylProj*A).trace)/2

theorem actual_mw_pair(i j:E10):mwTrace (euGamma i*euGamma j)=8*eδ i j:=by
  obtain ⟨k,H,J⟩:=third_direction i j
  unfold mwTrace weylProj
  rw [smul_mul_assoc,add_mul,Matrix.trace_smul,Matrix.trace_add,Matrix.one_mul,
    trace_chiral_pair i j k H J,add_zero,gamma_trace_pair]
  ring

theorem actual_mw_sandwich(i j:E10):
    (∑k:E10,mwTrace (euGamma k*euGamma i*euGamma k*euGamma j))= -64*eδ i j:=by
  unfold mwTrace
  simp only [←Finset.sum_div]
  rw [←Matrix.trace_sum,←Matrix.mul_sum,←Matrix.sum_mul,sum_gamma_flip,
    smul_mul_assoc,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
  have E:=actual_mw_pair i j
  unfold mwTrace at E
  rw [show (-8:ℂ)*(weylProj*(euGamma i*euGamma j)).trace/2=
        (-8:ℂ)*((weylProj*(euGamma i*euGamma j)).trace/2) by ring,E]
  ring

#print axioms eu_cliff
#print axioms actual_mw_pair
#print axioms actual_mw_sandwich
end AdS5CFT4.Perturbative.ThermalHard
