import AdS5CFT4.SUSY.FullMixedWordOccupations

/-! # Original normalized CCR/CAR Wick removal in finite tuple form
For any finite mixed alphabet and any color rank, the ordered
bra removes one actual mode at every possible position with
its genuine preceding-odd crossing factor. This holds even
for repeated fermionic modes (the signed sum cancels). -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset BigOperators
open scoped Classical

def prefixWeight {K L n:ℕ}(a:Label K L)(b:Fin n→Label K L)(i:Fin n):ℂ:=
  ∏ j : Fin n, (if j < i then koszul a (b j) else 1)

lemma prefix_zero {K L n:ℕ}(a:Label K L)(b:Fin (n+1)→Label K L):
    prefixWeight a b 0=1:=by simp [prefixWeight]

lemma prefix_succ {K L n:ℕ}(a:Label K L)(b:Fin (n+1)→Label K L)(i:Fin n):
    prefixWeight a b i.succ=koszul a (b 0)*prefixWeight a (b∘Fin.succ) i:=by
  unfold prefixWeight
  rw [Fin.prod_univ_succ]
  simp

def tupleState {K L N n:ℕ}(p:Fin n→MMode K L N):Mix K L N:=
  wordState (List.ofFn p)

lemma tuple_succ {K L N n:ℕ}(p:Fin (n+1)→MMode K L N):
    tupleState p=create (p 0) (tupleState (p∘Fin.succ)):=by
  simp [tupleState,List.ofFn_succ,wordState,Function.comp_def]

lemma erased_succ {K L N n:ℕ}(p:Fin (n+2)→MMode K L N)(i:Fin (n+1)):
    tupleState (p∘i.succ.succAbove)=
      create (p 0) (tupleState ((p∘Fin.succ)∘i.succAbove)):=by
  rw [tuple_succ]
  congr 1 <;> simp [Function.comp_def]

lemma tuple_cut {K L N n:ℕ}(a:MMode K L N)(p:Fin (n+1)→MMode K L N):
    remove a (tupleState p)=
      ∑i:Fin (n+1), (prefixWeight a.1 (Prod.fst∘p) i*δ a (p i)) •
        tupleState (p∘i.succAbove) :=by
  induction n with
  | zero =>
    rw [tuple_succ,Fin.sum_univ_one,prefix_zero,one_mul]
    change remove a (create (p 0) (vacuum K L N))=δ a (p 0) • vacuum K L N
    exact read_one _ _
  | succ n IH =>
    conv_rhs=>rw [Fin.sum_univ_succ,prefix_zero,one_mul,Fin.succAbove_zero]
    rw [tuple_succ,car_eval,IH (p∘Fin.succ)]
    simp only [map_sum,smul_sum,map_smul,smul_smul,prefix_succ,Function.comp_apply,
      ←Function.comp_assoc]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [erased_succ, mul_assoc]

lemma vacuum_norm {K L N:ℕ}:gram (vacuum K L N) (vacuum K L N)=1:=by
  rw [vacuum,gram_single,if_pos rfl,←empty_fermion_basis,
    DerivativeFermion.gram_basis,if_pos rfl]
  simp [bw,DerivativeFermion.packetWeight]

theorem actual_Wick_step {K L N n:ℕ}(a b:Fin (n+1)→MMode K L N):
    gram (tupleState a) (tupleState b)=
      ∑i:Fin (n+1), (prefixWeight (a 0).1 (Prod.fst∘b) i*δ (a 0) (b i))*
        gram (tupleState (a∘Fin.succ)) (tupleState (b∘i.succAbove)):=by
  rw [tuple_succ a,mode_adjoint,tuple_cut]
  change gramRight (tupleState (a∘Fin.succ)) _=_
  rw [map_sum]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  rfl

#print axioms vacuum_norm
#print axioms tuple_cut
#print axioms actual_Wick_step
end AdS5CFT4.SUSY.FullMixed
