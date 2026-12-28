import AdS5CFT4.SUSY.FullMixedTraceCoordinates
/-! A one-cycle is the trace of one exactly traceless physical
letter, even in arbitrary mixed graded products. Show its actual
finite color sum vanishes before making any rank assumption
about the remaining trace words. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset Matrix
open SL2Finite (Ix Mat PE E)
open scoped Classical BigOperators

lemma sum_PE_diag {N:ℕ} (hn:0<N):
    (∑i:Fin N,PE (1/(N:ℂ)) (i,i):Mat N ℂ)=0 := by
  have E1:(∑i:Fin N,E (i,i):Mat N ℂ)=1 := by
    ext i j
    by_cases H:i=j
    · subst j
      simp [E,Matrix.single,Matrix.one_apply,Fintype.sum_ite_eq']
    · simp [E,Matrix.single,Matrix.one_apply,H,Ne.symm H]
  unfold PE
  simp only [sum_sub_distrib]
  rw [E1]
  have U (i:Fin N):(E (i,i):Mat N ℂ).trace=1 := by simp [E]
  simp only [U,mul_one,sum_const,Fintype.card_fin,←Nat.cast_smul_eq_nsmul ℂ,smul_smul]
  have J:(N:ℂ)≠0:=by exact_mod_cast hn.ne'
  rw [show (univ : Finset (Fin N)).card=N by simp,mul_one_div_cancel J,one_smul,sub_self]

lemma pure_center_creator_zero {K L N:ℕ} (hn:0<N) (a:Label K L):
    (∑i:Fin N,suCreator a (i,i):Op K L N)=0 := by
  unfold suCreator projectedMode
  rw [←map_sum,sum_PE_diag hn,map_zero]

def tupleState {V:Type*} [AddCommGroup V] [Module ℂ V] {n:ℕ}
    (A:Fin n→Module.End ℂ V) (v:V):V :=
  (List.ofFn A).foldr (fun M x=>M x) v

lemma tupleState_cons {V:Type*} [AddCommGroup V] [Module ℂ V] {n:ℕ}
    (A:Fin (n+1)→Module.End ℂ V) (v:V):
    tupleState A v=A 0 (tupleState (fun i=>A i.succ) v) := by
  simp [tupleState,List.ofFn_succ]

lemma tupleState_sum_zero {V I:Type*} [AddCommGroup V] [Module ℂ V] [Fintype I]
    {n:ℕ} (A:I→Fin n→Module.End ℂ V) (i:Fin n) (v:V)
    (H:∀j:Fin n,j≠i→∀z w,A z j=A w j) (Z:∑z:I,A z i=0):
    ∑z:I,tupleState (A z) v=0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n IH =>
    cases isEmpty_or_nonempty I with
    | inl e => simp
    | inr e =>
      let z0:I:=Classical.choice e
      simp_rw [tupleState_cons]
      revert H Z
      refine Fin.cases ?_ (fun q=>?_) i
      · intro H Z
        have E (z:I):(fun j:Fin n=>A z j.succ)=fun j:Fin n=>A z0 j.succ :=
          funext (fun j=>H j.succ (Fin.succ_ne_zero j) z z0)
        simp_rw [E]
        rw [←LinearMap.sum_apply,Z,LinearMap.zero_apply]
      · intro H Z
        have E (z:I):A z 0=A z0 0:=H 0 (Ne.symm (Fin.succ_ne_zero q)) z z0
        simp_rw [E]
        rw [←map_sum,IH (fun z j=>A z j.succ) q]
        · simp
        · intro j hj z w
          exact H j.succ (fun J=>hj (Fin.succ_injective _ J)) z w
        · exact Z

lemma suWordState_tuple {K L N n:ℕ} (a:Fin n→MMode K L N):
    suWordState (List.ofFn a)=tupleState (fun i=>suCreator (a i).1 (a i).2) (vacuum K L N) := by
  induction n with
  | zero => simp [suWordState,tupleState]
  | succ n IH =>
    rw [List.ofFn_succ,suWordState,tupleState_cons,IH]

#print axioms pure_center_creator_zero
#print axioms tupleState_sum_zero
end AdS5CFT4.SUSY.FullMixed
