import AdS5CFT4.SUSY.FullMixedSUPermAction
/-! The trace-free word representatives are true Gauss singlets.
Infinitesimal color action commutes with trace projection because
the independently contracted identity creator is invariant. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset Matrix
open SL2Finite (Ix Mat E)
open scoped Classical BigOperators

def centerCreator {K L N : ℕ} (c : Label K L) : Op K L N :=
  ∑i:Fin N,create (c,i,i)

lemma center_read {K L N : ℕ} (c:Label K L) :
    modeLinear (Cmat (N:=N) c) (1:Mat N ℂ)=centerCreator c := by
  unfold modeLinear centerCreator
  change (∑p:Ix N,(1:Mat N ℂ) p.1 p.2 • create (c,p))=_
  rw [Fintype.sum_prod_type]
  simp [Matrix.one_apply,ite_smul]

lemma G_center_eval {K L N : ℕ} (a b : Fin N) (c:Label K L) (v:Mix K L N) :
    G a b (centerCreator c v)=centerCreator c (G a b v) := by
  simp only [centerCreator,LinearMap.sum_apply,map_sum,G_create_eval,sum_sub_distrib,sum_add_distrib]
  have A:(∑i:Fin N,if b=i then create (c,a,i) v else 0)=create (c,a,b) v := by simp
  have B:(∑i:Fin N,if a=i then create (c,i,b) v else 0)=create (c,a,b) v := by simp
  rw [A,B,add_sub_cancel_right]

lemma trace_unit_read {N : ℕ} (r:Ix N) :
    trace (E r:Mat N ℂ)=if r.1=r.2 then 1 else 0 := by
  rcases r with ⟨i,j⟩
  by_cases H:i=j
  · subst j;simp [E]
  · simp [E,Matrix.trace_single_eq_of_ne _ _ _ H,H]

lemma suCreator_read_eval {K L N : ℕ} (c:Label K L) (i j:Fin N) (v:Mix K L N) :
    suCreator c (i,j) v=create (c,i,j) v-
      (if i=j then (1/(N:ℂ)) • centerCreator c v else 0) := by
  rw [suCreator,mode_project_read,center_read,trace_unit_read]
  by_cases H:i=j <;> simp [H,Cmat,LinearMap.sub_apply,LinearMap.smul_apply]

theorem G_su_create_eval {K L N : ℕ} (a b : Fin N) (p : MMode K L N) (v:Mix K L N) :
    G a b (suCreator p.1 p.2 v)=suCreator p.1 p.2 (G a b v)+
      (if b=p.2.1 then suCreator p.1 (a,p.2.2) v else 0)-
      (if a=p.2.2 then suCreator p.1 (p.2.1,b) v else 0) := by
  rcases p with ⟨c,i,j⟩
  change G a b (suCreator c (i,j) v)=suCreator c (i,j) (G a b v)+
      (if b=i then suCreator c (a,j) v else 0)-
      (if a=j then suCreator c (i,b) v else 0)
  rw [suCreator_read_eval,map_sub,G_create_eval a b (c,i,j)]
  simp only [apply_ite,map_smul,map_zero,G_center_eval,suCreator_read_eval]
  by_cases H:b=i
  · subst b
    by_cases J:a=j
    · subst a
      simp only [eq_self,ite_true]
      by_cases K:i=j <;> simp only [K,ite_true,ite_false] <;> abel
    · simp only [eq_self,ite_true,J,ite_false]
      by_cases K:i=j <;> simp only [K,ite_true,ite_false] <;> abel
  · by_cases J:a=j
    · subst a
      simp only [H,Ne.symm H,eq_self,ite_true,ite_false]
      by_cases K:i=j <;> simp only [K,ite_true,ite_false] <;> abel
    · simp only [H,J,ite_false]
      by_cases K:i=j <;> simp only [K,ite_true,ite_false] <;> abel

private lemma updZero {A:Type*} {m:ℕ} (f:Fin (m+1)→A) (v:A) :
    List.ofFn (Function.update f 0 v)=v::List.ofFn (fun j=>f j.succ) := by
  rw [List.ofFn_succ]
  simp [Function.update]

private lemma updSucc {A:Type*} {m:ℕ} (f:Fin (m+1)→A) (i:Fin m) (v:A) :
    List.ofFn (Function.update f i.succ v)=f 0::List.ofFn (Function.update (fun j=>f j.succ) i v) := by
  rw [List.ofFn_succ]
  have H:Function.update f i.succ v 0=f 0 := Function.update_of_ne (Ne.symm (Fin.succ_ne_zero i)) _ _
  rw [H]
  congr 1
  apply congrArg List.ofFn
  funext j
  by_cases E:j=i <;> simp [Function.update,E,Fin.succ_inj]

def suLeft {K L N m:ℕ} (a b:Fin N) (f:Fin m→MMode K L N) (i:Fin m) : Mix K L N :=
  if b=(f i).2.1 then suWordState (List.ofFn (Function.update f i ((f i).1,a,(f i).2.2))) else 0
def suRight {K L N m:ℕ} (a b:Fin N) (f:Fin m→MMode K L N) (i:Fin m) : Mix K L N :=
  if a=(f i).2.2 then suWordState (List.ofFn (Function.update f i ((f i).1,(f i).2.1,b))) else 0
lemma suLeft_zero {K L N m:ℕ} (a b:Fin N) (f:Fin (m+1)→MMode K L N) :
    suLeft a b f 0=if b=(f 0).2.1 then suCreator (f 0).1 (a,(f 0).2.2) (suWordState (List.ofFn fun i=>f i.succ)) else 0 := by
  rw [suLeft,updZero]
  rfl
lemma suRight_zero {K L N m:ℕ} (a b:Fin N) (f:Fin (m+1)→MMode K L N) :
    suRight a b f 0=if a=(f 0).2.2 then suCreator (f 0).1 ((f 0).2.1,b) (suWordState (List.ofFn fun i=>f i.succ)) else 0 := by
  rw [suRight,updZero]
  rfl
lemma suLeft_succ {K L N m:ℕ} (a b:Fin N) (f:Fin (m+1)→MMode K L N) (i:Fin m) :
    suLeft a b f i.succ=suCreator (f 0).1 (f 0).2 (suLeft a b (fun j=>f j.succ) i) := by
  rw [suLeft,updSucc,suLeft]
  by_cases H:b=(f i.succ).2.1 <;> simp [H,suWordState]
lemma suRight_succ {K L N m:ℕ} (a b:Fin N) (f:Fin (m+1)→MMode K L N) (i:Fin m) :
    suRight a b f i.succ=suCreator (f 0).1 (f 0).2 (suRight a b (fun j=>f j.succ) i) := by
  rw [suRight,updSucc,suRight]
  by_cases H:a=(f i.succ).2.2 <;> simp [H,suWordState]

theorem actual_G_su_slots {K L N m:ℕ} (a b:Fin N) (f:Fin m→MMode K L N) :
    G a b (suWordState (List.ofFn f))=(∑ i:Fin m,suLeft a b f i)-(∑ i:Fin m,suRight a b f i) := by
  induction m with
  | zero=>simp [suWordState,full_G_vacuum]
  | succ m IH=>
    rw [List.ofFn_succ,suWordState,G_su_create_eval,IH,Fin.sum_univ_succ,Fin.sum_univ_succ,
      suLeft_zero,suRight_zero]
    simp only [suLeft_succ,suRight_succ,map_sub,map_sum]
    abel

theorem actual_su_slot_cancel {K L N m : ℕ} (a b : Fin N) (x : Fin m→Label K L)
    (π : Equiv.Perm (Fin m)) (c : Fin m→Fin N) (t : Fin m) :
    suLeft a b (colorWord x π c) t =
      suRight a b (colorWord x π (swapAt a b t c)) (π.symm t) := by
  unfold suLeft suRight colorWord
  simp only [Equiv.apply_symm_apply,swapAt_hit]
  by_cases H:c t=b
  · simp only [H,Equiv.swap_apply_right,if_true]
    exact congrArg (fun f=>suWordState (List.ofFn f)) (swapAt_colorWord a b x π c t H)
  · have E:a≠Equiv.swap a b (c t) := by
      intro E
      apply H
      apply (Equiv.swap a b).injective
      rw [←E,Equiv.swap_apply_right]
    simp [H,Ne.symm H,E]

theorem actual_su_perm_singlet {K L N m:ℕ} (a b:Fin N) (x:Fin (m+2)→Label K L)
    (π:Equiv.Perm (Fin (m+2))) : G a b (suPermTrace (N:=N) x π)=0 := by
  change G a b (∑ c:Fin (m+2)→Fin N,suWordState (List.ofFn (colorWord x π c)))=0
  rw [map_sum]
  simp only [actual_G_su_slots,sum_sub_distrib,sub_eq_zero]
  calc
    _=∑t,∑c:Fin (m+2)→Fin N,suLeft a b (colorWord x π c) t := sum_comm
    _=∑t,∑c:Fin (m+2)→Fin N,suRight a b (colorWord x π (swapAt a b t c)) (π.symm t) := by simp_rw [actual_su_slot_cancel]
    _=∑t,∑c:Fin (m+2)→Fin N,suRight a b (colorWord x π c) (π.symm t) := by
      apply sum_congr rfl
      intro t _
      exact Equiv.sum_comp (swapAt a b t) (fun c:Fin (m+2)→Fin N=>suRight a b (colorWord x π c) (π.symm t))
    _=∑t,∑c:Fin (m+2)→Fin N,suRight a b (colorWord x π c) t :=
      Equiv.sum_comp π.symm (fun t=>∑c:Fin (m+2)→Fin N,suRight a b (colorWord x π c) t)
    _=_:=sum_comm

#print axioms G_su_create_eval
#print axioms actual_G_su_slots
#print axioms actual_su_perm_singlet
end AdS5CFT4.SUSY.FullMixed
