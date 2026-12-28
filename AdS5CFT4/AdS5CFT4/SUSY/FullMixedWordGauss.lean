import AdS5CFT4.SUSY.FullMixedWordHamiltonian
import Mathlib.Algebra.BigOperators.Fin
/-! Actual Gauss generator as a sum of the infinitesimal left
and right color replacements on every slot of a mixed creator
word. Even Gauss action has no spurious fermion sign. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset
open scoped Classical BigOperators

lemma full_G_vacuum {K L N : ℕ} (a b : Fin N) :
    G a b (vacuum K L N)=0 := by
  unfold G
  simp only [LinearMap.sum_apply,LinearMap.sub_apply,Module.End.mul_apply,remove_vac,map_zero,sub_self,sum_const_zero]

lemma G_create_eval {K L N : ℕ} (a b : Fin N) (p : MMode K L N) (v : Mix K L N) :
    G a b (create p v) = create p (G a b v)+
      (if b=p.2.1 then create (p.1,a,p.2.2) v else 0)-
      (if a=p.2.2 then create (p.1,p.2.1,b) v else 0) := by
  rcases p with ⟨x,i,j⟩
  have E := congrArg (fun M : Op K L N=>M v) (actual_G_create a b x i j)
  simp only [comm,LinearMap.sub_apply,Module.End.mul_apply,apply_ite,LinearMap.zero_apply] at E
  have H:=eq_add_of_sub_eq E
  rw [H]
  by_cases P:b=i <;> by_cases Q:a=j <;> simp [P,Q,LinearMap.sub_apply] <;> abel

private lemma ofFn_update_zero {A : Type*} {m : ℕ} (f : Fin (m+1)→A) (v : A) :
  List.ofFn (Function.update f 0 v)=v::List.ofFn (fun j=>f j.succ) := by
  rw [List.ofFn_succ]
  simp [Function.update]

private lemma ofFn_update_succ {A : Type*} {m : ℕ} (f : Fin (m+1)→A) (i : Fin m) (v : A) :
  List.ofFn (Function.update f i.succ v)=f 0::List.ofFn (Function.update (fun j=>f j.succ) i v) := by
  rw [List.ofFn_succ]
  have H : Function.update f i.succ v 0=f 0 := by
    rw [Function.update_of_ne (Ne.symm (Fin.succ_ne_zero i))]
  rw [H]
  congr 1
  apply congrArg List.ofFn
  funext j
  by_cases E:j=i <;> simp [Function.update,E,Fin.succ_inj]

def leftSlot {K L N m : ℕ} (a b : Fin N) (f : Fin m→MMode K L N) (i : Fin m) : Mix K L N :=
    if b=(f i).2.1 then wordState (List.ofFn (Function.update f i ((f i).1,a,(f i).2.2))) else 0

def rightSlot {K L N m : ℕ} (a b : Fin N) (f : Fin m→MMode K L N) (i : Fin m) : Mix K L N :=
    if a=(f i).2.2 then wordState (List.ofFn (Function.update f i ((f i).1,(f i).2.1,b))) else 0

lemma leftSlot_zero {K L N m : ℕ} (a b : Fin N) (f : Fin (m+1)→MMode K L N) :
    leftSlot a b f 0 = if b=(f 0).2.1 then create ((f 0).1,a,(f 0).2.2) (wordState (List.ofFn fun i=>f i.succ)) else 0 := by
  rw [leftSlot,ofFn_update_zero]
  rfl
lemma rightSlot_zero {K L N m : ℕ} (a b : Fin N) (f : Fin (m+1)→MMode K L N) :
    rightSlot a b f 0 = if a=(f 0).2.2 then create ((f 0).1,(f 0).2.1,b) (wordState (List.ofFn fun i=>f i.succ)) else 0 := by
  rw [rightSlot,ofFn_update_zero]
  rfl
lemma leftSlot_succ {K L N m : ℕ} (a b : Fin N) (f : Fin (m+1)→MMode K L N) (i : Fin m) :
    leftSlot a b f i.succ = create (f 0) (leftSlot a b (fun j=>f j.succ) i) := by
  rw [leftSlot,ofFn_update_succ,leftSlot]
  by_cases H:b=(f i.succ).2.1 <;> simp [H,wordState]
lemma rightSlot_succ {K L N m : ℕ} (a b : Fin N) (f : Fin (m+1)→MMode K L N) (i : Fin m) :
    rightSlot a b f i.succ = create (f 0) (rightSlot a b (fun j=>f j.succ) i) := by
  rw [rightSlot,ofFn_update_succ,rightSlot]
  by_cases H:a=(f i.succ).2.2 <;> simp [H,wordState]

theorem actual_G_slots {K L N m : ℕ} (a b : Fin N) (f : Fin m→MMode K L N) :
    G a b (wordState (List.ofFn f))=(∑ i:Fin m,leftSlot a b f i)-(∑ i:Fin m,rightSlot a b f i) := by
  induction m with
  | zero => simp [wordState, full_G_vacuum]
  | succ m IH =>
    rw [List.ofFn_succ,wordState,G_create_eval,IH,Fin.sum_univ_succ,Fin.sum_univ_succ,
      leftSlot_zero,rightSlot_zero]
    simp only [leftSlot_succ,rightSlot_succ,map_sub,map_sum]
    abel

#print axioms G_create_eval
#print axioms actual_G_slots
end AdS5CFT4.SUSY.FullMixed
