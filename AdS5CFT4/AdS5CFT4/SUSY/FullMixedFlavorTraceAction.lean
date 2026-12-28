import AdS5CFT4.SUSY.FullMixedFlavorMatrixWard
import AdS5CFT4.SUSY.FullMixedSUGauss
/-! The same actual color-singlet linear flavor generators act
on literal individually traceless SU words by one graded
replacement. Consequently each generator acts on full actual
multitraces without requiring any independent trace basis or
bosonic treatment of odd-letter cyclicity. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset
open SL2Finite (Ix PE)
open scoped Classical BigOperators

lemma flavor_suCreator {K L N:ℕ} (a b c:Label K L) (r:Ix N) (x:Mix K L N) :
    flavorE a b (suCreator c r x)=
      (if b=c then suCreator a r x else 0)+legSign a b c • suCreator c r (flavorE a b x) := by
  have E (q:Ix N) : flavorE a b (create (c,q) x)=
      (if b=c then create (a,q) x else 0)+legSign a b c • create (c,q) (flavorE a b x) := by
    have H:=LinearMap.congr_fun (flavor_leg_create a b c q) x
    change flavorE a b (create (c,q) x)-legSign a b c • create (c,q) (flavorE a b x)=
      (if b=c then create (a,q) else 0) x at H
    exact eq_add_of_sub_eq (by simpa only [op_ite_read] using H)
  unfold suCreator projectedMode modeLinear
  simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.sum_apply,LinearMap.smul_apply,
    Cmat,map_sum,map_smul,E,smul_add,smul_sum,smul_smul,sum_add_distrib]
  by_cases H:b=c <;> simp [H,smul_smul,mul_comm]
  
lemma flavor_vacuum {K L N:ℕ} (a b:Label K L) : flavorE a b (vacuum K L N)=0 := by
  simp [flavorE,bilinear,LinearMap.sum_apply,Module.End.mul_apply,remove_vac]

private lemma replaceZero {A:Type*} {m:ℕ} (f:Fin (m+1)→A) (v:A) :
    List.ofFn (Function.update f 0 v)=v::List.ofFn (fun i=>f i.succ) := by
  rw [List.ofFn_succ]
  simp [Function.update]

private lemma replaceSucc {A:Type*} {m:ℕ} (f:Fin (m+1)→A) (i:Fin m) (v:A) :
    List.ofFn (Function.update f i.succ v)=f 0::List.ofFn (Function.update (fun j=>f j.succ) i v) := by
  rw [List.ofFn_succ]
  have H:Function.update f i.succ v 0=f 0 := Function.update_of_ne (Ne.symm (Fin.succ_ne_zero i)) _ _
  rw [H]
  congr 1
  apply congrArg List.ofFn
  funext j
  by_cases E:j=i <;> simp [Function.update,E,Fin.succ_inj]

def flavorWordPhase {K L N m:ℕ} (a b:Label K L) (f:Fin m→MMode K L N) (i:Fin m) : ℂ :=
  (((List.ofFn f).take i.val).map (fun c=>legSign a b c.1)).prod

def flavorSlot {K L N m:ℕ} (a b:Label K L) (f:Fin m→MMode K L N) (i:Fin m) : Mix K L N :=
  flavorWordPhase a b f i •
    (if b=(f i).1 then suWordState (List.ofFn (Function.update f i (a,(f i).2))) else 0)

lemma flavorSlot_zero {K L N m:ℕ} (a b:Label K L) (f:Fin (m+1)→MMode K L N) :
    flavorSlot a b f 0=if b=(f 0).1 then suCreator a (f 0).2 (suWordState (List.ofFn fun i=>f i.succ)) else 0 := by
  rw [flavorSlot,replaceZero]
  simp [flavorWordPhase,suWordState]

lemma flavorSlot_succ {K L N m:ℕ} (a b:Label K L) (f:Fin (m+1)→MMode K L N) (i:Fin m) :
    flavorSlot a b f i.succ=
      legSign a b (f 0).1 • suCreator (f 0).1 (f 0).2 (flavorSlot a b (fun j=>f j.succ) i) := by
  rw [flavorSlot,replaceSucc,flavorSlot]
  have E:flavorWordPhase a b f i.succ=legSign a b (f 0).1*flavorWordPhase a b (fun j=>f j.succ) i := by
    simp [flavorWordPhase,List.ofFn_succ,List.take_succ_cons]
  rw [E]
  by_cases H:b=(f i.succ).1 <;> simp [H,suWordState,map_smul,smul_smul]

theorem actual_flavor_su_tuple {K L N m:ℕ} (a b:Label K L) (f:Fin m→MMode K L N) :
    flavorE a b (suWordState (List.ofFn f))=∑i:Fin m,flavorSlot a b f i := by
  induction m with
  | zero=>simp [suWordState,flavor_vacuum]
  | succ m IH=>
    rw [List.ofFn_succ,suWordState,flavor_suCreator,IH,Fin.sum_univ_succ,flavorSlot_zero]
    simp only [flavorSlot_succ,map_sum,smul_sum]

def flavorLabelPhase {K L m:ℕ} (a b:Label K L) (x:Fin m→Label K L) (i:Fin m) : ℂ :=
  (((List.ofFn x).take i.val).map (legSign a b)).prod

lemma color_flavor_phase {K L N m:ℕ} (a b:Label K L) (x:Fin m→Label K L)
    (π:Equiv.Perm (Fin m)) (c:Fin m→Fin N) (i:Fin m) :
    flavorWordPhase a b (colorWord x π c) i=flavorLabelPhase a b x i := by
  rw [flavorWordPhase,flavorLabelPhase,List.map_take,List.map_take]
  simp [List.map_ofFn,colorWord,Function.comp_def]

lemma flavor_color_update {K L N m:ℕ} (a:Label K L) (x:Fin m→Label K L)
    (π:Equiv.Perm (Fin m)) (c:Fin m→Fin N) (i:Fin m) :
    Function.update (colorWord x π c) i (a,(colorWord x π c i).2)=
      colorWord (Function.update x i a) π c := by
  funext j
  by_cases E:j=i <;> simp [E,colorWord,Function.update]

theorem actual_flavor_su_trace {K L N m:ℕ} (a b:Label K L) (x:Fin (m+2)→Label K L)
    (π:Equiv.Perm (Fin (m+2))) :
    flavorE a b (suPermTrace (N:=N) x π)=∑i:Fin (m+2),
      flavorLabelPhase a b x i • (if b=x i then suPermTrace (Function.update x i a) π else 0) := by
  change flavorE a b (∑c:Fin (m+2)→Fin N,suWordState (List.ofFn (colorWord x π c)))=_
  rw [map_sum]
  simp_rw [actual_flavor_su_tuple]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [flavorSlot,color_flavor_phase,←smul_sum]
  have E (c:Fin (m+2)→Fin N) : (colorWord x π c i).1=x i := rfl
  simp only [E]
  by_cases H:b=x i
  · simp only [if_pos H]
    congr 1
    change (∑c:Fin (m+2)→Fin N,suWordState (List.ofFn (Function.update (colorWord x π c) i (a,(colorWord x π c i).2))))=
      ∑c:Fin (m+2)→Fin N,suWordState (List.ofFn (colorWord (Function.update x i a) π c))
    apply sum_congr rfl
    intro c _
    rw [flavor_color_update]
  · simp only [if_neg H,sum_const_zero,smul_zero]

#print axioms flavor_suCreator
#print axioms actual_flavor_su_tuple
#print axioms actual_flavor_su_trace
end AdS5CFT4.SUSY.FullMixed
