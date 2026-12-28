import AdS5CFT4.SUSY.FullMixedTransposeSUTrace
import AdS5CFT4.SUSY.FullMixedPositionCut
/-! Physical trace-free creators on each slot of a genuine
mixed word. Their annihilation is the same graded cut with
the projected color metric (E_{ij}-\delta_{ij}I/N), not with
the unconstrained U(N) delta masquerading as an SU(N) delta. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset
open SL2Finite (Ix PE)
open scoped Classical BigOperators

def suWordState {K L N : ℕ} : Word K L N→Mix K L N
  | [] => vacuum K L N
  | p::ps => suCreator p.1 p.2 (suWordState ps)

def suDelta {K L N : ℕ} (p q : MMode K L N) : ℂ :=
  ∑r:Ix N,PE (1/(N:ℂ)) q.2 r.1 r.2 * δ p (q.1,r)

lemma suDelta_read {K L N : ℕ} (p q : MMode K L N) :
    suDelta p q=if p.1=q.1 then PE (1/(N:ℂ)) q.2 p.2.1 p.2.2 else 0 := by
  rcases p with ⟨a,p⟩
  rcases q with ⟨b,q⟩
  change (∑r:Ix N,PE (1/(N:ℂ)) q r.1 r.2*δ (a,p) (b,r)) =
    if a=b then PE (1/(N:ℂ)) q p.1 p.2 else 0
  by_cases H:a=b
  · subst b
    simp only [δ,Prod.mk.injEq,true_and,if_pos rfl,mul_ite,mul_one,mul_zero]
    simp
  · simp [δ,Prod.mk.injEq,H]

theorem actual_suCAR {K L N : ℕ} (p q : MMode K L N) (v:Mix K L N) :
    remove p (suCreator q.1 q.2 v)=
      suDelta p q • v+koszul p.1 q.1 • suCreator q.1 q.2 (remove p v) := by
  unfold suCreator projectedMode modeLinear suDelta
  simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.sum_apply,LinearMap.smul_apply,
    Cmat,map_sum,map_smul,car_eval,smul_add,smul_smul,sum_add_distrib,sum_smul,smul_sum]
  congr 1
  apply sum_congr rfl
  intro r _
  rw [mul_comm]

lemma actual_su_remove_positions {K L N : ℕ} (p : MMode K L N) (w : Word K L N) :
    remove p (suWordState w)=∑ i:Fin w.length,
      (prefixSign p.1 w i.val*suDelta p (w.get i)) • suWordState (w.eraseIdx i.val) := by
  induction w with
  | nil => simp [suWordState,remove_vac]
  | cons q w IH =>
    simp only [suWordState,actual_suCAR,IH]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [List.get_cons_zero,List.eraseIdx_cons_zero,prefixSign,List.take_zero,List.map_nil,List.prod_nil,one_mul,
      List.get_cons_succ,List.eraseIdx_cons_succ,List.take_succ_cons,List.map_cons,List.prod_cons]
    simp only [map_sum,map_smul,smul_sum,smul_smul,suWordState,mul_assoc]
    simp [Fin.val_succ,List.get_eq_getElem,List.take_succ_cons,mul_assoc,suWordState]

lemma actual_su_double_positions {K L N : ℕ} (p q : MMode K L N) (w : Word K L N) :
    remove q (remove p (suWordState w))=∑ i:Fin w.length,∑ j:Fin (w.eraseIdx i.val).length,
      (prefixSign p.1 w i.val*suDelta p (w.get i)*
        (prefixSign q.1 (w.eraseIdx i.val) j.val*suDelta q ((w.eraseIdx i.val).get j))) •
        suWordState ((w.eraseIdx i.val).eraseIdx j.val) := by
  rw [actual_su_remove_positions]
  simp only [map_sum,map_smul,actual_su_remove_positions,smul_sum,smul_smul]

#print axioms actual_suCAR
#print axioms actual_su_double_positions
end AdS5CFT4.SUSY.FullMixed
