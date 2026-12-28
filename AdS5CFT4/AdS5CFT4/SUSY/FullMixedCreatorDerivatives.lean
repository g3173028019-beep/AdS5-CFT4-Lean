import AdS5CFT4.SUSY.FullMixedExtremalCreator

/-! Exact interaction cuts on the normal-ordered product of
two physical graded creator words, acting on any right-hand
Fock state (not merely the vacuum). The original traceless
matrix-unit covariance occurs in each derivative. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset BigOperators
open scoped Classical

def crossing {K L N:ℕ}(p:Label K L)(w:Word K L N):ℂ:=
  (w.map (fun q=>koszul p q.1)).prod

def creatorCut {K L N:ℕ}(p:MMode K L N):Word K L N→Op K L N
  | []=>0
  | q::qs=>suDelta p q • suWordOp qs+
    koszul p.1 q.1 • (suCreator q.1 q.2*creatorCut p qs)

theorem actual_creator_derivative {K L N:ℕ}(p:MMode K L N)(w:Word K L N)(W:Mix K L N):
    remove p (suWordOp w W)=creatorCut p w W+
      crossing p.1 w • suWordOp w (remove p W):=by
  induction w with
  | nil=>simp [suWordOp,creatorCut,crossing,Module.End.one_apply]
  | cons q qs IH=>
    simp only [suWordOp,Module.End.mul_apply,actual_suCAR,IH,creatorCut,crossing,List.map_cons,
      List.prod_cons,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,smul_add,smul_smul,
      add_assoc,mul_assoc]

def doubleCreatorCut {K L N:ℕ}(p q:MMode K L N):Word K L N→Op K L N
  | []=>0
  | r::rs=>suDelta p r • creatorCut q rs+
    (koszul p.1 r.1*suDelta q r) • creatorCut p rs+
    (koszul p.1 r.1*koszul q.1 r.1) • (suCreator r.1 r.2*doubleCreatorCut p q rs)

/-- First hit lands on the left creator word, second traverses
the remaining left word with precisely its Koszul sign. -/
def leftCrossCut {K L N:ℕ}(p q:MMode K L N):Word K L N→Op K L N
  | []=>0
  | r::rs=>(suDelta p r*crossing q.1 rs) • suWordOp rs+
    (koszul p.1 r.1*koszul q.1 r.1) • (suCreator r.1 r.2*leftCrossCut p q rs)

lemma actual_second_on_first_cut {K L N:ℕ}(p q:MMode K L N)(w:Word K L N)(W:Mix K L N):
    remove q (creatorCut p w W)=doubleCreatorCut p q w W+
      leftCrossCut p q w (remove q W):=by
  induction w with
  | nil=>simp [creatorCut,doubleCreatorCut,leftCrossCut]
  | cons r rs IH=>
    simp only [creatorCut,LinearMap.add_apply,LinearMap.smul_apply,Module.End.mul_apply,map_add,map_smul,
      actual_suCAR,actual_creator_derivative q rs,IH,doubleCreatorCut,leftCrossCut,
      smul_add,smul_smul,mul_assoc]
    abel

/-- The full two-annihilator action on a product. The first
term hits only the left word, the middle two hit separate
words in the two orientations, and the last only the suffix.
The signs cannot be replaced by a bosonic Leibniz rule. -/
theorem actual_double_creator_derivative {K L N:ℕ}(p q:MMode K L N)(w:Word K L N)(W:Mix K L N):
    remove q (remove p (suWordOp w W))=doubleCreatorCut p q w W+
      leftCrossCut p q w (remove q W)+
      crossing p.1 w • creatorCut q w (remove p W)+
      (crossing p.1 w*crossing q.1 w) • suWordOp w (remove q (remove p W)):=by
  rw [actual_creator_derivative,map_add,map_smul,actual_second_on_first_cut,
    actual_creator_derivative q w,smul_add,smul_smul]
  abel

theorem actual_left_vac {K L N:ℕ}(p q:MMode K L N)(w:Word K L N):
    doubleCreatorCut p q w (vacuum K L N)=remove q (remove p (suWordState w)):=by
  rw [←suWordOp_vac,actual_double_creator_derivative]
  simp [remove_vac]

#print axioms actual_creator_derivative
#print axioms actual_double_creator_derivative
#print axioms actual_left_vac
end AdS5CFT4.SUSY.FullMixed
