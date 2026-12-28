import AdS5CFT4.SUSY.FullMixedPartialWick

/-! Operator (not merely vacuum) partial Wick cut on an
arbitrary physical state. An annihilator can either
contract a specific creator or cross ALL creators to act
on the retained right-hand state. The latter carries the
genuine full Koszul sign. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset BigOperators
open scoped Classical

def taggedOp {K L N:ℕ}(w:TaggedWord K L N):Op K L N:=
  suWordOp (w.map Prod.snd)

def taggedCross {K L N:ℕ}(p:MMode K L N)(w:TaggedWord K L N):ℂ:=
  (w.map (fun r=>koszul p.1 r.2.1)).prod

def cutOn {K L N:ℕ}(W:Mix K L N)(c:WickCutRoute K L N):Mix K L N:=
  c.1 • taggedOp c.2.2 W

lemma taggedOp_nil {K L N:ℕ}(W:Mix K L N):taggedOp [] W=W:=rfl

lemma taggedOp_cons {K L N:ℕ}(r:TaggedMode K L N)(w:TaggedWord K L N)(W:Mix K L N):
    taggedOp (r::w) W=suCreator r.2.1 r.2.2 (taggedOp w W):=rfl

lemma cut_on_sum {K L N:ℕ}(r:TaggedMode K L N)(z:ℂ)(cs:List (WickCutRoute K L N))
    (W:Mix K L N):
    (cs.map (fun c=>cutOn W (z*c.1,c.2.1,r::c.2.2))).sum=
      z • suCreator r.2.1 r.2.2 ((cs.map (cutOn W)).sum):=by
  induction cs with
  | nil=>simp
  | cons c cs IH=>
    simp only [List.map_cons,List.sum_cons,IH,map_add]
    simp only [cutOn,taggedOp_cons,map_smul,smul_add,smul_smul]

theorem actual_open_projected_cut {K L N:ℕ}(hN:0<N)(p:MMode K L N)
    (w:TaggedWord K L N)(W:Mix K L N):
    suRemove p (taggedOp w W)=((partialCuts p w).map (cutOn W)).sum+
      taggedCross p w • taggedOp w (suRemove p W):=by
  induction w with
  | nil=>simp [taggedOp_nil,taggedCross,partialCuts]
  | cons r w IH=>
    rw [taggedOp_cons,actual_projectedCAR hN,IH,partialCuts]
    simp only [List.map_cons,List.sum_cons,List.map_map,Function.comp_def,taggedCross,
      List.prod_cons,taggedOp_cons,map_add,map_smul,smul_add,smul_smul,mul_assoc]
    rw [cut_on_sum]
    simp only [cutOn,add_assoc]

#print axioms actual_open_projected_cut
end AdS5CFT4.SUSY.FullMixed
