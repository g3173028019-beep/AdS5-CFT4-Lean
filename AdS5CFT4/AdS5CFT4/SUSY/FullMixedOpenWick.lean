import AdS5CFT4.SUSY.FullMixedOpenWickCut
import AdS5CFT4.SUSY.FullMixedOrderedWick

/-! Exact normal-order operator expansion on the same
physical finite-color Fock space. Every right-hand suffix
annihilator is retained instead of prematurely discarded
by a vacuum assumption. This is the free OPE algebra of
arbitrary ordered projected oscillator words. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset BigOperators
open scoped Classical

def taggedRemoveOp {K L N:ℕ}:TaggedWord K L N→Op K L N
  | []=>1
  | r::rs=>suRemove r.2*taggedRemoveOp rs

structure OpenWickHistory (K L N:ℕ) where
  coefficient : ℂ
  creators : TaggedWord K L N
  removers : TaggedWord K L N
  matched : List (ℕ × ℕ)

def openValue {K L N:ℕ}(W:Mix K L N)(H:OpenWickHistory K L N):Mix K L N:=
  H.coefficient • taggedOp H.creators (taggedRemoveOp H.removers W)

def openStep {K L N:ℕ}(x:WickToken K L N)(H:OpenWickHistory K L N):
    List (OpenWickHistory K L N):=
  if x.1 then [⟨H.coefficient,x.2::H.creators,H.removers,H.matched⟩]
  else (partialCuts x.2.2 H.creators).map (fun c=>
      ⟨H.coefficient*c.1,c.2.2,H.removers,(x.2.1,c.2.1)::H.matched⟩) ++
    [⟨H.coefficient*taggedCross x.2.2 H.creators,H.creators,x.2::H.removers,H.matched⟩]

def openHistories {K L N:ℕ}:List (WickToken K L N)→List (OpenWickHistory K L N)
  | []=>[⟨1,[],[],[]⟩]
  | x::xs=>(openHistories xs).flatMap (openStep x)

lemma open_cut_sum {K L N:ℕ}(x:TaggedMode K L N)(H:OpenWickHistory K L N)
    (W:Mix K L N)(cs:List (WickCutRoute K L N)):
    (cs.map (fun c=>openValue W (⟨H.coefficient*c.1,c.2.2,H.removers,
      (x.1,c.2.1)::H.matched⟩:OpenWickHistory K L N))).sum=
      H.coefficient • ((cs.map (cutOn (taggedRemoveOp H.removers W))).sum):=by
  induction cs with
  | nil=>simp
  | cons c cs IH=>
    simp only [List.map_cons,List.sum_cons,IH]
    simp only [openValue,cutOn,smul_add,smul_smul]

lemma actual_open_step {K L N:ℕ}(hN:0<N)(x:WickToken K L N)
    (W:Mix K L N)(H:OpenWickHistory K L N):
    wickOp x (openValue W H)=((openStep x H).map (openValue W)).sum:=by
  by_cases B:x.1=true
  · simp [wickOp,openStep,B,openValue,taggedOp_cons]
  · simp only [wickOp,openStep,if_neg B,openValue,map_smul]
    rw [actual_open_projected_cut hN]
    simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,smul_add,smul_smul,
      taggedRemoveOp,Module.End.mul_apply]
    have A:=open_cut_sum x.2 H W (partialCuts x.2.2 H.creators)
    change _=(List.map (fun c=>openValue W ⟨H.coefficient*c.1,c.2.2,H.removers,
      (x.2.1,c.2.1)::H.matched⟩) (partialCuts x.2.2 H.creators)).sum+_
    rw [A]
    rfl

lemma open_flat_step {K L N:ℕ}(hN:0<N)(x:WickToken K L N)
    (W:Mix K L N)(hs:List (OpenWickHistory K L N)):
    wickOp x ((hs.map (openValue W)).sum)=((hs.flatMap (openStep x)).map (openValue W)).sum:=by
  induction hs with
  | nil=>simp
  | cons H hs IH=>
    simp only [List.map_cons,List.sum_cons,map_add,actual_open_step hN x W H,IH,
      List.flatMap_cons,List.map_append,List.sum_append]

theorem actual_open_Wick {K L N:ℕ}(hN:0<N)(w:List (WickToken K L N))(W:Mix K L N):
    wickWord w W=((openHistories w).map (openValue W)).sum:=by
  induction w with
  | nil=>simp [wickWord,openHistories,openValue,taggedOp_nil,taggedRemoveOp]
  | cons x xs IH=>
    rw [wickWord,Module.End.mul_apply,IH,openHistories,open_flat_step hN]

#print axioms actual_open_Wick
end AdS5CFT4.SUSY.FullMixed
