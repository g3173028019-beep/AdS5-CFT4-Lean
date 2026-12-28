import AdS5CFT4.SUSY.FullMixedPartialWick

/-! Exact arbitrary ordered products of SU-projected
oscillators, including non-extremal insertions. Each
annihilator is matched to a still-unmatched creator on its
right. The route ledger stores the actual labeled pairs.
The physical vacuum matrix element keeps exactly completed
matchings; independent color covariance and signs are
read from the original CCR/CAR, not posited Wick rules. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset BigOperators
open scoped Classical

/-- true=creation, false=annihilation; tag is the original
ordered external slot (possibly including a block label). -/
abbrev WickToken (K L N:ℕ):=Bool × TaggedMode K L N

def wickOp {K L N:ℕ}(x:WickToken K L N):Op K L N:=
  if x.1 then suCreator x.2.2.1 x.2.2.2 else suRemove x.2.2

def wickWord {K L N:ℕ}:List (WickToken K L N)→Op K L N
  | []=>1
  | x::xs=>wickOp x * wickWord xs

structure WickHistory (K L N:ℕ) where
  coeff : ℂ
  pending : TaggedWord K L N
  pairs : List (ℕ × ℕ)

def historyValue {K L N:ℕ}(H:WickHistory K L N):Mix K L N:=
  H.coeff • taggedState H.pending

def initHistory (K L N:ℕ):WickHistory K L N:=⟨1,[],[]⟩

def wickStep {K L N:ℕ}(x:WickToken K L N)(H:WickHistory K L N):
    List (WickHistory K L N):=
  if x.1 then [⟨H.coeff,x.2::H.pending,H.pairs⟩]
  else (partialCuts x.2.2 H.pending).map (fun c=>
    ⟨H.coeff*c.1,c.2.2,(x.2.1,c.2.1)::H.pairs⟩)

def wickHistories {K L N:ℕ}:List (WickToken K L N)→List (WickHistory K L N)
  | []=>[initHistory K L N]
  | x::xs=>(wickHistories xs).flatMap (wickStep x)

lemma history_cut_sum {K L N:ℕ}(x:TaggedMode K L N)(H:WickHistory K L N)
    (cs:List (WickCutRoute K L N)):
    (cs.map (fun c=>historyValue (⟨H.coeff*c.1,c.2.2,(x.1,c.2.1)::H.pairs⟩
      :WickHistory K L N))).sum=H.coeff • ((cs.map cutValue).sum):=by
  induction cs with
  | nil=>simp
  | cons c cs IH=>
    simp only [List.map_cons,List.sum_cons,IH]
    simp only [historyValue,cutValue,
      smul_add,smul_smul]

lemma actual_wick_step {K L N:ℕ}(hN:0<N)(x:WickToken K L N)
    (H:WickHistory K L N):
    wickOp x (historyValue H)=((wickStep x H).map historyValue).sum:=by
  by_cases B:x.1=true
  · simp [wickOp,wickStep,B,historyValue,tagged_cons]
  · simp only [wickOp,wickStep,if_neg B,historyValue,map_smul]
    rw [actual_partial_projected_cut hN]
    simp only [List.map_map,Function.comp_def]
    exact (history_cut_sum x.2 H _).symm

lemma history_flat_step {K L N:ℕ}(hN:0<N)(x:WickToken K L N)
    (hs:List (WickHistory K L N)):
    wickOp x ((hs.map historyValue).sum)=((hs.flatMap (wickStep x)).map historyValue).sum:=by
  induction hs with
  | nil=>simp
  | cons H hs IH=>
    simp only [List.map_cons,List.sum_cons,map_add,actual_wick_step hN x H,IH,
      List.flatMap_cons,List.map_append,List.sum_append]

theorem actual_ordered_Wick {K L N:ℕ}(hN:0<N)(w:List (WickToken K L N)):
    wickWord w (vacuum K L N)=((wickHistories w).map historyValue).sum:=by
  induction w with
  | nil=>simp [wickWord,wickHistories,historyValue,initHistory,Module.End.one_apply]
  | cons x xs IH=>
    rw [wickWord,Module.End.mul_apply,IH,wickHistories,history_flat_step hN]

lemma vacuum_tagged {K L N:ℕ}(w:TaggedWord K L N):
    gram (vacuum K L N) (taggedState w)=if w=[] then 1 else 0:=by
  cases w with
  | nil=>simp [vacuum_norm]
  | cons r rs=>
    rw [if_neg (List.cons_ne_nil _ _),tagged_cons]
    have A:=su_mode_adjoint r.2 (taggedState rs) (vacuum K L N)
    rw [projected_remove_vac,gram_zero_right] at A
    simpa only [gram_hermitian,star_zero] using congrArg star A

def vacuumRead {K L N:ℕ}(H:WickHistory K L N):ℂ:=
  if H.pending=[] then H.coeff else 0

lemma vacuum_history_sum {K L N:ℕ}(hs:List (WickHistory K L N)):
    gram (vacuum K L N) ((hs.map historyValue).sum)=(hs.map vacuumRead).sum:=by
  induction hs with
  | nil=>simp
  | cons H hs IH=>
    simp only [List.map_cons,List.sum_cons,gram_add_right,IH,historyValue,
      gram_smul_right,vacuum_tagged,vacuumRead]
    split <;>simp_all

theorem actual_vacuum_Wick {K L N:ℕ}(hN:0<N)(w:List (WickToken K L N)):
    gram (vacuum K L N) (wickWord w (vacuum K L N))=
      ((wickHistories w).map vacuumRead).sum:=by
  rw [actual_ordered_Wick hN,vacuum_history_sum]

#print axioms actual_ordered_Wick
#print axioms actual_vacuum_Wick
end AdS5CFT4.SUSY.FullMixed
