import AdS5CFT4.SUSY.FullMixedExtremalCreator

/-! The literal graded partial contractions of any finite
ordered traceless creator word. A cut chooses ONE physical
position, with its preceding-odd sign, and retains all
other positions in their original order. The tag records
the actual chosen position even for repeated identical
modes. No independence of color traces is assumed. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset BigOperators
open scoped Classical

abbrev TaggedMode (K L N:ℕ):=ℕ × MMode K L N
abbrev TaggedWord (K L N:ℕ):=List (TaggedMode K L N)
abbrev WickCutRoute (K L N:ℕ):=ℂ × (ℕ × TaggedWord K L N)

def taggedState {K L N:ℕ}(w:TaggedWord K L N):Mix K L N:=
  suWordState (w.map Prod.snd)

@[simp] lemma tagged_nil {K L N:ℕ}:taggedState ([]:TaggedWord K L N)=vacuum K L N:=rfl

lemma tagged_cons {K L N:ℕ}(r:TaggedMode K L N)(w:TaggedWord K L N):
    taggedState (r::w)=suCreator r.2.1 r.2.2 (taggedState w):=rfl

/-- Each list member is a single contraction history, not a
set; identical residual words with different tags retain
their genuine multiplicities. -/
def partialCuts {K L N:ℕ}(p:MMode K L N):TaggedWord K L N→List (WickCutRoute K L N)
  | []=>[]
  | r::rs=>(suDelta p r.2,r.1,rs)::
      (partialCuts p rs).map (fun c=>(koszul p.1 r.2.1*c.1,c.2.1,r::c.2.2))

def cutValue {K L N:ℕ}(c:WickCutRoute K L N):Mix K L N:=c.1 • taggedState c.2.2

lemma cut_sum_map {K L N:ℕ}(r:TaggedMode K L N)(z:ℂ)(cs:List (WickCutRoute K L N)):
    (cs.map (fun c=>cutValue (z*c.1,c.2.1,r::c.2.2))).sum=
      z • suCreator r.2.1 r.2.2 ((cs.map cutValue).sum):=by
  induction cs with
  | nil=>simp
  | cons c cs IH=>
    simp only [List.map_cons,List.sum_cons,IH,map_add]
    simp only [cutValue,tagged_cons,map_smul,
      smul_add,smul_smul]

theorem actual_partial_projected_cut {K L N:ℕ}(hN:0<N)(p:MMode K L N)
    (w:TaggedWord K L N):
    suRemove p (taggedState w)=((partialCuts p w).map cutValue).sum:=by
  induction w with
  | nil=>simp [partialCuts,projected_remove_vac]
  | cons r w IH=>
    rw [tagged_cons,actual_projectedCAR hN,IH,partialCuts]
    simp only [List.map_cons,List.sum_cons,List.map_map,Function.comp_def]
    rw [cut_sum_map]
    rfl

lemma partialCuts_length {K L N:ℕ}(p:MMode K L N)(w:TaggedWord K L N):
    (partialCuts p w).length=w.length:=by
  induction w with
  | nil=>rfl
  | cons r rs IH=>simp [partialCuts,IH]

/-- A route is precisely a deletion from the original word;
the tags and order of every uncontracted slot remain. -/
lemma partialCuts_position {K L N:ℕ}(p:MMode K L N)(w:TaggedWord K L N)
    (c:WickCutRoute K L N)(hc:c∈partialCuts p w):
    ∃u v:TaggedWord K L N, ∃r:TaggedMode K L N,
      w=u++r::v ∧ c.2.1=r.1 ∧ c.2.2=u++v ∧
      c.1=(u.map (fun t=>koszul p.1 t.2.1)).prod*suDelta p r.2:=by
  induction w generalizing c with
  | nil=>simp [partialCuts] at hc
  | cons t ts IH=>
    simp only [partialCuts,List.mem_cons,List.mem_map] at hc
    rcases hc with h|⟨d,hd,rfl⟩
    · subst c
      exact ⟨[],ts,t,rfl,rfl,rfl,by simp⟩
    · obtain ⟨u,v,r,W,T,R,Z⟩:=IH d hd
      refine ⟨t::u,v,r,?_,T,?_,?_⟩
      · rw [W];rfl
      · change t::d.2.2=(t::u)++v
        rw [R];rfl
      · change koszul p.1 t.2.1*d.1=_
        rw [Z]
        simp [mul_assoc]

theorem partialCuts_residual_length {K L N:ℕ}(p:MMode K L N)
    (w:TaggedWord K L N)(c:WickCutRoute K L N)(hc:c∈partialCuts p w):
    c.2.2.length+1=w.length:=by
  obtain ⟨u,v,r,W,_,R,_⟩:=partialCuts_position p w c hc
  rw [W,R]
  simp only [List.length_append,List.length_cons]
  omega

#print axioms actual_partial_projected_cut
#print axioms partialCuts_position
#print axioms partialCuts_residual_length
end AdS5CFT4.SUSY.FullMixed
