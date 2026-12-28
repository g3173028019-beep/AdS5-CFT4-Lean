import AdS5CFT4.Perturbative.SL21MixedOccupations

/-! Sparse reduction of the original measured angular action.
First normalize every physical six-constituent assignment using
central charge and actual exterior algebra signs; only THEN sum
the finite scalar coefficients. -/
noncomputable section
namespace AdS5CFT4.Perturbative.HarmonicCut.SL21
open Complex HarmonicCut

def angularWeight(s t:Bool)(y:Sites):ℂ:=
  let w:=basisWord s t
  angularCoeff (leftMoves w y) (rightMoves w y) (stay w y)

noncomputable def actualTerm(s t:Bool)(y:Sites):Graded:=by
  classical
  exact if physical (reassign (basisWord s t) y) then
    angularWeight s t y • val (reassign (basisWord s t) y) else 0

noncomputable def picked(s t S T:Bool)(y:Sites):ℂ:=by
  classical
  exact if physical (reassign (basisWord s t) y) ∧ y[4]?.getD false≠y[5]?.getD false ∧
      y[3]?.getD false=S ∧ y[2]?.getD false=T then
    if y[4]?.getD false then -(angularWeight s t y) else angularWeight s t y
  else 0

def entry(s t S T:Bool):ℂ:=((choices 6).map (picked s t S T)).sum

theorem six_sites(y:Sites)(H:y.length=6):
    ∃p q t s u v:Bool,y=[p,q,t,s,u,v]:=by
  rcases y with _|⟨p,y⟩
  · simp at H
  rcases y with _|⟨q,y⟩
  · simp at H
  rcases y with _|⟨t,y⟩
  · simp at H
  rcases y with _|⟨s,y⟩
  · simp at H
  rcases y with _|⟨u,y⟩
  · simp at H
  rcases y with _|⟨v,y⟩
  · simp at H
  cases y
  · exact ⟨p,q,t,s,u,v,rfl⟩
  · simp at H

theorem reassigned(s t p q T S u v:Bool):
    reassign (basisWord s t) [p,q,T,S,u,v]=actualWord p q T S u v:=rfl

theorem term_expansion(s t:Bool)(y:Sites)(H:y.length=6):
    actualTerm s t y=
      picked s t false false y • basisState false false+
      picked s t false true y • basisState false true+
      picked s t true false y • basisState true false+
      picked s t true true y • basisState true true:=by
  classical
  obtain ⟨p,q,T,S,u,v,rfl⟩:=six_sites y H
  unfold actualTerm picked
  rw [reassigned]
  simp only [reassigned,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  by_cases P:physical (actualWord p q T S u v)
  · by_cases U:u=v
    · subst v
      simp [P,actualWord_pauli]
    · rw [if_pos P,normalize_occupied _ _ _ _ _ _ U P]
      cases S <;>cases T <;>cases u <;>cases v <;>
        simp_all [smul_neg,neg_smul]
  · simp [P]

theorem sum_smul_const{A:Type*}(l:List A)(f:A→ℂ)(v:Graded):
    (l.map (fun x=>f x • v)).sum=(l.map f).sum • v:=by
  induction l with
  | nil=>simp
  | cons x l ih=>simp [ih,add_smul]

theorem expansion(s t:Bool):
    action (basisWord s t)=
      entry s t false false • basisState false false+
      entry s t false true • basisState false true+
      entry s t true false • basisState true false+
      entry s t true true • basisState true true:=by
  classical
  unfold action
  rw [show (basisWord s t).length=6 from rfl]
  have E:((choices 6).map (fun y=>if physical (reassign (basisWord s t) y) then
      algebraMap ℂ Graded (angularCoeff (leftMoves (basisWord s t) y) (rightMoves (basisWord s t) y)
        (stay (basisWord s t) y):ℂ)*val (reassign (basisWord s t) y) else 0))=
      (choices 6).map (actualTerm s t):=by
    apply List.map_congr_left
    intro y _
    simp [actualTerm,angularWeight,Algebra.smul_def]
  rw [E]
  rw [show (choices 6).map (actualTerm s t)= (choices 6).map (fun y=>
      picked s t false false y • basisState false false+
      picked s t false true y • basisState false true+
      picked s t true false y • basisState true false+
      picked s t true true y • basisState true true) by
      apply List.map_congr_left
      intro y hy
      exact term_expansion s t y (size_choice 6 y hy)]
  simp only [List.sum_map_add,sum_smul_const,entry]

#print axioms expansion
end AdS5CFT4.Perturbative.HarmonicCut.SL21
