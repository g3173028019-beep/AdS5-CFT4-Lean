import AdS5CFT4.SUSY.CoulombMHVAllObstruction
/-! A true momentum-conserving complex massless chart for every
even multiplicity 2+2Q (Q>=2), with nonzero negative bracket,
both comparator spinors, and a nonvanishing shift coefficient.
The positive legs have alternating anti-Weyl spinors e0,e1. -/
noncomputable section
namespace AdS5CFT4.SUSY.Ward.CoulombAll
open Finset
open scoped BigOperators
abbrev Pos (q:ℕ):=Fin q×Fin 2
abbrev Legs (q:ℕ):=Fin 2⊕Pos q
def legs (q:ℕ):Legs q≃Fin (2+q*2):=
    (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv
def neg (q:ℕ)(i:Fin 2):Fin (2+q*2):=legs q (Sum.inl i)
def pos (q:ℕ)(i:Pos q):Fin (2+q*2):=legs q (Sum.inr i)
def e (j a:Fin 2):ℂ:=if j=a then 1 else 0
def rawU (q:ℕ):Legs q→Weyl
  | Sum.inl i=>e i
  | Sum.inr (_i,j)=>fun a=> -(1/(q:ℂ))*e (1-j) a
def rawV (q:ℕ):Legs q→Weyl
  | Sum.inl i=>e (1-i)
  | Sum.inr (_i,j)=>e j
def U (q:ℕ):S (2+q*2):=fun i=>rawU q ((legs q).symm i)
def V (q:ℕ):S (2+q*2):=fun i=>rawV q ((legs q).symm i)
@[simp] lemma U_neg (q:ℕ)(i:Fin 2):U q (neg q i)=e i:=by simp [U,neg,rawU]
@[simp] lemma V_neg (q:ℕ)(i:Fin 2):V q (neg q i)=e (1-i):=by simp [V,neg,rawV]
@[simp] lemma U_pos (q:ℕ)(i:Pos q):U q (pos q i)=fun a=>-(1/(q:ℂ))*e (1-i.2) a :=by
  simp [U,pos,rawU]
@[simp] lemma V_pos (q:ℕ)(i:Pos q):V q (pos q i)=e i.2:=by simp [V,pos,rawV]
theorem actual_momentum (q:ℕ)(H:0<q)(a d:Fin 2):totalP (U q) (V q) a d=0:=by
  unfold totalP momentum
  rw [←Equiv.sum_comp (legs q) (fun i=>U q i a*V q i d),Fintype.sum_sum_type,Fintype.sum_prod_type]
  change ((∑i:Fin 2,U q (neg q i) a*V q (neg q i) d)+
    ∑i:Fin q,∑j:Fin 2,U q (pos q (i,j)) a*V q (pos q (i,j)) d)=0
  simp only [U_neg,V_neg,U_pos,V_pos]
  have N:(q:ℂ)≠0:=by exact_mod_cast Nat.ne_of_gt H
  fin_cases a <;>fin_cases d <;>
    norm_num [Fin.sum_univ_two,e,Finset.sum_const] <;>field_simp [N] <;>ring

theorem negative_minor (q:ℕ):bracket (U q) (neg q 0) (neg q 1)=1:=by
  norm_num [bracket,e]
theorem comparison_minor (q:ℕ)(i j:Fin q):
    bracket (U q) (pos q (i,0)) (pos q (j,1))= -(1/(q:ℂ))^2:=by
  simp [bracket,e]
  ring
theorem moving_minor (q:ℕ)(i:Fin q):bracket (V q) (neg q 1) (pos q (i,1))=1:=by
  norm_num [bracket,e]

theorem regular_chart (q:ℕ)(H:1<q):
    ∃r s t a b:Fin (2+q*2),r≠s ∧ r≠t ∧ s≠t ∧
      (a≠r∧a≠s∧a≠t)∧(b≠r∧b≠s∧b≠t)∧
      bracket (U q) r s≠0∧bracket (U q) a b≠0∧bracket (V q) s t≠0 :=by
  let i:Fin q:=⟨0,by omega⟩
  let j:Fin q:=⟨1,by omega⟩
  refine ⟨neg q 0,neg q 1,pos q (i,1),pos q (i,0),pos q (j,1),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try {simp [neg,pos,(legs q).injective.eq_iff,i,j]}
  · rw [negative_minor]
    norm_num
  · rw [comparison_minor]
    have N:(q:ℂ)≠0:=by exact_mod_cast Nat.ne_of_gt (show 0<q by omega)
    exact neg_ne_zero.mpr (pow_ne_zero 2 (div_ne_zero (by norm_num) N))
  · rw [moving_minor]
    norm_num

#print axioms actual_momentum
#print axioms regular_chart
end AdS5CFT4.SUSY.Ward.CoulombAll
