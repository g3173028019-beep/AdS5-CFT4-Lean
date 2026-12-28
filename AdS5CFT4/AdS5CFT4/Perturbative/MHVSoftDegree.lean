import AdS5CFT4.Perturbative.MHVSoftGrassmannSeries

/-! The true single soft leg has only four independent
Grassmann coordinates. Although the exact multilinear
sum starts with eight Q slots, any term selecting more
than four soft factors vanishes by actual exterior
alternation: two selected slots necessarily share an
R flavor, and after scalar extraction insert the same
soft-leg basis coordinate. Hence the exact MHV soft
polynomial ends at degree four. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MHVSoft
open Finset AdS5CFT4.SUSY
open scoped Classical
variable {n:ℕ}

def softUnit (A:Fin 4):Ward.LegVector (n+1):=
  fun p=>if p.1=Fin.last n ∧ p.2=A then 1 else 0

theorem soft_factor_rank_one(s:Weyl)(k:Fin 8):
    softFactors (n:=n) s k=
      s (Ward.order.symm k).2 • softUnit (Ward.order.symm k).1:=by
  funext p
  rcases p with ⟨i,b⟩
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simp [softFactors,Ward.qFactors,Ward.qVector,append_soft,softUnit]
  · simp [softFactors,Ward.qFactors,Ward.qVector,append_hard,softUnit]

theorem repeated_flavor {S:Finset (Fin 8)}(H:4<S.card):
    ∃i∈S,∃j∈S,i≠j ∧ (Ward.order.symm i).1=(Ward.order.symm j).1:=by
  let f:Fin 8→Fin 4:=fun i=>(Ward.order.symm i).1
  have A:¬Set.InjOn f (↑S:Set (Fin 8)):=by
    intro K
    have W:=Finset.card_image_of_injOn K
    have V:=Finset.card_le_univ (S.image f)
    rw [W,Fintype.card_fin] at V
    omega
  unfold Set.InjOn at A
  push_neg at A
  obtain ⟨i,I,j,J,E,D⟩:=A
  exact ⟨i,I,j,J,D,E⟩

theorem actual_degree_four(u:Fin n→Weyl)(s:Weyl)(S:Finset (Fin 8))(H:4<S.card):
    wedgeSlot u s S=0:=by
  let v:=S.piecewise (fun k=>softUnit (n:=n) (Ward.order.symm k).1) (hardFactors u s)
  have E:S.piecewise (softFactors (n:=n) s) (hardFactors u s)=
      fun k=>(if k∈S then s (Ward.order.symm k).2 else 1) • v k:=by
    funext k
    by_cases K:k∈S
    · simp [v,Finset.piecewise,K,soft_factor_rank_one]
    · simp [v,Finset.piecewise,K]
  obtain ⟨i,I,j,J,D,F⟩:=repeated_flavor H
  have Z:v i=v j:=by
    simp only [v,Finset.piecewise,I,J,if_true,F]
  unfold wedgeSlot
  rw [E,(ExteriorAlgebra.ιMulti ℂ 8).map_smul_univ,
    (ExteriorAlgebra.ιMulti ℂ 8).map_eq_zero_of_eq v Z D,smul_zero]

theorem exact_polynomial_degree_four(u:Fin n→Weyl)(s:Weyl)(ε:ℂ):
    Ward.delta8 (softU u s ε)=
      ∑S∈(univ:Finset (Finset (Fin 8))).filter (fun S=>S.card≤4),ε^S.card • wedgeSlot u s S:=by
  rw [actual_soft_wedge_polynomial,Finset.sum_filter]
  apply sum_congr rfl
  intro S _
  by_cases H:S.card≤4
  · simp [H]
  · rw [if_neg H,actual_degree_four u s S (by omega),smul_zero]

#print axioms actual_degree_four
#print axioms exact_polynomial_degree_four
end AdS5CFT4.Perturbative.MHVSoft
