import AdS5CFT4.Moduli.CoulombOrbitDistance
/-! Exact optimal assignment for the literal gauge-orbit HS distance.
The actual squared-entry weights of every U(N) are doubly stochastic;
Mathlib's Birkhoff theorem therefore gives a finite convex sum of
physical pair matchings. Permutations themselves are admissible
unitary gauges, so the minimum is attained even at collisions. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombDistance
open Matrix Finset Set
open scoped Matrix

def permU {N:ℕ}(σ:Equiv.Perm (Fin N)):UnitaryColor N:=
  ⟨σ.permMatrix ℂ, by
    rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_permMatrix,←Matrix.permMatrix_mul]
    simp⟩

def permCost {N:ℕ}(x y:Positions N)(σ:Equiv.Perm (Fin N)):ℝ:=
  ∑i:Fin N,pairCost x y i (σ i)

theorem perm_weight {N:ℕ}(σ:Equiv.Perm (Fin N)):
    weight (permU σ)=σ.permMatrix ℝ:=by
  ext i j
  by_cases h:σ i=j <;>simp [weight,permU,Equiv.Perm.permMatrix,PEquiv.toMatrix,Equiv.toPEquiv_apply,h]

theorem perm_weighted_cost {N:ℕ}(x y:Positions N)(σ:Equiv.Perm (Fin N)):
    weightedCost x y (σ.permMatrix ℝ)=permCost x y σ:=by
  unfold weightedCost permCost
  apply sum_congr rfl;intro i _
  simp [Equiv.Perm.permMatrix,PEquiv.toMatrix,Equiv.toPEquiv_apply,ite_mul]

theorem perm_true_cost {N:ℕ}(x y:Positions N)(σ:Equiv.Perm (Fin N)):
    gaugeCost (diagonalScalars x) (diagonalScalars y) (permU σ)=permCost x y σ:=by
  rw [cost_exact,perm_weight,perm_weighted_cost]

def costLinear {N:ℕ}(x y:Positions N):Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] ℝ where
  toFun:=weightedCost x y
  map_add' A B:=by
    unfold weightedCost
    simp [Matrix.add_apply,add_mul,sum_add_distrib]
  map_smul' c A:=by
    unfold weightedCost
    simp only [Matrix.smul_apply,smul_eq_mul,mul_assoc,←mul_sum,RingHom.id_apply]

theorem unitary_convex_cost {N:ℕ}(x y:Positions N)(U:UnitaryColor N):
    ∃w:Equiv.Perm (Fin N)→ℝ,(∀σ,0≤w σ)∧(∑σ,w σ)=1∧
      gaugeCost (diagonalScalars x) (diagonalScalars y) U=∑σ,w σ*permCost x y σ:=by
  obtain ⟨w,wn,wm,W⟩:=exists_eq_sum_perm_of_mem_doublyStochastic (weight_doubly_stochastic U)
  refine ⟨w,wn,wm,?_⟩
  have H:=congrArg (costLinear x y) W
  rw [map_sum] at H
  have E(σ:Equiv.Perm (Fin N)):(costLinear x y) (w σ • σ.permMatrix ℝ)=w σ*permCost x y σ:=by
    rw [map_smul]
    change w σ*weightedCost x y (σ.permMatrix ℝ)=_
    rw [perm_weighted_cost]
  simp_rw [E] at H
  rw [cost_exact]
  exact H.symm

theorem minimum_assignment {N:ℕ}(x y:Positions N):
    ∃σ:Equiv.Perm (Fin N),
      (∀τ:Equiv.Perm (Fin N),permCost x y σ≤permCost x y τ)∧
      (∀U:UnitaryColor N,permCost x y σ≤gaugeCost (diagonalScalars x) (diagonalScalars y) U)∧
      gaugeCost (diagonalScalars x) (diagonalScalars y) (permU σ)=permCost x y σ:=by
  obtain ⟨σ,_,hm⟩:=Finset.exists_min_image univ (permCost x y) (Finset.univ_nonempty)
  have best(τ:Equiv.Perm (Fin N)):permCost x y σ≤permCost x y τ:=hm τ (mem_univ _)
  refine ⟨σ,best,fun U=>?_,perm_true_cost x y σ⟩
  obtain ⟨w,wn,wm,hs⟩:=unitary_convex_cost x y U
  rw [hs]
  calc
    _=(∑τ,w τ*permCost x y σ):=by rw [←sum_mul,wm,one_mul]
    _≤_:=sum_le_sum fun τ _=>mul_le_mul_of_nonneg_left (best τ) (wn τ)

theorem orbit_distance_IsLeast {N:ℕ}(x y:Positions N):
    ∃d:ℝ,IsLeast {z|∃U:UnitaryColor N,gaugeCost (diagonalScalars x) (diagonalScalars y) U=z} d∧
      IsLeast {z|∃σ:Equiv.Perm (Fin N),permCost x y σ=z} d:=by
  obtain ⟨σ,hm,hu,eq⟩:=minimum_assignment x y
  exact ⟨permCost x y σ,⟨⟨permU σ,eq⟩,fun z ⟨U,h⟩=>h ▸ hu U⟩,
    ⟨⟨σ,rfl⟩,fun z ⟨τ,h⟩=>h ▸ hm τ⟩⟩

#print axioms unitary_convex_cost
#print axioms minimum_assignment
#print axioms orbit_distance_IsLeast
end AdS5CFT4.Moduli.CoulombDistance
