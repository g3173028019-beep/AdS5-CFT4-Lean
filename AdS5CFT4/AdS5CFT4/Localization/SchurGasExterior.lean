import AdS5CFT4.Localization.SchurGasShift
/-! Exact antisymmetric (exterior) Polyakov character acting on the
original Schur-circle Slater wave. The line-index localization is
physical input, but the character and shifts are actual functions,
not abstract deformation or representation-ring labels. -/
noncomputable section
open Complex Finset MeasureTheory
open scoped ComplexConjugate
namespace AdS5CFT4.Localization.SchurGas

def exterior{n:ℕ}(k:ℕ)(x:Fin n→ℝ):ℂ:=
  ∑S∈(univ:Finset (Fin n)).powersetCard k, ∏i∈S,phase (x i)
def shiftSet{n:ℕ}(a:Fin n→ℤ)(S:Finset (Fin n))(j:Fin n):ℤ:=
  a j+(if j∈S then 1 else 0)

theorem shifted_orbit{n:ℕ}(a:Fin n→ℤ)(S:Finset (Fin n))(j:Fin n)(x:ℝ):
    orbit (shiftSet a S j) x=(if j∈S then phase x else 1)*orbit (a j) x:=by
  by_cases H:j∈S <;>simp [shiftSet,H,phase_shift]
theorem shiftSetProduct{n:ℕ}(a:Fin n→ℤ)(x:Fin n→ℝ)(p:Equiv.Perm (Fin n))(S:Finset (Fin n)):
    (∏j,orbit (shiftSet a S j) (x (p j)))=
      (∏j∈S,phase (x (p j)))*∏j,orbit (a j) (x (p j)):=by
  simp only [shifted_orbit,prod_mul_distrib]
  rw [←Finset.prod_filter]
  simp only [filter_mem_eq_inter,univ_inter]

theorem exterior_reindex{n:ℕ}(k:ℕ)(x:Fin n→ℝ)(p:Equiv.Perm (Fin n)):
    exterior k x=∑S∈(univ:Finset (Fin n)).powersetCard k,∏j∈S,phase (x (p j)):=by
  unfold exterior
  have E: ((univ:Finset (Fin n)).powersetCard k).map
      ((Finset.mapEmbedding p.toEmbedding).toEmbedding)= (univ:Finset (Fin n)).powersetCard k :=by
    rw [←Finset.powersetCard_map]
    simp
  conv_lhs=>rw [←E,Finset.sum_map]
  apply sum_congr rfl
  intro S _
  exact Finset.prod_map S p.toEmbedding (fun j=>phase (x j))

theorem actual_exterior_shift{n:ℕ}(a:Fin n→ℤ)(k:ℕ)(x:Fin n→ℝ):
    exterior k x*slater a x=
      ∑S∈(univ:Finset (Fin n)).powersetCard k,slater (shiftSet a S) x:=by
  rw [slater_columns,mul_sum]
  calc
    _ = ∑p:Equiv.Perm (Fin n),∑S∈(univ:Finset (Fin n)).powersetCard k,
        sign p*∏j,orbit (shiftSet a S j) (x (p j)):=by
      apply sum_congr rfl;intro p _
      rw [exterior_reindex k x p,sum_mul]
      apply sum_congr rfl;intro S _
      rw [shiftSetProduct];ring
    _ = _:=by
      rw [sum_comm]
      apply sum_congr rfl;intro S _
      exact (slater_columns (shiftSet a S) x).symm

#print axioms actual_exterior_shift
end AdS5CFT4.Localization.SchurGas
