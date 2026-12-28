import AdS5CFT4.Moduli.LLMComplexSlaterGram
/-! Remove a fermion at a marked point from the filled (N+1)-fermion
state. Expanding the determinant, integrating the N spectator particles,
and using their actual Fock-space inner products shows which hole
levels interfere. This is independent of the N² gauge measure. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Hole
open Ginibre
open AdS5CFT4.Protected.Gaussian (ensemble)
open AdS4CFT3.D4FluxActualBargmannProbabilityMeasure (bare_overlap)
open Matrix MeasureTheory Finset
open scoped ComplexConjugate BigOperators
def skip {N:ℕ}(i:Fin (N+1))(r:Fin N):ℕ:=(i.succAbove r).val
def removed (N:ℕ)(z:ℂ)(x:Fin N→ℂ):ℂ:=slater (fun i:Fin (N+1)↦i.val) (Fin.cons z x)
def cofac {N:ℕ}(i:Fin (N+1))(z:ℂ):ℂ:=(-1)^i.val*z^i.val
theorem laplace(N:ℕ)(z:ℂ)(x:Fin N→ℂ):removed N z x=∑i:Fin (N+1),cofac i z*slater (skip i) x:=by
  unfold removed slater
  rw [Matrix.det_succ_column_zero]
  apply sum_congr rfl;intro i _;simp [cofac,skip,Matrix.submatrix]

theorem spectator_good {N:ℕ}(u v:Fin N→ℕ):
    Integrable (fun x↦conj (slater u x)*slater v x) (ensemble (Fin N)):=by
  simp_rw [slater_pair]
  exact integrable_finsetSum _ (fun p _↦integrable_finsetSum _ (fun q _↦pair_integrable u v p q))
theorem missing_row {N:ℕ}(i j:Fin (N+1))(diff:i≠j)(p q:Perm N):
    (∫x,rowPair (skip i) (skip j) p q x ∂ensemble (Fin N))=0:=by
  unfold rowPair ensemble;rw [integral_const_mul,integral_fintype_prod_eq_prod]
  simp_rw [bare_overlap]
  obtain ⟨r,hr⟩:=Fin.exists_succAbove_eq diff.symm
  have ne:skip i (p (p.symm r))≠skip j (q (p.symm r)):=by
    simp only [skip,Equiv.apply_symm_apply,hr];exact fun h↦Fin.ne_succAbove j _ (Fin.ext h)
  rw [Finset.prod_eq_zero (mem_univ (p.symm r)) (if_neg ne),mul_zero]
theorem spectator_pair {N:ℕ}(i j:Fin (N+1)):
    (∫x,conj (slater (skip i) x)*slater (skip j) x ∂ensemble (Fin N))=
      if i=j then (N.factorial:ℂ)*∏r,((skip i r).factorial:ℂ) else 0:=by
  split_ifs with e
  · subst j;exact slater_norm _ (fun _ _ h↦Fin.succAbove_right_inj.mp (Fin.ext h))
  · simp_rw [slater_pair]
    rw [integral_finsetSum _ (fun p _↦integrable_finsetSum _ (fun q _↦pair_integrable _ _ p q))]
    simp_rw [integral_finsetSum _ (fun q _↦pair_integrable _ _ _ q),missing_row i j e]
    simp
def groundNorm(N:ℕ):ℂ:=(N.factorial:ℂ)*∏r:Fin N,(r.val.factorial:ℂ)
theorem minor_norm {N:ℕ}(i:Fin (N+1)):
    (N.factorial:ℂ)*∏r,((skip i r).factorial:ℂ)=groundNorm N*((N.factorial:ℂ)/i.val.factorial):=by
  have e:=Fin.prod_univ_succAbove (fun l:Fin (N+1)↦(l.val.factorial:ℂ)) i
  rw [Fin.prod_univ_castSucc] at e
  simp only [Fin.val_castSucc,Fin.val_last] at e
  unfold groundNorm skip;field_simp;linear_combination -e

def term {N:ℕ}(i j:Fin (N+1))(z w:ℂ)(x:Fin N→ℂ):ℂ:=
  (conj (cofac i z)*cofac j w)*(conj (slater (skip i) x)*slater (skip j) x)
theorem term_good {N:ℕ}(i j:Fin (N+1))(z w:ℂ):Integrable (term i j z w) (ensemble (Fin N)):=
  (spectator_good _ _).const_mul _
theorem removed_pair (N:ℕ)(z w:ℂ)(x:Fin N→ℂ):
    conj (removed N z x)*removed N w x=∑i:Fin (N+1),∑j:Fin (N+1),term i j z w x:=by
  simp only [laplace,map_sum,map_mul,sum_mul,mul_sum]
  rw [sum_comm];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;unfold term;ring
theorem term_integral {N:ℕ}(i j:Fin (N+1))(z w:ℂ):
    (∫x,term i j z w x ∂ensemble (Fin N))=
      if i=j then groundNorm N * (N.factorial:ℂ)*orbital i.val w z else 0:=by
  unfold term;rw [integral_const_mul,spectator_pair];split_ifs with eq
  · subst j;rw [minor_norm];unfold cofac orbital
    simp only [map_mul,map_pow,map_neg,map_one]
    have sg:(-1:ℂ)^i.val*(-1)^i.val=1:=by rw [←mul_pow];simp
    calc _=((-1:ℂ)^i.val*(-1)^i.val)*(w^i.val*conj z^i.val)*(groundNorm N*((N.factorial:ℂ)/i.val.factorial)):=by ring
         _=_:=by rw [sg];ring
  · ring
theorem removed_kernel (N:ℕ)(z w:ℂ):
    (∫x,conj (removed N z x)*removed N w x ∂ensemble (Fin N))=
      groundNorm N*(N.factorial:ℂ)*projector (range (N+1)) w z:=by
  simp_rw [removed_pair]
  rw [integral_finsetSum _ (fun i _↦integrable_finsetSum _ (fun j _↦term_good i j z w))]
  simp_rw [integral_finsetSum _ (fun j _↦term_good _ j z w),term_integral]
  simp only [sum_ite_eq,mem_univ,ite_true]
  rw [←mul_sum,projector,Fin.sum_univ_eq_sum_range (fun k↦orbital k w z)]
#print axioms removed_kernel
end AdS5CFT4.Moduli.LLM.Hole
