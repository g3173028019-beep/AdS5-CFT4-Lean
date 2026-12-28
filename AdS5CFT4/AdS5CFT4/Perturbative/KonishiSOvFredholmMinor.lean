import AdS5CFT4.Perturbative.KonishiSOvMomentMatrix

/-! An actual principal-minor Fredholm series for the row-preconditioned
SoV bottom. Its absolute convergence uses the summable envelope, not
an assumed infinite determinant identity. -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiSOv
open Matrix Finset Filter Real
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem determinant_column_bound{α:Type*}[Fintype α][DecidableEq α](A:Matrix α α ℂ):
    ‖A.det‖≤∏ j:α,∑ i:α,‖A i j‖:=by
  classical
  rw [Matrix.det_apply']
  calc
    _≤∑ σ:Equiv.Perm α,∏ j:α,‖A (σ j) j‖:=by
      refine (norm_sum_le _ _).trans ?_
      apply sum_le_sum;intro σ S
      rw [norm_mul]
      have E:‖(↑↑(Equiv.Perm.sign σ):ℂ)‖=1:=by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with E|E <;> simp [E]
      rw [E,one_mul]
      exact le_of_eq (norm_prod _ _)
    _≤∑ f:α→α,∏ j:α,‖A (f j) j‖:=by
      apply Finset.sum_le_sum_of_injOn (fun σ:Equiv.Perm α=>(σ:α→α))
      · exact fun a _ b _ E=>Equiv.ext (congrFun E)
      · simp
      · intro σ S;exact le_rfl
      · intro f F h;positivity
    _=_:=by rw [Fintype.prod_sum]

def principalMinor(H:InfiniteMatrix)(s:Finset ℕ):ℂ:=
  Matrix.det (Matrix.of (fun i j:s=>H i.val j.val))

theorem geometric_minor_bound(H:InfiniteMatrix){r B:ℝ}(R:0≤r)(R1:r<1)(B0:0≤B)
    (P:∀i j,‖H i j‖≤B*r^(i+j))(s:Finset ℕ):
    ‖principalMinor H s‖≤∏ j∈s,(B/(1-r))*r^j:=by
  classical
  unfold principalMinor
  refine (determinant_column_bound (Matrix.of (fun i j:s=>H i.val j.val))).trans ?_
  rw [←Finset.prod_attach s (fun j=>B/(1-r)*r^j)]
  apply prod_le_prod₀ (by intro j J;positivity)
  intro j J
  change (∑ i:s,‖H i.val j.val‖)≤B/(1-r)*r^j.val
  calc
    _≤∑ i:s,B*r^(i.val+j.val):=sum_le_sum (fun i I=>P _ _)
    _=B*r^j.val*(∑ i∈s,r^i):=by
      simp_rw [pow_add,show ∀i:ℕ,B*(r^i*r^j.val)=(B*r^j.val)*r^i by intro i;ring,←mul_sum]
      congr 1
      exact Finset.sum_attach s (fun i=>r^i)
    _≤B*r^j.val*(∑' i:ℕ,r^i):=mul_le_mul_of_nonneg_left
      ((summable_geometric_of_lt_one R R1).sum_le_tsum _ (fun i _=>pow_nonneg R i))
      (mul_nonneg B0 (pow_nonneg R _))
    _=_:=by rw [tsum_geometric_of_lt_one R R1];ring

theorem geometric_minors_summable(H:InfiniteMatrix){r B:ℝ}(R:0≤r)(R1:r<1)(B0:0≤B)
    (P:∀i j,‖H i j‖≤B*r^(i+j)):
    Summable (fun s:Finset ℕ=>‖principalMinor H s‖):=by
  have U:0≤B/(1-r):=div_nonneg B0 (by linarith)
  have S:=summable_finsetProd_of_summable_nonneg (fun i:ℕ=>mul_nonneg U (pow_nonneg R i))
    ((summable_geometric_of_lt_one R R1).mul_left (B/(1-r)))
  exact Summable.of_nonneg_of_le (fun s=>norm_nonneg _) (geometric_minor_bound H R R1 B0 P) S

theorem determinant_one_plus_minors{α:Type*}[Fintype α][DecidableEq α](A:Matrix α α ℂ):
    (1+A).det=∑ s:Finset α,(A.submatrix (Subtype.val:s→α) Subtype.val).det:=by
  classical
  let D:=(Matrix.detRowAlternating : (α→ℂ) [⋀^α]→ₗ[ℂ] ℂ)
  rw [add_comm]
  change D (A+(1:Matrix α α ℂ))=_
  rw [D.map_add_univ]
  apply sum_congr rfl;intro s S
  exact Matrix.det_piecewise_one_eq_submatrix_det A s

#print axioms determinant_column_bound
#print axioms geometric_minors_summable
#print axioms determinant_one_plus_minors
end AdS5CFT4.Perturbative.KonishiSOv
