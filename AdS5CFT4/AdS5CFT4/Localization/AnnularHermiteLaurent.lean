import AdS5CFT4.Localization.AnnularHermiteCrossing
import Mathlib.Algebra.Polynomial.Laurent
/-! Laurent Fourier basis diagonalizes the fixed-degree Hermitian annular
covariance. Each positive offset d has precisely d occupied-to-empty
crossings. The actual limit uses only finite sums with true ladder
limits, not an assumed planar Wick combinatorics. -/
noncomputable section
open Finset Filter LaurentPolynomial
open scoped Topology
namespace AdS5CFT4.Localization.Annular

def circleVariable:LaurentPolynomial ℝ:=T (1:ℤ)+T (-1:ℤ)

theorem mul_T_coeff(f:LaurentPolynomial ℝ)(s d:ℤ):
    (f*T s).coeff d=f.coeff (d-s):=by
  have E:d-s+s=d:=by ring
  rw [←E,LaurentPolynomial.T,AddMonoidAlgebra.coeff_mul_single_add,mul_one]
  congr 1
  ring

theorem walk_coeff(p:ℕ)(d:ℤ):walk p d=(circleVariable^p).coeff d:=by
  induction p generalizing d with
  | zero =>
    rw [walk,pow_zero]
    rw [←LaurentPolynomial.single_zero_one_eq_one]
    simp only [AddMonoidAlgebra.coeff_single_apply,eq_comm]
  | succ p ih =>
    rw [walk,ih,ih,pow_succ]
    unfold circleVariable
    rw [mul_add]
    rw [AddMonoidAlgebra.coeff_add]
    change _=(circleVariable^p*T 1).coeff d+
      (circleVariable^p*T (-1)).coeff d
    rw [mul_T_coeff,mul_T_coeff,sub_neg_eq_add]
    rfl

/-- Square of side p, with a function supported below offset p. -/
theorem triangular_count(p:ℕ)(f:ℕ→ℝ)(H:∀k,p≤k→f k=0):
    (∑i∈range p,∑j∈range p,f (i+j))=∑k∈range p,((k:ℝ)+1)*f k:=by
  let S:Finset (ℕ×ℕ):=(range p).product (range p)
  let w:ℕ×ℕ→ℕ:=fun z↦z.1+z.2
  have M:(S:Set (ℕ×ℕ)).MapsTo w (range (p+p):Set ℕ):=by
    intro z Z
    have K:=mem_product.mp (show z∈S from Z)
    have A:=mem_range.mp K.1
    have B:=mem_range.mp K.2
    exact mem_range.mpr (by dsimp [w];omega)
  have E:∑z∈S,f (w z)=∑k∈range (p+p),∑z∈S.filter (fun z↦w z=k),f (w z):=
    (sum_fiberwise_of_maps_to M (fun z↦f (w z))).symm
  change (∑i∈range p,∑j∈range p,f (i+j))=_
  have J:(∑i∈range p,∑j∈range p,f (i+j))=∑z∈S,f (w z):=
    (sum_product (range p) (range p) (fun z:ℕ×ℕ↦f (z.1+z.2))).symm
  rw [J]
  rw [E,split_range (a:=p) (b:=p)]
  have L:(∑k∈range p,∑z∈S.filter (fun z↦w z=p+k),f (w z))=0:=by
    apply sum_eq_zero
    intro k _
    apply sum_eq_zero
    intro z Z
    exact H _ (by have: w z=p+k:=(mem_filter.mp Z).2;omega)
  rw [L,add_zero]
  apply sum_congr rfl
  intro k K
  have J:S.filter (fun z↦w z=k)=Finset.antidiagonal k:=by
    ext z
    constructor
    · intro Z
      exact Finset.mem_antidiagonal.mpr (mem_filter.mp Z).2
    · intro Z
      have V:z.1+z.2=k:=Finset.mem_antidiagonal.mp Z
      have K':k<p:=mem_range.mp K
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,V⟩
  have P:(∑z∈S.filter (fun z↦w z=k),f (w z))=∑z∈S.filter (fun z↦w z=k),f k:=by
    apply sum_congr rfl
    intro z Z
    rw [(mem_filter.mp Z).2]
  rw [P,J,sum_const,Finset.Nat.card_antidiagonal,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

def annularCoefficient(p q:ℕ):ℝ:=
    ∑k∈range p,((k:ℝ)+1)*(circleVariable^p).coeff (k+1:ℕ)*(circleVariable^q).coeff (k+1:ℕ)

theorem rectangular_eq_annular(p q:ℕ):rectangularLimit p q=annularCoefficient p q:=by
  let f:ℕ→ℝ:=fun k↦walk p ((k:ℤ)+1)*walk q ((k:ℤ)+1)
  have F:∀k,p≤k→f k=0:=by
    intro k K
    unfold f
    rw [walk_band p _ (Or.inl (by omega)),zero_mul]
  have E:(∑i∈range p,∑j∈range p,walk p ((p:ℤ)+j-i)*walk q ((p:ℤ)+j-i))=
      ∑i∈range p,∑j∈range p,f (i+j):=by
    rw [←sum_range_reflect (fun i↦∑j∈range p,f (i+j)) p]
    apply sum_congr rfl
    intro i I
    apply sum_congr rfl
    intro j J
    have K:=mem_range.mp I
    unfold f
    have D:(p:ℤ)+j-i=(↑(p-1-i+j):ℤ)+1:=by omega
    rw [D]
  rw [rectangularLimit,E,triangular_count p f F,annularCoefficient]
  apply sum_congr rfl
  intro k _
  unfold f
  push_cast
  simp_rw [walk_coeff]
  ring

theorem measured_annular_limit(p q:ℕ):
    Tendsto (fun n:ℕ↦connected n p q) atTop (𝓝 (annularCoefficient p q)):=by
  rw [←rectangular_eq_annular]
  exact rectangular_edge_limit p q

#print axioms walk_coeff
#print axioms triangular_count
#print axioms measured_annular_limit
end AdS5CFT4.Localization.Annular
