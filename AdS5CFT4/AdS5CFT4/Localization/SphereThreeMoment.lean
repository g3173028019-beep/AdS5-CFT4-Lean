import AdS5CFT4.Localization.SphereThreeMomentTable
/-! # Exact original three-source quadratic moment before colour sums
Independent real Gaussian pairs allow an actual double finite
expansion of Y²T² at any Wilson insertion power m. In particular
E[X²Y²T²]−E[X²]E[Y²T²]=−8a²bdq, with no disconnected
source assumed away. This is the smallest connected mixed
one-circle/two-local correlator.
-/
open Complex MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace AdS5CFT4.Localization.SphereThreeMoment
open SphereThreeGaussian SphereThreeMomentTable
open SphereGaussianPair (P μ)
open SphereComplexGaussian (X)

def left(a:ℝ)(m n:ℕ):ℂ:=∫p:P,(X a p)^m*L p^n ∂μ
def right(j k:ℕ):ℂ:=∫p:P,plus p^j*minus p^k ∂μ
def coeff(b d q:ℝ)(n l j k:ℕ):ℂ:=(n.choose j:ℂ)*(l.choose k:ℂ)*(b:ℂ)^(n-j)*(d:ℂ)^(l-k)*((q:ℂ)/2)^k
def form(a b d q:ℝ)(m n l j k:ℕ)(p:State):ℂ:=
  coeff b d q n l j k*(((X a p.1)^m*L p.1^(n-j+(l-k)))*(plus p.2^j*minus p.2^k))

theorem source_y(b:ℝ)(p:State):y b p=(b:ℂ)*L p.1+plus p.2:=by
  unfold y L plus SpherePairBilinear.linear SphereComplexGaussian.Y
  ring
theorem source_z(d q:ℝ)(p:State):z d q p=(d:ℂ)*L p.1+(q:ℂ)/2*minus p.2:=by
  unfold z L minus SpherePairBilinear.linear SphereComplexGaussian.Y
  ring

theorem point(a b d q:ℝ)(m n l:ℕ)(p:State):
    (x a p)^m*(y b p)^n*(z d q p)^l=
      ∑j∈range (n+1),∑k∈range (l+1),form a b d q m n l j k p:=by
  rw [source_y,source_z,add_comm ((b:ℂ)*L p.1),add_comm ((d:ℂ)*L p.1),add_pow,add_pow]
  simp only [mul_sum,sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  unfold form coeff x
  simp only [mul_pow,pow_add]
  ring

theorem form_i(a b d q:ℝ)(m n l j k:ℕ):Integrable (form a b d q m n l j k) measure:=
  ((local_left_i a m _).mul_prod (local_right_i j k)).const_mul _

theorem form_int(a b d q:ℝ)(m n l j k:ℕ):
    (∫p:State,form a b d q m n l j k p ∂measure)=
      coeff b d q n l j k*left a m (n-j+(l-k))*right j k:=by
  unfold form left right
  rw [integral_const_mul,integral_prod_mul (μ:=μ) (ν:=μ)
    (fun p:P ↦(X a p)^m*L p^(n-j+(l-k))) (fun p:P ↦plus p^j*minus p^k)]
  ring

theorem actual_i(a b d q:ℝ)(m n l:ℕ):
    Integrable (fun p:State ↦(x a p)^m*(y b p)^n*(z d q p)^l) measure:=by
  simp_rw [point]
  exact integrable_finsetSum _ (fun j _ ↦integrable_finsetSum _ (fun k _ ↦form_i _ _ _ _ _ _ _ _ _))

def moment(a b d q:ℝ)(m n l:ℕ):ℂ:=∫p:State,(x a p)^m*(y b p)^n*(z d q p)^l ∂measure

theorem actual(a b d q:ℝ)(m n l:ℕ):
    moment a b d q m n l=
      ∑j∈range (n+1),∑k∈range (l+1),coeff b d q n l j k*left a m (n-j+(l-k))*right j k:=by
  unfold moment
  simp_rw [point]
  rw [integral_finsetSum _ (fun j _ ↦integrable_finsetSum _ (fun k _ ↦form_i a b d q m n l j k))]
  simp only [integral_finsetSum _ (fun k _ ↦form_i a b d q m n l _ k),form_int]

#print axioms actual
end AdS5CFT4.Localization.SphereThreeMoment
