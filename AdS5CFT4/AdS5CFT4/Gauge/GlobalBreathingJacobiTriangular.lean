import AdS5CFT4.Moduli.GlobalKGJacobiWeight
/-! Derive the full polynomial annihilator of the actual GlobalKG
Jacobi eigenfunctions from their independently verified weighted
pairwise orthogonality and exact leading coefficient. No separate
Jacobi Rodrigues identity or orthogonality to arbitrary lower
polynomials is assumed. This mathematical bridge is generic in
the true AdS5 Δ,l labels. -/
noncomputable section
namespace AdS5CFT4.Gauge.GlobalBreathing
open Real Set Filter Polynomial Finset MeasureTheory
open AdS5CFT4.Moduli.GlobalKG
open scoped Topology Polynomial BigOperators Interval

def moment(Δ:ℝ)(l k j:ℕ):ℝ:=
  ∫x in (0:ℝ)..1,radialWeight Δ l x*(poly Δ l k).eval x*x^j
def inner(Δ:ℝ)(l k:ℕ)(p:ℝ[X]):ℝ:=
  ∫x in (0:ℝ)..1,radialWeight Δ l x*(poly Δ l k).eval x*p.eval x

theorem degree_actual {Δ:ℝ}(hp:0<Δ)(l n:ℕ):(poly Δ l n).natDegree=n:=by
  obtain ⟨hd,ht⟩:=exact_polynomial_degree hp l n
  exact le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr ht) (le_natDegree_of_ne_zero hd)

theorem continuous_moment_integrand {Δ:ℝ}(hp:2≤Δ)(l k j:ℕ):
    Continuous (fun x=>radialWeight Δ l x*(poly Δ l k).eval x*x^j):=by
  exact ((weight_cont hp l).mul (poly Δ l k).differentiable.continuous).mul (continuous_pow j)

theorem expand_inner {Δ:ℝ}(hp:2≤Δ)(l k:ℕ)(p:ℝ[X]){d:ℕ}(hd:p.natDegree<d):
    inner Δ l k p=∑j ∈ Finset.range d,p.coeff j*moment Δ l k j:=by
  unfold inner moment
  have E:(fun x:ℝ=>radialWeight Δ l x*(poly Δ l k).eval x*p.eval x)=
      (fun x=>∑j ∈ Finset.range d,p.coeff j*(radialWeight Δ l x*(poly Δ l k).eval x*x^j)):=by
    funext x
    rw [eval_eq_sum_range' hd,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [E,intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul]
  · intro j hj
    exact ((continuous_moment_integrand hp l k j).const_mul (p.coeff j)).intervalIntegrable _ _

theorem annihilate_monomial {Δ:ℝ}(hp:2≤Δ)(l k j:ℕ)(hj:j<k):
    moment Δ l k j=0:=by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have dp:0<Δ:=by linarith
    have D:(poly Δ l j).natDegree<j+1:=by rw [degree_actual dp];omega
    have M:inner Δ l k (poly Δ l j)=0:=mode_orthogonal hp l k j (by omega)
    rw [expand_inner hp l k _ D,Finset.sum_range_succ] at M
    have Z:∑i ∈ Finset.range j,(poly Δ l j).coeff i*moment Δ l k i=0:=by
      apply Finset.sum_eq_zero
      intro i hi
      have H:i<j:=Finset.mem_range.mp hi
      rw [ih i H (H.trans hj),mul_zero]
    rw [Z,zero_add] at M
    exact (mul_eq_zero.mp M).resolve_left (exact_polynomial_degree dp l j).1

theorem annihilate_polynomial {Δ:ℝ}(hp:2≤Δ)(l k:ℕ)(p:ℝ[X])(hd:p.natDegree<k):
    inner Δ l k p=0:=by
  rw [expand_inner hp l k p hd]
  apply Finset.sum_eq_zero
  intro j hj
  rw [annihilate_monomial hp l k j (Finset.mem_range.mp hj),mul_zero]

#print axioms degree_actual
#print axioms expand_inner
#print axioms annihilate_monomial
#print axioms annihilate_polynomial
end AdS5CFT4.Gauge.GlobalBreathing
