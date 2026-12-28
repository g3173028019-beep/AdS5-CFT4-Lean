import AdS5CFT4.Localization.ChiralFermiEdge
import AdS5CFT4.Localization.MassRadius
/-! # Genuine sphere normal ordering: no lower-degree test overlaps
The measured primary is tested on every Cartan monomial, even nonsymmetric
ones. If total degree is below J, at least one Gaussian Hermite contraction
must vanish; the argument uses the true two alternants and integrability. -/
open MeasureTheory Finset Real Polynomial
noncomputable section
namespace AdS5CFT4.Localization.ChiralFermiGrade
open WilsonMultiplicative ChiralSlater ChiralFermiEdge

theorem xh (n : ℕ) (z : ℝ) : z*hfun n z=hfun (n+1) z+n*hfun (n-1) z := by
  cases n with
  | zero => simp [hfun,hermiteR_raise,hermiteR_zero]
  | succ k =>
    simp only [hfun,hermiteR_raise (k+1),hermiteR_lower,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Nat.add_sub_cancel];ring

def integrand (m n k : ℕ) (z : ℝ) := hfun m z*hfun n z*z^k
theorem integrable_ijk (m n k : ℕ) : Integrable (integrand m n k) stdGaussian := by
  apply (integrable_gaussianPoly (hermiteR m*hermiteR n*X^k) 0).congr
  filter_upwards with z
  change (hermiteR m*hermiteR n*X^k).eval z*exp (0*z)=(hermiteR m).eval z*(hermiteR n).eval z*z^k
  rw [Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X];simp

theorem no_overlap (m n k : ℕ) (high : n+k<m) : ∫z,integrand m n k z ∂stdGaussian=0 := by
  induction k generalizing n with
  | zero =>
    have H:=hermiteGram_zero_source m n
    simpa [integrand,hfun,gaussianPoly,hermiteGram,show m≠n by omega] using H
  | succ k ih =>
    have E (z : ℝ) : integrand m n (k+1) z=integrand m (n+1) k z+n*integrand m (n-1) k z := by
      simp only [integrand,pow_succ];linear_combination hfun m z*z^k*(xh n z)
    simp_rw [E];rw [integral_add (integrable_ijk ..) ((integrable_ijk m (n-1) k).const_mul n),
      integral_const_mul,ih (n+1) (by omega),ih (n-1) (by omega)];ring

theorem degree_sum {N} (j : Fin N) (J : ℕ) :
    ∑i, level j J i=(∑i : Fin N,i.val)+J := by
  have E (i : Fin N) : level j J i=i.val+if i=j then J else 0 := by by_cases h : i=j <;> simp [level,h]
  simp only [E,sum_add_distrib];simp

def piece {N} (a : Fin N→ℕ) (j : Fin N) (J : ℕ) (p q : Equiv.Perm (Fin N)) (x : cartan N) :=
  eps p*eps q*∏i,integrand (level j J (q i)) (p i) (a i) (x i)

theorem actual_zero {N J : ℕ} (j : Fin N) (a : Fin N→ℕ) (low : ∑i,a i<J) :
    (∫x,particle j J x*MassRadius.mon a x ∂weylMeasure N)=0 := by
  have point (x : cartan N) : weylWeight x*(particle j J x*MassRadius.mon a x)=
    ∑p : Equiv.Perm (Fin N),∑q : Equiv.Perm (Fin N),piece a j J p q x := by
    rw [←mul_assoc,density,product,sum_mul];apply sum_congr rfl;intro p _;rw [sum_mul]
    apply sum_congr rfl;intro q _;simp [piece,H,excited,ground,wave,MassRadius.mon,integrand,prod_mul_distrib];ring
  have I (p q : Equiv.Perm (Fin N)) : Integrable (piece a j J p q) (gaussianCartan N) :=
    (Integrable.fintype_prod (f:=fun i : Fin N ↦integrand (level j J (q i)) (p i) (a i))
      (fun i ↦integrable_ijk ..)).const_mul _
  have vanish (p q : Equiv.Perm (Fin N)) : ∫x,piece a j J p q x ∂gaussianCartan N=0 := by
    obtain ⟨i,D⟩ : ∃i : Fin N,(p i).val+a i<level j J (q i) := by
      by_contra! E
      have s := sum_le_sum (s:=(univ : Finset (Fin N))) (fun i _ ↦E i)
      rw [Equiv.sum_comp q,degree_sum,sum_add_distrib,Equiv.sum_comp p Fin.val] at s;omega
    unfold piece;rw [integral_const_mul,integral_fin_nat_prod_eq_prod (μ:=fun _ : Fin N ↦stdGaussian),
      prod_eq_zero (f:=fun i : Fin N ↦∫z,integrand (level j J (q i)) (p i) (a i) z ∂stdGaussian)
        (mem_univ i) (no_overlap _ _ _ D),mul_zero]
  rw [integral_weylMeasure];simp_rw [point]
  rw [integral_finsetSum _ (fun p _ ↦integrable_finsetSum _ (fun q _ ↦I p q))]
  simp_rw [integral_finsetSum _ (fun q _ ↦I _ q),vanish];simp

#print axioms actual_zero
end AdS5CFT4.Localization.ChiralFermiGrade


