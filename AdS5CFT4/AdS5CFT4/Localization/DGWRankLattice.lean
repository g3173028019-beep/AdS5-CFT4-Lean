import AdS5CFT4.Localization.DGWRankPolynomial
import AdS5CFT4.Localization.DGWLattice
/-! # General finite-rank actual DGW signed theta-lift
The exact polynomial construction gives Q_N(0)=0 and degree≤2N−1.
Factor its genuine zero, then bound the remaining finite polynomial
by the sum of absolute coefficients times (1+t)^(2N−2).
The resulting integrable O(t)/(1+t)^3 bound controls the *actual*
Laplace cells and their absolutely convergent modular lattice sum
for every fixed finite N≥2. No signed/conditional Fubini or formal
Eisenstein series sum is invoked. The physical identification of this
whole candidate with the N=4 localized correlator remains the
explicitly stated conjecture of 2102.09537.
-/
open Polynomial Finset Real UpperHalfPlane Matrix EisensteinSeries MeasureTheory Filter Set
open scoped MatrixGroups UpperHalfPlane Topology BigOperators
noncomputable section
namespace AdS5CFT4.Localization.DGWRankLattice
open DGWRankPolynomial DGWLattice IIBR4Lattice
def radialPoly(n:ℕ):ℝ[X]:=Q n /ₘ X
theorem radial_factor {n:ℕ}(H:2≤n):X*radialPoly n=Q n:=by
  have E:=modByMonic_add_div (Q n) (X-C (0:ℝ))
  rw [modByMonic_X_sub_C_eq_C_eval,Q_at_zero H,C_0,zero_add,sub_zero] at E
  exact E
theorem radial_degree {n:ℕ}(H:2≤n):(radialPoly n).natDegree≤2*n-2:=by
  unfold radialPoly
  rw [natDegree_divByMonic _ monic_X,natDegree_X]
  have E:=Q_degree H
  omega
def coefficientMass(n:ℕ):ℝ:=∑i∈range (2*n-1), |(radialPoly n).coeff i|
theorem mass_nonneg(n:ℕ):0≤coefficientMass n:=by unfold coefficientMass;exact sum_nonneg fun _ _ ↦abs_nonneg _
theorem poly_bound(p:ℝ[X]){d:ℕ}(H:p.natDegree≤d){t:ℝ}(T:0≤t):
    |p.eval t|≤(∑i∈range (d+1), |p.coeff i|)*(1+t)^d:=by
  rw [Polynomial.eval_eq_sum_range' (show p.natDegree < d+1 by omega)]
  calc |∑i∈range (d+1),p.coeff i*t^i|≤∑i∈range (d+1), |p.coeff i*t^i|:=by
        simpa only [Real.norm_eq_abs] using norm_sum_le (range (d+1)) (fun i ↦p.coeff i*t^i)
       _≤∑i∈range (d+1), (|p.coeff i| * (1+t)^d):=by
         apply sum_le_sum;intro i I;have I':=mem_range.mp I
         rw [abs_mul,abs_of_nonneg (pow_nonneg T _)]
         apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
         calc t^i≤(1+t)^i:=pow_le_pow_left₀ T (by linarith) _
              _≤(1+t)^d:=pow_le_pow_right₀ (by linarith) (by omega : i≤d)
       _=_:=(sum_mul _ _ _).symm
theorem Q_bound {n:ℕ}(H:2≤n){t:ℝ}(T:0≤t):
    |(Q n).eval t|≤coefficientMass n*t*(1+t)^(2*n-2):=by
  rw [←radial_factor H,eval_mul,eval_X,abs_mul,abs_of_nonneg T]
  have E:=poly_bound (radialPoly n) (radial_degree H) T
  have S:2*n-2+1=2*n-1:=by omega
  rw [S] at E
  unfold coefficientMass
  exact (mul_le_mul_of_nonneg_left E T).trans_eq (by ring)
theorem B_bound {n:ℕ}(H:2≤n){t:ℝ}(T:0≤t):
    |B n t|≤coefficientMass n*t/(1+t)^3:=by
  unfold B
  rw [abs_div,abs_of_pos (show 0<(1+t)^(2*n+1) by positivity)]
  calc _≤(coefficientMass n*t*(1+t)^(2*n-2))/(1+t)^(2*n+1):=
          div_le_div_of_nonneg_right (Q_bound H T) (by positivity)
       _=_:=by
         rw [show 2*n+1=(2*n-2)+3 by omega,pow_add]
         field_simp [show 1+t≠0 by positivity] <;>ring
theorem B_linear {n:ℕ}(H:2≤n){t:ℝ}(T:0≤t):|B n t|≤coefficientMass n*t:=by
  apply (B_bound H T).trans
  exact div_le_self (mul_nonneg (mass_nonneg _) T) (one_le_pow₀ (by linarith : 1≤1+t))
theorem B_integrable {n:ℕ}(H:2≤n):IntegrableOn (B n) (Ioi (0:ℝ)):=by
  apply (integrable_inv_one_add_sq.const_mul (coefficientMass n)).integrableOn.mono'
    (by apply Measurable.aestronglyMeasurable;unfold B;fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
  have T':0≤t:=T.out.le
  rw [Real.norm_eq_abs]
  apply (B_bound H T').trans
  have P:0<1+t:=by positivity
  calc coefficientMass n*t/(1+t)^3≤coefficientMass n/(1+t)^2:=by
         apply (div_le_div_iff₀ (by positivity) (by positivity)).2
         nlinarith [mul_nonneg (mass_nonneg n) (sq_nonneg (1+t))]
       _≤coefficientMass n*(1+t^2)⁻¹:=by
         rw [←div_eq_mul_inv]
         apply div_le_div_of_nonneg_left (mass_nonneg _) (by positivity)
         nlinarith
def rankCell(n:ℕ)(u:ℝ):ℝ:=if u=0 then 0 else ∫t in Ioi (0:ℝ),B n t*exp (-u*t)
theorem rank_integrable {n:ℕ}(H:2≤n){u:ℝ}(U:0<u):
    IntegrableOn (fun t ↦B n t*exp (-u*t)) (Ioi (0:ℝ)):=by
  apply ((gamma_i U).const_mul (coefficientMass n)).mono'
    (by apply Measurable.aestronglyMeasurable;unfold B;fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
  exact (mul_le_mul_of_nonneg_right (B_linear H T.out.le) (exp_pos _).le).trans_eq (by ring)
theorem cell_bound {n:ℕ}(H:2≤n){u:ℝ}(U:0≤u):|rankCell n u|≤coefficientMass n/u^2:=by
  rcases U.eq_or_lt with E|U
  · subst u;simp [rankCell]
  rw [rankCell,if_neg U.ne']
  apply (abs_integral_le_integral_abs).trans
  calc _≤∫t in Ioi (0:ℝ),coefficientMass n*(t*exp (-u*t)):=by
         apply integral_mono_ae (rank_integrable H U).abs ((gamma_i U).const_mul _)
         filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
         rw [abs_mul,abs_of_pos (exp_pos _)]
         exact (mul_le_mul_of_nonneg_right (B_linear H T.out.le) (exp_pos _).le).trans_eq (by ring)
       _=_:=by rw [integral_const_mul,igamma U];ring
def rankTheta(n:ℕ)(z:ℍ):ℝ:=(1/2)*(∫t in Ioi (0:ℝ),B n t)+(1/2)*∑'v,rankCell n (cost z v)
theorem absolute {n:ℕ}(H:2≤n)(z:ℍ):Summable (fun v ↦|rankCell n (cost z v)|):=by
  have M:=(summable_norm_eisSummand (k:=4) (by decide) z).mul_left (coefficientMass n*z.im^2/π^2)
  apply M.of_nonneg_of_le (fun _ ↦abs_nonneg _)
  intro v
  apply (cell_bound H (cost_pos z v)).trans_eq
  unfold cost eisSummand
  simp only [norm_zpow];norm_num
  by_cases P:‖(v 0:ℂ)*(z:ℂ)+v 1‖=0
  · simp [P]
  · field_simp [P,z.im_pos.ne',pi_ne_zero] <;>ring
theorem modular(n:ℕ)(g:SL(2,ℤ))(z:ℍ):rankTheta n (g•z)=rankTheta n z:=by
  unfold rankTheta
  simp_rw [cov]
  congr 2
  exact (reindex g).tsum_eq (fun v ↦rankCell n (cost z v))
#print axioms B_bound
#print axioms B_integrable
#print axioms absolute
#print axioms modular
end AdS5CFT4.Localization.DGWRankLattice
