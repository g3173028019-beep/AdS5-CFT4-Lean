import AdS5CFT4.Localization.DefectQuarticCauchy
/-! Genuine positive half-line rational integral for the N=3
U(1) boundary SQED hypermultiplets. The actual logarithmic
variable change will land on this integral. Partial fractions are
only used at distinct positive masses; the original hyperbolic
integral is regular, and the outer Cartan coincidences are null. -/
noncomputable section
open Real MeasureTheory Set
namespace AdS5CFT4.Localization.BoundarySQED
open DefectQuarticCauchy
def two(a b t:ℝ):ℝ:=k1 a t*k1 b t
def three(a b c t:ℝ):ℝ:=t^2*two a b t*k1 c t
theorem diffSq {a b:ℝ}(A:0<a)(B:0<b)(H:a≠b):b^2-a^2≠0:=by
  rw [show b^2-a^2=(b-a)*(b+a) by ring]
  exact mul_ne_zero (sub_ne_zero.mpr H.symm) (add_pos B A).ne'
theorem partialTwo {a b:ℝ}(A:0<a)(B:0<b)(H:a≠b)(t:ℝ):
    two a b t=(b^2-a^2)⁻¹*(k1 a t-k1 b t):=by
  unfold two k1
  have D:=diffSq A B H
  field_simp [(pos A t).ne',(pos B t).ne',D]
  unfold den;ring
theorem twoI {a b:ℝ}(A:0<a)(B:0<b)(H:a≠b):Integrable (two a b):=by
  change Integrable (fun t↦two a b t)
  simp_rw [partialTwo A B H]
  exact ((k1_integrable A).sub (k1_integrable B)).const_mul _
theorem twoExact {a b:ℝ}(A:0<a)(B:0<b)(H:a≠b):
    (∫t:ℝ,two a b t)=π/(a*b*(a+b)):=by
  simp_rw [partialTwo A B H]
  rw [integral_const_mul,integral_sub (k1_integrable A) (k1_integrable B),k1_integral A,k1_integral B]
  field_simp [A.ne',B.ne',(add_pos A B).ne',diffSq A B H]
  ring
theorem partialThree {a b c:ℝ}(A:0<a)(B:0<b)(C:0<c)(H:a≠b)(t:ℝ):
    three a b c t=(b^2-a^2)⁻¹*(b^2*two b c t-a^2*two a c t):=by
  unfold three two k1
  field_simp [(pos A t).ne',(pos B t).ne',(pos C t).ne',diffSq A B H]
  unfold den;ring
theorem threeI {a b c:ℝ}(A:0<a)(B:0<b)(C:0<c)
    (AB:a≠b)(AC:a≠c)(BC:b≠c):Integrable (three a b c):=by
  change Integrable (fun t↦three a b c t)
  simp_rw [partialThree A B C AB]
  exact (((twoI B C BC).const_mul _).sub ((twoI A C AC).const_mul _)).const_mul _
theorem threeExact {a b c:ℝ}(A:0<a)(B:0<b)(C:0<c)
    (AB:a≠b)(AC:a≠c)(BC:b≠c):
    (∫t:ℝ,three a b c t)=π/((a+b)*(a+c)*(b+c)):=by
  simp_rw [partialThree A B C AB]
  rw [integral_const_mul,integral_sub ((twoI B C BC).const_mul _) ((twoI A C AC).const_mul _),
    integral_const_mul,integral_const_mul,twoExact B C BC,twoExact A C AC]
  field_simp [diffSq A B AB,A.ne',B.ne',C.ne',(add_pos A B).ne',(add_pos A C).ne',(add_pos B C).ne']
  <;>ring
theorem threeAbs(a b c t:ℝ):three a b c |t| = three a b c t:=by
  unfold three two k1 den
  simp [sq_abs]
theorem halfExact {a b c:ℝ}(A:0<a)(B:0<b)(C:0<c)
    (AB:a≠b)(AC:a≠c)(BC:b≠c):
    (∫t in Ioi (0:ℝ),three a b c t)=π/(2*(a+b)*(a+c)*(b+c)):=by
  have H:=integral_comp_abs (f:=three a b c)
  simp_rw [threeAbs,threeExact A B C AB AC BC] at H
  field_simp [(add_pos A B).ne',(add_pos A C).ne',(add_pos B C).ne'] at H ⊢
  linear_combination -H
#print axioms halfExact
end AdS5CFT4.Localization.BoundarySQED
