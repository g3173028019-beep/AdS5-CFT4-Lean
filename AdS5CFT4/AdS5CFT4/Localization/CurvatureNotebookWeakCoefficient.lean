import AdS5CFT4.Localization.CurvatureNotebookPlusResidue
import AdS5CFT4.Localization.CurvatureNotebookMinusResidue
import AdS5CFT4.Localization.CurvatureNotebookZeroResidue
import AdS5CFT4.Localization.CurvatureAngleLimit
/-! Independently computed second-order Laurent moment of the
six normalized Bessel/exponential kernels from the nine original
TS terms. All constant kernels cancel symbolically, so the
weak coefficient does not depend on an added digamma constant. -/
noncomputable section
open Complex Real Set Filter MeasureTheory
namespace AdS5CFT4.Localization.CurvatureNotebook
open AdS5CFT4.Localization.CurvatureContour
open AdS5CFT4.Localization.CurvatureAngle (twoLoop)

def block (J:Jet)(f P k0 k1 k2:ℂ)(p:ℝ×ℝ):ℂ:=
  k0*eval f P p J.c2+k1*eval f P p (J*d).c2+k2*eval f P p (J*d*d).c2

lemma block_int(J:Jet)(f P k0 k1 k2:ℂ):
    Integrable (block J f P k0 k1 k2) circle2:=by
  exact (((eval_integrable f P J.c2).const_mul k0).add
    ((eval_integrable f P (J*d).c2).const_mul k1)).add
    ((eval_integrable f P (J*d*d).c2).const_mul k2)
lemma block_integral(J:Jet)(f P k0 k1 k2:ℂ):
    (∫p,block J f P k0 k1 k2 p ∂circle2)=
      k0*(∫p,eval f P p J.c2 ∂circle2)+k1*(∫p,eval f P p (J*d).c2 ∂circle2)+
      k2*(∫p,eval f P p (J*d*d).c2 ∂circle2):=by
  have A:=(eval_integrable f P J.c2).const_mul k0
  have B:=(eval_integrable f P (J*d).c2).const_mul k1
  have C:=(eval_integrable f P (J*d*d).c2).const_mul k2
  have AB:Integrable (fun p:ℝ×ℝ=>k0*eval f P p J.c2+k1*eval f P p (J*d).c2) circle2:=A.add B
  unfold block
  rw [integral_add AB C,integral_add A B,integral_const_mul,integral_const_mul,integral_const_mul]

def sourceCoeff(f P a0 a1 a2 b0 b1 b2 c0 c1 c2:ℂ):ℂ:=
  -I/2*((∫p,block plus f P a0 a1 a2 p ∂circle2)+
    (∫p,block minus f P b0 b1 b2 p ∂circle2)+(∫p,block zero f P c0 c1 c2 p ∂circle2))

theorem actual_source_coefficient(f P a0 a1 a2 b0 b1 b2 c0 c1 c2:ℂ):
    sourceCoeff f P a0 a1 a2 b0 b1 b2 c0 c1 c2=2*I*(f*a1+a2+f*c1-c2):=by
  unfold sourceCoeff
  rw [block_integral,block_integral,block_integral,
    plus_res3,plus_res4,plus_res5,minus_res3,minus_res4,minus_res5,zero_res3,zero_res4,zero_res5]
  ring

def sine2(φ:ℝ):ℝ:=∑'n:ℕ,Real.sin (2*φ*(n+1))/(n+1:ℝ)^2
def cosine3(φ:ℝ):ℝ:=∑'n:ℕ,Real.cos (2*φ*(n+1))/(n+1:ℝ)^3
def zeta3:ℝ:=∑'n:ℕ,1/(n+1:ℝ)^3

lemma p_sum(p:ℕ)(P:1<p):Summable (fun n:ℕ=>1/(n+1:ℝ)^p):=by
  simpa only [Nat.cast_add,Nat.cast_one] using
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr P)
lemma sine_sum(φ:ℝ):Summable (fun n:ℕ=>Real.sin (2*φ*(n+1))/(n+1:ℝ)^2):=by
  apply Summable.of_norm_bounded (p_sum 2 (by decide))
  intro n
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity :0<(n+1:ℝ)^2)]
  exact div_le_div_of_nonneg_right (abs_sin_le_one _) (by positivity)
lemma cosine_sum(φ:ℝ):Summable (fun n:ℕ=>Real.cos (2*φ*(n+1))/(n+1:ℝ)^3):=by
  apply Summable.of_norm_bounded (p_sum 3 (by decide))
  intro n
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity :0<(n+1:ℝ)^3)]
  exact div_le_div_of_nonneg_right (abs_cos_le_one _) (by positivity)

-- These three convergent kernel coefficients will be bound to
-- the actual source Taylor expansion in separate analytic leaves.
theorem source_two_loop_readout(φ:ℝ)(a0 b0 b1 b2 c0:ℂ):
    sourceCoeff φ ((π:ℂ)^2) a0 (2*I*(sine2 φ:ℂ)) (2*I*(cosine3 φ:ℂ))
      b0 b1 b2 c0 0 (2*I*(zeta3:ℂ))=(twoLoop φ:ℂ):=by
  rw [actual_source_coefficient]
  have E:twoLoop φ=4*(zeta3-cosine3 φ-φ*sine2 φ):=by
    unfold twoLoop zeta3 cosine3 sine2
    apply congrArg ((4:ℝ)*·)
    have T (n:ℕ):AdS5CFT4.Localization.CurvatureAngle.term φ n=
        (1/(n+1:ℝ)^3-Real.cos (2*φ*(n+1))/(n+1:ℝ)^3)-
          φ*(Real.sin (2*φ*(n+1))/(n+1:ℝ)^2):=by
      unfold AdS5CFT4.Localization.CurvatureAngle.term
      ring
    simp_rw [T]
    rw [Summable.tsum_sub ((p_sum 3 (by decide)).sub (cosine_sum φ)) ((sine_sum φ).mul_left φ),
      Summable.tsum_sub (p_sum 3 (by decide)) (cosine_sum φ),tsum_mul_left]

  rw [E]
  push_cast
  calc
    _=(4:ℂ)*I^2*((φ:ℂ)*(sine2 φ:ℂ)+(cosine3 φ:ℂ)-(zeta3:ℂ)):=by ring
    _=_:=by rw [Complex.I_sq];ring

#print axioms actual_source_coefficient
#print axioms source_two_loop_readout
end AdS5CFT4.Localization.CurvatureNotebook
