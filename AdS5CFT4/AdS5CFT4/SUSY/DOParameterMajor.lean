import AdS5CFT4.SUSY.DOParameterCoeff
import AdS5CFT4.SUSY.MarginalShortResidueMajor
/-! On a unit-width exchanged-weight interval bounded away
from zero, the actual derivative has a uniform Gauss
coefficient majorant. Shifting both upper parameters by
one absorbs the extra factor n from differentiating the
Pochhammer product. No unjustified differentiation of an
infinite hypergeometric series is used. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpin
open Real BigOperators Finset MarginalDescendant

lemma inverseRiseSum_nonneg(h:ℝ)(hh:0<h)(n:ℕ):0≤ inverseRiseSum h n:=by
  unfold inverseRiseSum
  exact sum_nonneg fun _ _=>inv_nonneg.mpr (by positivity)

lemma inverseRiseSum_bound(b h:ℝ)(hb:0<b)(hh:b≤h)(n:ℕ):
    inverseRiseSum h n≤(n:ℝ)/b:=by
  unfold inverseRiseSum
  calc
    _≤∑k∈range n,b⁻¹:=by
      apply sum_le_sum
      intro k _
      exact (inv_le_inv₀ (by linarith [Nat.cast_nonneg (α:=ℝ) k]) hb).2 (by linarith [Nat.cast_nonneg (α:=ℝ) k])
    _=_:=by simp [div_eq_mul_inv,nsmul_eq_mul]

lemma weighted_coeff_shift(b s:ℝ)(hb:0<b)(hs:0≤s)(n:ℕ):
    (n:ℝ)*coeff b (s+1) n≤(b+s+1)*coeff b (s+2) n:=by
  let a:=b+s+1
  have ha:0<a:=by dsimp [a]; positivity
  have N:0≤(n:ℝ):=Nat.cast_nonneg _
  have P:0≤coeff b (s+1) n:=coeff_nonneg hb _ _
  have R:=congrArg (fun t:ℝ=>t^2) (rise_shift_product a n)
  have Q:(a+n)^2*coeff b (s+1) n=a^2*coeff b (s+2) n:=by
    unfold coeff
    rw [show b+(s+1)=a by dsimp [a];ring,show b+(s+2)=a+1 by dsimp [a];ring]
    simp only [mul_pow] at R
    calc
      _=(rise a n^2*(a+n)^2)/(rise (2*b) n*(n.factorial:ℝ)):=by ring
      _=_:=by rw [R];ring
  have D:a*(n:ℝ)≤(a+n)^2:=by nlinarith [mul_nonneg ha.le N,sq_nonneg a,sq_nonneg (n:ℝ)]
  have E:=mul_le_mul_of_nonneg_right D P
  rw [Q] at E
  change (n:ℝ)*coeff b (s+1) n≤a*coeff b (s+2) n
  apply le_of_mul_le_mul_left _ ha
  convert E using 1 <;> ring

theorem actual_coeff_derivative_major(b h s:ℝ)(hb:0<b)(hs:0≤s)
    (h0:b≤h)(h1:h≤b+1)(n:ℕ):
    |coeffParameterDerivative h s n|≤(2*(b+s+1)/b)*coeff b (s+2) n:=by
  have hh:0<h:=hb.trans_le h0
  have U:0<h+s:=by linarith
  have B1:=inverseRiseSum_bound b (h+s) hb (by linarith) n
  have B2:=inverseRiseSum_bound b (2*h) hb (by linarith) n
  have R1:=inverseRiseSum_nonneg (h+s) U n
  have R2:=inverseRiseSum_nonneg (2*h) (by positivity) n
  have M:|inverseRiseSum (h+s) n-inverseRiseSum (2*h) n|≤(n:ℝ)/b:=
    abs_le.mpr ⟨by linarith,by linarith⟩
  have C:=highCoeff_major (h0:=b) (g:=h-b) hb (by linarith) (by linarith) s n
  rw [abs_of_nonneg hs,show b+(h-b)=h by ring] at C
  unfold coeffParameterDerivative
  rw [abs_mul,abs_of_nonneg (by positivity [coeff_nonneg hh s n])]
  calc
    _≤2*coeff h s n*((n:ℝ)/b):=mul_le_mul_of_nonneg_left M (by positivity [coeff_nonneg hh s n])
    _≤2*coeff b (s+1) n*((n:ℝ)/b):=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left C (by norm_num)) (by positivity)
    _=(2/b)*((n:ℝ)*coeff b (s+1) n):=by ring
    _≤(2/b)*((b+s+1)*coeff b (s+2) n):=
      mul_le_mul_of_nonneg_left (weighted_coeff_shift b s hb hs n) (by positivity)
    _=_:=by ring

#print axioms weighted_coeff_shift
#print axioms actual_coeff_derivative_major
end AdS5CFT4.SUSY.MarginalSpin
