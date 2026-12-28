import AdS5CFT4.Localization.WilsonBoundaryWeakWeight
/-! The exact source rational propagation factor, without dropping
the moving sqrt denominator, admits a uniform all-charge bound.
For L=0 the remaining conditionally convergent harmonic part
can be isolated from an absolutely summable error. -/
noncomputable section
open Complex Real Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.BoundaryDressing

def rad(t:ℝ):ℝ:=Real.sqrt (1+16*t^2)
def h(t:ℝ):ℝ:=4/(rad t*(1+rad t)^2)
def prop(t:ℝ):ℝ:=(rad t-1)/(rad t+1)
def corrected(g:ℝ)(a:ℕ):ℝ:=h (g/a)*relativeF g a
def signedF(g:ℝ)(a:ℕ):ℝ:=commonF g*relativeF g a

lemma rad_sq(t:ℝ):rad t^2=1+16*t^2:=Real.sq_sqrt (by positivity)
lemma rad_ge(t:ℝ):1≤rad t:=by unfold rad;rw [Real.le_sqrt (by norm_num)] <;> nlinarith
lemma rad_pos(t:ℝ):0<rad t:=zero_lt_one.trans_le (rad_ge _)
lemma rad_diff(t:ℝ):rad t-1≤8*t^2:=by
  have A:=rad_ge t
  have B:=rad_sq t
  nlinarith [sq_nonneg (rad t-1)]

lemma h_nonneg(t:ℝ):0≤h t:=by unfold h;positivity [rad_pos t]
lemma h_le_one(t:ℝ):h t≤1:=by
  unfold h
  apply (div_le_iff₀ (by positivity [rad_pos t])).mpr
  have A:=rad_ge t
  have B:4≤(1+rad t)^2:=by nlinarith
  simpa using B.trans (show (1+rad t)^2≤rad t*(1+rad t)^2 by
    simpa using mul_le_mul_of_nonneg_right A (sq_nonneg (1+rad t)))
lemma h_deficit(t:ℝ):1-h t≤16*t^2:=by
  have D:1≤rad t:=rad_ge _
  have E:0<rad t:=rad_pos _
  let b:=2/(1+rad t)
  have B:0<b:=by unfold b;positivity
  have B1:b≤1:=(div_le_one (by positivity)).mpr (by linarith)
  have I:0<(rad t)⁻¹:=inv_pos.mpr E
  have I1:(rad t)⁻¹≤1:=(inv_le_one₀ E).2 D
  have V:h t=(rad t)⁻¹*b^2:=by unfold h b;field_simp [E.ne', (show 1+rad t≠0 by positivity)];ring
  have K:1-(rad t)⁻¹≤rad t-1:=by
    rw [show 1-(rad t)⁻¹=(rad t-1)/(rad t) by field_simp [E.ne']]
    exact (div_le_iff₀ E).mpr (le_mul_of_one_le_right (sub_nonneg.mpr D) D)
  have L:1-b≤(rad t-1)/2:=by
    have W:1-b=(rad t-1)/(1+rad t):=by unfold b;field_simp [(show 1+rad t≠0 by positivity)];ring
    rw [W]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr D) (by norm_num) (by linarith)
  have M:1-b^2≤rad t-1:=by nlinarith [sq_nonneg (1-b)]
  have N:1-(rad t)⁻¹*b^2≤(1-(rad t)⁻¹)+(1-b^2):=by
    nlinarith [mul_nonneg (sub_nonneg.mpr I1) (sub_nonneg.mpr (pow_le_one₀ (n:=2) B.le B1))]
  rw [V]
  linarith [rad_diff t]
lemma prop_factor(t:ℝ):prop t=16*t^2/(1+rad t)^2:=by
  unfold prop
  have S:=rad_sq t
  have H:rad t+1≠0:=by positivity [rad_pos t]
  have J:1+rad t≠0:=by positivity [rad_pos t]
  field_simp [H,J]
  linear_combination (rad t+1)*S

lemma corrected_error{g:ℝ}(G:0<g)(T:g≤1/20)(a:ℕ)(A:0<a):
    |corrected g a-1|≤(16+128*π^2)*g^2/a:=by
  have A':0<(a:ℝ):=by exact_mod_cast A
  have A1:1≤(a:ℝ):=by exact_mod_cast A
  have B:=relativeF_error G T a A
  have C:|h (g/a)-1|=1-h (g/a):=by rw [abs_of_nonpos (sub_nonpos.mpr (h_le_one _))];ring
  unfold corrected
  rw [show h (g/a)*relativeF g a-1=h (g/a)*(relativeF g a-1)+(h (g/a)-1) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (h_nonneg _),C]
  have H:h (g/a)*|relativeF g a-1|≤128*π^2*g^3/a:=
    (mul_le_of_le_one_left (abs_nonneg _) (h_le_one _)).trans B
  have J:1-h (g/a)≤16*(g/a)^2:=h_deficit _
  have G3:g^3≤g^2:=by rw [pow_succ];exact mul_le_of_le_one_right (sq_nonneg g) (by linarith)
  have K:128*π^2*g^3/a≤128*π^2*g^2/a:=by gcongr
  have L:16*(g/a)^2≤16*g^2/a:=by
    rw [div_pow,←mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) A' (by nlinarith)
  calc
    _≤128*π^2*g^3/a+16*(g/a)^2:=add_le_add H J
    _≤128*π^2*g^2/a+16*g^2/a:=add_le_add K L
    _=_:=by ring

lemma source_factor{g:ℝ}(G:0<g)(a:ℕ)(A:0<a):
    prop (g/a)*(a:ℝ)/rad (g/a)*signedF g a=
      4*g^2*commonF g*corrected g a/a:=by
  have A':(a:ℝ)≠0:=by exact_mod_cast A.ne'
  rw [prop_factor]
  unfold signedF corrected h
  field_simp [A', (rad_pos (g/a)).ne', (show 1+rad (g/a)≠0 by positivity [rad_pos (g/a)])]
  <;> ring

#print axioms corrected_error
#print axioms source_factor
end AdS5CFT4.Localization.BoundaryDressing
