import AdS5CFT4.Gauge.ThermalBallPolar
import Mathlib.Analysis.Calculus.Deriv.Slope
/-! Polynomial first deformation of the physical d=4 thermal ball.
w=m v(t), v=−(t⁴+t⁶)/10 and v′=−t³(2+3t²)/5. The following
are EXACT rationalized expansions of the original polar area, not
formal Taylor truncations. They allow a dominated second-order
limit without assuming an exact nonlinear minimal family. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalBall
open Real Set Filter
open scoped Topology
def shape (t:ℝ):ℝ:= -(t^4+t^6)/10
def shapeD (t:ℝ):ℝ:= -t^3*(2+3*t^2)/5
theorem shape_jet (t:ℝ):HasDerivAt shape (shapeD t) t:=by
  unfold shape shapeD
  apply ((((hasDerivAt_pow 4 t).add (hasDerivAt_pow 6 t)).neg).div_const 10).congr_deriv
  ring
def trial (m t:ℝ):ℝ:=m*shape t
def trialD (m t:ℝ):ℝ:=m*shapeD t
theorem trial_jet (m t:ℝ):HasDerivAt (trial m) (trialD m t) t:=(shape_jet t).const_mul m
theorem shape_nonpos (t:ℝ):shape t≤0:=by
  unfold shape
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)
theorem shape_abs {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):|shape t|≤1/5:=by
  have h4:t^4≤1:=by simpa using (pow_le_pow_left₀ ht.1.le ht.2.le 4)
  have h6:t^6≤1:=by simpa using (pow_le_pow_left₀ ht.1.le ht.2.le 6)
  rw [abs_of_nonpos (shape_nonpos t)]
  unfold shape
  linarith
theorem shapeD_bound {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):|shapeD t|≤t^3:=by
  have h2:t^2≤1:=by simpa using (pow_le_pow_left₀ ht.1.le ht.2.le 2)
  have H:0≤t^3*(2+3*t^2)/5:=by positivity [ht.1]
  unfold shapeD
  rw [show -t^3*(2+3*t^2)/5= -(t^3*(2+3*t^2)/5) by ring,abs_neg,abs_of_nonneg H]
  apply (div_le_iff₀ (by norm_num :0<(5:ℝ))).mpr
  nlinarith [mul_nonneg (show 0≤t^3 by positivity [ht.1]) (sub_nonneg.mpr h2)]
def Fexp (m t:ℝ):ℝ:=exp (4*m*shape t)
theorem exp_le_one {m:ℝ} (hm:0≤m) (t:ℝ):Fexp m t≤1:=by
  unfold Fexp
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (shape_nonpos t))
theorem load_le {m t:ℝ} (hm:0≤m) (ht:t∈Ioo (0:ℝ) 1):
    0≤massLoad m t (trial m t) ∧ massLoad m t (trial m t)≤m:=by
  have t4: t^4≤1:=by simpa using (pow_le_pow_left₀ ht.1.le ht.2.le 4)
  have F:exp (4*trial m t)=Fexp m t:=by unfold trial Fexp;congr 1;ring
  unfold massLoad
  rw [F]
  constructor
  · unfold Fexp;positivity
  · have A:0≤Fexp m t:=by unfold Fexp;positivity
    calc m*Fexp m t*t^4≤m*Fexp m t*1:=mul_le_mul_of_nonneg_left t4 (mul_nonneg hm A)
         _≤m:=by simpa using mul_le_mul_of_nonneg_left (exp_le_one hm t) hm
def linCoeff (t:ℝ):ℝ:=(1-t^2)*t^4
def middleCoeff (m t:ℝ):ℝ:=
  ((2*t*shapeD t+m*t^2*(shapeD t)^2)*Fexp m t+(Fexp m t-1)/m+t^4*Fexp m t)/
    (1-m*t^4*Fexp m t)
def quadraticInside (m t:ℝ):ℝ:=(1-t^2)*((shapeD t)^2+t^4*middleCoeff m t)
def trialG (m t:ℝ):ℝ:=polarG m t (trial m t) (trialD m t)
theorem exact_trialG {m t:ℝ} (hm:0<m) (hhalf:m≤1/2) (ht:t∈Ioo (0:ℝ) 1):
    trialG m t=1+m*linCoeff t+m^2*quadraticInside m t:=by
  have F:exp (4*trial m t)=Fexp m t:=by unfold trial Fexp;congr 1;ring
  have H:0<1-m*t^4*Fexp m t:=by
    have M:massLoad m t (trial m t)=m*t^4*Fexp m t:=by unfold massLoad;rw [F];ring
    have E:massLoad m t (trial m t)≤m:=(load_le hm.le ht).2
    rw [M] at E;linarith
  unfold trialG polarG quadraticInside middleCoeff linCoeff massLoad trialD
  rw [F]
  rw [show m*Fexp m t*t^4=m*t^4*Fexp m t by ring]
  generalize hD:1-m*t^4*Fexp m t=d at H ⊢
  field_simp [hm.ne',H.ne']
  rw [←hD];ring
theorem trialG_ge_one {m t:ℝ} (hm:0≤m) (hhalf:m≤1/2) (ht:t∈Ioo (0:ℝ) 1):
    1≤trialG m t:=by
  have A:0≤1-t^2:=(sqrt_pos.mp (ang_pos ht)).le
  have E:=load_le hm ht
  unfold trialG polarG
  have H:0<1-massLoad m t (trial m t):=by linarith [E.2]
  linarith [mul_nonneg A (sq_nonneg (trialD m t)),
    mul_nonneg (mul_nonneg A (sq_nonneg (1+t*trialD m t))) (div_nonneg E.1 H.le)]
def residual2 (m t:ℝ):ℝ:=
  quadraticInside m t/(sqrt (trialG m t)+1)-
    linCoeff t*(linCoeff t+m*quadraticInside m t)/(2*(sqrt (trialG m t)+1)^2)
def trialSecond (m t:ℝ):ℝ:=angularWeight t*residual2 m t
def firstDensity (t:ℝ):ℝ:=angularWeight t*linCoeff t/2
def trialExcess (m t:ℝ):ℝ:=polarDensity m t (trial m t) (trialD m t)-angularWeight t
theorem exact_trial_excess {m t:ℝ} (hm:0<m) (hhalf:m≤1/2) (ht:t∈Ioo (0:ℝ) 1):
    trialExcess m t=m*firstDensity t+m^2*trialSecond m t:=by
  have E:=exact_trialG hm hhalf ht
  have P:0<trialG m t:=lt_of_lt_of_le zero_lt_one (trialG_ge_one hm.le hhalf ht)
  let S:=sqrt (trialG m t)
  have Sp:0<S:=sqrt_pos.mpr P
  have S2:S^2=trialG m t:=sq_sqrt P.le
  have A:(S-1)*(S+1)=m*linCoeff t+m^2*quadraticInside m t:=by nlinarith [S2,E]
  unfold trialExcess polarDensity firstDensity trialSecond residual2
  change angularWeight t*S-angularWeight t=m*(angularWeight t*linCoeff t/2)+
    m^2*(angularWeight t*(quadraticInside m t/(S+1)-
      linCoeff t*(linCoeff t+m*quadraticInside m t)/(2*(S+1)^2)))
  field_simp [show S+1≠0 by positivity]
  linear_combination angularWeight t*(2*(S+1)-m*linCoeff t)*A
#print axioms shape_jet
#print axioms exact_trialG
#print axioms exact_trial_excess
end AdS5CFT4.Gauge.ThermalBall
