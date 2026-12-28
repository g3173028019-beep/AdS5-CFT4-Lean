import AdS5CFT4.Gauge.ThermalBallTrialIntegral
/-! Matched physical UV cutoff, not a moving-boundary subtraction.
At dimensionless cutoff ε>0 use w_ε=m(v(t)−v(ε)), t∈[ε,1], so both
hot trial and vacuum are anchored at the exact same (r,z) edge:
r=R√(1−ε²), z=Rε. The real profile has strictly decreasing r and
increasing z in the open interval for small m. The true regulated
vacuum-subtracted trial area tends to the previous improper polar
excess by dominated convergence at fixed m. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalBall
open Real Set Filter MeasureTheory
open scoped Topology
def cutTrial (m ε t:ℝ):ℝ:=m*(shape t-shape ε)
theorem cutTrial_jet (m ε t:ℝ):HasDerivAt (cutTrial m ε) (trialD m t) t:=
  ((shape_jet t).sub_const (shape ε)).const_mul m
theorem shape_mono {s t:ℝ} (hs:0≤s) (h:s≤t):shape t≤shape s:=by
  unfold shape
  linarith [pow_le_pow_left₀ hs h 4,pow_le_pow_left₀ hs h 6]
theorem cutTrial_nonpos {m ε t:ℝ} (hm:0≤m) (he:0≤ε) (h:ε≤t):
    cutTrial m ε t≤0:=mul_nonpos_of_nonneg_of_nonpos hm (sub_nonpos.mpr (shape_mono he h))
theorem cutLoad_bound {m ε t:ℝ} (hm:0≤m) (he:0≤ε) (h:ε≤t) (ht:t∈Ioo (0:ℝ) 1):
    0≤massLoad m t (cutTrial m ε t) ∧ massLoad m t (cutTrial m ε t)≤m*t^4:=by
  have E:exp (4*cutTrial m ε t)≤1:=Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (cutTrial_nonpos hm he h))
  unfold massLoad
  constructor
  · positivity
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left E hm) (by positivity)).trans_eq (by ring)
theorem cut_boundary (R m ε:ℝ):
    radialCoord R (cutTrial m ε) ε=R*ang ε ∧ depthCoord R (cutTrial m ε) ε=R*ε:=by
  simp [radialCoord,depthCoord,radius,cutTrial]
theorem cut_actual_tangents {R m ε t:ℝ} (hp:0<R) (hm:0≤m) (mh:m≤1/2)
    {ht:t∈Ioo (0:ℝ) 1}:
    deriv (radialCoord R (cutTrial m ε)) t<0 ∧ 0<deriv (depthCoord R (cutTrial m ε)) t:=by
  have D:=cutTrial_jet m ε t
  rw [(radial_jet ht D).deriv,(depth_jet D).deriv]
  have ap:=ang_pos ht
  have ρp:0<radius R (cutTrial m ε) t:=by unfold radius;positivity
  have Sd:shapeD t≤0:=by unfold shapeD;exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity [ht.1])) (by positivity)) (by norm_num)
  have v0:trialD m t≤0:=mul_nonpos_of_nonneg_of_nonpos hm Sd
  have Sd1: -1≤shapeD t:=by
    have E:|shapeD t|≤1:=(shapeD_bound ht).trans (by simpa using pow_le_pow_left₀ ht.1.le ht.2.le 3)
    rw [abs_of_nonpos Sd] at E;linarith
  have p:0≤t*m:=by positivity [ht.1]
  have Z:t*m≤1/2:=by
    have H:t*m≤1*m:=mul_le_mul_of_nonneg_right ht.2.le hm
    linarith
  have B:0<1+t*trialD m t:=by
    unfold trialD
    nlinarith [mul_nonneg p (show 0≤shapeD t+1 by linarith)]
  exact ⟨mul_neg_of_pos_of_neg ρp (sub_neg_of_lt ((mul_nonpos_of_nonpos_of_nonneg v0 ap.le).trans_lt (div_pos ht.1 ap))),
    mul_pos ρp B⟩
def cutG (m ε t:ℝ):ℝ:=polarG m t (cutTrial m ε t) (trialD m t)
def cutExcess (m ε t:ℝ):ℝ:=polarDensity m t (cutTrial m ε t) (trialD m t)-angularWeight t
theorem cutG_bound {m ε t:ℝ} (hm:0≤m) (mh:m≤1/2) (he:0≤ε) (h:ε≤t) (ht:t∈Ioo (0:ℝ) 1):
    1≤cutG m ε t ∧ cutG m ε t-1≤2*t^4:=by
  have A:0≤1-t^2:=(sqrt_pos.mp (ang_pos ht)).le
  have A1:1-t^2≤1:=by linarith [sq_nonneg t]
  have t2:t^2≤1:=by simpa using pow_le_pow_left₀ ht.1.le ht.2.le 2
  have t4:t^4≤1:=by simpa using pow_le_pow_left₀ ht.1.le ht.2.le 4
  have Sd:shapeD t≤0:=by
    unfold shapeD
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity [ht.1])) (by positivity)) (by norm_num)
  have v0:trialD m t≤0:=mul_nonpos_of_nonneg_of_nonpos hm Sd
  have d1:|shapeD t|≤t^3:=shapeD_bound ht
  have d2:(shapeD t)^2≤t^4:=by
    calc (shapeD t)^2=|shapeD t|^2:=by rw [sq_abs]
         _≤(t^3)^2:=pow_le_pow_left₀ (abs_nonneg _) d1 2
         _=t^4*t^2:=by ring
         _≤t^4*1:=mul_le_mul_of_nonneg_left t2 (by positivity)
         _=_:=by ring
  have m2:m^2≤1/4:=by nlinarith
  have V:(trialD m t)^2≤t^4/4:=by
    unfold trialD
    rw [mul_pow]
    calc m^2*shapeD t^2≤m^2*t^4:=mul_le_mul_of_nonneg_left d2 (sq_nonneg _)
         _≤(1/4)*t^4:=mul_le_mul_of_nonneg_right m2 (by positivity)
         _=_:=by ring
  have Sd1: -1≤shapeD t:=by
    have E:|shapeD t|≤1:=d1.trans (by simpa using pow_le_pow_left₀ ht.1.le ht.2.le 3)
    rw [abs_of_nonpos Sd] at E;linarith
  have p:0≤t*m:=by positivity [ht.1]
  have P:t*m≤1/2:=by
    have H:t*m≤1*m:=mul_le_mul_of_nonneg_right ht.2.le hm
    linarith
  have B0:0≤1+t*trialD m t:=by unfold trialD;nlinarith [mul_nonneg p (show 0≤shapeD t+1 by linarith)]
  have B1:1+t*trialD m t≤1:=by linarith [mul_nonpos_of_nonneg_of_nonpos ht.1.le v0]
  have B:(1+t*trialD m t)^2≤1:=by simpa only [one_pow] using pow_le_pow_left₀ B0 B1 2
  let u:=massLoad m t (cutTrial m ε t)
  have U0:0≤u:=(cutLoad_bound hm he h ht).1
  have U1:u≤m*t^4:=(cutLoad_bound hm he h ht).2
  have U2:u≤1/2:=U1.trans ((mul_le_mul_of_nonneg_left t4 hm).trans (by simpa using mh))
  have Up:0<1-u:=by linarith
  have ur:0≤u/(1-u):=div_nonneg U0 Up.le
  have H:u/(1-u)≤t^4:=by
    apply (div_le_iff₀ Up).mpr
    nlinarith [mul_nonneg (show 0≤t^4 by positivity) (show 0≤1/2-u by linarith),mul_nonneg (show 0≤t^4 by positivity) (show 0≤1/2-m by linarith)]
  change 1≤1+(1-t^2)*(trialD m t)^2+(1-t^2)*(1+t*trialD m t)^2*(u/(1-u)) ∧
    1+(1-t^2)*(trialD m t)^2+(1-t^2)*(1+t*trialD m t)^2*(u/(1-u))-1≤2*t^4
  have X:0≤(1-t^2)*(trialD m t)^2:=mul_nonneg A (sq_nonneg _)
  have Y:0≤(1-t^2)*(1+t*trialD m t)^2*(u/(1-u)):=mul_nonneg (mul_nonneg A (sq_nonneg _)) ur
  have Xb:(1-t^2)*(trialD m t)^2≤t^4/4:=
    (mul_le_mul_of_nonneg_right A1 (sq_nonneg _)).trans (by simpa using V)
  have Yb:(1-t^2)*(1+t*trialD m t)^2*(u/(1-u))≤t^4:=by
    have K:(1-t^2)*(1+t*trialD m t)^2≤1:=(mul_le_mul_of_nonneg_right A1 (sq_nonneg _)).trans (by simpa using B)
    exact (mul_le_mul_of_nonneg_right K ur).trans (by simpa using H)
  constructor <;>linarith
theorem cut_excess_majorant {m ε t:ℝ} (hm:0≤m) (mh:m≤1/2) (he:0≤ε) (h:ε≤t) (ht:t∈Ioo (0:ℝ) 1):
    ‖cutExcess m ε t‖≤2*t:=by
  have ⟨A,B⟩:=cutG_bound hm mh he h ht
  have C:1≤sqrt (cutG m ε t):=by
    exact (le_sqrt zero_le_one (by linarith)).mpr (by simpa only [one_pow] using A)
  have D:sqrt (cutG m ε t)≤cutG m ε t:=by
    apply (sqrt_le_left (by linarith)).mpr
    nlinarith [mul_nonneg (show 0≤cutG m ε t by linarith) (show 0≤cutG m ε t-1 by linarith)]
  have W:0≤angularWeight t:=div_nonneg (sqrt_nonneg _) (pow_nonneg ht.1.le _)
  have ang1:ang t≤1:=by unfold ang;exact (sqrt_le_left zero_le_one).mpr (by linarith [sq_nonneg t])
  unfold cutExcess polarDensity
  change ‖angularWeight t*sqrt (cutG m ε t)-angularWeight t‖≤2*t
  rw [show angularWeight t*sqrt (cutG m ε t)-angularWeight t=angularWeight t*(sqrt (cutG m ε t)-1) by ring,Real.norm_of_nonneg (mul_nonneg W (sub_nonneg.mpr C))]
  calc _≤angularWeight t*(2*t^4):=mul_le_mul_of_nonneg_left (by linarith [D,B]) W
       _≤1/t^3*(2*t^4):=mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ang1 (pow_nonneg ht.1.le _)) (by positivity)
       _=_:=by field_simp [ht.1.ne']
#print axioms cut_boundary
#print axioms cut_actual_tangents
#print axioms cut_excess_majorant
end AdS5CFT4.Gauge.ThermalBall
