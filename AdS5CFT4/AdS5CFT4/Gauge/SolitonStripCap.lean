import AdS5CFT4.Gauge.SolitonStripUV
/-! A strict opposite area sign on turns sufficiently close to
the cap, from an actual uniform logarithmic lower bound on the
finite excess. This proves at least one equal-area candidate,
not uniqueness or the exact physical transition width. -/
noncomputable section
namespace AdS5CFT4.Gauge.SolitonStrip
open Real Set MeasureTheory Filter
open scoped Interval Topology
theorem cap_kernel_lower {b t:ℝ}(hb:b∈Ioo (0:ℝ) 1)
    (ht:t∈Ioo (0:ℝ) (1/2))(δ:1-b≤t):
    (1-b)/(80*t)≤excessKernel b t:=by
  have M:t∈Ioc (0:ℝ) 1:=⟨ht.1,by linarith [ht.2]⟩
  obtain ⟨a,d,_,_⟩:=gaps ⟨hb.1.le,hb.2.le⟩ M
  have u:0≤1-t:=sub_nonneg.mpr M.2
  have v:1-t≤1:=by linarith [ht.1]
  have hδ:0≤1-b:=sub_nonneg.mpr hb.2.le
  have P4:(1-t)^4≤1:=by simpa using pow_le_pow_left₀ u v 4
  have P3:(1-t)^3≤1:=by simpa using pow_le_pow_left₀ u v 3
  have P2:(1-t)^2≤1:=by simpa using pow_le_pow_left₀ u v 2
  have E:1-(1-t)^4=t*(1+(1-t)+(1-t)^2+(1-t)^3):=by ring
  have F:1-(1-t)^4≤4*t:=by
    rw [E]
    have W:1+(1-t)+(1-t)^2+(1-t)^3≤4:=by linarith
    nlinarith [mul_le_mul_of_nonneg_left W ht.1.le]
  have G:A b t≤5*t:=by
    have X:A b t=1-(1-t)^4+(1-b)*(1-t)^4:=by unfold A;ring
    rw [X];nlinarith [mul_le_mul_of_nonneg_left P4 hδ]
  have D:B b t≤A b t:=by unfold A B;nlinarith [mul_nonneg hδ (pow_nonneg u 6)]
  have S:sqrt (B b t)≤sqrt (A b t):=sqrt_le_sqrt D
  have R:sqrt (B b t)*(sqrt (A b t)+sqrt (B b t))≤10*t:=by
    calc
      _≤sqrt (A b t)*(sqrt (A b t)+sqrt (A b t)):=
        mul_le_mul S (add_le_add_right S _) (by positivity) (sqrt_nonneg _)
      _=2*sqrt (A b t)^2:=by ring
      _=2*A b t:=by rw [sq_sqrt a.le]
      _≤_:=by linarith
  have U:(1/8:ℝ)≤(1-t)^3:=by
    have Z:1/2≤1-t:=by linarith [ht.2]
    have K:=pow_le_pow_left₀ (by norm_num:0≤(1/2:ℝ)) Z 3
    norm_num at K
    exact K
  have tp:0<t:=ht.1
  unfold excessKernel
  calc
    _=((1-b)/8)/(10*t):=by ring
    _≤((1-b)*(1-t)^3)/(10*t):=div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left U hδ]) (by positivity)
    _≤_:=div_le_div_of_nonneg_left (by positivity) (by positivity) R

def capDistance:ℝ:=exp (-100)/2
theorem capDistance_pos:0<capDistance:=by unfold capDistance;positivity
theorem capDistance_small:capDistance<1/2:=by unfold capDistance;have H:exp (-100)<1:=exp_lt_one_iff.mpr (by norm_num);linarith
theorem near_cap_positive {b:ℝ}(hb:b∈Ioo (0:ℝ) 1)(small:1-b≤capDistance):
    0<scaledDifference b:=by
  let d:=capDistance
  have h0:0<d:=capDistance_pos
  have h1:d<1/2:=capDistance_small
  have I:=excess_integrable ⟨hb.1.le,hb.2.le⟩
  have J:IntervalIntegrable (excessKernel b) volume d (1/2):=I.mono_set (by
    rw [uIcc_of_le h1.le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc (by linarith) (by norm_num))
  have CI:ContinuousOn (fun t:ℝ=>((1-b)/(80:ℝ))*t⁻¹) (Icc d (1/2)):=by
    exact continuousOn_const.mul (continuousOn_id.inv₀ (fun _ ht=>(h0.trans_le ht.1).ne'))
  have DI:IntervalIntegrable (fun t:ℝ=>((1-b)/(80:ℝ))*t⁻¹) volume d (1/2):=CI.intervalIntegrable_of_Icc h1.le
  have L:=intervalIntegral.integral_mono_on_of_le_Ioo h1.le DI J (fun t ht=>by
    have Z:=cap_kernel_lower hb ⟨h0.trans ht.1,ht.2⟩ (small.trans ht.1.le)
    rw [show (1-b)/(80:ℝ)*t⁻¹=(1-b)/(80*t) by ring]
    exact Z)
  rw [intervalIntegral.integral_const_mul,integral_inv_of_pos h0 (by norm_num)] at L
  have LOG:log (1/2:ℝ)-log d=100:=by
    unfold d capDistance
    rw [Real.log_div (exp_ne_zero _) (by norm_num: (2:ℝ)≠0),Real.log_exp,Real.log_div (by norm_num: (1:ℝ)≠0) (by norm_num: (2:ℝ)≠0),log_one]
    ring
  rw [Real.log_div (by norm_num: (1/2:ℝ)≠0) h0.ne',LOG] at L
  have N:=intervalIntegral.integral_mono_interval h0.le h1.le (by norm_num: (1/2:ℝ)≤1)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht;exact excess_nonneg ⟨hb.1.le,hb.2.le⟩ ht)
    I
  have E:b≤sqrt b:=by
    have S:sqrt b≤1:=by simpa using sqrt_le_sqrt hb.2.le
    calc
      b=sqrt b^2:=(sq_sqrt hb.1.le).symm
      _≤_:=by nlinarith [mul_nonneg (sqrt_nonneg b) (sub_nonneg.mpr S)]
  unfold scaledDifference
  nlinarith [L,N,E,hb.2]

theorem area_crossing:∃b∈Ioo (0:ℝ) 1,scaledDifference b=0:=by
  let b₁:=1-capDistance/2
  have h01:0<capDistance:=capDistance_pos
  have h11:capDistance<1/2:=capDistance_small
  have hB:b₁∈Ioo (0:ℝ) 1:=by
    unfold b₁
    constructor <;>linarith
  have P:0<scaledDifference b₁:=near_cap_positive hB (by unfold b₁;linarith)
  have C:ContinuousOn scaledDifference (Icc 0 b₁):=
    difference_continuous.mono (Icc_subset_Icc_right hB.2.le)
  have R: (0:ℝ)∈Icc (scaledDifference 0) (scaledDifference b₁):=⟨ultraviolet_negative.le,P.le⟩
  have Q:=intermediate_value_Icc hB.1.le C R
  obtain ⟨b,hb,E⟩:=Q
  have lo:0<b:=by
    by_contra H
    have X:b=0:=le_antisymm (le_of_not_gt H) hb.1
    rw [X] at E
    exact ultraviolet_negative.ne E
  exact ⟨b,⟨lo,hb.2.trans_lt hB.2⟩,E⟩
#print axioms cap_kernel_lower
#print axioms near_cap_positive
#print axioms area_crossing
end AdS5CFT4.Gauge.SolitonStrip
