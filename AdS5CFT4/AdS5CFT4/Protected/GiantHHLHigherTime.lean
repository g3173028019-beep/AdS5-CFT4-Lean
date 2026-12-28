import AdS5CFT4.Protected.GiantHHLTime
/-! Scalar central geodesic kernels, including charge-changing heavy
wavefunction e^τ for L=3,k=1. Absolute convergence and both Hessian
moments are on the entire real orbit. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantHHL.Time
open Real MeasureTheory Filter
open scoped Topology
def k4(t:ℝ):ℝ:=k t^2
def d4(t:ℝ):ℝ:= -4*w t*k4 t
def dd4(t:ℝ):ℝ:=(20*w t^2-4)*k4 t
def k3(t:ℝ):ℝ:=1/cosh t^3
def d3(t:ℝ):ℝ:= -3*w t*k3 t
def dd3(t:ℝ):ℝ:=(12*w t^2-3)*k3 t
theorem k4_derivs(t:ℝ): HasDerivAt k4 (d4 t) t ∧ HasDerivAt d4 (dd4 t) t:=by
 constructor
 · unfold k4;apply ((dk t).pow 2).congr_deriv;unfold d d4 k4;ring
 · have H:=(((dw t).mul ((dk t).pow 2)).const_mul (-4))
   convert H using 1
   · funext y;unfold d4 k4;simp only [Pi.mul_apply,Pi.pow_apply];ring
   · simp only [Pi.pow_apply];unfold d dd4 k4
     linear_combination (norm:=ring_nf) 4*k t^2*(sumsq t)
theorem k3_derivs(t:ℝ): HasDerivAt k3 (d3 t) t ∧ HasDerivAt d3 (dd3 t) t:=by
 have h:HasDerivAt k3 (d3 t) t:=by
  unfold k3;apply ((hasDerivAt_const t (1:ℝ)).div ((hasDerivAt_cosh t).pow 3) (by rw [Pi.pow_apply];positivity)).congr_deriv
  simp only [Pi.pow_apply];unfold d3 w k3;field_simp [(cosh_pos t).ne'] <;>ring
 refine ⟨h,?_⟩
 convert (((dw t).mul h).const_mul (-3)) using 1
 · funext y;unfold d3;simp [Pi.mul_apply] <;>ring
 · unfold d3 dd3;linear_combination (norm:=ring_nf) 3*k3 t*(sumsq t)
theorem weighted(t:ℝ): exp t*k3 t=(1+w t)*k t:=by
 unfold k3 w k;rw [show exp t=cosh t+sinh t by rw [cosh_eq,sinh_eq];ring]
 field_simp [(cosh_pos t).ne'] <;>ring
lemma wb(t:ℝ): |w t|≤1:=by rw [abs_le];have h:=sumsq t;have p:=pos t;constructor<;>nlinarith
lemma kb(t:ℝ):0≤k t ∧ k t≤1:=⟨(pos t).le,by nlinarith [sumsq t,sq_nonneg (w t)]⟩
lemma k4_integrable:Integrable k4:=by
 apply integrable_k.mono' ((continuous_iff_continuousAt.mpr (fun t=>(k4_derivs t).1.continuousAt)).aestronglyMeasurable)
 filter_upwards with t
 rw [k4,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];nlinarith [mul_nonneg (kb t).1 (sub_nonneg.mpr (kb t).2)]
lemma dd4_integrable:Integrable dd4:=by
 have W:Continuous w:=continuous_iff_continuousAt.mpr fun t=>(dw t).continuousAt
 have K:Continuous k:=continuous_iff_continuousAt.mpr fun t=>(dk t).continuousAt
 apply (k4_integrable.const_mul 24).mono' (by unfold dd4 k4;fun_prop)
 filter_upwards with t
 rw [dd4,Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0≤k4 t by unfold k4;positivity)]
 have p:|20*w t^2-4|≤24:=by
  rw [abs_le];have q:=kb t;constructor <;> nlinarith [sumsq t,sq_nonneg (w t)]
 exact mul_le_mul_of_nonneg_right p (show 0≤k4 t by unfold k4;positivity)
lemma time3_integrable:Integrable (fun t=>exp t*k3 t):=by
 have W:Continuous w:=continuous_iff_continuousAt.mpr fun t=>(dw t).continuousAt
 have K:Continuous k:=continuous_iff_continuousAt.mpr fun t=>(dk t).continuousAt
 simp_rw [weighted]
 apply (integrable_k.const_mul 2).mono' (by fun_prop)
 filter_upwards with t
 rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (kb t).1]
 have p:|1+w t|≤2:=by have h:=abs_le.mp (wb t);rw [abs_le];constructor<;>linarith
 exact mul_le_mul_of_nonneg_right p (kb t).1
lemma time3dd_integrable:Integrable (fun t=>exp t*dd3 t):=by
 have W:Continuous w:=continuous_iff_continuousAt.mpr fun t=>(dw t).continuousAt
 have K:Continuous k:=continuous_iff_continuousAt.mpr fun t=>(dk t).continuousAt
 simp_rw [dd3,show ∀t:ℝ,exp t*((12*w t^2-3)*k3 t)=(12*w t^2-3)*(exp t*k3 t) by intro;ring,weighted]
 have H:=time3_integrable; simp_rw [weighted] at H
 apply (H.const_mul 15).mono' (by fun_prop)
 filter_upwards with t
 rw [Real.norm_eq_abs,abs_mul]
 have p:|12*w t^2-3|≤15:=by rw [abs_le];constructor <;> nlinarith [sumsq t,(kb t).1,sq_nonneg (w t)]
 have q:0≤(1+w t)*k t:=mul_nonneg (by have h:=abs_le.mp (wb t);linarith) (kb t).1
 rw [abs_of_nonneg q];exact mul_le_mul_of_nonneg_right p q
theorem integrated4:(∫t,k4 t)=4/3 ∧ (∫t,dd4 t)=0:=by
 let F:=fun t:ℝ=>w t-w t^3/3
 have fd(t:ℝ):HasDerivAt F (k4 t) t:=by
  apply ((dw t).sub (((dw t).pow 3).div_const 3)).congr_deriv
  unfold k4;linear_combination (norm:=ring_nf) -k t*(sumsq t)
 have FT {m:ℝ}{l:Filter ℝ}(h:Tendsto w l (𝓝 m)):Tendsto F l (𝓝 (m-m^3/3)):=h.sub ((h.pow 3).div_const 3)
 constructor
 · rw [integral_of_hasDerivAt_of_tendsto fd k4_integrable (FT wbot) (FT wtop)];norm_num
 · have dt {m:ℝ}{l:Filter ℝ}(h:Tendsto w l (𝓝 m))(hm:m^2=1):Tendsto d4 l (𝓝 0):=by
    have q:=(h.const_mul (-4)).mul ((kzero h hm).pow 2);norm_num at q;apply q.congr;intro t;unfold d4 k4;ring
   rw [integral_of_hasDerivAt_of_tendsto (fun t=>(k4_derivs t).2) dd4_integrable (dt wbot (by norm_num)) (dt wtop (by norm_num)),sub_self]
theorem integrated3:(∫t,exp t*k3 t)=2 ∧ (∫t,exp t*dd3 t)=2:=by
 let F:=fun t:ℝ=>w t+w t^2/2
 let G:=fun t:ℝ=>4*w t^3-3*w t+3*w t^4-3*w t^2/2
 have fd(t:ℝ):HasDerivAt F (exp t*k3 t) t:=by
  apply ((dw t).add (((dw t).pow 2).div_const 2)).congr_deriv
  rw [weighted];ring
 have gd(t:ℝ):HasDerivAt G (exp t*dd3 t) t:=by
  convert (((((dw t).pow 3).const_mul 4).sub ((dw t).const_mul 3)).add (((dw t).pow 4).const_mul 3)).sub (((dw t).pow 2).const_mul (3/2)) using 1
  · funext y;unfold G;simp only [Pi.pow_apply,Pi.add_apply,Pi.sub_apply];ring
  · rw [dd3,show exp t*((12*w t^2-3)*k3 t)=(12*w t^2-3)*(exp t*k3 t) by ring,weighted];ring
 have FT {m:ℝ}{l:Filter ℝ}(h:Tendsto w l (𝓝 m)):Tendsto F l (𝓝 (m+m^2/2)):=h.add ((h.pow 2).div_const 2)
 have GT {m:ℝ}{l:Filter ℝ}(h:Tendsto w l (𝓝 m)):Tendsto G l (𝓝 (4*m^3-3*m+3*m^4-3*m^2/2)):=by
  convert (((((h.pow 3).const_mul 4).sub (h.const_mul 3)).add ((h.pow 4).const_mul 3)).sub (((h.pow 2).const_mul 3).div_const 2)) using 1<;>simp [G] <;>ring
 constructor
 · rw [integral_of_hasDerivAt_of_tendsto fd time3_integrable (FT wbot) (FT wtop)];norm_num
 · rw [integral_of_hasDerivAt_of_tendsto gd time3dd_integrable (GT wbot) (GT wtop)];norm_num
end AdS5CFT4.Protected.GiantHHL.Time
#print axioms AdS5CFT4.Protected.GiantHHL.Time.integrated4
#print axioms AdS5CFT4.Protected.GiantHHL.Time.integrated3
