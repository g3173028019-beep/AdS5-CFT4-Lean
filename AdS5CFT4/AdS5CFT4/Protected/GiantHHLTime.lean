import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-! # The noncompact center-time orbit is not an arbitrary constant
The unit dimension-two global bulk-to-boundary profile restricts to sech²τ
on the central geodesic. Both its integral and that of its true Hessian
are absolutely convergent over the *whole* real orbit. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantHHL.Time
open Real Filter MeasureTheory
open scoped Topology
def w(t:ℝ):ℝ:=sinh t/cosh t
def k(t:ℝ):ℝ:=1/(cosh t)^2
def d(t:ℝ):ℝ:= -2*w t*k t
def dd(t:ℝ):ℝ:=4*(w t)^2*k t-2*(k t)^2
lemma sumsq(t:ℝ):(w t)^2+k t=1:=by
 unfold w k;field_simp [(cosh_pos t).ne'];nlinarith only [cosh_sq_sub_sinh_sq t]
lemma pos(t:ℝ):0<k t:=by unfold k;positivity
lemma dw(t:ℝ):HasDerivAt w (k t) t:=by
 unfold w k;convert (hasDerivAt_sinh t).div (hasDerivAt_cosh t) (cosh_pos t).ne' using 1
 rw [div_left_inj' (pow_ne_zero _ (cosh_pos t).ne')];nlinarith only [cosh_sq_sub_sinh_sq t]
lemma dk(t:ℝ):HasDerivAt k (d t) t:=by
 have e:k=fun t=>1-(w t)^2:=funext fun x=>by linarith [sumsq x]
 have g:=((dw t).pow 2).const_sub 1
 change HasDerivAt (fun x=>1-(w x)^2) _ t at g
 rw [←e] at g;convert g using 1 <;> simp [d] <;> ring
lemma ddk(t:ℝ):HasDerivAt d (dd t) t:=by
 convert (((dw t).mul (dk t)).const_mul (-2)) using 1
 · funext u;simp [d,Pi.mul_apply];ring
 · unfold dd d;ring
lemma exp_read(t:ℝ):w t=(1-(exp (-t))^2)/(1+(exp (-t))^2):=by
 unfold w;rw [sinh_eq,cosh_eq,exp_neg];field_simp [(exp_pos t).ne'] <;> ring
lemma wtop:Tendsto w atTop (𝓝 1):=by
 have h:=tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot (G:=ℝ))
 have h':Tendsto (fun t:ℝ=>(exp (-t))^2) atTop (𝓝 0):=by simpa using h.pow 2
 have L:=(h'.const_sub 1).div (h'.const_add 1) (by norm_num)
 simp only [sub_zero,add_zero,div_one] at L
 exact L.congr (fun t=>(exp_read t).symm)
lemma wbot:Tendsto w atBot (𝓝 (-1)):=by
 have h:=(wtop.comp (tendsto_neg_atBot_atTop (G:=ℝ))).neg
 exact h.congr (fun x=>show -(w (-x))=w x by simp [w,neg_div])
lemma kzero {l:Filter ℝ}{m:ℝ}(h:Tendsto w l (𝓝 m))(hm:m^2=1):Tendsto k l (𝓝 0):=by
 have v:=(h.pow 2).const_sub 1
 rw [hm,sub_self] at v;apply v.congr;intro x;linarith [sumsq x]
lemma dzero{l:Filter ℝ}{m:ℝ}(h:Tendsto w l (𝓝 m))(hm:m^2=1):Tendsto d l (𝓝 0):=by
 have v:=(h.const_mul (-2)).mul (kzero h hm);rw [mul_zero] at v;exact v
lemma integrable_k:Integrable k:=by
 apply integrable_inv_one_add_sq.mono' (continuous_iff_continuousAt.mpr (fun t=>(dk t).continuousAt)).aestronglyMeasurable
 filter_upwards with t
 rw [Real.norm_of_nonneg (pos t).le,k,one_div];apply inv_anti₀ (by positivity)
 have z:=cosh_sq_sub_sinh_sq t
 by_cases h:0≤t
 · have p:=self_le_sinh_iff.mpr h;nlinarith [mul_nonneg (sub_nonneg.mpr p) (show 0≤sinh t+t by linarith)]
 · have n:=sinh_le_self_iff.mpr (le_of_not_ge h)
   nlinarith [mul_nonneg (sub_nonneg.mpr n) (show 0≤ -t-sinh t by linarith)]
lemma integrable_dd:Integrable dd:=by
 have W:Continuous w:=continuous_iff_continuousAt.mpr fun t=>(dw t).continuousAt
 have K:Continuous k:=continuous_iff_continuousAt.mpr fun t=>(dk t).continuousAt
 have cont:Continuous dd:=((continuous_const.mul (W.pow 2)).mul K).sub (continuous_const.mul (K.pow 2))
 apply (integrable_k.const_mul 6).mono' cont.aestronglyMeasurable
 filter_upwards with t
 rw [Real.norm_eq_abs,abs_le];have p:0≤k t:=(pos t).le
 have q:=sumsq t;have q':k t≤1:=by nlinarith only [q,sq_nonneg (w t)]
 have b:0≤1-k t:=by linarith
 unfold dd;constructor <;> nlinarith [mul_nonneg b p,mul_nonneg (sq_nonneg (w t)) p,congrArg (fun u=>u*k t) q]
theorem integrated:(∫t,k t)=2 ∧ (∫t,dd t)=0:=by
 constructor
 · rw [integral_of_hasDerivAt_of_tendsto dw integrable_k wbot wtop];norm_num
 · rw [integral_of_hasDerivAt_of_tendsto ddk integrable_dd (dzero wbot (by norm_num)) (dzero wtop (by norm_num)),sub_self]
end AdS5CFT4.Protected.GiantHHL.Time
#print axioms AdS5CFT4.Protected.GiantHHL.Time.integrated
