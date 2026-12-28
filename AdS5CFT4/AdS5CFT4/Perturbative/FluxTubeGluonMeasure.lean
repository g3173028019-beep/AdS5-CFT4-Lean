import AdS5CFT4.Perturbative.FluxTubeScalarFourier
import AdS5CFT4.Perturbative.XXXHalfFilledCauchy

/-! BSV arXiv:1306.2058 Eqs.(113),(117)–(120). Selected actual
gluonic leading measure after stripping g²; the extra rational
factor is physical input. Its true Fourier convolution and
elementary coordinate-space integrals give the one-loop leading
collinear MHV hexagon, independently of the scalar NMHV logarithm. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FluxTube
open Real MeasureTheory Set Filter
open AdS4CFT3.MellinContactDoubleFourier
open scoped FourierTransform

def gluonWeight(u:ℝ):ℂ:= -4*bornWeight u/(1+4*(u:ℂ)^2)
def gluon(σ:ℝ):ℂ:=∫u:ℝ,gluonWeight u*wave (2*u) σ
def dec(t:ℝ):ℂ:=(exp (-|t|):ℂ)
def convolve(σ:ℝ):ℂ:=∫t:ℝ,dec t*born (σ+t)

theorem actual_gluon_normalization(u:ℝ):
    gluonWeight u=((-1/((2*cosh (π*u))*(u^2+1/4)):ℝ):ℂ):=by
  have E:gluonWeight u=(((-4*(1/(2*cosh (π*u)))/(1+4*u^2)):ℝ):ℂ):=by
    unfold gluonWeight bornWeight;push_cast;ring
  rw [E];congr 1
  field_simp [show 1+4*u^2≠0 by positivity,(cosh_pos _).ne',
    show u^2+1/4≠0 by positivity]
  <;>ring

theorem decay_measure(u:ℝ):
    (∫t:ℝ,dec t*wave (2*u) t)=2/(1+4*(u:ℂ)^2):=by
  have A:0<(1/(2*π):ℝ):=by positivity
  have E:=XXX.HalfFilled.decay_fourier A (-u/π)
  rw [formula] at E
  have F(t:ℝ):phase t (-u/π)=wave (2*u) t:=by
    unfold phase wave;congr 1;push_cast;field_simp [pi_ne_zero] <;>ring
  have G(t:ℝ):XXX.HalfFilled.decay (1/(2*π)) t=dec t:=by
    unfold XXX.HalfFilled.decay dec;congr 2;field_simp [pi_ne_zero] <;>ring
  simp_rw [F,G,mul_comm (wave (2*u) _)] at E
  rw [E];unfold XXX.HalfFilled.cauchy
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr pi_ne_zero,
    show (1+4*(u:ℂ)^2)≠0 by exact_mod_cast (show 1+4*u^2≠0 by positivity)]
  <;>ring

theorem decay_L1:Integrable dec:=by
  have E:XXX.HalfFilled.decay (1/(2*π))=dec:=by
    funext t;unfold XXX.HalfFilled.decay dec
    congr 2;field_simp [pi_ne_zero] <;>ring
  rw [←E]
  exact XXX.HalfFilled.decay_L1 (by positivity)

theorem actual_convolution_L1(σ:ℝ):
    Integrable (fun x:ℝ×ℝ=>dec x.1*bornWeight x.2*wave (2*x.2) (σ+x.1)) (volume.prod volume):=by
  have M:Measurable (fun x:ℝ×ℝ=>dec x.1*bornWeight x.2*wave (2*x.2) (σ+x.1)):=by
    unfold dec bornWeight wave;fun_prop
  apply (decay_L1.norm.mul_prod bornWeight_L1.norm).mono' M.aestronglyMeasurable
  filter_upwards with x
  rw [norm_mul,norm_mul,wave_norm,mul_one]

theorem actual_gluon_convolution(σ:ℝ):gluon σ= -2*convolve σ:=by
  unfold convolve born
  have D:(fun t:ℝ=>dec t*(∫u:ℝ,bornWeight u*wave (2*u) (σ+t)))=
      fun t=>∫u:ℝ,dec t*bornWeight u*wave (2*u) (σ+t):=by
    funext t;rw [←integral_const_mul]
    apply integral_congr_ae;filter_upwards with u;ring
  rw [D,integral_integral_swap (actual_convolution_L1 σ),←integral_const_mul]
  unfold gluon
  apply integral_congr_ae;filter_upwards with u
  simp_rw [wave_add]
  have E:(fun t:ℝ=>dec t*bornWeight u*(wave (2*u) σ*wave (2*u) t))=
      fun t=>bornWeight u*wave (2*u) σ*(dec t*wave (2*u) t):=by funext t;ring
  rw [E,integral_const_mul,decay_measure]
  unfold gluonWeight;ring

def halfConvolution(σ:ℝ):ℝ:=∫t in Ioi (0:ℝ),exp (-t)*profile (σ+t)

theorem actual_half_convolution(σ:ℝ):
    halfConvolution σ=(exp σ/2)*log (1+exp (-2*σ)):=by
  unfold halfConvolution
  have E (t:ℝ):exp (-t)*profile (σ+t)=(exp σ/2)*logistic (exp (2*σ)) t:=by
    rw [profile_exp,exp_add,show 2*(σ+t)=2*σ+2*t by ring,exp_add]
    unfold logistic
    rw [←mul_div_assoc,show exp (-t)*(exp σ*exp t)=exp σ by rw [←mul_assoc,mul_comm (exp (-t)) (exp σ),mul_assoc,←exp_add];simp]
    ring
  simp_rw [E,integral_const_mul,logistic_integral (exp_pos (2*σ))]
  rw [one_div,←exp_neg];ring_nf

theorem actual_whole_convolution(σ:ℝ):
    convolve σ=((halfConvolution σ+halfConvolution (-σ)):ℝ):=by
  unfold convolve
  simp_rw [actual_tree_measure]
  have E:(fun t:ℝ=>dec t*(profile (σ+t):ℂ))=(fun t:ℝ=>((exp (-|t|)*profile (σ+t):ℝ):ℂ)):=by
    funext t;unfold dec;push_cast;rfl
  rw [E,integral_complex_ofReal]
  congr 1
  let f:ℝ→ℝ:=fun t=>exp (-|t|)*profile (σ+t)
  have F:Integrable f:=by
    have D:Integrable (fun t:ℝ=>exp (-|t|)):=by
      apply decay_L1.norm.congr
      filter_upwards with t
      unfold dec;rw [Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
    have M:Measurable f:=by unfold f profile;fun_prop
    apply (D.const_mul (1/2:ℝ)).mono' M.aestronglyMeasurable
    filter_upwards with t
    unfold f
    rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (profile_positive _).le)]
    have P:profile (σ+t)≤1/2:=by
      unfold profile
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      linarith [one_le_cosh (σ+t)]
    calc
      _≤exp (-|t|)*(1/2):=mul_le_mul_of_nonneg_left P (exp_pos _).le
      _=_:=by ring
  change (∫t:ℝ,f t)=_
  rw [←integral_add_compl measurableSet_Ioi F,compl_Ioi]
  have H:(∫t in Iic (0:ℝ),f t)=halfConvolution (-σ):=by
    have K := (integral_comp_neg_Ioi 0 f).symm
    rw [neg_zero] at K
    rw [K]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t T
    change exp (-|-t|)*profile (σ+ -t)=exp (-t)*profile (-σ+t)
    rw [abs_neg,abs_of_pos T,show σ+ -t=-(-σ+t) by ring,profile_even]
  rw [H];unfold halfConvolution
  apply congrArg (fun z:ℝ=>z+∫t in Ioi 0,exp (-t)*profile (-σ+t))
  apply setIntegral_congr_fun measurableSet_Ioi;intro t T;unfold f;rw [abs_of_pos T]

theorem actual_MHV1(σ:ℝ):
    gluon σ=((exp σ-exp (-σ))*σ-(exp σ+exp (-σ))*log (exp σ+exp (-σ)):ℝ):=by
  rw [actual_gluon_convolution,actual_whole_convolution,actual_half_convolution,actual_half_convolution]
  have E (s:ℝ):log (1+exp (-2*s))=log (exp s+exp (-s))-s:=by
    rw [show log (exp s+exp (-s))-s=log ((exp s+exp (-s))/exp s) by rw [log_div (by positivity) (exp_pos _).ne',log_exp]]
    congr 1
    rw [add_div,div_self (exp_pos _).ne',←exp_sub];congr 2;ring
  rw [E,E,neg_neg,add_comm (exp (-σ)) (exp σ)]
  push_cast;ring

#print axioms actual_MHV1
end AdS5CFT4.Perturbative.FluxTube
