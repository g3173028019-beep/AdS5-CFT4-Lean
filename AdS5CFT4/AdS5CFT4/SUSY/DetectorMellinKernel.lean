import AdS5CFT4.SUSY.DetectorRelativeContour
import AdS5CFT4.SUSY.StrongIntegratedSeeds

/-! # The Lorentzian energy-detector kernel times the actual two Mellin amplitudes
Belitsky et al., arXiv:1311.6800 (9–11), weak Φ^(1); 1309.0769 (4.25),
planar strong supergravity. The Wightman detector transform itself is the
specified physical prescription. The convolution is evaluated rather than
identifying the Euclidean box with a measured celestial-angle correlator.
For Mellin variables j1=−a,j2=−b with Re a=Re b=1/4, v=log(z/(1-z)).
At tree level the six Γ factors and all three original 2222 poles are exhibited. -/
open Real MeasureTheory
noncomputable section
namespace AdS5CFT4.SUSY.Detector
open FlatLimit BetaContour

def a (x:ℝ):ℂ:=rate x/4
def b (t x:ℝ):ℂ:=rate (4*t-x)/4
def k (t:ℝ):ℂ:=1/2-freq t
def T (t v:ℝ):=Complex.exp (k t*v)
def beta (t:ℝ):=Complex.Gamma (k t)*Complex.Gamma (1-k t)

theorem a_re (x:ℝ):(a x).re=1/4:=by simp [a,rate,freq,Complex.div_ofNat_re]
theorem b_re (t x:ℝ):(b t x).re=1/4:=a_re _
theorem k_re (t:ℝ):(k t).re=1/2:=by simp [k,freq]
theorem a_ne (x:ℝ):a x≠0:=div_ne_zero (rate_nz _) (by norm_num)
theorem b_ne (t x:ℝ):b t x≠0:=a_ne _
theorem k_ne (t:ℝ):k t≠0:=by intro e;have H:=k_re t;rw [e] at H;norm_num at H
theorem added (t x:ℝ):a x+b t x=k t:=by unfold a b k rate freq;push_cast;ring
theorem tr (t:ℝ):total (4*t)=4*k t:=by unfold total k freq;push_cast;ring

def K (a b:ℂ)(v:ℝ):=2*Complex.Gamma (1+a+b)*Complex.exp ((a+b)*v)/
  (Complex.Gamma (-(a+b))*(Complex.Gamma (1+a)*Complex.Gamma (1+b))^2)
def weak (a b:ℂ):= -(1/4:ℂ)*(Complex.Gamma a*Complex.Gamma b*Complex.Gamma (1-a-b))^2
def sg (a b:ℂ):= -(Complex.Gamma (1+a)*Complex.Gamma (1+b)*Complex.Gamma (1-a-b))^2*(1-a-b)/(2*a*b)
def gamma6 (p q r:ℂ):=(Complex.Gamma (2-p)*Complex.Gamma (2-q)*Complex.Gamma (2-r))^2

theorem from_tree (t x:ℝ):sg (a x) (b t x)=4*
    StrongIntegrated.sg (1-a x) (1-b t x) (k t)*gamma6 (1-a x) (1-b t x) (k t):=by
  have H:1-k t≠0:=by apply sub_ne_zero.mpr;intro e;have R:=k_re t;rw [←e] at R;norm_num at R
  unfold sg StrongIntegrated.sg gamma6
  rw [show 1-a x-b t x=1-k t by rw [←added t x];ring,
    show 2-(1-a x)=1+a x by ring,show 2-(1-b t x)=1+b t x by ring,
    show 2-k t=(1-k t)+1 by ring,Complex.Gamma_add_one _ H]
  have U:2*(1-a x)-2= -2*a x:=by ring
  have V:2*(1-b t x)-2= -2*b t x:=by ring
  rw [U,V,show 2*k t-2= -2*(1-k t) by ring];field_simp [a_ne,b_ne,H] <;>ring

theorem products (t x v:ℝ):
    weak (a x) (b t x)*K (a x) (b t x) v=
      (k t^2/2*beta t*T t v)/(a x^2*b t x^2) ∧
    sg (a x) (b t x)*K (a x) (b t x) v=
      (k t^2*(1-k t)*beta t*T t v)/(a x*b t x):=by
  have aG:=Complex.Gamma_ne_zero_of_re_pos (show 0<(a x).re by rw [a_re];norm_num)
  have bG:=Complex.Gamma_ne_zero_of_re_pos (show 0<(b t x).re by rw [b_re];norm_num)
  have G:=Complex.Gamma_ne_zero_of_re_pos (show 0<(1-k t).re by simp [k_re];norm_num)
  have J:Complex.Gamma (1-k t)= -k t*Complex.Gamma (-k t):=by
    rw [show 1-k t= -k t+1 by ring,Complex.Gamma_add_one _ (neg_ne_zero.mpr (k_ne t))]
  have negG:Complex.Gamma (-k t)≠0:=by intro E;rw [E,mul_zero] at J;exact G J
  have P:Complex.Gamma (1+k t)=k t*Complex.Gamma (k t):=by rw [add_comm,Complex.Gamma_add_one _ (k_ne t)]
  have A:Complex.Gamma (1+a x)=a x*Complex.Gamma (a x):=by rw [add_comm,Complex.Gamma_add_one _ (a_ne _)]
  have B:Complex.Gamma (1+b t x)=b t x*Complex.Gamma (b t x):=by rw [add_comm,Complex.Gamma_add_one _ (b_ne t x)]
  unfold weak sg K beta T
  rw [show 1-a x-b t x=1-k t by rw [←added t x];ring,show 1+a x+b t x=1+k t by rw [←added t x];ring,
      added,P,A,B,J]
  constructor <;>field_simp [a_ne,b_ne,aG,bG,negG] <;>ring

def det (M:ℂ→ℂ→ℂ)(v:ℝ):=∫t:ℝ,(1/4:ℂ)*∫x:ℝ,M (a x) (b t x)*K (a x) (b t x) v

theorem fibers (t v:ℝ):
    (1/4:ℂ)*(∫x:ℝ,weak (a x) (b t x)*K (a x) (b t x) v)=beta t*T t v/k t ∧
    (1/4:ℂ)*(∫x:ℝ,sg (a x) (b t x)*K (a x) (b t x) v)=k t*(1-k t)*beta t*T t v:=by
  have W(x:ℝ):weak (a x) (b t x)*K (a x) (b t x) v=
      ((k t^2/2*beta t*T t v)*256)*fiber 2 (4*t) x:=by
    rw [(products t x v).1];unfold a b fiber line;ring
  have S(x:ℝ):sg (a x) (b t x)*K (a x) (b t x) v=
      ((k t^2*(1-k t)*beta t*T t v)*16)*fiber 1 (4*t) x:=by
    rw [(products t x v).2];unfold a b fiber line;ring
  simp_rw [W,S];rw [integral_const_mul,integral_const_mul,fiber_two,(fiber_one _).2,tr]
  constructor <;>field_simp [k_ne t] <;>ring

#print axioms from_tree
#print axioms fibers
end AdS5CFT4.SUSY.Detector
