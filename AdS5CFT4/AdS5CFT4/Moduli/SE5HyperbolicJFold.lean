import AdS5CFT4.Moduli.SE5DynamicDiagonalEinstein
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
noncomputable section
namespace AdS5CFT4.Moduli.SE5HyperbolicJFold
open Real Complex Matrix
open AdS5CFT4.Moduli.SE5ChiralScalarClosure (s z eR)
open AdS5CFT4.Moduli.SE5DynamicDiagonalEinstein (radial retainedRicci)
open AdS5CFT4.Moduli.SE5DynamicTenThreeFormEuler (actual_radial_potential)
open AdS5CFT4.Moduli.SE5DynamicChiralEuler (PhiRow scaledAxionRow thetaRow)
/-- Bobev et al 1907.11132v1 Eqs16,19,21,26–31. Known N=1 supersymmetry,
 SL2R covariance and quantum SL2Z gluing including C4 are literature inputs.
 Standard product Ricci and EH circle integral, AdS/CFT normalization. -/
def r0:ℝ:=Real.sqrt (1/24)
def c0:ℝ:= -6/Real.sqrt 5
lemma actual_star_values:r0^2=1/24 ∧ s r0=5/6 ∧ z r0=3/4 ∧ c0^2=36/5:=by
 have H:r0^2=1/24:=by unfold r0;rw [Real.sq_sqrt (by norm_num:0≤(1/24:ℝ))]
 refine ⟨H,?_,?_,?_⟩
 · unfold s;rw [H];norm_num
 · unfold z;rw [H];norm_num
 · unfold c0;rw [div_pow,Real.sq_sqrt (by norm_num:0≤(5:ℝ))];norm_num
lemma actual_seed_phi(ϕ0 x:ℝ):HasDerivAt (fun v=> -2*(ϕ0+3/Real.sqrt 5*v)) c0 x:=by
 apply ((((hasDerivAt_id' x).const_mul (3/Real.sqrt 5)).const_add ϕ0).const_mul (-2)).congr_deriv
 unfold c0;ring
theorem actual_product_EOM:radial r0 0 0 0 (c0^2)=0 ∧
 retainedRicci r0 1 0 0 0 0 0 0 c0 c0 0 0=0 ∧
 retainedRicci r0 1 0 0 0 0 0 0 0 0 0 0= -108/25 ∧
 PhiRow r0 0 0 0 0=0 ∧ scaledAxionRow r0 0 0 0 0 0=0 ∧ thetaRow 0=0:=by
 obtain ⟨hr,hs,hz,hc⟩:=actual_star_values
 have sp:0<s r0:=by rw [hs];norm_num
 refine ⟨?_,?_,?_,?_,?_,?_⟩
 · unfold radial eR;rw [actual_radial_potential r0 sp,hr,hs,hc];ring
 · unfold retainedRicci;rw [hs,hz,←pow_two c0,hc];ring
 · unfold retainedRicci;rw [hs,hz];ring
 · simp [PhiRow]
 · simp [scaledAxionRow]
 · simp [thetaRow]
def rad(L:ℝ):ℝ:=Real.sqrt 5*L/3
def ell4(L:ℝ):ℝ:=5*L/6
def w0:ℝ:=Real.sqrt (5/6)
lemma actual_metric(g:ℝ)(hg:0<g):
 rad (2/g)^2/w0=w0*2/(3*g^2)*4 ∧ ell4 (2/g)^2/w0=w0*2/(3*g^2)*5 ∧
 (2/g)^2*w0=w0*2/(3*g^2)*6 ∧ (2/g)^2/w0=w0*2/(3*g^2)*(36/5):=by
 have W:w0^2=5/6:=Real.sq_sqrt (by norm_num)
 have wp:0<w0:=by unfold w0;positivity
 have S:(Real.sqrt (5:ℝ))^2=5:=Real.sq_sqrt (by norm_num)
 have R:rad (2/g)^2=20/(9*g^2):=by unfold rad;field_simp [hg.ne'] <;>nlinarith [S]
 have E:ell4 (2/g)^2=25/(9*g^2):=by unfold ell4;field_simp [hg.ne'] <;>ring
 refine ⟨?_,?_,?_,?_⟩
 · rw [R];field_simp [hg.ne',wp.ne'] <;>nlinarith [W]
 · rw [E];field_simp [hg.ne',wp.ne'] <;>nlinarith [W]
 · field_simp [hg.ne'] <;>ring
 · field_simp [hg.ne',wp.ne'] <;>nlinarith [W]
def W(t:ℝ):ℂ:=Real.cosh t+Complex.I*Real.sinh t
lemma W_ne(t:ℝ):W t≠0:=by
 intro H;have R:=congrArg Complex.re H;simp [W,Complex.mul_re] at R;exact (Real.cosh_pos t).ne' R
def tau(T t:ℝ):ℂ:=W (t+T)/W t
lemma actual_tau_profile(T t:ℝ):tau T t=((Real.cosh (2*t+T):ℂ)+Complex.I*Real.sinh T)/(Real.cosh (2*t):ℂ):=by
 have A:Real.cosh (2*t)=Real.cosh t^2+Real.sinh t^2:=Real.cosh_two_mul t
 have B:Real.cosh (2*t+T)=Real.cosh (t+T)*Real.cosh t+Real.sinh (t+T)*Real.sinh t:=by rw [show 2*t+T=t+T+t by ring,Real.cosh_add]
 have C:Real.sinh T=Real.sinh (t+T)*Real.cosh t-Real.cosh (t+T)*Real.sinh t:=by rw [←Real.sinh_sub,show t+T-t=T by ring]
 unfold tau
 apply (div_eq_div_iff (W_ne t) (Complex.ofReal_ne_zero.mpr (Real.cosh_pos (2*t)).ne')).2
 rw [A,B,C]
 apply Complex.ext <;>simp only [W,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im] <;>ring
lemma actual_tau_upper(T t:ℝ)(hT:0<T):0<(tau T t).im:=by
 rw [actual_tau_profile,Complex.div_ofReal_im]
 simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,zero_mul,one_mul,zero_add,add_zero]
 exact div_pos (Real.sinh_pos_iff.mpr hT) (Real.cosh_pos (2*t))
def seedTau(t:ℝ):ℂ:=Complex.I*Real.exp (2*t)
def liftTau(T t:ℝ):ℂ:=((Real.cosh T+Real.sinh T:ℝ)*seedTau t+((Real.cosh T-Real.sinh T:ℝ):ℂ))/(1+seedTau t)
lemma actual_lift_tau(T t:ℝ):tau T t=liftTau T t:=by
 have D:1+seedTau t≠0:=by
  intro h;have H:=congrArg Complex.re h
  simp only [seedTau,Complex.add_re,Complex.one_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,Complex.zero_re] at H
  norm_num at H
 unfold tau liftTau
 apply (div_eq_div_iff (W_ne t) D).2
 unfold seedTau
 have E:Real.exp (2*t)=(Real.cosh t+Real.sinh t)^2:=by rw [Real.cosh_add_sinh,two_mul,Real.exp_add,pow_two]
 rw [E]
 apply Complex.ext <;>simp only [W,Real.cosh_add,Real.sinh_add,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im] <;>
 linear_combination (-Real.sinh T*(Real.cosh t+Real.sinh t))*(Real.cosh_sq_sub_sinh_sq t)
def P(T:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![(Real.cosh T+Real.sinh T)/Real.sqrt (2*Real.sinh T),(Real.cosh T-Real.sinh T)/Real.sqrt (2*Real.sinh T);1/Real.sqrt (2*Real.sinh T),1/Real.sqrt (2*Real.sinh T)]
lemma actual_lift_det(T:ℝ)(hT:0<T):(P T).det=1:=by
 have h:0<2*Real.sinh T:=by linarith [Real.sinh_pos_iff.mpr hT]
 have p:0<Real.sqrt (2*Real.sinh T):=Real.sqrt_pos.2 h
 rw [Matrix.det_fin_two]
 change ((Real.cosh T+Real.sinh T)/Real.sqrt (2*Real.sinh T))*(1/Real.sqrt (2*Real.sinh T))-((Real.cosh T-Real.sinh T)/Real.sqrt (2*Real.sinh T))*(1/Real.sqrt (2*Real.sinh T))=1
 calc _=2*Real.sinh T/(Real.sqrt (2*Real.sinh T))^2:=by field_simp [p.ne'] <;>ring
      _=1:=by rw [Real.sq_sqrt h.le];exact div_self h.ne'
lemma actual_W_recurrence(T t:ℝ):W (t+T+T)+W t=((2*Real.cosh T:ℝ):ℂ)*W (t+T):=by
 have H(x:ℝ):W (x+T)+W (x-T)=((2*Real.cosh T:ℝ):ℂ)*W x:=by
  apply Complex.ext <;>simp [W,Real.cosh_add,Real.cosh_sub,Real.sinh_add,Real.sinh_sub,Complex.mul_re,Complex.mul_im] <;>ring
 simpa only [show t+T-T=t by ring] using H (t+T)
lemma actual_monodromy(T t:ℝ):tau T (t+T)=((2*Real.cosh T:ℝ):ℂ)-1/tau T t:=by
 have D:1/tau T t=W t/W (t+T):=by unfold tau;field_simp [W_ne t,W_ne (t+T)] <;>ring
 rw [D];unfold tau
 apply (div_eq_iff (W_ne (t+T))).2
 calc _=((2*Real.cosh T:ℝ):ℂ)*W (t+T)-W t:=by linear_combination actual_W_recurrence T t
      _=(((2*Real.cosh T:ℝ):ℂ)-W t/W (t+T))*W (t+T):=by field_simp [W_ne (t+T)] <;>ring
def twoForm(g T t:ℝ):ℂ:= -Complex.I*((2/g^2*Real.sqrt (2/3*Real.sinh T):ℝ):ℂ)/W t
lemma actual_twoForm_monodromy(g T t:ℝ):twoForm g T (t+T)=twoForm g T t/tau T t:=by
 unfold twoForm tau;field_simp [W_ne t,W_ne (t+T)] <;>ring
lemma actual_real_form_doublet(n B C:ℝ)(v:ℂ)(hv:v≠0):
 ((n*C-B:ℝ):ℂ)-((n:ℂ)-1/v)*(C:ℂ)=((C:ℂ)-v*(B:ℂ))/v:=by push_cast;field_simp [hv];ring
def Jpaper(n:ℤ):Matrix (Fin 2) (Fin 2) ℤ:=!![n,1;-1,0]
def Hphys(n:ℤ):Matrix (Fin 2) (Fin 2) ℤ:=!![n,-1;1,0]
def period(n:ℤ):ℝ:=Real.arcosh ((n:ℝ)/2)
theorem actual_integer_period(n:ℤ)(hn:2<n):0<period n ∧ 2*Real.cosh (period n)=(n:ℝ) ∧ Hphys n=(Jpaper n).transpose ∧ (Hphys n).det=1:=by
 have h:(2:ℝ)<(n:ℝ):=by exact_mod_cast hn
 have h1:1<(n:ℝ)/2:=by linarith
 refine ⟨Real.arcosh_pos h1,?_,?_,?_⟩
 · unfold period;rw [Real.cosh_arcosh h1.le];ring
 · ext i j;fin_cases i <;>fin_cases j <;>rfl
 · norm_num [Hphys,Matrix.det_fin_two]
def G4(L G T:ℝ):ℝ:=G/(rad L*T)
def FS(L G T:ℝ):ℝ:=Real.pi*ell4 L^2/(2*G4 L G T)
def A4(L G:ℝ):ℝ:=Real.pi*L^3/(8*G)
theorem actual_free_energy(L G T:ℝ)(hL:0<L)(hG:0<G)(hT:0<T):FS L G T=25*Real.sqrt 5/27*T*A4 L G:=by
 unfold FS G4 A4 rad ell4
 have S:Real.sqrt (5:ℝ)≠0:=by positivity
 field_simp [hL.ne',hG.ne',hT.ne',S] <;>ring
lemma actual_paper_coefficient:Real.sqrt ((5:ℝ)^5/3^6)=25*Real.sqrt 5/27:=by
 rw [show (5:ℝ)^5/3^6=(25/27:ℝ)^2*5 by norm_num,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by norm_num:0≤(25/27:ℝ))];ring
#print axioms actual_product_EOM
#print axioms actual_seed_phi
#print axioms actual_metric
#print axioms actual_tau_profile
#print axioms actual_tau_upper
#print axioms actual_lift_tau
#print axioms actual_lift_det
#print axioms actual_monodromy
#print axioms actual_twoForm_monodromy
#print axioms actual_real_form_doublet
#print axioms actual_integer_period
#print axioms actual_free_energy
#print axioms actual_paper_coefficient
theorem actual_quantized_Jfold(g L G:ℝ)(hL:0<L)(hG:0<G)(n:ℤ)(hn:2<n)(t:ℝ):
 0<(tau (period n) t).im ∧ tau (period n) (t+period n)=(n:ℂ)-1/tau (period n) t ∧
 twoForm g (period n) (t+period n)=twoForm g (period n) t/tau (period n) t ∧
 FS L G (period n)=Real.sqrt ((5:ℝ)^5/3^6)*Real.arcosh ((n:ℝ)/2)*A4 L G:=by
 obtain ⟨hT,htr,_,_⟩:=actual_integer_period n hn
 have H:((2*Real.cosh (period n):ℝ):ℂ)=(n:ℂ):=by exact_mod_cast htr
 refine ⟨actual_tau_upper _ _ hT,by rw [actual_monodromy,H],actual_twoForm_monodromy _ _ _,?_⟩
 rw [actual_free_energy L G (period n) hL hG hT,actual_paper_coefficient];rfl
#print axioms actual_quantized_Jfold
end AdS5CFT4.Moduli.SE5HyperbolicJFold
