import AdS5CFT4.SUSY.DetectorMellinKernel

/-! # The remaining vertical detector integral, in physical angle
The modulus of the Fourier phase has been kept throughout. Shifting
both positive beta exponents by one evaluates the strong result without
closing any contour or borrowing a weak-coupling expression. -/
open Real Set Filter MeasureTheory FourierTransform
open scoped Topology FourierTransform
noncomputable section
namespace AdS5CFT4.SUSY.Detector
open BetaContour AdS4CFT3.MellinContactDoubleFourier

def slope (v t:ℝ):=beta t*T t v
def resp (v t:ℝ):=slope v t/k t
def weakF (v:ℝ):=∫t:ℝ,resp v t
def strongF (v:ℝ):=∫t:ℝ,k t*(1-k t)*beta t*T t v

theorem beta_pair (t:ℝ):beta t=pair (1/2) (1/2) t:=by
  unfold beta k pair
  rw [show 1-(1/2-freq t)=(1/2:ℂ)+freq t by ring];push_cast;ring
theorem shifted (t:ℝ):k t*(1-k t)*beta t=pair (3/2) (3/2) t:=by
  unfold pair beta;push_cast
  have V:1-k t≠0:=by intro E;have R:=congrArg Complex.re E;simp [k_re] at R;norm_num at R
  rw [show (3/2:ℂ)+freq t=(1-k t)+1 by unfold k;ring,
    show (3/2:ℂ)-freq t=k t+1 by unfold k;ring,
    Complex.Gamma_add_one _ V,Complex.Gamma_add_one _ (k_ne t)];ring

theorem phase_T (t v:ℝ):T t v=(exp (v/2):ℂ)*phase t (-v):=by
  unfold T phase k freq;rw [Complex.ofReal_exp,←Complex.exp_add];congr 1;push_cast;ring
theorem Tnorm (t v:ℝ):‖T t v‖=exp (v/2):=by
  rw [phase_T,norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]

theorem pair_integrable {a b:ℝ}(p:0<a)(q:0<b):Integrable (pair a b):=by
  have A:pair a b=fun t↦(Gamma (a+b):ℂ)*𝓕 (profile a b) t:=funext (pair_ft p q)
  rw [A];exact (int_transform p q).const_mul _
theorem beta_int:Integrable beta:=by rw [funext beta_pair];exact pair_integrable (by norm_num) (by norm_num)
theorem beta_cont:Continuous beta:=by
  rw [funext beta_pair,show pair (1/2) (1/2)=fun t↦(Gamma (1/2+1/2):ℂ)*𝓕 (profile (1/2) (1/2)) t from funext (pair_ft (by norm_num) (by norm_num))]
  exact continuous_const.mul (ft_cont (by norm_num) (by norm_num))

theorem inverse_pair {a b:ℝ}(p:0<a)(q:0<b)(v:ℝ):
    (∫t:ℝ,pair a b t*T t v)=(exp (v/2):ℂ)*(Gamma (a+b):ℂ)*profile a b v:=by
  have H:=congrFun ((cp a b).fourierInv_fourier_eq (ip p q) (int_transform p q)) v
  rw [Real.fourierInv_eq_fourier_neg,formula] at H
  rw [←H,←integral_const_mul];apply integral_congr_ae (.of_forall ?_);intro t
  rw [pair_ft p q,phase_T];ring

theorem first_beta (v:ℝ):(∫t:ℝ,slope v t)=(sigmoid v:ℂ):=by
  unfold slope;simp_rw [beta_pair];rw [inverse_pair (by norm_num) (by norm_num)]
  norm_num [profile,L];rw [←Complex.exp_add]
  have G:((v/2:ℝ):ℂ)+((X v:ℂ)*(1/2)+(Y v:ℂ)*(1/2))=(X v:ℂ):=by
    have E:=congrArg Complex.ofReal (logit v);push_cast at E ⊢;linear_combination -E/2
  push_cast at G;rw [G,←Complex.ofReal_exp];simp [X,exp_log (sigmoid_pos _)]

theorem second_beta (v:ℝ):strongF v=(2*sigmoid v^2*(1-sigmoid v):ℝ):=by
  unfold strongF;simp_rw [shifted];rw [inverse_pair (by norm_num) (by norm_num)]
  have G:Gamma ((3:ℝ)/2+3/2)=2:=by
    rw [show (3:ℝ)/2+3/2=2+1 by norm_num,Real.Gamma_add_one (by norm_num : (2:ℝ)≠0)];norm_num
  rw [G];unfold profile L
  have Q:((v/2:ℝ):ℂ)+((X v:ℂ)*(3/2)+(Y v:ℂ)*(3/2))=(X v:ℂ)+(X v:ℂ)+(Y v:ℂ):=by
    have E:=congrArg Complex.ofReal (logit v);push_cast at E ⊢;linear_combination -E/2
  push_cast at Q ⊢;rw [show Complex.exp (↑v/2)*2*Complex.exp ((X v:ℂ)*(3/2)+(Y v:ℂ)*(3/2))=
    2*(Complex.exp (↑v/2)*Complex.exp ((X v:ℂ)*(3/2)+(Y v:ℂ)*(3/2))) by ring,
    ←Complex.exp_add,Q,Complex.exp_add,Complex.exp_add,←Complex.ofReal_exp,←Complex.ofReal_exp]
  simp [X,Y,exp_log (sigmoid_pos _),exp_log (sub_pos.mpr (sigmoid_lt_one _))];ring

theorem weak_from (v:ℝ):det weak v=weakF v:=by
  unfold det weakF resp slope;apply integral_congr_ae (.of_forall ?_);intro t;exact (fibers t v).1
theorem strong_from (v:ℝ):det sg v=(2*sigmoid v^2*(1-sigmoid v):ℝ):=by
  rw [←second_beta];unfold det strongF;apply integral_congr_ae (.of_forall ?_);intro t;exact (fibers t v).2

#print axioms first_beta
#print axioms strong_from
end AdS5CFT4.SUSY.Detector
