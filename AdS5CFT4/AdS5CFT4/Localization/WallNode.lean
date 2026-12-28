import AdS5CFT4.Localization.WallLogistic
import AdS4CFT3.M2FIRankTwoSechModes
/-! # A nondegenerate FI frequency at one physical U(1) node
The Fourier integration by parts acts on a difference of logistic
functions, not a nonintegrable single sigmoid. The result is
denominator-cleared in both masses; mass collisions are not removed. -/
open Real MeasureTheory
noncomputable section
namespace AdS5CFT4.Localization.WallNode
open AdS4CFT3.QuantumGas AdS4CFT3.Oscillatory AdS4CFT3.M2FIRankTwo WallLogistic
def H (a b x:ℝ):=boltz (x-a)*boltz (x-b)
def D (a b x:ℝ):=sigmoid (x-a)-sigmoid (x-b)
def node(a b p:ℝ):ℂ:=∫x:ℝ,char p x*(H a b x:ℂ)
theorem bb (x:ℝ):boltz x=exp (-x/2)*sigmoid x:=by
  unfold boltz;rw [sigmoid_def];rw [cosh_eq]
  have E:exp (-(x/2))*(exp (x/2)+exp (-(x/2)))=1+exp (-x):=by
    rw [mul_add,←exp_add,←exp_add,show -(x/2)+x/2=0 by ring,exp_zero,show -(x/2)+ -(x/2)= -x by ring]
  rw [show -x/2= -(x/2) by ring]
  field_simp [exp_ne_zero];linear_combination -E
theorem diff (a b x:ℝ):D a b x= -2*sinh ((a-b)/2)*H a b x:=by
  unfold D H;simp_rw [bb,sigmoid_def,sinh_eq]
  have E:exp (-((x-a)/2))*exp (-((x-b)/2))*exp ((a-b)/2)=exp (-(x-a)):=by
    rw [←exp_add,←exp_add];congr 1;ring
  have F:exp (-((x-a)/2))*exp (-((x-b)/2))*exp (-((a-b)/2))=exp (-(x-b)):=by
    rw [←exp_add,←exp_add];congr 1;ring
  field_simp [exp_ne_zero]
  linear_combination E-F
theorem boll (x:ℝ):0≤boltz x ∧ boltz x≤1:=by
  unfold boltz;constructor
  · positivity
  · exact inv_le_one_of_one_le₀ (by linarith [one_le_cosh (x/2)])
theorem bcont:Continuous boltz:=by unfold boltz;fun_prop (disch:=intro;positivity)
theorem H_L1 (a b:ℝ):Integrable (H a b):=by
  have X:Integrable (fun x:ℝ ↦boltz (x-a)):=by
    simpa [Function.comp_def,sub_eq_add_neg] using
      ((measurePreserving_add_right (volume:Measure ℝ) (-a)).integrable_comp bcont.aestronglyMeasurable).mpr boltz_integrable
  apply X.mono'
  · exact ((bcont.comp (continuous_id.sub continuous_const)).mul (bcont.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
  · apply ae_of_all;intro x
    change ‖boltz (x-a)*boltz (x-b)‖≤boltz (x-a)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (boll _).1 (boll _).1)]
    exact mul_le_of_le_one_right (boll _).1 (boll _).2
theorem D_L1 (a b:ℝ):Integrable (D a b):=by change Integrable (fun x ↦D a b x);simp_rw [diff];exact (H_L1 a b).const_mul _
theorem Lshift (a:ℝ):Integrable (fun x:ℝ ↦L (x-a)):=by
  have C:Continuous L:=by unfold L;fun_prop
  simpa [Function.comp_def,sub_eq_add_neg] using
    ((measurePreserving_add_right (volume:Measure ℝ) (-a)).integrable_comp C.aestronglyMeasurable).mpr WallLogistic.L1
theorem deriv (a b x:ℝ):HasDerivAt (D a b) (L (x-a)-L (x-b)) x:=by
  unfold D L
  simpa only [Function.comp_apply,id_eq,one_mul,mul_one,Pi.sub_apply] using! ((hasDerivAt_sigmoid (x-a)).comp x ((hasDerivAt_id x).sub_const a)).sub
    ((hasDerivAt_sigmoid (x-b)).comp x ((hasDerivAt_id x).sub_const b)) 
theorem shift (a p:ℝ):
    (∫x:ℝ,char p x*(L (x-a):ℂ))=char p a*(∫x:ℝ,(L x:ℂ)*char p x):=by
  have E(x:ℝ):char p (x+a)*(L (x+a-a):ℂ)=char p a*((L x:ℂ)*char p x):=by
    rw [add_sub_cancel_right];have X:char p (x+a)=char p a*char p x:=by unfold char;rw [←Complex.exp_add];congr 1;push_cast;ring
    rw [X];ring
  rw [←integral_add_right_eq_self (fun x:ℝ ↦char p x*(L (x-a):ℂ)) a]
  simp_rw [E,integral_const_mul]
theorem formula {a b p:ℝ}(P:p≠0):
    (2*Complex.I*((sinh ((a-b)/2):ℝ):ℂ)*(sinh (π*p):ℂ))*node a b p=
      (π:ℂ)*(char p a-char p b):=by
  have A:=fourier_deriv (deriv a b) (D_L1 a b) ((Lshift a).sub (Lshift b)) p
  unfold AdS4CFT3.M2FIRankTwo.fourier at A
  have L(x:ℝ):char p x*((L (x-a)-L (x-b):ℝ):ℂ)=
      char p x*(L (x-a):ℂ)-char p x*(L (x-b):ℂ):=by push_cast;ring
  simp_rw [L] at A
  rw [integral_sub (integrable_phased (Lshift a) p) (integrable_phased (Lshift b) p),shift,shift,transform P] at A
  have J(x:ℝ):char p x*(D a b x:ℂ)=(-2*(sinh ((a-b)/2):ℂ))*(char p x*(H a b x:ℂ)):=by rw [diff];push_cast;ring
  simp_rw [J,integral_const_mul] at A
  change _= -((p:ℂ)*Complex.I)*((-2*(sinh ((a-b)/2):ℂ))*node a b p) at A
  push_cast at A
  have S:(sinh (π*p):ℂ)≠0:=by exact_mod_cast mt sinh_eq_zero.mp (mul_ne_zero pi_ne_zero P)
  have S':Complex.sinh ((π:ℂ)*(p:ℂ))≠0:=by simpa using S
  field_simp [S',show (p:ℂ)≠0 by exact_mod_cast P] at A
  push_cast
  linear_combination -A
#print axioms formula
end AdS5CFT4.Localization.WallNode
