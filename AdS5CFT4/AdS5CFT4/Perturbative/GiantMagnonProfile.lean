import AdS5CFT4.Perturbative.CircularStringEnergy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # The classical Hofman–Maldacena travelling string at finite momentum

Write c=cos(p/2), s=sin(p/2)>0, u=(σ−cτ)/s. The actual Cartesian embedding
in R×S² inside the D3 geometry is
Z=e^{iτ}(c+i s tanh u), X₃=s sech u. This file derives first and second
jets for every real linear observation, not only at the soliton centre. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantMagnon
open Real
set_option linter.unusedSimpArgs false

def h (u : ℝ) :=1/cosh u
def w (u : ℝ) :=tanh u
def A (a b t : ℝ) :=a*cos t+b*sin t
def B (a b t : ℝ) := -a*sin t+b*cos t
def x (a b d c s t u : ℝ) :=c*A a b t+s*(B a b t*w u+d*h u)
def v (a b d c s k m t u : ℝ) :=
  k*(c*B a b t-s*A a b t*w u)+s*m*(B a b t*h u^2-d*h u*w u)
def acc (a b d c s k m t u : ℝ) :=
  -k^2*(c*A a b t+s*B a b t*w u)-2*s*k*m*A a b t*h u^2+
   s*m^2*(-2*B a b t*h u^2*w u+d*h u*(1-2*h u^2))

theorem hw_unit (u : ℝ) : h u^2+w u^2=1:=by
  unfold h w;rw [tanh_eq_sinh_div_cosh];field_simp;linear_combination -(cosh_sq_sub_sinh_sq u)
theorem w_jet (u : ℝ) : HasDerivAt w (h u^2) u:=by
  have H:=(hasDerivAt_sinh u).div (hasDerivAt_cosh u) (cosh_pos _).ne'
  rw [show w=(fun t=>sinh t/cosh t) by funext t;exact tanh_eq_sinh_div_cosh t]
  apply H.congr_deriv;unfold h;field_simp;linear_combination cosh_sq_sub_sinh_sq u
theorem h_jet (u : ℝ) : HasDerivAt h (-h u*w u) u:=by
  have H:=(hasDerivAt_const u (1:ℝ)).div (hasDerivAt_cosh u) (cosh_pos _).ne'
  apply H.congr_deriv;unfold h w;rw [tanh_eq_sinh_div_cosh];field_simp <;>ring
theorem A_jet (a b t : ℝ) : HasDerivAt (A a b) (B a b t) t:=by
  apply (((hasDerivAt_cos t).const_mul a).add ((hasDerivAt_sin t).const_mul b)).congr_deriv
  unfold B;ring
theorem B_jet (a b t : ℝ) : HasDerivAt (B a b) (-A a b t) t:=by
  apply (((hasDerivAt_sin t).const_mul (-a)).add ((hasDerivAt_cos t).const_mul b)).congr_deriv
  unfold A;ring

theorem xjet {T U : ℝ→ℝ} {z k m : ℝ} (T0 : HasDerivAt T k z) (U0 : HasDerivAt U m z)
    (a b d c s : ℝ) : HasDerivAt (fun y=>x a b d c s (T y) (U y)) (v a b d c s k m (T z) (U z)) z:=by
  have p:=(A_jet a b _).comp z T0;have q:=(B_jet a b _).comp z T0
  have r:=(w_jet _).comp z U0;have e:=(h_jet _).comp z U0
  have J:=(p.const_mul c).add (((q.mul r).add (e.const_mul d)).const_mul s)
  apply J.congr_deriv;dsimp [Function.comp_def,v];ring

theorem vjet {T U : ℝ→ℝ} {z k m : ℝ} (T0 : HasDerivAt T k z) (U0 : HasDerivAt U m z)
    (a b d c s : ℝ) : HasDerivAt (fun y=>v a b d c s k m (T y) (U y)) (acc a b d c s k m (T z) (U z)) z:=by
  have p:=(A_jet a b _).comp z T0;have q:=(B_jet a b _).comp z T0
  have r:=(w_jet _).comp z U0;have e:=(h_jet _).comp z U0
  have J:=(((q.const_mul c).sub ((p.const_mul s).mul r)).const_mul k).add
    (((q.mul (e.pow 2)).sub ((e.const_mul d).mul r)).const_mul (s*m))
  apply J.congr_deriv;dsimp only [Function.comp_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.pow_apply]
  unfold acc;norm_num only [Nat.reduceSub,pow_one,Nat.cast_ofNat]
  linear_combination d*s*m^2*h (U z)*(hw_unit (U z))

def rapid (c s t σ : ℝ) :=(σ-c*t)/s
def mode (a b d c s t σ : ℝ) :=x a b d c s t (rapid c s t σ)
theorem tau_rapid (c s t σ : ℝ) : HasDerivAt (fun y=>rapid c s y σ) (-c/s) t:=by
  simpa [rapid] using (((hasDerivAt_id t).const_mul c).const_sub σ).div_const s
theorem sigma_rapid (c s t σ : ℝ) : HasDerivAt (rapid c s t) (1/s) σ:=((hasDerivAt_id σ).sub_const _).div_const _
theorem tau_jet (a b d c s t σ : ℝ) : HasDerivAt (fun z=>mode a b d c s z σ) (v a b d c s 1 (-c/s) t (rapid c s t σ)) t:=
  xjet (hasDerivAt_id t) (tau_rapid _ _ _ _) _ _ _ _ _
theorem sigma_jet (a b d c s t σ : ℝ) : HasDerivAt (fun z=>mode a b d c s t z) (v a b d c s 0 (1/s) t (rapid c s t σ)) σ:=
  xjet (hasDerivAt_const σ t) (sigma_rapid _ _ _ _) _ _ _ _ _

theorem sphere_wave {c s : ℝ} (S : 0<s) (C : c^2+s^2=1) (a b d t σ : ℝ) :
    deriv (deriv (fun z=>mode a b d c s z σ)) t-deriv (deriv (fun z=>mode a b d c s t z)) σ=
    -(1-2*h (rapid c s t σ)^2)*mode a b d c s t σ:=by
  have T : deriv (fun z=>mode a b d c s z σ)=fun z=>v a b d c s 1 (-c/s) z (rapid c s z σ):=funext fun _=>(tau_jet _ _ _ _ _ _ _).deriv
  have U : deriv (fun z=>mode a b d c s t z)=fun z=>v a b d c s 0 (1/s) t (rapid c s t z):=funext fun _=>(sigma_jet _ _ _ _ _ _ _).deriv
  have V:=(vjet (hasDerivAt_id t) (tau_rapid c s t σ) a b d c s).deriv
  have W:=(vjet (hasDerivAt_const σ t) (sigma_rapid c s t σ) a b d c s).deriv
  simp only [id_eq] at V
  rw [T,U,V,W]
  dsimp [acc,mode,x];field_simp [S.ne']
  ring_nf;rw [show c^2=1-s^2 by linarith];ring
end AdS5CFT4.Perturbative.GiantMagnon
#print axioms AdS5CFT4.Perturbative.GiantMagnon.sphere_wave
