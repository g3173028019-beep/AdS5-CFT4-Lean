import AdS5CFT4.Localization.CurvatureContourRaw
import AdS5CFT4.Localization.CurvatureContourResidue
import AdS5CFT4.Localization.CurvatureContourSourceBinding
/-! Pull back both cut contours to z=e^(2πit). The actual Jacobian
du/(2πi)=g(z−z⁻¹)dt cancels the only simple z²−1 factors
pointwise away from their two endpoints. The regular normalized
two-circle density is explicitly bound to the source integrand. -/
noncomputable section
open Complex Real Set Filter MeasureTheory
namespace AdS5CFT4.Localization.CurvatureContour
open AdS5CFT4.Localization.CuspLaurent

def uX(g t:ℝ):ℂ:=(g:ℂ)*w t
lemma w_eq_wave(t:ℝ):w t=wave t:=rfl
lemma w_real(t:ℝ):w t=(2*Real.cos (2*Real.pi*t):ℝ):=by
  unfold w z zinv char
  push_cast
  rw [show (1:ℂ)*(2*(Real.pi:ℂ)*I)*(t:ℂ)=((2*Real.pi*t:ℝ):ℂ)*I by push_cast;ring,
    show (-1:ℂ)*(2*(Real.pi:ℂ)*I)*(t:ℂ)=(-((2*Real.pi*t:ℝ):ℂ))*I by push_cast;ring,
    Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
  have H:Complex.cos ((2*Real.pi*t:ℝ):ℂ)=(Real.cos (2*Real.pi*t):ℂ):=(Complex.ofReal_cos _).symm
  simp_rw [H]
  push_cast
  ring

lemma char_actual_jet(n:ℤ)(t:ℝ):
    HasDerivAt (char n) (((n:ℂ)*(2*Real.pi*I))*char n t) t:=by
  let k:ℂ:=(n:ℂ)*(2*Real.pi*I)
  have H:HasDerivAt (fun z:ℂ=>k*z) k (t:ℂ):=by
    convert ((hasDerivAt_id' (t:ℂ)).const_mul k) using 1 <;>simp
  have J:=((Complex.hasDerivAt_exp (k*(t:ℂ))).comp (t:ℂ) H).comp_ofReal
  apply J.congr_deriv
  unfold char
  change Complex.exp (k*(t:ℂ))*k=k*Complex.exp (k*(t:ℂ))
  ring

theorem actual_cut_jacobian(g t:ℝ):
    HasDerivAt (uX g) ((2*Real.pi*I)*(g:ℂ)*jac t) t:=by
  have H:=((char_actual_jet 1 t).add (char_actual_jet (-1) t)).const_mul (g:ℂ)
  unfold uX w jac z zinv
  apply H.congr_deriv
  push_cast
  ring

lemma cancel_pole(t:ℝ)(H:z t^2-1≠0):jac t/(z t^2-1)=zinv t:=by
  field_simp [H]
  unfold jac
  have E:=zprod t
  linear_combination -(z t)*E

def literalSource(g t s:ℝ):ℂ:=
  rawF g (z t) (z s) (uX g t) (uX g s) (sourceI 1 g) (sourceI 2 g)
      (Complex.sinh (2*Real.pi*uX g t)) (Complex.sinh (2*Real.pi*uX g s))
      (sourceS0 g t) (sourceS0 g s) (sourceS1 g t) (sourceS1 g s)

def normDensity(g:ℝ)(p:ℝ×ℝ):ℂ:=
  jac p.1*jac p.2*normRegular g (z p.1) (z p.2) (w p.1) (w p.2) (b1 g)
    (hN g p.1) (hN g p.2) (s0N (g,p.1)) (s0N (g,p.2)) (s1N (g,p.1)) (s1N (g,p.2))
  +zinv p.1*jac p.2*normPoleX g (z p.1) (z p.2) (w p.1) (w p.2) (b1 g) (b2 g)
    (hN g p.2) (s0N (g,p.1)) (s0N (g,p.2)) (s1N (g,p.1)) (s1N (g,p.2))
  +jac p.1*zinv p.2*normPoleY g (z p.1) (z p.2) (w p.1) (w p.2) (b1 g) (b2 g)
    (hN g p.2) (s0N (g,p.2)) (s1N (g,p.2))

theorem actual_normalized_density(g t s:ℝ)(G:g≠0)
    (X:z t^2-1≠0)(Y:z s^2-1≠0):
    jac t*jac s*literalSource g t s=(g:ℂ)^2*normDensity g (t,s):=by
  have C: (g:ℂ)≠0:=Complex.ofReal_ne_zero.mpr G
  have B:=b1_ne g
  unfold literalSource uX
  rw [source_i1,source_i2,source_s0,source_s0,source_s1,source_s1]
  have Ht:Complex.sinh (2*Real.pi*((g:ℂ)*w t))=(g:ℂ)*hN g t:=by
    rw [show 2*(Real.pi:ℂ)*((g:ℂ)*w t)=2*Real.pi*(g:ℂ)*wave t by rw [w_eq_wave];ring,hN_bind]
  have Hs:Complex.sinh (2*Real.pi*((g:ℂ)*w s))=(g:ℂ)*hN g s:=by
    rw [show 2*(Real.pi:ℂ)*((g:ℂ)*w s)=2*Real.pi*(g:ℂ)*wave s by rw [w_eq_wave];ring,hN_bind]
  rw [Ht,Hs]
  unfold rawF
  rw [actual_regular_scale _ _ _ _ _ _ _ _ _ _ _ _ C B,
      actual_poleX_scale _ _ _ _ _ _ _ _ _ _ _ _ C B,
      actual_poleY_scale _ _ _ _ _ _ _ _ _ _ C B]
  unfold normDensity
  simp only [Prod.fst,Prod.snd]
  have Jx:=cancel_pole t X
  have Jy:=cancel_pole s Y
  rw [←Jx,←Jy]
  ring

theorem actual_norm_zero(p:ℝ×ℝ):normDensity 0 p=weakDensity p:=by
  rcases p with ⟨t,s⟩
  unfold normDensity normRegular normPoleX normPoleY
  simp only [Prod.fst,Prod.snd,Complex.ofReal_zero,zero_pow (by norm_num:2≠0),zero_pow (by norm_num:4≠0),zero_mul,mul_zero,
    zero_add,add_zero,sub_zero,neg_zero,b1_zero,b2_zero,hN_zero,s1_zero, w_eq_wave]
  simp_rw [←w_eq_wave]
  have Hz:char (-2) t=zinv t^2:=by unfold zinv;rw [char_pow_nat];norm_num
  have Hs:char (-2) s=zinv s^2:=by unfold zinv;rw [char_pow_nat];norm_num
  rw [Hz,Hs]
  unfold weakDensity
  norm_num [Fin.sum_univ_succ,weakCoeff,weakLeft,weakRight,leftA,leftB,leftC,leftD,right0,right1,right2,right3,right4]
  rw [zinv_inv t,zinv_inv s]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,z_ne t,z_ne s]
  ring

#print axioms actual_cut_jacobian
#print axioms actual_normalized_density
#print axioms actual_norm_zero
end AdS5CFT4.Localization.CurvatureContour
