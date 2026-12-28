import AdS5CFT4.Perturbative.MagnonStringExterior
/-! # Actual radial monotonicity on a vertical physical Zhukovsky string.
The exterior coordinate maps its norm circles to genuine confocal
ellipses. At fixed Re u the strict absolute Im order implies strict
order of exterior root modulus. This is the binding control of the
ordered asymptotic string wave, not an assumption about its roots. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonString
open Complex QSC.SmallSpin
set_option backward.isDefEq.respectTransparency false
def plusAxis(r:ℝ):ℝ:=r+2+1/r
def minusAxis(r:ℝ):ℝ:=r-2+1/r
theorem plus_axis(r:ℝ)(H:0<r):plusAxis r=(r+1)^2/r:=by unfold plusAxis;field_simp;ring
theorem minus_axis(r:ℝ)(H:0<r):minusAxis r=(r-1)^2/r:=by unfold minusAxis;field_simp;ring
theorem axis_pos(r:ℝ)(H:1<r):0<plusAxis r ∧ 0<minusAxis r:=by
  rw [plus_axis r (by linarith),minus_axis r (by linarith)]
  constructor <;> positivity
theorem axes_mono(r s:ℝ)(R:1<r)(S:r≤s):plusAxis r≤plusAxis s ∧ minusAxis r≤minusAxis s:=by
  have E:0≤(s-r)*(r*s-1):=by
    have A:0≤r*s-1:=by nlinarith [mul_nonneg (show 0≤r-1 by linarith) (show 0≤s-1 by linarith)]
    exact mul_nonneg (sub_nonneg.mpr S) A
  have T:0≤(s-r+1/s-1/r):=by
    rw [show s-r+1/s-1/r=(s-r)*(r*s-1)/(r*s) by field_simp [show r≠0 by linarith,show s≠0 by linarith];ring]
    exact div_nonneg E (mul_nonneg (by linarith) (by linarith))
  unfold plusAxis minusAxis
  constructor <;> linarith
theorem true_ellipse(g:ℝ)(z:ℂ)(G:0<g)(Z:1<‖z‖):
    (uniformU g z).re^2/(g^2*plusAxis (normSq z))+
    (uniformU g z).im^2/(g^2*minusAxis (normSq z))=1:=by
  let r:=normSq z
  have R:1<r:=by rw [show r=normSq z by rfl,normSq_eq_norm_sq];nlinarith
  have P:0<r:=by linarith
  have A:0<r+1:=by linarith
  have B:0<r-1:=by linarith
  have E:r=z.re^2+z.im^2:=by unfold r;rw [normSq_apply];ring
  change _/(g^2*plusAxis r)+_/(g^2*minusAxis r)=_
  rw [plus_axis r P,minus_axis r P]
  simp only [uniformU,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,zero_add,add_zero,sub_zero,Complex.add_re,Complex.add_im,Complex.inv_re,Complex.inv_im]
  change (g*(z.re+z.re/r))^2/(g^2*((r+1)^2/r))+
    (g*(z.im+(-z.im/r)))^2/(g^2*((r-1)^2/r))=1
  have F:(g*(z.re+z.re/r))^2/(g^2*((r+1)^2/r))=z.re^2/r:=by
    field_simp [G.ne',P.ne',A.ne'] <;> ring
  have J:(g*(z.im+(-z.im/r)))^2/(g^2*((r-1)^2/r))=z.im^2/r:=by
    field_simp [G.ne',P.ne',B.ne'] <;> ring
  rw [F,J,←add_div,←E,div_self P.ne']
theorem root_modulus_strict(g:ℝ)(z w:ℂ)(G:0<g)(Z:1<‖z‖)(W:1<‖w‖)
    (U:(uniformU g z).re=(uniformU g w).re)
    (V:|(uniformU g z).im| < |(uniformU g w).im|):‖z‖<‖w‖:=by
  by_contra! H
  let r:=normSq w
  let s:=normSq z
  have R:1<r:=by rw [show r=normSq w by rfl,normSq_eq_norm_sq];nlinarith
  have S:r≤s:=by unfold r s;rw [normSq_eq_norm_sq,normSq_eq_norm_sq];gcongr
  have T:1<s:=R.trans_le S
  obtain ⟨A,B⟩:=axes_mono r s R S
  have Pr:0<g^2*plusAxis r:=mul_pos (sq_pos_of_pos G) (axis_pos r R).1
  have Qr:0<g^2*minusAxis r:=mul_pos (sq_pos_of_pos G) (axis_pos r R).2
  have Ps:0<g^2*plusAxis s:=mul_pos (sq_pos_of_pos G) (axis_pos s T).1
  have Qs:0<g^2*minusAxis s:=mul_pos (sq_pos_of_pos G) (axis_pos s T).2
  have E:(uniformU g z).re^2/(g^2*plusAxis s)≤(uniformU g w).re^2/(g^2*plusAxis r):=by
    rw [U]
    exact div_le_div_of_nonneg_left (sq_nonneg _) Pr (mul_le_mul_of_nonneg_left A (sq_nonneg g))
  have Y:(uniformU g z).im^2<(uniformU g w).im^2:=by
    simpa only [sq_abs] using (pow_lt_pow_left₀ V (abs_nonneg _) (by decide:2≠(0:ℕ)))
  have F:(uniformU g z).im^2/(g^2*minusAxis s)<(uniformU g w).im^2/(g^2*minusAxis r):=
    (div_le_div_of_nonneg_left (sq_nonneg _) Qr (mul_le_mul_of_nonneg_left B (sq_nonneg g))).trans_lt
      (div_lt_div_of_pos_right Y Qr)
  have C:=true_ellipse g z G Z
  have D:=true_ellipse g w G W
  change _/(g^2*plusAxis s)+_/(g^2*minusAxis s)=1 at C
  change _/(g^2*plusAxis r)+_/(g^2*minusAxis r)=1 at D
  linarith
theorem interior_link_smaller(g v:ℝ)(Q j:ℕ)(G:0<g)(V:2*g<v)(J:0<j)(K:j<Q):
    ‖xLink g v Q j‖<‖xLink g v Q Q‖:=by
  have A:=link_spec g v Q j G V
  have B:=link_spec g v Q Q G V
  apply root_modulus_strict g _ _ G A.1 B.1
  · rw [A.2,B.2]
    simp [stringU,Complex.add_re,Complex.mul_re,Complex.sub_im,Complex.div_im]
  · rw [A.2,B.2]
    have E:0<(Q:ℝ)/2:=by exact div_pos (by exact_mod_cast (show 0<Q by omega)) (by norm_num)
    have F:0<(j:ℝ):=by exact_mod_cast J
    have H:(j:ℝ)<(Q:ℝ):=by exact_mod_cast K
    simp [stringU,Complex.add_im,Complex.mul_im,Complex.sub_re,Complex.div_re]
    rw [show (Q:ℝ)/2-(Q:ℝ)= -((Q:ℝ)/2) by ring,abs_neg,abs_of_pos E]
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
end AdS5CFT4.Perturbative.MagnonString
#print axioms AdS5CFT4.Perturbative.MagnonString.interior_link_smaller
