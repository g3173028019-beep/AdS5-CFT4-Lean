import AdS5CFT4.Gauge.EdgeHeatHyperbolic
/-! A polynomial-corrected exact telescoping Gaussian along the
S² angular spectrum. A uniform bound replaces a formal
Euler--Maclaurin expansion. -/
noncomputable section
namespace AdS5CFT4.Gauge.EdgeHeat
open Real

def A(t z:ℝ):ℝ:=1+t/3-z^2/6-t^2/24
def bracket(t z:ℝ):ℝ:=A t z*sinhc z+t/6*cosh z
def polyErr(t z:ℝ):ℝ:= -t^2/24+t*z^2/18-t^2*z^2/144-z^4/36
theorem bracket_split(t z:ℝ):
    bracket t z-exp (t/2)=polyErr t z-(exp (t/2)-1-t/2)+
      A t z*(sinhc z-1-z^2/6)+t/6*(cosh z-1):=by
  unfold bracket polyErr A;ring

private theorem A_bound {t z:ℝ}(ht:0≤t)(ht1:t≤1):
    |A t z|≤2+z^2:=by
  have st:t^2≤1:=by nlinarith [mul_nonneg (sub_nonneg.mpr ht1) ht]
  unfold A;rw [abs_le];constructor <;>nlinarith [sq_nonneg z]
private theorem poly_bound {t z:ℝ}(ht:0≤t)(ht1:t≤1):
    |polyErr t z|≤t^2+z^4:=by
  have M:t*z^2≤(t^2+z^4)/2:=by nlinarith [sq_nonneg (t-z^2)]
  have N:t^2*z^2≤t*z^2:=by
    have H:t*(t*z^2)≤1*(t*z^2):=mul_le_mul_of_nonneg_right ht1 (by positivity)
    nlinarith only [H]
  have H:0≤t*z^2:=by positivity
  have K:0≤t^2*z^2:=by positivity
  unfold polyErr
  rw [abs_le];constructor <;>linarith [sq_nonneg t,pow_nonneg (sq_nonneg z) 2]
private theorem exp_ge_one {z:ℝ}(hz:0≤z):1≤exp z:=by
  rw [←exp_zero];exact exp_le_exp.mpr hz
private theorem aterm_bound {t z:ℝ}(ht:0<t)(ht1:t≤1)(hz:0<z):
    |A t z*(sinhc z-1-z^2/6)|≤4*(t^2+z^4)*exp (2*z):=by
  have S:=sinhc_remainder hz
  have zz:z^2≤2*exp z:=by
    have H:=pow_div_factorial_le_exp z hz.le 2
    norm_num at H;linarith
  have Az:|A t z|≤4*exp z:=(A_bound ht.le ht1).trans
    (by linarith [zz,exp_ge_one hz.le])
  rw [abs_mul,abs_of_nonneg S.1]
  calc
    _≤(4*exp z)*(z^4*exp z):=mul_le_mul Az S.2 S.1 (by positivity)
    _=4*z^4*exp (2*z):=by rw [show 2*z=z+z by ring,exp_add];ring
    _≤_:=mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg t]) (exp_pos (2*z)).le

private theorem cterm_bound {t z:ℝ}(ht:0<t)(hz:0<z):
    |t/6*(cosh z-1)|≤(t^2+z^4)*exp (2*z):=by
  have C:=cosh_remainder hz.le
  rw [abs_of_nonneg (mul_nonneg (by positivity) C.1)]
  have h:t*z^2≤(t^2+z^4)/2:=by nlinarith [sq_nonneg (t-z^2)]
  calc
    _≤(t/6)*(z^2*exp z):=mul_le_mul_of_nonneg_left C.2 (by positivity)
    _=(t/6*z^2)*exp z:=by ring
    _≤(t^2+z^4)*exp z:=mul_le_mul_of_nonneg_right
      (by nlinarith only [h,sq_nonneg t,sq_nonneg (z^2)]) (exp_pos z).le
    _≤_:=mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)

private theorem eterm_bound {t z:ℝ}(ht:0<t)(ht1:t≤1)(hz:0<z):
    |exp (t/2)-1-t/2|≤(t^2+z^4)*exp (2*z):=by
  have H:=abs_exp_sub_one_sub_id_le (x:=t/2) (abs_le.mpr ⟨by linarith,by linarith⟩)
  calc
    _≤t^2:=H.trans (by nlinarith [sq_nonneg t])
    _≤t^2+z^4:=by nlinarith [sq_nonneg (z^2)]
    _≤_:=le_mul_of_one_le_right (by positivity) (exp_ge_one (by positivity))

private theorem four_abs_bound (a b c d U:ℝ)
    (ha:|a|≤U)(hb:|b|≤U)(hc:|c|≤4*U)(hd:|d|≤U):
    |a-b+c+d|≤7*U:=by
  have H:|a-b|≤|a|+|b|:=by simpa [sub_eq_add_neg] using abs_add_le a (-b)
  have J:=abs_add_le (a-b) c
  have K:=abs_add_le (a-b+c) d
  linarith
theorem actual_unscaled_bound {t z:ℝ}(ht:0<t)(ht1:t≤1)(hz:0<z):
    |bracket t z-exp (t/2)|≤7*(t^2+z^4)*exp (2*z):=by
  let U:ℝ:=(t^2+z^4)*exp (2*z)
  have pterm:|polyErr t z|≤U:=
    (poly_bound ht.le ht1).trans (le_mul_of_one_le_right (by positivity) (exp_ge_one (by positivity)))
  have eterm':|exp (t/2)-1-t/2|≤U:=eterm_bound ht ht1 hz
  have aterm':|A t z*(sinhc z-1-z^2/6)|≤4*U:=by
    dsimp [U]
    simpa only [mul_assoc] using aterm_bound ht ht1 hz
  have cterm:|t/6*(cosh z-1)|≤U:=cterm_bound ht hz
  have H:=four_abs_bound _ _ _ _ U pterm eterm' aterm' cterm
  rw [bracket_split]
  exact H.trans_eq (by dsimp [U];ring)

theorem actual_bracket_bound {t z:ℝ}(ht:0<t)(ht1:t≤1)(hz:0<z):
    |exp (-t/2)*bracket t z-1|≤7*(t^2+z^4)*exp (2*z):=by
  have H:=actual_unscaled_bound ht ht1 hz
  have expOne:exp (-t/2)≤1:=by rw [←exp_zero];exact exp_le_exp.mpr (by linarith)
  have E:exp (-t/2)*exp (t/2)=1:=by rw [←exp_add,show -t/2+t/2=0 by ring,exp_zero]
  have R:exp (-t/2)*bracket t z-1=exp (-t/2)*(bracket t z-exp (t/2)):=by rw [mul_sub,E]
  rw [R,abs_mul,abs_of_pos (exp_pos _)]
  exact (mul_le_mul_of_nonneg_left H (exp_pos _).le).trans
    (mul_le_of_le_one_left (by positivity) expOne)
#print axioms bracket_split
#print axioms actual_bracket_bound
end AdS5CFT4.Gauge.EdgeHeat
