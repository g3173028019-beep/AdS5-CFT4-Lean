import AdS5CFT4.Perturbative.CuspSunsetRadial
import AdS5CFT4.Protected.ContactFrame
import AdS5CFT4.Moduli.LLMPoissonMass

/-! Actual Euclidean two-dimensional momentum sunset with
squared masses (2m,m,m), m>0. Use the independently checked
positive Schwinger/Feynman ratio formula and planar momentum
measure, not an assumed Catalan identity or a divergent
tensor-integral decomposition. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CuspSunset
open Real Set Filter MeasureTheory
open AdS5CFT4.Protected.Witten.Contact

def massivePair(A B:ℝ)(t:ℝ):ℝ:=1/(A+t*B)^2

theorem actual_pair_ratio {A B:ℝ}(HA:0<A)(HB:0<B):
    (∫t in Ioi (0:ℝ),massivePair A B t)=1/(A*B):=by
  have H:=feynman HA HB (a:=1) (b:=1) zero_lt_one zero_lt_one
  have E(t:ℝ)(T:t∈Ioi 0):mixedDen A B 1 1 t=massivePair A B t:=by
    have Z:0< t:=T
    have X:0<A+t*B:=by positivity
    unfold mixedDen massivePair
    norm_num [Real.rpow_neg X.le,Real.rpow_two,one_div]
  change (∫t in Ioi (0:ℝ),mixedDen A B 1 1 t)=_ at H
  rw [setIntegral_congr_fun measurableSet_Ioi E] at H
  norm_num [beta,Real.Gamma_nat_eq_factorial,Real.rpow_neg HA.le,Real.rpow_neg HB.le] at H
  rw [H]
  field_simp [HA.ne',HB.ne']

theorem exact_planar_square {M:ℝ}(P:0<M):
    (∫z:ℂ,1/(‖z‖^2+M)^2)=π/M:=by
  have I:=AdS5CFT4.Moduli.LLM.planar_radial (fun r=>1/(r^2+M)^2)
  rw [I]
  have H:=radial_power (u:=1) (v:=1) zero_lt_one zero_lt_one P
  have E(r:ℝ)(R:r∈Ioi 0):r*(1/(r^2+M)^2)=r^(2*(1:ℝ)-1)*(M+r^2)^(-((1:ℝ)+1)):=by
    have A:0<M+r^2:=by positivity
    norm_num [Real.rpow_neg A.le,Real.rpow_two,one_div]
    left;ring
  rw [setIntegral_congr_fun measurableSet_Ioi E,H]
  norm_num [beta,Real.Gamma_nat_eq_factorial,Real.rpow_neg P.le]
  ring

def innerMix(m t:ℝ)(p q:ℂ):ℝ:=
  massivePair (m+‖q‖^2) (m+‖q+p‖^2) t
def mixed(m t:ℝ)(p q:ℂ):ℝ:=
  1/(‖p‖^2+2*m)*innerMix m t p q
def raw(m:ℝ)(p q:ℂ):ℝ:=
  1/((‖p‖^2+2*m)*(‖q‖^2+m)*(‖q+p‖^2+m))

theorem square_complete {t:ℝ}(T:0< t)(m:ℝ)(p q:ℂ):
    (m+‖q‖^2)+t*(m+‖q+p‖^2)=
      (1+t)*(‖q+((t/(1+t):ℝ):ℂ)*p‖^2+
        (m+t/(1+t)^2*‖p‖^2)):=by
  have A:0<1+t:=by positivity
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  field_simp [A.ne'];ring

theorem inner_actual {m t:ℝ}(M:0< m)(T:0< t)(p:ℂ):
    (∫q:ℂ,innerMix m t p q)=π/(m*(1+t)^2+t*‖p‖^2):=by
  let c:ℂ:=((t/(1+t):ℝ):ℂ)*p
  let B:=m+t/(1+t)^2*‖p‖^2
  have A:0<1+t:=by positivity
  have P:0<B:=by unfold B;positivity
  have H:innerMix m t p=fun q=> (1/(1+t)^2)*(1/(‖q+c‖^2+B)^2):=by
    funext q
    unfold innerMix massivePair
    rw [square_complete T]
    change 1/((1+t)*(‖q+c‖^2+B))^2=_
    rw [mul_pow]
    simp only [one_div,mul_inv_rev]
    ring
  have J:(∫q:ℂ,1/(‖q+c‖^2+B)^2)=∫q:ℂ,1/(‖q‖^2+B)^2:=
    integral_add_right_eq_self (fun q:ℂ=>1/(‖q‖^2+B)^2) c
  rw [H,integral_const_mul,J,exact_planar_square P]
  unfold B
  field_simp [A.ne',P.ne',show m*(1+t)^2+t*‖p‖^2≠0 by positivity]
  <;>ring

theorem mixed_q_actual {m t:ℝ}(M:0< m)(T:0< t)(p:ℂ):
    (∫q:ℂ,mixed m t p q)=π/((‖p‖^2+2*m)*(m*(1+t)^2+t*‖p‖^2)):=by
  unfold mixed
  rw [integral_const_mul,inner_actual M T]
  field_simp [show ‖p‖^2+2*m≠0 by positivity,show m*(1+t)^2+t*‖p‖^2≠0 by positivity]
  <;>ring

def scaledRadial(m t s:ℝ):ℝ:=1/((s+2*m)*(m*(1+t)^2+t*s))

theorem scaled_radial_actual {m t:ℝ}(M:0< m)(T:0< t):
    (∫s in Ioi (0:ℝ),scaledRadial m t s)=sunsetRay t/m:=by
  have E(s:ℝ)(S:s∈Ioi 0):m*scaledRadial m t (m*s)=(1/m)*radial t s:=by
    have Z:0<s:=S
    unfold scaledRadial radial
    rw [show m*s+2*m=m*(s+2) by ring,
        show m*(1+t)^2+t*(m*s)=m*((1+t)^2+t*s) by ring]
    field_simp [M.ne',show s+2≠0 by positivity,show (1+t)^2+t*s≠0 by positivity]
    <;>ring
  calc
    _=∫s in Ioi (0:ℝ),m*scaledRadial m t (m*s):=by
      rw [integral_const_mul]
      simpa only [smul_eq_mul,mul_zero] using
        (integral_comp_mul_left_Ioi' (scaledRadial m t) 0 M).symm
    _=∫s in Ioi (0:ℝ),(1/m)*radial t s:=
      setIntegral_congr_fun measurableSet_Ioi E
    _=_:=by rw [integral_const_mul,radial_actual T];ring

theorem squared_radial(f:ℝ→ℝ):(∫p:ℂ,f (‖p‖^2))=π*(∫s in Ioi (0:ℝ),f s):=by
  rw [AdS5CFT4.Moduli.LLM.planar_radial (fun r=>f (r^2))]
  have H:=integral_comp_rpow_Ioi_of_pos (g:=f) (by norm_num : (0:ℝ)<2)
  norm_num [smul_eq_mul,rpow_two] at H
  rw [show (∫x in Ioi (0:ℝ),2*x*f (x^2))=2*(∫x in Ioi (0:ℝ),x*f (x^2)) by
    simp_rw [mul_assoc,integral_const_mul]] at H
  rw [←H]
  ring

theorem mixed_pq_actual {m t:ℝ}(M:0< m)(T:0< t):
    (∫p:ℂ,∫q:ℂ,mixed m t p q)=π^2*sunsetRay t/m:=by
  simp_rw [mixed_q_actual M T]
  have E(p:ℂ):π/((‖p‖^2+2*m)*(m*(1+t)^2+t*‖p‖^2))=π*scaledRadial m t (‖p‖^2):=by
    unfold scaledRadial;ring
  simp_rw [E]
  rw [integral_const_mul,squared_radial (scaledRadial m t),scaled_radial_actual M T]
  ring

theorem mixed_integrable {m t:ℝ}(M:0< m)(T:0< t):
    Integrable (Function.uncurry (mixed m t)) ((volume:Measure ℂ).prod volume):=by
  apply positive_fubini (mixed m t)
  · unfold mixed innerMix massivePair Function.uncurry
    fun_prop
  · exact ae_of_all _ (fun p=>ae_of_all _ (fun q=>by unfold mixed innerMix massivePair;positivity))
  · exact ae_of_all _ (fun p=>by rw [mixed_q_actual M T];positivity)
  · rw [mixed_pq_actual M T]
    exact div_pos (mul_pos (sq_pos_of_pos pi_pos) (ray_positive T)) M

theorem mixed_t_actual {m:ℝ}(M:0< m)(p q:ℂ):
    (∫t in Ioi (0:ℝ),mixed m t p q)=raw m p q:=by
  unfold mixed innerMix raw
  rw [integral_const_mul,actual_pair_ratio (by positivity) (by positivity)]
  field_simp [show ‖p‖^2+2*m≠0 by positivity,show m+‖q‖^2≠0 by positivity,show m+‖q+p‖^2≠0 by positivity]
  <;>ring

#print axioms square_complete
#print axioms mixed_integrable
#print axioms mixed_pq_actual
end AdS5CFT4.Perturbative.CuspSunset
