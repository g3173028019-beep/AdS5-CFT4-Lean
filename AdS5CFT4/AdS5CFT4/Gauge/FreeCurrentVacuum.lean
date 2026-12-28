import AdS5CFT4.Gauge.FreeThermalVacuumSpectral
import AdS5CFT4.Protected.MaxwellSourceBoundary
/-! Actual spatially integrated vacuum R-current two-point function.
The free pair coefficient is independently fixed by the measured C_J
and the true Laplace transform, not by the black-brane optical sum rule. -/
noncomputable section
namespace AdS5CFT4.Gauge.FreeCurrent
open Real MeasureTheory Set Filter
open AdS5CFT4.Protected.Witten (E4)
open AdS5CFT4.Protected.Witten.MaxwellSource (twoPoint I2 eta)
open scoped Topology

def xpoint(t u:ℝ)(p:ℝ×ℝ):E4:=WithLp.toLp 2 ![t,p.1,p.2,u]
theorem point_value(C t u:ℝ)(p:ℝ×ℝ)(h:0<t^2+u^2):
    let S:=t^2+u^2+(p.1^2+p.2^2)
    C*twoPoint (xpoint t u p) 0 3 3=C*(1/S^3-2*u^2/S^4):=by
  dsimp only []
  let S:=t^2+u^2+(p.1^2+p.2^2)
  have hs:0<S:=by dsimp [S];positivity
  change C*twoPoint (xpoint t u p) 0 3 3=C*(1/S^3-2*u^2/S^4)
  have Q:dist (xpoint t u p) 0 ^2=S:=by
    rw [dist_zero_right,EuclideanSpace.real_norm_sq_eq]
    simp [xpoint,Fin.sum_univ_four,S];ring
  have Q6:dist (xpoint t u p) 0 ^6=S^3:=by rw [←Q];ring
  unfold twoPoint I2
  rw [Q6,Q]
  have P:(xpoint t u p) 3=u:=by simp [xpoint]
  simp only [eta,if_true,PiLp.zero_apply,sub_zero,P]
  field_simp [hs.ne'] <;>ring
theorem plane_value(C t u:ℝ)(h:0<t^2+u^2):
    (∫p:ℝ×ℝ,C*twoPoint (xpoint t u p) 0 3 3)=
       C*π/(2*(t^2+u^2)^2)-2*C*π*u^2/(3*(t^2+u^2)^3):=by
  let A:=t^2+u^2
  have hA:0<A:=h
  let f:=fun r=>C*ShearPlane.radial A 2 r
  let g:=fun r=>(2*C*u^2)*ShearPlane.radial A 3 r
  have fi:IntegrableOn f (Ioi 0):=(ShearPlane.radial_integrable h (by decide)).const_mul _
  have gi:IntegrableOn g (Ioi 0):=(ShearPlane.radial_integrable h (by decide)).const_mul _
  have c1:IntegrableOn (fun _:ℝ=>(1:ℝ)) (Ioo (-π) π):=integrableOn_const (by simp)
  rw [←integral_comp_polarCoord_symm,polarCoord_target]
  have E(p:ℝ×ℝ):p.1 • (C*twoPoint (xpoint t u (polarCoord.symm p)) 0 3 3)=
    f p.1*(1:ℝ)-g p.1*(1:ℝ):=by
    rw [point_value _ _ _ _ h]
    simp only [polarCoord_symm_apply,smul_eq_mul,mul_pow]
    rw [←mul_add,cos_sq_add_sin_sq,mul_one]
    dsimp [f,g,ShearPlane.radial,A];ring
  simp_rw [E]
  change (∫p in Ioi 0 ×ˢ Ioo (-π) π,
    f p.1*(1:ℝ)-g p.1*(1:ℝ) ∂volume.prod volume)=_
  rw [←Measure.prod_restrict,integral_sub (fi.mul_prod c1) (gi.mul_prod c1),
      integral_prod_mul f (fun _=>(1:ℝ)),integral_prod_mul g (fun _=>(1:ℝ))]
  simp only [f,g,integral_const_mul,ShearPlane.radial_mass hA (by decide :0<(2:ℕ)),
    ShearPlane.radial_mass hA (by decide :0<(3:ℕ)),Nat.cast_ofNat,integral_const,
    MeasurableSet.univ,measureReal_restrict_apply,univ_inter,smul_eq_mul,mul_one]
  rw [volume_real_Ioo_of_le (by linarith [pi_pos])]
  change _=C*π/(2*A^2)-2*C*π*u^2/(3*A^3)
  ring

def weight(t:ℝ)(m:ℕ)(u:ℝ):ℝ:=1/(t^2+u^2)^m
theorem weight_scale {t:ℝ}(h:0<t)(m:ℕ):
    weight t m=fun u=>1/t^(2*m)*FreeThermal.radialWeight m (1/t*u):=by
  funext u
  unfold weight FreeThermal.radialWeight
  have E:(1+(1/t*u)^2)=(t^2+u^2)/t^2:=by field_simp [h.ne'] <;>ring
  rw [E,div_pow,pow_mul]
  field_simp [h.ne',show t^2+u^2≠0 by positivity]
theorem weight_int {t:ℝ}(h:0<t){m:ℕ}(hm:1≤m):Integrable (weight t m):=by
  rw [weight_scale h]
  exact ((integrable_comp_mul_left_iff (FreeThermal.radialWeight m) (by positivity:1/t≠0)).2
    (FreeThermal.weight_integrable hm)).const_mul _
theorem mass2 {t:ℝ}(h:0<t):(∫u,weight t 2 u)=π/(2*t^3):=by
  have A:(∫u,FreeThermal.radialWeight 1 u)=π:=by
    simpa [FreeThermal.radialWeight] using integral_univ_inv_one_add_sq
  have B:=FreeThermal.integral_recur (m:=1) (by norm_num)
  rw [A] at B;norm_num at B
  have C:(∫u,FreeThermal.radialWeight 2 u)=π/2:=by linarith
  rw [weight_scale h,integral_const_mul,Measure.integral_comp_mul_left,C]
  norm_num [abs_of_pos h,smul_eq_mul]
  field_simp [h.ne'] <;>ring

def zeroSpatial (C t:ℝ):ℝ:=∫u:ℝ,∫p:ℝ×ℝ,C*twoPoint (xpoint t u p) 0 3 3
theorem actual_zeroSpatial(C:ℝ){t:ℝ}(h:0<t):
    zeroSpatial C t=C*π^2/(6*t^3):=by
  unfold zeroSpatial
  have H(u:ℝ):(∫p:ℝ×ℝ,C*twoPoint (xpoint t u p) 0 3 3)=
      C*π/(2*(t^2+u^2)^2)-2*C*π*u^2/(3*(t^2+u^2)^3):=
    plane_value C t u (by positivity)
  simp_rw [H]
  have E:(fun u:ℝ=>C*π/(2*(t^2+u^2)^2)-2*C*π*u^2/(3*(t^2+u^2)^3))=
      fun u=>-(C*π/6)*weight t 2 u+(2*C*π*t^2/3)*weight t 3 u:=by
    funext u;unfold weight;field_simp [show t^2+u^2≠0 by positivity];ring
  rw [E,integral_add ((weight_int h (by decide :1≤2)).const_mul _)
       ((weight_int h (by decide :1≤3)).const_mul _),integral_const_mul,integral_const_mul,mass2 h]
  have A:(∫u,weight t 3 u)=3*π/(8*t^5):=FreeThermal.scaled_mass h
  rw [A];field_simp [h.ne'] <;>ring

def vacuumSpectral(C Ω:ℝ):ℝ:=C*π^3*Ω^2/12
theorem actual_laplace(C:ℝ){t:ℝ}(h:0<t):
    (1/π)*(∫Ω in Ioi (0:ℝ),vacuumSpectral C Ω*Real.exp (-t*Ω))=zeroSpatial C t:=by
  have A:=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=3) (r:=t) (by norm_num) h
  norm_num [Real.Gamma_nat_eq_factorial] at A
  have B:(∫Ω in Ioi (0:ℝ),Ω^2*Real.exp (-t*Ω))=(t^3)⁻¹*2:=by
    calc _=(∫Ω in Ioi (0:ℝ),Ω^2*Real.exp (-(t*Ω))):=by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro Ω hΩ
          change Ω^2*Real.exp (-t*Ω)=Ω^2*Real.exp (-(t*Ω))
          rw [show -t*Ω= -(t*Ω) by ring]
      _=_:=A
  have E:(fun Ω:ℝ=>vacuumSpectral C Ω*Real.exp (-t*Ω))=
      fun Ω=>C*π^3/12*(Ω^2*Real.exp (-t*Ω)):=by funext Ω;unfold vacuumSpectral;ring
  rw [E,integral_const_mul,B,actual_zeroSpatial C h]
  field_simp [h.ne',pi_ne_zero] <;>ring
#print axioms actual_zeroSpatial
#print axioms actual_laplace
end AdS5CFT4.Gauge.FreeCurrent
