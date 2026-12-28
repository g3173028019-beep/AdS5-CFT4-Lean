import AdS5CFT4.Gauge.STULongUVPhysicalOperator
import AdS5CFT4.Gauge.FuchsPhaseDerivative
/-! Original physical radial solution under the true inverse
radius coordinate and all fifteen UV weights. The exact
actual ordinary chain rule gives the weighted Fuchs ODE. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex AdS5CFT4.Moduli.STU
def uvPhysicalState(u:ℝ→State15)(t:ℝ):State15:=uvHatFromStatic (t:ℂ) (u (1/t))
theorem uv_inverse_weight_jet{f:ℝ→ℂ}{t:ℝ}(tp:0<t)(w:ℤ){v:ℂ}(D:HasDerivAt f v (1/t)):
    HasDerivAt (fun z:ℝ=>(z:ℂ)^(-w)*f (1/z))
      (((-w:ℤ):ℂ)*(t:ℂ)^(-w-1)*f (1/t)-(t:ℂ)^(-w)*v/(t:ℂ)^2) t:=by
  have tn:(t:ℂ)≠0:=ofReal_ne_zero.mpr tp.ne'
  have I:HasDerivAt (fun z:ℝ=>1/z) (-1/t^2) t:=by
    simpa [one_div,div_eq_mul_inv] using (hasDerivAt_inv tp.ne')
  have Z:HasDerivAt (fun z:ℝ=>(z:ℂ)^(-w)) (((-w:ℤ):ℂ)*(t:ℂ)^(-w-1)) t:=
    (hasDerivAt_zpow (-w) (t:ℂ) (Or.inl tn)).comp_ofReal
  have D1:HasDerivAt (fun z:ℝ=>f (1/z)) ((-1/t^2:ℝ) • v) t:=D.scomp t I
  apply (Z.fun_mul D1).congr_deriv
  simp only [Complex.real_smul]
  push_cast
  field_simp [tn] <;>ring
theorem uv_inverse_weight_rhs{t:ℝ}(tp:0<t)(w:ℤ)(a v:ℂ):
    (t:ℂ)*(((-w:ℤ):ℂ)*(t:ℂ)^(-w-1)*a-(t:ℂ)^(-w)*v/(t:ℂ)^2)=
      -(t:ℂ)^(-w-1)*v-(w:ℂ)*((t:ℂ)^(-w)*a):=by
  have tn:(t:ℂ)≠0:=ofReal_ne_zero.mpr tp.ne'
  have W:(t:ℂ)^(-w)=(t:ℂ)^(-w-1)*(t:ℂ):=by
    calc _ = (t:ℂ)^(-w-1+1):=by rw [sub_add_cancel]
      _ = _ :=by rw [zpow_add₀ tn,zpow_one]
  rw [W]
  push_cast
  field_simp [tn] <;>ring
theorem uv_weighted_jet{t:ℝ}(tp:0<t)(u:ℝ→State15)(v a:State15)
    (U:HasDerivAt u v (1/t))
    (A:∀i:Fin 15,a i=-(t:ℂ)^(-uvHatWeight i-1)*v i-(uvHatWeight i:ℂ)*uvPhysicalState u t i):
    HasDerivAt (uvPhysicalState u) ((t⁻¹:ℝ) • a) t:=by
  apply hasDerivAt_pi.mpr
  intro i
  have tn:(t:ℂ)≠0:=ofReal_ne_zero.mpr tp.ne'
  have D:=uv_inverse_weight_jet tp (uvHatWeight i) (hasDerivAt_pi.mp U i)
  apply D.congr_deriv
  simp only [Pi.smul_apply,Complex.real_smul,ofReal_inv]
  rw [A i]
  rw [show (uvPhysicalState u t) i=(t:ℂ)^(-uvHatWeight i)*u (1/t) i by rfl]
  apply (eq_inv_mul_iff_mul_eq₀ tn).mpr
  exact (uv_inverse_weight_rhs tp (uvHatWeight i) (u (1/t) i) (v i))
set_option maxHeartbeats 400000 in
theorem actual_uv_weighted_value{Q:Charge}{h t:ℝ}(hp:0<h)(tp:0<t)(hr:h<1/t)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)(u:ℝ→State15)
    (i:Fin 15):
    physicalUVRHS Q h s (k:ℂ) t (uvPhysicalState u t) i=
      -(t:ℂ)^(-uvHatWeight i-1)*physSlope Q h qp s (k:ℂ) (1/t,u (1/t)) i-(uvHatWeight i:ℂ)*uvPhysicalState u t i:=by
  have tn:(t:ℂ)≠0:=ofReal_ne_zero.mpr tp.ne'
  have R:=physical_uv_rhs_actual hp hr qp temp hs hk (uvPhysicalState u t) i
  dsimp only at R
  rw [show 1/(1/t)=t by simp] at R
  have E:uvHatToStatic (t:ℂ) (uvPhysicalState u t)=u (1/t):=uv_hat_right_inverse _ tn _
  rw [E] at R
  exact R
theorem actual_uv_weighted_deriv{Q:Charge}{h t:ℝ}(hp:0<h)(tp:0<t)(hr:h<1/t)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)(u:ℝ→State15)
    (U:HasDerivAt u (physSlope Q h qp s (k:ℂ) (1/t,u (1/t))) (1/t)):
    HasDerivAt (uvPhysicalState u) ((t⁻¹:ℝ) • physicalUVRHS Q h s (k:ℂ) t (uvPhysicalState u t)) t:=
  uv_weighted_jet tp u _ _ U (actual_uv_weighted_value hp tp hr qp temp hs hk u)
#print axioms actual_uv_weighted_deriv
end AdS5CFT4.Gauge.STULongDual
