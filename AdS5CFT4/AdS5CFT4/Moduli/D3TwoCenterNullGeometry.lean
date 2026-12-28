import AdS5CFT4.Moduli.D3TwoCenterSaddleLocal
import AdS5CFT4.Moduli.D3WarpConnection
/-! Exact two equal positive D3 centres at ±a e0, and a circular
angular coordinate in the e1,e2 plane with independent axial
and radial coordinates. This is the Cartesian full warp, not
a single spherical-centre substituted geometry. -/
noncomputable section
namespace AdS5CFT4.Moduli.TwoCenter.NullOrbit
open Real Matrix Finset
open TwoCenter Warp
open scoped BigOperators

def point(z s φ:ℝ):D3Transverse:=
    z•transverseAxis 0+(s*cos φ)•transverseAxis 1+(s*sin φ)•transverseAxis 2

def tangent(zv sv s φ φv:ℝ):D3Transverse:=
    zv•transverseAxis 0+(sv*cos φ-s*sin φ*φv)•transverseAxis 1+
      (sv*sin φ+s*cos φ*φv)•transverseAxis 2

theorem point_squared(z s φ:ℝ):transverseSq (point z s φ)=z^2+s^2:=by
  norm_num [transverseSq,point,transverseAxis,PiLp.add_apply,PiLp.smul_apply,Fin.sum_univ_six]
  linear_combination s^2*(sin_sq_add_cos_sq φ)

theorem tangent_squared(zv sv s φ φv:ℝ):
    transverseSq (tangent zv sv s φ φv)=zv^2+sv^2+s^2*φv^2:=by
  norm_num [transverseSq,tangent,transverseAxis,PiLp.add_apply,PiLp.smul_apply,Fin.sum_univ_six]
  linear_combination (sv^2+s^2*φv^2)*(sin_sq_add_cos_sq φ)

theorem actual_transverse_tangent {z s φ:ℝ→ℝ}{t zv sv φv:ℝ}
    (hz:HasDerivAt z zv t)(hs:HasDerivAt s sv t)(hφ:HasDerivAt φ φv t)(i:Fin 6):
    HasDerivAt (fun t=>point (z t) (s t) (φ t) i)
      (tangent zv sv (s t) (φ t) φv i) t:=by
  fin_cases i <;>norm_num [point,tangent,transverseAxis,PiLp.add_apply,PiLp.smul_apply]
  · exact hz
  · convert hs.mul hφ.cos using 1 <;>ring
  · convert hs.mul hφ.sin using 1 <;>ring
  all_goals exact hasDerivAt_const t 0

theorem point_shift(z s φ k:ℝ):point z s φ-ax k=point (z-k) s φ:=by
  unfold point ax
  rw [sub_smul];abel

def H(a C z s:ℝ):ℝ:=1+C/((z+a)^2+s^2)^2+C/((z-a)^2+s^2)^2

theorem actual_warp(a C z s φ:ℝ):warp 1 a a C C (point z s φ)=H a C z s:=by
  have L:point z s φ-P a a 0=point (z+a) s φ:=by simp [P,point_shift]
  have R:point z s φ-P a a 1=point (z-a) s φ:=by simp [P,point_shift]
  unfold warp multiWarp H
  rw [Fin.sum_univ_two,L,R]
  simp only [Q,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [show ‖point (z+a) s φ‖^4=((z+a)^2+s^2)^2 from by rw [←point_squared (z+a) s φ,transverseSq_norm];ring,
      show ‖point (z-a) s φ‖^4=((z-a)^2+s^2)^2 from by rw [←point_squared (z-a) s φ,transverseSq_norm];ring]
  ring

theorem H_pos(a z:ℝ){C s:ℝ}(cp:0<C)(sp:0<s):0<H a C z s:=by
  unfold H
  positivity

def lag(a C z s dt dz ds dφ:ℝ):ℝ:=
    (-dt^2/sqrt (H a C z s)+sqrt (H a C z s)*(dz^2+ds^2+s^2*dφ^2))/2

/-- Direct contraction of the two genuine coordinate blocks
of the original ten-dimensional metric. -/
def actualPair(a C z s φ dt dz ds dφ:ℝ):ℝ:=
    let A:=log (warp 1 a a C C (point z s φ))/4
    metric A (Ix.p 0) (Ix.p 0)*dt^2+
      ∑i:Fin 6,∑j:Fin 6,metric A (Ix.t i) (Ix.t j)*
        tangent dz ds s φ dφ i*tangent dz ds s φ dφ j

theorem actual_metric_pair(a z φ dt dz ds dφ:ℝ){C s:ℝ}(cp:0<C)(sp:0<s):
    actualPair a C z s φ dt dz ds dφ=2*lag a C z s dt dz ds dφ:=by
  unfold actualPair lag
  rw [actual_warp]
  let HH:=H a C z s
  have hp:0<HH:=H_pos a z cp sp
  have E:exp (2*(log HH/4))=sqrt HH:=by
    apply (sq_eq_sq₀ (exp_pos _).le (sqrt_nonneg _)).mp
    rw [←exp_natCast_mul,sq_sqrt hp.le]
    norm_num
    rw [show (2:ℝ)*(2*(log HH/4))=log HH by ring,exp_log hp]
  have N:exp (-2*(log HH/4))=(sqrt HH)⁻¹:=by
    rw [show -2*(log HH/4)= -(2*(log HH/4)) by ring,exp_neg,E]
  change metric (log HH/4) (Ix.p 0) (Ix.p 0)*dt^2+
    (∑i:Fin 6,∑j:Fin 6,metric (log HH/4) (Ix.t i) (Ix.t j)*
      tangent dz ds s φ dφ i*tangent dz ds s φ dφ j)=_
  have S:(∑i:Fin 6,∑j:Fin 6,metric (log HH/4) (Ix.t i) (Ix.t j)*
      tangent dz ds s φ dφ i*tangent dz ds s φ dφ j)=sqrt HH*transverseSq (tangent dz ds s φ dφ):=by
    have R(i j:Fin 6):metric (log HH/4) (Ix.t i) (Ix.t j)*
      tangent dz ds s φ dφ i*tangent dz ds s φ dφ j=
        if i=j then sqrt HH*(tangent dz ds s φ dφ i)^2 else 0:=by
      by_cases h:i=j
      · subst j;simp [metric,kd,E,pow_two];ring
      · simp [metric,kd,E,h]
    simp_rw [R]
    simp
    rw [transverseSq,mul_sum]
  rw [S,tangent_squared]
  simp only [metric,ηm,η,N,ite_true]
  change (sqrt HH)⁻¹*(-1)*dt^2+sqrt HH*(dz^2+ds^2+s^2*dφ^2)=
    2*((-dt^2/sqrt HH+sqrt HH*(dz^2+ds^2+s^2*dφ^2))/2)
  simp [div_eq_mul_inv]
  ring

#print axioms actual_transverse_tangent
#print axioms actual_warp
#print axioms actual_metric_pair
end AdS5CFT4.Moduli.TwoCenter.NullOrbit
