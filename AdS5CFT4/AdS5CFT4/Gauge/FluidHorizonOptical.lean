import AdS5CFT4.Gauge.FluidHorizonMetric
/-! Compute actual Lie derivative of the induced horizon spatial
metric along the normalized generator in arbitrary rest-point first
gradient. Slow coordinate scaling x→εx makes derivatives of any
smooth first-order correction ε C(εx) order ε² exactly. Consequently
no unknown radial shear profile or second-order corrections affect
the leading optical matrix. -/
noncomputable section
namespace AdS5CFT4.Gauge.FluidHorizon
open Real
open scoped BigOperators
def leadingSpatial(H:ℝ)(B:Ax→ℝ)(M:Ax→Sp→ℝ)(μ:Ax)(t:ℝ)(i j:Sp):ℝ:=
    (Hline H B μ t)^2*(delta i j+vel M μ t i.succ*vel M μ t j.succ)
theorem spatial0(H:ℝ)(B:Ax→ℝ)(M:Ax→Sp→ℝ)(μ:Ax)(i j:Sp):
    leadingSpatial H B M μ 0 i j=H^2*delta i j:=by
  unfold leadingSpatial
  rw [(actual_temp_jet H B μ).1,rest_actual,rest_actual]
  fin_cases i <;>fin_cases j <;>norm_num [rest]
theorem spatial_jet(H:ℝ)(B:Ax→ℝ)(M:Ax→Sp→ℝ)(μ:Ax)(i j:Sp):
    HasDerivAt (fun t=>leadingSpatial H B M μ t i j) (2*H^2*B μ*delta i j) 0:=by
  have U:=((actual_velocity_jet M μ i.succ).fun_mul (actual_velocity_jet M μ j.succ)).const_add (delta i j)
  have V:vel M μ 0 i.succ=0:=by rw [rest_actual];fin_cases i <;>rfl
  have W:vel M μ 0 j.succ=0:=by rw [rest_actual];fin_cases j <;>rfl
  unfold leadingSpatial
  apply (((actual_temp_jet H B μ).2.fun_pow 2).fun_mul U).congr_deriv
  simp only [(actual_temp_jet H B μ).1,V,W,mul_zero,zero_mul,add_zero,zero_add,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring
def lineMetric(H ε:ℝ)(B:Ax→ℝ)(M:Ax→Sp→ℝ)(C:Ax→Sp→Sp→ℝ→ℝ)(μ:Ax)(t:ℝ)(i j:Sp):ℝ:=
    leadingSpatial H B M μ (ε*t) i j+ε*C μ i j (ε*t)
theorem actual_line_derivative(H ε:ℝ)(B:Ax→ℝ)(M:Ax→Sp→ℝ)(C:Ax→Sp→Sp→ℝ→ℝ)(CD:Ax→Sp→Sp→ℝ)
    (D:∀μ i j,HasDerivAt (C μ i j) (CD μ i j) 0)(μ:Ax)(i j:Sp):
    HasDerivAt (fun t=>lineMetric H ε B M C μ t i j)
      (ε*(2*H^2*B μ*delta i j)+ε^2*CD μ i j) 0:=by
  have V:HasDerivAt (fun t:ℝ=>ε*t) ε 0:=by simpa using (hasDerivAt_id' (0:ℝ)).const_mul ε
  have A:HasDerivAt (fun t=>leadingSpatial H B M μ (ε*t) i j) (2*H^2*B μ*delta i j*ε) 0:=
    (spatial_jet H B M μ i j).comp_of_eq 0 V (by simp)
  have Q:HasDerivAt (fun t=>C μ i j (ε*t)) (CD μ i j*ε) 0:=(D μ i j).comp_of_eq 0 V (by simp)
  unfold lineMetric
  apply (A.add (Q.const_mul ε)).congr_deriv
  ring
def boundaryVelDer(M:Ax→Sp→ℝ)(ε:ℝ)(i j:Sp):ℝ:=
    deriv (fun t=>vel M i.succ (ε*t) j.succ) 0
theorem actual_gradient_scale(M:Ax→Sp→ℝ)(ε:ℝ)(i j:Sp):
    boundaryVelDer M ε i j=ε*M i.succ j:=by
  unfold boundaryVelDer
  have D:= (actual_velocity_jet M i.succ j.succ).comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_mul ε) (by simp)
  change HasDerivAt (fun t:ℝ=>vel M i.succ (ε*t) j.succ) (bgrad M i.succ j.succ*(ε*1)) 0 at D
  rw [D.deriv]
  fin_cases j <;>norm_num [bgrad] <;>ring
/-- Literal Lie derivative on the spatial slices at local rest:
the remaining time-index terms vanish because u⁰=1, uⁱ=0,
∂_i u⁰=0 and the actual ideal graph kernel q_{0i}=0. -/
def optical(H ε:ℝ)(B:Ax→ℝ)(M:Ax→Sp→ℝ)(C:Ax→Sp→Sp→ℝ→ℝ)(i j:Sp):ℝ:=
    (deriv (fun t=>lineMetric H ε B M C 0 t i j) 0+
       ∑k:Sp,lineMetric H ε B M C 0 0 k j*boundaryVelDer M ε i k+
       ∑k:Sp,lineMetric H ε B M C 0 0 i k*boundaryVelDer M ε j k)/2
def firstOptical(H:ℝ)(B:Ax→ℝ)(M:Ax→Sp→ℝ)(i j:Sp):ℝ:=
    H^2*(B 0*delta i j+(M i.succ j+M j.succ i)/2)
def remainder(C0:Sp→Sp→ℝ)(CD:Ax→Sp→Sp→ℝ)(M:Ax→Sp→ℝ)(i j:Sp):ℝ:=
    (CD 0 i j+(∑k:Sp,C0 k j*M i.succ k)+∑k:Sp,C0 i k*M j.succ k)/2
theorem actual_optical_expansion(H ε:ℝ)(B:Ax→ℝ)(M:Ax→Sp→ℝ)(C:Ax→Sp→Sp→ℝ→ℝ)(C0:Sp→Sp→ℝ)
    (CD:Ax→Sp→Sp→ℝ)(D:∀μ i j,HasDerivAt (C μ i j) (CD μ i j) 0)
    (E:∀i j,C 0 i j 0=C0 i j)(i j:Sp):
    optical H ε B M C i j=ε*firstOptical H B M i j+ε^2*remainder C0 CD M i j:=by
  unfold optical
  rw [(actual_line_derivative H ε B M C CD D 0 i j).deriv]
  simp_rw [actual_gradient_scale,lineMetric,mul_zero,spatial0,E]
  unfold firstOptical remainder
  fin_cases i <;>fin_cases j <;>norm_num [delta,Fin.sum_univ_succ] <;>ring
theorem expansion_first(H:ℝ)(B:Ax→ℝ)(M:Ax→Sp→ℝ):
    (∑i:Sp,firstOptical H B M i i)=H^2*(3*B 0+expansion M):=by
  unfold firstOptical expansion delta
  norm_num [Fin.sum_univ_succ]
  ring
theorem physical_first_shear {H A:ℝ}(hp:0<H)(ap:0<A)(B:Ax→ℝ)(M:Ax→Sp→ℝ)
    (I:∀j:Ax,stressDiv H A B M j=0):
    (∑i:Sp,firstOptical H B M i i)=0 ∧ ∀i j:Sp,firstOptical H B M i j=H^2*shear M i j:=by
  have E: B 0= -expansion M/3:=(ideal_constraints hp ap B M).mp I |>.1
  constructor
  · rw [expansion_first,E];ring
  · intro i j;unfold firstOptical shear;rw [E];ring
#print axioms actual_optical_expansion
#print axioms physical_first_shear
end AdS5CFT4.Gauge.FluidHorizon
