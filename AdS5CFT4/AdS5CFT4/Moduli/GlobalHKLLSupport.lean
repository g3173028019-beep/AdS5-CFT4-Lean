import AdS5CFT4.Moduli.GlobalHKLLCenter
import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-! Actual geometric compact support of the selected free reconstruction.
The global AdS radial light cone, in true global time units, places
the boundary at ±π/2 from the center. This is separate from quantum
commutators or an assertion of full interacting HKLL locality. -/
noncomputable section
namespace AdS5CFT4.Moduli.GlobalKG.HKLL
open Real Matrix Filter Set MeasureTheory
open scoped Topology BigOperators Interval Matrix

def compactKernel(u:ℝ):ℝ:=
    (Ioo lo hi).indicator (fun u=> -4/Real.pi*log (cos u)) u

theorem compact_support:Function.support compactKernel⊆Ioo lo hi:=by
  intro u hu
  by_contra h
  exact hu (Set.indicator_of_notMem h _)

theorem integral_compact_kernel(g:ℝ→ℝ)(t:ℝ):
    (∫u:ℝ,compactKernel u*g (t+u))=smear g t:=by
  have le:lo≤hi:=by unfold lo hi;linarith [Real.pi_pos]
  have E:(fun u=>compactKernel u*g (t+u))=
      (Ioo lo hi).indicator (fun u=> (-4/Real.pi)*(log (cos u)*g (t+u))) :=by
    funext u
    unfold compactKernel
    by_cases h:u∈Ioo lo hi <;>simp [h, mul_assoc]
  rw [E,integral_indicator measurableSet_Ioo,integral_const_mul]
  unfold smear
  rw [intervalIntegral.integral_of_le le,integral_Ioc_eq_integral_Ioo]

def rhoX (ρ:ℝ):ℝ:=sin ρ^2

theorem actual_rho_jet (ρ:ℝ):
    HasDerivAt rhoX (2*sin ρ*cos ρ) ρ:=by
  unfold rhoX
  convert (hasDerivAt_sin ρ).pow 2 using 1 <;>norm_num <;>ring

def rhoVelocity (ρ dt dρ:ℝ)(angle:Fin 3→ℝ):Fin 5→ℝ:=
    Fin.cons dt (Fin.cons (deriv rhoX ρ*dρ) angle)

theorem actual_rho_norm {L ρ:ℝ}(Lp:0<L)(p:0<ρ)(q:ρ<Real.pi/2)
    (dt dr:ℝ)(angle:Fin 3→ℝ):
    rhoVelocity ρ dt dr angle ⬝ᵥ
      (compactMetric L (rhoX ρ) *ᵥ rhoVelocity ρ dt dr angle)=
    L^2/cos ρ^2*(-dt^2+dr^2+sin ρ^2*∑i:Fin 3,angle i^2):=by
  have sp:0<sin ρ:=sin_pos_of_pos_of_lt_pi p (lt_trans q (by linarith [Real.pi_pos]))
  have cp:0<cos ρ:=cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],q⟩
  have E:1-rhoX ρ=cos ρ^2:=by unfold rhoX;linarith [sin_sq_add_cos_sq ρ]
  simp only [compactMetric,dotProduct,Matrix.mulVec_diagonal]
  simp [dotProduct,Fin.sum_univ_succ,Fin.sum_univ_three,rhoVelocity,compactDiag,
    (actual_rho_jet ρ).deriv,E,rhoX]
  rw [show 1-sin ρ^2=cos ρ^2 by simpa [rhoX] using E]
  field_simp [sp.ne',cp.ne']
  ring

theorem causal_radial_bound {L ρ:ℝ}(Lp:0<L)(p:0<ρ)(q:ρ<Real.pi/2)
    (dr:ℝ)(angle:Fin 3→ℝ)
    (h:rhoVelocity ρ 1 dr angle ⬝ᵥ (compactMetric L (rhoX ρ)*ᵥrhoVelocity ρ 1 dr angle)≤0):
    |dr|≤1:=by
  rw [actual_rho_norm Lp p q] at h
  have c:0<cos ρ:=cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],q⟩
  have a:0<L^2/cos ρ^2:=by positivity
  have H:-(1:ℝ)^2+dr^2+sin ρ^2*∑i:Fin 3,angle i^2≤0:=nonpos_of_mul_nonpos_right h a
  have B:0≤sin ρ^2*(∑i:Fin 3,angle i^2):=by positivity
  apply abs_le.mpr
  constructor <;>nlinarith

theorem actual_light_rho {L ρ:ℝ}(Lp:0<L)(p:0<ρ)(q:ρ<Real.pi/2):
    rhoVelocity ρ 1 1 0 ⬝ᵥ (compactMetric L (rhoX ρ)*ᵥrhoVelocity ρ 1 1 0)=0:=by
  rw [actual_rho_norm Lp p q]
  simp

/-- Under the true dimensionless-time parametrization, a regular
causal curve from a center endpoint to a boundary endpoint cannot
arrive in less than π/2. The endpoint curve is assumed continuous;
the actual interior radial derivative and metric norm are required. -/
theorem center_to_boundary_causal_time {L a b:ℝ}(Lp:0<L)(ab:a<b)
    (ρ d:ℝ→ℝ)(angle:ℝ→Fin 3→ℝ)
    (C:ContinuousOn ρ (Icc a b))(left:ρ a=0)(right:ρ b=Real.pi/2)
    (P:∀t∈Ioo a b,0<ρ t ∧ ρ t<Real.pi/2)
    (D:∀t∈Ioo a b,HasDerivAt ρ (d t) t)
    (H:∀t∈Ioo a b,rhoVelocity (ρ t) 1 (d t) (angle t) ⬝ᵥ
      (compactMetric L (rhoX (ρ t))*ᵥrhoVelocity (ρ t) 1 (d t) (angle t))≤0):
    Real.pi/2≤b-a:=by
  obtain ⟨t,ht,F⟩:=exists_hasDerivAt_eq_slope ρ d ab C D
  have K:=causal_radial_bound Lp (P t ht).1 (P t ht).2 (d t) (angle t) (H t ht)
  rw [F,right,left,sub_zero,abs_of_nonneg (div_nonneg (by positivity) (sub_pos.mpr ab).le)] at K
  simpa using (div_le_iff₀ (sub_pos.mpr ab)).mp K

#print axioms compact_support
#print axioms integral_compact_kernel
#print axioms actual_rho_norm
#print axioms actual_light_rho
#print axioms center_to_boundary_causal_time
end AdS5CFT4.Moduli.GlobalKG.HKLL
