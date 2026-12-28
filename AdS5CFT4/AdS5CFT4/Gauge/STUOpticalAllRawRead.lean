import AdS5CFT4.Gauge.STUOpticalAllUVData
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Filter Set AdS5CFT4.Moduli.STU
open STURCurrentMode
open scoped Topology
theorem log_subtraction_mul{f J:ℝ→ℂ}{d c R:ℂ}(F:HasDerivAt f d 0)(F0:f 0=1)
    (L:Tendsto (fun u=>J u-Real.log u • c) (𝓝[>] (0:ℝ)) (𝓝 R)):
    Tendsto (fun u=>f u*J u-Real.log u • c) (𝓝[>] (0:ℝ)) (𝓝 R):=by
  have S:=F.tendsto_slope_zero_right
  simp only [zero_add,F0] at S
  have TL:Tendsto (fun t:ℝ=>t*Real.log t) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa [Real.rpow_one,mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have K:=TL.smul (S.mul_const c)
  simp only [zero_smul] at K
  have E:Tendsto (fun u=>Real.log u • ((f u-1)*c)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    apply K.congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht:0<t)
    change (t*Real.log t) • ((t⁻¹ • (f t-1))*c)=Real.log t • ((f t-1)*c)
    simp only [Complex.real_smul]
    push_cast
    field_simp [ofReal_ne_zero.mpr ht.ne'] <;>ring
  have B:Tendsto f (𝓝[>] (0:ℝ)) (𝓝 1):=by rw [←F0];exact F.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have U:=(B.mul L).add E
  simp only [one_mul,add_zero] at U
  apply U.congr
  intro u
  change f u*(J u-Real.log u • c)+Real.log u • ((f u-1)*c)=f u*J u-Real.log u • c
  simp only [Complex.real_smul];ring
theorem optical_actual_ef_finite{Q:Charge}{h:ℝ}{s:ℂ}(m:EFMode Q h s)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(D:OpticalUVData (canonical m hp qp temp))(i:Fin 3):
    Tendsto (fun u=>efMomentum Q h s m.a m.da u i-Real.log u • (s^2*D.src i)) (𝓝[>] (0:ℝ)) (𝓝 (D.resp i)):=by
  let f:=fun u=> (multiplier Q h s u)⁻¹
  have P:=((T_jet hp qp temp (y:=0) ⟨le_rfl,zero_lt_one⟩).ofReal_comp.const_mul (-s)).cexp
  have F:DifferentiableAt ℝ (multiplier Q h s) 0:=P.differentiableAt
  have G:DifferentiableAt ℝ f 0:=F.inv (multiplier_nonzero Q h s 0)
  have f0:f 0=1:=by simp [f,multiplier,T0]
  have H:=log_subtraction_mul G.hasDerivAt f0 (D.momentumLimit i)
  apply H.congr
  intro u
  change (multiplier Q h s u)⁻¹*(multiplier Q h s u*efMomentum Q h s m.a m.da u i)-Real.log u • (s^2*D.src i)=_
  rw [←mul_assoc,inv_mul_cancel₀ (multiplier_nonzero Q h s u),one_mul]
#print axioms log_subtraction_mul
#print axioms optical_actual_ef_finite
end AdS5CFT4.Gauge.STUOpticalAll
