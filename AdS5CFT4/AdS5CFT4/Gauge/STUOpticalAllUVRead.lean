import AdS5CFT4.Gauge.STUOpticalAllOperators
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set AdS5CFT4.Moduli.STU
open STURCurrentMode AdS5CFT4.Gauge.FuchsTaylor
theorem opt_uv_residue(Q:Charge)(h:ℝ)(hp:0<h)(s:ℂ)(v:OState):
    optUVOp Q h s 0 v=(0,fun i=>s^2*v.1 i):=by
  rw [optUVOp,optical_op_read]
  apply Prod.ext
  · funext i;simp [optUVCoeff,opticalApply]
  · funext i
    simp [optUVCoeff,opticalApply,αbar_zero,black_zero,ofReal_ne_zero.mpr hp.ne']
theorem opt_uv_nilpotent(Q:Charge)(h:ℝ)(hp:0<h)(s:ℂ)(v:OState):
    optUVOp Q h s 0 (optUVOp Q h s 0 v)=0:=by
  rw [opt_uv_residue Q h hp s,opt_uv_residue Q h hp s]
  apply Prod.ext <;>funext i <;>simp [Pi.zero_apply]
theorem opt_uv_rows{Q:Charge}{h u:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(hu:u∈exterior)(s:ℂ)(v:OState)(i:Fin 3):
    (optUVOp Q h s u v).1 i=(u:ℝ) • ((K Q h u i:ℂ)⁻¹*v.2 i)∧
    (optUVOp Q h s u v).2 i=(u:ℝ) • ((W Q h u i:ℂ)*s^2*v.1 i+(mass Q h u:ℂ)*(sqrt (Q i):ℂ)*overlapC Q v.1):=by
  rw [optUVOp,optical_op_read]
  have A0:(α Q h u i:ℂ)≠0:=ofReal_ne_zero.mpr (optAlpha_pos hp qp hu.1 i).ne'
  have B0:(black Q h u:ℂ)≠0:=ofReal_ne_zero.mpr (black_positive hp qp temp ⟨hu.1.le,hu.2⟩).ne'
  have U0:(u:ℂ)≠0:=ofReal_ne_zero.mpr hu.1.ne'
  have A:(αbar Q h u i:ℂ)=(u:ℂ)*(α Q h u i:ℂ):=by exact_mod_cast (αbar_actual Q h hu.1.ne' i).symm
  constructor <;>simp [optUVCoeff,opticalApply,A,Complex.real_smul,K,STURCurrentMode.W] <;>push_cast <;>field_simp [A0,B0,U0] <;>ring
theorem opt_canonical_uv_ode{Q:Charge}{h:ℝ}{s:ℂ}(m:Canonical Q h s)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){u:ℝ}(hu:u∈exterior):
    HasDerivAt (fun t=>(m.U t,m.J t)) ((u⁻¹:ℝ) • optUVOp Q h s u (m.U u,m.J u)) u:=by
  have A:=hasDerivAt_pi.mpr (m.uJet u hu)
  have B:=hasDerivAt_pi.mpr (m.jJet u hu)
  apply (A.prodMk B).congr_deriv
  apply Prod.ext <;>funext i
  · change (K Q h u i:ℂ)⁻¹*m.J u i=(u⁻¹:ℝ) • (optUVOp Q h s u (m.U u,m.J u)).1 i
    rw [(opt_uv_rows hp qp temp hu s _ i).1,smul_smul,inv_mul_cancel₀ hu.1.ne',one_smul]
  · change (W Q h u i:ℂ)*s^2*m.U u i+(mass Q h u:ℂ)*(sqrt (Q i):ℂ)*overlapC Q (m.U u)=
      (u⁻¹:ℝ) • (optUVOp Q h s u (m.U u,m.J u)).2 i
    rw [(opt_uv_rows hp qp temp hu s _ i).2,smul_smul,inv_mul_cancel₀ hu.1.ne',one_smul]
#print axioms opt_uv_nilpotent
#print axioms opt_canonical_uv_ode
end AdS5CFT4.Gauge.STUOpticalAll
