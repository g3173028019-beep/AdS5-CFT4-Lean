import AdS5CFT4.Gauge.HoloFamilyPolynomial
import AdS5CFT4.Gauge.STUOpticalAllHorizon
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set AdS5CFT4.Moduli.STU
open STURCurrentMode AdS5CFT4.Gauge.FuchsTaylor AdS5CFT4.Gauge.HoloFamily
theorem opt_hor_coeff_poly(Q:Charge)(h u:ℝ)(s:ℂ):optHorCoeff Q h s u=poly2 (fun z=>optHorCoeff Q h z u) s:=by
  apply Prod.ext
  · funext j i;fin_cases j <;>simp [poly2,optHorCoeff,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv] <;>ring <;>simp
  · simp [poly2,optHorCoeff,smul_eq_mul] <;>ring <;>simp
theorem opt_uv_coeff_poly(Q:Charge)(h u:ℝ)(s:ℂ):optUVCoeff Q h s u=poly2 (fun z=>optUVCoeff Q h z u) s:=by
  apply Prod.ext
  · funext j i;fin_cases j <;>simp [poly2,optUVCoeff,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv] <;>ring <;>simp
  · simp [poly2,optUVCoeff,smul_eq_mul] <;>ring <;>simp
theorem optical_poly_map(Q:Charge)(f:ℂ→OCoeff)(s:ℂ):opticalOp Q (poly2 f s)=poly2 (fun z=>opticalOp Q (f z)) s:=by
  change opticalCoeffL Q (poly2 f s)=poly2 (fun z=>opticalCoeffL Q (f z)) s
  simp [poly2]
theorem opt_hor_op_poly(Q:Charge)(h x:ℝ)(s:ℂ):optHorOp Q h s x=poly2 (fun z=>optHorOp Q h z x) s:=by
  unfold optHorOp
  rw [opt_hor_coeff_poly,optical_poly_map]
theorem opt_uv_op_poly(Q:Charge)(h u:ℝ)(s:ℂ):optUVOp Q h s u=poly2 (fun z=>optUVOp Q h z u) s:=by
  unfold optUVOp
  rw [opt_uv_coeff_poly,optical_poly_map]
variable {K V:Set ℂ}[CompactSpace K]
def holoHor(VK:V⊆K)(Q:Charge)(h x:ℝ):Holo K V (End OState):=polyLift VK (optHorOp Q h) x
def holoUV(VK:V⊆K)(Q:Charge)(h u:ℝ):Holo K V (End OState):=polyLift VK (optUVOp Q h) u
def holoEF(VK:V⊆K)(Q:Charge)(h u:ℝ):Holo K V (End OState):=(-(1-u)⁻¹:ℝ) • holoHor VK Q h (1-u)
theorem holo_hor_read(VK:V⊆K)(Q:Charge)(h x:ℝ)(q:K):(holoHor VK Q h x).1 q=optHorOp Q h (q:ℂ) x:=
  (polyLift_read VK _ x q).trans (opt_hor_op_poly Q h x _).symm
theorem holo_uv_read(VK:V⊆K)(Q:Charge)(h u:ℝ)(q:K):(holoUV VK Q h u).1 q=optUVOp Q h (q:ℂ) u:=
  (polyLift_read VK _ u q).trans (opt_uv_op_poly Q h u _).symm
theorem holo_ef_read(VK:V⊆K)(Q:Charge)(h u:ℝ)(q:K):(holoEF VK Q h u).1 q=optEFOperator Q h (q:ℂ) u:=by
  change (-(1-u)⁻¹:ℝ) • (holoHor VK Q h (1-u)).1 q=_
  rw [holo_hor_read,optHorOp,show 1-(1-u)=u by ring];rfl
theorem opt_hor_analytic_at{Q:Charge}{h x:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)
    (hx:x∈Ico (0:ℝ) 1)(s:ℂ):AnalyticAt ℝ (optHorOp Q h s) x:=by
  have H:=optical_op_analytic Q (opt_hor_coeff_analytic hp qp temp (u:=1-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩ s)
  have C:AnalyticAt ℝ (fun t:ℝ=>1-t) x:=by fun_prop
  exact H.comp C
theorem holo_hor_analytic(VK:V⊆K){Q:Charge}{h x:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)
    (hx:x∈Ico (0:ℝ) 1):AnalyticAt ℝ (holoHor VK Q h) x:=
  polyLift_analytic VK (opt_hor_analytic_at hp qp temp hx 0) (opt_hor_analytic_at hp qp temp hx 1) (opt_hor_analytic_at hp qp temp hx (-1))
theorem holo_uv_analytic(VK:V⊆K){Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h):AnalyticAt ℝ (holoUV VK Q h) 0:=
  polyLift_analytic VK (opt_uv_analytic hp qp temp 0) (opt_uv_analytic hp qp temp 1) (opt_uv_analytic hp qp temp (-1))
theorem holo_ef_cont(VK:V⊆K){Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h):ContinuousOn (holoEF VK Q h) exterior:=by
  intro u hu
  have U:1-u∈Ico (0:ℝ) 1:=⟨by linarith [hu.2],by linarith [hu.1]⟩
  have H:AnalyticAt ℝ (fun t=>holoHor VK Q h (1-t)) u:=(holo_hor_analytic VK hp qp temp U).comp (by fun_prop)
  have C:AnalyticAt ℝ (fun t:ℝ=> -(1-t)⁻¹) u:=by have B:=sub_ne_zero.mpr hu.2.ne';fun_prop (disch:=assumption)
  exact (C.smul H).continuousAt.continuousWithinAt
def holoHorSeed(VK:V⊆K)(Q:Charge)(h:ℝ)(c:CVec):Holo K V OState:=
  holoPower VK 0 (c,0)+holoPower VK 1 (0,fun i=> -(α Q h 1 i:ℂ)*c i)
theorem holo_seed_read(VK:V⊆K)(Q:Charge)(h:ℝ)(c:CVec)(q:K):(holoHorSeed VK Q h c).1 q=optHorSeed Q h (q:ℂ) c:=by
  change (q:ℂ)^0 • ((c,0):OState)+(q:ℂ)^1 • ((0,fun i=> -(α Q h 1 i:ℂ)*c i):OState)=_
  apply Prod.ext <;>funext i <;>simp [optHorSeed,Pi.smul_apply,smul_eq_mul] <;>ring <;>simp
#print axioms opt_hor_op_poly
#print axioms holo_hor_analytic
#print axioms holo_uv_analytic
end AdS5CFT4.Gauge.STUOpticalAll
