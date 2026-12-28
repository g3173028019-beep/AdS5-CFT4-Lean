import AdS5CFT4.Gauge.STUOpticalAllUVRead
import AdS5CFT4.Gauge.OpticalOpenLinear
import AdS5CFT4.Gauge.FuchsNilpotentModes
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open STURCurrentMode AdS5CFT4.Gauge.FuchsTaylor
open scoped Topology BigOperators ComplexConjugate
structure OpticalUVData{Q:Charge}{h:ℝ}{s:ℂ}(m:Canonical Q h s) where
  src : CVec
  resp : CVec
  sourceLimit : ∀i:Fin 3,Tendsto (fun u=>m.U u i) (𝓝[>] (0:ℝ)) (𝓝 (src i))
  momentumLimit : ∀i:Fin 3,Tendsto (fun u=>m.J u i-Real.log u • (s^2*src i)) (𝓝[>] (0:ℝ)) (𝓝 (resp i))
theorem actual_optical_uv_state{Q:Charge}{h:ℝ}{s:ℂ}(m:Canonical Q h s)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h):
    ∃c:OState,Tendsto (fun u:ℝ=>(m.U u,m.J u)-Real.log u • optUVOp Q h s 0 c) (𝓝[>] (0:ℝ)) (𝓝 c):=by
  let A:=optUVOp Q h s
  let N:=A 0
  let v:=fun u:ℝ=>(m.U u,m.J u)
  have N0:∀c:OState,N (N c)=0:=opt_uv_nilpotent Q h hp s
  obtain ⟨Y,dY,YA,Y0,δ,dp,J⟩:=actual_nilpotent_fundamental (opt_uv_analytic hp qp temp s) N0
  obtain ⟨η,ep,I⟩:=nilpotent_fundamental_near_unit YA Y0
  let d:=min 1 (min δ η)
  have d0:0<d:=lt_min one_pos (lt_min dp ep)
  have d1:d≤1:=min_le_left ..
  have dδ:d≤δ:=(min_le_right ..).trans (min_le_left ..)
  have dη:d≤η:=(min_le_right ..).trans (min_le_right ..)
  let r0:=d/2
  have R0:r0∈Ioo (0:ℝ) d:=⟨by unfold r0;positivity,by unfold r0;linarith⟩
  obtain ⟨c,EQ⟩:=nilpotent_mode_match Y N N0 (v r0) r0 (I r0 (by rw [Real.norm_eq_abs,abs_of_pos R0.1];exact R0.2.trans_le dη))
  let f:=nilpotentMode Y N c
  let B(t:ℝ):OState→L[ℝ]OState:=(t⁻¹:ℝ) • (A t).restrictScalars ℝ
  have C:ContinuousOn B (Ioo 0 d):=by
    intro t ht
    have H:=optical_op_analytic Q (opt_uv_coeff_analytic hp qp temp ⟨ht.1.le,ht.2.trans_le d1⟩ s)
    have R:=((ContinuousLinearMap.continuous_restrictScalars ℝ : Continuous (fun M:End OState=>M.restrictScalars ℝ)).continuousAt.comp H.continuousAt)
    exact ((continuousAt_inv₀ ht.1.ne').smul R).continuousWithinAt
  have F(t:ℝ)(ht:t∈Ioo 0 d):HasDerivAt f (B t (f t)) t:=by
    have E:=J t (by rw [Real.norm_eq_abs,abs_of_pos ht.1];exact ht.2.trans_le dδ)
    exact nilpotent_mode_jet N N0 c ht.1 E.1 E.2
  have V(t:ℝ)(ht:t∈Ioo 0 d):HasDerivAt v (B t (v t)) t:=
    opt_canonical_uv_ode m hp qp temp ⟨ht.1,ht.2.trans_le d1⟩
  have E:=AdS5CFT4.Gauge.CompactLinear.open_linear_unique C R0 v f V F EQ.symm
  have L:=nilpotent_mode_uv_limit YA Y0 N c
  refine ⟨c,?_⟩
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsGT d0] with t ht
  change f t-Real.log t • N c=v t-Real.log t • N c
  rw [E ht]
theorem actual_optical_uv_data{Q:Charge}{h:ℝ}{s:ℂ}(m:Canonical Q h s)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h):Nonempty (OpticalUVData m):=by
  obtain ⟨c,L⟩:=actual_optical_uv_state m hp qp temp
  rw [opt_uv_residue Q h hp s c] at L
  have U(i:Fin 3):Continuous (fun v:OState=>v.1 i):=(continuous_apply i).comp continuous_fst
  have J(i:Fin 3):Continuous (fun v:OState=>v.2 i):=(continuous_apply i).comp continuous_snd
  refine ⟨⟨c.1,c.2,?_,?_⟩⟩
  · intro i;simpa [Function.comp_def,Pi.sub_apply,Pi.smul_apply,Pi.zero_apply] using (U i).continuousAt.tendsto.comp L
  · intro i;simpa [Function.comp_def,Pi.sub_apply,Pi.smul_apply] using (J i).continuousAt.tendsto.comp L
theorem optical_uv_sourcefree_work{Q:Charge}{h:ℝ}{s:ℂ}{m:Canonical Q h s}(D:OpticalUVData m)(S:D.src=0):
    Tendsto (workC m) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have Wlim (i:Fin 3):Tendsto (fun u=>conj (m.U u i)*m.J u i) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have U:=D.sourceLimit i
    rw [S] at U
    have J:=D.momentumLimit i
    rw [S] at J
    simp only [Pi.zero_apply,mul_zero,smul_zero,sub_zero] at J
    simpa [S] using (Complex.continuous_conj.continuousAt.tendsto.comp U).mul J
  have R:=((Wlim 0).add (Wlim 1)).add (Wlim 2)
  simp only [add_zero] at R
  apply R.congr
  intro u;unfold workC;norm_num [Fin.sum_univ_three]
theorem optical_actual_ef_source{Q:Charge}{h:ℝ}{s:ℂ}(m:EFMode Q h s)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(D:OpticalUVData (canonical m hp qp temp))(i:Fin 3):
    Tendsto (fun u=>m.a u i) (𝓝[>] (0:ℝ)) (𝓝 (D.src i)):=by
  have L:=multiplier_uv hp qp temp s
  have C:=(D.sourceLimit i).div L one_ne_zero
  simp only [div_one] at C
  apply C.congr
  intro u
  change multiplier Q h s u*m.a u i/multiplier Q h s u=m.a u i
  field_simp [multiplier_nonzero Q h s u] <;>ring
#print axioms actual_optical_uv_state
#print axioms actual_optical_uv_data
#print axioms optical_actual_ef_source
end AdS5CFT4.Gauge.STUOpticalAll
