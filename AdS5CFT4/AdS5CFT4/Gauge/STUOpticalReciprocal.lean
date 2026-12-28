import AdS5CFT4.Gauge.STUOpticalReciprocalFlux
import AdS5CFT4.Gauge.STUOpticalRealUVRate
import AdS5CFT4.Gauge.STUOpticalHoloGlobal
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open STURCurrentMode
open scoped Topology BigOperators

theorem opt_ef_pair_uv{Q:Charge}{h:ℝ}{s:ℂ}(m n:EFMode Q h s)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(D:OpticalUVData (canonical m hp qp temp))(E:OpticalUVData (canonical n hp qp temp)):
    Tendsto (optEFPair m n) (𝓝[>] (0:ℝ)) (𝓝 (∑i:Fin 3,(D.src i*E.resp i-D.resp i*E.src i))) :=by
  have C (i:Fin 3):Tendsto (fun u=>m.a u i*efMomentum Q h s n.a n.da u i-efMomentum Q h s m.a m.da u i*n.a u i)
      (𝓝[>] (0:ℝ)) (𝓝 (D.src i*E.resp i-D.resp i*E.src i)):=by
    have A:=((optical_actual_ef_source m hp qp temp D i).mul (optical_actual_ef_finite n hp qp temp E i)).sub
      ((optical_actual_ef_finite m hp qp temp D i).mul (optical_actual_ef_source n hp qp temp E i))
    have B:=((opt_ef_uv_source_log_rate m hp qp temp D i).mul_const (s^2*E.src i)).sub
      ((opt_ef_uv_source_log_rate n hp qp temp E i).const_mul (s^2*D.src i))
    simp only [zero_mul,mul_zero,sub_zero] at B
    have F:=A.add B
    simp only [add_zero] at F
    apply F.congr
    intro u
    change (m.a u i*(efMomentum Q h s n.a n.da u i-Real.log u • (s^2*E.src i))-
      (efMomentum Q h s m.a m.da u i-Real.log u • (s^2*D.src i))*n.a u i)+
      (Real.log u • (m.a u i-D.src i)*(s^2*E.src i)-(s^2*D.src i)*(Real.log u • (n.a u i-E.src i)))=_
    simp only [Complex.real_smul]
    ring
  have E:=((C 0).add (C 1)).add (C 2)
  convert E using 1
  · unfold optEFPair;funext u;simp [Fin.sum_univ_three] <;>ring
  · congr 1;norm_num [Fin.sum_univ_three] <;>ring

theorem actual_optical_reciprocity{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re)(j k:CVec):
    (∑i:Fin 3,j i*(actualOpticalResponse hp qp temp s k) i)=∑i:Fin 3,(actualOpticalResponse hp qp temp s j) i*k i:=by
  obtain ⟨c,U,D,S,R⟩:=actualOpticalResponse_read hp qp temp hs j
  obtain ⟨d,V,E,T,P⟩:=actualOpticalResponse_read hp qp temp hs k
  let m:=ingoingEF U hp qp temp
  let n:=ingoingEF V hp qp temp
  have L:=opt_ef_pair_uv m n hp qp temp D E
  have M:Tendsto (optEFPair m n) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u hu
    exact (opt_ingoing_pair_zero U V hp qp temp hs hu).symm
  have Z:=tendsto_nhds_unique L M
  rw [S,R,T,P] at Z
  exact sub_eq_zero.mp (by simpa only [Finset.sum_sub_distrib] using Z)
#print axioms opt_ef_pair_uv
#print axioms actual_optical_reciprocity
end AdS5CFT4.Gauge.STUOpticalAll
