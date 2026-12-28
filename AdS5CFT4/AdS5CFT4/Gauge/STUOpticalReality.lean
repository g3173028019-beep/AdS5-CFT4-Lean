import AdS5CFT4.Gauge.STUOpticalRealityMode
import AdS5CFT4.Gauge.STUOpticalAllRawRead
import AdS5CFT4.Gauge.STUOpticalHoloGlobal
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open STURCurrentMode
open scoped Topology ComplexConjugate

theorem opt_conj_actual_uv{Q:Charge}{h:ℝ}{s:ℂ}{c:CVec}(U:Ingoing Q h s c)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)
    (D:OpticalUVData (allCanonical U hp qp temp))(E:OpticalUVData (allCanonical (optConjIngoing U hp qp temp) hp qp temp)):
    E.src=optConjV D.src∧E.resp=optConjV D.resp:=by
  let V:=optConjIngoing U hp qp temp
  let m:=ingoingEF U hp qp temp
  let n:=ingoingEF V hp qp temp
  have S:E.src=optConjV D.src:=by
    funext i
    exact tendsto_nhds_unique (optical_actual_ef_source n hp qp temp E i)
      (Complex.continuous_conj.continuousAt.tendsto.comp (optical_actual_ef_source m hp qp temp D i))
  refine ⟨S,?_⟩
  funext i
  have T:Tendsto (fun u=>efMomentum Q h (conj s) n.a n.da u i-Real.log u • ((conj s)^2*E.src i))
      (𝓝[>] (0:ℝ)) (𝓝 (conj (D.resp i))):=by
    apply (Complex.continuous_conj.continuousAt.tendsto.comp (optical_actual_ef_finite m hp qp temp D i)).congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u hu
    have J:efMomentum Q h (conj s) n.a n.da u i=conj (efMomentum Q h s m.a m.da u i):=by
      change (K Q h u i:ℂ)*optEFda Q h (conj s) (V.state u) u i-conj s*(α Q h u i:ℂ)*(V.state u).1 i=
        conj ((K Q h u i:ℂ)*optEFda Q h s (U.state u) u i-s*(α Q h u i:ℂ)*(U.state u).1 i)
      rw [opt_momentum_read hp qp temp hu (conj s) (V.state u) i,opt_momentum_read hp qp temp hu s (U.state u) i]
      rfl
    rw [J,S]
    simp [optConjV,Complex.real_smul]
  exact tendsto_nhds_unique (optical_actual_ef_finite n hp qp temp E i) T

theorem actual_optical_reality{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re)(j:CVec):
    actualOpticalResponse hp qp temp (conj s) (optConjV j)=optConjV (actualOpticalResponse hp qp temp s j):=by
  obtain ⟨c,U,D,S,R⟩:=actualOpticalResponse_read hp qp temp hs j
  let V:=optConjIngoing U hp qp temp
  obtain ⟨E⟩:=actual_optical_uv_data (allCanonical V hp qp temp) hp qp temp
  have C:=opt_conj_actual_uv U hp qp temp D E
  have t:0<(conj s).re:=by simpa only [Complex.conj_re] using hs
  obtain ⟨d,W,F,FS,FR⟩:=actualOpticalResponse_read hp qp temp t (optConjV j)
  have H:E.src=F.src:=by rw [C.1,S,FS]
  have G:=optical_data_response_eq V W hp qp temp t E F H
  rw [C.2,R,FR] at G
  exact G.symm
#print axioms opt_conj_actual_uv
#print axioms actual_optical_reality
end AdS5CFT4.Gauge.STUOpticalAll
