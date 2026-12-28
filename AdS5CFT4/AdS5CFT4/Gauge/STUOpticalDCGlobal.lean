import AdS5CFT4.Gauge.STUOpticalDCMatch
import AdS5CFT4.Gauge.STUOpticalZeroDrude
import AdS5CFT4.Gauge.STUOpticalMatrixRead
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open STURCurrentMode AdS5CFT4.Gauge.FuchsTaylor
open scoped Topology BigOperators ComplexConjugate

def realOpticalResponse(P:STUOptical.Params)(ω:ℝ):End CVec:=
  if w:ω≠0 then (actual_optical_real_boundary P.hp P.qp P.temp w).choose else zeroReadCLM P.Q

theorem actual_real_optical_read(P:STUOptical.Params){ω:ℝ}(wn:ω≠0):
    Tendsto (actualOpticalResponse P.hp P.qp P.temp) (𝓝[{s:ℂ|0<s.re}] (STUOptical.freq ω)) (𝓝 (realOpticalResponse P ω))∧
    ∀j:CVec,∃c:CVec,∃U:Ingoing P.Q P.h (STUOptical.freq ω) c,∃D:OpticalUVData (allCanonical U P.hp P.qp P.temp),D.src=j∧D.resp=realOpticalResponse P ω j∧(j≠0→c≠0):=by
  unfold realOpticalResponse
  rw [dif_pos wn]
  exact (actual_optical_real_boundary P.hp P.qp P.temp wn).choose_spec

def actualRealRegular(P:STUOptical.Params)(G:ℝ)(a:STUOptical.Vec)(ω:ℝ):ℝ:=
  -(∑i:Fin 3,conj (STUOptical.complexSource a i)*(realOpticalResponse P ω (STUOptical.complexSource a)) i).im/(16*Real.pi*G*ω)

theorem actual_global_regular_dc(P:STUOptical.Params){G:ℝ}(gp:0<G)(a:STUOptical.Vec):
    Tendsto (actualRealRegular P G a) (𝓝[≠] (0:ℝ))
      (𝓝 (∑i:Fin 3,∑j:Fin 3,a i*STUIncoherent.regular P.Q G P.h i j*a j)):=by
  apply (STUOptical.actual_measured_dc_matrix P G a).congr'
  filter_upwards [(STUOptical.near_frequency P).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with ω H w
  have wn:ω≠0:=w
  obtain ⟨c,U,D,S,E,N⟩:=(actual_real_optical_read P wn).2 (STUOptical.complexSource a)
  have R:=actual_same_family_dc_value P gp wn H.1 H.2 a U D S
  rw [S,E] at R
  exact R.symm
#print axioms actual_real_optical_read
#print axioms actual_global_regular_dc
end AdS5CFT4.Gauge.STUOpticalAll
