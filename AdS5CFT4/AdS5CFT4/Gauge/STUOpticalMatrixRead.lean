import AdS5CFT4.Gauge.STUOpticalMatrixDC
import AdS5CFT4.Gauge.STUOpticalMatrixMetric
/-! Absolute physical boundary current work includes the metric-shift
piece, required by the original Einstein constraint. This term
vanishes at the UV after fixing zero metric source, without any
assumption about a frequency matching family. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUOptical
open Real Complex Filter Set Matrix AdS5CFT4.Moduli.STU
open scoped Topology BigOperators ComplexConjugate
def shiftPower(P:Params)(s:ℂ)(a:CV)(u:ℝ):ℝ:=
  (∑i:I,conj (rawA P s (seed P s a) u i)*
    (2*sqrt (horizonM P.Q P.h)*b P i:ℝ)*shift P s a u).im
theorem shiftPower_uv(P:Params)(s:ℂ)(a:CV):
    Tendsto (shiftPower P s a) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have C:Continuous (shiftPower P s a):=by
    unfold shiftPower
    apply continuous_im.comp
    apply continuous_finsetSum
    intro i _
    exact ((continuous_conj.comp (rawA_cont P s (seed P s a) i)).mul continuous_const).mul (shift_cont P s a)
  simpa [shiftPower,shift_zero] using (C.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
theorem original_shift_flux(P:Params)(s:ℂ)(a:CV){u:ℝ}(hu:0<u):
    shiftPower P s a u=
      (∑i:I,conj (rawA P s (seed P s a) u i)*
        (STUIncoherent.density P.Q (horizonM P.Q P.h) (P.h/u) i:ℂ)*shift P s a u).im:=by
  unfold shiftPower b
  apply congrArg Complex.im
  apply Finset.sum_congr rfl
  intro i _
  rw [(STUIncoherent.physical_coefficients (horizonM_pos P.hp P.qp) (div_pos P.hp hu) P.qp i).1]
def boundaryWork(P:Params)(G:ℝ)(a:Vec)(ω:ℝ)(hs:Volterra.good (input P) (freq ω))(u:ℝ):ℝ:=
  (-power (P:=P) (actualMode P hs (complexSource a)) u+shiftPower P (freq ω) (complexSource a) u)/(16*π*G*ω)
theorem actual_boundary_work(P:Params){G:ℝ}(gp:0<G)(a:Vec){ω:ℝ}(wn:ω≠0)
    (hs:Volterra.good (input P) (freq ω))(H:IsUnit (Volterra.source (input P) (freq ω))):
    Tendsto (boundaryWork P G a ω hs) (𝓝[>] (0:ℝ)) (𝓝 (dcRead P G a ω)):=by
  have A:=physical_flux_value P gp a wn hs H
  have B: Tendsto (fun u=>shiftPower P (freq ω) (complexSource a) u/(16*π*G*ω))
      (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa using (shiftPower_uv P (freq ω) (complexSource a)).div_const (16*π*G*ω)
  unfold boundaryWork
  simpa only [add_div,add_zero] using A.add B
theorem actual_regular_matrix(P:Params){G:ℝ}(gp:0<G)(a:Vec):
    ∀ᶠ ω:ℝ in 𝓝[≠] 0,
      ∃hs:Volterra.good (input P) (freq ω),
      Tendsto (boundaryWork P G a ω hs) (𝓝[>] (0:ℝ)) (𝓝 (dcRead P G a ω)):=by
  filter_upwards [(near_frequency P).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with ω H w
  exact ⟨H.1,actual_boundary_work P gp a w H.1 H.2⟩
theorem actual_measured_dc_matrix(P:Params)(G:ℝ)(a:Vec):
    Tendsto (dcRead P G a) (𝓝[≠] (0:ℝ))
      (𝓝 (∑i:I,∑j:I,a i*STUIncoherent.regular P.Q G P.h i j*a j)):=by
  rw [STUIncoherent.absorption_is_matrix]
  exact (actual_dc_limit P G a).mono_left nhdsWithin_le_nhds
#print axioms actual_boundary_work
#print axioms actual_regular_matrix
#print axioms actual_measured_dc_matrix
end AdS5CFT4.Gauge.STUOptical
