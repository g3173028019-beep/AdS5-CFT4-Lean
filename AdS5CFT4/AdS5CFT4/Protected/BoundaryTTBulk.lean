import AdS5CFT4.Gauge.ShearSpectralVacuumLog
import AdS5CFT4.Gauge.ShearSpectralAction
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Selected TT dynamical boundary gravity: independently
checked canonical vacuum graviton U=q²z²K₂(qz)/2 and its true
relative UV logarithm are reused from Gauge, not rederived as
a scalar fitted to a desired kernel. Here close actual on-shell
work with the literal cutoff source, physical q⁴ rescaling,
and relative finite local subtraction at nonzero μ. The
already checked reduced tensor EH/GHY normalization is the
physical input κ₅=L³/(16πG₅), with source second variation
removing one half. -/
noncomputable section
namespace AdS5CFT4.Protected.BoundaryTT
open Real MeasureTheory Filter Set
open AdS5CFT4.Gauge.ShearSpectral AdS4CFT3.DistantDiskFLM.DiracBessel
open scoped Topology

def work(x:ℝ):ℝ:=U x*vacuumFlux x
def physicalEnergy(q z:ℝ):ℝ:=q^2*(U (q*z)^2+V (q*z)^2)/z^3
lemma actual_work_jet{x:ℝ}(hx:0<x):HasDerivAt work (w0 x*energy x) x:=by
  convert ((vacuum_wave hx).1.mul (vacuumFlux_d hx)) using 1
  · rfl
  · unfold energy vacuumFlux;ring
lemma vacuum_IR_U:Tendsto U atTop (𝓝 0):=by
  change Tendsto (fun x:ℝ=>x^2*bessel 2 x/2) atTop (𝓝 0)
  simpa using (IR_K 2 2).div_const 2
lemma vacuum_IR_flux:Tendsto vacuumFlux atTop (𝓝 0):=by
  have H:=(IR_K 0 1).mul tendsto_inv_atTop_zero
  have J:Tendsto (fun x:ℝ=> -(1/2:ℝ)*(bessel 1 x)*x⁻¹) atTop (𝓝 0):=by
    simpa [mul_assoc] using H.const_mul (-(1/2:ℝ))
  apply J.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  unfold vacuumFlux w0 V;field_simp [hx.ne']
lemma actual_work_IR:Tendsto work atTop (𝓝 0):=by
  change Tendsto (fun x=>U x*vacuumFlux x) atTop (𝓝 0)
  simpa using vacuum_IR_U.mul vacuum_IR_flux

theorem actual_vacuum_action{x:ℝ}(hx:0<x):(∫r in Ioi x,w0 r*energy r)= -work x:=by
  have J:=integral_Ioi_of_hasDerivAt_of_nonneg (a:=x) (actual_work_jet hx).continuousAt.continuousWithinAt
    (fun r hr=>actual_work_jet (lt_trans hx hr))
    (fun r hr=>by
      have R:0<r:=lt_trans hx hr
      unfold w0 energy;positivity)
    actual_work_IR
  simpa using J
lemma actual_energy_scale{q ε:ℝ}(hq:0<q)(hε:0<ε):
    (∫z in Ioi ε,physicalEnergy q z)=q^4*(∫x in Ioi (q*ε),w0 x*energy x):=by
  have H:(∫z in Ioi ε,physicalEnergy q z)=q^5*(∫z in Ioi ε,w0 (q*z)*energy (q*z)):=by
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with z hz
    have Z:0<z:=lt_trans hε hz
    unfold physicalEnergy w0 energy;field_simp [hq.ne',Z.ne']
  rw [H,integral_comp_mul_left_Ioi (fun x=>w0 x*energy x) ε hq,smul_eq_mul]
  field_simp [hq.ne']

def subWork(x:ℝ):ℝ:= -work x-1/(2*x^2)
def contactCorrection(x:ℝ):ℝ:=(1-U x)*vacuumFlux x
lemma subWork_split(x:ℝ):subWork x=running x+contactCorrection x:=by unfold subWork running contactCorrection work;ring
lemma flux_weight_UV:Tendsto (fun x:ℝ=>x^2*vacuumFlux x) (𝓝[>] 0) (𝓝 (-(1/2:ℝ))):=by
  have H:Tendsto (fun x:ℝ=>x*bessel 1 x) (𝓝[>] 0) (𝓝 1):=by simpa [Gamma_one] using UV_coefficient (ν:=1) (by norm_num)
  have J:=H.const_mul (-(1/2:ℝ))
  apply (show Tendsto (fun x:ℝ=> -(1/2:ℝ)*(x*bessel 1 x)) (𝓝[>] 0) (𝓝 (-(1/2:ℝ))) by simpa using J).congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with x hx
  have X:0<x:=hx
  unfold vacuumFlux w0 V;field_simp [X.ne']
lemma contact_UV:Tendsto contactCorrection (𝓝[>] 0) (𝓝 (-(1/8:ℝ))):=by
  have H:=scale_slope.mul flux_weight_UV
  have J:Tendsto (fun x:ℝ=>logSlope x*(x^2*vacuumFlux x)) (𝓝[>] 0) (𝓝 (-(1/8:ℝ))):=by convert H using 1 <;>norm_num
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with x hx
  have X:0<x:=hx
  unfold logSlope contactCorrection;field_simp [X.ne']
lemma scale_zero{q:ℝ}(hq:0<q):Tendsto (fun ε:ℝ=>q*ε) (𝓝[>] 0) (𝓝[>] 0):=by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨by simpa using ((tendsto_id : Tendsto (fun ε:ℝ=>ε) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds).const_mul q,
    by filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with ε hε using mul_pos hq hε⟩
lemma relative_running{q μ:ℝ}(hq:0<q)(hμ:0<μ):
    Tendsto (fun ε:ℝ=>running (q*ε)-running (μ*ε)) (𝓝[>] 0) (𝓝 (log (q/μ)/4)):=by
  have H:=(log_ratio (Q:=q/μ) (div_pos hq hμ)).comp (scale_zero hμ)
  apply H.congr'
  exact Eventually.of_forall fun ε=>by dsimp only [Function.comp_apply];congr 2 <;>field_simp [hμ.ne']
theorem actual_relative_work{q μ:ℝ}(hq:0<q)(hμ:0<μ):
    Tendsto (fun ε:ℝ=>subWork (q*ε)-subWork (μ*ε)) (𝓝[>] 0) (𝓝 (log (q/μ)/4)):=by
  have H:=relative_running hq hμ
  have J:=(contact_UV.comp (scale_zero hq)).sub (contact_UV.comp (scale_zero hμ))
  have K:=H.add J
  convert K using 1
  · funext ε;simp only [Function.comp_apply,subWork_split];ring
  · ring

def κ(L G:ℝ):ℝ:=L^3/(16*π*G)
def cTT(L G:ℝ):ℝ:=κ L G/4
def relativeBulkAction(L G μ q ε:ℝ):ℝ:=κ L G*q^4/2*(subWork (q*ε)-subWork (μ*ε))
lemma actual_relative_action_limit(L G μ q:ℝ)(hμ:0<μ)(hq:0<q):
    Tendsto (relativeBulkAction L G μ q) (𝓝[>] 0) (𝓝 (q^4/2*cTT L G*log (q/μ))):=by
  have H:=(actual_relative_work hq hμ).const_mul (κ L G*q^4/2)
  convert H using 1
  · rfl
  · unfold cTT;ring
#print axioms actual_vacuum_action
#print axioms actual_energy_scale
#print axioms actual_relative_work
#print axioms actual_relative_action_limit
end AdS5CFT4.Protected.BoundaryTT
