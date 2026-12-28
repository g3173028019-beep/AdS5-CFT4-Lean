import AdS5CFT4.Gauge.TensorStaticFiniteResponse
import AdS5CFT4.Gauge.TensorMomentumUnits
import AdS5CFT4.Gauge.HotShearFlux
/-! Physical static curvature transport readout from the actual
normalized finite-p field. The outward areal derivative gives the
negative of the compactified canonical current. Twice the positive
canonical K² coefficient equals η/(πT) in the classical black brane;
the CFT correlator identification is the standard external dictionary. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum.Static
open Real Complex Set Filter
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open AdS5CFT4.Gauge.TensorMomentum
open AdS5CFT4.Moduli.Black
open AdS5CFT4.Gauge.HotShear (area)
open scoped Topology
theorem static_counter_exact {e:ℂ} {p:ℝ} (E:e^2=(p:ℂ)) (s:ℝ):
    staticSubtracted p s=staticCurrent p s-counterC e s:=by
  unfold staticSubtracted counterC alphaC betaC
  rw [show e^4=(e^2)^2 by ring,E];ring
def arealStatic (H p r:ℝ):ℂ:=staticField p (H/r)
def outwardStatic (L H G p s:ℝ):ℂ:=
    (area L (H/s):ℂ)*(lapse L H (H/s):ℂ)*deriv (arealStatic H p) (H/s)/(16*Real.pi*G:ℝ)
theorem outward_static_exact {L H G p s:ℝ} (l:0<L) (b:0<H) (g:0<G) (hp:p∈Icc (0:ℝ) 1) (hs:s∈exterior):
    outwardStatic L H G p s=-(spectralPrefactor L H G:ℂ)*staticCurrent p s:=by
  have z:H/s≠0:=div_ne_zero b.ne' hs.1.ne'
  have E:H/(H/s)=s:=by field_simp [b.ne',hs.1.ne']
  have A:HasDerivAt (fun r:ℝ=>H/r) (-H/(H/s)^2) (H/s):=by
    apply ((hasDerivAt_const (H/s) H).fun_div (hasDerivAt_id' (H/s)) z).congr_deriv
    simp
  have D:=((static_field_d hp hs).scomp_of_eq (H/s) A E.symm).deriv
  have V:deriv (arealStatic H p) (H/s)=(-((s:ℂ)^2)/(H:ℂ))*((s^3/black s:ℝ)*staticCurrent p s):=by
    change deriv (arealStatic H p) (H/s)=_ at D
    rw [D,Complex.real_smul]
    push_cast;field_simp [ofReal_ne_zero.mpr b.ne',ofReal_ne_zero.mpr hs.1.ne'] <;>ring
  unfold outwardStatic;rw [V];unfold spectralPrefactor area lapse black
  have fC:1-(s:ℂ)^4≠0:=by
    exact_mod_cast (bpos ⟨hs.1.le,hs.2⟩).ne'
  push_cast
  field_simp [fC,ofReal_ne_zero.mpr l.ne',ofReal_ne_zero.mpr b.ne',ofReal_ne_zero.mpr g.ne',
    ofReal_ne_zero.mpr hs.1.ne',ofReal_ne_zero.mpr (bpos ⟨hs.1.le,hs.2⟩).ne',ofReal_ne_zero.mpr Real.pi_ne_zero] <;>ring
theorem physical_static_slope {L H G:ℝ} (l:0<L) (b:0<H) (g:0<G):
    Tendsto (fun K:ℝ=>2*(spectralPrefactor L H G:ℂ)*staticResponse ((K*L^2/H)^2)/(K:ℂ)^2)
      (𝓝[>] (0:ℝ)) (𝓝 ((H^2/(16*Real.pi*G*L):ℝ):ℂ)):=by
  let c:ℝ:=L^2/H
  have c0:0<c:=by unfold c;positivity
  have Q:Tendsto (fun K:ℝ=>(K*c)^2) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have X:Tendsto (fun K:ℝ=>K) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [zero_mul,zero_pow (by norm_num:2≠0)] using (X.mul_const c).pow 2
    · filter_upwards [self_mem_nhdsWithin] with K (h:0<K)
      change 0<(K*c)^2
      exact pow_pos (mul_pos h c0) _
  have A:=static_response_slope.comp Q
  have V:2*(spectralPrefactor L H G:ℂ)*(c:ℂ)^2*(1/2)=((H^2/(16*Real.pi*G*L):ℝ):ℂ):=by
    unfold spectralPrefactor c;push_cast
    field_simp [ofReal_ne_zero.mpr l.ne',ofReal_ne_zero.mpr b.ne',ofReal_ne_zero.mpr g.ne',ofReal_ne_zero.mpr Real.pi_ne_zero] <;>ring
  have B:=A.const_mul (2*(spectralPrefactor L H G:ℂ)*(c:ℂ)^2)
  rw [V] at B
  apply B.congr'
  filter_upwards [self_mem_nhdsWithin] with K (h:0<K)
  change 2*(spectralPrefactor L H G:ℂ)*(c:ℂ)^2*(staticResponse ((K*c)^2)/(((K*c)^2:ℝ):ℂ))=
    2*(spectralPrefactor L H G:ℂ)*staticResponse ((K*L^2/H)^2)/(K:ℂ)^2
  rw [show K*c=K*L^2/H by unfold c;ring]
  unfold c;push_cast
  field_simp [ofReal_ne_zero.mpr h.ne',ofReal_ne_zero.mpr c0.ne',ofReal_ne_zero.mpr l.ne',ofReal_ne_zero.mpr b.ne'] <;>ring
theorem curvature_viscosity_relation {L H G T η:ℝ} (l:0<L) (b:0<H) (g:0<G)
    (temperature:T=H/(Real.pi*L^2)) (eta:η=area L H/(16*Real.pi*G)):
    H^2/(16*Real.pi*G*L)=η/(Real.pi*T):=by
  rw [eta,temperature];unfold area
  field_simp [l.ne',b.ne',g.ne',Real.pi_ne_zero] <;>ring
#print axioms outward_static_exact
#print axioms physical_static_slope
#print axioms curvature_viscosity_relation
end AdS5CFT4.Gauge.TensorMomentum.Static
