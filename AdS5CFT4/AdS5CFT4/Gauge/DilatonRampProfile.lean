import AdS5CFT4.Gauge.VaidyaKGEquation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-! Homogeneous slow marginal dilaton driving on a neutral black D3
background in unit radius L=1. For a constant infinitesimal ∂vφ=ε,
solve actual original massless wave equation with horizon regularity
and UV source εv. This is the first-gradient test-field solution of
the driven system (cf. arXiv:0806.0006), not full heating backreaction. -/
noncomputable section
namespace AdS5CFT4.Gauge.DilatonRamp
open Real Filter Set
open AdS5CFT4.Gauge
open scoped Topology
def V(H r:ℝ):ℝ:= -(r^2+H*r+H^2)/(r*(r+H)*(r^2+H^2))
def profile(H r:ℝ):ℝ:=(log (1+H/r)/2+log (1+(H/r)^2)/4+arctan (H/r)/2)/H
def field(H ε v r:ℝ):ℝ:=ε*(v+profile H r)
def a(H ε v r:ℝ):ℝ:=ε
def b(H ε v r:ℝ):ℝ:=ε*V H r
theorem actual_profile_jet {H r:ℝ}(hp:0<H)(rp:0<r):
    HasDerivAt (profile H) (V H r) r:=by
  have X:HasDerivAt (fun u:ℝ=>H/u) (-H/r^2) r:=by
    convert (hasDerivAt_id' r).inv rp.ne' |>.const_mul H using 1
    · ext u;rw [Pi.inv_apply];ring
    · ring
  have A:=X.const_add 1
  have B:HasDerivAt (fun u=>1+(H/u)^2) (2*(H/r)*(-H/r^2)) r:=by
    convert (X.fun_pow 2).const_add 1 using 1
    norm_num
  have J:=A.log (by positivity)
  have K:=B.log (by positivity)
  have Q:=X.arctan
  unfold profile V
  apply ((((J.div_const 2).add (K.div_const 4)).add (Q.div_const 2)).div_const H).congr_deriv
  field_simp [hp.ne',rp.ne',show 1+H/r≠0 by positivity,show 1+(H/r)^2≠0 by positivity]
  <;>ring
theorem actual_field_derivatives {H r:ℝ}(hp:0<H)(rp:0<r)(ε v:ℝ):
    HasDerivAt (fun t=>field H ε t r) ε v∧
    HasDerivAt (field H ε v) (ε*V H r) r:=by
  unfold field
  refine ⟨?_,?_⟩
  · simpa using ((hasDerivAt_id' v).add_const (profile H r)).const_mul ε
  · exact ((actual_profile_jet hp rp).const_add v).const_mul ε
theorem actual_flux_factor {H r:ℝ}(hp:0<H)(rp:0<r):
    r^3*(1+Vaidya.f 1 (H^4) r*V H r)=H^3:=by
  unfold Vaidya.f V
  field_simp [rp.ne',show r+H≠0 by positivity,show r^2+H^2≠0 by positivity]
  <;>ring
theorem actual_radial_momentum {H r:ℝ}(hp:0<H)(rp:0<r)(ε v:ℝ):
    VaidyaKG.momentumR 1 (H^4) r (a H ε v r) (b H ε v r)= -ε*H^3:=by
  unfold VaidyaKG.momentumR VaidyaKG.weight a b
  have E:=actual_flux_factor hp rp
  norm_num
  linear_combination ε*E
theorem actual_regular_homeq {H r:ℝ}(hp:0<H)(rp:0<r)(ε v:ℝ):
    VaidyaKG.rawEL 1 0 0 (fun _=>H^4) (field H ε) (a H ε) (b H ε) v r=0:=by
  unfold VaidyaKG.rawEL VaidyaKG.force VaidyaKG.massTerm
  have R:deriv (fun u=>VaidyaKG.momentumR 1 (H^4) u (a H ε v u) (b H ε v u)) r=0:=by
    have C:HasDerivAt (fun _ :ℝ=> -ε*H^3) 0 r:=hasDerivAt_const _ _
    apply HasDerivAt.deriv
    exact C.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds rp] with u h
      exact actual_radial_momentum hp h ε v)
  rw [R]
  simp [b,deriv_const]
theorem UV_profile(H:ℝ):Tendsto (profile H) atTop (𝓝 0):=by
  have Q:Tendsto (fun r:ℝ=>H/r) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul H
  let F:=fun x:ℝ=>(log (1+x)/2+log (1+x^2)/4+arctan x/2)/H
  have A:ContinuousAt F 0:=by unfold F;fun_prop (disch:=norm_num)
  have E:=A.tendsto.comp Q
  have F0:F 0=0:=by simp [F]
  rw [F0] at E
  exact E
theorem horizon_profile {H:ℝ}(hp:0<H):
    profile H H=(3*log 2/4+π/8)/H∧V H H= -3/(4*H^2):=by
  unfold profile V
  rw [div_self hp.ne']
  norm_num [arctan_one]
  constructor
  · ring
  · field_simp [hp.ne'];ring
#print axioms actual_profile_jet
#print axioms actual_regular_homeq
#print axioms UV_profile
end AdS5CFT4.Gauge.DilatonRamp
