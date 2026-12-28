import AdS5CFT4.Gauge.RCurrentOPEBessel
import AdS5CFT4.Protected.BoundaryPhotonRenormalized
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
/-! Electric-flux edge mode on a product normal polar cone
dr²+r²dτ² times a compact entangling surface. Supply a genuine
normalized scalar harmonic eigenvalue q²>0, not an arbitrary
q-dependent integration measure. For Aτ=φ(r)Y the original Maxwell
action reduces to the same already checked scalar Bessel radial
action as the vacuum AdS5 transverse Maxwell mode, by dimensionally
different actual metric/curl contractions. -/
noncomputable section
namespace AdS5CFT4.Gauge.EdgeFlux
open Real Matrix Finset Set Filter MeasureTheory
open scoped Topology BigOperators
open AdS5CFT4.Protected.BoundaryPhoton
open AdS5CFT4.Gauge.RCurrentOPE (profile_matches slope_matches P)
open AdS4CFT3.DistantDiskFLM.DiracBessel (bessel_positive)

abbrev Ix:=Fin 4
def metric(r:ℝ):Matrix Ix Ix ℝ:=diagonal fun i=>if i=1 then r^2 else 1
def inverse(r:ℝ):Matrix Ix Ix ℝ:=diagonal fun i=>if i=1 then 1/r^2 else 1
def volume(r:ℝ):ℝ:=sqrt ((metric r).det)
theorem actual_geometry {r:ℝ}(hr:0<r):
    metric r*inverse r=1 ∧ volume r=r:=by
  constructor
  · rw [metric,inverse,diagonal_mul_diagonal]
    ext i j
    by_cases E:i=j
    · subst j;fin_cases i <;>norm_num [Matrix.one_apply,hr.ne'] <;>field_simp [hr.ne']
    · simp [E,Matrix.one_apply]
  · rw [volume,metric,det_diagonal]
    norm_num [Fin.prod_univ_succ,sqrt_sq hr.le]
def dA(p Y:ℝ)(dY:Fin 2→ℝ)(j:Ix)(φ:ℝ):ℝ:=
  if j=0 then p*Y else if j=1 then 0 else if j=2 then φ*dY 0 else φ*dY 1
def curl(p Y:ℝ)(dY:Fin 2→ℝ)(φ:ℝ)(i j:Ix):ℝ:=
  (if j=1 then dA p Y dY i φ else 0)-(if i=1 then dA p Y dY j φ else 0)
def density(r p Y:ℝ)(dY:Fin 2→ℝ)(φ:ℝ):ℝ:=
  volume r/4*∑ i:Ix,∑ j:Ix,inverse r i i*inverse r j j*(curl p Y dY φ i j)^2
theorem actual_maxwell_density {r:ℝ}(hr:0<r)(p Y φ:ℝ)(dY:Fin 2→ℝ):
    density r p Y dY φ=(p^2*Y^2+φ^2*((dY 0)^2+(dY 1)^2))/(2*r):=by
  unfold density
  rw [(actual_geometry hr).2]
  norm_num [Fin.sum_univ_succ,inverse,curl,dA]
  field_simp [hr.ne'];ring

/-- Angular mode contraction of the actual separated Maxwell
density uses the two normalized harmonic moments, 1 and q². -/
theorem angular_readout {r q:ℝ}(hr:0<r)(p φ:ℝ){Ω:Type*}[MeasurableSpace Ω]
    (μ:Measure Ω)(Y:Ω→ℝ)(dY:Ω→Fin 2→ℝ)
    (MY:Integrable (fun i=>(Y i)^2) μ)
    (MD:Integrable (fun i=>(dY i 0)^2+(dY i 1)^2) μ)
    (mass:∫i,(Y i)^2 ∂μ=1)
    (grad:∫i,(dY i 0)^2+(dY i 1)^2 ∂μ=q^2):
    (∫i,density r p (Y i) (dY i) φ ∂μ)=(p^2+q^2*φ^2)/(2*r):=by
  simp_rw [actual_maxwell_density hr]
  rw [integral_div,integral_add (MY.const_mul _) (MD.const_mul _),integral_const_mul,
    integral_const_mul,mass,grad,mul_one]
  ring

def unitFlux(q r:ℝ):ℝ:= -slope q r/r
theorem true_flux_pos {q r:ℝ}(hq:0<q)(hr:0<r):
    0<unitFlux q r:=by
  unfold unitFlux
  rw [slope_matches hq hr]
  have P:=bessel_positive (mul_pos hq hr) 0
  simp only [neg_mul,neg_neg];positivity
theorem true_profile_pos {q r:ℝ}(hq:0<q)(hr:0<r):0<profile q r:=by
  rw [profile_matches hq hr];unfold P
  have H:=bessel_positive (mul_pos hq hr) 1
  positivity

def amplitude(q ε E:ℝ):ℝ:=E/unitFlux q ε
def edgeAction(β q ε E:ℝ):ℝ:=β/2*(amplitude q ε E)^2*(∫r in Ioi ε,energy q r)
theorem actual_flux_obligation {q ε:ℝ}(hq:0<q)(hε:0<ε)(E:ℝ):
    -(amplitude q ε E*slope q ε)/ε=E:=by
  have P:=true_flux_pos hq hε
  unfold amplitude
  field_simp [P.ne',hε.ne']
  unfold unitFlux
  field_simp [hε.ne']
theorem on_shell_edge_action {q ε:ℝ}(hq:0<q)(hε:0<ε)(β E:ℝ):
    edgeAction β q ε E=β*E^2*profile q ε/(2*unitFlux q ε):=by
  have P:=true_flux_pos hq hε
  rw [edgeAction,actual_on_shell_radial hq hε]
  have E0:-boundaryFlux q ε=profile q ε*unitFlux q ε:=by unfold boundaryFlux unitFlux;ring
  rw [E0];unfold amplitude;field_simp [P.ne']

/-- Actual K0 logarithmic coefficient, reusing the independent
Schwinger integral renormalization already kernel checked. -/
theorem true_flux_log {q:ℝ}(hq:0<q):
    Tendsto (fun ε=>unitFlux q ε/(q^2*(-log ε))) (𝓝[>] 0) (𝓝 1):=by
  have L:=actual_unit_renormalized 1 1 q (by norm_num) hq
  have L':Tendsto (fun ε=>bareKernel 1 q ε+log ε) (𝓝[>] 0)
      (𝓝 (log (1/q)+log 2+finiteC)):=by
    have J:=L.add_const (log 2+finiteC)
    simp only [one_mul] at J
    rw [add_assoc]
    apply J.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    unfold unitRenorm counter;rw [mul_one];ring
  have N:Tendsto (fun ε:ℝ=>-log ε) (𝓝[>] 0) atTop:=tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
  have Q:=L'.div_atTop N
  have H:=Q.const_add (1:ℝ)
  have V:Tendsto (fun ε:ℝ=>1+(bareKernel 1 q ε+log ε)/(-log ε)) (𝓝[>] 0) (𝓝 1):=by simpa using H
  apply V.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with ε hε h1
  have logN:log ε≠0:=(log_neg hε h1).ne
  unfold bareKernel unitFlux
  have hz:0<ε:=hε
  field_simp [hq.ne',hz.ne',logN] <;>ring
theorem actual_brickwall_limit {q:ℝ}(hq:0<q)(β E:ℝ):
    Tendsto (fun ε=>edgeAction β q ε E*(-log ε)) (𝓝[>] 0) (𝓝 (β*E^2/(2*q^2))):=by
  have A:=actual_unit_boundary hq
  have F:=true_flux_log hq
  have J:=(A.const_mul (β*E^2/(2*q^2))).div F one_ne_zero
  have H:Tendsto (fun ε=>(β*E^2/(2*q^2))*profile q ε/(unitFlux q ε/(q^2*(-log ε))))
      (𝓝[>] 0) (𝓝 (β*E^2/(2*q^2))):=by convert J using 1 <;>norm_num
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with ε hε h1
  rw [on_shell_edge_action hq hε]
  field_simp [(true_flux_pos hq hε).ne',hq.ne',(log_neg hε h1).ne']

/-- After taking the selected leading brick-wall quadratic action
with L=log(1/ε)>0, the true Gaussian integral scales as +√λ=q.
This is an independent finite-mode statement. -/
def limitingAction(β q L E:ℝ):ℝ:=β*E^2/(2*q^2*L)
theorem actual_gaussian {β q L:ℝ}(hβ:0<β)(hq:0<q)(hL:0<L):
    (∫ E:ℝ,exp (-limitingAction β q L E))=q*sqrt (2*π*L/β):=by
  have Q:(fun E:ℝ=>exp (-limitingAction β q L E))=(fun E:ℝ=>exp (-(β/(2*q^2*L))*E^2)):=by
    funext E;unfold limitingAction;congr 1;ring
  rw [Q,integral_gaussian]
  have E:π/(β/(2*q^2*L))=q^2*(2*π*L/β):=by field_simp [hβ.ne',hq.ne',hL.ne']
  rw [E,sqrt_mul (sq_nonneg q),sqrt_sq hq.le]
#print axioms actual_maxwell_density
#print axioms actual_flux_obligation
#print axioms actual_brickwall_limit
#print axioms actual_gaussian
end AdS5CFT4.Gauge.EdgeFlux
