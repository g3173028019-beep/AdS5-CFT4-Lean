import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic
/-! Actual scalar angular Laplacian in the round metric
dθ²+sin²θ dφ²+cos²θ g(S^q). A selected highest-weight real harmonic
has real profile sin^kθ cos(kφ), independent of spectator sphere
coordinates. The volume weight sinθ cos^qθ comes from this metric. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.Angular
open Real Filter
open scoped Topology
def volumeWeight(q θ:ℝ):ℝ:=sin θ*cos θ^q
def radialMode(k θ:ℝ):ℝ:=sin θ^k
def phaseMode(k φ:ℝ):ℝ:=cos (k*φ)
def actualSphereLap(q k θ φ:ℝ):ℝ:=
 (deriv (fun t=>volumeWeight q t*deriv (radialMode k) t) θ)/(volumeWeight q θ)*phaseMode k φ+
 radialMode k θ/(sin θ)^2*deriv (deriv (phaseMode k)) φ
lemma psin (k:ℝ){θ:ℝ}(hs:0<sin θ):
 HasDerivAt (fun t=>sin t^k) (k*sin θ^(k-1)*cos θ) θ:=by
 convert (hasDerivAt_sin θ).rpow_const (p:=k) (Or.inl hs.ne') using 1 <;>ring
lemma pcos (k:ℝ){θ:ℝ}(hc:0<cos θ):
 HasDerivAt (fun t=>cos t^k) (-k*cos θ^(k-1)*sin θ) θ:=by
 convert (hasDerivAt_cos θ).rpow_const (p:=k) (Or.inl hc.ne') using 1 <;>ring
lemma radial_weighted(q k θ:ℝ)(hs:0<sin θ)(hc:0<cos θ):
 volumeWeight q θ*deriv (radialMode k) θ=k*sin θ^k*cos θ^(q+1):=by
 rw [volumeWeight,show deriv (radialMode k) θ=_ from (psin k hs).deriv]
 have h₁:sin θ*sin θ^(k-1)=sin θ^k:=by rw [mul_comm,←rpow_add_one hs.ne'];congr 1;ring
 have h₂:cos θ^q*cos θ=cos θ^(q+1):=(rpow_add_one hc.ne' q).symm
 calc _=k*(sin θ*sin θ^(k-1))*(cos θ^q*cos θ):=by ring
      _=_:=by rw [h₁,h₂]
lemma angular_read(q k θ:ℝ)(hs:0<sin θ)(hc:0<cos θ):
 deriv (fun t=>volumeWeight q t*deriv (radialMode k) t) θ=
 k*(k*sin θ^(k-1)*cos θ^(q+2)-(q+1)*sin θ^(k+1)*cos θ^q):=by
 have s:∀ᶠ t in 𝓝 θ,0<sin t:=continuous_sin.continuousAt.eventually (lt_mem_nhds hs)
 have c:∀ᶠ t in 𝓝 θ,0<cos t:=continuous_cos.continuousAt.eventually (lt_mem_nhds hc)
 have e:(fun t=>volumeWeight q t*deriv (radialMode k) t)=ᶠ[𝓝 θ] (fun t=>k*sin t^k*cos t^(q+1)):=by
  filter_upwards [s,c] with t ht hu using radial_weighted q k t ht hu
 rw [e.deriv_eq]
 have D:=((psin k hs).mul (pcos (q+1) hc)).const_mul k
 change HasDerivAt (fun t=>k*(sin t^k*cos t^(q+1))) _ θ at D
 rw [show (fun t=>k*sin t^k*cos t^(q+1))=fun t=>k*(sin t^k*cos t^(q+1)) by funext;ring,D.deriv]
 have h₁:cos θ*cos θ^(q+1)=cos θ^(q+2):=by rw [mul_comm,←rpow_add_one hc.ne'];congr 1;ring
 have h₂:sin θ^k*sin θ=sin θ^(k+1):=(rpow_add_one hs.ne' k).symm
 rw [show q+1-1=q by ring]
 calc _=k*(k*sin θ^(k-1)*(cos θ*cos θ^(q+1))-(q+1)*(sin θ^k*sin θ)*cos θ^q):=by ring
      _=_:=by rw [h₁,h₂]
lemma phase_derivative(k φ:ℝ):HasDerivAt (phaseMode k) (-k*sin (k*φ)) φ:=by
 unfold phaseMode
 convert (((hasDerivAt_id' φ).const_mul k).cos) using 1 <;> simp <;>ring
lemma phase_second(k φ:ℝ):deriv (deriv (phaseMode k)) φ= -k^2*phaseMode k φ:=by
 have h:deriv (phaseMode k)=fun t=>-k*sin (k*t):=funext fun t=>(phase_derivative k t).deriv
 rw [h]
 have D:=(((hasDerivAt_id' φ).const_mul k).sin).const_mul (-k)
 rw [show (fun t=>-k*sin (k*t))=(fun t=>-k*sin (k*t)) from rfl,D.deriv]
 unfold phaseMode;ring
theorem actual_laplacian(q k θ φ:ℝ)(hs:0<sin θ)(hc:0<cos θ):
 actualSphereLap q k θ φ= -k*(k+q+1)*radialMode k θ*phaseMode k φ:=by
 rw [actualSphereLap,angular_read q k θ hs hc,phase_second]
 unfold volumeWeight radialMode
 have h₁:sin θ^(k-1)*sin θ=sin θ^k:=by rw [←rpow_add_one hs.ne'];congr 1;ring
 have h₂:sin θ^(k+1)=sin θ^k*sin θ:=(rpow_add_one hs.ne' k)
 have h₃:cos θ^(q+2)=cos θ^q*cos θ^2:=by rw [rpow_add hc, rpow_two]
 have hq:k*(k*sin θ^(k-1)*cos θ^(q+2)-(q+1)*sin θ^(k+1)*cos θ^q)/(sin θ*cos θ^q)=
   k*(k*sin θ^k*cos θ^2/sin θ^2-(q+1)*sin θ^k):=by
   rw [h₂,h₃]
   calc _=k*(k*sin θ^(k-1)*cos θ^2/sin θ-(q+1)*sin θ^k):=by
         field_simp [hs.ne',(rpow_pos_of_pos hc q).ne'] <;> ring
    _=_:=by rw [←h₁];field_simp [hs.ne'] <;>ring
 rw [hq,cos_sq']
 field_simp [hs.ne'] <;>ring

end AdS5CFT4.Protected.KK.Angular
#print axioms AdS5CFT4.Protected.KK.Angular.actual_laplacian
