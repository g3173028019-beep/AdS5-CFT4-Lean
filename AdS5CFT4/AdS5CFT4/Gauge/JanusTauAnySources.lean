import AdS5CFT4.Gauge.JanusTauJumpOnto
import AdS5CFT4.Gauge.JanusTauEquation
import AdS5CFT4.Gauge.JanusTauEndpointGeometry
/-! Actual existence for arbitrary distinct or identical positive
upper-half-plane endpoints at classical two-derivative order.
The signed seed jump is available by compact integral IVT; the
vertical case is treated independently without a zero circle radius.
Each constructed source profile satisfies the original coupled scalar
equations and actual full Einstein rows in the same exact warp.
-/
noncomputable section
namespace AdS5CFT4.Gauge.JanusTau
open AdS5CFT4.Protected.DilatonJanus Real Set Filter
open AdS5CFT4.Moduli.RGWall.Ix
open scoped Topology
def goodFields(B:Branch)(a p:ℝ→ℝ)(l r:UpperPoint):Prop:=
  (∀u z:ℝ,0<z→
    scalarLap B.A a u z+2*deriv p u*deriv a u=0 ∧
    scalarLap B.A p u z-exp (2*p u)*(deriv a u)^2=0 ∧
    (∀i j:I,ricci B.A u z i j+4*metric (B.A u) z i j=
      (gradR (deriv p u) i*gradR (deriv p u) j+
        exp (2*p u)*gradR (deriv a u) i*gradR (deriv a u) j)/2)) ∧
  Tendsto a atBot (𝓝 l.a) ∧ Tendsto a atTop (𝓝 r.a) ∧
  Tendsto (fun u=>exp (-p u)) atBot (𝓝 l.b) ∧ Tendsto (fun u=>exp (-p u)) atTop (𝓝 r.b)
theorem arbitrary_nonvertical_sources(l r:UpperPoint)(hn:l.a≠r.a):
    ∃B a p,goodFields B a p l r:=by
  obtain ⟨B,hj⟩:=arbitrary_jump (pointRapid (circleCenter l r) r-pointRapid (circleCenter l r) l)
  obtain ⟨h,R,s0,hR,LA,RA,LP,RP⟩:=sources_given_jump B l r hn hj
  refine ⟨B,fullAxion B h R s0,fullPhi B R s0,?_,LA,RA,LP,RP⟩
  intro u z hz
  rw [(full_axion_jet B h R s0 u).deriv,(full_phi_jet B hR s0 u).deriv]
  exact ⟨actual_axion_EOM B h R s0 u z hz,actual_dilaton_EOM B hR s0 u z hz,actual_full_Einstein B hR s0 u z hz⟩

def verticalPhi(B:Branch)(s0 u:ℝ):ℝ:= -(B.phi u+s0)
theorem vertical_phi_jet(B:Branch)(s0 u:ℝ):
    HasDerivAt (verticalPhi B s0) (-B.pp u) u:=((B.phi_jet u).add_const s0).neg
theorem vertical_source_solution(l r:UpperPoint)(hn:l.a=r.a):
    ∃B a p,goodFields B a p l r:=by
  obtain ⟨B,hj⟩:=arbitrary_jump (log r.b-log l.b)
  let s0:=log l.b-B.scalar (-B.radius)
  let p:=verticalPhi B s0
  let a:=fun _:ℝ=>l.a
  have pD:deriv p=(fun u=> -B.pp u):=funext (fun u=>(vertical_phi_jet B s0 u).deriv)
  have aD:deriv a=(fun _=>0):=by funext u;exact deriv_const u l.a
  refine ⟨B,a,p,?_,?_,?_,?_,?_⟩
  · intro u z hz
    rw [pD,aD,actual_scalar_lap (B.A_jet u) hz,actual_scalar_lap (B.A_jet u) hz]
    simp_rw [pD,aD]
    have J:=((B.phi_second u).neg).deriv
    change deriv (fun t=> -B.pp t) u= _ at J
    rw [J]
    simp only [Pi.zero_apply,deriv_const,mul_zero,zero_mul,zero_add,zero_pow,OfNat.ofNat_ne_zero,
      sub_zero,neg_mul,neg_neg]
    constructor
    · trivial
    · constructor
      · first | ring | trivial
      · intro i j
        rw [B.genuine_subcritical_Einstein u z hz]
        cases i<;>cases j<;>simp [gradR] <;>ring
  · exact tendsto_const_nhds
  · simpa [a,hn] using (tendsto_const_nhds (f:=atTop) (x:=r.a))
  · have L:=B.end_sources.2.add_const s0
    have E:B.scalar (-B.radius)+s0=log l.b:=by unfold s0;ring
    rw [E] at L
    have K:=Real.continuous_exp.continuousAt.tendsto.comp L
    simpa [p,verticalPhi,Function.comp_def,exp_log l.pos] using K
  · have L:=B.end_sources.1.add_const s0
    have E:B.scalar B.radius+s0=log r.b:=by unfold s0;unfold Branch.jump at hj;linarith
    rw [E] at L
    have K:=Real.continuous_exp.continuousAt.tendsto.comp L
    simpa [p,verticalPhi,Function.comp_def,exp_log r.pos] using K

theorem arbitrary_Janus_tau_sources(l r:UpperPoint):
    ∃B a p,goodFields B a p l r:=by
  by_cases h:l.a=r.a
  · exact vertical_source_solution l r h
  · exact arbitrary_nonvertical_sources l r h
#print axioms arbitrary_nonvertical_sources
#print axioms vertical_source_solution
#print axioms arbitrary_Janus_tau_sources
end AdS5CFT4.Gauge.JanusTau
