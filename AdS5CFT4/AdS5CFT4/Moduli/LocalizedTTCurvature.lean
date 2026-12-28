import AdS5CFT4.Moduli.LocalizedTTRoughRadial
/-! Actual radial-sectional Riemann components of the uniform Euclidean
black hole. With the radial index fixed, the only angular derivative
that might enter is ∂ₐΓʳᵣₐ, which is zero on the full round graph chart:
g_rr depends only on r and g_ra=0. No pure angular curvature is dropped
from the full tensor; here only Rʳ_{j r j} is needed. -/
noncomputable section
namespace AdS5CFT4.Moduli.Localized.GL
open Localized Localized.Ix Filter
open scoped BigOperators Topology

/-- The actual angular Γʳᵣₐ in the nonzero round chart, using its
literal surviving Christoffel term gʳʳ∂ₐg_rr/2. -/
def outerAngularGamma (u f:ℝ)(y:Ang 3)(i:Fin 3):ℝ:=
  f/2*deriv (fun t=>diagMetricFull u f (ypath y i t) r r) 0
theorem outerAngularGamma_zero (u f:ℝ)(y:Ang 3)(i:Fin 3):
    outerAngularGamma u f y i=0:=by
  simp [outerAngularGamma,diagMetricFull,diagMetric]
theorem radial_angular_gamma_jet (u f:ℝ)(y:Ang 3)(i j:Fin 3):
    HasDerivAt (fun t=>outerAngularGamma u f (ypath y i t) j) 0 0:=by
  have e:(fun t=>outerAngularGamma u f (ypath y i t) j)=(fun _=>0):=
    funext (fun t=>outerAngularGamma_zero u f _ j)
  rw [e];exact hasDerivAt_const _ _

def radialSection(F:ℝ→ℝ)(u:ℝ)(j:Idx):ℝ:=
  deriv (fun t=>diagConnection F t r j j) u -
    partialR j (fun t=>diagConnection F t r r j) u +
  sumIx (fun p=>diagConnection F u r r p*diagConnection F u p j j-
    diagConnection F u r j p*diagConnection F u p r j)

theorem radialSection_self(F:ℝ→ℝ)(u:ℝ):radialSection F u r=0:=by
  simp [radialSection,partialR,sumIx]

/-- Genuine principal radial connection derivatives, rather than
assigning independent jets. -/
theorem uniform_radial_conn_jet_time {L H u:ℝ}(lp:0<L)(hp:0<H)(hu:H<u):
    deriv (fun t=>diagConnection (Global.F L (Global.mass L H)) t r v v) u=
      -(Global.FD L (Global.mass L H) u^2+
        Global.F L (Global.mass L H) u*Global.FDD L (Global.mass L H) u)/2:=by
  let m:=Global.mass L H
  have e:(fun t=>diagConnection (Global.F L m) t r v v)=ᶠ[𝓝 u]
      (fun t=> -Global.F L m t*Global.FD L m t/2):=by
    filter_upwards [lt_mem_nhds hu] with t ht
    rw [uniform_static_connection lp hp ht]
    simp [diagSymbols,m]
  rw [e.deriv_eq]
  have h:=(((Global.dF L m (hp.trans hu)).neg.mul (Global.ddF L m (hp.trans hu))).div_const 2)
  have q:=h.deriv
  simp only [Pi.mul_apply,Pi.neg_apply] at q
  rw [q]
  ring
theorem uniform_radial_conn_jet_ang {L H u:ℝ}(lp:0<L)(hp:0<H)(hu:H<u)(i:Fin 3):
    deriv (fun t=>diagConnection (Global.F L (Global.mass L H)) t r (a i) (a i)) u=
      -(Global.FD L (Global.mass L H) u*u+Global.F L (Global.mass L H) u):=by
  let m:=Global.mass L H
  have e:(fun t=>diagConnection (Global.F L m) t r (a i) (a i))=ᶠ[𝓝 u]
      (fun t=> -Global.F L m t*t):=by
    filter_upwards [lt_mem_nhds hu] with t ht
    rw [uniform_static_connection lp hp ht]
    simp [diagSymbols,δ,m]
  rw [e.deriv_eq]
  have q:=((Global.dF L m (hp.trans hu)).neg.mul (hasDerivAt_id u)).deriv
  change deriv (fun t=> -Global.F L m t*t) u=_ at q
  simp only [Pi.neg_apply,id_eq] at q
  rw [q]
  ring

theorem uniform_radial_section_time {L H u:ℝ}(lp:0<L)(hp:0<H)(hu:H<u):
    radialSection (Global.F L (Global.mass L H)) u v=
      -Global.F L (Global.mass L H) u*Global.FDD L (Global.mass L H) u/2:=by
  unfold radialSection partialR
  rw [uniform_radial_conn_jet_time lp hp hu]
  simp only [uniform_static_connection lp hp hu]
  simp [sumIx,diagSymbols]
  field_simp [(exterior_lapse_pos lp hp hu).ne'];ring
theorem uniform_radial_section_ang {L H u:ℝ}(lp:0<L)(hp:0<H)(hu:H<u)(i:Fin 3):
    radialSection (Global.F L (Global.mass L H)) u (a i)=
      -Global.FD L (Global.mass L H) u*u/2:=by
  unfold radialSection partialR
  rw [uniform_radial_conn_jet_ang lp hp hu i]
  simp only [uniform_static_connection lp hp hu]
  simp [sumIx,diagSymbols,δ,ite_div,ite_mul,mul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq']
  field_simp [(exterior_lapse_pos lp hp hu).ne',(hp.trans hu).ne'];ring

def curvatureAction(F:ℝ→ℝ)(u A B C:ℝ):ℝ:=
  sumIx (fun j=>diagInverse u (F u) j j*radialSection F u j*component A B C j)
/-- Literal Rʳ_{j r j} h^{jj} in the mixed r-r equation. -/
theorem uniform_curvature_action {L H u:ℝ}(lp:0<L)(hp:0<H)(hu:H<u)(A B C:ℝ):
    curvatureAction (Global.F L (Global.mass L H)) u A B C=
      -Global.FDD L (Global.mass L H) u*A/2-
        3*Global.FD L (Global.mass L H) u*C/(2*u):=by
  unfold curvatureAction
  simp only [sumIx,radialSection_self,uniform_radial_section_time lp hp hu,
    uniform_radial_section_ang lp hp hu]
  simp [component,diagInverse,δ,Finset.sum_const]
  field_simp [(exterior_lapse_pos lp hp hu).ne',(hp.trans hu).ne'];ring

/-- The Einstein TT operator after subtracting the background Ricci
contribution, i.e. -∇²h - 2 Riem(h), in mixed radial component.
This is the differential expression, not a global GL eigenspace. -/
def radialEinsteinTT(F A B C:ℝ→ℝ)(u:ℝ):ℝ:=
  -rrRough F A B C u-2*curvatureAction F u (A u) (B u) (C u)
theorem actual_radial_EinsteinTT {L H u a' b' c' b'':ℝ}
    (lp:0<L)(hp:0<H)(hu:H<u){A B C:ℝ→ℝ}
    (dA:HasDerivAt A a' u)(dB:HasDerivAt B b' u)(dC:HasDerivAt C c' u)
    (db2:HasDerivAt (deriv B) b'' u):
    let F:=Global.F L (Global.mass L H)
    let f:=F u
    let f':=Global.FD L (Global.mass L H) u
    let f'':=Global.FDD L (Global.mass L H) u
    radialEinsteinTT F A B C u=
      -f*b''-(f'+3*f/u)*b'+f'^2/(2*f)*(B u-A u)+6*f/u^2*(B u-C u)+
      f''*A u+3*f'/u*C u:=by
  dsimp only
  unfold radialEinsteinTT
  rw [actual_rr_rough (hp.trans hu) (exterior_lapse_pos lp hp hu) (Global.dF _ _ (hp.trans hu))
    dA dB dC db2,uniform_curvature_action lp hp hu]
  ring
#print axioms uniform_radial_section_time
#print axioms uniform_radial_section_ang
#print axioms actual_radial_EinsteinTT
end AdS5CFT4.Moduli.Localized.GL
