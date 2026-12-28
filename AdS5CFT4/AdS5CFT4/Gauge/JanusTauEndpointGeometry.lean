import AdS5CFT4.Gauge.JanusTauGeodesic
import Mathlib.Analysis.SpecialFunctions.Arsinh
/-! Actual arbitrary pair of upper-half-plane endpoints lies on
exactly the selected hyperbolic semicircle or vertical geodesic.
The semicircle parameter is obtained by real arcsinh and reconstructs
both positive imaginary parts. The invariant cosh distance is
computed directly, not just postulated as a modular symmetry.
-/
noncomputable section
namespace AdS5CFT4.Gauge.JanusTau
open AdS5CFT4.Protected.DilatonJanus Real Set Filter
open scoped Topology
structure UpperPoint where
  a:ℝ
  b:ℝ
  pos:0<b
def circleCenter(l r:UpperPoint):ℝ:=(r.a^2+r.b^2-l.a^2-l.b^2)/(2*(r.a-l.a))
def circleRadius(l r:UpperPoint):ℝ:=sqrt ((l.a-circleCenter l r)^2+l.b^2)
def pointRapid(h:ℝ)(p:UpperPoint):ℝ:=arsinh ((p.a-h)/p.b)
theorem radius_positive(l r:UpperPoint):0<circleRadius l r:=by
  unfold circleRadius
  exact sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos l.pos))
theorem same_circle(l r:UpperPoint)(hn:l.a≠r.a):
    (r.a-circleCenter l r)^2+r.b^2=(circleRadius l r)^2:=by
  unfold circleRadius
  rw [sq_sqrt (by positivity)]
  unfold circleCenter
  field_simp [sub_ne_zero.mpr hn.symm]
  <;>ring
theorem rapid_cosh(h R:ℝ)(p:UpperPoint)(hR:0<R)(hr:(p.a-h)^2+p.b^2=R^2):
    cosh (pointRapid h p)=R/p.b:=by
  unfold pointRapid
  rw [cosh_arsinh,←sqrt_sq (div_nonneg hR.le p.pos.le)]
  congr 1
  field_simp [p.pos.ne']
  linarith
theorem reconstruct_point(h R:ℝ)(p:UpperPoint)(hR:0<R)(hr:(p.a-h)^2+p.b^2=R^2):
    axion h R (pointRapid h p)=p.a ∧ exp (-dilaton R (pointRapid h p))=p.b:=by
  refine ⟨?_,?_⟩
  · unfold axion
    rw [show sinh (pointRapid h p)=(p.a-h)/p.b from sinh_arsinh _,rapid_cosh h R p hR hr]
    field_simp [p.pos.ne',hR.ne'];ring
  · rw [exact_imag hR,rapid_cosh h R p hR hr]
    field_simp [p.pos.ne',hR.ne']
theorem both_endpoints_on_circle(l r:UpperPoint)(hn:l.a≠r.a):
    ∃h R s t:ℝ,0<R ∧
      axion h R s=l.a ∧ exp (-dilaton R s)=l.b ∧
      axion h R t=r.a ∧ exp (-dilaton R t)=r.b:=by
  let h:=circleCenter l r
  let R:=circleRadius l r
  have hR:0<R:=radius_positive l r
  have hl:(l.a-h)^2+l.b^2=R^2:=by unfold R circleRadius h;rw [sq_sqrt (by positivity)]
  have hr: (r.a-h)^2+r.b^2=R^2:=same_circle l r hn
  obtain ⟨a,b⟩:=reconstruct_point h R l hR hl
  obtain ⟨c,d⟩:=reconstruct_point h R r hR hr
  exact ⟨h,R,pointRapid h l,pointRapid h r,hR,a,b,c,d⟩
def coshDistance(l r:UpperPoint):ℝ:=1+((r.a-l.a)^2+(r.b-l.b)^2)/(2*l.b*r.b)
theorem distance_invariant(l r:UpperPoint)(hn:l.a≠r.a):
    cosh (pointRapid (circleCenter l r) r-pointRapid (circleCenter l r) l)=coshDistance l r:=by
  let h:=circleCenter l r
  let R:=circleRadius l r
  have hR:0<R:=radius_positive l r
  have hl:(l.a-h)^2+l.b^2=R^2:=by unfold R circleRadius h;rw [sq_sqrt (by positivity)]
  have hr: (r.a-h)^2+r.b^2=R^2:=same_circle l r hn
  change cosh (pointRapid h r-pointRapid h l)=coshDistance l r
  rw [cosh_sub,rapid_cosh h R l hR hl,rapid_cosh h R r hR hr]
  unfold pointRapid coshDistance
  rw [sinh_arsinh,sinh_arsinh]
  field_simp [l.pos.ne',r.pos.ne']
  nlinarith [hl,hr]

/-- Given a branch with the required dilaton jump, both asymptotic
axion and dilaton source values are the specified upper-half-plane
points. The independent existence of a branch for each rapidity
jump is a separate real-integral problem. -/
theorem sources_given_jump(B:Branch)(l r:UpperPoint)(hn:l.a≠r.a)
    (jump:B.jump=pointRapid (circleCenter l r) r-pointRapid (circleCenter l r) l):
    ∃h R s0:ℝ,0<R ∧
      Tendsto (fullAxion B h R s0) atBot (𝓝 l.a) ∧
      Tendsto (fullAxion B h R s0) atTop (𝓝 r.a) ∧
      Tendsto (fun u=>exp (-fullPhi B R s0 u)) atBot (𝓝 l.b) ∧
      Tendsto (fun u=>exp (-fullPhi B R s0 u)) atTop (𝓝 r.b):=by
  let h:=circleCenter l r
  let R:=circleRadius l r
  let s0:=pointRapid h l-B.scalar (-B.radius)
  have hR:0<R:=radius_positive l r
  have hl:(l.a-h)^2+l.b^2=R^2:=by unfold R circleRadius h;rw [sq_sqrt (by positivity)]
  have hr: (r.a-h)^2+r.b^2=R^2:=same_circle l r hn
  obtain ⟨a,b⟩:=reconstruct_point h R l hR hl
  obtain ⟨c,d⟩:=reconstruct_point h R r hR hr
  have L:Tendsto (rapidity B s0) atBot (𝓝 (pointRapid h l)):=by
    have j:=B.end_sources.2.add_const s0
    have e:B.scalar (-B.radius)+s0=pointRapid h l:=by unfold s0;ring
    rw [e] at j;exact j
  have U:Tendsto (rapidity B s0) atTop (𝓝 (pointRapid h r)):=by
    have j:=B.end_sources.1.add_const s0
    have e:B.scalar B.radius+s0=pointRapid h r:=by
      change B.jump=pointRapid h r-pointRapid h l at jump
      unfold Branch.jump at jump
      unfold s0;linarith
    rw [e] at j;exact j
  have AX:Continuous (axion h R):=by
    unfold axion;exact continuous_const.add ((continuous_sinh.const_mul R).div continuous_cosh (fun x=>(cosh_pos x).ne'))
  have PH:Continuous (fun s=>exp (-dilaton R s)):=by
    unfold dilaton;exact continuous_exp.comp (((continuous_cosh.div_const R).log (fun x=>(div_pos (cosh_pos x) hR).ne')).neg)
  refine ⟨h,R,s0,hR,?_,?_,?_,?_⟩
  · rw [←a];exact AX.continuousAt.tendsto.comp L
  · rw [←c];exact AX.continuousAt.tendsto.comp U
  · rw [←b];exact PH.continuousAt.tendsto.comp L
  · rw [←d];exact PH.continuousAt.tendsto.comp U
#print axioms both_endpoints_on_circle
#print axioms distance_invariant
#print axioms sources_given_jump
end AdS5CFT4.Gauge.JanusTau
