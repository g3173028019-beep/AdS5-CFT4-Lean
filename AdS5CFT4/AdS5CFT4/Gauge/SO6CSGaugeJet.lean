import AdS5CFT4.Gauge.SO6CSCurvature
/-! Infinitesimal gauge variation in the fundamental source convention
δA=DΛ=dΛ+[A,Λ]. Its actual coordinate jet includes the ordinary second
derivative of Λ; these commute for smooth local gauge transformations. -/
noncomputable section
namespace AdS5CFT4.Gauge.SO6CS
open Matrix

def gaugeDelta(A:One)(Λ:Mat)(dΛ:One)(i:Ix):Mat:=dΛ i+comm (A i) Λ
def gaugeDeltaJet(A:One)(P:Two)(Λ:Mat)(dΛ:One)(ddΛ:Two)(a i:Ix):Mat:=
  ddΛ a i+comm (P a i) Λ+comm (A i) (dΛ a)

theorem gaugeDelta_actualJet {A:ℝ→One}{P:Two}{Λ:ℝ→Mat}{dΛ:ℝ→One}{ddΛ:Two}{t:ℝ}{a:Ix}
    (hA:∀i,Jet (fun s=>A s i) (P a i) t)
    (hΛ:Jet Λ (dΛ t a) t)
    (hdΛ:∀i,Jet (fun s=>dΛ s i) (ddΛ a i) t)(i:Ix):
    Jet (fun s=>gaugeDelta (A s) (Λ s) (dΛ s) i)
      (gaugeDeltaJet (A t) P (Λ t) (dΛ t) ddΛ a i) t:=by
  unfold gaugeDelta gaugeDeltaJet comm
  have H:=jet_add (hdΛ i) (jet_sub (jet_mul (hA i) hΛ) (jet_mul hΛ (hA i)))
  have E:ddΛ a i+((P a i*Λ t+A t i*dΛ t a)-(dΛ t a*A t i+Λ t*P a i))=
    ddΛ a i+(P a i*Λ t-Λ t*P a i)+(A t i*dΛ t a-dΛ t a*A t i):=by noncomm_ring
  rwa [E] at H

private theorem gaugeAlg {R:Type*}[Ring R](q p r x y u v L:R):
    ((q+(p*L-L*p)+(y*u-u*y))-(q+(r*L-L*r)+(x*v-v*x)))+
      (x*(v+(y*L-L*y))-(v+(y*L-L*y))*x)-
      (y*(u+(x*L-L*x))-(u+(x*L-L*x))*y)=
      (p-r+(x*y-y*x))*L-L*(p-r+(x*y-y*x)):=by noncomm_ring

theorem actual_gauge_curvature(A:One)(P:Two)(Λ:Mat)(dΛ:One)(ddΛ:Two)
    (sym:∀i j,ddΛ i j=ddΛ j i)(i j:Ix):
    deltaF A (gaugeDelta A Λ dΛ) (gaugeDeltaJet A P Λ dΛ ddΛ) i j=comm (F A P i j) Λ:=by
  unfold deltaF gaugeDelta gaugeDeltaJet F comm
  rw [sym i j]
  exact gaugeAlg (ddΛ j i) (P i j) (P j i) (A i) (A j) (dΛ i) (dΛ j) Λ
#print axioms gaugeDelta_actualJet
#print axioms actual_gauge_curvature
end AdS5CFT4.Gauge.SO6CS
