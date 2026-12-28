import AdS5CFT4.Moduli.D3EllipsoidTT
/-! The actual conformal differentiation and Schrödinger field
rescaling on the general confocal wall. A genuine local second
derivative computation for every sufficiently differentiable radial
mode, rather than merely assigning the background potential. -/
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid
open Real Filter
open scoped Topology
def TTweight (L:ℝ)(a:R6)(r:ℝ):ℝ:=exp (-(3/2)*A L a r)
def TTrescale (L:ℝ)(a:R6)(ψ:ℝ→ℝ)(r:ℝ):ℝ:=TTweight L a r*ψ r
theorem weight_jet {L r:ℝ}{a:R6}(an:∀i,0≤a i)(rp:0<r):
    HasDerivAt (TTweight L a) (-(3/2)*deriv (A L a) r*TTweight L a r) r:=by
  have j:HasDerivAt (A L a) (deriv (A L a) r) r:=(A_diff an rp).hasDerivAt
  unfold TTweight
  apply ((j.const_mul (-(3/2))).exp).congr_deriv
  ring
theorem confDA_diff {L r:ℝ}{a:R6}(lp:0<L)(an:∀i,0≤a i)(rp:0<r):
    DifferentiableAt ℝ (confD L a (A L a)) r:=by
  have E:confD L a (A L a)=(fun x=> -exp (A L a x)*properD L a (A L a) x):=funext (confD_proper L a (A L a))
  rw [E]
  exact ((A_diff an rp).exp.neg).mul (A_proper_diff lp an rp)
theorem first_rescale {L r:ℝ}{a:R6}{ψ:ℝ→ℝ}(an:∀i,0≤a i)(rp:0<r)
    (h:DifferentiableAt ℝ ψ r):
    confD L a (TTrescale L a ψ) r=
      TTweight L a r*(confD L a ψ r-3/2*confD L a (A L a) r*ψ r):=by
  unfold confD TTrescale
  rw [((weight_jet (L:=L) an rp).fun_mul h.hasDerivAt).deriv]
  ring
theorem second_rescale {L r:ℝ}{a:R6}{ψ:ℝ→ℝ}(lp:0<L)(an:∀i,0≤a i)(rp:0<r)
    (h:∀ᶠ x in 𝓝 r,DifferentiableAt ℝ ψ x)
    (h2:DifferentiableAt ℝ (confD L a ψ) r):
    confD L a (confD L a (TTrescale L a ψ)) r=
      TTweight L a r*(confD L a (confD L a ψ) r-
        3*confD L a (A L a) r*confD L a ψ r+
        (9/4*(confD L a (A L a) r)^2-3/2*confD L a (confD L a (A L a)) r)*ψ r):=by
  have hn:DifferentiableAt ℝ ψ r:=Filter.Eventually.self_of_nhds h
  have eq:(confD L a (TTrescale L a ψ))=ᶠ[𝓝 r]
      (fun x=>TTweight L a x*(confD L a ψ x-3/2*confD L a (A L a) x*ψ x)):=by
    filter_upwards [h,eventually_gt_nhds rp] with x hx xp
    exact first_rescale an xp hx
  have j:=(((confDA_diff lp an rp).hasDerivAt.const_mul (3/2)).fun_mul hn.hasDerivAt)
  have d:=(weight_jet (L:=L) an rp).fun_mul (h2.hasDerivAt.fun_sub j)
  change HasDerivAt (fun x=>TTweight L a x*(confD L a ψ x-3/2*confD L a (A L a) x*ψ x)) _ r at d
  change confRate L a r*deriv (confD L a (TTrescale L a ψ)) r=_
  rw [eq.deriv_eq,d.deriv]
  unfold confD
  ring
theorem actual_Schrodinger_equiv {L r m:ℝ}{a:R6}{ψ:ℝ→ℝ}(lp:0<L)
    (an:∀i,0≤a i)(rp:0<r)(h:∀ᶠ x in 𝓝 r,DifferentiableAt ℝ ψ x)
    (h2:DifferentiableAt ℝ (confD L a ψ) r):
    confD L a (confD L a (TTrescale L a ψ)) r+
      3*confD L a (A L a) r*confD L a (TTrescale L a ψ) r+
      m^2*TTrescale L a ψ r=0 ↔
    confD L a (confD L a ψ) r+(m^2-potentialTT L a r)*ψ r=0:=by
  rw [second_rescale lp an rp h h2,first_rescale an rp (Filter.Eventually.self_of_nhds h)]
  have e:TTweight L a r*(confD L a (confD L a ψ) r-
        3*confD L a (A L a) r*confD L a ψ r+
        (9/4*(confD L a (A L a) r)^2-3/2*confD L a (confD L a (A L a)) r)*ψ r)+
      3*confD L a (A L a) r*(TTweight L a r*(confD L a ψ r-3/2*confD L a (A L a) r*ψ r))+
      m^2*TTrescale L a ψ r=
      TTweight L a r*(confD L a (confD L a ψ) r+(m^2-potentialTT L a r)*ψ r):=by
    unfold TTrescale potentialTT
    ring
  rw [e,mul_eq_zero]
  simp [TTweight]
#print axioms first_rescale
#print axioms second_rescale
#print axioms actual_Schrodinger_equiv
end AdS5CFT4.Moduli.Ellipsoid
