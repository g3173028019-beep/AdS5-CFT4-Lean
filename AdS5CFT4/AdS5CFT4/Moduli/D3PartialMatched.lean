import AdS5CFT4.Moduli.D3PartialNearSlope
import AdS5CFT4.Moduli.D3PartialFreeLadder

/-! All-angular-momentum conditional full-warp absorption bridge. The
remaining input is existence of exterior normalized incoming/outgoing
Cauchy waves with fixed x=1 data converging to the independently
constructed free tower. Matching at x=a, its derivative and absolute
leading small-ωL coefficient are conclusions, not additional inputs.
No higher-ℓ full-warp Jost construction is claimed here. -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb.Partial
open Complex Real Set Filter
open scoped Topology

theorem actual_full_pair_wave {ℓ:ℕ}{a:ℝ}(D:FullPair ℓ a){x:ℝ}(xp:0<x):
    let dd:ℂ:=(M ℓ:ℂ)/(x:ℂ)*D.v x-(potential a x:ℂ)*D.g x
    HasDerivAt (fun t=>fromG ℓ t (D.g t)) (fromSlope ℓ x (D.g x) (D.v x)) x ∧
    HasDerivAt (fun t=>fromSlope ℓ t (D.g t) (D.v t)) (fromCurv ℓ x (D.g x) (D.v x) dd) x ∧
    rhoPartial ℓ a x (fromG ℓ x (D.g x)) (fromSlope ℓ x (D.g x) (D.v x))
      (fromCurv ℓ x (D.g x) (D.v x) dd)=0:=by
  dsimp
  refine ⟨fromG_jet ℓ xp _ (D.d x xp),fromSlope_jet ℓ xp _ _ (D.d x xp) (D.dd x xp),?_⟩
  rw [exact_weighted_residual ℓ a xp]
  simp [weightedRes,potential,M]

def fieldAt {ℓ:ℕ}(D:∀a:ℝ,FullPair ℓ a)(a:ℝ):ℂ:=fromG ℓ a ((D a).g a)
def slopeAt {ℓ:ℕ}(D:∀a:ℝ,FullPair ℓ a)(a:ℝ):ℂ:=fromSlope ℓ a ((D a).g a) ((D a).v a)

theorem circleWeightedField {ℓ:ℕ}(D:∀a:ℝ,FullPair ℓ a){a:ℝ}(ap:0<a):
    (a:ℂ)^(ℓ+4)*fieldAt D a=(D a).g a:=by
  unfold fieldAt fromG xPower
  field_simp [show (a:ℂ)≠0 by exact_mod_cast ap.ne']

theorem circleWeightedSlope {ℓ:ℕ}(D:∀a:ℝ,FullPair ℓ a){a:ℝ}(ap:0<a):
    ((ℓ:ℂ)+4)*((a:ℂ)^(ℓ+4)*fieldAt D a)+(a:ℂ)^(ℓ+5)*slopeAt D a=(a:ℂ)*(D a).v a:=by
  rw [circleWeightedField D ap]
  unfold slopeAt fromSlope xPower exponent
  rw [show ℓ+5=ℓ+4+1 by omega,pow_succ]
  field_simp [show (a:ℂ)≠0 by exact_mod_cast ap.ne']
  <;>ring

/-- Fixed-radius convergence of a genuine full-warp family is sufficient
for the original Wronskian-defined transmission probability. Actual
physical scattering still requires the stated incoming flux normalization
to identify this Wronskian-defined quantity, as in the classical
self-dual extraction theorem below. -/
theorem fixed_radius_partial_probability (ℓ:ℕ)(D:∀a:ℝ,FullPair ℓ a)
    (G1:Tendsto (fun a:ℝ=>(D a).g 1) (𝓝[>]0) (𝓝 ((freeTower ℓ).g 1)))
    (V1:Tendsto (fun a:ℝ=>(D a).v 1) (𝓝[>]0) (𝓝 ((freeTower ℓ).v 1))):
    Tendsto (fun a:ℝ=>absorption a (fieldAt D a) (slopeAt D a)/a^(4*ℓ+8)) (𝓝[>]0)
      (𝓝 (Real.pi^2/((2:ℝ)^(4*ℓ+6)*((ℓ:ℝ)+2)^2*((ℓ+1).factorial:ℝ)^4))):=by
  let E:=FullPair.free ℓ (freeTower ℓ)
  obtain ⟨g,s⟩:=actual_crossover_limits D E (datum ℓ) (freeTower_origin ℓ).1 G1 V1
  apply normalized_partial_probability ℓ
  · apply g.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with a ap
    exact (circleWeightedField D ap).symm
  · apply s.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with a ap
    exact (circleWeightedSlope D ap).symm

theorem normalized_incident_readout {a:ℝ}{f fp b db A B:ℂ}
    (flux:W a b db f fp=2*I)
    (values:amp a a*f=A*b+B*f)
    (slopes:kSlope a a f fp=A*db+B*fp):
    absorption a f fp=1/‖A‖^2:=by
  have E:=extract_incoming flux values slopes
  unfold absorption connection
  rw [←E]

#print axioms actual_full_pair_wave
#print axioms fixed_radius_partial_probability
#print axioms normalized_incident_readout
end AdS5CFT4.Moduli.Absorb.Partial
