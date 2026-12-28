import AdS5CFT4.Moduli.D3ProbeOrbitTurning
/-! Real constant-radius rotating solution of the *original* D3
Euler-Lagrange motion, not an assignment of the conserved first
integral alone. The radius is in the exterior for e,L>0. -/
noncomputable section
namespace AdS5CFT4.Moduli.ProbeOrbit
open Real Filter Set
open scoped Topology

def circularRadius(L e:ℝ):ℝ:=sqrt (sqrt (e*L^4/(e+2)))
def circularGamma(e:ℝ):ℝ:=2*e+3
def circularOmega(L e r:ℝ):ℝ:=sqrt ((1-((circularGamma e)⁻¹)^2)/(warp L r*r^2))

theorem circle_radius {L e:ℝ}(Lp:0<L)(ep:0<e):
    0<circularRadius L e ∧ circularRadius L e^4=e*L^4/(e+2):=by
  have h:0<e*L^4/(e+2):=by positivity
  have s:=sqrt_pos.mpr h
  constructor
  · exact sqrt_pos.mpr s
  · unfold circularRadius
    rw [show sqrt (sqrt (e*L^4/(e+2)))^4=(sqrt (sqrt (e*L^4/(e+2)))^2)^2 by ring, sq_sqrt s.le,sq_sqrt h.le]

theorem circular_warp {L e r:ℝ}(Lp:0<L)(ep:0<e)(hr:r^4=e*L^4/(e+2)):
    warp L r=2+2/e:=by
  unfold warp
  rw [hr]
  field_simp [ep.ne',Lp.ne',show e+2≠0 by positivity] <;>ring

theorem circular_state {L e r:ℝ}(Lp:0<L)(ep:0<e)(rp:0<r)(hr:r^4=e*L^4/(e+2)):
    0<circularOmega L e r ∧ 0<branch L r 0 (circularOmega L e r) ∧
    gamma L r 0 (circularOmega L e r)=circularGamma e ∧
    energy L r 0 (circularOmega L e r)=e ∧
    radialForce L r 0 (circularOmega L e r)=0 :=by
  let G:=circularGamma e
  let H:=warp L r
  have Gp:0<G:=by unfold G circularGamma;positivity
  have G1:1<G:=by unfold G circularGamma;linarith
  have Hp:0<H:=warp_pos L r
  have he:H=2+2/e:=circular_warp Lp ep hr
  have gi:0<G⁻¹:=inv_pos.mpr Gp
  have gi1:G⁻¹<1:=(inv_lt_one₀ Gp).mpr G1
  have sp:0<1-(G⁻¹)^2:=by nlinarith
  have op:0<circularOmega L e r:=sqrt_pos.mpr (div_pos sp (by positivity))
  have w2:circularOmega L e r^2=(1-(G⁻¹)^2)/(H*r^2):=sq_sqrt (div_pos sp (by positivity)).le
  have v:speedSq r 0 (circularOmega L e r)=(1-(G⁻¹)^2)/H:=by
    unfold speedSq
    rw [w2]
    field_simp [Hp.ne',rp.ne'] <;>ring
  have b:branch L r 0 (circularOmega L e r)=(G⁻¹)^2:=by
    unfold branch
    rw [v]
    change 1-H*((1-(G⁻¹)^2)/H)=(G⁻¹)^2
    field_simp [Hp.ne'] <;>ring
  have bp:0<branch L r 0 (circularOmega L e r):=by rw [b];positivity
  have Q:sqrt (branch L r 0 (circularOmega L e r))=G⁻¹:=by rw [b,sqrt_sq gi.le]
  have gg:gamma L r 0 (circularOmega L e r)=G:=by rw [gamma,Q,inv_inv]
  have E:energy L r 0 (circularOmega L e r)=e:=by
    rw [actual_canonical_energy bp,gg]
    change (G-1)/H=e
    rw [he]
    unfold G circularGamma
    field_simp [ep.ne',show 2+2/e≠0 by positivity] <;>ring
  refine ⟨op,bp,gg,E,?_⟩
  have hP:warpPrime L r= -4*(H-1)/r:=by
    unfold warpPrime H warp
    field_simp [rp.ne'] <;>ring
  unfold radialForce
  rw [hP,Q,v, w2]
  change -(-4*(H-1)/r)*(1-G⁻¹)/H^2+
    ((-4*(H-1)/r)*((1-(G⁻¹)^2)/H)+2*H*r*((1-(G⁻¹)^2)/(H*r^2)))/(2*H*G⁻¹)=0
  rw [he]
  unfold G circularGamma
  field_simp [ep.ne',rp.ne',show 2+2/e≠0 by positivity,show 2*e+3≠0 by positivity] <;>ring

theorem true_circular_EL {L e:ℝ}(Lp:0<L)(ep:0<e)(t:ℝ):
    let r:=circularRadius L e
    let w:=circularOmega L e r
    HasDerivAt (fun _ : ℝ=>r) 0 t ∧ HasDerivAt (fun s=>w*s) w t ∧
    HasDerivAt (fun _ : ℝ=>radialP L r 0 w) (radialForce L r 0 w) t ∧
    HasDerivAt (fun _ : ℝ=>angularP L r 0 w) 0 t :=by
  dsimp only
  have R:=circle_radius Lp ep
  have state:=circular_state Lp ep R.1 R.2
  refine ⟨hasDerivAt_const ..,?_,?_,hasDerivAt_const ..⟩
  · simpa only [mul_one,id_eq] using (hasDerivAt_id t).const_mul (circularOmega L e (circularRadius L e))
  · rw [state.2.2.2.2]
    exact hasDerivAt_const ..

#print axioms circle_radius
#print axioms circular_state
#print axioms true_circular_EL
end AdS5CFT4.Moduli.ProbeOrbit
