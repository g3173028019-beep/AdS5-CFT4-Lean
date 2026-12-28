import AdS5CFT4.Gauge.HYEinsteinJet
/-! # The actual finite rest-frame inverse and its quadratic jet
The transverse matrix satisfies B³=2B. The exact inverse is rational
in the first-gradient shear amplitude. Mixed spatial derivatives use
the true -g^{-1}(∂g)g^{-1} identity, not an arbitrary inverse jet.
-/
noncomputable section
namespace AdS5CFT4.Gauge.FluidGravity.EJ
def ev (a:Grad→ℝ) (e:ℝ):=a 0+e*a 1+e^2*a 2
theorem product_jet (a b:Grad→ℝ) (e:ℝ):ev a e*ev b e-ev (bil a b) e=
    e^3*(a 1*b 2+a 2*b 1+e*a 2*b 2):=by
  change (a 0+e*a 1+e^2*a 2)*(b 0+e*b 1+e^2*b 2)-(a 0*b 0+e*(a 0*b 1+a 1*b 0)+e^2*(a 0*b 2+a 1*b 1+a 2*b 0))=_
  ring
def gap (e f z:ℝ):=1-2*(e*f*(1+z))^2
def liveInv (r f z e:ℝ) (i j:Nat):ℝ:=
  if (i<2 ∨ j<2) then inv (atR r f 0 0) z i j 0 else
    (let a:=e*f*(1+z);(δ i j-a/(gap e f z)*edge i j+a^2/(gap e f z)*diagB i j)/r^2)
set_option maxHeartbeats 750000 in
theorem live_inverse {r:ℝ} (hr:r≠0) (f z e:ℝ) (h:1-2*(e*f*(1+z))^2≠0) (i j:Fin 5):
  sum5 (fun k=>ev (cg (atR r f 0 0) z i k) e*liveInv r f z e k j)=δ i j:=by
  have hg:gap e f z≠0:=h
  fin_cases i <;>fin_cases j
  all_goals norm_num [sum5,ev,cg,liveInv,inv,atR,δ,edge,diagB,S,SS,M]
  all_goals field_simp [hr,hg] <;>unfold gap <;>ring
#print axioms live_inverse
end AdS5CFT4.Gauge.FluidGravity.EJ
