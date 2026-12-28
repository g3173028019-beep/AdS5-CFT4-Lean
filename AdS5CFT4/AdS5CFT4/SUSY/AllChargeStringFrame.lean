import AdS5CFT4.SUSY.ScalarBarnesContours

/-! # The actual 22pp R⁴ Mellin vertex enters the 2222 frame
For p=r+2 shift t by r and set s=4+2x. The crossed powers and BOTH
crossed Gamma pairs agree, while Γ(p−s/2)/Γ(2−s/2) supplies the
finite Newton polynomial (−1)^r x-descending-r in the entire original
left half-plane of x. No extrapolation from rational p=2,3 samples. -/
open Real Filter
noncomputable section
namespace AdS5CFT4.SUSY.StringTowers
open TwistFour StrongIntegrated

def reduced (r:ℕ)(x t:ℂ):=
    Complex.Gamma (-x)*Complex.Gamma ((r:ℂ)-x)*
    Complex.Gamma (((r:ℂ)+4-t)/2)^2*Complex.Gamma (((r:ℂ)+4-(2*r+4-(4+2*x)-t))/2)^2
def vertex (r:ℕ):ℝ:=(r+2:ℝ)/fac r*κ (r+2)
def coeffFrame (r:ℕ):ℝ:=(-1:ℝ)^r*vertex r
def chargedTree (n r:ℕ):ℝ:=inverse n (fun s↦coeffFrame r*fall (s/2-2) r)

theorem gamma_fall (r:ℕ){x:ℂ}(X:x.re<0):
    Complex.Gamma ((r:ℂ)-x)=Complex.Gamma (-x)*((-1:ℂ)^r*fallC x r):=by
  rw [show (r:ℂ)-x= -x+r by ring,recurrent (by simpa using X)]
  congr 1;induction r with
  | zero=>simp [rise,fallC]
  | succ r ih=>rw [rise,fallC,ih,pow_succ];ring

theorem frame_shift (r:ℕ){x:ℂ}(X:x.re<0)(t:ℂ):
    (t+r:ℂ)-(r+2)-2=t-4 ∧
    reduced r x (t+r)=reduced 0 x t*((-1:ℂ)^r*fallC x r):=by
  constructor
  · ring
  · unfold reduced;rw [gamma_fall r X];simp only [CharP.cast_eq_zero,zero_sub]
    rw [show ((r:ℂ)+4-(t+r))/2=(0+4-t)/2 by ring,
      show ((r:ℂ)+4-(2*r+4-(4+2*x)-(t+r)))/2=(0+4-(2*0+4-(4+2*x)-t))/2 by ring];ring

theorem linear_inverse (n:ℕ)(f:ℝ→ℝ)(a:ℝ):inverse n (fun s↦a*f s)=a*inverse n f:=by
  unfold inverse packet
  simp_rw [show ∀r b:ℝ,r*(a*b)=a*(r*b) by intros;ring,←Finset.mul_sum];ring

theorem charge_projection (n r:ℕ):chargedTree n r= -(coeffFrame r/4)*rho n r:=by
  unfold chargedTree
  rw [show (fun s:ℝ↦coeffFrame r*fall (s/2-2) r)=(fun s↦ -(coeffFrame r/4)*M r s) by funext s;unfold M;ring,linear_inverse,derivation]

/-- The zero of the signed Gamma-packet if p>n+2 is a theorem, not a
manually imposed restriction on the possible intermediate charges. -/
theorem absent (n r:ℕ)(h:n<r):chargedTree n r=0:=by rw [charge_projection,clipped n r h,mul_zero]

#print axioms frame_shift
#print axioms charge_projection
#print axioms absent
end AdS5CFT4.SUSY.StringTowers
