import AdS5CFT4.Protected.GlobalKKCubicResonance
import AdS5CFT4.Protected.GlobalCubicAngularIBP
/-! Actual finite-coordinate product Wronskian of three regular
normalizable global AdS5 scalar modes. Use the original metric
inverse, radial current and physical KG equation, not a separate
Sturm–Liouville model. On the sum-frequency resonance the mass
factor in the two-derivative cubic identity is explicit; the
boundary flux is kept until independently shown to vanish. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalKKResonance
open Real Filter Set AdS5CFT4.Moduli.GlobalKG
open AdS5CFT4.Protected.GlobalCylinder (angEigen)
open scoped Topology

def massSq(L:ℝ)(a:Label):ℝ:=a.Δ*(a.Δ-4)/L^2
def radialCoeff(L:ℝ)(a:Label)(x:ℝ):ℝ:=
 inverseDiag L x 0*(-(frequency a)^2)+inverseDiag L x 2*(-(a.l:ℝ)*(a.l+2))-massSq L a

def current(L:ℝ)(a:Label)(x:ℝ):ℝ:=radialCurrentCoeff L x*deriv (wave a) x

def productWave(a b c:Label)(x:ℝ):ℝ:=wave a x*wave b x*wave c x

def radialWronskian(L:ℝ)(a b c:Label)(x:ℝ):ℝ:=
 (current L a x*wave b x+wave a x*current L b x)*wave c x-
 wave a x*wave b x*current L c x

/-- Original scalar local two-derivative vertex after factoring the
resonant time phases and actual angular overlap. Time derivative
factor is −ω_aω_b (positive-frequency complex waves); the angular
gradient read is half the independent angular eigenvalue difference. -/
def derivativeDensity(L:ℝ)(a b c:Label)(x:ℝ):ℝ:=
 radialCurrentCoeff L x*deriv (wave a) x*deriv (wave b) x*wave c x+
 AdS5CFT4.Moduli.GlobalKG.volume L x*
  (-(inverseDiag L x 0)*frequency a*frequency b+
    inverseDiag L x 2*(angEigen a.l+angEigen b.l-angEigen c.l)/2)*productWave a b c x

def massDifference(L:ℝ)(a b c:Label):ℝ:=massSq L c-massSq L a-massSq L b

theorem wave_jet(a:Label){x:ℝ}(hx:0<x)(h1:x<1):
 HasDerivAt (wave a) (deriv (wave a) x) x:=by
 exact (actual_mode_first a.Δ a.l a.n hx h1).congr_deriv (actual_mode_first a.Δ a.l a.n hx h1).deriv.symm

/-- Actual covariant radial divergence of the already checked mode. -/
theorem current_jet {L x:ℝ}(hL:0<L)(hx:0<x)(h1:x<1)(a:Label):
 HasDerivAt (current L a) (-(AdS5CFT4.Moduli.GlobalKG.volume L x)*radialCoeff L a x*wave a x) x:=by
 have K:=physical_normal_modes hL hx h1 a.Δ a.l a.n
 unfold separatedKG at K
 change deriv (current L a) x/AdS5CFT4.Moduli.GlobalKG.volume L x+radialCoeff L a x*wave a x=0 at K
 have V:0<AdS5CFT4.Moduli.GlobalKG.volume L x:=by unfold AdS5CFT4.Moduli.GlobalKG.volume;positivity [sub_pos.mpr h1]
 have E:deriv (current L a) x= -AdS5CFT4.Moduli.GlobalKG.volume L x*radialCoeff L a x*wave a x:=by
   field_simp [V.ne'] at K
   linear_combination K
 have H:HasDerivAt (current L a) _ x:=
   (actual_radial_current_derivative hL hx h1).mul (actual_mode_second a.Δ a.l a.n hx h1)
 exact H.congr_deriv (H.deriv.symm.trans E)

/-- Literal pointwise divergence of the product Wronskian, after
using only the original on-shell KG equation and the resonant
frequency equality. The volume and inverse metric factors remain. -/
theorem actual_product_wronskian {L x:ℝ}(hL:0<L)(hx:0<x)(h1:x<1)
 (a b c:Label)(hr:frequency c=frequency a+frequency b):
 HasDerivAt (radialWronskian L a b c)
  (2*derivativeDensity L a b c x-
    massDifference L a b c*AdS5CFT4.Moduli.GlobalKG.volume L x*productWave a b c x) x:=by
 have A:=wave_jet a hx h1
 have B:=wave_jet b hx h1
 have C:=wave_jet c hx h1
 have JA:=current_jet hL hx h1 a
 have JB:=current_jet hL hx h1 b
 have JC:=current_jet hL hx h1 c
 have H:=(((JA.mul B).add (A.mul JB)).mul C).sub ((A.mul B).mul JC)
 convert H using 1
 · rfl
 · unfold derivativeDensity massDifference productWave current radialCoeff angEigen
   simp only [Pi.mul_apply,Pi.add_apply]
   rw [hr]
   ring

#print axioms current_jet
#print axioms actual_product_wronskian
end AdS5CFT4.Protected.GlobalKKResonance
