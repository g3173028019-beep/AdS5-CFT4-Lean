import AdS5CFT4.Moduli.GlobalRNCoexistPhysical
import AdS5CFT4.Moduli.D3EuclideanRicci
import Mathlib.Analysis.Complex.RealDeriv
/-! Actual positive-signature spherical metric curvature and imaginary
electric continuation A_E=iφ dτ, appropriate to real Lorentzian
fixed charge. F_E² is contracted bilinearly (not Hermitian norm).
The real on-shell density is thus R+12/L²−Re(F_E²)/4. -/
noncomputable section
namespace AdS5CFT4.Moduli.Global.RN
open Real Complex Black Black.Ix Filter Set
open scoped Topology BigOperators

def wickPotential(H a r:ℝ):ℂ:=Complex.I*(Charge.phi H a r:ℂ)

theorem actual_wick_jet(H a:ℝ){r:ℝ}(rp:0<r):
    HasDerivAt (wickPotential H a) (Complex.I*(Charge.fluxE a r:ℂ)) r:=
  ((Charge.electric_gauge H a rp).ofReal_comp).const_mul Complex.I

def wickF(H a r:ℝ)(i j:Ix):ℂ:=Complex.I*(roundExterior (Charge.phi H a) r i j:ℂ)

theorem actual_wick_field {r:ℝ}(rp:0<r)(H a:ℝ)(i j:Ix):
    wickF H a r i j=Complex.I*(Charge.electric (Charge.fluxE a r) i j:ℂ):=by
  rw [wickF,actual_round_electric H a rp]

def csum5(f:Ix→ℂ):ℂ:=f v+f r+∑i:Fin 3,f (x i)
def wickRaised(L m H a r:ℝ)(i j:Ix):ℂ:=
    wickF H a r i j/
      ((Global.eDiag (lapse L m a) r i:ℂ)*(Global.eDiag (lapse L m a) r j:ℂ))
def wickInvariant(L m H a r:ℝ):ℂ:=
    csum5 (fun i=>csum5 (fun j=>wickF H a r i j*wickRaised L m H a r i j))

theorem actual_euclidean_F_sq {L m a H r:ℝ}(rp:0<r)(fp:0<lapse L m a r):
    wickInvariant L m H a r= -2*(Charge.fluxE a r:ℂ)^2:=by
  have nz:(lapse L m a r:ℂ)≠0:=by exact_mod_cast fp.ne'
  simp [wickInvariant,wickRaised,csum5,actual_wick_field rp,Charge.electric,Global.eDiag,nz]
  have h:Complex.I^2= -1:=Complex.I_sq
  linear_combination (2*(Charge.fluxE a r:ℂ)^2)*h

def euclideanDiagCoeff(e:ℝ):Ix→ℝ | v | r=> -e^2/3 | x _=>e^2/6

/-- Separate actual diagonal Ricci calculation in the positive-signature
non-coordinate frame. The resulting coefficients are those of imaginary
electric flux, rather than sign-flipping the Lorentzian density by hand. -/
theorem actual_euclidean_Ricci {L m a r:ℝ}(Lp:0<L)(rp:0<r)(fp:0<lapse L m a r)(i:Ix):
    Global.staticRicDiag (lapse L m a) r i=
      (-4/L^2+euclideanDiagCoeff (Charge.fluxE a r) i)*Global.eDiag (lapse L m a) r i:=by
  have hf:=fun (t:ℝ)(ht:0<t)=>actual_lapse_jet L m a ht
  rw [Global.staticRicDiag,Global.d_radial_piece rp fp hf (actual_lapse_second L m a rp)]
  simp only [Global.euclidean_symbols rp (hf _ rp) fp]
  rcases i with (_|_|i) <;>try fin_cases i
  all_goals norm_num [Global.rPiece,sum5,Fin.sum_univ_three,Global.staticSym,Global.d_radial_trace rp fp hf,
    Global.bracketCoeff,Global.angular,Global.eDiag,AdS4CFT3.OneLoop.Frame.eps,euclideanDiagCoeff]
  all_goals field_simp [fp.ne',rp.ne',Lp.ne']
  all_goals simp only [lapse,Charge.blackF,Charge.jetF,Charge.jetFF,Charge.fluxE]
  all_goals field_simp [rp.ne',Lp.ne'] <;>ring

def euclideanScalar(L m a r:ℝ):ℝ:=
    sum5 (fun i=>Global.staticRicDiag (lapse L m a) r i/Global.eDiag (lapse L m a) r i)

theorem original_euclidean_scalar {L m a r:ℝ}(Lp:0<L)(rp:0<r)(fp:0<lapse L m a r):
    euclideanScalar L m a r= -20/L^2-(Charge.fluxE a r)^2/6:=by
  unfold euclideanScalar
  simp [actual_euclidean_Ricci Lp rp fp,sum5,euclideanDiagCoeff,Global.eDiag,fp.ne',rp.ne']
  ring

def originalEDensity(L m H a r:ℝ):ℝ:=
    euclideanScalar L m a r+12/L^2-(wickInvariant L m H a r).re/4

theorem on_shell_density {L m H a r:ℝ}(Lp:0<L)(rp:0<r)(fp:0<lapse L m a r):
    originalEDensity L m H a r= -8/L^2+4*qSq a/r^6:=by
  unfold originalEDensity
  rw [original_euclidean_scalar Lp rp fp,actual_euclidean_F_sq rp fp]
  have E:(-2*(Charge.fluxE a r:ℂ)^2)=((-2*(Charge.fluxE a r)^2:ℝ):ℂ):=by push_cast;ring
  rw [E,Complex.ofReal_re]
  unfold Charge.fluxE qSq
  field_simp [Lp.ne',rp.ne'] <;>ring

#print axioms actual_wick_jet
#print axioms actual_euclidean_F_sq
#print axioms actual_euclidean_Ricci
#print axioms on_shell_density
end AdS5CFT4.Moduli.Global.RN
