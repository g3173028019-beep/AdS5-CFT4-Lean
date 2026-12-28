import AdS5CFT4.Moduli.D3BIonCalibration
import AdS5CFT4.Moduli.DStringFlux
/-! Independent charge normalization of the spherically radial D3
dyonic spike. The axion WZ contribution is the actual radial F∧F
component and shifts the Gauss electric flux by qχ. Unit F1 end
charge and 2π magnetic flux quantum are explicit physical inputs.
The measured spike energy per transverse separation coincides with
the separately derived (p,q) string tension (string-frame convention).
No non-Abelian quantum bound-state/existence theorem. -/
noncomputable section
namespace AdS5CFT4.Moduli.D3BIon
open Real Matrix
open AdS5CFT4.Moduli.Probe4 (tension3)
open AdS5CFT4.Moduli (stringScale stringTension stringFactorSq)

def mu3(gs α:ℝ):ℝ:=gs*tension3 gs α
def radialF(e b:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=!![0,e,0,0;-e,0,0,0;0,0,0,b;0,0,-b,0]
def halfWedge(F:Matrix (Fin 4) (Fin 4) ℝ):ℝ:=F 0 1*F 2 3-F 0 2*F 1 3+F 0 3*F 1 2
theorem actual_axion_wedge(e b:ℝ):halfWedge (radialF e b)=e*b:=by norm_num [halfWedge,radialF]
def lagAxion(gs α χ h s b e:ℝ):ℝ:=
    lag (tension3 gs α) h s b e+mu3 gs α*χ*halfWedge (radialF e b)
theorem actual_axion_momentum {h s b e:ℝ}(hp:0<h)(ep:0<electricRad h s e)(gs α χ:ℝ):
    HasDerivAt (lagAxion gs α χ h s b)
      (tension3 gs α*displacement h s b e+mu3 gs α*χ*b) e:=by
  have eq:(lagAxion gs α χ h s b)=fun e=>lag (tension3 gs α) h s b e+mu3 gs α*χ*e*b:=by
    funext r;unfold lagAxion;rw [actual_axion_wedge];ring
  rw [eq]
  apply ((actual_radial_momentum hp ep _).add (((hasDerivAt_id e).const_mul (mu3 gs α*χ)).mul_const b)).congr_deriv
  ring

def magneticCoeff(α:ℝ)(q:ℤ):ℝ:=stringScale α*(q:ℝ)/2
def electricCoeff(gs α χ:ℝ)(p q:ℤ):ℝ:=
    ((p:ℝ)-(q:ℝ)*χ)/(4*π*tension3 gs α*stringScale α)
theorem tension3_pos {gs α:ℝ}(gp:0<gs)(ap:0<α):0<tension3 gs α:=by unfold tension3;positivity

theorem measured_magnetic_quantum {r α:ℝ}(rp:0<r)(ap:0<α)(q:ℤ):
    measuredFlux r (fluxField (magneticCoeff α q) r)/stringScale α=2*π*(q:ℝ):=by
  rw [(radial_flux_conservation rp _).1]
  unfold magneticCoeff
  field_simp [(AdS5CFT4.Moduli.stringScale_pos ap).ne'];ring

theorem measured_gauss_quantum {r gs α:ℝ}(rp:0<r)(gp:0<gs)(ap:0<α)(χ:ℝ)(p q:ℤ):
    stringScale α*measuredFlux r
      (tension3 gs α*fluxField (electricCoeff gs α χ p q) r+
       mu3 gs α*χ*fluxField (magneticCoeff α q) r)=(p:ℝ):=by
  rw [measuredFlux_actual]
  unfold fluxField electricCoeff magneticCoeff mu3 tension3 stringScale
  field_simp [rp.ne',gp.ne',ap.ne',pi_ne_zero]
  ring

theorem normalized_magnetic_tension {gs α:ℝ}(gp:0<gs)(ap:0<α)(q:ℤ):
    4*π*tension3 gs α*magneticCoeff α q=stringTension α*((q:ℝ)/gs):=by
  unfold tension3 magneticCoeff stringTension stringScale
  field_simp [gp.ne',ap.ne',pi_ne_zero];ring
theorem normalized_electric_tension {gs α:ℝ}(gp:0<gs)(ap:0<α)(χ:ℝ)(p q:ℤ):
    4*π*tension3 gs α*electricCoeff gs α χ p q=stringTension α*((p:ℝ)-(q:ℝ)*χ):=by
  unfold electricCoeff stringTension
  field_simp [(tension3_pos gp ap).ne',(AdS5CFT4.Moduli.stringScale_pos ap).ne',pi_ne_zero]
theorem exact_string_tension {gs α:ℝ}(gp:0<gs)(ap:0<α)(χ:ℝ)(p q:ℤ):
    4*π*tension3 gs α*chargeNorm (magneticCoeff α q) (electricCoeff gs α χ p q)=
      stringTension α*sqrt (stringFactorSq p q χ (1/gs)):=by
  have tp:=tension3_pos gp ap
  have sp:0<stringTension α:=inv_pos.mpr (AdS5CFT4.Moduli.stringScale_pos ap)
  have m:=normalized_magnetic_tension gp ap q
  have e:=normalized_electric_tension gp ap χ p q
  apply (sq_eq_sq₀ (by positivity [chargeNorm_nonneg (magneticCoeff α q) (electricCoeff gs α χ p q),tp])
    (by positivity [sp])).mp
  simp only [mul_pow,chargeNorm_sq,sq_sqrt (show 0≤stringFactorSq p q χ (1/gs) by unfold stringFactorSq;positivity)]
  have h1:=congrArg (fun x:ℝ=>x^2) m
  have h2:=congrArg (fun x:ℝ=>x^2) e
  unfold stringFactorSq
  linear_combination h1+h2

theorem spike_matches_string_energy {lo hi gs α:ℝ}(lp:0<lo)(hh:lo≤hi)
    (gp:0<gs)(ap:0<α)(χ:ℝ)(p q:ℤ)(H:ℝ→ℝ)
    (hp:∀r∈Set.Icc lo hi,0<H r):
    let b:=magneticCoeff α q
    let d:=electricCoeff gs α χ p q
    let Q:=chargeNorm b d
    (∫r in lo..hi,radialEnergy (tension3 gs α) r (H r) (deriv (spike Q 0) r)
      (fluxField b r) (fluxField d r))=
      stringTension α*sqrt (stringFactorSq p q χ (1/gs))*(spike Q 0 hi-spike Q 0 lo):=by
  dsimp only
  rw [measured_spike_energy lp hh _ _ _ H hp,exact_string_tension gp ap]
#print axioms actual_axion_momentum
#print axioms measured_magnetic_quantum
#print axioms measured_gauss_quantum
#print axioms exact_string_tension
#print axioms spike_matches_string_energy
end AdS5CFT4.Moduli.D3BIon
