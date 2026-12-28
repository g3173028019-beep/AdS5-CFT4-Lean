import AdS5CFT4.Gauge.RindlerKGCurrent
/-! The actual separated Klein–Gordon equation in the boost wedge.
Each coordinate derivative of the original densitized current is
calculated via its true local germ. The radial equation carries the
hyperbolic shift ν²+1 and the true r³f Sturm–Liouville weight. -/
noncomputable section
namespace AdS5CFT4.Gauge.Rindler
open Real Complex Filter Set
open scoped Topology
variable {L:ℝ}{ω:ℂ}{ν:ℝ}{q:Idx→ℝ}
def partialCurrent(L:ℝ)(ω:ℂ)(ν:ℝ)(R:ℝ→ℂ)(q:Idx→ℝ)(i:Idx):ℂ:=
  deriv (fun x=>rawCurrent L ω ν R (coordinate q i x) i) (q i)
theorem time_current_derivative (lp:0<L)(rp:L<q 1)(D:RadialMode L):
    partialCurrent L ω ν D.R q 0=
      (q 1:ℂ)^3*spatialWeight (q 2)/(lapse L (q 1):ℂ)*ω^2*field ω ν D.R q:=by
  rw [partialCurrent,(current_germ lp rp D 0).deriv_eq]
  let A:= -(q 1:ℂ)^3*spatialWeight (q 2)/(lapse L (q 1):ℂ)*timeCoeff ω*D.R (q 1)*hypFactor ν (q 2)
  have G:(fun x=>separatedCurrent L ω ν D.R D.B (coordinate q 0 x) 0)=
      (fun x=>A*timeFactor ω x):=by
    funext x
    simp [separatedCurrent,coordinate,field,A]
    ring
  rw [G,((time_jet ω (q 0)).const_mul A).deriv]
  unfold A field
  have H:=time_coefficient_square ω
  calc
    _= -((q 1:ℂ)^3*spatialWeight (q 2)/(lapse L (q 1):ℂ))*(timeCoeff ω)^2*
        (timeFactor ω (q 0)*D.R (q 1)*hypFactor ν (q 2)):=by ring
    _=_:=by rw [H];ring
theorem radial_current_derivative (lp:0<L)(rp:L<q 1)(D:RadialMode L):
    partialCurrent L ω ν D.R q 1=
      (radialWeight L (q 1)*D.C (q 1)+
        (3*(q 1)^2*lapse L (q 1)+(q 1)^3*lapseD L (q 1):ℝ)*D.B (q 1))*
        spatialWeight (q 2)*timeFactor ω (q 0)*hypFactor ν (q 2):=by
  rw [partialCurrent,(current_germ lp rp D 1).deriv_eq]
  let A:=spatialWeight (q 2)*timeFactor ω (q 0)*hypFactor ν (q 2)
  have G:(fun x=>separatedCurrent L ω ν D.R D.B (coordinate q 1 x) 1)=
      (fun x=>(radialWeight L x*D.B x)*A):=by
    funext x
    simp [separatedCurrent,coordinate,A]
    ring
  rw [G,(((radial_weight_jet L (q 1)).fun_mul (D.Bjet _ rp)).mul_const A).deriv]
  unfold A
  ring
theorem angular_current_derivative (lp:0<L)(rp:L<q 1)(D:RadialMode L):
    partialCurrent L ω ν D.R q 2=
      -(q 1:ℂ)*spatialWeight (q 2)*((ν:ℂ)^2+1)*field ω ν D.R q:=by
  rw [partialCurrent,(current_germ lp rp D 2).deriv_eq]
  let A:=(q 1:ℂ)*hypCoeff ν*timeFactor ω (q 0)*D.R (q 1)
  have G:(fun x=>separatedCurrent L ω ν D.R D.B (coordinate q 2 x) 2)=
      (fun x=>A*(spatialWeight x*hypFactor ν x)):=by
    funext x
    simp [separatedCurrent,coordinate,field,A]
    ring
  rw [G,(((spatial_weight_jet (q 2)).fun_mul (hyp_jet ν (q 2))).const_mul A).deriv]
  unfold A field
  linear_combination ((q 1:ℂ)*spatialWeight (q 2)*timeFactor ω (q 0)*D.R (q 1)*hypFactor ν (q 2))*hyperbolic_coefficient ν
theorem transverse_current_zero (lp:0<L)(rp:L<q 1)(D:RadialMode L):
    partialCurrent L ω ν D.R q 3=0 ∧ partialCurrent L ω ν D.R q 4=0:=by
  constructor
  · rw [partialCurrent,(current_germ lp rp D 3).deriv_eq]
    simp [separatedCurrent,deriv_const]
  · rw [partialCurrent,(current_germ lp rp D 4).deriv_eq]
    simp [separatedCurrent,deriv_const]
def radialRow(L:ℝ)(ω:ℂ)(ν M2 r:ℝ)(R B C:ℂ):ℂ:=
  radialWeight L r*C+(3*r^2*lapse L r+r^3*lapseD L r:ℝ)*B+
    ((r:ℂ)^3*ω^2/(lapse L r:ℂ)-(r:ℂ)*((ν:ℂ)^2+1)-(M2:ℂ)*(r:ℂ)^3)*R
def originalEL(L:ℝ)(ω:ℂ)(ν M2:ℝ)(R:ℝ→ℂ)(q:Idx→ℝ):ℂ:=
  (∑ i:Idx,partialCurrent L ω ν R q i) -
    (Real.sqrt (-(metric L (q 1) (q 2)).det):ℂ)*(M2:ℂ)*field ω ν R q
theorem true_Rindler_KG (lp:0<L)(rp:L<q 1)(D:RadialMode L)(M2:ℝ):
    originalEL L ω ν M2 D.R q=
      spatialWeight (q 2)*timeFactor ω (q 0)*hypFactor ν (q 2)*
      radialRow L ω ν M2 (q 1) (D.R (q 1)) (D.B (q 1)) (D.C (q 1)):=by
  unfold originalEL
  rw [true_volume lp rp]
  have Z:=transverse_current_zero (ω:=ω) (ν:=ν) lp rp D
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change partialCurrent L ω ν D.R q 0+(partialCurrent L ω ν D.R q 1+
    (partialCurrent L ω ν D.R q 2+(partialCurrent L ω ν D.R q 3+partialCurrent L ω ν D.R q 4)))-_=_
  rw [time_current_derivative lp rp D,radial_current_derivative lp rp D,angular_current_derivative lp rp D,Z.1,Z.2]
  unfold field radialRow volumeDensity spatialWeight
  push_cast
  ring
theorem mode_on_shell_iff (lp:0<L)(rp:L<q 1)(D:RadialMode L)(M2:ℝ):
    originalEL L ω ν M2 D.R q=0↔radialRow L ω ν M2 (q 1) (D.R (q 1)) (D.B (q 1)) (D.C (q 1))=0:=by
  rw [true_Rindler_KG lp rp D M2,mul_eq_zero]
  have S:spatialWeight (q 2)≠0:=Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (Real.exp_pos _).ne')
  have T:timeFactor ω (q 0)≠0:=Complex.exp_ne_zero _
  have H:hypFactor ν (q 2)≠0:=Complex.exp_ne_zero _
  simp [mul_ne_zero (mul_ne_zero S T) H]
#print axioms true_Rindler_KG
#print axioms mode_on_shell_iff
end AdS5CFT4.Gauge.Rindler
