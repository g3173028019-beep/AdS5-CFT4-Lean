import AdS5CFT4.Gauge.AxionHeatBoost
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-! Weak breaking and hydrodynamic drag. The charge-one normalized
axion has unit kinetic coupling in the neutral undeformed IIB
background; independent probe flux and physical Ward source
give the leading momentum relaxation coefficient, not an
all-frequency pole existence proof. -/
noncomputable section
namespace AdS5CFT4.Gauge.AxionHeat.Boost
open Real Matrix
abbrev I4:=Fin 4
def pressure(H G:ℝ):ℝ:=H^4/(16*π*G)
def enthalpy(H G:ℝ):ℝ:=4*pressure H G
def entropy(H G:ℝ):ℝ:=H^3/(4*G)
def temp(H:ℝ):ℝ:=H/π

def sourceχ(a Z:ℝ):ℝ:=a*Z
theorem source_gradient(a Z:ℝ):HasDerivAt (sourceχ a) a Z:=by unfold sourceχ;simpa using (hasDerivAt_id' Z).const_mul a
def wardForce(H G a b:ℝ):ℝ:= -a^2*H^3*sinh b/(16*π*G)
def lorentz4(b:ℝ):Matrix I4 I4 ℝ:=
  !![cosh b,sinh b,0,0;sinh b,cosh b,0,0;0,0,1,0;0,0,0,1]
def restStress(H G:ℝ):Matrix I4 I4 ℝ:=
  !![3*pressure H G,0,0,0;0,pressure H G,0,0;0,0,pressure H G,0;0,0,0,pressure H G]
def momentum(H G b:ℝ):ℝ:=((lorentz4 b)*restStress H G*(lorentz4 b)ᵀ) 0 1

theorem actual_boost_stress(H G b:ℝ):momentum H G b=enthalpy H G*cosh b*sinh b:=by
  unfold momentum enthalpy
  norm_num [lorentz4,restStress,Matrix.mul_apply,Matrix.transpose_apply,Matrix.diagonal,Fin.sum_univ_four]
  ring

theorem physical_ward_force {H r:ℝ}(hp:0<H)(rp:0<r)(a G b:ℝ):
    a*(-flux H a (cosh b) (sinh b) r 1/(16*π*G))=wardForce H G a b:=by
  rw [actual_radial_flux hp rp a (cosh b) (sinh b) (cosh_sq_sub_sinh_sq b)]
  unfold wardForce;ring

theorem weak_force_jet(H G a:ℝ):
    HasDerivAt (wardForce H G a) (-a^2*H^3/(16*π*G)) 0:=by
  unfold wardForce
  convert ((hasDerivAt_sinh (0:ℝ)).const_mul (-a^2*H^3/(16*π*G))) using 1
  · funext b;ring
  · norm_num

theorem physical_susceptibility(H G:ℝ):
    HasDerivAt (momentum H G) (enthalpy H G) 0:=by
  have E:momentum H G=(fun b=>enthalpy H G*cosh b*sinh b):=funext (actual_boost_stress H G)
  rw [E]
  convert (((hasDerivAt_cosh (0:ℝ)).fun_mul (hasDerivAt_sinh 0)).const_mul (enthalpy H G)) using 1
  · funext b;ring
  · norm_num

def rate(H G a:ℝ):ℝ:= -(deriv (wardForce H G a) 0)/(deriv (momentum H G) 0)
theorem actual_weak_rate {H G:ℝ}(hp:0<H)(Gp:0<G)(a:ℝ):
    rate H G a=a^2/(4*π*temp H):=by
  unfold rate
  rw [(weak_force_jet H G a).deriv,(physical_susceptibility H G).deriv]
  unfold enthalpy pressure temp
  field_simp [hp.ne',Gp.ne',pi_ne_zero] <;>ring

theorem true_ward_drag_coefficient {H G:ℝ}(hp:0<H)(Gp:0<G)(a:ℝ):
    -(deriv (wardForce H G a) 0)=a^2*entropy H G/(4*π)∧
      deriv (momentum H G) 0=entropy H G*temp H:=by
  rw [(weak_force_jet H G a).deriv,(physical_susceptibility H G).deriv]
  unfold entropy enthalpy pressure temp
  constructor <;>field_simp [Gp.ne',pi_ne_zero] <;>ring

/-- Leading weak-relaxation hydrodynamic model:
the heat conductivity has susceptibility weight s and
decay rate Γ. Its DC coefficient matches the finite-a
formula as φ_H and the relative metric deformation vanish.
The model input does not assert an exact microscopic QNM. -/
def weakDC(H G a:ℝ):ℝ:=4*π*entropy H G*temp H/a^2
theorem weak_DC_consistency {H G a:ℝ}(hp:0<H)(Gp:0<G)(an:a≠0):
    rate H G a*weakDC H G a=entropy H G:=by
  rw [actual_weak_rate hp Gp a]
  unfold weakDC temp
  field_simp [an,hp.ne',pi_ne_zero] <;>ring
#print axioms physical_ward_force
#print axioms physical_susceptibility
#print axioms actual_weak_rate
#print axioms weak_DC_consistency
end AdS5CFT4.Gauge.AxionHeat.Boost
