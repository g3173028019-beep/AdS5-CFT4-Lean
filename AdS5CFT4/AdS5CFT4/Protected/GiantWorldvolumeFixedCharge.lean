import AdS5CFT4.Protected.GiantWorldvolumeCovariantEL
import AdS5CFT4.Protected.D3Breathing

/-! The nonhomogeneous worldvolume spectrum has a zero angular
branch at l=0 when charge and phase are allowed to vary. Fixing the
physical giant momentum removes the radial charge-shift zero mode;
the remaining homogeneous radial oscillator has frequency 2, and
in the original squared-radius variable its action equals the
independent exact fixed-J Routhian coefficient. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantFluct
open Real

def homogeneousPairL(u ud vd:ℝ):ℝ:=(ud^2+vd^2)/2+2*u*vd

theorem actual_homogeneous_momentum(u ud vd:ℝ):
 HasDerivAt (fun x=>homogeneousPairL u ud x) (vd+2*u) vd:=by
 have H:=(((hasDerivAt_const vd (ud^2)).add ((hasDerivAt_id vd).pow 2)).div_const 2).add ((hasDerivAt_id vd).const_mul (2*u))
 unfold homogeneousPairL
 apply H.congr_deriv
 simp <;>ring

theorem physical_fixed_charge_elimination(u ud vd:ℝ)(h:vd+2*u=0):
 homogeneousPairL u ud vd=(ud^2-4*u^2)/2:=by
 have E:vd= -2*u:=by linarith
 rw [E,homogeneousPairL];ring

lemma radius_variable_action(c u ud:ℝ)(hc:0<c):
 (ud^2-4*u^2)/2=(1/(8*c^2))*((2*c*ud)^2-4*(2*c*u)^2):=by
 field_simp [hc.ne'] <;>ring

theorem existing_fixedJ_agreement(s c u ud:ℝ)(hs:0<s)(hc:0<c)(h:s^2+c^2=1):
 (ud^2-4*u^2)/2=
 (AdS5CFT4.Protected.D3.kinetic (AdS5CFT4.Protected.D3.sphereH (s^2) (s^2))
  (AdS5CFT4.Protected.D3.chiS (s^2)) 0)*(2*c*ud)^2-
 AdS5CFT4.Protected.D3.stiffnessS (s^2) (s^2)*(2*c*u)^2:=by
 have hp:0<s^2:=pow_pos hs _
 have h1:s^2<1:=by nlinarith [sq_pos_of_pos hc]
 obtain ⟨E,D⟩:=AdS5CFT4.Protected.D3.sphere_coefficients hp h1
 rw [E,D,show 1-s^2=c^2 by linarith,radius_variable_action c u ud hc]
 field_simp [hc.ne'] <;>ring

theorem fixedJ_local_equation(u v:ℝ→ℝ)(t:ℝ)
 (h:deriv v t+2*u t=0):
 (deriv (deriv u) t-2*deriv v t=0)↔deriv (deriv u) t+4*u t=0:=by
 have E:deriv v t= -2*u t:=by linarith
 rw [E]
 constructor <;>intro e <;>linarith

theorem constant_zero_branch_fixedJ(u v:ℝ)(h:0+2*u=0):u=0:=by linarith

#print axioms actual_homogeneous_momentum
#print axioms existing_fixedJ_agreement
#print axioms fixedJ_local_equation
end AdS5CFT4.Protected.GiantFluct
