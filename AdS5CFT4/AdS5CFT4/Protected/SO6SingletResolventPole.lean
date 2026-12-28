import AdS5CFT4.Protected.SO6SingletResolvent
import Mathlib.Analysis.Calculus.Deriv.Basic
/-! Actual local simple-pole residue of the normalized finite
SO6 weak resolvent. With the already measured positive Gram
and real self-adjoint one-loop matrix, a simple pole gives the
spectral projection weight of the normalized quartic source.
This section proves the actual punctured rational limit; it
does not posit a fitted residue or a continuation to strong coupling. -/
noncomputable section
namespace AdS5CFT4.Protected.SingletResolve
open Filter Set
open scoped Topology

def dP(u z:ℝ):ℝ:=4*z^3-75*z^2+2*(188-160*u)*z-(384-1760*u)
def quotient(u r z:ℝ):ℝ:=
 z^3+z^2*r+z*r^2+r^3-25*(z^2+z*r+r^2)+(188-160*u)*(z+r)-(384-1760*u)
def rational(u z:ℝ):ℝ:=numerator u z/((u-3)*P u z)
def poleWeight(u r:ℝ):ℝ:=numerator u r/((u-3)*dP u r)

theorem true_difference_quotient(u r z:ℝ):P u z-P u r=(z-r)*quotient u r z:=by
 unfold P quotient;ring
theorem true_derivative_quotient(u r:ℝ):quotient u r r=dP u r:=by unfold quotient dP;ring
theorem true_factor(u r z:ℝ)(root:P u r=0):
 P u z=(z-r)*quotient u r z:=by
 have E:=true_difference_quotient u r z
 rwa [root,sub_zero] at E

theorem actual_pole_residue(u r:ℝ)(root:P u r=0)(h:u≠3)(hs:dP u r≠0):
 Tendsto (fun z:ℝ=>(z-r)*rational u z) (𝓝[≠] r) (𝓝 (poleWeight u r)):=by
 have F:Continuous (fun z:ℝ=>numerator u z):=by unfold numerator;fun_prop
 have G:Continuous (fun z:ℝ=>(u-3)*quotient u r z):=by unfold quotient;fun_prop
 have B:(u-3)*quotient u r r≠0:=by
   rw [true_derivative_quotient]
   exact mul_ne_zero (sub_ne_zero.mpr h) hs
 have L:ContinuousAt (fun z:ℝ=>numerator u z/((u-3)*quotient u r z)) r:=
   F.continuousAt.div G.continuousAt B
 have K:Tendsto (fun z:ℝ=>numerator u z/((u-3)*quotient u r z)) (𝓝[≠] r)
     (𝓝 (numerator u r/((u-3)*quotient u r r))):=L.tendsto.mono_left nhdsWithin_le_nhds
 rw [show numerator u r/((u-3)*quotient u r r)=poleWeight u r by rw [true_derivative_quotient,poleWeight]] at K
 apply K.congr'
 filter_upwards [self_mem_nhdsWithin] with z hz
 have H:z-r≠0:=sub_ne_zero.mpr hz
 unfold rational
 rw [true_factor u r z root,←mul_div_assoc,show (u-3)*((z-r)*quotient u r z)=(z-r)*((u-3)*quotient u r z) by ring]
 rw [mul_div_mul_left _ _ H]

/-- Free planar double trace is exactly the only source-coupled
branch at e=0, not merely a limit of the first moment. -/
theorem planar_source_resolvent(z:ℝ)(hz:P 0 z≠0):rational 0 z=1/z:=by
 have A:z≠0:=by intro E;subst z;simp [P] at hz
 have B:P 0 z=z*((z-12)*(z^2-13*z+32)):=by unfold P;ring
 have C:numerator 0 z= -3*((z-12)*(z^2-13*z+32)):=by unfold numerator;ring
 unfold rational
 rw [B,C]
 have D:(z-12)*(z^2-13*z+32)≠0:=by
   intro H;rw [B,H,mul_zero] at hz;exact hz rfl
 have E: -3*((z-12)*(z^2-13*z+32))≠0:=mul_ne_zero (by norm_num) D
 rw [show (0-3:ℝ)*(z*((z-12)*(z^2-13*z+32)))=z*(-3*((z-12)*(z^2-13*z+32))) by ring]
 nth_rw 1 [←one_mul (-3*((z-12)*(z^2-13*z+32)))]
 exact mul_div_mul_right _ _ E

#print axioms actual_pole_residue
#print axioms planar_source_resolvent
end AdS5CFT4.Protected.SingletResolve
