import AdS5CFT4.SUSY.LatitudeEuclideanEight
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
/-! The actual two regular cap angles, including their true radial
derivatives, and the physical projection on every positive radius
of each cap. Angular-invariant Killing seed transport is the
explicit selected classical Euclidean source solution (A.3).
The degenerate center and zero scalar latitude are not evaluated
via division by the vanishing pullback area. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin.Latitude

def thetaCap(c e ρ:ℝ):ℝ:=Real.arccos (capCos c e (Real.cosh ρ))
theorem real_angle_jet(c s e ρ:ℝ)(h0:c^2+s^2=1)(hc:|c|≤1)(hs:0<s)(he:e^2=1)(hρ:0<ρ):
 Real.cos (thetaCap c e ρ)=capCos c e (Real.cosh ρ) ∧
 Real.sin (thetaCap c e ρ)=capSin c s e (Real.sinh ρ) (Real.cosh ρ) ∧
 HasDerivAt (thetaCap c e) (capSlope c s e (Real.cosh ρ)) ρ:=by
 obtain ⟨hn,hr,H⟩:=regular_profile c s e ρ h0 hc he hρ
 let w:=capCos c e (Real.cosh ρ)
 let t:=capSin c s e (Real.sinh ρ) (Real.cosh ρ)
 have ht:0<t:=by unfold t capSin;positivity
 have L:-1<w:=by nlinarith [sq_pos_of_pos ht]
 have U:w<1:=by nlinarith [sq_pos_of_pos ht]
 have E:√(1-w^2)=t:=by rw [show 1-w^2=t^2 by linarith only [H],Real.sqrt_sq ht.le]
 refine ⟨Real.cos_arccos L.le U.le,?_,?_⟩
 · unfold thetaCap
   rw [Real.sin_arccos,E]
 · have A:HasDerivAt Real.arccos (-(1/√(1-w^2))) w:=
    Real.hasDerivAt_arccos (x:=w) L.ne' U.ne
   have B:HasDerivAt (fun x:ℝ=>capCos c e (Real.cosh x)) (-t*capSlope c s e (Real.cosh ρ)) ρ:=
    cap_cos_derivative c s e ρ h0 hn.ne'
   have J:HasDerivAt (Real.arccos ∘ (fun x:ℝ=>capCos c e (Real.cosh x)))
     (-(1/√(1-w^2)) * (-t*capSlope c s e (Real.cosh ρ))) ρ:=
     HasDerivAt.comp_of_eq (x:=ρ) A B (show w=capCos c e (Real.cosh ρ) by rfl)
   change HasDerivAt (thetaCap c e) (-(1/√(1-w^2)) * (-t*capSlope c s e (Real.cosh ρ))) ρ at J
   rw [E] at J
   have F:-(1/t)*(-t*capSlope c s e (Real.cosh ρ))=capSlope c s e (Real.cosh ρ):=by field_simp [ht.ne']
   rw [F] at J
   exact J

/-- In the genuine angular-invariant seed sector, the selected
full Euclidean KSE transport is (A.3) with the τ factors reduced
by the checked angular identity. Both signs e=±1 give the same
global (ρ>0) seed graph. -/
theorem both_caps_all_radii(c s:ℝ)(h0:c^2+s^2=1)(hc:|c|≤1)(hs:0<s)
 (u v:V16)(hu:u∈LatHalf)(hv:v∈LatHalf):
 (∀e ρ:ℝ,e^2=1→0<ρ→
   eK (Real.sinh ρ) (Real.sin (thetaCap c e ρ)) (deriv (thetaCap c e) ρ)
      (ew ρ (thetaCap c e ρ) (left u,left v))=
   ew ρ (thetaCap c e ρ) (left u,left v))
 ↔ v=seedPartner c s u:=by
 constructor
 · intro E
   obtain ⟨a,b,J⟩:=real_angle_jet c s 1 1 h0 hc hs (by norm_num) (by norm_num)
   exact (both_regular_caps c s 1 1 _ h0 hc (by norm_num) (by norm_num) a b u v hu hv).mp
    (by simpa only [J.deriv] using E 1 1 (by norm_num) (by norm_num))
 · intro E e ρ he hρ
   obtain ⟨a,b,J⟩:=real_angle_jet c s e ρ h0 hc hs he hρ
   rw [J.deriv]
   exact (both_regular_caps c s e ρ _ h0 hc he hρ a b u v hu hv).mpr E
#print axioms real_angle_jet
#print axioms both_caps_all_radii
end AdS5CFT4.SUSY.IIBSpin.Latitude
