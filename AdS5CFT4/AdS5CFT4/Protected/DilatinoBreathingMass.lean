import AdS5CFT4.Protected.DilatinoBreathingSpinConnection
/-! Selected fixed-F5 breathing-dependent IIB dilatino mass input.
The original two-derivative IIB linear fermion operator (constant
tau, G3=0, physical RR coupling F5/4) is retained. External and
internal coframe scales and the actual fixed magnetic five-form
amplitude are independently varied, not a guessed 5d Yukawa. The
radial spin-connection/field rescale is specified in the next leaf. -/
noncomputable section
namespace AdS5CFT4.Protected.Dilatino.Breathing
open Matrix Real AdS5CFT4.Moduli.VolumeWarp
open AdS5CFT4.SUSY.IIBSpin
open scoped BigOperators

def extScale(U:ℝ):ℝ:=exp (5*U/3)
def intScale(L U:ℝ):ℝ:=(breathingRadius L U)⁻¹
def rrScale(L U:ℝ):ℝ:=fluxAmplitude L U/4

def internalMass(L U:ℝ):ℝ:=exp (-8*U/3)/L
def fluxMass(L U:ℝ):ℝ:=exp (-20*U/3)/L

lemma ratio_internal{L:ℝ}(hL:0<L)(U:ℝ):
 intScale L U/extScale U=internalMass L U:=by
 unfold intScale extScale internalMass breathingRadius
 calc _=(1/L)*(exp (-U)*exp (-(5*U/3))):=by simp [Real.exp_neg,div_eq_mul_inv,_root_.mul_inv_rev];ring
      _=_:=by rw [←exp_add,show -U+ -(5*U/3)= -8*U/3 by ring];ring

lemma ratio_RR(L U:ℝ):rrScale L U/extScale U=fluxMass L U:=by
 unfold rrScale fluxAmplitude extScale fluxMass
 rw [div_eq_mul_inv,←exp_neg]
 calc _=(1/L)*(exp (-5*U)*exp (-(5*U/3))):=by ring
      _=_:=by rw [←exp_add,show -5*U+ -(5*U/3)= -20*U/3 by ring];ring

/-- The literal original Dirac and five-form operator with the actual
physical local warp coefficient. External source A is expressed in
the unwarped five-dimensional Einstein-frame spinor convention;
the derivative correction is addressed separately. -/
def warpedDilatino(L U:ℝ)(u v:V4)(A S:Fin 5→V4):V32:=
 (extScale U:ℂ) • (∑i,GA i *ᵥ right (tens u (A i)))+
 (intScale L U:ℂ) • (∑i,GS i *ᵥ right (tens (S i) v))-
 rrPhysical (fluxAmplitude L U) *ᵥ right (tens u v)

lemma rr_warp(L U:ℝ):
 rrPhysical (fluxAmplitude L U)=(rrScale L U:ℂ) • rrUnit:=by unfold rrPhysical rrScale;push_cast;rfl

lemma warped_clifford(L U:ℝ)(u v:V4)(A S:Fin 5→V4):
 warpedDilatino L U u v A S=
 (extScale U:ℂ) • left (tens u (dA A))+
 ((intScale L U:ℂ)*Complex.I) • left (tens (dS S) v)+
 (rrScale L U:ℂ) • left (tens u v):=by
 unfold warpedDilatino
 rw [rr_warp,Matrix.smul_mulVec,rr_right]
 simp_rw [GA,GS,oddA_right,oddS_right]
 rw [←Finset.smul_sum,left_tens_sum_a,left_tens_sum_s]
 simp only [dA,dS,smul_smul,smul_neg,sub_neg_eq_add]

theorem actual_warp_reduction{L:ℝ}(hL:0<L)(U:ℝ)(u v:V4)(A S:Fin 5→V4)
 (e:ℂ)(h:dS S=e • u)(hu:u≠0):
 warpedDilatino L U u v A S=0 ↔
 dA A+(Complex.I*e*(internalMass L U:ℂ)+(fluxMass L U:ℂ)) • v=0:=by
 rw [warped_clifford,h]
 have Q:extScale U≠0:=by unfold extScale;positivity
 have T:(intScale L U:ℂ)=(extScale U:ℂ)*(internalMass L U:ℂ):=by
   exact_mod_cast (div_eq_iff Q).mp (ratio_internal hL U) |>.trans (mul_comm _ _)
 have R:(rrScale L U:ℂ)=(extScale U:ℂ)*(fluxMass L U:ℂ):=by
   exact_mod_cast (div_eq_iff Q).mp (ratio_RR L U) |>.trans (mul_comm _ _)
 rw [T,R]
 have E:(extScale U:ℂ) • left (tens u (dA A))+
  ((extScale U:ℂ)*(internalMass L U:ℂ)*Complex.I) • left (tens (e • u) v)+
  ((extScale U:ℂ)*(fluxMass L U:ℂ)) • left (tens u v)=
  (extScale U:ℂ) • left (tens u (dA A+(Complex.I*e*(internalMass L U:ℂ)+(fluxMass L U:ℂ)) • v)):=by
   ext p;rcases p with i|i
   · simp [left,tens];ring
   · simp [left]
 rw [E,smul_eq_zero,left_tens_injective _ _ hu]
 have X:(extScale U:ℂ)≠0:=by exact_mod_cast Q
 simp [X]

def lightMassAt(k:ℕ)(L U:ℝ):ℝ:=((k:ℝ)+5/2)*internalMass L U-fluxMass L U
def heavyMassAt(k:ℕ)(L U:ℝ):ℝ:= -((k:ℝ)+5/2)*internalMass L U-fluxMass L U

theorem actual_light_mass{L:ℝ}(hL:0<L)(U:ℝ)(k:ℕ)(v:V4)(A:Fin 5→V4):
 warpedDilatino L U (lightU k) v A (lightS k)=0 ↔ dA A-(lightMassAt k L U:ℂ) • v=0:=by
 rw [actual_warp_reduction hL _ _ _ _ _ _ (light_eigen k) (light_nonzero k)]
 have E:Complex.I*(Complex.I*((k:ℂ)+5/2))*(internalMass L U:ℂ)+(fluxMass L U:ℂ)= -(lightMassAt k L U:ℂ):=by
   unfold lightMassAt
   push_cast
   rw [←mul_assoc,Complex.I_mul_I]
   ring
 rw [E,neg_smul,←sub_eq_add_neg]

theorem actual_heavy_mass{L:ℝ}(hL:0<L)(U:ℝ)(k:ℕ)(v:V4)(A:Fin 5→V4):
 warpedDilatino L U (heavyU k) v A (heavyS k)=0 ↔ dA A-(heavyMassAt k L U:ℂ) • v=0:=by
 rw [actual_warp_reduction hL _ _ _ _ _ _ (heavy_eigen k) (heavy_nonzero k)]
 have E:Complex.I*(-Complex.I*((k:ℂ)+5/2))*(internalMass L U:ℂ)+(fluxMass L U:ℂ)= -(heavyMassAt k L U:ℂ):=by
   unfold heavyMassAt
   push_cast
   rw [←mul_assoc,mul_neg,Complex.I_mul_I]
   ring
 rw [E,neg_smul,←sub_eq_add_neg]

#print axioms actual_warp_reduction
#print axioms actual_light_mass
#print axioms actual_heavy_mass
end AdS5CFT4.Protected.Dilatino.Breathing
