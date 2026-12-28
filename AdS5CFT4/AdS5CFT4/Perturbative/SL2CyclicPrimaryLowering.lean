import AdS5CFT4.Perturbative.SL2CyclicFourierCoords
/-! The literal global SL(2) lowering operator for spin-j=1/2
divided-jet polynomials is sum of site partial derivatives (up to
irrelevant common sign). In genuine Fourier coordinates it is exactly
L times the derivative of the zero mode. Thus no zero-mode occupancy
is equivalent to the physical primary kernel, not an arbitrary
translation quotient. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.Cyclic
open Complex Finset MvPolynomial AddChar
open scoped ZMod
set_option backward.isDefEq.respectTransparency false
variable (L:ℕ) [NeZero L]

def lowering(f:SitePoly L):SitePoly L:=∑j:ZMod L,MvPolynomial.pderiv j f
theorem lower_C(c:ℂ):lowering L (C c)=0:=by simp [lowering,pderiv_C]
theorem lower_add(f g:SitePoly L):lowering L (f+g)=lowering L f+lowering L g:=by
  unfold lowering
  simp only [map_add,sum_add_distrib]
theorem lower_smul(c:ℂ)(f:SitePoly L):lowering L (c•f)=c•lowering L f:=by
  unfold lowering
  simp only [Derivation.map_smul,smul_sum]
theorem lower_mul(f g:SitePoly L):lowering L (f*g)=lowering L f*g+f*lowering L g:=by
  unfold lowering
  simp only [MvPolynomial.pderiv_mul,sum_add_distrib,sum_mul,mul_sum]
theorem lower_sum {ι:Type*}(s:Finset ι)(f:ι→SitePoly L):
    lowering L (∑i∈s,f i)=∑i∈s,lowering L (f i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [lowering]
  | @insert i s M ih=>rw [sum_insert M,lower_add,ih,sum_insert M]
theorem lower_X(k:ZMod L):lowering L (X k)=1:=by
  unfold lowering
  simp [MvPolynomial.pderiv_X]

theorem character_orthog(k:ZMod L):
    (∑j:ZMod L,ZMod.stdAddChar (-(j*k)))=if k=0 then (L:ℂ) else 0:=by
  by_cases K:k=0
  · simp [K,ZMod.card]
  · have H: -k≠0:=neg_ne_zero.mpr K
    have E:(fun j:ZMod L=>ZMod.stdAddChar (-(j*k)))=
        fun j=>ZMod.stdAddChar ((-k)*j):=by funext j;congr 1;ring
    rw [E,if_neg K]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar L H)

theorem lower_mode(k:ZMod L):
    lowering L (modeVar L k)=if k=0 then (L:ℂ)•(1:SitePoly L) else 0:=by
  unfold modeVar
  rw [ZMod.dft_apply,lower_sum]
  simp_rw [lower_smul,lower_X,←sum_smul,character_orthog]
  split_ifs <;>simp

theorem physical_lowering_transform(f:SitePoly L):
    lowering L (toModes L f)=(L:ℂ)•toModes L (pderiv 0 f):=by
  induction f using MvPolynomial.induction_on with
  | C c=>simp [toModes,lower_C,pderiv_C,aeval_C]
  | add f g F G=>rw [map_add,lower_add,F,G,map_add,map_add,smul_add]
  | mul_X f k H=>
    rw [MvPolynomial.pderiv_mul,map_add,map_mul,map_mul,map_mul,lower_mul,H]
    have E:toModes L (X k)=modeVar L k:=MvPolynomial.aeval_X _ _
    rw [E,lower_mode]
    by_cases K:k=0
    · subst k
      simp only [if_true,pderiv_X_self,map_one,mul_one,if_pos rfl,smul_add]
      rw [smul_mul_assoc,mul_smul_comm,mul_one]
    · have J:(0:ZMod L)≠k:=Ne.symm K
      simp only [K,if_false,mul_zero,add_zero,pderiv_X_of_ne K,map_zero]
      rw [smul_mul_assoc]

theorem physical_primary_iff(f:SitePoly L):
    lowering L (toModes L f)=0 ↔ pderiv (0:ZMod L) f=0:=by
  rw [physical_lowering_transform]
  have N:(L:ℂ)≠0:=by exact_mod_cast (NeZero.ne L)
  rw [smul_eq_zero,or_iff_right N]
  exact (fourierPolyEquiv L).injective.eq_iff' (map_zero _)
end AdS5CFT4.Perturbative.SL2.Cyclic
#print axioms AdS5CFT4.Perturbative.SL2.Cyclic.physical_lowering_transform
#print axioms AdS5CFT4.Perturbative.SL2.Cyclic.physical_primary_iff
