import AdS5CFT4.SUSY.NSBoundaryReflection
import AdS5CFT4.SUSY.ClassicalSYMVariation
/-! Actual charge-conjugation bilinear, not a postulated
3d spinor pairing. For the same B₂ sign of the supercharge
parameter and original gaugino, every B₂-odd matrix bilinear
vanishes. This gives normal supercurrent/fermion flux and
vanishing supersymmetry variation of odd Dirichlet fields. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.NSBoundary
open Janus ClassicalSYM
abbrev gate:=Janus.B2
def gateFix(v:V32):Prop:=gate*ᵥv=v
lemma odd_gamma(i:I10)(h:reflection i=(-1:ℂ)):
 gate*g10 i= -(g10 i*gate):=by rw [actual_B2_move,h,neg_one_smul]
lemma even_pair(i j:I10)(h:reflection i*reflection j=1):
 gate*(g10 i*g10 j)=(g10 i*g10 j)*gate:=by rw [actual_pairs_move,h,one_smul]
lemma odd_normal:gate*g10 (ji 0)= -(g10 (ji 0)*gate):=
 odd_gamma (ji 0) (by norm_num [reflection,oddSlot,ji])
lemma odd_congruence(A:M32)(h:gate*A= -(A*gate)):
 gateᵀ*(chargeC*A)*gate= -(chargeC*A):=by
 calc
  _=chargeC*(gate*A)*gate:=by rw [←mul_assoc,B2_charge,mul_assoc];noncomm_ring
  _= -(chargeC*A*gate*gate):=by rw [h];noncomm_ring
  _=_:=by rw [mul_assoc (chargeC*A) gate gate,B2sq,mul_one]
theorem actual_odd_bilinear(u v:V32)(hu:gateFix u)(hv:gateFix v)
 (A:M32)(h:gate*A= -(A*gate)):
 bil u v (chargeC*A)=0:=by
 have E:=bil_transform gate (chargeC*A) u v
 change gate*ᵥu=u at hu
 change gate*ᵥv=v at hv
 rw [hu,hv,odd_congruence A h] at E
 have J:bil u v (chargeC*A)= -bil u v (chargeC*A):=by
  simpa only [bil,Matrix.neg_mulVec,dotProduct_neg] using E
 linear_combination J/2
theorem physical_normal_spin_flux(u v:V32)(hu:gateFix u)(hv:gateFix v):
 vectorBil u v (ji 0)=0:=
 actual_odd_bilinear u v hu hv _ odd_normal
theorem physical_odd_gauge_bil(u v:V32)(hu:gateFix u)(hv:gateFix v)
 (i:I10)(h:reflection i=(-1:ℂ)):
 vectorBil u v i=0:=actual_odd_bilinear u v hu hv _ (odd_gamma i h)
theorem physical_current_term(u v:V32)(hu:gateFix u)(hv:gateFix v)
 (i j:I10)(h:reflection i*reflection j=1):
 bil u v (chargeC*g10 i*g10 j*g10 (ji 0))=0:=by
 have E:gate*((g10 i*g10 j)*g10 (ji 0))= -(((g10 i*g10 j)*g10 (ji 0))*gate):=by
  rw [←mul_assoc,even_pair i j h,mul_assoc,odd_normal,mul_neg,←mul_assoc]
 have H:=actual_odd_bilinear u v hu hv _ E
 simpa only [←mul_assoc] using H
theorem actual_supercurrent_boundary(u v:V32)(hu:gateFix u)(hv:gateFix v)
 (F:I10→I10→ℂ)(hs:∀i j,reflection i*reflection j≠1→F i j=0):
 (∑i:I10,∑j:I10,F i j*bil u v (chargeC*g10 i*g10 j*g10 (ji 0)))=0:=by
 apply Finset.sum_eq_zero
 intro i _
 apply Finset.sum_eq_zero
 intro j _
 by_cases h:reflection i*reflection j=1
 · rw [physical_current_term u v hu hv i j h,mul_zero]
 · rw [hs i j h,zero_mul]
theorem actual_odd_deltaGauge(u v:V32)(hu:gateFix u)(hv:gateFix v)
 (i:I10)(h:reflection i=(-1:ℂ)):
 deltaGauge (X:=ℂ) u v i=0:=by
 unfold deltaGauge lowerGamma
 simp only [smul_eq_mul]
 change (u ᵥ* (chargeC*(sig10 i • g10 i))) ⬝ᵥ v=0
 rw [←Matrix.dotProduct_mulVec, mul_smul_comm]
 change bil u v (sig10 i • (chargeC*g10 i))=0
 rw [bil_smul,show bil u v (chargeC*g10 i)=0 from physical_odd_gauge_bil u v hu hv i h,mul_zero]
#print axioms actual_odd_bilinear
#print axioms physical_normal_spin_flux
#print axioms actual_supercurrent_boundary
#print axioms actual_odd_deltaGauge
end AdS5CFT4.SUSY.IIBSpin.NSBoundary
