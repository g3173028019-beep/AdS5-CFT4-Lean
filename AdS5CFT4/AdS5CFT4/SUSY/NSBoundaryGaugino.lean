import AdS5CFT4.SUSY.NSBoundaryBilinears
/-! Genuine original δΨ=½Γ^IΓ^J F_IJ ε. The allowed even
curvature pairs commute with the NS projector, hence preserve
the same physical gaugino boundary spin subspace as ε.
The finite-colour coefficient extension is componentwise. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.NSBoundary
open Janus ClassicalSYM
lemma variation_row(ε:V32)(F:I10→I10→ℂ):
 deltaGaugino ε F=∑i:I10,∑j:I10,((1/2:ℂ)*F i j) • ((g10 i*g10 j)*ᵥε):=by
 funext s
 simp only [deltaGaugino,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
 apply Finset.sum_congr rfl
 intro i _
 apply Finset.sum_congr rfl
 intro j _
 ring
theorem actual_gaugino_projection(ε:V32)(e:gateFix ε)(F:I10→I10→ℂ)
 (hs:∀i j,reflection i*reflection j≠1→F i j=0):
 gateFix (deltaGaugino ε F):=by
 change gate *ᵥ deltaGaugino ε F=_
 change gate *ᵥ ε=ε at e
 rw [variation_row]
 simp only [Matrix.mulVec_sum,Matrix.mulVec_smul]
 apply Finset.sum_congr rfl
 intro i _
 apply Finset.sum_congr rfl
 intro j _
 by_cases h:reflection i*reflection j=1
 · rw [Matrix.mulVec_mulVec,even_pair i j h,←Matrix.mulVec_mulVec,e]
 · simp [hs i j h]
lemma same_gate_congruence(A:M32)(h:gate*A=A*gate):
 gateᵀ*(chargeC*A)*gate=chargeC*A:=by
 calc
  _=chargeC*(gate*A)*gate:=by rw [←mul_assoc,B2_charge,mul_assoc];noncomm_ring
  _=chargeC*A*(gate*gate):=by rw [h];noncomm_ring
  _=_:=by rw [B2sq,mul_one]
theorem actual_even_bilinear_opposite(u v:V32)(hu:gateFix u)(hv:gate*ᵥv= -v)
 (A:M32)(h:gate*A=A*gate):bil u v (chargeC*A)=0:=by
 have E:=bil_transform gate (chargeC*A) u v
 change gate*ᵥu=u at hu
 rw [hu,hv,same_gate_congruence A h] at E
 have J:-bil u v (chargeC*A)=bil u v (chargeC*A):=by
  simpa only [bil,Matrix.mulVec_neg,dotProduct_neg] using E
 linear_combination -J/2
theorem actual_even_deltaGauge_normal(u v:V32)(hu:gateFix u)(hv:gate*ᵥv= -v)
 (i:I10)(h:reflection i=1):deltaGauge (X:=ℂ) u v i=0:=by
 have E:gate*g10 i=g10 i*gate:=by rw [actual_B2_move,h,one_smul]
 unfold deltaGauge lowerGamma
 simp only [smul_eq_mul]
 change (u ᵥ* (chargeC*(sig10 i • g10 i))) ⬝ᵥ v=0
 rw [←Matrix.dotProduct_mulVec,mul_smul_comm]
 change bil u v (sig10 i • (chargeC*g10 i))=0
 rw [bil_smul,actual_even_bilinear_opposite u v hu hv _ E,mul_zero]
#print axioms variation_row
#print axioms actual_gaugino_projection
#print axioms actual_even_bilinear_opposite
#print axioms actual_even_deltaGauge_normal
end AdS5CFT4.SUSY.IIBSpin.NSBoundary
