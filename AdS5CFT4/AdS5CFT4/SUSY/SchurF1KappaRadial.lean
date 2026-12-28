import AdS5CFT4.SUSY.SchurF1KappaFixed
/-! Local F1 κ on the actual Poincare radial Clifford generator.
Its conjugation is essential: the complex-linear volume anticommutes
with each tangent gamma, but the physical antilinear κ commutes with
the two effective single-gamma generators. The real radial KSE
coefficient is thus compatible with the genuine coordinate derivative.
Full sheet-wide seed comparison is not asserted here. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin

lemma aK_neg_F1(A:M):aK (-A)= -(aK A):=by
 rw [←neg_one_smul ℂ A,aK_smul,neg_one_smul]

lemma radial_J_anti:f1J*aK rGamma= -(aK rGamma*f1J):=by
 unfold f1J
 rw [aK_mul,aK_mul,mul_assoc,r_square,mul_one,
     show rGamma*(gLower 0*rGamma)= -(gLower 0) by
       rw [←mul_assoc,show rGamma*gLower 0= -(gLower 0*rGamma) by
         rw [lower_anticomm 0 (by decide),neg_neg],neg_mul,mul_assoc,r_square,mul_one],
     aK_neg_F1,neg_neg]

lemma time_J_anti:f1J*aK (gLower 0)= -(aK (gLower 0)*f1J):=by
 unfold f1J
 rw [aK_mul,aK_mul]
 have H:rGamma*gLower 0= -(gLower 0*rGamma):=by
  rw [lower_anticomm 0 (by decide),neg_neg]
 rw [mul_assoc,H,mul_neg,aK_neg_F1]

theorem Q_radial(v:V16):f1Q (aK rGamma *ᵥ v)=aK rGamma *ᵥ f1Q v:=by
 unfold f1Q
 rw [←lower_radial,majorana_chiral_lower_anti,lower_radial,
     Matrix.mulVec_neg,Matrix.mulVec_mulVec,radial_J_anti,Matrix.neg_mulVec,
     neg_neg,←Matrix.mulVec_mulVec]
theorem Q_time(v:V16):f1Q (aK (gLower 0) *ᵥ v)=aK (gLower 0) *ᵥ f1Q v:=by
 unfold f1Q
 rw [majorana_chiral_lower_anti,Matrix.mulVec_neg,Matrix.mulVec_mulVec,
     time_J_anti,Matrix.neg_mulVec,neg_neg,←Matrix.mulVec_mulVec]

def Qlinear:V16→ₗ[ℝ]V16 where
 toFun:=f1Q
 map_add':=f1Q_add
 map_smul':=f1Q_smul
def Qcontinuous:V16→L[ℝ]V16:=LinearMap.toContinuousLinearMap Qlinear
lemma Qcontinuous_action(v:V16):Qcontinuous v=f1Q v:=rfl

theorem Q_real_jet{f:ℝ→V16}{v:V16}{z:ℝ}(h:HasDerivAt f v z):
 HasDerivAt (fun s=>f1Q (f s)) (f1Q v) z:=by
 simpa only [Qcontinuous_action,Function.comp_def] using
   (Qcontinuous.hasFDerivAt.comp_hasDerivAt z h)

/-- The true radial KSE has the checked coefficient (2z)⁻¹ R,
not an assumed complex-linear κ or unrelated radial transport. -/
theorem Q_radial_equivariant{f:ℝ→V16}{z:ℝ}
 (h:HasDerivAt f ((1/(2*z):ℝ) • (aK rGamma *ᵥ f z)) z):
 HasDerivAt (fun s=>f1Q (f s))
   ((1/(2*z):ℝ) • (aK rGamma *ᵥ f1Q (f z))) z:=by
 have H:=Q_real_jet h
 rw [f1Q_smul,Q_radial] at H
 exact H
#print axioms Q_radial
#print axioms Q_time
#print axioms Q_radial_equivariant
end AdS5CFT4.SUSY.IIBSpin
