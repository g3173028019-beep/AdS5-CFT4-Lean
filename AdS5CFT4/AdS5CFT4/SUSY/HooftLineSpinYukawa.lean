import AdS5CFT4.SUSY.HooftLineSpinPhysical
/-! The actual internal Higgs Yukawa term anticommutes with the
sphere Dirac part, including the measured spin connection.
Consequently its square adds rather than mixes masses. All
radial spin factors refer to the genuine orthonormal coframe;
the finite root Yukawa coefficient was independently checked. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.HooftSpin
open Dyon AdS5CFT4.SUSY.HooftLine
lemma ang_add(p m u:ℝ)(v d x y:V32):
 ang p m u (v+x) (d+y)=ang p m u v d+ang p m u x y:=by
 simp only [ang,Matrix.mulVec_add,smul_add];abel
lemma ang_smul(p m u:ℝ)(c:ℂ)(v d:V32):
 ang p m u (c • v) (c • d)=c • ang p m u v d:=by
 simp only [ang,Matrix.mulVec_smul,smul_add,smul_smul];module
lemma H_ang_anti(p m u:ℝ)(v d:V32):
 ang p m u (H*ᵥv) (H*ᵥd)= -(H*ᵥang p m u v d):=by
 unfold ang
 simp only [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_mulVec,
  dg_anti 2 4 (by decide),dg_anti 3 4 (by decide),Matrix.neg_mulVec,smul_neg]
 abel
lemma yu_add(p:ℝ)(v w:V32):yuk p (v+w)=yuk p v+yuk p w:=by simp [yuk,Matrix.mulVec_add,smul_add]
theorem actual_ang_yuk_anti(p m u:ℝ)(v d:V32):
 ang p m u (yuk p v) (yuk p d)= -yuk p (ang p m u v d):=by
 unfold yuk
 rw [ang_smul,H_ang_anti,smul_neg]
theorem actual_yuk_square(p:ℝ)(v:V32):
 yuk p (yuk p v)= ((-(p^2/4):ℝ):ℂ) • v:=by
 unfold yuk
 rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,spaceSq 4 (by decide),Matrix.one_mulVec,smul_smul]
 push_cast
 congr 1
 calc
  _=Complex.I*Complex.I*((p:ℂ)^2/4):=by ring
  _=_:=by rw [Complex.I_mul_I];ring
-- g is the actual first angular derivative and dg its actual next jet;
-- the additional constant Yukawa's derivative is exactly yuk(d).
theorem actual_combined_square(p m u:ℝ)(v d g dg:V32)
 (e:g=ang p m u v d):
 ang p m u (g+yuk p v) (dg+yuk p d)+yuk p (g+yuk p v)=
 ang p m u g dg-(((p^2/4:ℝ):ℂ) • v):=by
 rw [ang_add,yu_add,actual_ang_yuk_anti,actual_yuk_square,←e,Complex.ofReal_neg,neg_smul]
 abel
#print axioms actual_ang_yuk_anti
#print axioms actual_yuk_square
#print axioms actual_combined_square
end AdS5CFT4.SUSY.IIBSpin.HooftSpin
