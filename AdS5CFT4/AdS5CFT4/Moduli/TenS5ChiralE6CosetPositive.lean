import Mathlib.Algebra.Order.Star.Real
import AdS5CFT4.Moduli.TenS5ChiralE6CubicCoset
import AdS5CFT4.Moduli.TenS5ChiralE6Potential
import Mathlib.LinearAlgebra.Matrix.PosDef
noncomputable section
namespace AdS5CFT4.Moduli.ChiralE6
open Matrix Real ChiralTTGeometry
open scoped Matrix BigOperators
lemma actual_boost_half(χ:ℝ):boost (χ/2)*boost (χ/2)=boost χ:=by
 unfold boost;rw [actual_mix_mul]
 have T:χ/2+χ/2=χ:=by ring
 have C:=Real.cosh_add (χ/2) (χ/2);rw [T] at C
 have S:=Real.sinh_add (χ/2) (χ/2);rw [T] at S
 have E:cosh (χ/2)-1+(cosh (χ/2)-1)+(cosh (χ/2)-1)*(cosh (χ/2)-1)+sinh (χ/2)*sinh (χ/2)=cosh χ-1:=by nlinarith [cosh_sq_sub_sinh_sq (χ/2)]
 have F:sinh (χ/2)+sinh (χ/2)+(cosh (χ/2)-1)*sinh (χ/2)+sinh (χ/2)*(cosh (χ/2)-1)=sinh χ:=by nlinarith
 rw [E,F]
/-- True positive-definite coset along the finite chiral path; actual
invertible Gram factor, not merely symmetric/invertible. -/
lemma actual_gram_pos(D E:M27)(hDE:D*E=1)(hED:E*D=1)(hD:Dᵀ=D)(χ:ℝ):(D*boost χ*D).PosDef:=by
 let A:=boost (χ/2)*D
 let B:=E*boost (-(χ/2))
 have H:B*A=1:=by
   calc _=E*(boost (-(χ/2))*boost (χ/2))*D:=by unfold A B;simp only [Matrix.mul_assoc]
        _=_:=by rw [actual_boost_inv_rev,mul_one,hED]
 have I:Function.Injective A.mulVec:=by
   intro x y J
   have K:=congrArg (fun v=>B*ᵥv) J
   rw [Matrix.mulVec_mulVec,H,Matrix.one_mulVec,Matrix.mulVec_mulVec,H,Matrix.one_mulVec] at K
   exact K
 have G:Aᴴ*A=D*boost χ*D:=by
   rw [Matrix.conjTranspose_eq_transpose_of_trivial]
   unfold A;rw [Matrix.transpose_mul,actual_boost_sym,hD]
   calc _=D*(boost (χ/2)*boost (χ/2))*D:=by simp only [Matrix.mul_assoc]
        _=_:=by rw [actual_boost_half]
 rw [←G];exact Matrix.PosDef.conjTranspose_mul_self A I
/-- Exact selected positive symmetric inverse d-preserving coset
matrix pair (d>0 and det D=1 entered in CubicCoset). -/
theorem actual_coset_positive(d:Vec)(χ:ℝ):(upper d χ).PosDef∧(lower d χ).PosDef:=by
 unfold upper lower
 exact ⟨actual_gram_pos _ _ (actual_Dinverse d).2 (actual_Dinverse d).1 (actual_Dtranspose d).1 (-χ),actual_gram_pos _ _ (actual_Dinverse d).1 (actual_Dinverse d).2 (actual_Dtranspose d).2 χ⟩
#print axioms actual_boost_half
#print axioms actual_gram_pos
#print axioms actual_coset_positive
end AdS5CFT4.Moduli.ChiralE6
