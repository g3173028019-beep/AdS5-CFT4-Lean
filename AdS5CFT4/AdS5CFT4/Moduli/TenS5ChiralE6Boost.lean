import AdS5CFT4.Moduli.TenS5ChiralE6GaugeSupport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
noncomputable section
namespace AdS5CFT4.Moduli.ChiralE6
open Matrix Real AdS5CFT4.Moduli.ChiralTTGeometry
open scoped Matrix BigOperators
def mixMatrix(a b:ℝ):M27:=(1:M27)+a•P+b•X
lemma actual_mix_mul(a b c d:ℝ):mixMatrix a b*mixMatrix c d=mixMatrix (a+c+a*c+b*d) (b+d+a*d+b*c):=by
 unfold mixMatrix
 simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_smul,one_mul,mul_one,actual_Psquare,actual_XP.1,actual_XP.2,actual_Xsquare]
 module
/-- X²=P,X³=X; exact selected exponent exp(χX) by standard matrix power series, with true ODE derivative checked below. -/
def boost(χ:ℝ):M27:=mixMatrix (cosh χ-1) (sinh χ)
lemma actual_boost_inv(χ:ℝ):boost χ*boost (-χ)=1:=by
 unfold boost;rw [cosh_neg,sinh_neg,actual_mix_mul]
 have E:cosh χ-1+(cosh χ-1)+(cosh χ-1)*(cosh χ-1)+sinh χ*(-sinh χ)=0:=by nlinarith [cosh_sq_sub_sinh_sq χ]
 have H:sinh χ+-sinh χ+(cosh χ-1)*(-sinh χ)+sinh χ*(cosh χ-1)=0:=by ring
 rw [E,H];simp [mixMatrix]
lemma actual_boost_inv_rev(χ:ℝ):boost (-χ)*boost χ=1:=by simpa using actual_boost_inv (-χ)
lemma actual_boost_Xcomm(χ:ℝ):X*boost χ=boost χ*X:=by
 unfold boost mixMatrix;simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul,Matrix.mul_smul,Matrix.smul_mul,actual_XP.1,actual_XP.2]
lemma actual_boost_diag(χ:ℝ)(n:Idx):boost χ n n=1+(cosh χ-1)*supportReal n:=by simp [boost,mixMatrix,P,actual_Xdiag,Matrix.smul_apply,smul_eq_mul]
lemma actual_boost_off(χ:ℝ)(i j:Idx)(h:i≠j):boost χ i j=sinh χ*X i j:=by simp [boost,mixMatrix,P,Matrix.one_apply,Matrix.diagonal,h,Matrix.smul_apply,smul_eq_mul]
lemma actual_boost_zero:boost 0=1:=by simp [boost,mixMatrix]
theorem actual_boost_jet(χ:ℝ)(i j:Idx):HasDerivAt (fun x=>boost x i j) ((X*boost χ) i j) χ:=by
 have E:(X*boost χ) i j=sinh χ*P i j+cosh χ*X i j:=by
   unfold boost mixMatrix;simp only [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,actual_XP.1,actual_XP.2,actual_Xsquare,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul];ring
 rw [E];change HasDerivAt (fun x=>(1:M27) i j+(cosh x-1)*P i j+sinh x*X i j) _ χ
 apply ((((hasDerivAt_const χ ((1:M27) i j)).fun_add (((hasDerivAt_cosh χ).sub_const 1).mul_const (P i j))).fun_add ((hasDerivAt_sinh χ).mul_const (X i j)))).congr_deriv;ring
/-- Actual BHS upper M^{MN}, lower M_{MN} along selected coset path; BHS Eq4.15/4.20 uses these inverse matrices. -/
def upper(d:Vec)(χ:ℝ):M27:=Dmat d*boost (-χ)*Dmat d
def lower(d:Vec)(χ:ℝ):M27:=Dinv d*boost χ*Dinv d
lemma actual_upper_inverse(d:Vec)(χ:ℝ):lower d χ*upper d χ=1 ∧ upper d χ*lower d χ=1:=by
 obtain ⟨D1,D2⟩:=actual_Dinverse d
 constructor
 · calc _=Dinv d*((boost χ*(Dinv d*Dmat d))*boost (-χ))*Dmat d:=by unfold lower upper;simp only [Matrix.mul_assoc]
        _=Dinv d*Dmat d:=by rw [D1,Matrix.mul_one,actual_boost_inv,Matrix.mul_one,D1]
        _=1:=D1
 · calc _=Dmat d*((boost (-χ)*(Dmat d*Dinv d))*boost χ)*Dinv d:=by unfold upper lower;simp only [Matrix.mul_assoc]
        _=Dmat d*Dinv d:=by rw [D2,Matrix.mul_one,actual_boost_inv_rev,Matrix.mul_one,D2]
        _=1:=D2
lemma actual_Xgauge(g k:Pair15):X (.inl g) (.inl k)=0:=by
 have H:=congrArg (fun a:ℤ=>(a:ℝ)) (cert_x_gauge0 g k);simpa [X,mono,xEntryZ] using H
/-- Actual original gauge-gauge upper block; nontrivial chiral factor is cosh precisely on the inside-triple gauge labels. -/
theorem actual_upper_pair(d:Vec)(χ:ℝ)(g k:Pair15):upper d χ (.inl g) (.inl k)=if g=k then (Dweight d (.inl g))^2*(1+(cosh χ-1)*supportReal (.inl g)) else 0:=by
 unfold upper Dmat;rw [Matrix.mul_diagonal,Matrix.diagonal_mul];by_cases h:g=k
 · subst k;rw [actual_boost_diag,cosh_neg];simp <;>ring
 · have H:(Sum.inl g:Idx)≠.inl k:=by simp [h]
   rw [actual_boost_off (-χ) (.inl g) (.inl k) H,actual_Xgauge];simp [h]
#print axioms actual_boost_inv
#print axioms actual_boost_jet
#print axioms actual_upper_inverse
#print axioms actual_upper_pair
end AdS5CFT4.Moduli.ChiralE6
