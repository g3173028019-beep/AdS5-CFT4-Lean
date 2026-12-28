import AdS5CFT4.SUSY.ScalarReality
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
/-! Actual W mass matrix, selected S4 slice. Standard topology input:
rank-2 complex bundle over S4 clutching along S3→SU(2) has |c2|
equal to |degree|, orientation sign by convention. Old global
positive 4-frame and Whitney sum cancel complementary c2; no new
adiabatic theorem or full W multiplet claim. -/
noncomputable section
namespace AdS5CFT4.Moduli.WYangClutching
open Matrix Complex SUSY.Scalar
open scoped Matrix BigOperators
abbrev M4:=Matrix (Fin 4) (Fin 4) ℂ
abbrev M2:=Matrix (Fin 2) (Fin 2) ℂ
abbrev Fr:=Matrix (Fin 4) (Fin 2) ℂ
def U(a b c d e:ℝ):M4:=pack ![(a:ℂ)+I*(b:ℂ),(c:ℂ)+I*(d:ℂ),(e:ℂ)]
def U0:M4:=pack ![0,0,I]
-- Columns (e0,e3,e1,−e2) of the original flavor space.
def S:M4:=!![1,0,0,0;0,0,1,0;0,0,0,-1;0,1,0,0]
def top:M4:=(-I) • (U0*S)
def quat(a b c d:ℝ):M2:=!![-(c:ℂ)+I*(d:ℂ),-(a:ℂ)+I*(b:ℂ);(a:ℂ)+I*(b:ℂ),-(c:ℂ)-I*(d:ℂ)]
def gamma(a b c d e:ℝ):M4:=!![(e:ℂ),0,-(c:ℂ)+I*(d:ℂ),-(a:ℂ)+I*(b:ℂ);
 0,(e:ℂ),(a:ℂ)+I*(b:ℂ),-(c:ℂ)-I*(d:ℂ);
 -(c:ℂ)-I*(d:ℂ),(a:ℂ)-I*(b:ℂ),-(e:ℂ),0;
 -(a:ℂ)-I*(b:ℂ),-(c:ℂ)+I*(d:ℂ),0,-(e:ℂ)]
/-- These are the original two rows of H=[[0,U],[U†,0]] on
 the invariant embedding (top v,S v); the other embedding
 (−top v,S v) reads the opposite Hermitian mass block. -/
lemma actual_upper(a b c d e:ℝ):U a b c d e*S=top*gamma a b c d e:=by
 ext i j;fin_cases i <;>fin_cases j <;>
 norm_num [U,U0,pack,top,S,gamma,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_four,Complex.star_def] <;>ring_nf <;>simp [Complex.I_sq] <;>ring
lemma actual_lower(a b c d e:ℝ):(U a b c d e)ᴴ*top=S*gamma a b c d e:=by
 ext i j;fin_cases i <;>fin_cases j <;>
 norm_num [U,U0,pack,top,S,gamma,Matrix.conjTranspose_apply,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_four,Complex.star_def] <;>ring_nf <;>simp [Complex.I_sq] <;>ring
lemma actual_sector_norm:topᴴ*top=1 ∧ Sᴴ*S=1:=by
 constructor <;>ext i j <;>fin_cases i <;>fin_cases j <;>
 norm_num [top,U0,pack,S,Matrix.conjTranspose_apply,Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,Fin.sum_univ_four,Complex.star_def,Complex.I_sq] <;>ring_nf <;>simp [Complex.I_sq] <;>ring
abbrev Ix:=Fin 4⊕Fin 4
def H(a b c d e:ℝ):Matrix Ix Ix ℂ:=fromBlocks 0 (U a b c d e) (U a b c d e)ᴴ 0
def stack(A B:M4):Matrix Ix (Fin 4) ℂ:=fun i=>Sum.elim A B i
lemma Hstack(a b c d e:ℝ)(A B:M4):H a b c d e*stack A B=stack (U a b c d e*B) ((U a b c d e)ᴴ*A):=by
 ext i j;cases i <;>simp [H,stack,Matrix.mul_apply,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] <;> rfl
lemma stackRight(A B C:M4):stack A B*C=stack (A*C) (B*C):=by ext i j;cases i <;>rfl
theorem actual_split(a b c d e:ℝ):H a b c d e*stack top S=stack top S*gamma a b c d e ∧
 H a b c d e*stack (-top) S= -(stack (-top) S*gamma a b c d e):=by
 constructor
 · rw [Hstack,stackRight,actual_upper,actual_lower]
 · rw [Hstack,stackRight,Matrix.mul_neg,Matrix.neg_mul,actual_upper,actual_lower]
   apply Matrix.ext;intro i j
   cases i with
   | inl i=>
     change (top*gamma a b c d e) i j= -((-(top*gamma a b c d e)) i j)
     simp [Matrix.neg_apply]
   | inr i=>
     change (-(S*gamma a b c d e)) i j= -((S*gamma a b c d e) i j)
     rfl
/-- True quaternionic equator: unitary determinant-one. -/
lemma quaternion_norm(a b c d:ℝ):
 (quat a b c d)ᴴ*(quat a b c d)=((a:ℂ)^2+b^2+c^2+d^2) • (1:M2) ∧
 (quat a b c d).det=(a:ℂ)^2+b^2+c^2+d^2:=by
 constructor
 · ext i j;fin_cases i <;>fin_cases j <;>
   norm_num [quat,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_two,Complex.star_def] <;>ring_nf <;>simp [Complex.I_sq] <;>ring
 · rw [Matrix.det_fin_two];norm_num [quat] <;>ring_nf <;>simp [Complex.I_sq] <;>ring
lemma equator_SU2(a b c d:ℝ)(h:a^2+b^2+c^2+d^2=1):
 (quat a b c d)ᴴ*(quat a b c d)=1 ∧ (quat a b c d).det=1:=by
 have hc:(a:ℂ)^2+b^2+c^2+d^2=1:=by exact_mod_cast h
 have q:=quaternion_norm a b c d
 rw [hc,one_smul] at q;exact q
-- N and S are unnormalized actual positive eigenframes on e>−1,e<1.
def north(a b c d e:ℝ):Fr:=!![1+(e:ℂ),0;0,1+(e:ℂ);-(c:ℂ)-I*(d:ℂ),(a:ℂ)-I*(b:ℂ);-(a:ℂ)-I*(b:ℂ),-(c:ℂ)+I*(d:ℂ)]
def south(a b c d e:ℝ):Fr:=!![-(c:ℂ)+I*(d:ℂ),-(a:ℂ)+I*(b:ℂ);(a:ℂ)+I*(b:ℂ),-(c:ℂ)-I*(d:ℂ);1-(e:ℂ),0;0,1-(e:ℂ)]
lemma actual_frames(a b c d e:ℝ)(h:a^2+b^2+c^2+d^2+e^2=1):
 gamma a b c d e*north a b c d e=north a b c d e ∧ gamma a b c d e*south a b c d e=south a b c d e:=by
 have hc:(a:ℂ)^2+b^2+c^2+d^2+e^2=1:=by exact_mod_cast h
 constructor <;>ext i j <;>fin_cases i <;>fin_cases j <;>
 norm_num [gamma,north,south,Matrix.mul_apply,Fin.sum_univ_four,Complex.star_def] <;>ring_nf <;>simp [Complex.I_sq] <;> linear_combination hc
lemma actual_grams(a b c d e:ℝ)(h:a^2+b^2+c^2+d^2+e^2=1):
 (north a b c d e)ᴴ*(north a b c d e)=(2*(1+(e:ℂ))) • (1:M2) ∧
 (south a b c d e)ᴴ*(south a b c d e)=(2*(1-(e:ℂ))) • (1:M2):=by
 have hc:(a:ℂ)^2+b^2+c^2+d^2+e^2=1:=by exact_mod_cast h
 constructor <;>ext i j <;>fin_cases i <;>fin_cases j <;>
 norm_num [north,south,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,Fin.sum_univ_four,Complex.star_def] <;>ring_nf <;>simp [Complex.I_sq] <;> linear_combination hc
lemma actual_transition_raw(a b c d e:ℝ):(north a b c d e)ᴴ*(south a b c d e)=(2:ℂ) • quat a b c d:=by
 ext i j;fin_cases i <;>fin_cases j <;>
 norm_num [north,south,quat,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_four,Complex.star_def] <;>ring_nf <;>simp [Complex.I_sq] <;>ring
-- On e=0 normalize both true frames by 1/√2; Gram=I,
-- and transition=N†S is literally the equatorial SU(2) matrix.
def amp:ℂ:=((Real.sqrt 2)⁻¹:ℝ)
lemma normAmp:star amp*amp=(1/2:ℂ):=by
 have h:Real.sqrt (2:ℝ)≠0:=by positivity
 unfold amp
 rw [show star (((Real.sqrt (2:ℝ))⁻¹:ℝ):ℂ)=(((Real.sqrt (2:ℝ))⁻¹:ℝ):ℂ) by simp,←Complex.ofReal_mul,←pow_two,inv_pow,Real.sq_sqrt (by norm_num)]
 norm_num
lemma actual_normal_transition(a b c d:ℝ):((amp • north a b c d 0))ᴴ*(amp • south a b c d 0)=quat a b c d:=by
 rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,normAmp,actual_transition_raw,smul_smul]
 norm_num
/-- Actual four real equator coordinates are rotated to the
 SU2 standard pair (Re u,Im u,Re v,Im v)=(−c,d,−a,b).
 Its degree +1 is that of an orientation-preserving orthogonal map. -/
def orient:Matrix (Fin 4) (Fin 4) ℝ:=!![0,0,-1,0;0,0,0,1;-1,0,0,0;0,1,0,0]
lemma measured_orientation:orient.det=1:=by
 unfold orient;rw [Matrix.det_succ_row_zero,Fin.sum_univ_four];simp [Matrix.det_fin_three,Matrix.submatrix,Fin.succAbove,Fin.succ]
lemma measured_orthogonal:orientᵀ*orient=1:=by
 ext i j;fin_cases i <;>fin_cases j <;>norm_num [orient,Matrix.transpose_apply,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_four]
lemma actual_orient_read (a b c d:ℝ):orient.mulVec ![a,b,c,d]=![(quat a b c d 0 0).re,(quat a b c d 0 0).im,(quat a b c d 0 1).re,(quat a b c d 0 1).im]:=by
 funext i;fin_cases i <;>norm_num [orient,quat,Matrix.mulVec,dotProduct,Fin.sum_univ_four,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] <;>ring
#print axioms actual_orient_read
#print axioms actual_split
#print axioms actual_sector_norm
#print axioms equator_SU2
#print axioms actual_frames
#print axioms actual_grams
#print axioms actual_normal_transition
#print axioms measured_orientation
#print axioms measured_orthogonal
end AdS5CFT4.Moduli.WYangClutching
