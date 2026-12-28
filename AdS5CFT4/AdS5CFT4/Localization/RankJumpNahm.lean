import Mathlib
/-! # Rank-jump fuzzy funnel in actual spin-(k−1)/2 matrices
The residue is a real Hermitian irreducible SU(2) block; lower-rank
spectator block is zero. We recover the Nahm solution and exact
highest-weight Cartan moments, with no continuum approximation. -/
open Real Matrix Finset
open scoped ComplexConjugate Matrix.Norms.Elementwise
noncomputable section
namespace AdS5CFT4.Localization.RankJumpNahm
abbrev M(k:ℕ):=Matrix (Fin k) (Fin k) ℂ
def t (k:ℕ)(i:Fin k):ℝ:=((k:ℝ)-1)/2-(i:ℝ)
def Z(k:ℕ):M k:=diagonal (fun i ↦(t k i:ℂ))
def E(k:ℕ):M k:=Matrix.of fun i j ↦if j.val=i.val+1 then (sqrt ((j:ℝ)*((k:ℝ)-j)):ℂ) else 0
def F(k:ℕ):M k:=(E k).transpose
def comm {k:ℕ}(a b:M k):M k:=a*b-b*a
theorem Ereal (k:ℕ)(i j:Fin k):conj (E k i j)=E k i j:=by unfold E;simp;split_ifs <;>simp
theorem EF_off {k:ℕ}(i j:Fin k)(H:i≠j):((E k)*(F k)) i j=0:=by
  rw [Matrix.mul_apply];apply sum_eq_zero;intro a _
  simp only [E,F,transpose_apply,of_apply]
  split_ifs with A B <;>simp
  have X:i.val=j.val:=by omega
  exact (H (Fin.ext X)).elim
theorem FE_off {k:ℕ}(i j:Fin k)(H:i≠j):((F k)*(E k)) i j=0:=by
  rw [Matrix.mul_apply];apply sum_eq_zero;intro a _
  simp only [E,F,transpose_apply,of_apply]
  split_ifs with A B <;>simp
  exact H (Fin.ext (by omega)) |>.elim
theorem EF_diag {k:ℕ}(i:Fin k):
    ((E k)*(F k)) i i=(((i:ℝ)+1)*((k:ℝ)-(i:ℝ)-1):ℝ):=by
  rw [Matrix.mul_apply];simp only [E,F,transpose_apply,of_apply,ite_mul,zero_mul,mul_zero]
  by_cases V:i.val+1<k
  · let a:Fin k:=⟨i.val+1,V⟩
    rw [sum_eq_single a]
    · have A:a.val=i.val+1:=rfl
      simp only [A,if_pos]
      have Q:((i.val+1:ℕ):ℝ)≤(k:ℝ):=by exact_mod_cast V.le
      rw [←Complex.ofReal_mul,←sq,sq_sqrt (mul_nonneg (by positivity) (sub_nonneg.mpr Q))]
      push_cast;ring
    · intro b _ B;have H:b.val≠i.val+1:=by intro J;apply B;exact Fin.ext J
      simp [H]
    · simp
  · have X:i.val+1=k:=by omega
    rw [sum_eq_zero (fun a _ ↦by
      have H:a.val≠i.val+1:=by omega
      simp [H])]
    have Y:(i:ℂ)+1=(k:ℂ):=by exact_mod_cast X
    push_cast;rw [←Y];ring
theorem FE_diag {k:ℕ}(i:Fin k):
    ((F k)*(E k)) i i=((i:ℝ)*((k:ℝ)-(i:ℝ)):ℝ):=by
  rw [Matrix.mul_apply];simp only [E,F,Matrix.transpose_apply,of_apply,ite_mul,zero_mul,mul_zero]
  by_cases V : (0:ℕ) < i.val
  · let a:Fin k:=⟨i.val-1,by omega⟩
    have A:i.val=a.val+1:=by change i.val=i.val-1+1;omega
    rw [sum_eq_single a]
    · simp only [if_pos A]
      have Q:(i:ℝ)≤(k:ℝ):=by exact_mod_cast i.isLt.le
      rw [←Complex.ofReal_mul,←sq,sq_sqrt (mul_nonneg (by positivity) (sub_nonneg.mpr Q))]
    · intro b _ B
      have H:¬i.val=b.val+1:=by intro J;apply B;apply Fin.ext;change b.val=i.val-1;omega
      simp only [if_neg H,zero_mul]
    · simp
  · have X:i.val=0:=by omega
    rw [sum_eq_zero (fun a _ ↦by
      have H:¬i.val=a.val+1:=by omega
      simp only [if_neg H,zero_mul])]
    simp [X]

theorem EF {k:ℕ}:comm (E k) (F k)=(2:ℂ)•Z k:=by
  ext i j;by_cases H:i=j
  · subst j;simp only [comm,Matrix.sub_apply,EF_diag,FE_diag,Matrix.smul_apply,Z,diagonal_apply_eq, t]
    push_cast;ring
  · simp [comm,EF_off i j H,FE_off i j H,Z,diagonal_apply_ne _ H]
theorem ZE {k:ℕ}:comm (Z k) (E k)=E k:=by
  ext i j;unfold comm Z
  rw [Matrix.sub_apply,diagonal_mul,mul_diagonal];unfold E t;simp only [of_apply]
  split_ifs with G
  · have D:(j:ℝ)=(i:ℝ)+1:=by exact_mod_cast G
    push_cast;rw [show (j:ℂ)=(i:ℂ)+1 by exact_mod_cast D];ring
  · simp
theorem ZF {k:ℕ}:comm (Z k) (F k)= -F k:=by
  ext i j
  change ((Z k)*(F k)) i j-((F k)*(Z k)) i j= -(F k i j)
  rw [Z,Matrix.diagonal_mul,Matrix.mul_diagonal];unfold F
  simp only [Matrix.transpose_apply,E,of_apply,t]
  split_ifs with G
  · have D:(i:ℂ)=(j:ℂ)+1:=by exact_mod_cast G
    push_cast;rw [D];ring
  · simp

def X(k:ℕ):M k:=(1/2:ℂ)•(E k+F k)
def Y(k:ℕ):M k:=((-Complex.I)/2)•(E k-F k)
theorem hermitianZ(k:ℕ):(Z k).IsHermitian:=by
  ext i j;by_cases H:i=j
  · subst j;simp [Z,conjTranspose_apply,Complex.star_def]
  · simp [Z,conjTranspose_apply,diagonal_apply_ne _ H,diagonal_apply_ne _ (Ne.symm H)]
theorem adj(k:ℕ):(E k)ᴴ=F k:=by ext i j;simp [F,conjTranspose_apply,Complex.star_def,Ereal]
theorem adjF(k:ℕ):(F k)ᴴ=E k:=by rw [←adj,conjTranspose_conjTranspose]
theorem hermitianX(k:ℕ):(X k).IsHermitian:=by
  unfold X;change _ᴴ=_;simp [conjTranspose_add,conjTranspose_smul,adj,adjF,Complex.star_def,add_comm]
theorem hermitianY(k:ℕ):(Y k).IsHermitian:=by
  unfold Y;change _ᴴ=_;rw [conjTranspose_smul,conjTranspose_sub,adj,adjF]
  simp [Complex.star_def,←neg_smul,sub_eq_add_neg,add_comm]
  module
theorem XY {k:ℕ}:comm (X k) (Y k)=Complex.I•Z k:=by
  calc _=(Complex.I/2)•comm (E k) (F k):=by
         unfold X Y comm
         simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,add_mul,mul_add,sub_mul,mul_sub,smul_sub,smul_add]
         module
       _=_:=by rw [EF,smul_smul];congr 1;ring
theorem ZX {k:ℕ}:comm (Z k) (X k)=Complex.I•Y k:=by
  calc _=(1/2:ℂ)•(comm (Z k) (E k)+comm (Z k) (F k)):=by
         unfold X comm;simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,add_mul,mul_add,sub_mul,mul_sub,smul_sub,smul_add];module
       _=_:=by
         rw [ZE,ZF];unfold Y;rw [smul_smul,show Complex.I*(-Complex.I/2)=1/2 by rw [mul_div_assoc',mul_neg,Complex.I_mul_I];ring];simp [sub_eq_add_neg]
theorem YZ {k:ℕ}:comm (Y k) (Z k)=Complex.I•X k:=by
  calc _=((-Complex.I)/2)•(-comm (Z k) (E k)+comm (Z k) (F k)):=by
         unfold Y comm;simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,add_mul,mul_add,sub_mul,mul_sub,smul_sub,smul_add];module
       _=_:=by rw [ZE,ZF];unfold X;rw [←neg_add,smul_neg,←neg_smul,neg_div,neg_neg,smul_smul];congr 1;ring
theorem transverse {k:ℕ}:X k*X k+Y k*Y k=(1/2:ℂ)•(E k*F k+F k*E k):=by
  unfold X Y
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,add_mul,mul_add,sub_mul,mul_sub,smul_sub,smul_add]
  have E:((-Complex.I)/2)*((-Complex.I)/2)= -1/4:=by ring_nf;simp [Complex.I_sq];ring
  simp only [E];module
theorem casimir {k:ℕ}:X k*X k+Y k*Y k+Z k*Z k=(((k:ℂ)^2-1)/4)•(1:M k):=by
  rw [transverse]
  ext i j;by_cases Q:i=j
  · subst j;simp only [Matrix.add_apply,Matrix.smul_apply,EF_diag,FE_diag,Z,diagonal_mul_diagonal,diagonal_apply_eq,Matrix.one_apply_eq,t]
    push_cast;ring
  · simp [Matrix.add_apply,EF_off i j Q,FE_off i j Q,Z,diagonal_mul_diagonal,diagonal_apply_ne _ Q,Matrix.one_apply_ne Q]
def phi {k:ℕ}(T:M k)(z:ℝ):M k:=(z⁻¹:ℂ)•T
theorem nahm {k:ℕ}{T U V:M k}(H:comm U V=Complex.I•T){z:ℝ}(Z0:z≠0):
    HasDerivAt (phi T) (Complex.I•comm (phi U z) (phi V z)) z:=by
  have A:HasDerivAt (fun t:ℝ ↦(t⁻¹:ℂ)) (-(z:ℂ)⁻¹^2) z:=by
    convert ((hasDerivAt_id z).inv Z0).ofReal_comp using 1
    · ext y;simp
    · change -(z:ℂ)⁻¹^2=((-(1:ℝ)/(z^2):ℝ):ℂ)
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr Z0] <;>ring
  have B:=A.smul_const T
  have C:Complex.I•comm (phi U z) (phi V z)=(-(z:ℂ)⁻¹^2)•T:=by
    unfold phi comm
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,←smul_sub]
    rw [←comm,H,smul_smul]
    rw [show Complex.I * ((z:ℂ)⁻¹ * (z:ℂ)⁻¹) * Complex.I = -(z:ℂ)⁻¹^2 by
      calc _=Complex.I^2*((z:ℂ)⁻¹)^2:=by ring
           _=_:=by rw [Complex.I_sq];ring]
  rw [C]
  exact B

theorem cartan_moments (k J:ℕ)(z:ℝ):
    ((phi (Z k) z)^J).trace=∑i:Fin k,((z⁻¹:ℂ)*(t k i:ℂ))^J:=by
  unfold phi Z
  rw [←Matrix.diagonal_smul,Matrix.diagonal_pow,Matrix.trace_diagonal]
  rfl
#print axioms EF
#print axioms XY
#print axioms casimir
#print axioms nahm
#print axioms cartan_moments
end AdS5CFT4.Localization.RankJumpNahm
