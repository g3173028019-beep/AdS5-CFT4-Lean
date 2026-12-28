import AdS5CFT4.SUSY.SchurS5Harmonic
/-! The other Dirac branch lives in the same positive ambient chiral
half after multiplying negative-half monogenic polynomials by the
unit normal. The sign reversal is a consequence of the checked
extrinsic spin connection, not an independently presumed spectrum. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.SphereSpin
def w0:Spin6→ℂ:=Sum.elim 0 v4
lemma null_negative:slash pol *ᵥ w0=0:=by
 rw [pol,slash_add,slash_smul,slash_axis,slash_axis]
 rw [show (0:Fin 6)=(0:Fin 5).castSucc from rfl,show (1:Fin 6)=(1:Fin 5).castSucc from rfl,gamma_cast,gamma_cast]
 ext i
 rcases i with i|i <;>rcases i with i|i <;>fin_cases i <;>
  norm_num [w0,v4,lift,SchurKK.Γ,SchurKK.radial,SchurKK.off,SchurKK.sig,pauli,
    Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,Matrix.one_apply,Complex.I_mul_I]
lemma negative_chiral:χ *ᵥ w0= -w0:=by
 ext i
 rcases i with i|i <;>rcases i with i|i <;>fin_cases i <;>
  norm_num [w0,v4,χ,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,Matrix.one_apply]
lemma w_nonzero:w0≠0:=by
 intro H
 have E:=congrArg (fun v:Spin6→ℂ=>v (Sum.inr (Sum.inl 0))) H
 norm_num [w0,v4] at E
lemma normal_chiral(x:Vec):χ*slash x= -(slash x*χ):=by
 simp [slash,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,
       chiralityAnti,smul_neg,Finset.sum_neg_distrib]
def posMode(k:ℕ)(x:Vec):Spin6→ℂ:=slash x *ᵥ mode w0 k x
def dposMode(k:ℕ)(x v:Vec):Spin6→ℂ:=
 slash v *ᵥ mode w0 k x+slash x *ᵥ dmode w0 k x v
theorem pos_derivative(k:ℕ)(x v:Vec)(a:Spin6):
 HasDerivAt (fun t:ℝ=>posMode k (x+(t:ℂ) • v) a) (dposMode k x v a) 0:=by
 unfold posMode dposMode
 simp only [Matrix.mulVec, dotProduct,Pi.add_apply,←Finset.sum_add_distrib]
 apply HasDerivAt.fun_sum
 intro b hb
 simpa only [Complex.ofReal_zero,zero_smul,add_zero] using (normal_derivative x v a b).fun_mul (mode_derivative w0 k x v b)
lemma cov_normal(x v:Vec)(h:inner x x=1)(hv:inner x v=0)(m d:Spin6→ℂ):
 slash v *ᵥ m+slash x *ᵥ d+Ω x v *ᵥ (slash x *ᵥ m)=
 slash x *ᵥ (d+Ω x v *ᵥ m):=by
 have E:slash v+Ω x v*slash x=slash x*Ω x v:=sub_eq_zero.mp (normal_parallel x v h hv)
 simp only [Matrix.mulVec_add,Matrix.mulVec_mulVec]
 rw [←E,Matrix.add_mulVec]
 abel
lemma normal_anticomm(x v:Vec)(hv:inner x v=0):
 c x v*slash x= -(slash x*c x v):=by
 unfold c
 rw [mul_assoc,tangent_anti x v hv,mul_neg]
theorem pos_chiral(k:ℕ)(x:Vec):χ *ᵥ posMode k x=posMode k x:=by
 rw [posMode,Matrix.mulVec_mulVec,normal_chiral,Matrix.neg_mulVec,←Matrix.mulVec_mulVec]
 have E:χ *ᵥ mode w0 k x= -mode w0 k x:=by
  rw [mode,Matrix.mulVec_smul,negative_chiral,smul_neg]
 rw [E,Matrix.mulVec_neg,neg_neg]
def diracPos(k:ℕ)(x:Vec):Spin6→ℂ:=
 ∑i,c x (tangent x i) *ᵥ (dposMode k x (tangent x i)+Ω x (tangent x i) *ᵥ posMode k x)
theorem positive_branch(k:ℕ)(x:Vec)(h:inner x x=1):
 diracPos k x=((k:ℂ)+5/2) • posMode k x:=by
 have E:diracPos k x= -(slash x *ᵥ diracMode w0 k x):=by
  unfold diracPos diracMode
  rw [Matrix.mulVec_sum,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have V:inner x (tangent x i)=0:=by rw [inner_symm];exact tangent_orthogonal x i h
  rw [dposMode,posMode,cov_normal x _ h V,Matrix.mulVec_mulVec,normal_anticomm x _ V,Matrix.neg_mulVec,
      ←Matrix.mulVec_mulVec]
 rw [E,negative_mode w0 k x h null_negative,Matrix.mulVec_smul,←posMode,←neg_smul]
 congr 1;ring
theorem positive_nonzero(k:ℕ):posMode k (axis 0)≠0:=by
 have E:mode w0 k (axis 0)=w0:=by rw [mode,Z,polarized_phase];simp [axis]
 intro H
 rw [posMode,E] at H
 have Q:=congrArg (fun w:Spin6→ℂ=>slash (axis 0) *ᵥ w) H
 rw [Matrix.mulVec_mulVec,normal_square _ unit_test,Matrix.one_mulVec,Matrix.mulVec_zero] at Q
 exact w_nonzero Q
#print axioms pos_derivative
#print axioms pos_chiral
#print axioms positive_branch
#print axioms positive_nonzero
end AdS5CFT4.SUSY.SphereSpin
