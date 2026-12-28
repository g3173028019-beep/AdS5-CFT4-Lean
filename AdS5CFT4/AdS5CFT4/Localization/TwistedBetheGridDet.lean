import AdS5CFT4.Localization.TwistedBetheGridFourier
/-! Exact center-lifted determinant of the physical color block, with
actual Fourier change of basis. The center eigenvalue is replaced by
one; other zeros are allowed. This is not a nondegeneracy assertion
or the unsubtracted full Bethe residue normalization. -/
noncomputable section
open Complex Matrix Finset
namespace AdS5CFT4.Localization.TwistedBethe
variable {m n:ℕ}[NeZero m][NeZero n]
abbrev GG:=GridGroup m n

def colorMat(w:GG (m:=m) (n:=n)→ℂ):Matrix (GG (m:=m) (n:=n)) (GG (m:=m) (n:=n)) ℂ:=
  fun p q↦∑g,w g*((if p=q then 1 else 0)-(if p+g=q then 1 else 0))

theorem color_mat_action(w v:GG (m:=m) (n:=n)→ℂ)(p:GG (m:=m) (n:=n)):
    (colorMat w).mulVec v p=convLap w v p:=by
  unfold Matrix.mulVec dotProduct colorMat convLap
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl;intro g _
  simp_rw [mul_assoc]
  rw [←mul_sum]
  simp only [sub_mul,sum_sub_distrib,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]

def centerMat : Matrix (GG (m:=m) (n:=n)) (GG (m:=m) (n:=n)) ℂ:=
  fun _ _↦1/((m:ℂ)*(n:ℂ))

theorem center_character(a p:GG (m:=m) (n:=n)):
    (centerMat (m:=m) (n:=n)).mulVec (character a) p=(if a=0 then 1 else 0)*character a p:=by
  unfold Matrix.mulVec dotProduct centerMat
  rw [←mul_sum,group_char_sum]
  have H:(m:ℂ)*(n:ℂ)≠0:=mul_ne_zero (by exact_mod_cast NeZero.ne m) (by exact_mod_cast NeZero.ne n)
  by_cases D:a=0
  · simp [D,character_zero]
    field_simp [show (m:ℂ)≠0 by exact_mod_cast NeZero.ne m,show (n:ℂ)≠0 by exact_mod_cast NeZero.ne n]
  · simp [D,character_zero]

theorem changed_basis (w:GG (m:=m) (n:=n)→ℂ):
    (colorMat w+centerMat)*Fmat=Fmat*Matrix.diagonal (fun a↦eigen w a+(if a=0 then 1 else 0)):=by
  ext p a
  rw [Matrix.mul_diagonal]
  change ((colorMat w+centerMat).mulVec (character a)) p=_
  rw [Matrix.add_mulVec,Pi.add_apply,color_mat_action,eigen_equation,center_character]
  change _=character a p*(eigen w a+if a=0 then 1 else 0)
  ring

theorem center_lifted_det (w:GG (m:=m) (n:=n)→ℂ):
    (colorMat w+centerMat).det=∏a∈(univ:Finset (GG (m:=m) (n:=n))).erase 0,eigen w a:=by
  have I:=congrArg Matrix.det (physical_fourier_left m n)
  rw [Matrix.det_mul,Matrix.det_one] at I
  have F0:(Fmat (m:=m) (n:=n)).det≠0:=by
    intro H;rw [H,mul_zero] at I;exact zero_ne_one I
  have H:=congrArg Matrix.det (changed_basis w)
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,mul_comm (Fmat (m:=m) (n:=n)).det] at H
  have H':(colorMat w+centerMat).det=∏a:GG (m:=m) (n:=n),(eigen w a+if a=0 then 1 else 0):=
    mul_right_cancel₀ F0 H
  rw [H',←prod_erase_mul univ _ (mem_univ (0:GG (m:=m) (n:=n)))]
  simp only [mode_zero,if_pos rfl,zero_add,ite_true,mul_one]
  apply prod_congr rfl;intro a A
  rw [if_neg (mem_erase.mp A).1,add_zero]
#print axioms center_lifted_det
end AdS5CFT4.Localization.TwistedBethe
