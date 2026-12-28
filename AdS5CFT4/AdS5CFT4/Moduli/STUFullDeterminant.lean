import AdS5CFT4.Moduli.STUStabilityCriterion
/-! Explicit four-dimensional energy-Hessian matrix in the bijective
normalized tangent coordinates. Its determinant really has the
original sign polynomial, while positive definiteness needs more.
The congruence factors are actual finite matrices. -/
noncomputable section
namespace AdS5CFT4.Moduli.STU
open Real Matrix
open scoped BigOperators
abbrev HIndex:=Fin 1 ⊕ Fin 3
def liftV(α:ℝ)(y:Charge):HIndex→ℝ:=Sum.elim (fun _=>α) y
def Tmat(x:Charge):Matrix HIndex HIndex ℝ:=
  Matrix.fromBlocks (!![2/3]:Matrix (Fin 1) (Fin 1) ℝ)
    (!![x 0/3,x 1/3,x 2/3]:Matrix (Fin 1) (Fin 3) ℝ) 0 1
def diagMat(x:Charge):Matrix HIndex HIndex ℝ:=
  Matrix.fromBlocks (!![1]:Matrix (Fin 1) (Fin 1) ℝ) 0 0 ((1/3:ℝ)•schurMat x)
def fullMat(x:Charge):Matrix HIndex HIndex ℝ:=(Tmat x)ᵀ*diagMat x*Tmat x
theorem Tmat_action(x y:Charge)(α:ℝ):
    Tmat x *ᵥ liftV α y=liftV (2*α/3+zsum x y/3) y:=by
  unfold Tmat liftV
  rw [fromBlocks_mulVec]
  funext i
  cases i with
  | inl a=>
    have e:a=0:=Subsingleton.elim _ _
    subst a
    simp only [Sum.elim_inl,Pi.add_apply,Matrix.mulVec, dotProduct,Fin.sum_univ_one,
      Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,Function.comp_apply,Sum.elim_inr]
    unfold zsum
    norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
    change 2/3*α+(x 0/3*y 0+(x 1/3*y 1+x 2/3*y 2))=_
    ring
  | inr a=>simp
theorem schur_action(x y:Charge):
    y ⬝ᵥ (schurMat x *ᵥ y)=schur x y:=by
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change y 0*(schurMat x 0 0*y 0+(schurMat x 0 1*y 1+schurMat x 0 2*y 2))+
    (y 1*(schurMat x 1 0*y 0+(schurMat x 1 1*y 1+schurMat x 1 2*y 2))+
     y 2*(schurMat x 2 0*y 0+(schurMat x 2 1*y 1+schurMat x 2 2*y 2)))=_
  rw [actual_schur_poly]
  simp [schurMat,Quad]
  ring
theorem diagonal_form(x y:Charge)(u:ℝ):
    liftV u y ⬝ᵥ (diagMat x *ᵥ liftV u y)=u^2+schur x y/3:=by
  unfold diagMat liftV
  rw [fromBlocks_mulVec]
  simp only [Function.comp_def,Sum.elim_inl,Sum.elim_inr,zero_mulVec,add_zero,zero_add,one_mulVec,
    sumElim_dotProduct_sumElim]
  have h:(!![1]:Matrix (Fin 1) (Fin 1) ℝ)*ᵥ (fun _:Fin 1=>u)=(fun _:Fin 1=>u):=by
    funext i;fin_cases i;simp [Matrix.mulVec,dotProduct,Fin.sum_univ_one]
  rw [h]
  simp only [dotProduct,Fin.sum_univ_one,smul_mulVec,Pi.smul_apply,smul_eq_mul]
  rw [show (∑i:Fin 3,y i*((1/3:ℝ)*(schurMat x *ᵥ y) i))=(1/3:ℝ)*∑i:Fin 3,y i*(schurMat x *ᵥ y) i by
    rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring]
  change u*u+1/3*(y ⬝ᵥ (schurMat x *ᵥ y))=_
  rw [schur_action]
  ring
theorem true_matrix_form(x y:Charge)(α:ℝ):
    liftV α y ⬝ᵥ (fullMat x *ᵥ liftV α y)=fullForm α x y:=by
  unfold fullMat
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,dotProduct_transpose_mulVec,dotProduct_comm,Tmat_action,diagonal_form]
  rfl
theorem actual_Tdet(x:Charge):(Tmat x).det=2/3:=by
  unfold Tmat
  rw [det_fromBlocks_zero₂₁,det_one,mul_one,det_fin_one]
  simp
theorem actual_diag_det(x:Charge):(diagMat x).det=(1/3:ℝ)^3*(schurMat x).det:=by
  unfold diagMat
  rw [det_fromBlocks_zero₂₁,det_fin_one,det_smul]
  norm_num
theorem actual_full_det(x:Charge):(fullMat x).det=16/243*detPolynomial (fun i=>x i^2):=by
  unfold fullMat
  repeat rw [det_mul]
  rw [det_transpose,actual_Tdet,actual_diag_det,actual_matrix_det]
  ring
theorem determinant_positive_bad:
    let x:Charge:=fun _=>sqrt (3/2)
    0<(fullMat x).det ∧
      (liftV 0 redistribution) ⬝ᵥ (fullMat x *ᵥ liftV 0 redistribution)<0:=by
  dsimp only
  rw [actual_full_det,true_matrix_form]
  have e:sqrt (3/2:ℝ)^2=3/2:=sq_sqrt (by norm_num)
  have q:detPolynomial (fun _:Fin 3=>sqrt (3/2:ℝ)^2)=7/8:=by unfold detPolynomial;rw [e];norm_num
  rw [q]
  refine ⟨by norm_num,?_⟩
  unfold fullForm schur zdiag zsum redistribution
  norm_num [e]
  rw [show (sqrt (3:ℝ)/sqrt (2:ℝ))^2=3/2 by rw [div_pow,sq_sqrt (by norm_num),sq_sqrt (by norm_num)]]
  norm_num
#print axioms true_matrix_form
#print axioms actual_full_det
#print axioms determinant_positive_bad
end AdS5CFT4.Moduli.STU
