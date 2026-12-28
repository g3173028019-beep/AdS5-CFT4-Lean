import AdS5CFT4.Localization.CurvatureNotebookAnglePoly
import AdS5CFT4.Localization.CurvatureNotebookAngleWeakCoeffs
import AdS5CFT4.Localization.CurvatureAngleSourceJets
import AdS5CFT4.Localization.CurvatureNotebookWeakBinding
/-! Bind the g=0 boundary of the completely measured angular
jet to the independent rational Laurent certificate. No weak
coefficient is postulated or fit; the true Cauchy/quotient
coefficient functions supply every argument. -/
noncomputable section
open Complex Real Set MeasureTheory
namespace AdS5CFT4.Localization.CurvatureNotebookAnglePoly
open AdS5CFT4.Localization.CurvatureWeakJet
open AdS5CFT4.Localization.CurvatureNotebook
open AdS5CFT4.Localization.CurvatureContour (z zinv_inv circle2)

def evalFJ(J:Jet):FuncJet:=⟨ev 0 J.c0,ev 0 J.c1,ev 0 J.c2⟩

lemma evalFJ_add(J K:Jet):evalFJ (J+K)=evalFJ J+evalFJ K:=by
  unfold evalFJ
  change FuncJet.mk (ev 0 (add J.c0 K.c0)) (ev 0 (add J.c1 K.c1)) (ev 0 (add J.c2 K.c2))=
    FuncJet.mk (fun p=>ev 0 J.c0 p+ev 0 K.c0 p) (fun p=>ev 0 J.c1 p+ev 0 K.c1 p)
      (fun p=>ev 0 J.c2 p+ev 0 K.c2 p)
  congr 1 <;> funext p <;> exact ev_add _ _ _ _
lemma evalFJ_mul(J K:Jet):evalFJ (J*K)=evalFJ J*evalFJ K:=by
  unfold evalFJ
  change FuncJet.mk (ev 0 (mul J.c0 K.c0)) (ev 0 (add (mul J.c0 K.c1) (mul J.c1 K.c0)))
    (ev 0 (add (add (mul J.c0 K.c2) (mul J.c1 K.c1)) (mul J.c2 K.c0)))=
    FuncJet.mk (fun p=>ev 0 J.c0 p*ev 0 K.c0 p)
      (fun p=>ev 0 J.c0 p*ev 0 K.c1 p+ev 0 J.c1 p*ev 0 K.c0 p)
      (fun p=>ev 0 J.c0 p*ev 0 K.c2 p+ev 0 J.c1 p*ev 0 K.c1 p+ev 0 J.c2 p*ev 0 K.c0 p)
  congr 1 <;> funext p <;> simp only [ev_add,ev_mul]
lemma evalFJ_scale(q:ℚ)(J:Jet):evalFJ (jscale q J)=fjScale q (evalFJ J):=by
  unfold evalFJ jscale fjScale
  congr 1 <;> funext p <;> exact ev_smul _ _ _ _

open AdS5CFT4.Localization.CurvatureNotebookBessel
  (jRX jRY jRho nq0 nq1 nq2 qS qB swapped actual_r_weak_coeffs actual_rho_weak_coeffs
    jBoth jLeft jRight jE1 jE2 jEm angBoth angLeft angRight angU angV angJx angJy angL1 angL2 angLm
    jPlus jMinus jZero jKPlus jKMinus jKZero angularJet)

lemma poly_rx_bind:evalFJ weakAngRX=jRX 0:=by
  unfold evalFJ weakAngRX jRX
  congr 1
  · funext p
    rw [ev_iX,zinv_inv,(actual_r_weak_coeffs p).1]
  · funext p
    rw [ev_smul,ev_mul,ev_iX,zinv_inv,(actual_r_weak_coeffs p).2.1]
    norm_num <;> ring
  · funext p
    rw [ev_smul,ev_mul,ev_mul,ev_iX,zinv_inv,(actual_r_weak_coeffs p).2.2]
    norm_num <;> ring
lemma poly_ry_bind:evalFJ weakAngRY=jRY 0:=by
  unfold evalFJ weakAngRY jRY Function.comp
  congr 1
  · funext p
    rw [ev_iY,zinv_inv,(actual_r_weak_coeffs (swapped p)).1] <;> rfl
  · funext p
    rw [ev_smul,ev_mul,ev_iY,zinv_inv,(actual_r_weak_coeffs (swapped p)).2.1]
    unfold swapped
    norm_num <;> ring
  · funext p
    rw [ev_smul,ev_mul,ev_mul,ev_iY,zinv_inv,(actual_r_weak_coeffs (swapped p)).2.2]
    unfold swapped
    norm_num <;> ring
lemma poly_rho_bind:evalFJ weakAngRho=jRho 0:=by
  unfold evalFJ weakAngRho jRho
  congr 1
  · funext p
    rw [(actual_rho_weak_coeffs p).1]
    rfl
  · funext p
    rw [ev_smul,(actual_rho_weak_coeffs p).2.1]
    simp [ev,one,mono,eval,monEval,AdS5CFT4.Localization.CuspLaurent.char_zero]
  · funext p
    rw [(actual_rho_weak_coeffs p).2.2]
    rfl

lemma poly_both_bind:evalFJ both=jBoth:=by
  unfold evalFJ both const jBoth fjConst
  congr 1
  funext p
  simp_rw [ev_mul,ev_U,ev_V,ev_Jx,ev_Jy]
  unfold angBoth angU angV angJx angJy
  ring
lemma poly_left_bind:evalFJ left=jLeft:=by
  unfold evalFJ left const jLeft fjConst
  congr 1
  funext p
  simp_rw [ev_mul,ev_U,ev_V,ev_Jx] <;> rfl
lemma poly_right_bind:evalFJ right=jRight:=by
  unfold evalFJ right const jRight fjConst
  congr 1
  funext p
  simp_rw [ev_mul,ev_U,ev_V,ev_Jy] <;> rfl

lemma poly_exp_bind(L:Poly):evalFJ (weakAngEXP L)=expFJ (fun p=>2*ev 0 L p):=by
  unfold evalFJ weakAngEXP expFJ
  congr 1
  · funext p
    simp [ev,one,mono,eval,monEval,AdS5CFT4.Localization.CuspLaurent.char_zero]
  · funext p;rw [ev_smul];norm_num
  · funext p;rw [ev_smul,ev_mul];norm_num <;> ring
lemma poly_E1_bind:evalFJ weakAngE1=jE1:=by
  unfold weakAngE1 jE1
  rw [poly_exp_bind]
  congr 1
  funext p
  rw [ev_add,ev_smul,ev_Jy,ev_Jx]
  unfold angL1 angJy angJx
  norm_num <;> ring
lemma poly_E2_bind:evalFJ weakAngE2=jE2:=by
  unfold weakAngE2 jE2
  rw [poly_exp_bind]
  congr 1
  funext p
  rw [ev_add,ev_Jy,ev_Jx] <;> rfl
lemma poly_Em_bind:evalFJ weakAngEm=jEm:=by
  unfold weakAngEm jEm
  rw [poly_exp_bind]
  congr 1
  funext p
  rw [ev_add,ev_smul,ev_Jx,ev_Jy]
  unfold angLm angJx angJy
  norm_num <;> ring

lemma polyPlus_bind:evalFJ weakAngPlus=jPlus 0:=by
  unfold weakAngPlus jPlus
  simp only [evalFJ_add,evalFJ_mul,evalFJ_scale,poly_rx_bind,poly_ry_bind,poly_rho_bind,
    poly_E1_bind,poly_E2_bind,poly_both_bind,poly_left_bind,poly_right_bind] <;> norm_num
lemma polyMinus_bind:evalFJ weakAngMinus=jMinus 0:=by
  unfold weakAngMinus jMinus
  simp_rw [evalFJ_mul,poly_rx_bind,poly_rho_bind,poly_Em_bind,poly_right_bind]
lemma weakAngD_bind(p:Point):ev 0 weakAngD p=uC p:=by
  unfold weakAngD
  rw [ev_add,ev_smul,ev_U,ev_V,uC_actual]
  norm_num <;> ring
lemma m0_zero(p:Point):(jMinus 0).a p=0:=by
  unfold jMinus
  change angRight p*nq0 0 qB p*nq0 0 qS p*nq0 0 qS p*1=0
  rw [(actual_rho_weak_coeffs p).1]
  ring

lemma angularJet_weak_c(p:Point):(angularJet 0).c p=
    4*I*(ev 0 weakAngMoment1 p)+2*I*(ev 0 weakAngMoment2 p):=by
  have A:ev 0 weakAngMoment1 p=uC p*((jPlus 0).b p-(jMinus 0).b p):=by
    unfold weakAngMoment1
    rw [ev_mul,weakAngD_bind,ev_add,ev_smul]
    have P:ev 0 weakAngPlus.c1 p=(jPlus 0).b p:=congrFun (congrArg FuncJet.b polyPlus_bind) p
    have M:ev 0 weakAngMinus.c1 p=(jMinus 0).b p:=congrFun (congrArg FuncJet.b polyMinus_bind) p
    rw [P,M];norm_num <;> ring <;> simp
  have B:ev 0 weakAngMoment2 p=(uC p)^2*(jPlus 0).a p:=by
    unfold weakAngMoment2
    rw [ev_mul,ev_mul,weakAngD_bind]
    have P:ev 0 weakAngPlus.c0 p=(jPlus 0).a p:=congrFun (congrArg FuncJet.a polyPlus_bind) p
    rw [P];ring
  rw [A,B]
  unfold angularJet
  change ((jPlus 0).a p*(jKPlus 0).c p+(jPlus 0).b p*(jKPlus 0).b p+(jPlus 0).c p*(jKPlus 0).a p)+
    ((jMinus 0).a p*(jKMinus 0).c p+(jMinus 0).b p*(jKMinus 0).b p+(jMinus 0).c p*(jKMinus 0).a p)+
    ((jZero 0).a p*(jKZero 0).c p+(jZero 0).b p*(jKZero 0).b p+(jZero 0).c p*(jKZero 0).a p)=_
  unfold jKPlus jKMinus jKZero fjConst
  simp only [zero_mul,AdS5CFT4.Localization.CurvatureTiltKernel.regularK_zero,m0_zero,mul_zero,zero_add,add_zero]
  ring

theorem actual_angular_weak_coefficient:
    (-I/2)*(∫p,(angularJet 0).c p ∂circle2)=4:=by
  have A:Integrable (fun p=>4*I*ev 0 weakAngMoment1 p) circle2:=
    (eval_integrable _ _ _).const_mul _
  have B:Integrable (fun p=>2*I*ev 0 weakAngMoment2 p) circle2:=
    (eval_integrable _ _ _).const_mul _
  simp_rw [angularJet_weak_c]
  rw [integral_add A B,integral_const_mul,integral_const_mul]
  unfold ev
  rw [actual_weakAng_moment1,actual_weakAng_moment2]
  ring_nf
  rw [Complex.I_sq] <;> ring

#print axioms actual_angular_weak_coefficient
end AdS5CFT4.Localization.CurvatureNotebookAnglePoly
