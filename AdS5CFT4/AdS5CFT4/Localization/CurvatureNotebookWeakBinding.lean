import AdS5CFT4.Localization.CurvatureNotebookWeakSource
import AdS5CFT4.Localization.CurvatureWeakKernelExpansion
import AdS5CFT4.Localization.CurvatureNotebookSourceMeasure
/-! Bind the actual full positive-g source to the continuous
weak extension and exactly absorb the two tilted exponentials.
This is an equality on the genuine circle, not a matching of
formal coefficients. -/
noncomputable section
open Complex Real Set
namespace AdS5CFT4.Localization.CurvatureNotebook
open AdS5CFT4.Localization.CurvatureWeakJet
open AdS5CFT4.Localization.CurvatureNotebookBessel
  (rAll rhoAll actual_sourceS sourceI1_ne rho_bind actualReduced coupledMeasure
   plusSeparated minusSeparated zeroSeparated srcA srcB srcC srcD srcE srcF srcX srcY
   ePlus eMinus physicalU physicalU_cast)
open AdS5CFT4.Localization.CurvatureContour (z zinv w jac zinv_inv)
open AdS5CFT4.Localization.CuspLaurent (char char_zero)
open AdS5CFT4.Localization.CurvatureTiltKernel (originalK rationalKernel)

lemma ev_X(φ:ℝ)(p:Point):ev φ X p=z p.1:=by simp [ev,X,z,mono,eval,monEval,char_zero]
lemma ev_iX(φ:ℝ)(p:Point):ev φ iX p=zinv p.1:=by simp [ev,iX,zinv,mono,eval,monEval,char_zero]
lemma ev_Y(φ:ℝ)(p:Point):ev φ Y p=z p.2:=by simp [ev,Y,z,mono,eval,monEval,char_zero]
lemma ev_iY(φ:ℝ)(p:Point):ev φ iY p=zinv p.2:=by simp [ev,iY,zinv,mono,eval,monEval,char_zero]
lemma ev_F(φ:ℝ)(p:Point):ev φ F p=(φ:ℂ):=by simp [ev,F,mono,eval,monEval,char_zero]
lemma ev_add(φ:ℝ)(p:Point)(a b:Poly):ev φ (add a b) p=ev φ a p+ev φ b p:=eval_add _ _ _ _ _
lemma ev_mul(φ:ℝ)(p:Point)(a b:Poly):ev φ (mul a b) p=ev φ a p*ev φ b p:=eval_mul _ _ _ _ _
lemma ev_smul(φ:ℝ)(p:Point)(q:ℚ)(a:Poly):ev φ (smul q a) p=(q:ℂ)*ev φ a p:=eval_smul _ _ _ _ _
lemma ev_U(φ:ℝ)(p:Point):ev φ U p=w p.1:=by unfold U w;rw [ev_add,ev_X,ev_iX]
lemma ev_V(φ:ℝ)(p:Point):ev φ V p=w p.2:=by unfold V w;rw [ev_add,ev_Y,ev_iY]
lemma ev_Jx(φ:ℝ)(p:Point):ev φ Jx p=jac p.1:=by unfold Jx jac;rw [ev_add,ev_smul,ev_X,ev_iX];norm_num;ring
lemma ev_Jy(φ:ℝ)(p:Point):ev φ Jy p=jac p.2:=by unfold Jy jac;rw [ev_add,ev_smul,ev_Y,ev_iY];norm_num;ring

lemma eP_bind(φ g:ℝ)(p:Point):
    eP φ g p=Complex.exp (4*(g:ℂ)*(φ:ℂ)*(zinv p.1-zinv p.2)):=by
  unfold eP expVal
  change Complex.exp ((g:ℂ)*ev φ (smul 4 (mul F (add iX (smul (-1) iY)))) p)=_
  rw [ev_smul,ev_mul,ev_F,ev_add,ev_smul,ev_iX,ev_iY]
  norm_num
  congr 1
  ring
lemma eP2_bind(φ g:ℝ)(p:Point):
    eP2 φ g p=Complex.exp (4*(g:ℂ)*(φ:ℂ)*(z p.1-zinv p.2)):=by
  unfold eP2 expVal
  change Complex.exp ((g:ℂ)*ev φ (smul 4 (mul F (add X (smul (-1) iY)))) p)=_
  rw [ev_smul,ev_mul,ev_F,ev_add,ev_smul,ev_X,ev_iY]
  norm_num
  congr 1
  ring
lemma eM_bind(φ g:ℝ)(p:Point):
    eM φ g p=Complex.exp (4*(g:ℂ)*(φ:ℂ)*(zinv p.2-zinv p.1)):=by
  unfold eM expVal
  change Complex.exp ((g:ℂ)*ev φ (smul 4 (mul F (add iY (smul (-1) iX)))) p)=_
  rw [ev_smul,ev_mul,ev_F,ev_add,ev_smul,ev_iY,ev_iX]
  norm_num
  congr 1
  ring

lemma rAll_eq_ratio {g φ:ℝ}(G:0<g)(H:|φ|<π)(B:g∈Icc (-radiusB) radiusB)(t:ℝ):
    rAll g φ t=AdS5CFT4.Localization.CurvatureNotebookBessel.ratio1 g φ t:=by
  unfold rAll
  rw [actual_sourceS g φ t H B]
  field_simp [sourceI1_ne G H,sourceI1_ne (g:=g) (φ:=φ) G H]

lemma phase_plus_real(φ g:ℝ)(p:Point):
    eMinus g φ p.1*ePlus g φ p.2*Complex.exp ((2*φ*physicalU g p:ℝ):ℂ)=eP φ g p:=by
  rw [eP_bind]
  unfold eMinus ePlus
  rw [←Complex.exp_add,←Complex.exp_add]
  push_cast
  rw [physicalU_cast]
  unfold jac w
  congr 1
  ring

lemma phase_plus_second_real(φ g:ℝ)(p:Point):
    ePlus g φ p.1*ePlus g φ p.2*Complex.exp ((2*φ*physicalU g p:ℝ):ℂ)=eP2 φ g p:=by
  rw [eP2_bind]
  unfold ePlus
  rw [←Complex.exp_add,←Complex.exp_add]
  push_cast
  rw [physicalU_cast]
  unfold jac w
  congr 1
  ring

lemma phase_minus_real(φ g:ℝ)(p:Point):
    ePlus g φ p.1*eMinus g φ p.2*Complex.exp ((2*φ*(-physicalU g p):ℝ):ℂ)=eM φ g p:=by
  rw [eM_bind]
  unfold ePlus eMinus
  rw [←Complex.exp_add,←Complex.exp_add]
  push_cast
  rw [physicalU_cast]
  unfold jac w
  congr 1
  ring

lemma physicalU_small(g:ℝ)(p:Point):physicalU g p=g*uPoint p:=by unfold physicalU uPoint;ring

lemma weak_plus_bind(φ g:ℝ)(p:Point)(G:0<g)(H:|φ|<π)(B:g∈Icc (-radiusB) radiusB):
    plusSeparated g φ p*Complex.exp ((2*φ*physicalU g p:ℝ):ℂ)=plusWeak φ g p:=by
  unfold plusSeparated srcA srcB srcC srcD srcE plusWeak
  simp_rw [ev_mul,ev_U,ev_V,ev_Jx,ev_Jy,rAll_eq_ratio G H B]
  unfold rX rY rRho
  rw [rho_bind g φ G H]
  push_cast
  have P:=phase_plus_real φ g p
  have Q:=phase_plus_second_real φ g p
  push_cast at P Q
  linear_combination
    ((-2:ℂ)*w p.1*w p.2*jac p.1*jac p.2*(CurvatureNotebookBessel.ratio1 g φ p.2)^2+
     2*w p.1*w p.2*(jac p.1+jac p.2)*CurvatureNotebookBessel.ratio1 g φ p.2+
     w p.1*w p.2*jac p.2*((g:ℂ)*(CurvatureNotebookBessel.normalized 2 g φ:ℂ)/
      (CurvatureNotebookBessel.normalized 1 g φ:ℂ))*(CurvatureNotebookBessel.ratio1 g φ p.2)^2)*P+
    ((-2:ℂ)*w p.1*w p.2*jac p.1*jac p.2*CurvatureNotebookBessel.ratio1 g φ p.1*
      CurvatureNotebookBessel.ratio1 g φ p.2)*Q

lemma weak_minus_bind(φ g:ℝ)(p:Point)(G:0<g)(H:|φ|<π)(B:g∈Icc (-radiusB) radiusB):
    minusSeparated g φ p*Complex.exp ((2*φ*(-physicalU g p):ℝ):ℂ)=minusWeak φ g p:=by
  unfold minusSeparated srcF srcA minusWeak
  simp_rw [ev_mul,ev_U,ev_V,ev_Jy,rAll_eq_ratio G H B]
  unfold rX rRho
  rw [rho_bind g φ G H]
  push_cast
  have P:=phase_minus_real φ g p
  push_cast at P
  linear_combination
    (w p.1*w p.2*jac p.2*((g:ℂ)*(CurvatureNotebookBessel.normalized 2 g φ:ℂ)/
      (CurvatureNotebookBessel.normalized 1 g φ:ℂ))*(CurvatureNotebookBessel.ratio1 g φ p.1)^2)*P

lemma weak_zero_bind(φ g:ℝ)(p:Point)(G:0<g)(H:|φ|<π)(B:g∈Icc (-radiusB) radiusB):
    zeroSeparated g φ p=zeroWeak φ g p:=by
  unfold zeroSeparated srcX srcY zeroWeak
  simp_rw [ev_mul,ev_U,ev_V,ev_Jx,ev_Jy,ev_X,rAll_eq_ratio G H B]
  unfold rX rY rRho
  rw [rho_bind g φ G H]
  push_cast
  ring

def weakDensity(φ g:ℝ)(p:Point):ℂ:=
    plusWeak φ g p*tiltK φ g p+minusWeak φ g p*tiltMinusK φ g p+zeroWeak φ g p*gammaK g p

theorem actual_weak_source_density(φ g:ℝ)(p:Point)(G:0<g)(H:|φ|<π)
    (B:g∈Icc (-radiusB) radiusB):
    actualReduced g φ p=weakDensity φ g p:=by
  unfold actualReduced coupledMeasure originalK weakDensity tiltK tiltMinusK gammaK
  rw [←mul_assoc,weak_plus_bind φ g p G H B,←mul_assoc,weak_minus_bind φ g p G H B,
    weak_zero_bind φ g p G H B]
  simp_rw [physicalU_small]
  ring

#print axioms actual_weak_source_density
end AdS5CFT4.Localization.CurvatureNotebook
