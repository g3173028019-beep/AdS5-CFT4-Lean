import AdS5CFT4.Localization.CurvatureNotebookRegMeasure
/-! Actual realness structure of the original finite-part
source. Conjugating the complete Laurent series is literal
inversion of the circle, with real tilted Bessel coefficients.
The three true regularized scalar kernels are purely imaginary. -/
noncomputable section
open Complex Real Set MeasureTheory
open scoped ComplexConjugate
namespace AdS5CFT4.Localization.CurvatureNotebookBessel
open AdS5CFT4.Localization.CuspLaurent (char)
open AdS5CFT4.Localization.CurvatureContour (z zinv w jac)
open AdS5CFT4.Localization.CurvatureTiltKernel (regularK limitSlope)
open AdS5CFT4.Localization.CurvatureGammaPhase (gammaKernel_exact)

lemma char_conj_inverse(k:ℤ)(t:ℝ):conj (char k t)=char k (-t):=by
  unfold char
  rw [←Complex.exp_conj]
  congr 1
  simp only [map_mul,Complex.conj_ofReal,map_natCast,map_intCast,map_ofNat,Complex.conj_I,Complex.ofReal_neg]
  ring
lemma sourceS_conj(g φ t:ℝ):conj (sourceS g φ t)=sourceS g φ (-t):=by
  unfold sourceS
  change star (∑'n:ℕ,(sourceI (n+1) g φ:ℂ)*char (-(n:ℤ)-1) t)=_
  rw [tsum_star]
  apply tsum_congr
  intro n
  change conj ((sourceI (n+1) g φ:ℂ)*char (-(n:ℤ)-1) t)=_
  rw [map_mul,Complex.conj_ofReal,char_conj_inverse]
lemma rAll_conj(g φ t:ℝ):conj (rAll g φ t)=rAll g φ (-t):=by
  unfold rAll
  rw [map_div₀,sourceS_conj,Complex.conj_ofReal]
lemma rhoAll_conj(g φ:ℝ):conj (rhoAll g φ)=rhoAll g φ:=by
  unfold rhoAll
  simp only [map_div₀,Complex.conj_ofReal]
lemma z_conj(t:ℝ):conj (z t)=z (-t):=char_conj_inverse _ _
lemma zinv_conj(t:ℝ):conj (zinv t)=zinv (-t):=char_conj_inverse _ _
lemma w_conj(t:ℝ):conj (w t)=w (-t):=by unfold w;rw [map_add,z_conj,zinv_conj]
lemma jac_conj(t:ℝ):conj (jac t)=jac (-t):=by unfold jac;rw [map_sub,z_conj,zinv_conj]
lemma ePlus_conj(g φ t:ℝ):conj (ePlus g φ t)=ePlus g φ (-t):=by
  unfold ePlus
  rw [←Complex.exp_conj]
  simp only [map_mul,map_ofNat,Complex.conj_ofReal,jac_conj]
lemma eMinus_conj(g φ t:ℝ):conj (eMinus g φ t)=eMinus g φ (-t):=by
  unfold eMinus
  rw [←Complex.exp_conj]
  simp only [map_mul,map_neg,map_ofNat,Complex.conj_ofReal,jac_conj]

def invertPair(p:ℝ×ℝ):ℝ×ℝ:=(-p.1,-p.2)

lemma plus_conj(g φ:ℝ)(p:ℝ×ℝ):conj (plusSeparated g φ p)=plusSeparated g φ (invertPair p):=by
  unfold plusSeparated srcA srcB srcC srcD srcE invertPair
  simp only [map_mul,map_add,map_neg,map_pow,map_ofNat,w_conj,jac_conj,rAll_conj,ePlus_conj,eMinus_conj,rhoAll_conj]
lemma minus_conj(g φ:ℝ)(p:ℝ×ℝ):conj (minusSeparated g φ p)=minusSeparated g φ (invertPair p):=by
  unfold minusSeparated srcF srcA invertPair
  simp only [map_mul,map_pow,w_conj,jac_conj,rAll_conj,ePlus_conj,eMinus_conj,rhoAll_conj]
lemma zero_conj(g φ:ℝ)(p:ℝ×ℝ):conj (zeroSeparated g φ p)=zeroSeparated g φ (invertPair p):=by
  unfold zeroSeparated srcX srcY invertPair
  simp only [map_mul,map_sub,map_pow,map_ofNat,w_conj,jac_conj,z_conj,rAll_conj,rhoAll_conj]

lemma physicalU_inverse(g:ℝ)(p:ℝ×ℝ):physicalU g (invertPair p)=physicalU g p:=by
  unfold physicalU invertPair
  dsimp only
  rw [show 2*π*(-p.1)=-(2*π*p.1) by ring,show 2*π*(-p.2)=-(2*π*p.2) by ring,Real.cos_neg,Real.cos_neg]

lemma regularK_conj(u:ℝ):conj (regularK u)= -regularK u:=by
  unfold regularK
  rw [gammaKernel_exact]
  simp only [map_add,map_mul,map_neg,map_ofNat,Complex.conj_I,Complex.conj_ofReal,map_pow]
  ring
lemma limitSlope_conj(u t:ℝ):conj (limitSlope u t)= -limitSlope u t:=by
  unfold limitSlope
  rw [←Complex.ofReal_exp]
  simp only [map_div₀,map_mul,map_sub,map_ofNat,Complex.conj_I,Complex.conj_ofReal,map_one]
  ring
lemma integrated_angle_conj(u φ:ℝ):
    conj (∫t in (0:ℝ)..φ,limitSlope u t)= -(∫t in (0:ℝ)..φ,limitSlope u t):=by
  have F(t:ℝ):conj (limitSlope u t)= -limitSlope u t:=limitSlope_conj u t
  unfold intervalIntegral
  rw [map_sub,←integral_conj,←integral_conj]
  simp_rw [F,integral_neg]
  ring

theorem regReduced_conj(g φ:ℝ)(p:ℝ×ℝ):
    conj (regReduced g φ p)= -regReduced g φ (invertPair p):=by
  unfold regReduced coupledMeasure
  simp only [map_add,map_mul,plus_conj,minus_conj,zero_conj,regularK_conj,integrated_angle_conj]
  rw [physicalU_inverse]
  ring

#print axioms sourceS_conj
#print axioms regReduced_conj
end AdS5CFT4.Localization.CurvatureNotebookBessel
