import AdS5CFT4.Localization.CurvatureNotebookConstantShift
import AdS5CFT4.Localization.CurvatureTiltFinitePart
import AdS5CFT4.Localization.CurvatureContourWeakLimit
/-! Source measure in the ancillary normalization before the small-coupling or angle expansion. -/
noncomputable section
open Complex Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.CurvatureNotebookBessel
open AdS5CFT4.Localization.CurvatureContour
  (z zinv w jac circle2 w_real zinv_inv z_ne ae_pair_off_pole gammaKernel gammaKernel_cont)
open AdS5CFT4.Localization.CurvatureNotebook
  (notebookSource exact_source_scale reducedA reducedB reducedR)
open AdS5CFT4.Localization.CurvatureTiltKernel
  (originalK rationalKernel term wave plusDen minusDen source_tilted_limit actual_rational_limit)
def physicalU(g:ℝ)(p:ℝ×ℝ):ℝ:=2*g*Real.cos (2*π*p.1)-2*g*Real.cos (2*π*p.2)
lemma physicalU_cast(g:ℝ)(p:ℝ×ℝ):(physicalU g p:ℂ)=(g:ℂ)*w p.1-(g:ℂ)*w p.2:=by
  unfold physicalU
  rw [w_real,w_real]
  push_cast
  ring

-- The minus angle in the actual ordered series is exactly
-- the plus angle with reversed real Zhukovsky difference.
lemma reverse_term(φ u:ℝ)(n:ℕ):
    term (-φ) u n=term φ (-u) n:=by
  unfold term plusDen minusDen
  simp only [neg_neg,Complex.ofReal_neg]
  rw [show -(u:ℂ)+I*(CurvatureTiltKernel.p n:ℂ)= -((u:ℂ)-I*(CurvatureTiltKernel.p n:ℂ)) by ring,
    show -(u:ℂ)-I*(CurvatureTiltKernel.p n:ℂ)= -((u:ℂ)+I*(CurvatureTiltKernel.p n:ℂ)) by ring]
  simp only [div_neg]
  ring

theorem actual_reverse_tilt {φ:ℝ}(P:0<φ)(Q:φ<π)(u:ℝ):
    Tendsto (fun N:ℕ=>Complex.exp ((-2*φ*u:ℝ):ℂ)*∑n∈Finset.range N,term (-φ) u n)
      atTop (𝓝 (originalK φ (-u))) :=by
  simp_rw [reverse_term]
  unfold originalK
  convert source_tilted_limit P Q (-u) using 1 <;> push_cast <;> ring

def rawNB(g φ:ℝ)(p:ℝ×ℝ):ℂ:=
  notebookSource g (normalized 1 g φ) (normalized 2 g φ) (z p.1) (z p.2)
    ((g:ℂ)*w p.1) ((g:ℂ)*w p.2) (sourceS g φ p.1) (sourceS g φ p.2)
    (Complex.exp (2*(g:ℂ)*(φ:ℂ)*(jac p.2-jac p.1)))
    (Complex.exp (2*(g:ℂ)*(φ:ℂ)*(jac p.1+jac p.2)))
    (Complex.exp (2*(g:ℂ)*(φ:ℂ)*(jac p.1-jac p.2)))
    (originalK φ (physicalU g p)) (originalK φ (-physicalU g p)) (gammaKernel (physicalU g p))

def actualNBIntegral(g φ:ℝ):ℂ:=
    -1/2*(∫p,((g:ℂ)*jac p.1)*((g:ℂ)*jac p.2)*rawNB g φ p ∂circle2)

def actualReduced(g φ:ℝ)(p:ℝ×ℝ):ℂ:=
    coupledMeasure g φ (fun p=>originalK φ (physicalU g p))
      (fun p=>originalK φ (-physicalU g p)) (fun p=>gammaKernel (physicalU g p)) p

lemma source_ratio_bind(g φ t:ℝ)(G:0<g)(H:|φ|<π):
    sourceS g φ t=(g:ℂ)*(normalized 1 g φ:ℂ)*rAll g φ t:=by
  have I:=sourceI1_ne G H
  unfold rAll
  rw [actual_tilted_Bessel _ _ _ H] at I ⊢
  push_cast at I ⊢
  field_simp [I,Complex.ofReal_ne_zero.mpr (norm1_pos g φ H).ne',Complex.ofReal_ne_zero.mpr G.ne']

lemma rho_bind(g φ:ℝ)(G:0<g)(H:|φ|<π):
    rhoAll g φ=(g:ℂ)*(normalized 2 g φ:ℂ)/(normalized 1 g φ:ℂ):=by
  unfold rhoAll
  simp_rw [actual_tilted_Bessel _ _ _ H]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr G.ne',Complex.ofReal_ne_zero.mpr (norm1_pos g φ H).ne']

theorem actual_source_density(g φ:ℝ)(G:0<g)(H:|φ|<π)(p:ℝ×ℝ)
    (P:z p.1^2-1≠0)(Q:z p.2^2-1≠0):
    ((g:ℂ)*jac p.1)*((g:ℂ)*jac p.2)*rawNB g φ p=
      I*(g:ℂ)^2*actualReduced g φ p:=by
  unfold rawNB actualReduced
  rw [source_ratio_bind g φ p.1 G H,source_ratio_bind g φ p.2 G H]
  have J(t:ℝ):jac t=z t-(z t)⁻¹:=by unfold jac;rw [zinv_inv]
  have E:=exact_source_scale (g:ℂ) (normalized 1 g φ:ℂ) (normalized 2 g φ:ℂ)
    (z p.1) (z p.2) (w p.1) (w p.2) (rAll g φ p.1) (rAll g φ p.2)
    (Complex.exp (2*(g:ℂ)*(φ:ℂ)*(jac p.2-jac p.1)))
    (Complex.exp (2*(g:ℂ)*(φ:ℂ)*(jac p.1+jac p.2)))
    (Complex.exp (2*(g:ℂ)*(φ:ℂ)*(jac p.1-jac p.2)))
    (originalK φ (physicalU g p)) (originalK φ (-physicalU g p)) (gammaKernel (physicalU g p))
    (Complex.ofReal_ne_zero.mpr G.ne') (Complex.ofReal_ne_zero.mpr (norm1_pos g φ H).ne')
    (z_ne p.1) (z_ne p.2) P Q
  rw [←J p.1,←J p.2,←rho_bind g φ G H] at E
  rw [E,source_decomposition]
  rfl

theorem actual_original_source_integral(g φ:ℝ)(G:0<g)(H:|φ|<π):
    actualNBIntegral g φ=(-I/2)*(g:ℂ)^2*(∫p,actualReduced g φ p ∂circle2):=by
  unfold actualNBIntegral
  have E:(∫p,((g:ℂ)*jac p.1)*((g:ℂ)*jac p.2)*rawNB g φ p ∂circle2)=
    I*(g:ℂ)^2*(∫p,actualReduced g φ p ∂circle2):=by
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_pair_off_pole] with p P
    exact actual_source_density g φ G H p P.1 P.2
  rw [E]
  ring

#print axioms actual_reverse_tilt
#print axioms actual_original_source_integral
end AdS5CFT4.Localization.CurvatureNotebookBessel
