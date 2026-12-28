import AdS5CFT4.Localization.CurvatureNotebookBesselJet
import AdS5CFT4.Localization.CurvatureWeakExp
/-! Actual normalized tilted Bessel and exponential inputs to
the finite Laurent jets. All original higher modes occur in the
continuous remainder, and all evaluations are at physical circles. -/
noncomputable section
open Complex Real Set Filter
open scoped Topology
namespace AdS5CFT4.Localization.CurvatureNotebook
open AdS5CFT4.Localization.CurvatureWeakJet
open AdS5CFT4.Localization.CuspLaurent
open AdS5CFT4.Localization.CurvatureNotebookBessel (ratio1 normalized remainder ratio1_expansion
  remainder_zero remainder_cont ratio2_exact ratio2Error ratio2Error_cont)

abbrev radiusB:=AdS5CFT4.Localization.CurvatureNotebookBessel.radius
def paramP:ℂ:=(π:ℂ)^2
def rX(φ g:ℝ)(p:Point):ℂ:=ratio1 g φ p.1
def rY(φ g:ℝ)(p:Point):ℂ:=ratio1 g φ p.2
def rRho(φ g:ℝ)(_:Point):ℂ:=(g:ℂ)*(normalized 2 g φ/normalized 1 g φ:ℝ)

def rxExpansion(φ:ℝ)(H:|φ|<π):EvalExpansion radiusB (rX φ) φ paramP rx where
  rem:=fun g p=>remainder φ (g,p.1)
  identity:=by
    intro g G p
    unfold rX
    rw [ratio1_expansion _ _ _ H]
    simp [rx,iX,mono,eval,monEval,char_zero,C,mul,paramP,add,times]
    ring
  a_cont:=eval_cont _ _ _
  b_cont:=eval_cont _ _ _
  c_cont:=eval_cont _ _ _
  rem_cont:=by
    apply (remainder_cont H).comp
    · exact (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
    · intro p P
      exact ⟨P.1,mem_univ _⟩
  rem_zero:=fun p=>remainder_zero φ p.1

def ryExpansion(φ:ℝ)(H:|φ|<π):EvalExpansion radiusB (rY φ) φ paramP ry where
  rem:=fun g p=>remainder φ (g,p.2)
  identity:=by
    intro g G p
    unfold rY
    rw [ratio1_expansion _ _ _ H]
    simp [ry,iY,mono,eval,monEval,char_zero,C,mul,paramP,add,times]
    ring
  a_cont:=eval_cont _ _ _
  b_cont:=eval_cont _ _ _
  c_cont:=eval_cont _ _ _
  rem_cont:=by
    apply (remainder_cont H).comp
    · exact (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
    · intro p P
      exact ⟨P.1,mem_univ _⟩
  rem_zero:=fun p=>remainder_zero φ p.2

def rhoExpansion(φ:ℝ)(H:|φ|<π):EvalExpansion radiusB (rRho φ) φ paramP rho where
  rem:=fun g _=>(g:ℂ)*(ratio2Error g φ:ℂ)
  identity:=by
    intro g G p
    unfold rRho
    rw [ratio2_exact _ _ H]
    simp [rho,eval,monEval,char_zero,mono]
    push_cast
    ring
  a_cont:=eval_cont _ _ _
  b_cont:=eval_cont _ _ _
  c_cont:=eval_cont _ _ _
  rem_cont:=((Complex.continuous_ofReal.comp continuous_fst).mul
    (Complex.continuous_ofReal.comp ((ratio2Error_cont H).comp continuous_fst))).continuousOn
  rem_zero:=by intro p;simp

def expVal(φ:ℝ)(L:Poly)(g:ℝ)(p:Point):ℂ:=
    Complex.exp ((g:ℂ)*eval φ paramP p (smul 4 (mul F L)))

def exExpansion(φ:ℝ)(L:Poly):
    EvalExpansion radiusB (expVal φ L) φ paramP (ex L):=by
  unfold EvalExpansion expVal
  convert expExpansion radiusB (fun p=>eval φ paramP p (smul 4 (mul F L)))
    (eval_cont _ _ _) using 1
  · funext p
    simp [ex,one,eval,monEval,char_zero]
  · rfl
  · funext p
    change eval φ paramP p (smul 8 (mul (mul F F) (mul L L)))=
      (eval φ paramP p (smul 4 (mul F L)))^2/2
    simp only [eval_smul,eval_mul]
    norm_num
    ring

def eP(φ:ℝ):ℝ→Point→ℂ:=expVal φ (add iX (smul (-1) iY))
def eP2(φ:ℝ):ℝ→Point→ℂ:=expVal φ (add X (smul (-1) iY))
def eM(φ:ℝ):ℝ→Point→ℂ:=expVal φ (add iY (smul (-1) iX))

#print axioms rxExpansion
#print axioms rhoExpansion
#print axioms exExpansion
end AdS5CFT4.Localization.CurvatureNotebook
