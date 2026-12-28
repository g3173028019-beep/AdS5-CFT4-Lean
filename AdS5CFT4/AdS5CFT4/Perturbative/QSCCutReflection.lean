import AdS5CFT4.Perturbative.QSCKonishiCutRootContinuous

/-! Genuine upper/lower short-cut semicycle reflection
under u↦−u. The author's notebook compares two same-bank
ratios, not opposite banks. Their root reflection is
x↦−1/x on either bank, not x↦−x. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Set
open AdS5CFT4.Perturbative.QSC.ShortCut
open scoped ComplexConjugate

theorem root_reflection(g t:ℝ)(G:0<g)(T:|t|<2*g):
    upperRoot g (-t)=-(upperRoot g t)⁻¹:=by
  rw [Complex.inv_eq_conj (upperRoot_norm g t G T)]
  apply Complex.ext <;>simp [upperRoot,neg_div]

def bankRoot(g:ℝ)(b:Bool)(t:ℝ):ℂ:=
  if b then (upperRoot g t)⁻¹ else upperRoot g t

theorem bank_root_reflection(g t:ℝ)(G:0<g)(T:|t|<2*g)(b:Bool):
    bankRoot g b (-t)=-(bankRoot g b t)⁻¹:=by
  cases b <;>simp [bankRoot,root_reflection g t G T]

#print axioms root_reflection
#print axioms bank_root_reflection
end AdS5CFT4.Perturbative.QSC.MixedQ
