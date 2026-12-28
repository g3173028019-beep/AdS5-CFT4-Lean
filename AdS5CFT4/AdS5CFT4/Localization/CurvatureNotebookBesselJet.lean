import AdS5CFT4.Localization.CurvatureNotebookRatioJet
/-! Actual all-mode Bessel ratio Taylor remainder. -/
noncomputable section
open Complex Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.CurvatureNotebookBessel
open AdS5CFT4.Localization.CuspLaurent
def remainder(φ:ℝ)(p:ℝ×ℝ):ℂ:=
  (p.1:ℂ)*(ratio2Error p.1 φ:ℂ)*char (-2) p.2+
  ((normalized 3 p.1 φ/normalized 1 p.1 φ-(2/3)*π^2-2*φ^2:ℝ):ℂ)*char (-3) p.2+
  (p.1:ℂ)*tail φ p/(normalized 1 p.1 φ:ℂ)

theorem ratio1_expansion(g φ t:ℝ)(H:|φ|<π):
    ratio1 g φ t=char (-1) t+(g:ℂ)*(2*φ:ℂ)*char (-2) t+
      (g:ℂ)^2*(((2/3:ℂ)*(π:ℂ)^2+2*(φ:ℂ)^2)*char (-3) t+remainder φ (g,t)):=by
  unfold ratio1 remainder
  rw [ratio2_exact _ _ H]
  push_cast
  ring
lemma remainder_zero(φ t:ℝ):remainder φ (0,t)=0:=by
  unfold remainder
  simp only [Prod.fst,Prod.snd,norm3_ratio_zero,Complex.ofReal_zero,zero_mul,zero_div,zero_add,add_zero]
  ring_nf
  simp
lemma remainder_cont {φ:ℝ}(H:|φ|<π):ContinuousOn (remainder φ) box:=by
  have GC:Continuous (fun p:ℝ×ℝ=>(p.1:ℂ)):=Complex.continuous_ofReal.comp continuous_fst
  have RC:Continuous (fun p:ℝ×ℝ=>(ratio2Error p.1 φ:ℂ)):=
    Complex.continuous_ofReal.comp ((ratio2Error_cont H).comp continuous_fst)
  have A:Continuous (fun p:ℝ×ℝ=>char (-2) p.2):=(char_cont _).comp continuous_snd
  have B:Continuous (fun p:ℝ×ℝ=>char (-3) p.2):=(char_cont _).comp continuous_snd
  have C:Continuous (fun p:ℝ×ℝ=>((normalized 3 p.1 φ/normalized 1 p.1 φ-(2/3)*π^2-2*φ^2:ℝ):ℂ)):=
    Complex.continuous_ofReal.comp ((((ratio3_cont H).comp continuous_fst).sub continuous_const).sub continuous_const)
  have N:Continuous (fun p:ℝ×ℝ=>(normalized 1 p.1 φ:ℂ)):=
    Complex.continuous_ofReal.comp ((norm_cont 1 φ).comp continuous_fst)
  exact (((GC.mul RC).mul A).continuousOn.add (C.mul B).continuousOn).add
    ((GC.continuousOn.mul (tail_cont H)).div₀ N.continuousOn
      (fun p _=>Complex.ofReal_ne_zero.mpr (norm1_pos p.1 φ H).ne'))

#print axioms ratio1_expansion
#print axioms remainder_cont
end AdS5CFT4.Localization.CurvatureNotebookBessel
