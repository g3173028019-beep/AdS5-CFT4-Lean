import AdS5CFT4.SUSY.IntegratedRadialFourthIntegral
/-! Read the two actual signed radial source densities directly
against Chester–Dempsey–Pufu arXiv:2111.07989 Eq.(3.5),
check literal cross-ratio substitutions and source normalization.
The input Dbar1111 is the original Feynman box representation. -/
noncomputable section
namespace AdS5CFT4.SUSY.IntegratedRadial
open Real

theorem actual_source_I2(r η:ℝ):
 -radialK2 r η=
 -3*(rootEta η*(r^2-1)^2*((2-4*η^2)*r^2+r^4+1)/(128*π*r^5)):=by
 unfold radialK2 denPlus denMinus
 ring
theorem actual_source_I4{r η:ℝ}(hr:0<r)(hr':r<1)(hη:|η|≤1):
 -radialK4 r η=
 3*(rootEta η*(r^2-1)^2*(2*η*r-r^2-1)*((4*η^2+10)*r^2+r^4+1)/
     (4*π*r^5*(r^2+2*η*r+1)))*actualD1111 r η:=by
 have H:denPlus r η≠0:=(denPlus_pos hr hr' hη).ne'
 have J:r^2+2*η*r+1=denPlus r η:=by unfold denPlus;ring
 rw [J]
 unfold radialK4 radialK2 radialU radialV
 field_simp [H,Real.pi_ne_zero,hr.ne']
 unfold denPlus denMinus
 ring
#print axioms actual_source_I2
#print axioms actual_source_I4
end AdS5CFT4.SUSY.IntegratedRadial
