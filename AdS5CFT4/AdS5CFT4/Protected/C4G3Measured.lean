import AdS5CFT4.Protected.C4G3OnShell
import AdS5CFT4.Protected.TauG3ChartReduction
/-! A nonvanishing angular channel of the original C4/G3/G3
topological vertex: one external G3 scalar harmonic is exactly
constant, the other is degree k>0 and the angular C4 potential
is its conjugate-paired Hodge derivative. Actual sphere measure
and angular derivative norm; no arbitrary harmonics assumed. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.C4Cubic
open Complex Finset MeasureTheory TauCubic
open scoped Classical ComplexConjugate

lemma angular_const(L:ℝ)(U:Chart→ℂ)(y:Chart):angularDensity L U (fun _=>1) y=0:=by
 unfold angularDensity
 simp [partDeriv]

lemma angular_opp{L:ℝ}(hL:0<L)(n:ℕ)(y:Chart):
 angularDensity L (selectedY (n+1)) (fun u=>conj (selectedY (n+1) u)) y=
 ((sScale L y)^5:ℝ)*(oppGrad (n+1) (stereoPoint y))/(L:ℂ)^2:=by
 let U:=selectedY (n+1)
 let V:=fun u=>conj (selectedY (n+1) u)
 change angularDensity L U V y=_
 calc
  _ = (((sScale L y)^5:ℝ):ℂ)*spherePair (sScale L y) 1 (d5 (yField U) y) (d5 (yField V) y) := by
   rw [pair_singletons]
   unfold angularDensity
   push_cast
   field_simp [show (sScale L y:ℂ)≠0 by exact_mod_cast (positive_s hL y).ne']
  _ = _ := by
   unfold U V
   rw [actual_opp_metric hL]
   ring

theorem true_chart_cubic{L:ℝ}(hL:0<L)(h:Chart→ℂ)(B C:Field)(n:ℕ)(x:ProductChart)
 (hB:smoothAt B x.1)(hC:smoothAt C x.1):
 physicalTop L h (selectedY (n+1)) (fun _=>1) (fun u=>conj (selectedY (n+1) u)) B C x=
 h x.1*topWedge 3 (d5 B x.1) (C x.1)*
 (((sScale L x.2)^5:ℝ):ℂ)*oppGrad (n+1) (stereoPoint x.2)/(L:ℂ)^2:=by
 have S:DifferentiableAt ℝ (selectedY (n+1)) x.2:=smooth_term _ _ _
 have T:DifferentiableAt ℝ (fun u=>conj (selectedY (n+1) u)) x.2:=Complex.conjCLE.differentiableAt.comp _ S
 rw [physical_top_read hL _ _ _ _ _ _ _ hB hC (differentiableAt_const _) T,angular_const,angular_opp hL]
 ring

/-- The local coordinate top density above is the physical metric
volume times this true global harmonic scalar. Integrate over the
literal round unit sphere and multiply by the physical radius
volume L⁵. -/
def reducedTop(L:ℝ)(h:Chart→ℂ)(B C:Field)(n:ℕ)(x:Chart):ℂ:=
 (L^5:ℂ)*∫s:RoundFive.S,h x*topWedge 3 (d5 B x) (C x)*oppGrad (n+1) s/(L:ℂ)^2 ∂RoundFive.angular

theorem physical_measured_top{L:ℝ}(hL:0<L)(h:Chart→ℂ)(B C:Field)(n:ℕ)(x:Chart):
 reducedTop L h B C n x=
 (L^3:ℂ)*(((n:ℝ)+1)*((n:ℝ)+5)*externalAngularNorm (n+1):ℝ)*
 h x*topWedge 3 (d5 B x) (C x):=by
 unfold reducedTop oppGrad
 rw [integral_div,integral_const_mul,opposite_gradient]
 push_cast
 field_simp [show (L:ℂ)≠0 by exact_mod_cast hL.ne'] <;>ring

theorem signed_mass_cubic{L:ℝ}(hL:0<L)(x:Chart)(hx:0<x 4)(h:Chart→ℂ)(B C:Field)(n:ℕ)(m:ℝ)
 (hB:massOp L B=cscale (m:ℂ) B):
 reducedTop L h B C n x=
 Complex.I*(m:ℂ)*(L^3:ℂ)*(((n:ℝ)+1)*((n:ℝ)+5)*externalAngularNorm (n+1):ℝ)*
 h x*bilinear (aScale L x) 2 (C x) (B x):=by
 rw [physical_measured_top hL,actual_mass_wedge hL x hx B C m hB]
 ring

theorem nonzero_angular{L:ℝ}(hL:0<L)(n:ℕ):
 0<L^3*((n:ℝ)+1)*((n:ℝ)+5)*externalAngularNorm (n+1):=by
 rw [external_measured_norm]
 positivity

#print axioms true_chart_cubic
#print axioms physical_measured_top
#print axioms signed_mass_cubic
#print axioms nonzero_angular
end AdS5CFT4.Protected.KK.ThreeForm.C4Cubic
