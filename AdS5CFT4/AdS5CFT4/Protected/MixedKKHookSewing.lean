import AdS5CFT4.Protected.MixedKKHookSphere
/-! The actual arbitrary-polarization transverse hook sewing in the
round S⁵ measure. Both external scalar currents have their own
measured dual representative. The polarization factors are not
fitted to a special component, and trace subtraction is retained. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedExchange.HookProjection
open KK.Polarization RoundFive MvPolynomial Finset
open RoundFive.GeneralMoment
open scoped ComplexConjugate
open MeasureTheory
def reprCoeff(k:ℕ)(u v:Six):ℂ:=((k:ℂ)+2)/((k:ℂ)+5)*scalar u v
def scaleV(c:ℂ)(F:VPoly):VPoly:=fun i=>C c*F i
def representer(k:ℕ)(u v:Six):VPoly:=scaleV (conj (reprCoeff k u v)) (projected k (bar v) (bar u))
lemma scale_left_sphere(c:ℂ)(V F:VPoly):spherePair (scaleV c V) F=conj c*spherePair V F:=by
 unfold spherePair scaleV
 simp only [map_mul,eval_C]
 simp_rw [mul_assoc,integral_const_mul,←mul_sum]
lemma scale_right_sphere(c:ℂ)(V F:VPoly):spherePair V (scaleV c F)=c*spherePair V F:=by
 unfold spherePair scaleV
 simp only [map_mul,eval_C]
 simp_rw [show ∀i:Axis,∀s:S,conj (eval (real6 s) (V i))*(c*eval (real6 s) (F i))=c*(conj (eval (real6 s) (V i))*eval (real6 s) (F i)) by intro i s;ring,
 integral_const_mul,←mul_sum]
lemma scale_radial(c:ℂ)(F:VPoly)(H:radial F=0):radial (scaleV c F)=0:=by
 unfold radial scaleV
 simp_rw [show ∀i:Axis,X i*(C c*F i)=C c*(X i*F i) by intro;ring,←mul_sum]
 change C c*radial F=0;rw [H,mul_zero]
lemma scale_div(c:ℂ)(F:VPoly)(H:div F=0):div (scaleV c F)=0:=by
 unfold div scaleV
 simp only [pderiv_C_mul,←mul_sum]
 change C c*div F=0;rw [H,mul_zero]
lemma repr_hom(k:ℕ)(u v:Six)(i:Axis):(representer k u v i).IsHomogeneous (k+2):=
 (projected_hom k (bar v) (bar u) i).C_mul _
lemma repr_harmonic(k:ℕ)(u v:Six)(hv:scalar v v=0)(i:Axis):lap (representer k u v i)=0:=by
 unfold representer scaleV
 rw [C_mul',map_smul,harmonic k _ _ (null_bar hv),smul_zero]
lemma repr_transverse(k:ℕ)(u v:Six)(hv:scalar v v=0):div (representer k u v)=0:=
 scale_div _ _ (transverse k _ _ (null_bar hv))
lemma repr_tangent(k:ℕ)(u v:Six):radial (representer k u v)=0:=scale_radial _ _ (tangent k _ _)
/-- Actual arbitrary polynomial transverse target: the source current
and this specific measured vector representer agree on every test. -/
theorem measured_dual(k:ℕ)(u v:Six)(hv:scalar v v=0)(F:VPoly)(HF:∀i,(F i).IsHomogeneous (k+2))
 (L:∀i,lap (F i)=0)(T:radial F=0)(V:div F=0):
 angularSource k u v F=spherePair (representer k u v) F:=by
 rw [measured_source k u v hv F HF L T V,representer,scale_left_sphere,Complex.conj_conj]
 rfl
lemma repr_bar(k:ℕ)(w z:Six):representer k (bar w) (bar z)=scaleV (reprCoeff k w z) (projected k z w):=by
 unfold representer reprCoeff
 have B(x:Six):bar (bar x)=x:=by ext i;simp [bar]
 rw [B,B,barScalar]
 simp only [map_mul,Complex.conj_conj]
 have H:((k:ℂ)+2)/((k:ℂ)+5)=(((((k:ℝ)+2)/((k:ℝ)+5)):ℝ):ℂ):=by push_cast;rfl
 rw [H,Complex.conj_ofReal]
/-- Actual spherical sewing of two arbitrary external colorless
R-polarization sources. `bar w,bar z` makes the second representative
have the ordinary bilinear polarization convention. -/
theorem physical_full_sewing(k:ℕ)(u v w z:Six)(hv:scalar v v=0)(hz:scalar z z=0):
 angularSource k u v (representer k (bar w) (bar z))=
 (reprCoeff k u v*reprCoeff k w z)*(harmonicScale (k+2):ℂ)*(((k:ℂ)+3)*((k+1).factorial:ℂ))*scalar z v^(k+1)*
 (scalar u w*scalar z v-scalar u z*scalar w v-((k:ℂ)+1)*scalar z w/((k:ℂ)+5)*scalar u v):=by
 rw [measured_dual k u v hv _ (repr_hom k _ _) (repr_harmonic k _ _ (null_bar hz)) (repr_tangent k _ _) (repr_transverse k _ _ (null_bar hz)),repr_bar,
 representer,scale_left_sphere,scale_right_sphere,Complex.conj_conj,all_sphere k u v z w hv hz]
 ring
end AdS5CFT4.Protected.MixedExchange.HookProjection
#print axioms AdS5CFT4.Protected.MixedExchange.HookProjection.measured_dual
#print axioms AdS5CFT4.Protected.MixedExchange.HookProjection.physical_full_sewing
