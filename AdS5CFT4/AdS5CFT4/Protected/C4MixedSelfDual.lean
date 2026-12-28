import AdS5CFT4.Protected.C4MixedProduct
import AdS5CFT4.Protected.IIBInternalSelectedDimension
import AdS5CFT4.Protected.IIBThreeFormChiralModes
/-! Genuine nonzero chiral coexact angular modes from the already
checked continuous-alternating-map/real S5 stereographic exterior
derivative. For the pure RR C4 self-dual five-form, the mass is
the angular curl, NOT the shifted G3 scalar/vector mass. The
selected spherical harmonic label is k=n+1≥1. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.C4
open ThreeForm Finset Complex
open InternalTwo (signedField signedCurl signed_mode signed_nonzero sampleSlot sampleCard)
open scoped BigOperators
set_option maxRecDepth 5000 in
lemma sign_square3:∀I:Slot,I.card=3→signA Iᶜ*signA I= -1:=by decide
lemma lorentz_star_square3{a:ℝ}(ha:a≠0)(B:Coeff)(I:Slot)(hi:I.card=3):
 starA a 2 (starA a 3 B) I= -B I:=by
 unfold starA hScale
 rw [compl_compl]
 have C:((signA Iᶜ:ℂ)*(signA I:ℂ))= -1:=by exact_mod_cast sign_square3 I hi
 push_cast
 field_simp [ha];linear_combination (B I)*C
lemma actual_sphere_derivative{L:ℝ}(hL:0<L)(n:ℕ)(c:Bool)(y:Chart)(J:Slot)(hJ:J.card=3):
 d5 (signedField n c) y J=Complex.I*(signedCurl n c L:ℂ)*starFieldS L 2 (signedField n c) y J:=by
 have F:=signed_mode hL n c y Jᶜ (by simp [card_compl,hJ])
 have P:=sphere_star_square (show sScale L y≠0 from (positive_s hL y).ne') (d5 (signedField n c) y) J hJ
 change starS (sScale L y) 2 (starS (sScale L y) 3 (d5 (signedField n c) y)) J=_ at P
 unfold starS at P
 rw [show Jᶜᶜ=J by simp] at P
 unfold starFieldS starS at F ⊢
 rw [compl_compl] at F
 calc _=(hScale (sScale L y) 2:ℂ)*(signS Jᶜ:ℂ)*((hScale (sScale L y) 3:ℂ)*(signS J:ℂ)*d5 (signedField n c) y J):=by exact P.symm
      _=_:=by rw [F];ring
lemma actual_external_derivative{L:ℝ}(hL:0<L)(A:Field)(x:Chart)(hx:0<x 4)(μ:ℝ)
 (hA:∀I:Slot,I.card=2→starFieldA L 3 (d5 A) x I=Complex.I*(μ:ℂ)*A x I)(I:Slot)(hi:I.card=3):
 d5 A x I= -(Complex.I*(μ:ℂ)*starFieldA L 2 A x I):=by
 have F:=hA Iᶜ (by simp [card_compl,hi])
 have P:=lorentz_star_square3 (show aScale L x≠0 from (positive_a hL hx).ne') (d5 A x) I hi
 unfold starA at P
 rw [compl_compl] at P
 unfold starFieldA starA at F ⊢
 rw [compl_compl] at F
 calc _= -((hScale (aScale L x) 2:ℂ)*(signA Iᶜ:ℂ)*((hScale (aScale L x) 3:ℂ)*(signA I:ℂ)*d5 A x I)):=by rw [P,neg_neg]
      _=_:=by rw [F];ring
lemma mass_op_read(L:ℝ)(A:Field)(x:Chart)(I:Slot)(μ:ℝ):
 massOp L A x I=(-μ:ℝ)*A x I↔starFieldA L 3 (d5 A) x I=Complex.I*(μ:ℂ)*A x I:=by
 unfold massOp cscale
 push_cast
 constructor
 · intro H
   calc _= -Complex.I*(Complex.I*starFieldA L 3 (d5 A) x I):=by
           rw [←mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]
        _=_:=by rw [H];ring
 · intro H
   rw [H,←mul_assoc,←mul_assoc,Complex.I_mul_I];ring
/-- At the genuine marked angular point, cancel the nonzero measured
coexact mode. The original ten-dimensional self-duality requires
m=−signedCurl in the independently fixed external massOp convention. -/
theorem physical_selfdual_iff{L:ℝ}(hL:0<L)(n:ℕ)(c:Bool)(A:Field)(x:Chart)(hx:0<x 4):
 (∀I J:Slot,fieldStrength A (signedField n c) (x,0) I J=
   originalStar L A (signedField n c) (x,0) I J)↔
 (∀I:Slot,I.card=2→massOp L A x I=(-signedCurl n c L:ℝ)*A x I):=by
 rw [selfdual_rows]
 constructor
 · intro ⟨_,Q⟩ I hI
   have hJ:sampleSlotᶜ.card=3:=by simp [card_compl,sampleCard]
   have E:=Q I sampleSlotᶜ hI hJ
   rw [actual_sphere_derivative hL n c _ _ hJ] at E
   have H:=mul_right_cancel₀ (signed_nonzero hL n c) (show
      (Complex.I*(signedCurl n c L:ℂ)*A x I)*starFieldS L 2 (signedField n c) 0 sampleSlotᶜ=
      starFieldA L 3 (d5 A) x I*starFieldS L 2 (signedField n c) 0 sampleSlotᶜ by
      rw [←E];ring)
   exact (mass_op_read L A x I _).mpr H.symm
 · intro M
   have E:∀I:Slot,I.card=2→starFieldA L 3 (d5 A) x I=Complex.I*(signedCurl n c L:ℂ)*A x I:=
     fun I hi=>(mass_op_read L A x I _).mp (M I hi)
   constructor
   · intro I J hi hj
     rw [actual_external_derivative hL A x hx _ E I hi,signed_mode hL n c _ J hj];ring
   · intro I J hi hj
     rw [actual_sphere_derivative hL n c _ J hj,E I hi];ring
theorem selfdual_all_points{L:ℝ}(hL:0<L)(n:ℕ)(c:Bool)(A:Field)(x y:Chart)(hx:0<x 4)
 (M:∀I:Slot,I.card=2→massOp L A x I=(-signedCurl n c L:ℝ)*A x I):
 ∀I J:Slot,fieldStrength A (signedField n c) (x,y) I J=originalStar L A (signedField n c) (x,y) I J:=by
 apply (selfdual_rows L A (signedField n c) (x,y)).mpr
 have E:∀I:Slot,I.card=2→starFieldA L 3 (d5 A) x I=Complex.I*(signedCurl n c L:ℂ)*A x I:=
   fun I hi=>(mass_op_read L A x I _).mp (M I hi)
 constructor
 · intro I J hi hj
   rw [actual_external_derivative hL A x hx _ E I hi,signed_mode hL n c _ J hj];ring
 · intro I J hi hj
   rw [actual_sphere_derivative hL n c _ J hj,E I hi];ring
def rrMass(n:ℕ)(c:Bool)(L:ℝ):ℝ:= -signedCurl n c L
theorem physical_mass{L:ℝ}(hL:0<L)(n:ℕ)(c:Bool):
 |rrMass n c L*L|=(n:ℝ)+3∧standardDimension (rrMass n c L) L=(n:ℝ)+5:=by
 have H:0≤(n:ℝ)+3:=by positivity
 have E:rrMass n c L*L=if c then -((n:ℝ)+3) else (n:ℝ)+3:=by
   cases c <;>simp [rrMass,signedCurl] <;>field_simp [hL.ne'] <;>ring
 have A:|rrMass n c L*L|=(n:ℝ)+3:=by
   rw [E]
   cases c <;>simp only [Bool.false_eq_true,if_false,if_true,abs_neg,abs_of_nonneg H]
 exact ⟨A,by rw [standardDimension,A];ring⟩
/-- Actual nonzero external coordinate two-form radial rates in both
angular chiralities, with the geometric standard source dimension. -/
theorem actual_rr_indicial{L:ℝ}(hL:0<L)(n:ℕ)(c:Bool)(d e:ℝ)(he:e=1∨e= -1)(v:Coeff)(x:Chart)(hx:0<x 4)
 (I:Slot)(hi:isBoundary I)(hn:v I≠0)(ch:Complex.I*boundaryStar v I=(e:ℂ)*v I)
 (SD:∀J K:Slot,fieldStrength (radialMode d v) (signedField n c) (x,0) J K=
  originalStar L (radialMode d v) (signedField n c) (x,0) J K):
 |d|=(n:ℝ)+3:=by
 have P:=(physical_selfdual_iff hL n c (radialMode d v) x hx).mp SD I hi.1
 have E:=radial_rates hL (rrMass n c L) e d he v x hx I hi hn ch P
 rcases E with E|E
 · rw [E];exact (physical_mass hL n c).1
 · rw [E,neg_mul,abs_neg]; exact (physical_mass hL n c).1
end AdS5CFT4.Protected.KK.C4
#print axioms AdS5CFT4.Protected.KK.C4.physical_selfdual_iff
#print axioms AdS5CFT4.Protected.KK.C4.selfdual_all_points
#print axioms AdS5CFT4.Protected.KK.C4.physical_mass
#print axioms AdS5CFT4.Protected.KK.C4.actual_rr_indicial
