import AdS5CFT4.Protected.IIBInternalAngularModes
import AdS5CFT4.Protected.IIBInternalScalarRadial
/-! Selected actual internal angular families (holomorphic and
conjugate) linked to the independent canonical linear IIB equation.
The signed curl is no longer a postulated spectral input. The
standard radial scalar response branch is fixed by d≥2. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.InternalTwo
open AdS5CFT4.Moduli.IIB.RR
open ThreeForm Finset Complex
open scoped BigOperators
def signedField(n:ℕ)(conjugate:Bool):ThreeForm.Field:=
 if conjugate then conjField (angularField n) else angularField n
def signedCurl(n:ℕ)(conjugate:Bool)(L:ℝ):ℝ:=
 if conjugate then ((n:ℝ)+3)/L else -((n:ℝ)+3)/L
theorem signed_mode{L:ℝ}(hL:0<L)(n:ℕ)(conjugate:Bool)(y:FChart)(I:Slot5)(hi:I.card=2):
 starFieldS L 3 (d5 (signedField n conjugate)) y I=
 Complex.I*(signedCurl n conjugate L:ℂ)*signedField n conjugate y I:=by
 cases conjugate
 · simp only [signedField,signedCurl,Bool.false_eq_true,if_false]
   exact actual_internal_curl hL n y I hi
 · simp only [signedField,signedCurl,if_true]
   exact opposite_curl hL n y I hi
lemma signed_nonzero{L:ℝ}(hL:0<L)(n:ℕ)(conjugate:Bool):
 starFieldS L 2 (signedField n conjugate) (0:FChart) sampleSlotᶜ≠0:=by
 cases conjugate
 · exact nonzero_star hL n
 · exact nonzero_star_opposite hL n
lemma signed_smooth(n:ℕ)(conjugate:Bool)(y:FChart):smoothAt (signedField n conjugate) y:=by
 cases conjugate
 · exact angular_smooth n y
 · intro I
   exact Complex.conjCLE.differentiableAt.comp y (angular_smooth n y I)
theorem selected_radial_dimension{L:ℝ}(hL:0<L)(n:ℕ)(conjugate:Bool)(d:ℝ)(hd:2≤d)(x:Chart)(hx:0<x 4)
 (hAD:smoothAt (starFieldA L 1 (d5 (scalarForm (scalarPower d)))) x)
 (hAS:smoothAt (starFieldA L 0 (scalarForm (scalarPower d))) x)
 (hSW:smoothAt (starFieldS L 2 (signedField n conjugate)) (0:FChart))
 (hSD:smoothAt (starFieldS L 3 (d5 (signedField n conjugate))) (0:FChart))
 (eom:d10 (internalStar L (scalarPower d) (signedField n conjugate)) (x,0) univ sampleSlotᶜ=
 Complex.I*rrElectricWedge L (scalarPower d) (signedField n conjugate) (x,0) sampleSlotᶜ):
 d=if conjugate then (n:ℝ)+7 else (n:ℝ)+3:=by
 have E:=scalar_reduced hL (signedCurl n conjugate L) (scalarPower d) (signedField n conjugate) (x,0)
   hAD hAS hSW hSD (signed_smooth n conjugate _) sampleSlotᶜ (by simp [card_compl,sampleCard])
   (signed_mode hL n conjugate) (signed_nonzero hL n conjugate) eom
 have K:=actual_scalar_indicial hL d (signedCurl n conjugate L) x hx E
 have F:L^2*scalarMass (signedCurl n conjugate L) L=
   (signedCurl n conjugate L*L)^2+4*(signedCurl n conjugate L*L):=by
     unfold scalarMass;field_simp [hL.ne'] <;>ring
 rw [F] at K
 cases conjugate
 · simp only [signedCurl,Bool.false_eq_true,if_false] at K ⊢
   have H: -((n:ℝ)+3)/L*L= -((n:ℝ)+3):=by field_simp [hL.ne']
   rw [H] at K
   have A:(d-((n:ℝ)+3))*(d+((n:ℝ)-1))=0:=by linear_combination K
   rcases mul_eq_zero.mp A with A|A
   · linarith
   · have N:0≤(n:ℝ):=by positivity
     exfalso;linarith
 · simp only [signedCurl,if_true] at K ⊢
   have H: ((n:ℝ)+3)/L*L=(n:ℝ)+3:=by field_simp [hL.ne']
   rw [H] at K
   have A:(d-((n:ℝ)+7))*(d+((n:ℝ)+3))=0:=by linear_combination K
   rcases mul_eq_zero.mp A with A|A
   · linarith
   · have N:0≤(n:ℝ):=by positivity
     exfalso;linarith
end AdS5CFT4.Protected.KK.InternalTwo
#print axioms AdS5CFT4.Protected.KK.InternalTwo.selected_radial_dimension
