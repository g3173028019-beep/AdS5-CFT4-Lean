import AdS5CFT4.Protected.FourBPSPlacements
/-! Each allowed placement determines a unique backward readout
at each of the four actual odd coproducts. Its coefficient is
a product of unit exterior signs, even when an opposite
chirality overlaps on a site. Thus every one of the 144
distinct physical words has coefficient of modulus one. -/
noncomputable section
namespace AdS5CFT4.Protected.FourBPS
open AdS5CFT4.SUSY.Singleton
open AdS5CFT4.SUSY.Singleton.IndexDifferential
open AdS5CFT4.SUSY.Singleton.Stress (signInt)
open Finset Complex

lemma sign_unit(a:Fin 4)(f:Finset (Fin 4))(h:signInt a f≠0):
 normSq (signInt a f:ℂ)=1:=by
 by_cases H:a∈f
 · exfalso;apply h;simp [signInt,H]
 · rw [show signInt a f=(-1:ℤ)^((f.filter (·<a)).card) by simp [signInt,H]]
   push_cast
   rw [map_pow normSq]
   norm_num

lemma qcoefficient_unit(ch:Bool)(p:Occupation)(h:qCoefficient ch p≠0):
 normSq (qCoefficient ch p:ℂ)=1:=by
 cases ch
 · change normSq (signInt 2 p.2:ℂ)=1
   exact sign_unit _ _ h
 · have H:1∈p.2:=by by_contra H;apply h;simp [qCoefficient,H]
   rw [show qCoefficient true p=signInt 1 (p.2.erase 1) by simp [qCoefficient,H]]
   exact sign_unit _ _ (by simpa [qCoefficient,H] using h)

lemma siteCoeff_unit{n:ℕ}(j:Fin n)(p:WordOcc n)(ch:Bool)(h:qCoefficient ch (p j)≠0):
 normSq (siteCoeff j p ch)=1:=by
 unfold siteCoeff
 rw [map_prod normSq]
 apply prod_eq_one
 intro i _
 unfold prefixCoeff
 by_cases H:i=j
 · subst i;simpa using qcoefficient_unit ch (p j) h
 · rw [if_neg H]
   split_ifs
   · rw [map_pow normSq];norm_num
   · norm_num

def placementCoeff(c:Placement):ℂ:=siteCoeff (R1 c) (w3 c) false*
 (siteCoeff (R0 c) (w2 c) false*(siteCoeff (L1 c) (w1 c) true*siteCoeff (L0 c) p0 true))

theorem actual_placement_coefficient(c:Placement):wordCoord (w4 c) d4=placementCoeff c:=by
 rw [d4,show w4 c=move false 1 (R1 c) (w3 c) from rfl,
   actual_coordinate_pullback false 1 (R1 c) (w3 c) (q4_legal c) (w4_unique c),
   d3,show w3 c=move false 0 (R0 c) (w2 c) from rfl,
   actual_coordinate_pullback false 0 (R0 c) (w2 c) (q3_legal c) (w3_unique c),
   d2,show w2 c=move true 1 (L1 c) (w1 c) from rfl,
   actual_coordinate_pullback true 1 (L1 c) (w1 c) (q2_legal c) (w2_unique c),
   d1,show w1 c=move true 0 (L0 c) p0 from rfl,
   actual_coordinate_pullback true 0 (L0 c) p0 (q1_legal c) (w1_unique c),
   fourPrimary,wordCoord_basis,if_pos rfl,mul_one]
 rfl

theorem placement_unit(c:Placement):normSq (wordCoord (w4 c) d4)=1:=by
 rw [actual_placement_coefficient]
 unfold placementCoeff
 simp only [normSq_mul,siteCoeff_unit _ _ _ (q1_legal c),siteCoeff_unit _ _ _ (q2_legal c),
   siteCoeff_unit _ _ _ (q3_legal c),siteCoeff_unit _ _ _ (q4_legal c),mul_one]

#print axioms actual_placement_coefficient
#print axioms placement_unit
end AdS5CFT4.Protected.FourBPS
