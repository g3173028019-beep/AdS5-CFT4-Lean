import AdS5CFT4.Protected.FourBPSPlacementSupport
/-! Actual finite-word Bargmann norm induced from the product
of the measured singleton Gram weights. Each of the 144
allowed Fock words has factorial weight one (all four
distinct spin labels have individual occupation zero or one),
and modulus-one coefficient. The selected raw four-Q
descendant consequently has exact norm 144 on the unit seed.
This is the ordered free word Gram, not the full finite-color
single-trace/multi-trace interacting Gram. -/
noncomputable section
namespace AdS5CFT4.Protected.FourBPS
open AdS5CFT4.SUSY.Singleton
open AdS5CFT4.SUSY.Singleton.IndexDifferential
open Finset Complex
open scoped ComplexConjugate

def wordWeight{n:ℕ}(p:WordOcc n):ℝ:=∏ i:Fin n,gramWeight (p i)
def wordGram{n:ℕ}(u v:WordFock n):ℂ:=
 ∑p∈((wordBasis n).repr u).support,(wordWeight p:ℂ)*conj (wordCoord p u)*wordCoord p v
theorem wordGram_self{n:ℕ}(u:WordFock n):
 (wordGram u u).re=∑p∈((wordBasis n).repr u).support,wordWeight p*normSq (wordCoord p u):=by
 unfold wordGram
 rw [Complex.re_sum]
 apply sum_congr rfl;intro q _
 rw [mul_assoc,←normSq_eq_conj_mul_self]
 simp

lemma wordGram_basis{n:ℕ}(p q:WordOcc n):
 wordGram (wordBasis n p) (wordBasis n q)=(wordWeight p:ℂ)*(if q=p then 1 else 0):=by
 unfold wordGram
 rw [Module.Basis.repr_self,Finsupp.support_single p (by norm_num)]
 by_cases h:q=p <;>simp [wordCoord_basis,h,eq_comm]

lemma occupation_zero_one(c:Placement)(j:Fin 4)(b:BI):((w4 c) j).1 b=0∨((w4 c) j).1 b=1:=by
 rw [w4_spin]
 rcases b with b|b <;>fin_cases b <;>simp <;>tauto

lemma placement_weight(c:Placement):wordWeight (w4 c)=1:=by
 unfold wordWeight
 apply prod_eq_one;intro j _
 unfold gramWeight
 apply prod_eq_one;intro b _
 rcases occupation_zero_one c j b with H|H <;>rw [H] <;>norm_num

theorem actual_unit_seed:wordGram fourPrimary fourPrimary=1:=by
 rw [fourPrimary,wordGram_basis]
 simp [wordWeight,p0,zOcc,gramWeight]

theorem actual_fourQ_norm:(wordGram d4 d4).re=144:=by
 rw [wordGram_self,actual_support_exact,sum_image (fun p _ q _ h=>target_placement_inj h)]
 simp only [placement_weight,placement_unit,mul_one,sum_const,card_univ,nsmul_eq_mul]
 rw [placement_count]
 norm_num

#print axioms wordGram_basis
#print axioms actual_unit_seed
#print axioms actual_fourQ_norm
end AdS5CFT4.Protected.FourBPS
