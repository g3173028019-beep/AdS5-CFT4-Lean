import AdS5CFT4.Protected.HiddenTen4444BarnesContours
/-! Original convergent Fourier/Barnes integrals of each
first-twist-eight 4444 Mellin term on its own physical
separating vertical line. The Gamma arguments in the answer
combine to factorials independently of that chosen line. -/
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen.FourRow
open Complex Finset MeasureTheory
open AdS5CFT4.Protected.HiddenTen
open AdS5CFT4.Protected.HiddenTen.ThreeRow
open AdS5CFT4.SUSY.BetaContour AdS5CFT4.SUSY.Hahn

def exactBarnes(t:Triple)(r s:Fin 3):ℝ:=
 (Nat.factorial 5:ℝ)*((1+t.1.val+r.val+s.val).factorial:ℝ)*
 (((4-t.2.2.val+r.val).factorial:ℕ):ℝ)*(((4-t.2.1.val+s.val).factorial:ℕ):ℝ)/
 ((7+t.1.val+r.val+s.val).factorial:ℝ)

lemma four_factorial(t:Triple)(h:t∈compositions)(r s:Fin 3):
 four (ap t) (bp t) (al t+r.val) (bl t+s.val)=exactBarnes t r s:=by
 have E:((t.1.val:ℝ)+(t.2.1.val:ℝ)+(t.2.2.val:ℝ))=2:=by exact_mod_cast (composition_degree t).mp h
 have N:t.2.2.val≤4:=by omega
 have M:t.2.1.val≤4:=by omega
 unfold four exactBarnes
 rw [show ((al t+r.val)+bp t)+((bl t+s.val)+ap t)=((7+t.1.val+r.val+s.val:ℕ):ℝ)+1 by
     unfold al bl ap bp;push_cast;linear_combination -E,
   show ap t+bp t=((5:ℕ):ℝ)+1 by unfold ap bp;norm_num <;>ring,
   show (al t+r.val)+(bl t+s.val)=((1+t.1.val+r.val+s.val:ℕ):ℝ)+1 by
     unfold al bl ap bp;push_cast;linear_combination -E,
   show (al t+r.val)+bp t=((4-t.2.2.val+r.val:ℕ):ℝ)+1 by
     unfold al ap bp;push_cast [Nat.cast_sub N];ring,
   show (bl t+s.val)+ap t=((4-t.2.1.val+s.val:ℕ):ℝ)+1 by
     unfold bl bp ap;push_cast [Nat.cast_sub M];ring]
 simp only [Real.Gamma_nat_eq_factorial]

theorem actual_each_integral(t:Triple)(h:t∈compositions):
 (∫y,base44 t y*amp44 t y)=
 (∑r:Fin 3,∑s:Fin 3,gammaCoeff t.2.2 r*gammaCoeff t.2.1 s*(exactBarnes t r s:ℂ))/denom t:=by
 obtain ⟨A,B,C,D⟩:=true_contours t h
 have Q(r:Fin 3):0<al t+r.val:=by positivity
 have R(s:Fin 3):0<bl t+s.val:=by positivity
 have I(r s:Fin 3):Integrable (fun y=>gammaCoeff t.2.2 r*gammaCoeff t.2.1 s*
    (pair (ap t) (bp t) y*pair (al t+r.val) (bl t+s.val) y)):=by
   have T:=pair_product_int A B (Q r) (R s) 0
   have H:Integrable (fun y=>pair (ap t) (bp t) y*pair (al t+r.val) (bl t+s.val) y):=by
     simpa [AdS4CFT3.MellinContactDoubleFourier.phase] using T
   exact H.const_mul _
 simp_rw [actual_gamma_cancel t h]
 rw [integral_div,integral_finsetSum _ (fun r _=>integrable_finsetSum _ (fun s _=>I r s))]
 simp_rw [integral_finsetSum _ (fun s _=>I _ s),integral_const_mul,barnes A B (Q _) (R _),four_factorial t h]

theorem six_integral_values:
 (∫y,base44 (2,0,0) y*amp44 (2,0,0) y)=(1/21:ℂ) ∧
 (∫y,base44 (1,1,0) y*amp44 (1,1,0) y)=(1/8:ℂ) ∧
 (∫y,base44 (1,0,1) y*amp44 (1,0,1) y)=(1/8:ℂ) ∧
 (∫y,base44 (0,2,0) y*amp44 (0,2,0) y)=(9/14:ℂ) ∧
 (∫y,base44 (0,0,2) y*amp44 (0,0,2) y)=(9/14:ℂ) ∧
 (∫y,base44 (0,1,1) y*amp44 (0,1,1) y)=(13/28:ℂ):=by
 refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
 rw [actual_each_integral _ (by simp [compositions])] <;>
 norm_num [gammaCoeff,exactBarnes,denom,Fin.sum_univ_three,Nat.factorial]

#print axioms four_factorial
#print axioms actual_each_integral
#print axioms six_integral_values
end AdS5CFT4.Protected.HiddenTen.FourRow
