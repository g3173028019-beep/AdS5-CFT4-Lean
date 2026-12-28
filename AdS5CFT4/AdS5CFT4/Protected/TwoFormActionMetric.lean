import AdS5CFT4.Protected.IIBExternalKineticSplit
import AdS5CFT4.Protected.IIBThreeFormMass
/-! The genuine diagonal AdS5 volume-weighted Hermitian p-form pair.
The odd-dimensional Lorentzian metric makes Hodge on 3-forms an
anti-isometry, and the i-star derivative has the exact metric-free
wedge term in the second-order reduced action. In particular the
quadratic polynomial in M=i*d has the correct sign of the original
|dB|² term; it is not a positive-definite Euclidean Hodge assumption. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.Action
open Finset Complex
open scoped BigOperators ComplexConjugate
def pair(a:ℝ)(p:ℕ)(B C:Coeff):ℂ:=
 ∑I:Slot,if I.card=p then (hScale a p:ℂ)*(timeSign I:ℂ)*conj (B I)*C I else 0
def wedge23(B D:Coeff):ℂ:=
 ∑I:Slot,if I.card=2 then (sort5 I Iᶜ:ℂ)*B I*D Iᶜ else 0
def Istar(a:ℝ)(D:Coeff):Coeff:=fun I=>Complex.I*starA a 3 D I
lemma time_sign_read(I:Slot):(timeSign I:ℂ)=((if (0:Idx)∈I then (-1:ℤ) else 1):ℂ):=by
 unfold timeSign;split_ifs <;>norm_num
set_option maxRecDepth 6000 in
lemma metric_sort:∀I:Slot,I.card=2→(if (0:Idx)∈I then (-1:ℤ) else 1)*signA Iᶜ= -sort5 I Iᶜ:=by decide +kernel
lemma metric_sort_complex(I:Slot)(h:I.card=2):(timeSign I:ℂ)*(signA Iᶜ:ℂ)= -(sort5 I Iᶜ:ℂ):=by
 rw [time_sign_read]
 exact_mod_cast metric_sort I h
lemma hScale_pair{a:ℝ}(ha:a≠0):hScale a 2*hScale a 3=1:=by unfold hScale;field_simp [ha]
lemma pair_scale_left(a:ℝ)(p:ℕ)(B C:Coeff)(c:ℂ):pair a p (fun I=>c*B I) C=conj c*pair a p B C:=by
 unfold pair;rw [mul_sum];apply sum_congr rfl;intro I _
 by_cases H:I.card=p <;>simp [H] <;>ring
lemma pair_scale_right(a:ℝ)(p:ℕ)(B C:Coeff)(c:ℂ):pair a p B (fun I=>c*C I)=c*pair a p B C:=by
 unfold pair;rw [mul_sum];apply sum_congr rfl;intro I _
 by_cases H:I.card=p <;>simp [H] <;>ring
lemma pair_add_left(a:ℝ)(p:ℕ)(B C D:Coeff):pair a p (fun I=>B I+C I) D=pair a p B D+pair a p C D:=by
 unfold pair;rw [←sum_add_distrib];apply sum_congr rfl;intro I _
 by_cases H:I.card=p <;>simp [H] <;>ring
lemma pair_add_right(a:ℝ)(p:ℕ)(B C D:Coeff):pair a p B (fun I=>C I+D I)=pair a p B C+pair a p B D:=by
 unfold pair;rw [←sum_add_distrib];apply sum_congr rfl;intro I _
 by_cases H:I.card=p <;>simp [H] <;>ring
lemma pair_conjugate(a:ℝ)(p:ℕ)(B C:Coeff):conj (pair a p B C)=pair a p C B:=by
 unfold pair;rw [map_sum];apply sum_congr rfl;intro I _
 by_cases H:I.card=p <;>simp [H] <;>ring
/-- Metric density of the original first-order derivative term. -/
theorem physical_wedge{a:ℝ}(ha:a≠0)(B D:Coeff):
 pair a 2 B (Istar a D)= -Complex.I*wedge23 (fun I=>conj (B I)) D:=by
 unfold pair Istar starA wedge23
 rw [mul_sum]
 apply sum_congr rfl;intro I _
 by_cases H:I.card=2
 · simp only [H,ite_true]
   have E:((hScale a 2:ℝ):ℂ)*(hScale a 3:ℂ)=1:=by exact_mod_cast hScale_pair ha
   linear_combination (Complex.I*conj (B I)*D Iᶜ)*(E*(timeSign I:ℂ)*(signA Iᶜ:ℂ)+metric_sort_complex I H)
 · simp [H]
lemma pair_diagonal(a:ℝ)(p:ℕ)(B:Coeff):pair a p B B=((a^5*normA a p B:ℝ):ℂ):=by
 unfold pair normA hScale
 push_cast;rw [mul_sum]
 apply sum_congr rfl;intro I _
 by_cases H:I.card=p <;>simp [H,normSq_eq_conj_mul_self] <;>ring
set_option maxRecDepth 6000 in
lemma sign_sq:∀I:Slot,signA I * signA I=1:=by decide +kernel
lemma time_complement(I:Slot):timeSign Iᶜ= -timeSign I:=by
 unfold timeSign
 by_cases H:(0:Idx)∈I <;>simp [H]
lemma weighted_star_factor{a:ℝ}(ha:a≠0):hScale a 2*(hScale a 3)^2=hScale a 3:=by
 rw [pow_two,←mul_assoc,hScale_pair ha,one_mul]
def complementEquiv:Slot≃Slot where
 toFun I:=Iᶜ
 invFun I:=Iᶜ
 left_inv:=compl_compl
 right_inv:=compl_compl
lemma star_slot_pair{a:ℝ}(ha:a≠0)(B C:Coeff)(I:Slot)(h:I.card=3):
 (hScale a 2:ℂ)*(timeSign Iᶜ:ℂ)*conj (Istar a B Iᶜ)*Istar a C Iᶜ=
 -((hScale a 3:ℂ)*(timeSign I:ℂ)*conj (B I)*C I):=by
 unfold Istar starA
 rw [compl_compl,time_complement]
 push_cast
 simp only [map_mul,Complex.conj_ofReal,map_intCast,Complex.conj_I]
 have A:((signA I:ℤ):ℂ)*(signA I:ℂ)=1:=by exact_mod_cast sign_sq I
 have E:((hScale a 2:ℝ):ℂ)*(hScale a 3:ℂ)^2=(hScale a 3:ℂ):=by exact_mod_cast weighted_star_factor ha
 calc _= -(timeSign I:ℂ)*conj (B I)*C I*
     ((-Complex.I*Complex.I)*((signA I:ℂ)*(signA I:ℂ))*((hScale a 2:ℂ)*(hScale a 3:ℂ)^2)):=by ring
      _=_:=by rw [A,E];simp [neg_mul,Complex.I_mul_I];ring
/-- The original Lorentzian kinetic norm and the M-polynomial form
carry the opposite metric sign. -/
theorem original_kinetic_sign{a:ℝ}(ha:a≠0)(B C:Coeff):
 pair a 2 (Istar a B) (Istar a C)= -pair a 3 B C:=by
 unfold pair
 rw [←Equiv.sum_comp complementEquiv (fun I:Slot=>if I.card=2 then
     (hScale a 2:ℂ)*(timeSign I:ℂ)*conj (Istar a B I)*Istar a C I else 0),←sum_neg_distrib]
 apply sum_congr rfl;intro I _
 change (if Iᶜ.card=2 then _ else 0)= -(if I.card=3 then _ else 0)
 by_cases H:I.card=3
 · rw [if_pos H,if_pos (by simp [card_compl,H])]
   exact star_slot_pair ha B C I H
 · have N:Iᶜ.card≠2:=by rw [card_compl];simp;intro E;apply H;omega
   simp [H,N]
end AdS5CFT4.Protected.KK.ThreeForm.Action
#print axioms AdS5CFT4.Protected.KK.ThreeForm.Action.physical_wedge
#print axioms AdS5CFT4.Protected.KK.ThreeForm.Action.original_kinetic_sign
