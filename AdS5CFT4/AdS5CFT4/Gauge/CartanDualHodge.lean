import AdS5CFT4.Protected.IIBThreeFormHodge
/-! Genuine increasing-basis external Hodge/volume pair of a
massless 5d Cartan one-form and electromagnetic dual two-form.
The prior 5+5 IIB Lorentzian star is reused, with complexified
bilinear action (real fields are its real slice). No massive
NS/RR doublet or compact BF substitution. -/
noncomputable section
namespace AdS5CFT4.Gauge.CartanDual
open Finset Complex
open AdS5CFT4.Protected.KK.ThreeForm (Slot Coeff sort5 signA starA hScale star_square sign_square)
open scoped BigOperators

def w23(F H:Coeff):ℂ:=∑I:Slot,if I.card=2 then (sort5 I Iᶜ:ℂ)*F I*H Iᶜ else 0
def w32(H F:Coeff):ℂ:=∑I:Slot,if I.card=3 then (sort5 I Iᶜ:ℂ)*H I*F Iᶜ else 0
def complementEquiv:Slot≃Slot:=⟨fun I=>Iᶜ,fun I=>Iᶜ,compl_compl,compl_compl⟩
set_option maxRecDepth 5000 in
theorem sort_even:∀I:Slot,I.card=2→sort5 I Iᶜ=sort5 Iᶜ I:=by decide

theorem actual_wedge_comm(F H:Coeff):w32 H F=w23 F H:=by
  unfold w32 w23
  rw [←Equiv.sum_comp complementEquiv (fun I:Slot=>if I.card=3 then (sort5 I Iᶜ:ℂ)*H I*F Iᶜ else 0)]
  apply sum_congr rfl
  intro I _
  change (if Iᶜ.card=3 then (sort5 Iᶜ Iᶜᶜ:ℂ)*H Iᶜ*F Iᶜᶜ else 0)=_
  rw [compl_compl]
  by_cases h:I.card=2
  · rw [if_pos h,if_pos (by simp [card_compl,h]),←sort_even I h];ring
  · have N:Iᶜ.card≠3:=by rw [card_compl];simp;omega
    simp [h,N]

theorem star_scale(a:ℝ)(p:ℕ)(c:ℂ)(F:Coeff):
    starA a p (fun I=>c*F I)=fun I=>c*starA a p F I:=by
  funext I
  unfold starA;ring

theorem star_add(a:ℝ)(p:ℕ)(F H:Coeff):
    starA a p (fun I=>F I+H I)=fun I=>starA a p F I+starA a p H I:=by
  funext I
  unfold starA;ring

theorem kinetic_symm(a:ℝ)(F G:Coeff):w23 F (starA a 2 G)=w23 G (starA a 2 F):=by
  unfold w23 starA
  apply sum_congr rfl
  intro I _
  rw [compl_compl]
  by_cases h:I.card=2 <;>simp [h] <;>ring

theorem wedge_scale_left(c:ℂ)(F H:Coeff):w23 (fun I=>c*F I) H=c*w23 F H:=by
  unfold w23
  rw [mul_sum]
  apply sum_congr rfl
  intro I _
  by_cases h:I.card=2 <;>simp [h] <;>ring

theorem wedge_scale_right(c:ℂ)(F H:Coeff):w23 F (fun I=>c*H I)=c*w23 F H:=by
  unfold w23
  rw [mul_sum]
  apply sum_congr rfl
  intro I _
  by_cases h:I.card=2 <;>simp [h] <;>ring

theorem wedge_add_left(F G H:Coeff):w23 (fun I=>F I+G I) H=w23 F H+w23 G H:=by
  unfold w23
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro I _
  by_cases h:I.card=2 <;>simp [h] <;>ring

theorem wedge_add_right(F H K:Coeff):w23 F (fun I=>H I+K I)=w23 F H+w23 F K:=by
  unfold w23
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro I _
  by_cases h:I.card=2 <;>simp [h] <;>ring

theorem nondegenerate(H:Coeff)(h:∀F:Coeff,w23 F H=0)(J:Slot)(hj:J.card=3):H J=0:=by
  have C:Jᶜ.card=2:=by simp [card_compl,hj]
  let F:Coeff:=fun I=>if I=Jᶜ then 1 else 0
  have E:=h F
  unfold w23 at E
  rw [sum_eq_single Jᶜ] at E
  · simp [F,C,compl_compl] at E
    have N:sort5 Jᶜ J≠0:=by unfold sort5;exact pow_ne_zero _ (by norm_num)
    exact E.resolve_left N
  · intro I _ hI;by_cases q:I.card=2 <;>simp [F,hI,q]
  · simp

theorem actual_star_square3 {a:ℝ}(ha:a≠0)(H:Coeff)(J:Slot)(hj:J.card=3):
    starA a 2 (starA a 3 H) J= -H J:=by
  unfold starA hScale
  rw [compl_compl]
  have C:Jᶜ.card=2:=by simp [card_compl,hj]
  have S:=sign_square Jᶜ C
  rw [compl_compl] at S
  have E:(signA J:ℂ)*(signA Jᶜ:ℂ)= -1:=by exact_mod_cast S
  push_cast
  field_simp [ha]
  linear_combination (H J)*E

#print axioms actual_wedge_comm
#print axioms kinetic_symm
#print axioms nondegenerate
#print axioms actual_star_square3
end AdS5CFT4.Gauge.CartanDual
