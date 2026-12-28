import AdS5CFT4.Protected.IIBMixedOneFormMass
import AdS5CFT4.Protected.IIBInternalScalarRadial
/-! Actual external one-form radial slot of the mixed G3 vector.
The same original exterior/Hodge equation gives the Proca
indicial polynomial, independently of the metric/F5 vector. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.MixedOne
open Finset Real Complex Filter Set
open scoped BigOperators Topology
def radialA(d:ℝ):Field:=fun x I=>if I=({1}:Slot) then scalarPower d x else 0
lemma radialA_pd(d:ℝ)(x:Chart)(hx:0<x 4)(I:Slot)(i:Idx):
 partDeriv (fun y=>radialA d y I) x i=
 if I=({1}:Slot) ∧ i=4 then ((d*(x 4)^(d-1):ℝ):ℂ) else 0:=by
 by_cases E:I=({1}:Slot)
 · simp only [radialA,E,if_true,true_and]
   apply pd_scalarPower d x hx
 · simp [radialA,E,partDeriv]
lemma curl_slot:∀J:Slot, (4:Idx)∈J ∧ J.erase 4={1} ↔ J=({1,4}:Slot):=by decide
lemma radial_d_read(d:ℝ)(x:Chart)(hx:0<x 4)(I:Slot):
 d5 (radialA d) x I=if I=({1,4}:Slot) then -((d*(x 4)^(d-1):ℝ):ℂ) else 0:=by
 unfold d5
 simp_rw [radialA_pd d x hx]
 by_cases H4:(4:Idx)∈I
 · rw [sum_eq_single_of_mem 4 H4]
   · by_cases H:I=({1,4}:Slot)
     · subst I
       have E:({1,4}:Slot).erase 4={1}:=by decide
       have F:before ({1,4}:Slot) 4=1:=by decide
       rw [E,F];norm_num
     · have E:¬(I.erase (4:Idx)={1}):=fun e=>H ((curl_slot I).1 ⟨H4,e⟩)
       simp [H,E]
   · intro i hi h;simp [h]
 · have E:I≠({1,4}:Slot):=by intro e;subst I;exact H4 (by decide)
   rw [if_neg E]
   apply sum_eq_zero;intro i hi
   have N:i≠4:=fun e=>H4 (e ▸ hi)
   simp [N]
def radialStarSlot:Slot:=(univ.erase 1).erase 4
lemma curl_star_slot:∀J:Slot,Jᶜ=({1,4}:Slot) ↔ J=radialStarSlot:=by decide
lemma radial_star_sign:signA ({1,4}:Slot)=1:=by decide
lemma radial_star_two(L d:ℝ)(x:Chart)(hx:0<x 4)(J:Slot):
 starFieldA L 2 (d5 (radialA d)) x J=
 if J=radialStarSlot then -((L*d:ℝ):ℂ)*scalarPower (d-2) x else 0:=by
 unfold starFieldA starA
 rw [radial_d_read d x hx]
 by_cases H:J=radialStarSlot
 · have E:Jᶜ=({1,4}:Slot):=(curl_star_slot J).2 H
   rw [if_pos E,if_pos H,E,radial_star_sign]
   unfold hScale aScale scalarPower
   have A:(L/x 4)^5/((L/x 4)^2)^2=L/x 4:=by
     by_cases h:L=0
     · simp [h]
     · field_simp [h,hx.ne']
   rw [A]
   have B:(x 4)^(d-1)=(x 4)^(d-2)*(x 4):=by
     calc _=(x 4)^(d-2+1):=by congr 1;ring
          _=_:=by rw [Real.rpow_add hx,Real.rpow_one]
   rw [B]
   push_cast;field_simp [(show (x 4:ℂ)≠0 by exact_mod_cast hx.ne')] <;>ring
 · have E:Jᶜ≠({1,4}:Slot):=fun e=>H ((curl_star_slot J).1 e)
   simp [H,E]
lemma star_two_eventual(L d:ℝ)(x:Chart)(hx:0<x 4)(J:Slot):
 (fun y=>starFieldA L 2 (d5 (radialA d)) y J)=ᶠ[𝓝 x]
 fun y=>if J=radialStarSlot then -((L*d:ℝ):ℂ)*scalarPower (d-2) y else 0:=by
 have H:∀ᶠ y:Chart in 𝓝 x,0<y 4:=(continuous_apply 4).continuousAt.eventually (lt_mem_nhds hx)
 filter_upwards [H] with y hy;exact radial_star_two L d y hy J
lemma radial_star_two_pd(L d:ℝ)(x:Chart)(hx:0<x 4)(J:Slot)(i:Idx):
 partDeriv (fun y=>starFieldA L 2 (d5 (radialA d)) y J) x i=
 if J=radialStarSlot ∧ i=4 then -((L*d*(d-2)*(x 4)^(d-3):ℝ):ℂ) else 0:=by
 have H:=(star_two_eventual L d x hx J).fderiv_eq (𝕜:=ℝ)
 unfold partDeriv at H ⊢
 rw [H]
 by_cases E:J=radialStarSlot
 · simp only [E,true_and,if_true]
   change partDeriv (fun y=> -((L*d:ℝ):ℂ)*scalarPower (d-2) y) x i=_
   rw [pd_const _ _ _ _ (scalarPower_smooth _ _ hx),pd_scalarPower (d-2) x hx]
   by_cases hi:i=4
   · simp only [hi,if_true]
     rw [show d-2-1=d-3 by ring]
     push_cast;ring
   · simp [hi]
 · simp [E]
theorem actual_external_density(L d:ℝ)(x:Chart)(hx:0<x 4):
 d5 (starFieldA L 2 (d5 (radialA d))) x (univ.erase 1)=
 (L*d*(d-2)*(x 4)^(d-3):ℝ):=by
 change (∑i∈(univ:Slot).erase 1,(-1:ℂ)^before (univ.erase 1) i*
    partDeriv (fun y=>starFieldA L 2 (d5 (radialA d)) y ((univ.erase 1).erase i)) x i)=_
 simp_rw [radial_star_two_pd L d x hx]
 rw [sum_eq_single_of_mem 4 (by decide)]
 · have E:before (univ.erase (1:Idx)) 4=3:=by decide
   rw [E];norm_num [radialStarSlot]
 · intro i hi h;simp [h]
lemma actual_mass_slot(L d:ℝ)(x:Chart):
 starFieldA L 1 (radialA d) x (univ.erase 1)= -((L/x 4)^3:ℝ)*scalarPower d x:=by
 unfold starFieldA starA radialA
 rw [singleton_complement]
 have E:signA ({1}:Slot)=-1:=by decide
 rw [E,if_pos rfl]
 unfold hScale aScale
 have H:(L/x 4)^5/((L/x 4)^2)^1=(L/x 4)^3:=by
   by_cases h:L/x 4=0
   · simp [h]
   · field_simp [h]
 rw [H];norm_num
theorem actual_indicial{L:ℝ}(hL:0<L)(d:ℝ)(x:Chart)(hx:0<x 4)
 (e:d5 (starFieldA L 2 (d5 (radialA d))) x (univ.erase 1)+
   (8/(L:ℂ)^2)*starFieldA L 1 (radialA d) x (univ.erase 1)=0):
 d*(d-2)=8:=by
 rw [actual_external_density L d x hx,actual_mass_slot] at e
 unfold scalarPower at e
 have H:(x 4)^d=(x 4)^(d-3)*(x 4)^3:=by
   rw [←Real.rpow_natCast,←Real.rpow_add hx];congr 1 <;>norm_num <;>ring
 rw [H] at e
 have B:(L/x 4)^3*((x 4)^(d-3)*(x 4)^3)=L^3*(x 4)^(d-3):=by field_simp [hx.ne'] <;>ring
 have A:(L*d*(d-2)*(x 4)^(d-3))-(8/L^2)*((L/x 4)^3*((x 4)^(d-3)*(x 4)^3))=0:=by
   have C:(L*d*(d-2)*(x 4)^(d-3))+(8/L^2)*(-((L/x 4)^3)*((x 4)^(d-3)*(x 4)^3))=0:=by exact_mod_cast e
   linear_combination C
 rw [B] at A
 have F:(8/L^2)*(L^3*(x 4)^(d-3))=8*L*(x 4)^(d-3):=by field_simp [hL.ne'] <;>ring
 rw [F] at A
 have E:L*(x 4)^(d-3)≠0:=mul_ne_zero hL.ne' (rpow_pos_of_pos hx _).ne'
 apply mul_right_cancel₀ E
 linear_combination A
theorem selected_dimension{L:ℝ}(hL:0<L)(d:ℝ)(hd:1≤d)(x:Chart)(hx:0<x 4)
 (e:d5 (starFieldA L 2 (d5 (radialA d))) x (univ.erase 1)+
   (8/(L:ℂ)^2)*starFieldA L 1 (radialA d) x (univ.erase 1)=0):d+1=5:=by
 have E:=actual_indicial hL d x hx e
 have H:(d-4)*(d+2)=0:=by linear_combination E
 rcases mul_eq_zero.mp H with h|h
 · linarith
 · linarith
end AdS5CFT4.Protected.KK.ThreeForm.MixedOne
#print axioms AdS5CFT4.Protected.KK.ThreeForm.MixedOne.actual_external_density
#print axioms AdS5CFT4.Protected.KK.ThreeForm.MixedOne.selected_dimension
