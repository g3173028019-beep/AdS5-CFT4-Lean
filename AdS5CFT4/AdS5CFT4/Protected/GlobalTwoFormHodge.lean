import AdS5CFT4.Protected.IIBThreeFormHodge
/-! Actual Lorentzian Hodge on the selected global AdS5 coframe
(dt,dρ,θ0,θ1,θ2), metric diag(-a²,a²,b²,b²,b²).
Time/radial and angular scales are retained independently. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalTwoForm
open Finset Matrix Real
open AdS5CFT4.Protected.KK.ThreeForm (Idx Slot Coeff signA)
def frameScale(a b:ℝ)(i:Idx):ℝ:=if i.val<2 then a else b
def eta(i:Idx):ℝ:=if i=0 then -1 else 1
def metric(a b:ℝ):Matrix Idx Idx ℝ:=diagonal (fun i=>eta i*frameScale a b i^2)
def vol(a b:ℝ):ℝ:=a^2*b^3
theorem determinant(a b:ℝ):(metric a b).det= -(a^4*b^6):=by
 rw [metric,det_diagonal,Fin.prod_univ_five]
 norm_num [eta,frameScale];ring
theorem actual_volume(a b:ℝ)(A:0<a)(B:0<b):sqrt |(metric a b).det|=vol a b:=by
 rw [determinant,abs_neg,abs_of_nonneg (by positivity)]
 unfold vol
 rw [show a^4*b^6=(a^2*b^3)^2 by ring,sqrt_sq] <;>positivity

def tSlot:Slot:={0,2}
def rSlot:Slot:={1,2}
def sSlot:Slot:={3,4}
def trY:Slot:={0,1,2}
def tStarY:Slot:={0,3,4}
def rStarY:Slot:={1,3,4}
def two(f g h:ℂ):Coeff:=fun J=>if J=tSlot then f else if J=rSlot then g else if J=sSlot then h else 0
def three(x y z:ℂ):Coeff:=fun J=>if J=trY then x else if J=tStarY then y else if J=rStarY then z else 0

def star(a b:ℝ)(T:Coeff):Coeff:=fun J=>
 (vol a b/(∏i∈Jᶜ,frameScale a b i^2):ℝ)*(signA Jᶜ:ℂ)*T Jᶜ

lemma complements:tSlotᶜ=rStarY∧rSlotᶜ=tStarY∧sSlotᶜ=trY∧
 signA rStarY= -1∧signA tStarY= -1∧signA trY= -1:=by decide

theorem actual_star(a b:ℝ)(A:0<a)(B:0<b)(x y z:ℂ)(J:Slot):
 star a b (three x y z) J=two (-z/(b:ℂ)) (-y/(b:ℂ)) (-(b:ℂ)/(a:ℂ)^2*x) J:=by
 obtain ⟨ct,cr,cs,ht,hr,hs⟩:=complements
 have T1:rStarY≠trY:=by decide
 have T2:rStarY≠tStarY:=by decide
 have T3:tStarY≠trY:=by decide
 have S1:rSlot≠tSlot:=by decide
 have S2:sSlot≠tSlot:=by decide
 have S3:sSlot≠rSlot:=by decide
 have Pr:(∏i∈rStarY,frameScale a b i^2)=a^2*b^4:=by
   norm_num [rStarY,frameScale,prod_insert] <;>ring_nf <;>simp
 have Pt:(∏i∈tStarY,frameScale a b i^2)=a^2*b^4:=by
   norm_num [tStarY,frameScale,prod_insert] <;>ring_nf <;>simp
 have Ps:(∏i∈trY,frameScale a b i^2)=a^4*b^2:=by
   norm_num [trY,frameScale,prod_insert] <;>ring_nf <;>simp
 by_cases H:J=tSlot
 · subst J
   simp only [star,ct,ht,Pr,two,if_pos rfl,three,if_neg T1,if_neg T2,vol,Int.cast_neg,Int.cast_one]
   push_cast;field_simp [A.ne',B.ne'] <;>ring
 · by_cases U:J=rSlot
   · subst J
     simp only [star,cr,hr,Pt,two,if_neg S1,if_pos rfl,three,if_neg T3,vol,Int.cast_neg,Int.cast_one]
     push_cast;field_simp [A.ne',B.ne'] <;>ring
   · by_cases V:J=sSlot
     · subst J
       simp only [star,cs,hs,Ps,two,if_neg S2,if_neg S3,if_pos rfl,three,vol,Int.cast_neg,Int.cast_one]
       push_cast;field_simp [A.ne',B.ne'] <;>ring
     · have K:Jᶜ≠rStarY:=fun E=>H (compl_injective (E.trans ct.symm))
       have L:Jᶜ≠tStarY:=fun E=>U (compl_injective (E.trans cr.symm))
       have M:Jᶜ≠trY:=fun E=>V (compl_injective (E.trans cs.symm))
       simp [star,two,three,H,U,V,K,L,M]

#print axioms actual_volume
#print axioms actual_star
end AdS5CFT4.Protected.GlobalTwoForm
