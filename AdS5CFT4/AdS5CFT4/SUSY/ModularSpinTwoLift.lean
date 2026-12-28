import AdS5CFT4.SUSY.ModularSpinContinuous
import Mathlib.Topology.Order.IntermediateValue

/-! Each actual classical IIB half-phase has precisely two continuous
choices on the connected physical upper half plane, differing by a
constant global sign rather than arbitrary sign function. This
complements the nonmultiplicativity obstruction at the elliptic
stabilizer; no quantum S-duality/anomaly claim. -/
noncomputable section
open Matrix UpperHalfPlane Set
open scoped MatrixGroups UpperHalfPlane
namespace AdS5CFT4.SUSY.IIBSpin

lemma continuous_real_sign(f:ℍ→ℝ)(hf:Continuous f)(h:∀τ,f τ=1∨f τ= -1):
 (∀τ,f τ=1)∨∀τ,f τ= -1:=by
 by_cases A:∀τ,f τ=1
 · exact Or.inl A
 by_cases B:∀τ,f τ= -1
 · exact Or.inr B
 push_neg at A B
 obtain ⟨τ,hτ⟩:=A
 obtain ⟨σ,hσ⟩:=B
 have X:f τ= -1:=(h τ).resolve_left hτ
 have Y:f σ=1:=(h σ).resolve_right hσ
 have C:IsPreconnected (Set.range f):=isPreconnected_range hf
 have L:(-1:ℝ)∈Set.range f:=⟨τ,X⟩
 have U:(1:ℝ)∈Set.range f:=⟨σ,Y⟩
 have Z:(0:ℝ)∈Set.range f:=C.ordConnected.out L U (by norm_num: (0:ℝ)∈Icc (-1) 1)
 obtain ⟨t,ht⟩:=Z
 have J:=h t
 rw [ht] at J
 norm_num at J

theorem continuous_lift_sign(M:SL(2,ℤ))(u v:ℍ→ℂ)
 (hu:Continuous u)(hv:Continuous v)
 (U:∀τ,IsSpinLift M τ (u τ))(V:∀τ,IsSpinLift M τ (v τ)):
 v=u∨v=fun τ=> -u τ:=by
 have N:∀τ,u τ≠0:=by
  intro τ E
  have H:=lift_unit (U τ)
  rw [E,norm_zero] at H
  norm_num at H
 let f:ℍ→ℝ:=fun τ=>(v τ/u τ).re
 have hf:Continuous f:=Complex.continuous_re.comp (hv.div hu N)
 have H(τ:ℍ):f τ=1∨f τ= -1:=by
  rcases lift_sign (U τ) (V τ) with E|E
  · left;simp [f,E,N τ]
  · right;simp [f,E,N τ]
 rcases continuous_real_sign f hf H with A|A
 · left;funext τ
   rcases lift_sign (U τ) (V τ) with E|E
   · exact E
   · have J:=A τ
     norm_num [f,E,N τ] at J
 · right;funext τ
   rcases lift_sign (U τ) (V τ) with E|E
   · have J:=A τ
     norm_num [f,E,N τ] at J
   · exact E

theorem two_actual_lifts(M:SL(2,ℤ)):
 ∃u:ℍ→ℂ,Continuous u∧(∀τ,IsSpinLift M τ (u τ))∧
    Continuous (fun τ=> -u τ)∧(∀τ,IsSpinLift M τ (-u τ))∧
    u≠(fun τ=> -u τ)∧
    ∀v:ℍ→ℂ,Continuous v→(∀τ,IsSpinLift M τ (v τ))→v=u∨v=(fun τ=> -u τ):=by
 refine ⟨chosenSpinLift M,continuous_chosen M,chosen_square M,(continuous_chosen M).neg,?_,?_,?_⟩
 · intro τ
   unfold IsSpinLift
   rw [neg_sq]
   exact chosen_square M τ
 · intro E
   have K:=congrFun E UpperHalfPlane.I
   have H:=lift_unit (chosen_square M UpperHalfPlane.I)
   have Z:chosenSpinLift M UpperHalfPlane.I=0:=by linear_combination K / 2
   rw [Z,norm_zero] at H
   norm_num at H
 · intro v hv V
   exact continuous_lift_sign M (chosenSpinLift M) v (continuous_chosen M) hv (chosen_square M) V

#print axioms continuous_lift_sign
#print axioms two_actual_lifts
end AdS5CFT4.SUSY.IIBSpin
