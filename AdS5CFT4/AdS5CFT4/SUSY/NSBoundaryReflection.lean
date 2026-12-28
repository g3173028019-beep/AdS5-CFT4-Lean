import AdS5CFT4.SUSY.JanusNormalBil
import AdS5CFT4.SUSY.ConformalSYMMixedBracket
/-! Ordinary NS5-like half-space classical boundary at x³=0,
zero θ-angle and no boundary matter. Source Gaiotto--Witten
arXiv:0804.2902v2 §2.1.1, Eqs.(2.7),(2.9),(2.12)--(2.18).
The *existing* real MW B₂=Γ3789 and eight-count from Janus
are reused. New result is its actual reflection on every field
strength/gauge slot, for the physical label equivalence:
even A_0,A_1,A_2,X_{4,5,6}; odd A_3,Y_{7,8,9}. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.NSBoundary
open Janus ClassicalSYM AdS5CFT4.Gauge
def pairSign(a b i:I10):ℂ:=if i=a∨i=b then -1 else 1
lemma generic_pair_move(a b i:I10)(ab:a≠b)(ha:sig10 a=1)(hb:sig10 b=1):
 (g10 a*g10 b)*g10 i=pairSign a b i • (g10 i*(g10 a*g10 b)):=by
 by_cases ia:i=a
 · subst i
   rw [pairSign,if_pos (Or.inl rfl),neg_one_smul,mul_assoc,g10_anti ab.symm,mul_neg,←mul_assoc,g10_sq,ha,one_smul,one_mul]
 · by_cases ib:i=b
   · subst i
     rw [pairSign,if_pos (Or.inr rfl),neg_one_smul,mul_assoc,g10_sq,hb,one_smul,mul_one,
      ←mul_assoc,g10_anti ab.symm,neg_mul,mul_assoc,g10_sq,hb,one_smul,mul_one,neg_neg]
   · rw [pairSign,if_neg (by exact not_or.mpr ⟨ia,ib⟩),one_smul,mul_assoc,
      g10_anti (Ne.symm ib),mul_neg,←mul_assoc,g10_anti (Ne.symm ia),neg_mul,neg_neg,mul_assoc]
def oddSlot(i:I10):Prop:=i=ji 0∨i=ji 4∨i=ji 5∨i=ji 6
instance (i:I10):Decidable (oddSlot i):=by unfold oddSlot;infer_instance
def reflection(i:I10):ℂ:=if oddSlot i then -1 else 1
lemma reflection_sq(i:I10):reflection i*reflection i=1:=by unfold reflection;split_ifs <;>norm_num
lemma B2_pair_read:Janus.B2=(g10 (ji 0)*g10 (ji 4))*(g10 (ji 5)*g10 (ji 6)):=by
 unfold Janus.B2 Y triple g
 noncomm_ring
theorem actual_B2_move(i:I10):
 Janus.B2*g10 i=reflection i • (g10 i*Janus.B2):=by
 rw [B2_pair_read,mul_assoc,generic_pair_move (ji 5) (ji 6) i (by decide) (by norm_num [sig10,ji]) (by norm_num [sig10,ji]),
  mul_smul_comm,←mul_assoc,generic_pair_move (ji 0) (ji 4) i (by decide) (by norm_num [sig10,ji]) (by norm_num [sig10,ji]),
  smul_mul_assoc,smul_smul,mul_assoc]
 have E:pairSign (ji 5) (ji 6) i*pairSign (ji 0) (ji 4) i=reflection i:=by
  rcases i with i|i <;>fin_cases i <;>norm_num [pairSign,reflection,oddSlot,ji]
 rw [E]
theorem actual_pairs_move(i j:I10):
 Janus.B2*(g10 i*g10 j)=(reflection i*reflection j) • ((g10 i*g10 j)*Janus.B2):=by
 rw [←mul_assoc,actual_B2_move,smul_mul_assoc,mul_assoc,actual_B2_move,mul_smul_comm,smul_smul,←mul_assoc]
theorem physical_boundary_slots:
 (∀μ:Space, reflection (extIndex μ)=if μ=3 then -1 else 1) ∧
 (∀a:ScalarLabel, reflection (intIndex a)=if 3≤a.val then -1 else 1):=by
 constructor
 · intro μ;fin_cases μ <;>norm_num [reflection,oddSlot,ji,extIndex,labelEquiv]
 · intro a;fin_cases a
   · change reflection (Sum.inl 4) = 1
     norm_num [reflection,oddSlot,ji]
   · change reflection (Sum.inr 0) = 1
     norm_num [reflection,oddSlot,ji]
   · change reflection (Sum.inr 1) = 1
     norm_num [reflection,oddSlot,ji]
   · change reflection (Sum.inr 2) = -1
     norm_num [reflection,oddSlot,ji]
   · change reflection (Sum.inr 3) = -1
     norm_num [reflection,oddSlot,ji]
   · change reflection (Sum.inr 4) = -1
     norm_num [reflection,oddSlot,ji]
lemma NSgate:Janus.B2=P 0 1:=by simp [P]
theorem NS_eight:Module.finrank ℝ (preserved 0)=8:=eight_parameters 0
theorem NS_projector(v:MWfixed):v∈preserved 0↔Janus.B2*ᵥleft v.val=left v.val:=by
 rw [physical_gate]
 rw [Real.sin_zero,Real.cos_zero,←NSgate]
#print axioms actual_B2_move
#print axioms actual_pairs_move
#print axioms physical_boundary_slots
#print axioms NS_eight
#print axioms NS_projector
end AdS5CFT4.SUSY.IIBSpin.NSBoundary
