import AdS5CFT4.SUSY.MWCubicColor

/-! Spinor part of the genuine cubic variation: actual cyclic odd
color traces contract precisely the measured Fierz coefficients.
All cyclic sums are actual finite sums over the positive chiral
16 spinor labels and the original arbitrary finite gauge colors. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.MWCubic
open ClassicalSYM IIBSpin MWFierz
variable {V:Type*}[AddCommGroup V][Module ℂ V]{N:ℕ}

lemma read_symm(i:I10)(a b:S16):read i a b=read i b a:=by
 have H:=congrArg (fun M:M32=>M (.inl a) (.inl b)) (single_symm i)
 change read i b a=read i a b at H
 exact H.symm
lemma Kswap1(a b u c:S16):contract b a u c=contract a b u c:=by
 unfold contract
 simp only [read_symm _ b a]
lemma Kswap2(a b u c:S16):contract a b c u=contract a b u c:=by
 unfold contract
 simp only [read_symm _ c u]
lemma KswapPairs(a b u c:S16):contract u c a b=contract a b u c:=by
 unfold contract
 apply Finset.sum_congr rfl
 intro i hi
 ring
lemma Kcycle(a b c u:S16):
 contract a b u c+contract b c u a+contract c a u b=0:=by
 rw [Kswap2 a b c u,Kswap2 b c a u,KswapPairs a u b c,Kswap1 a c u b,Kswap2 a c b u]
 have H:=actual_MW_Fierz a b c u
 -- rearrange the same three pairings, not the spinor components
 linear_combination H

def weight(ψ:S16→OddColor N V)(u:S16):E (V:=V):=
 ∑a:S16,∑b:S16,∑c:S16,contract a b u c • tr3 (ψ a) (ψ b) (ψ c)
def weight2(ψ:S16→OddColor N V)(u:S16):E (V:=V):=
 ∑a:S16,∑b:S16,∑c:S16,contract b c u a • tr3 (ψ a) (ψ b) (ψ c)
def weight3(ψ:S16→OddColor N V)(u:S16):E (V:=V):=
 ∑a:S16,∑b:S16,∑c:S16,contract c a u b • tr3 (ψ a) (ψ b) (ψ c)
lemma rotate2(ψ:S16→OddColor N V)(u:S16):weight2 ψ u=weight ψ u:=by
 unfold weight2 weight
 conv_lhs=>rw [Finset.sum_comm];enter [2,b];rw [Finset.sum_comm]
 apply Finset.sum_congr rfl;intro a _
 apply Finset.sum_congr rfl;intro b _
 apply Finset.sum_congr rfl;intro c _
 rw [tr3_cycle (ψ c) (ψ a) (ψ b)]
lemma rotate3(ψ:S16→OddColor N V)(u:S16):weight3 ψ u=weight ψ u:=by
 unfold weight3 weight
 conv_lhs=>enter [2,a];rw [Finset.sum_comm]
 conv_lhs=>rw [Finset.sum_comm]
 apply Finset.sum_congr rfl;intro a _
 apply Finset.sum_congr rfl;intro b _
 apply Finset.sum_congr rfl;intro c _
 rw [tr3_cycle (ψ b) (ψ c) (ψ a),tr3_cycle (ψ c) (ψ a) (ψ b)]
theorem weight_zero(ψ:S16→OddColor N V)(u:S16):weight ψ u=0:=by
 have H:weight ψ u+weight ψ u+weight ψ u=0:=by
  calc
   _=weight ψ u+weight2 ψ u+weight3 ψ u:=by rw [rotate2,rotate3]
   _=∑a:S16,∑b:S16,∑c:S16,(contract a b u c+contract b c u a+contract c a u b) • tr3 (ψ a) (ψ b) (ψ c):=by
    simp only [weight,weight2,weight3,Finset.sum_add_distrib,add_smul]
   _=0:=by simp only [Kcycle,zero_smul,Finset.sum_const_zero]
 have F:(3:ℂ) • weight ψ u=0:=by
  rw [show (3:ℂ)=1+1+1 by norm_num,add_smul,add_smul,one_smul,H]
 exact (smul_eq_zero.mp F).resolve_left (by norm_num)

def reverseWeight(ψ:S16→OddColor N V)(u:S16):E (V:=V):=
 ∑a:S16,∑b:S16,∑c:S16,contract a b u c • tr3 (ψ a) (ψ c) (ψ b)
lemma reverse_eq(ψ:S16→OddColor N V)(u:S16):reverseWeight ψ u=weight ψ u:=by
 unfold reverseWeight weight
 conv_lhs=>rw [Finset.sum_comm]
 apply Finset.sum_congr rfl;intro a _
 apply Finset.sum_congr rfl;intro b _
 apply Finset.sum_congr rfl;intro c _
 rw [Kswap1 a b u c,←tr3_cycle (ψ a) (ψ b) (ψ c)]
theorem reverse_zero(ψ:S16→OddColor N V)(u:S16):reverseWeight ψ u=0:=by rw [reverse_eq,weight_zero]

#print axioms Kcycle
#print axioms weight_zero
#print axioms reverse_zero
end AdS5CFT4.SUSY.MWCubic
