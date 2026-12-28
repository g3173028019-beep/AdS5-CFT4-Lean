import AdS5CFT4.Perturbative.BMNCutLists
import Mathlib.Algebra.BigOperators.Intervals
/-! # All-gap one-loop BMN trace splitting, including collision gaps.
No fixed length enumeration. The output of every actual differential
cut with an impurity in the detached trace vanishes by cyclicity of the
remaining one-impurity commutator. The surviving oriented cuts have
an explicit detached vacuum length and the two neighboring gap traces. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BMN
open Finset
set_option linter.unusedSectionVars false
variable {ι R:Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
theorem pure_output_zero (n:ℕ):(outSign (zs n):Pol ι R)=0:=by
  have E:=obs_rotate (ι:=ι) (R:=R) [true] (false::zs n)
  simp only [List.singleton_append,List.cons_append,List.nil_append,zs_snoc] at E
  rw [zs_succ] at E
  unfold outSign
  rw [E,sub_self]
theorem impurity_output (a b:ℕ):(outSign (zs a++(false::zs b)):Pol ι R)=
    two (a+1) b-two a (b+1):=by
  have E:=x_contact (ι:=ι) (R:=R) a b
  simpa only [zs_succ,List.cons_append,localBond,outSign] using E
def orientedSum (f g:Bool) (w:Word) (W:Word→Pol ι R):Pol ι R:=
    cutSum f w (fun a b=>cutSum g (b++a) (fun c d=>W c*outSign d))
theorem channel_eq (f g:Bool) (w:Word) (W:Word→Pol ι R):
    channel f g w W=orientedSum f g w W:=rfl
def forwardGap (r s:ℕ) (W:Word→Pol ι R):Pol ι R:=
    ∑ a ∈ range r,W (zs a)*(two (r-a) s-two (r-1-a) (s+1))
theorem forward_inner (r s:ℕ) (W:Word→Pol ι R):
    cutSum true (zs r++(false::zs s)) (fun a b=>W a*outSign b)=forwardGap r s W:=by
  rw [cut_append,cut_cons,cut_z_actual,cut_z_actual]
  unfold forwardGap
  simp only [Bool.false_eq_true,if_false,zero_add,pure_output_zero,mul_zero,sum_const_zero,add_zero]
  apply sum_congr rfl
  intro a A
  rw [impurity_output]
  have H:a<r:=mem_range.mp A
  rw [show r-1-a+1=r-a by omega]
theorem forward_all (r s:ℕ) (W:Word→Pol ι R):
    channel false true (twoWord r s) W=forwardGap r s W+forwardGap s r W:=by
  rw [channel_eq]
  unfold orientedSum twoWord
  rw [cut_append,cut_cons,cut_cons,cut_z_empty,cut_z_empty]
  simp only [if_true,List.nil_append,List.append_nil,add_zero]
  rw [forward_inner,forward_inner]
theorem reverse_inner (b s a:ℕ) (W:Word→Pol ι R):
    cutSum false (zs b++(false::(zs s++(false::zs a)))) (fun c d=>W c*outSign d)=
      W (zs b)*(two (s+1) a-two s (a+1)):=by
  rw [cut_append,cut_z_empty,cut_cons]
  rw [cut_append,cut_z_empty,cut_cons,cut_z_empty]
  simp [impurity_output,pure_output_zero]
def reverseGap (r s:ℕ) (W:Word→Pol ι R):Pol ι R:=
    ∑ a ∈ range r,W (zs (r-1-a))*(two (s+1) a-two s (a+1))
theorem reverse_all (r s:ℕ) (W:Word→Pol ι R):
    channel true false (twoWord r s) W=reverseGap r s W+reverseGap s r W:=by
  rw [channel_eq]
  unfold orientedSum twoWord
  rw [cut_append,cut_cons,cut_cons,cut_z_actual,cut_z_actual]
  simp only [Bool.false_eq_true,if_false,zero_add,List.cons_append,List.append_assoc]
  unfold reverseGap
  congr 1
  · apply sum_congr rfl
    intro a A
    exact reverse_inner (r-1-a) s a W
  · apply sum_congr rfl
    intro a A
    exact reverse_inner (s-1-a) r a W
theorem reverse_is_neg (r s:ℕ) (W:Word→Pol ι R):
    reverseGap r s W= -forwardGap r s W:=by
  unfold reverseGap forwardGap
  rw [←sum_neg_distrib]
  rw [←sum_range_reflect (fun a=>W (zs (r-1-a))*(two (s+1) a-two s (a+1))) r]
  apply sum_congr rfl
  intro a A
  have H:a<r:=mem_range.mp A
  rw [show r-1-(r-1-a)=a by omega,two_flip (s+1) (r-1-a),two_flip s (r-1-a+1),
    show r-1-a+1=r-a by omega]
  ring
/-- Exact splitting term on the evaluated two-impurity trace, including
all finite-N relations; the output is a sum of physical products of traces. -/
theorem actual_split (r s:ℕ):
    (nonplanar (twoWord r s):Pol ι R)=
       2*forwardGap r s (nonemptyTrace:Word→Pol ι R)+
       2*forwardGap s r nonemptyTrace:=by
  unfold nonplanar
  rw [forward_all,reverse_all,reverse_is_neg,reverse_is_neg]
  ring
end AdS5CFT4.Perturbative.BMN
#print axioms AdS5CFT4.Perturbative.BMN.actual_split
