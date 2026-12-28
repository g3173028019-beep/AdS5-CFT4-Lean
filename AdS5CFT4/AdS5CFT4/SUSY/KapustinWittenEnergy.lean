import AdS5CFT4.SUSY.KapustinWittenForms
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Local completed square at t=1 from the actual six oriented two-form
components and all finite color entries. The norm is the real positive
Hilbert–Schmidt trace norm at a chart point, with the two-form 1/2
factor accounted for by summing ascending pairs once. No integration
by parts or vanishing boundary term is presumed. -/
noncomputable section
namespace AdS5CFT4.SUSY.KapustinWitten
abbrev CM (N:ℕ):=Matrix (Fin N) (Fin N) ℂ
def lengthSq (z:ℂ):ℝ:=z.re^2+z.im^2
def realDot (z w:ℂ):ℝ:=z.re*w.re+z.im*w.im
def formEnergy {N:ℕ}(B:Two (CM N)):ℝ:=
 ∑ a:Fin N,∑ b:Fin N,∑ k:PairIx,lengthSq (B k a b)
def formPair {N:ℕ}(B C:Two (CM N)):ℝ:=
 ∑ a:Fin N,∑ b:Fin N,∑ k:PairIx,realDot (B k a b) (C k a b)
lemma length_nonneg (z:ℂ):0≤lengthSq z:=by unfold lengthSq;positivity
lemma length_zero (z:ℂ):lengthSq z=0 ↔ z=0:=by
 constructor
 · intro h
   unfold lengthSq at h
   have Hr:z.re=0:=by nlinarith [sq_nonneg z.re,sq_nonneg z.im]
   have Hi:z.im=0:=by nlinarith [sq_nonneg z.re,sq_nonneg z.im]
   exact Complex.ext Hr Hi
 · rintro rfl; simp [lengthSq]
theorem energy_nonneg {N:ℕ}(B:Two (CM N)):0≤formEnergy B:=by
 exact Finset.sum_nonneg fun a _=>Finset.sum_nonneg fun b _=>
   Finset.sum_nonneg fun k _=>length_nonneg _
theorem energy_faithful {N:ℕ}(B:Two (CM N)):formEnergy B=0 ↔ B=0:=by
 constructor
 · intro h
   unfold formEnergy at h
   funext k
   ext a b
   have h1:∑ b:Fin N,∑ k:PairIx,lengthSq (B k a b)=0:=
     (Finset.sum_eq_zero_iff_of_nonneg fun a _=>
       Finset.sum_nonneg fun b _=>Finset.sum_nonneg fun k _=>length_nonneg _).mp h a (Finset.mem_univ a)
   have h2:∑ k:PairIx,lengthSq (B k a b)=0:=
     (Finset.sum_eq_zero_iff_of_nonneg fun b _=>
       Finset.sum_nonneg fun k _=>length_nonneg _).mp h1 b (Finset.mem_univ b)
   exact (length_zero _).mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _=>
      length_nonneg _).mp h2 k (Finset.mem_univ k))
 · rintro rfl; simp [formEnergy,lengthSq]

lemma sum_six (f:PairIx→ℝ):
 (∑ k,f k)=f 0+f 1+f 2+f 3+f 4+f 5:=by
 rw [Fin.sum_univ_succ]
 change f 0+(f 1+(f 2+(f 3+(f 4+(f 5+0)))))=_
 ring

private lemma star0 {V:Type*}[AddCommGroup V](X:Two V):star2 X 0=X 5:=rfl
private lemma star1 {V:Type*}[AddCommGroup V](X:Two V):star2 X 1= -X 4:=rfl
private lemma star'2 {V:Type*}[AddCommGroup V](X:Two V):star2 X 2=X 3:=rfl
private lemma star3 {V:Type*}[AddCommGroup V](X:Two V):star2 X 3=X 2:=rfl
private lemma star4 {V:Type*}[AddCommGroup V](X:Two V):star2 X 4= -X 1:=rfl
private lemma star5 {V:Type*}[AddCommGroup V](X:Two V):star2 X 5=X 0:=rfl

/-- Pointwise square completion, with the exact interference sign
and coefficient. The cross term is not discarded. -/
theorem actual_square {N:ℕ}(X Y:Two (CM N)):
 formEnergy (selfDual (X+Y))+formEnergy (antiDual (X-Y))=
 formEnergy X+formEnergy Y+2*formPair X (star2 Y):=by
 unfold formEnergy formPair
 simp only [Finset.mul_sum,←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl;intro a ha
 apply Finset.sum_congr rfl;intro b hb
 simp only [sum_six]
 norm_num [selfDual,antiDual,star0,star1,star'2,star3,star4,star5,lengthSq,realDot,
   Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul,Complex.mul_re,Complex.mul_im,
   Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im] <;>ring

theorem square_zero_iff {N:ℕ}(X Y:Two (CM N)):
 formEnergy X+formEnergy Y+2*formPair X (star2 Y)=0 ↔ KW 1 X Y:=by
 rw [←actual_square]
 unfold KW
 simp only [one_smul,inv_one]
 constructor
 · intro h
   have hp:=energy_nonneg (selfDual (X+Y))
   have hm:=energy_nonneg (antiDual (X-Y))
   exact ⟨(energy_faithful _).mp (by linarith),(energy_faithful _).mp (by linarith)⟩
 · rintro ⟨h,g⟩
   rw [h,g,(energy_faithful _).mpr rfl,add_zero]
#print axioms energy_faithful
#print axioms actual_square
#print axioms square_zero_iff
end AdS5CFT4.SUSY.KapustinWitten
