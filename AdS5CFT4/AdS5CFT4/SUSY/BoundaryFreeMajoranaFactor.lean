import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic
/-! Canonically normalized real Grassmann bilinear ½ψ^T A ψ.
The two crossed Pfaffian Wick pairings of two separated
bilinears, with skew coefficient tensors A,B, each yield the
same contribution with opposite Grassmann permutation sign.
Derive the real-vs-complex half factor from the actual finite
index contractions (Gaussian CAR/Wick rule as physical input).
Derivative jet slots can be included among the indices. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.BoundaryFree
variable {I J:Type*}[Fintype I][Fintype J]
def orientedWick(A:I→I→ℂ)(B:J→J→ℂ)(G:I→J→ℂ):ℂ:=
 -∑i:I,∑j:I,∑k:J,∑l:J,A i j*B k l*G i k*G j l
def realWick(A:I→I→ℂ)(B:J→J→ℂ)(G:I→J→ℂ):ℂ:=
 (1/4:ℂ)*∑i:I,∑j:I,∑k:J,∑l:J,A i j*B k l*(-G i k*G j l+G i l*G j k)
theorem actual_real_Wick_half(A:I→I→ℂ)(B:J→J→ℂ)(G:I→J→ℂ)
 (sk:∀k l,B l k= -B k l):
 realWick A B G=(1/2:ℂ)*orientedWick A B G:=by
 unfold realWick orientedWick
 have E:∀i:I,∀j:I,(∑k:J,∑l:J,A i j*B k l*G i l*G j k)=
  -(∑k:J,∑l:J,A i j*B k l*G i k*G j l):=by
  intro i j
  rw [Finset.sum_comm,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl;intro k _
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl;intro l _
  rw [sk k l];ring
 have H:(∑i:I,∑j:I,∑k:J,∑l:J,A i j*B k l*(-G i k*G j l+G i l*G j k))=
  -2*(∑i:I,∑j:I,∑k:J,∑l:J,A i j*B k l*G i k*G j l):=by
  have F:∀i:I,∀j:I,(∑k:J,∑l:J,A i j*B k l*(-G i k*G j l+G i l*G j k))=
   -2*(∑k:J,∑l:J,A i j*B k l*G i k*G j l):=by
   intro i j
   calc
    _=(∑k:J,∑l:J,-(A i j*B k l*G i k*G j l))+
       (∑k:J,∑l:J,A i j*B k l*G i l*G j k):=by
        rw [←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl;intro k _
        rw [←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl;intro l _
        ring
    _= -(∑k:J,∑l:J,A i j*B k l*G i k*G j l) +
       -(∑k:J,∑l:J,A i j*B k l*G i k*G j l):=by
         rw [E]
         simp
    _=_:=by ring
  simp_rw [F,←Finset.mul_sum]
 rw [H];ring
#print axioms actual_real_Wick_half
end AdS5CFT4.SUSY.BoundaryFree
