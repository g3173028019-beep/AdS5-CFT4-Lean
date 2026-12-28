import AdS5CFT4.Protected.GlobalCylinderLayers
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
/-! The angular word produced by the finite symmetric layers is
exactly the order-one Gegenbauer zonal polynomial on round S³.
Derive this directly from the finite homogeneous word recurrence
and literal trigonometric eigenfunction, not via dimension fitting. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalCylinder
open Finset Real
open scoped BigOperators
variable {R:Type*}[CommRing R]

lemma word_zero(z w:R):angularWord 0 z w=1:=by simp [angularWord]
lemma word_succ_left(m:ℕ)(z w:R):
 angularWord (m+1) z w=z*angularWord m z w+w^(m+1):=by
 unfold angularWord
 rw [sum_range_succ,mul_sum]
 simp only [Nat.sub_self,pow_zero,one_mul,Nat.succ_eq_add_one]
 congr 1
 apply sum_congr rfl
 intro j hj
 have H:j≤m:=by simpa using hj
 rw [show m+1-j=(m-j)+1 by omega,pow_succ]
 ring
lemma word_succ_right(m:ℕ)(z w:R):
 angularWord (m+1) z w=w*angularWord m z w+z^(m+1):=by
 unfold angularWord
 rw [sum_range_succ',mul_sum]
 simp only [Nat.sub_zero,pow_zero,mul_one]
 congr 1
 apply sum_congr rfl
 intro j hj
 rw [show m+1-(j+1)=m-j by omega,pow_succ]
 ring
lemma word_recur(m:ℕ)(z w:R):
 angularWord (m+2) z w=(z+w)*angularWord (m+1) z w-(z*w)*angularWord m z w:=by
 rw [word_succ_left (m+1)]
 have H:=word_succ_left m z w
 linear_combination -w*H

def gegenOne:ℕ→R→R
 | 0,_=>1
 | 1,t=>2*t
 | n+2,t=>(2*t)*gegenOne (n+1) t-gegenOne n t

/-- Complex conjugate roots of the same physical angular point
provide a finite genuine polynomial, including the coincident-pole
limit. No division by sin θ in the definition. -/
theorem true_word {z w t:R}(hs:z+w=2*t)(hp:z*w=1)(l:ℕ):
 angularWord l z w=gegenOne l t:=by
 induction l using Nat.twoStepInduction with
 | zero=>rw [word_zero];rfl
 | one=>rw [word_succ_left 0,word_zero,mul_one,pow_one,hs];rfl
 | more n ih₀ ih₁=>rw [word_recur,hs,hp,one_mul,ih₀,ih₁];rfl

theorem gegenOne_diagonal(l:ℕ):gegenOne l (1:ℝ)=l+1:=by
 rw [←true_word (z:=1) (w:=1) (by norm_num) (by norm_num) l]
 simp [angularWord]

lemma gegenOne_cont(l:ℕ):Continuous (gegenOne l : ℝ→ℝ):=by
 induction l using Nat.twoStepInduction with
 | zero=>exact continuous_const
 | one=>exact continuous_const.mul continuous_id
 | more n h₀ h₁=>exact (continuous_const.mul continuous_id |>.mul h₁).sub h₀

theorem sine_identity(l:ℕ)(θ:ℝ):
 gegenOne l (cos θ)*sin θ=sin ((l+1:ℝ)*θ):=by
 induction l using Nat.twoStepInduction with
 | zero=>simp [gegenOne]
 | one=>simp [gegenOne];rw [show (1:ℝ)+1=2 by norm_num,sin_two_mul];ring
 | more n ih₀ ih₁=>
   change (2*cos θ*gegenOne (n+1) (cos θ)-gegenOne n (cos θ))*sin θ=_
   rw [sub_mul,mul_assoc,ih₀,ih₁]
   push_cast
   have A:((n:ℝ)+2+1)*θ=((n:ℝ)+1+1)*θ+θ:=by ring
   have B:((n:ℝ)+1)*θ=((n:ℝ)+1+1)*θ-θ:=by ring
   rw [A,B,sin_add,sin_sub]
   ring

/-- The scalar polynomial is the same under complexification. -/
theorem gegenOne_cast(l:ℕ)(t:ℝ):gegenOne l (t:ℂ)=(gegenOne l t:ℝ):=by
 induction l using Nat.twoStepInduction with
 | zero=>simp [gegenOne]
 | one=>simp [gegenOne]
 | more n h₀ h₁=>simp [gegenOne,h₀,h₁]

#print axioms true_word
#print axioms gegenOne_diagonal
#print axioms sine_identity
end AdS5CFT4.Protected.GlobalCylinder
