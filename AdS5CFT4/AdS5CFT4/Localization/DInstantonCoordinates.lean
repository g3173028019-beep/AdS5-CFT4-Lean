import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
/-! # The six transverse and four longitudinal coordinates of the D(−1) chart
The conformal factor and full source distance are different quadratic
forms; retain their exact directional first and second variations. -/
open Finset
open scoped BigOperators
noncomputable section
namespace AdS5CFT4.Localization.DInstantonCoordinates
abbrev I:=Fin 4 ⊕ Fin 6
abbrev X:=I→ℝ
def w : I→ℝ:=Sum.elim (fun _ ↦0) (fun _ ↦1)
def line (x:X) (i:I) (t:ℝ):X:=fun j ↦x j+if j=i then t else 0
def form (c x:X):=∑j,c j*(x j)^2
def s (x:X):=form w x
def q (a x:X):=form (fun _ ↦1) (fun j ↦x j-a j)
def ds (x:X) (i:I):=2*w i*x i
def dq (a x:X) (i:I):=2*(x i-a i)
@[simp] theorem line0 (x:X) (i:I) : line x i 0=x := by ext j;simp [line]
theorem form_shift (c x:X) (i:I) (t:ℝ) :
    form c (line x i t)=form c x+c i*(2*x i*t+t^2) := by
  have H (j:I) : c j*(line x i t j)^2=c j*(x j)^2+if j=i then c i*(2*x i*t+t^2) else 0 := by
    by_cases e:j=i <;>simp [line,e] <;>ring
  simp [form,H,Finset.sum_add_distrib]
theorem s_shift (x:X) (i:I) (t:ℝ) : s (line x i t)=s x+ds x i*t+w i*t^2 := by
  rw [s,form_shift];unfold s ds;ring
theorem q_shift (a x:X) (i:I) (t:ℝ) : q a (line x i t)=q a x+dq a x i*t+t^2 := by
  have E (j:I) : line x i t j-a j=line (fun k ↦x k-a k) i t j := by simp only [line];ring
  simp only [q,E,form_shift,one_mul,dq];ring
theorem ds_shift (x:X) (i:I) (t:ℝ) : ds (line x i t) i=ds x i+2*w i*t := by
  simp [ds,line];ring
theorem dq_shift (a x:X) (i:I) (t:ℝ) : dq a (line x i t) i=dq a x i+2*t := by
  simp [dq,line];ring
private theorem poly_D (u v z:ℝ):HasDerivAt (fun t:ℝ ↦u+v*t+z*t^2) v 0 := by
  convert (((hasDerivAt_id' (0:ℝ)).const_mul v).const_add u).add (((hasDerivAt_id' (0:ℝ)).pow 2).const_mul z) using 1 <;>simp
theorem s_D (x:X) (i:I):HasDerivAt (fun t ↦s (line x i t)) (ds x i) 0 := by simp_rw [s_shift];apply poly_D
theorem q_D (a x:X) (i:I):HasDerivAt (fun t ↦q a (line x i t)) (dq a x i) 0 := by
  simp_rw [q_shift];simpa using poly_D (q a x) (dq a x i) 1
theorem ds_D (x:X) (i:I):HasDerivAt (fun t ↦ds (line x i t) i) (2*w i) 0 := by
  simp_rw [ds_shift];simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (2*w i)).const_add (ds x i))
theorem dq_D (a x:X) (i:I):HasDerivAt (fun t ↦dq a (line x i t) i) 2 0 := by
  simp_rw [dq_shift];simpa using (((hasDerivAt_id' (0:ℝ)).const_mul 2).const_add (dq a x i))
theorem weight : ∑i,w i=6 := by simp [Fintype.sum_sum_type,w]
theorem count : Fintype.card I=10 := by decide
theorem transverse (x:X) : (∑i,(ds x i)^2)=4*s x := by
  simp only [s,form,ds,Fintype.sum_sum_type,w,Sum.elim_inl,Sum.elim_inr,mul_zero,zero_mul,mul_one,one_mul,zero_pow,
    Finset.sum_const_zero,zero_add,mul_pow];norm_num [Finset.mul_sum]
theorem distance (a x:X) : (∑i,(dq a x i)^2)=4*q a x := by simp only [q,form,dq,mul_pow,one_mul,←Finset.mul_sum];norm_num
#print axioms transverse
end AdS5CFT4.Localization.DInstantonCoordinates

