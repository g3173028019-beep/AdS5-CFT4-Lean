import AdS5CFT4.Perturbative.TwistTwoOPELegendreMoment
import AdS5CFT4.Protected.TwistTwoFiniteOPE
/-! Exact physical charged-2222 leading-twist collinear Gauss
coefficient times the independently measured tree OPE square.
The factorial weight is IDENTIFIED with the real Legendre moment,
not imposed as a different effective block. -/
noncomputable section
namespace AdS5CFT4.Perturbative.TwistTwoOPE
open Finset AdS5CFT4.Protected.HighSpin.FiniteOPE
open AdS5CFT4.SUSY.PositiveBlock (step)

theorem integer_gauss(j n:ℕ):
    block ((j:ℝ)+1) n=
      ((j+n).factorial:ℝ)^2*((2*j+1).factorial:ℝ)/
        ((j.factorial:ℝ)^2*(n.factorial:ℝ)*((2*j+n+1).factorial:ℝ)):=by
  induction n with
  | zero=>
    simp [AdS5CFT4.SUSY.PositiveBlock.coeff]
    have A:(j.factorial:ℝ)≠0:=by positivity
    have B:((2*j+1).factorial:ℝ)≠0:=by positivity
    field_simp [A,B]
  | succ n ih=>
    change step ((j:ℝ)+1) n*block ((j:ℝ)+1) n= _
    rw [ih]
    rw [show j+(n+1)=j+n+1 by omega,show 2*j+(n+1)+1=(2*j+n+1)+1 by omega]
    simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,step]
    have A:(j.factorial:ℝ)≠0:=by positivity
    have B:(n.factorial:ℝ)≠0:=by positivity
    have C:((2*j+n+1).factorial:ℝ)≠0:=by positivity
    have D:((2*j).factorial:ℝ)≠0:=by positivity
    have E:((n:ℝ)+1)≠0:=by positivity
    have F:2*((j:ℝ)+1)+n≠0:=by positivity
    have G:(2*(j:ℝ)+n+1+1)≠0:=by positivity
    push_cast
    field_simp [A,B,C,D,E,F,G]
    ring

theorem actual_tree_weight (m j : ℕ) (h : j ≤ m) :
    treeA j*block ((j:ℝ)+1) (m-j)=2*legWeight m j:=by
  rw [integer_gauss,show j+(m-j)=m by omega,show 2*j+(m-j)+1=m+j+1 by omega]
  unfold treeA legWeight
  rw [Nat.factorial_succ]
  push_cast
  have H:((2*j).choose j:ℝ)*(j.factorial:ℝ)^2=((2*j).factorial:ℝ):=by
    simpa [pow_two,Nat.sub_self,show 2*j-j=j by omega,mul_assoc] using
      (show ((2*j).choose j:ℝ)*(j.factorial:ℝ)*((2*j-j).factorial:ℝ)=((2*j).factorial:ℝ) by
        exact_mod_cast (Nat.choose_mul_factorial_mul_factorial (show j≤2*j by omega)))
  have A:0<((2*j).choose j:ℝ):=by exact_mod_cast Nat.choose_pos (show j≤2*j by omega)
  have B:(j.factorial:ℝ)≠0:=by positivity
  have C:((m-j).factorial:ℝ)≠0:=by positivity
  have D:((m+j+1).factorial:ℝ)≠0:=by positivity
  field_simp [A.ne',B,C,D]
  linear_combination -H

theorem even_index_sum (m : ℕ) (f : ℕ → ℝ) :
    (∑ r∈range (m+1),if 2 * r ≤ m then f (2*r) else 0)=
      ∑ j∈range (m+1),if Even j then f j else 0:=by
  rw [←sum_filter,←sum_filter]
  apply Finset.sum_bij (fun r _=>2*r)
  · intro r hr
    simp only [mem_filter,mem_range] at hr ⊢
    exact ⟨by omega,⟨r,by omega⟩⟩
  · intro a _ b _ H
    omega
  · intro j hj
    simp only [mem_filter,mem_range] at hj
    obtain ⟨r,R⟩:=hj.2
    refine ⟨r,?_,by omega⟩
    simp only [mem_filter,mem_range]
    omega
  · simp

end AdS5CFT4.Perturbative.TwistTwoOPE
#print axioms AdS5CFT4.Perturbative.TwistTwoOPE.actual_tree_weight
#print axioms AdS5CFT4.Perturbative.TwistTwoOPE.even_index_sum
