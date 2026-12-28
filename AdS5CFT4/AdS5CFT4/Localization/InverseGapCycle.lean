import Mathlib
/-! # Actual cyclic cancellation of the distinct-pair inverse-gap cross terms
All singular expressions are used only at a noncollision configuration.
The diagonal inverse is defined to be zero (ordinary real inverse).
The finite cyclic sum proves Σ_i (Σ_j 1/(x_i−x_j))²=Σ_{i,j}1/(x_i−x_j)².
-/
noncomputable section
open Real Finset
namespace AdS5CFT4.Localization.InverseGap

def r{N:ℕ}(x:Fin N→ℝ)(i j:Fin N):ℝ:=(x i-x j)⁻¹
def b{N:ℕ}(x:Fin N→ℝ)(i:Fin N):ℝ:=∑j,r x i j
def h{N:ℕ}(x:Fin N→ℝ)(i:Fin N):ℝ:=∑j,(r x i j)^2
def cross{N:ℕ}(x:Fin N→ℝ)(i j k:Fin N):ℝ:=if j=k then 0 else r x i j*r x i k

@[simp] theorem rdiag{N:ℕ}(x:Fin N→ℝ)(i:Fin N):r x i i=0:=by simp [r]
theorem cyclic{N:ℕ}{x:Fin N→ℝ}(H:Function.Injective x)(i j k:Fin N):
    cross x i j k+cross x j k i+cross x k i j=0:=by
  by_cases A:i=j
  · subst j;simp [cross]
  by_cases B:j=k
  · subst k;simp [cross]
  by_cases C:k=i
  · subst k;simp [cross]
  have P:x i-x j≠0:=sub_ne_zero.mpr (fun E↦A (H E))
  have Q:x j-x k≠0:=sub_ne_zero.mpr (fun E↦B (H E))
  have R:x k-x i≠0:=sub_ne_zero.mpr (fun E↦C (H E))
  have P':x j-x i≠0:=sub_ne_zero.mpr (fun E↦A (H E.symm))
  have Q':x k-x j≠0:=sub_ne_zero.mpr (fun E↦B (H E.symm))
  have R':x i-x k≠0:=sub_ne_zero.mpr (fun E↦C (H E.symm))
  simp only [cross,A,B,C,if_false,r]
  field_simp [P,Q,R,P',Q',R'] <;>ring

theorem cross_zero{N:ℕ}{x:Fin N→ℝ}(H:Function.Injective x):
    (∑i:Fin N,∑j:Fin N,∑k:Fin N,cross x i j k)=0:=by
  let T:=∑i:Fin N,∑j:Fin N,∑k:Fin N,cross x i j k
  have E:(∑i:Fin N,∑j:Fin N,∑k:Fin N,cross x j k i)=T:=by
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    exact sum_comm
  have F:(∑i:Fin N,∑j:Fin N,∑k:Fin N,cross x k i j)=T:=by
    have L(i:Fin N):(∑j:Fin N,∑k:Fin N,cross x k i j)=∑k:Fin N,∑j:Fin N,cross x k i j:=sum_comm
    simp_rw [L]
    exact sum_comm
  have G:(∑i:Fin N,∑j:Fin N,∑k:Fin N,(cross x i j k+cross x j k i+cross x k i j))=0:=by
    simp_rw [cyclic H,sum_const_zero]
  simp only [sum_add_distrib,E,F] at G
  change T+T+T=0 at G
  linarith

theorem square_split{N:ℕ}(x:Fin N→ℝ)(i:Fin N):
    (b x i)^2=h x i+∑j:Fin N,∑k:Fin N,cross x i j k:=by
  unfold b h
  rw [pow_two,sum_mul]
  simp_rw [mul_sum]
  have E(j:Fin N):(∑k:Fin N,r x i j*r x i k)=
      (r x i j)^2+∑k:Fin N,cross x i j k:=by
    have F(k:Fin N):r x i j*r x i k=(if j=k then (r x i j)^2 else 0)+cross x i j k:=by
      by_cases K:j=k
      · subst k;simp [cross,pow_two]
      · simp [cross,K]
    simp_rw [F,sum_add_distrib]
    simp
  simp_rw [E,sum_add_distrib]

theorem triple_cancellation{N:ℕ}{x:Fin N→ℝ}(H:Function.Injective x):
    (∑i:Fin N,(b x i)^2)=∑i:Fin N,h x i:=by
  simp_rw [square_split,sum_add_distrib,cross_zero H,add_zero]
#print axioms triple_cancellation
end AdS5CFT4.Localization.InverseGap
