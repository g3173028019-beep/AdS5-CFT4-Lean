import AdS5CFT4.Localization.GapBorelKernel
import AdS5CFT4.Localization.DGWRankLattice
/-! # Analytic bounds of the directly constructed all-rank Borel kernel
Every rational monomial in the measured IBP recursion is controlled
by t^n/(1+t)^{m+1} on its actual positive real contour. The physical
finite-rank kernel therefore has the same small/large-t envelope
class as the independently proposed Jacobi formula, without assuming
either exact rational expression agrees with the other.
-/
noncomputable section
open Real MeasureTheory Set Finset
namespace AdS5CFT4.Localization.GapBorel

def shell(n m:ℕ)(t:ℝ):ℝ:=t^n/(1+t)^(m+1)
def boundC:ℕ→ℕ→ℕ→ℝ
| 0,_,_=>1
| h+1,n,m=>((h:ℝ)+n+1/2)*boundC h n m+(m+1:ℝ)*boundC h (n+1) (m+1)

theorem C_nonneg(h n m:ℕ):0 ≤ boundC h n m:=by
  induction h generalizing n m with
  | zero=>simp [boundC]
  | succ h ih=>
    rw [boundC]
    have A:=ih n m
    have B:=ih (n+1) (m+1)
    positivity

theorem shell_nonneg(n m:ℕ){t:ℝ}(T:0 ≤ t):0 ≤ shell n m t:=by unfold shell;positivity

theorem shell_step(n m:ℕ){t:ℝ}(T:0 ≤ t):
    shell (n+1) (m+1) t ≤ shell n m t:=by
  have E:shell (n+1) (m+1) t=shell n m t*(t/(1+t)):=by
    unfold shell
    simp only [pow_succ]
    field_simp [show 1+t≠0 by positivity] <;>ring
  rw [E]
  apply mul_le_of_le_one_right (shell_nonneg n m T)
  apply (div_le_one (by positivity)).2
  linarith

theorem shell_drop(n m:ℕ){t:ℝ}(T:0 ≤ t):shell n (m+1) t ≤ shell n m t:=by
  have E:shell n (m+1) t=shell n m t*(1/(1+t)):=by
    unfold shell
    simp only [pow_succ]
    field_simp [show 1+t≠0 by positivity] <;>ring
  rw [E]
  apply mul_le_of_le_one_right (shell_nonneg n m T)
  apply (div_le_one (by positivity)).2
  linarith

theorem triangle(a b:ℝ):|a-b| ≤ |a|+|b|:=by simpa using abs_sub_le a 0 b

theorem K_abs(h n m:ℕ){t:ℝ}(T:0 ≤ t):
    |K h n m t| ≤ boundC h n m*shell n m t:=by
  induction h generalizing n m with
  | zero=>rw [K,boundC,one_mul,←show shell n m t=t^n/(1+t)^(m+1) by rfl,
      abs_of_nonneg (shell_nonneg n m T)]
  | succ h ih=>
    let a:ℝ:=(h:ℝ)+n+1/2
    let b:ℝ:=m+1
    have A:0 ≤ a:=by unfold a;positivity
    have B:0 ≤ b:=by unfold b;positivity
    rw [K,boundC]
    change |a*K h n m t-b*K h (n+1) (m+1) t| ≤ 
      (a*boundC h n m+b*boundC h (n+1) (m+1))*shell n m t
    calc
      _ ≤ |a*K h n m t|+|b*K h (n+1) (m+1) t|:=triangle _ _
      _=a*|K h n m t|+b*|K h (n+1) (m+1) t|:=by rw [abs_mul,abs_mul,abs_of_nonneg A,abs_of_nonneg B]
      _ ≤ a*(boundC h n m*shell n m t)+b*(boundC h (n+1) (m+1)*shell (n+1) (m+1) t):=
        add_le_add (mul_le_mul_of_nonneg_left (ih n m) A) (mul_le_mul_of_nonneg_left (ih (n+1) (m+1)) B)
      _ ≤ a*(boundC h n m*shell n m t)+b*(boundC h (n+1) (m+1)*shell n m t):=by
        have L:shell (n+1) (m+1) t ≤ shell n m t:=shell_step n m T
        have L':boundC h (n+1) (m+1)*shell (n+1) (m+1) t ≤ boundC h (n+1) (m+1)*shell n m t:=
          mul_le_mul_of_nonneg_left L (C_nonneg h (n+1) (m+1))
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left L' B)
      _=_:=by ring

theorem D_abs(h:ℕ){t:ℝ}(T:0 ≤ t):
    |D h t| ≤ (boundC h 1 3+boundC h 2 3)*shell 1 2 t:=by
  unfold D
  calc
    _ ≤ |K h 1 3 t|+|K h 2 3 t|:=triangle _ _
    _ ≤ boundC h 1 3*shell 1 3 t+boundC h 2 3*shell 2 3 t:=add_le_add (K_abs h 1 3 T) (K_abs h 2 3 T)
    _ ≤ boundC h 1 3*shell 1 2 t+boundC h 2 3*shell 1 2 t:=
      add_le_add (mul_le_mul_of_nonneg_left (shell_drop 1 2 T) (C_nonneg _ _ _))
        (mul_le_mul_of_nonneg_left (shell_step 1 2 T) (C_nonneg _ _ _))
    _=_:=by ring

def kernelMass(n:ℕ):ℝ:=3/2*∑h∈indices n,|c n h| *(boundC h 1 3+boundC h 2 3)

theorem kernelMass_nonneg(n:ℕ):0 ≤ kernelMass n:=by
  unfold kernelMass
  exact mul_nonneg (by norm_num) (sum_nonneg (fun h _↦
    mul_nonneg (abs_nonneg _) (add_nonneg (C_nonneg h 1 3) (C_nonneg h 2 3))))

theorem generated_bound(n:ℕ){t:ℝ}(T:0 ≤ t):
    |generatedB n t| ≤ kernelMass n*t/(1+t)^3:=by
  unfold generatedB kernelMass
  rw [abs_mul,abs_of_nonneg (by norm_num:0 ≤ (3:ℝ)/2)]
  calc
    _ ≤ 3/2*(∑h∈indices n,|c n h*D h t|):=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ 3/2*(∑h∈indices n,|c n h| *((boundC h 1 3+boundC h 2 3)*shell 1 2 t)):=by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro h _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (D_abs h T) (abs_nonneg _)
    _=_:=by
      simp_rw [←mul_assoc,←sum_mul]
      unfold shell
      rw [pow_one]
      ring
#print axioms generated_bound
end AdS5CFT4.Localization.GapBorel
