import AdS5CFT4.Moduli.D3QuadricCurvature
import Mathlib.Analysis.Matrix.Normed
/-! # Reconstructed signed-quadric bosonic string reflection current.
All indices are actual ambient components. This works for both signs of the
D3 product, not a compact-only analogue. -/
noncomputable section
namespace AdS5CFT4.Perturbative.StringLax
open Matrix AdS5CFT4.Moduli.IIB
open scoped BigOperators Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
abbrev RM (n:ℕ):=Matrix (Fin n) (Fin n) ℝ
abbrev CM (n:ℕ):=Matrix (Fin n) (Fin n) ℂ
variable {n:ℕ}
def outer (S x y:V n):RM n:=fun i j=>x i*S j*y j
theorem outer_mul (S x y z w:V n):
    outer S x y*outer S z w=g S y z • outer S x w:=by
  ext i j;simp only [outer,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,g,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro q _;ring
def current (S:V n) (k:ℝ) (x u:V n):RM n:= (2/k) • (outer S x u-outer S u x)
theorem current_entries (S:V n) (k:ℝ) (x u:V n) (i j:Fin n):
    current S k x u i j=2/k*(x i*S j*u j-u i*S j*x j):=rfl
theorem anti (S:V n) (k:ℝ) (x u:V n):current S k x u= -current S k u x:=by
  ext i j;simp [current,outer];ring
theorem curAdd (S:V n) (k:ℝ) (x y z:V n):
    current S k x (y+z)=current S k x y+current S k x z:=by
  ext i j;simp [current,outer];ring
theorem curSub (S:V n) (k:ℝ) (x y z:V n):
    current S k x (y-z)=current S k x y-current S k x z:=by
  ext i j;simp [current,outer];ring
theorem radial (S:V n) (k c:ℝ) (x:V n):current S k x (c • x)=0:=by
  ext i j;simp [current,outer] <;>ring <;>simp
def mirror (S:V n) (k:ℝ) (x:V n):RM n:=1-(2/k) • outer S x x
theorem involutive (S:V n) {k:ℝ} (K:k≠0) {x:V n} (X:g S x x=k):
    mirror S k x*mirror S k x=1:=by
  unfold mirror
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,smul_mul_assoc,mul_smul_comm,smul_smul,outer_mul,X]
  rw [smul_sub,smul_smul,show 2/k*(2/k*k)=2*(2/k) by field_simp <;>ring]
  module
def differential (S:V n) (k:ℝ) (x u y v:V n):RM n:=current S k y u+current S k x v
theorem current_diff (S:V n) (k:ℝ) {x u:ℝ→V n} {y v:V n} {t:ℝ}
    (X:HasDerivAt x y t) (U:HasDerivAt u v t):
    HasDerivAt (fun q=>current S k (x q) (u q)) (differential S k (x t) (u t) y v) t:=by
  apply hasDerivAt_pi.mpr;intro i;apply hasDerivAt_pi.mpr;intro j
  have a:=(hasDerivAt_pi.mp X i).mul_const (S j)
  have b:=(hasDerivAt_pi.mp U i).mul_const (S j)
  convert ((a.mul (hasDerivAt_pi.mp U j)).sub (b.mul (hasDerivAt_pi.mp X j))).const_mul (2/k) using 1
  · ext q;rfl
  · simp [differential,current,outer];ring
def br (A B:RM n):RM n:=A*B-B*A
theorem current_bracket (S:V n) {k:ℝ} (K:k≠0) (x u v:V n)
    (X:g S x x=k) (U:g S x u=0) (V:g S x v=0):
    br (current S k x u) (current S k x v)=(-2:ℝ) • current S k u v:=by
  have uX:g S u x=0:=(g_symm S _ _).trans U
  have vX:g S v x=0:=(g_symm S _ _).trans V
  unfold br current
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,Matrix.sub_mul,Matrix.mul_sub,outer_mul,
    U,V,uX,vX,X,zero_smul,sub_zero,zero_sub,smul_sub,smul_neg,g_symm S u v]
  have R:2/k*(2/k*k)=4/k:=by field_simp;ring
  rw [R];module
end AdS5CFT4.Perturbative.StringLax
#print axioms AdS5CFT4.Perturbative.StringLax.current_bracket
