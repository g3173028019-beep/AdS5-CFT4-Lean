import Mathlib.Analysis.Fourier.ZMod
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
/-! # Actual finite-rank clock/shift monomial matrices
Common mathematical input: the genuine additive character of Z/n
from Mathlib (also used in the previous BF topological sector). Here
it acts as a literal colour matrix, not as a BF state. We prove
actual matrix multiplication, conjugate transpose and norm/trace
rather than installing a formal Weyl algebra relation.
-/
open Matrix Finset ZMod AddChar Complex
open scoped ComplexConjugate
noncomputable section
namespace AdS5CFT4.Localization.BetaMonomial
variable {n:ℕ} [NeZero n]
abbrev Colour(n:ℕ):=Matrix (ZMod n) (ZMod n) ℂ
def mon(a:ZMod n)(f:ZMod n→ℂ):Colour n:=fun i j ↦if i=j+a then f j else 0
def χ(j:ZMod n):ℂ:=stdAddChar j

theorem product(a b:ZMod n)(f g:ZMod n→ℂ):
    mon a f*mon b g=mon (a+b) (fun j ↦f (j+b)*g j):=by
  ext i j
  rw [Matrix.mul_apply]
  unfold mon
  simp only [mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]
  rw [show j+b+a=j+(a+b) by ring,ite_mul,zero_mul]

theorem adjoint(a:ZMod n)(f:ZMod n→ℂ):
    (mon a f)ᴴ=mon (-a) (fun j ↦star (f (j-a))):=by
  ext i j
  simp only [Matrix.conjTranspose_apply,mon,star_ite,star_zero]
  by_cases H:j=i+a
  · have E:i=j+ -a:=by rw [H];ring
    have F:j-a=i:=by rw [H];ring
    rw [if_pos H,if_pos E,F]
  · have E:i≠j+ -a:=by intro K;apply H;rw [K];ring
    simp only [if_neg H,if_neg E]

theorem mon_zero_one:mon (0:ZMod n) (fun _ ↦1)=1:=by
  ext i j;simp [mon,Matrix.one_apply]

theorem scalar(a:ZMod n)(f:ZMod n→ℂ)(w:ℂ):w •mon a f=mon a (fun j ↦w*f j):=by
  ext i j
  simp [Matrix.smul_apply,mon,mul_ite]

theorem chi_add(a b:ZMod n):χ (a+b)=χ a*χ b:=stdAddChar.map_add_eq_mul a b
@[simp] theorem chi_zero:χ (0:ZMod n)=1:=stdAddChar.map_zero_eq_one
theorem chi_unit(a:ZMod n):χ a*star (χ a)=1:=by
  unfold χ
  rw [stdAddChar_apply]
  change (↑(toCircle a):ℂ)*conj (↑(toCircle a):ℂ)=1
  rw [Complex.mul_conj',show ‖(↑(toCircle a):ℂ)‖=1 by simp]
  norm_num

theorem chi_neg(a:ZMod n):χ (-a)*χ a=1:=by
  rw [←chi_add,neg_add_cancel,chi_zero]

theorem trace_mono(a:ZMod n)(f:ZMod n→ℂ):
    Matrix.trace (mon a f)=if a=0 then ∑j,f j else 0:=by
  unfold Matrix.trace Matrix.diag mon
  by_cases H:a=0
  · subst a;simp
  · have E(j:ZMod n):j≠j+a:=by intro K;apply H;apply add_left_cancel (a:=j);simpa using K.symm
    simp [H,E]

theorem unitary {a:ZMod n}{f:ZMod n→ℂ}(U:∀j,f j*star (f j)=1):
    mon a f*(mon a f)ᴴ=1 ∧ (mon a f)ᴴ*mon a f=1:=by
  rw [adjoint,product,product,add_neg_cancel,neg_add_cancel]
  constructor
  · have E:(fun j:ZMod n ↦f (j+-a)*star (f (j-a)))=fun _ ↦1:=by
      funext j;rw [←sub_eq_add_neg,U]
    rw [E,mon_zero_one]
  · have E:(fun j:ZMod n ↦star (f (j+a-a))*f j)=fun _ ↦1:=by
      funext j;rw [add_sub_cancel_right,mul_comm,U]
    rw [E,mon_zero_one]

#print axioms product
#print axioms adjoint
#print axioms unitary
end AdS5CFT4.Localization.BetaMonomial
