import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
/-! Recovery of the two reciprocal transverse warp shear.
On an eight-dimensional base x, the ten-dimensional metric is
g_B + e^(2 f₀) dy₀² + e^(2 f₁) dy₁². All fields are independent of y.
The Christoffel slots below are the actual diagonal-fibre Christoffels
obtained by metric differentiation, with G=g_B inverse and B_a=G df_a.
The base signature is unrestricted. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.Shear
open Finset
abbrev I:=Fin 8
abbrev F:=Fin 2
abbrev Ix:=I⊕F
structure Jets where
 base : I→I→I→ℝ
 ginv : I→I→ℝ
 f : F→ℝ
 df : F→I→ℝ
 dgrad : F→I→ℝ -- actual ∂ᵢ B_a^i
def Jets.g (J:Jets)(a:F):ℝ:=Real.exp (2*J.f a)
def Jets.B (J:Jets)(a:F)(i:I):ℝ:=∑j,J.ginv i j*J.df a j
def christoffel (J:Jets):Ix→Ix→Ix→ℝ
 | .inl i,.inl j,.inl k => J.base i j k
 | .inl i,.inr a,.inr b => if a=b then -J.g a*J.B a i else 0
 | .inr a,.inl i,.inr b => if a=b then J.df a i else 0
 | .inr a,.inr b,.inl i => if a=b then J.df a i else 0
 | _,_,_ => 0
/-- ∂ᵢΓᶦₐₐ from the product rule on the actual inverse gradient and
exp(2fₐ), while any fibre derivative is zero. -/
def dGamma (J:Jets)(i:Ix)(a:F):ℝ:=match i with
 | .inl i => -J.g a*(2*J.df a i*J.B a i+J.dgrad a i)
 | .inr _ => 0
lemma actual_deriv {f b:ℝ→ℝ}{x df db:ℝ}
 (hf:HasDerivAt f df x)(hb:HasDerivAt b db x):
 HasDerivAt (fun t=> -(Real.exp (2*f t))*b t)
 (-(Real.exp (2*f x))*(2*df*b x+db)) x:=by
 apply (((hf.const_mul 2).exp.neg).mul hb).congr_deriv;simp only [Pi.neg_apply];ring
def fiberR (J:Jets)(a:F):ℝ:=∑i:Ix,(dGamma J i a+
 ∑j:Ix,(christoffel J i i j*christoffel J j (.inr a) (.inr a)-
   christoffel J i (.inr a) j*christoffel J j (.inr a) i))
lemma contraction (J:Jets)(i:I)(a:F):
 (∑j:Ix,(christoffel J (.inl i) (.inl i) j*christoffel J j (.inr a) (.inr a)-
   christoffel J (.inl i) (.inr a) j*christoffel J j (.inr a) (.inl i)))=
 ∑j:I,J.base i i j*(-J.g a*J.B a j)+J.g a*J.B a i*J.df a i:=by
 rw [Fintype.sum_sum_type]
 simp only [christoffel,ite_self,zero_mul,mul_zero,sub_zero]
 -- all off-diagonal fibre slots vanish by Kronecker delta.
 fin_cases a <;> simp [Fin.sum_univ_two] <;>ring
lemma fibre_contraction(J:Jets)(b a:F):
 (∑j:Ix,(christoffel J (.inr b) (.inr b) j*christoffel J j (.inr a) (.inr a)-
   christoffel J (.inr b) (.inr a) j*christoffel J j (.inr a) (.inr b)))=
 ∑j:I,(J.df b j*(-J.g a*J.B a j)+(if b=a then J.df a j*J.g a*J.B a j else 0)):=by
 rw [Fintype.sum_sum_type]
 by_cases h:b=a
 · subst b;simp [christoffel];symm;apply sum_eq_zero;intro i _;ring
 · simp [christoffel,h,Ne.symm h]
theorem fiber_exact(J:Jets)(a:F):
 fiberR J a= -J.g a*(∑i:I,(J.dgrad a i+ (∑j:I,J.base j j i)*J.B a i+
   (∑b:F,J.df b i)*J.B a i)):=by
 have base: (∑i:I,∑j:I,J.base i i j*(-J.g a*J.B a j))=
   ∑i:I,(∑j:I,J.base j j i)*(-J.g a*J.B a i):=by
  rw [Finset.sum_comm]
  simp only [←sum_mul]
 have fibers: (∑b:F,∑j:I,(J.df b j*(-J.g a*J.B a j)+(if b=a then J.df a j*J.g a*J.B a j else 0)))=
   ∑i:I,((∑b:F,J.df b i)*(-J.g a*J.B a i)+J.df a i*J.g a*J.B a i):=by
  rw [Finset.sum_comm]
  apply sum_congr rfl;intro i _
  rw [sum_add_distrib,←sum_mul]
  simp
 unfold fiberR;rw [Fintype.sum_sum_type]
 simp only [contraction,fibre_contraction,dGamma,zero_add]
 rw [sum_add_distrib,sum_add_distrib,base,fibers,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib,mul_sum]
 apply sum_congr rfl;intro i _
 ring
end AdS5CFT4.Protected.KK.Shear
#print axioms AdS5CFT4.Protected.KK.Shear.fiber_exact
