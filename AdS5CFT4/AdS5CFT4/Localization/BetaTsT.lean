import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
/-! # Actual real marginal beta-deformation TsT angular tensors
For Lunin--Maldacena (hep-th/0502086 §3.2), use the physical
NS open--closed TsT rule E'=(I+EΓ)⁻¹ E on the genuine round S⁵
angular metric E=diag(a,b,c), a=R²μ₁² etc. Γ is the antisymmetric
bivector of the cyclic two-torus action; sign is chosen so B₁₂
is positive at positive γ. Derive all metric and B entries from
a literal 3×3 inverse, not as assigned tensor components.
The Buscher/TsT rule, its RR completion and the exact marginal
holographic identification are independent physical inputs.
-/
open Matrix Real Finset
noncomputable section
namespace AdS5CFT4.Localization.BetaTsT
abbrev M:=Matrix (Fin 3) (Fin 3) ℝ
def base(a b c:ℝ):M:=!![a,0,0;0,b,0;0,0,c]
def biv(g:ℝ):M:=!![0,-g,g;g,0,-g;-g,g,0]
def den(a b c g:ℝ):ℝ:=1+g^2*(a*b+b*c+c*a)
def A(a b c g:ℝ):M:=1+base a b c*biv g
def closed(a b c g:ℝ):M:=(A a b c g)⁻¹*base a b c
def metric(a b c g:ℝ):M:=(den a b c g)⁻¹ •
  !![a+g^2*a*b*c,g^2*a*b*c,g^2*a*b*c;
    g^2*a*b*c,b+g^2*a*b*c,g^2*a*b*c;
    g^2*a*b*c,g^2*a*b*c,c+g^2*a*b*c]
def twoForm(a b c g:ℝ):M:=(den a b c g)⁻¹ •
  !![0,g*a*b,-g*a*c;-g*a*b,0,g*b*c;g*a*c,-g*b*c,0]

theorem den_pos {a b c:ℝ}(A0:0≤a)(B0:0≤b)(C0:0≤c)(g:ℝ):0<den a b c g:=by unfold den;positivity

theorem actual_A(a b c g:ℝ):A a b c g=!![1,-a*g,a*g;b*g,1,-b*g;-c*g,c*g,1]:=by
  ext i j
  fin_cases i <;>fin_cases j <;>
    simp [A,base,biv,Matrix.mul_apply,Fin.sum_univ_succ] <;>ring

theorem det_A(a b c g:ℝ):(A a b c g).det=den a b c g:=by
  rw [actual_A,Matrix.det_fin_three]
  simp [den];ring

theorem cancel {a b c g:ℝ}(D:den a b c g≠0):
    A a b c g*(metric a b c g+twoForm a b c g)=base a b c:=by
  rw [actual_A]
  ext i j
  fin_cases i <;>fin_cases j <;>
    simp [metric,twoForm,base,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    field_simp [D] <;>unfold den <;>ring

theorem original_closed {a b c:ℝ}(A0:0≤a)(B0:0≤b)(C0:0≤c)(g:ℝ):
    closed a b c g=metric a b c g+twoForm a b c g:=by
  unfold closed
  rw [←cancel (den_pos A0 B0 C0 g).ne',
    Matrix.nonsing_inv_mul_cancel_left _ _ (by rw [det_A];exact isUnit_iff_ne_zero.mpr (den_pos A0 B0 C0 g).ne')]

theorem symmetric(a b c g:ℝ):(metric a b c g)ᵀ=metric a b c g:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [metric]
theorem antisymmetric(a b c g:ℝ):(twoForm a b c g)ᵀ= -twoForm a b c g:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [twoForm]

theorem split {a b c:ℝ}(A0:0≤a)(B0:0≤b)(C0:0≤c)(g:ℝ):
    ((1/2:ℝ) •(closed a b c g+(closed a b c g)ᵀ)=metric a b c g) ∧
    ((1/2:ℝ) •(closed a b c g-(closed a b c g)ᵀ)=twoForm a b c g):=by
  rw [original_closed A0 B0 C0 g,Matrix.transpose_add,symmetric,antisymmetric]
  constructor <;>ext i j <;>simp <;>ring

theorem det_metric {a b c g:ℝ}(D:den a b c g≠0):
    (metric a b c g).det=a*b*c/(den a b c g)^2:=by
  rw [metric,Matrix.det_fin_three]
  simp 
  field_simp [D]
  unfold den
  ring

theorem quadratic(a b c g:ℝ)(v:Fin 3→ℝ):
    ∑i,∑j,v i*metric a b c g i j*v j=
      (a*v 0^2+b*v 1^2+c*v 2^2+g^2*a*b*c*(v 0+v 1+v 2)^2)/(den a b c g):=by
  simp [Fin.sum_univ_succ,metric]
  ring

theorem semidefinite {a b c:ℝ}(A0:0≤a)(B0:0≤b)(C0:0≤c)(g:ℝ)(v:Fin 3→ℝ):
    0≤∑i,∑j,v i*metric a b c g i j*v j:=by
  rw [quadratic]
  exact div_nonneg (by positivity) (den_pos A0 B0 C0 g).le

theorem positive {a b c:ℝ}(A0:0<a)(B0:0<b)(C0:0<c)(g:ℝ)(v:Fin 3→ℝ)(V:v≠0):
    0<∑i,∑j,v i*metric a b c g i j*v j:=by
  rw [quadratic]
  apply div_pos _ (den_pos A0.le B0.le C0.le g)
  have N:∃i,v i≠0:=by
    by_contra! K;apply V;funext i;exact K i
  obtain ⟨i,I⟩:=N
  have Z:0≤g^2*a*b*c*(v 0+v 1+v 2)^2:=by positivity
  fin_cases i
  · have H:0<a*v 0^2:=mul_pos A0 (sq_pos_of_ne_zero I)
    positivity
  · have H:0<b*v 1^2:=mul_pos B0 (sq_pos_of_ne_zero I)
    positivity
  · have H:0<c*v 2^2:=mul_pos C0 (sq_pos_of_ne_zero I)
    positivity

#print axioms original_closed
#print axioms split
#print axioms det_metric
#print axioms positive
end AdS5CFT4.Localization.BetaTsT
