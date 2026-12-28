import AdS5CFT4.Protected.UpliftScalarGradient
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
/-! # Real nonlinear radial singlet and the SO(5) stationary point
The SO(5)-invariant 1+5 splitting is an actual symmetric matrix,
not a putative scalar potential fitted to mass data. All 20' scalar
gradients are tested, not just the singlet derivative. Units g=1. -/
noncomputable section
namespace AdS5CFT4.Protected.Uplift
open Matrix BigOperators
def squash (a b:ℝ):Mat:=diagonal ![a,b,b,b,b,b]
theorem squash_det (a b:ℝ):(squash a b).det=a*b^5:=by
  rw [squash,det_diagonal]; simp only [Fin.prod_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.prod_univ_zero,Fin.prod_univ_one]; ring
theorem squash_trace (a b:ℝ):(squash a b).trace=a+5*b:=by
  simp [squash,trace_diagonal,Fin.sum_univ_succ];ring
lemma squash_mul (a b c d:ℝ):squash a b*squash c d=squash (a*c) (b*d):=by
  unfold squash;rw [diagonal_mul_diagonal];congr 1;ext i;fin_cases i <;> rfl
lemma squash_lin (a b c d z y:ℝ):z • squash a b-y • squash c d=squash (z*a-y*c) (z*b-y*d):=by
  ext i j;by_cases e:i=j
  · subst j;fin_cases i <;> simp [squash]
  · simp [squash,Matrix.diagonal_apply_ne _ e,e]
lemma squash_one:squash 1 1=1:=by
  change diagonal _=1;rw [←Matrix.diagonal_one];congr 1;ext i;fin_cases i <;> rfl
theorem squash_potential (a b:ℝ):potential (squash a b)=(a^2-10*a*b-15*b^2)/2:=by
  rw [potential,squash_mul,squash_trace,squash_trace];ring
lemma squash_tensor (a b:ℝ):shapeTensor (squash a b)=squash (a^2-5*a*b) (-a*b-3*b^2):=by
  rw [shapeTensor,squash_mul,squash_trace,squash_lin];congr 1 <;> ring
lemma squash_project (a b:ℝ):freeTrace (squash a b)=squash (5*(a-b)/6) ((b-a)/6):=by
  rw [freeTrace,squash_trace,←squash_one]
  conv_lhs => lhs;rw [←one_smul ℝ (squash a b)]
  rw [squash_lin];congr 1 <;> ring
theorem full_squash_equation (a b:ℝ):freeTrace (shapeTensor (squash a b))=
    squash (5*(a-b)*(a-3*b)/6) (-(a-b)*(a-3*b)/6):=by
  rw [squash_tensor,squash_project];congr 1 <;> ring
theorem stationary_iff (a b:ℝ):freeTrace (shapeTensor (squash a b))=0 ↔ a=b ∨ a=3*b:=by
  rw [full_squash_equation];constructor
  · intro e
    have h:=congrArg (fun m:Mat=>m 0 0) e
    simp [squash] at h
    simpa only [sub_eq_zero] using h
  · rintro (h|h) <;> rw [h] <;> simp [squash]
def singlet (x:ℝ):Mat:=squash (Real.exp (5*x)) (Real.exp (-x))
lemma singlet_positive (x:ℝ):(singlet x).PosDef:=by
  apply Matrix.PosDef.diagonal;intro i;fin_cases i <;> apply Real.exp_pos
theorem singlet_volume (x:ℝ):(singlet x).det=1:=by
  unfold singlet;rw [squash_det,←Real.exp_natCast_mul,←Real.exp_add];ring_nf;simp
def slope (a b:ℝ):ℝ:=5*(a-b)*(a-3*b)
theorem singlet_derivative (x:ℝ):HasDerivAt (fun s=>potential (singlet s))
    (slope (Real.exp (5*x)) (Real.exp (-x))) x:=by
  simp_rw [singlet,squash_potential]
  have A:=((hasDerivAt_id x).const_mul 5).exp
  have B:=((hasDerivAt_id x).neg).exp
  convert ((((A.pow 2).sub (((A.const_mul 10).mul B))).sub ((B.pow 2).const_mul 15)).div_const 2) using 1 <;>
    first | rfl | dsimp [slope];ring
theorem singlet_hessian (x:ℝ):HasDerivAt (deriv (fun s=>potential (singlet s)))
    (10*(5*Real.exp (5*x)^2-8*Real.exp (5*x)*Real.exp (-x)-3*Real.exp (-x)^2)) x:=by
  have actual:deriv (fun s=>potential (singlet s))=fun t=>slope (Real.exp (5*t)) (Real.exp (-t)):=
    funext (fun t=>(singlet_derivative t).deriv)
  rw [actual];unfold slope
  have A:=((hasDerivAt_id x).const_mul 5).exp;have B:=((hasDerivAt_id x).neg).exp
  convert (((A.sub B).const_mul 5).mul (A.sub (B.const_mul 3))) using 1 <;>
    first | rfl | dsimp;ring
end AdS5CFT4.Protected.Uplift
#print axioms AdS5CFT4.Protected.Uplift.stationary_iff
#print axioms AdS5CFT4.Protected.Uplift.singlet_hessian
