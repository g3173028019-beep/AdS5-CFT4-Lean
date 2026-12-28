import AdS5CFT4.Moduli.D3CoulombMetricMode
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! A genuine radial differential operator, not a postulated scalar
eigenvalue. On the polynomial momentum-zero sector we check the whole
linearized gravity/five-form system against the two independently
extracted geometric fields. Evaluation agrees with the analytic AdS₅
radial Laplace–Beltrami operator. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multipoles.Mode
open Polynomial
open scoped Polynomial
open AdS5CFT4.Protected.KK
def polyBox : (ℝ[X]) →ₗ[ℝ] (ℝ[X]) where
  toFun p:=X^2*p.derivative.derivative-3*X*p.derivative
  map_add' p q:=by simp [mul_add];ring
  map_smul' c p:=by simp [Polynomial.derivative_smul,mul_smul_comm,smul_sub]

theorem eval_box(p:ℝ[X])(z:ℝ):(polyBox p).eval z=radialBox (fun x↦p.eval x) z :=by
  have dd:deriv (fun x↦p.eval x)=fun x↦p.derivative.eval x :=funext fun x↦(p.hasDerivAt x).deriv
  simp [polyBox,radialBox,dd,(p.derivative.hasDerivAt z).deriv]

theorem box_monomial (n:ℕ)(A:ℝ):
    polyBox (C A*X^(n+2))=light (n+2) • (C A*X^(n+2):ℝ[X]) :=by
  have D (m:ℕ)(a:ℝ) : (C a*X^(m+1):ℝ[X]).derivative=C (a*(m+1:ℝ))*X^m :=by
    rw [Polynomial.derivative_C_mul,derivative_X_pow,Nat.add_sub_cancel, map_mul];push_cast;ring
  change X^2*(((C A*X^(n+2):ℝ[X]).derivative).derivative)-3*X*(C A*X^(n+2):ℝ[X]).derivative=
    light (n+2) • _
  rw [D (n+1) A,D n,Polynomial.smul_eq_C_mul]
  simp only [light,map_mul,map_sub,map_add,map_natCast,map_ofNat,map_one,pow_succ]
  push_cast
  ring

def fieldPoly (k:ℕ)(A:ℝ):ℝ[X]:=C A*X^k
theorem checked_system (k:ℝ)(kpos:0<k)(U:ℝ[X])(sol:polyBox U=light k • U):
    Linearized polyBox (angular k) ((5/2:ℝ) • U) ((-(4*k)⁻¹) • U) ((8/3:ℝ) • U) ∧
    sMode k ((5/2:ℝ) • U) ((-(4*k)⁻¹) • U)=(4*k)⁻¹ • U ∧
    tMode k ((5/2:ℝ) • U) ((-(4*k)⁻¹) • U)=0 :=by
  have nz:k≠0:=kpos.ne'
  have plus:k+2≠0:=by positivity
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  all_goals simp only [map_smul,sol,angular,light,sMode,tMode,smul_sub,smul_add,smul_smul,
    ←sub_smul,←add_smul]
  all_goals first | rw [←zero_smul ℝ U] | skip
  all_goals apply congrArg (fun c:ℝ↦c • U) <;> field_simp <;> ring

theorem source_system (n:ℕ)(A:ℝ) :
    let k:ℝ:=n+2
    let U:=fieldPoly (n+2) A
    let h:=(5/2:ℝ) • U
    let b:=(-(4*k)⁻¹:ℝ) • U
    let g:=(8/3:ℝ) • U
    Linearized polyBox (angular k) h b g ∧ sMode k h b=(4*k)⁻¹ • U ∧ tMode k h b=0 :=
  checked_system _ (by positivity) _ (box_monomial n A)

#print axioms eval_box
#print axioms source_system
end AdS5CFT4.Moduli.Multipoles.Mode
