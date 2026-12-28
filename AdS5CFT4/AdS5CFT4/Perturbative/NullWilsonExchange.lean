import AdS5CFT4.Perturbative.CuspColor
import AdS5CFT4.Perturbative.NullCuspSurface
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Actual one-gluon exchange between two lightlike Wilson rays

The free four-dimensional Feynman-gauge connection propagator with color stripped is
gYM² ημν/(4π² (x−y)²); this field-theory normalization and the perturbative expansion
of the Wilson line are inputs. Both ray tangents are null, hence the scalar coupling
|dx| vanishes and self-contractions are not used. The signs of incoming/outgoing
orientation can be restored; here we use the positive exchange/suppression convention.
Integrate the crossed kernel at independent strictly positive ray cutoffs. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NullCusp
open Real Penrose AdS5CFT4.Moduli Filter Set
open scoped Topology BigOperators Interval
set_option linter.unusedSimpArgs false

def tangentP := vec 1 1
def tangentM := vec 1 (-1)
def xP (a : ℝ) := vec a a
def xM (b : ℝ) := vec b (-b)
def sep (a b : ℝ) : Four := fun i=>xP a i-xM b i
theorem null_tangents : minkowski4 tangentP tangentP=0 ∧ minkowski4 tangentM tangentM=0 ∧
    minkowski4 tangentP tangentM= -2 :=by norm_num [tangentP,tangentM,mink]
theorem separation (a b : ℝ) : minkowski4 (sep a b) (sep a b)=4*a*b :=by
  have e : sep a b=vec (a-b) (a+b):=by funext i;fin_cases i <;> simp [sep,xP,xM,vec]
  rw [e,mink];ring

def oneGluon (g2 cr a b : ℝ) :=
  g2*cr/(4*π^2)*(-minkowski4 tangentP tangentM)/minkowski4 (sep a b) (sep a b)
theorem crossed_kernel (g2 cr a b : ℝ) :
    oneGluon g2 cr a b=(g2*cr/(8*π^2))*a⁻¹*b⁻¹ :=by
  unfold oneGluon;rw [separation,null_tangents.2.2]
  simp [div_eq_mul_inv,mul_inv_rev];ring

def rayAction (g2 cr ep lp em lm : ℝ) :=
  ∫ b in em..lm,∫ a in ep..lp,oneGluon g2 cr a b

theorem ray_integral {ep lp em lm : ℝ} (ep0 : 0<ep) (lp0 : 0<lp) (em0 : 0<em) (lm0 : 0<lm) (g2 cr : ℝ) :
    rayAction g2 cr ep lp em lm=g2*cr/(8*π^2)*log (lp/ep)*log (lm/em) :=by
  simp only [rayAction,crossed_kernel,intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,
    integral_inv_of_pos ep0 lp0,integral_inv_of_pos em0 lm0]

/-- At fixed λ=gYM² N, logarithmic Wilson coefficient before and after
trace subtraction. The adjoint color is the actual double commutator. -/
def weakFund (lam : ℝ) (N : ℕ) := (lam/N)*Cf N/(8*π^2)
def weakAdj (lam : ℝ) (N : ℕ) := (lam/N)*N/(8*π^2)

theorem finite_weak {N : ℕ} (N0 : 0<N) (lam : ℝ) :
    weakFund lam N=lam/(16*π^2)*(1-((N:ℝ)⁻¹)^2) ∧ weakAdj lam N=lam/(8*π^2) :=by
  have n : (N:ℝ)≠0:=by exact_mod_cast N0.ne'
  constructor <;> simp only [weakFund,weakAdj,Cf] <;> field_simp [n,Real.pi_ne_zero] <;>ring

theorem planar_weak (lam : ℝ) : Tendsto (weakFund lam) atTop (𝓝 (lam/(16*π^2))) :=by
  have h := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have w:=((tendsto_const_nhds (x:=(1:ℝ))).sub (h.pow 2)).const_mul (lam/(16*π^2))
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero,mul_one] at w
  apply w.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  exact (finite_weak hN lam).1.symm

end AdS5CFT4.Perturbative.NullCusp
#print axioms AdS5CFT4.Perturbative.NullCusp.ray_integral
#print axioms AdS5CFT4.Perturbative.NullCusp.planar_weak
