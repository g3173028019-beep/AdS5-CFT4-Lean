import AdS5CFT4.Gauge.VectorShearAreal
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Nonzero UV metric source in the diffusion channel

Subtract the exact nonnormalizable jet, including the logarithm required by
the four-dimensional boundary. Its residual divided by x³ extends continuously
to the UV. This converts the original sourced equation, not just its normalizable
subspace, to the same compact-segment resolvent. -/
noncomputable section
namespace AdS5CFT4.Gauge.VectorSource
open Real Set Filter
open VectorShear
open ShearVolterra (Seg clip)
open scoped Topology

def a (l : ℝ) := l/2
def b (l p : ℝ) := (p+l^2)/4
def c (l p : ℝ) := l*b l p
def d (l : ℝ) := -l^3/6
def e (l p : ℝ) := b l p*(p+5*l^2)/8

def jet (l p x : ℝ) := 1/(2*x^2)+a l/x+b l p*log x+c l p*x*log x+d l*x+e l p*x^2*log x
def jetD (l p x : ℝ) := -1/x^3-a l/x^2+b l p/x+c l p*(log x+1)+d l+e l p*x*(2*log x+1)
def jetDD (l p x : ℝ) := 3/x^4+2*a l/x^3-b l p/x^2+c l p/x+e l p*(2*log x+3)

def remainder (l p x : ℝ) := -4+2*l*c l p+5*l*d l-6*e l p+
  x*(-5*a l+2*l*e l p+p*d l)+6*b l p*x^2+(8*c l p+7*d l)*x^3+10*e l p*x^4+
  (x*log x)*(p*c l p+7*l*e l p+p*e l p*x+7*c l p*x^2+16*e l p*x^3)

def sourceR (l p : ℝ) : S where
  toFun x := remainder l p x
  continuous_toFun := by unfold remainder; fun_prop

private theorem jet_deriv (l p : ℝ) {x : ℝ} (hx : 0<x) : HasDerivAt (jet l p) (jetD l p x) x := by
  have t := hasDerivAt_id x; have g := Real.hasDerivAt_log hx.ne'
  have f := ((((((hasDerivAt_const x (1:ℝ)).div ((t.pow 2).const_mul 2) (by change 2*x^2≠0; positivity)).add
    ((hasDerivAt_const x (a l)).div t hx.ne')).add (g.const_mul (b l p))).add
    ((t.const_mul (c l p)).mul g)).add (t.const_mul (d l))).add (((t.pow 2).const_mul (e l p)).mul g)
  apply f.congr_deriv; simp [jetD]; field_simp [hx.ne'] <;> ring
private theorem jet_second (l p : ℝ) {x : ℝ} (hx : 0<x) : HasDerivAt (jetD l p) (jetDD l p x) x := by
  have t := hasDerivAt_id x; have g := Real.hasDerivAt_log hx.ne'
  have f := (((((((hasDerivAt_const x (-1:ℝ)).div (t.pow 3) (by change x^3≠0; positivity)).sub
    ((hasDerivAt_const x (a l)).div (t.pow 2) (by change x^2≠0; positivity))).add
    ((hasDerivAt_const x (b l p)).div t hx.ne')).add ((g.add_const 1).const_mul (c l p))).add_const
    (d l)).add ((t.const_mul (e l p)).mul ((g.const_mul 2).add_const 1)))
  apply f.congr_deriv; simp [jetDD]; field_simp [hx.ne'] <;> ring

def sourceS (l p x : ℝ) := x^3*(l*jet l p x-(1-x^4)*jetD l p x)

theorem actual_jet_equation (l p : ℝ) {x : ℝ} (hx : 0<x) :
    HasDerivAt (sourceS l p) (x^3*(remainder l p x-l*jetD l p x-p*jet l p x)) x := by
  have t := hasDerivAt_id x
  have f := (t.pow 3).mul (((jet_deriv l p hx).const_mul l).sub
    (((hasDerivAt_const x (1:ℝ)).sub (t.pow 4)).mul (jet_second l p hx)))
  apply f.congr_deriv
  dsimp; unfold jetDD jetD jet remainder a c d e b
  field_simp [hx.ne'] <;> ring

theorem horizon_jet (l p : ℝ) : sourceS l p 1=l*jet l p 1 := by simp [sourceS]

def rem0 (l p : ℝ) := -4+2*l*c l p+5*l*d l-6*e l p

theorem rem_continuous (l p : ℝ) : Continuous (remainder l p) := by unfold remainder; fun_prop

/-- Components which appear singular in the UV occur only multiplied by positive
powers of x in the electric source. Its nonnormalizable coefficient is exactly 1. -/
theorem sourceS_UV (l p : ℝ) : Tendsto (sourceS l p) (𝓝[>] 0) (𝓝 1) := by
  let E := fun x : ℝ=> l*(x/2+a l*x^2+b l p*x^2*(x*log x)+c l p*x^3*(x*log x)+d l*x^4+e l p*x^4*(x*log x))-
    (1-x^4)*(-1-a l*x+b l p*x^2+c l p*(x^2*(x*log x)+x^3)+d l*x^3+e l p*(2*x^3*(x*log x)+x^4))
  have ec : Continuous E := by unfold E;fun_prop
  have ez : E 0=1 := by simp [E]
  rw [←ez]
  apply (ec.continuousAt.continuousWithinAt.tendsto).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx; change 0<x at hx
  unfold sourceS jet jetD E; field_simp [hx.ne'] <;> ring

theorem jet_first (l p : ℝ) {x : ℝ} (hx : 0<x) : HasDerivAt (jet l p) (jetD l p x) x := jet_deriv l p hx

#print axioms actual_jet_equation
#print axioms sourceS_UV
end AdS5CFT4.Gauge.VectorSource
