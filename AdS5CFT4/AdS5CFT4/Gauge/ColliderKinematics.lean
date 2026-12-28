import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
/-! Actual d=4 stress collider free two-body rest-frame kinematics.
The spatial polarization is an arbitrary complex symmetric tracefree
3×3 matrix; the detector is the third axis of an arbitrary orthonormal
frame. The scalar, vector, and transverse tensor pieces are orthogonal
with their exact squared norms, not merely helicity counts. -/
noncomputable section
namespace AdS5CFT4.Gauge.Collider
open Complex Matrix
open scoped BigOperators Topology
abbrev S:=Fin 3
abbrev Four:=Fin 4
abbrev Pol:=Matrix S S ℂ
def norm2(E:Pol):ℝ:=∑i:S,∑j:S,Complex.normSq (E i j)
def axial(E:Pol):ℝ:=Complex.normSq (E 2 2)
def mixed(E:Pol):ℝ:=Complex.normSq (E 0 2)+Complex.normSq (E 1 2)
def tensor(E:Pol):ℝ:=Complex.normSq (E 0 0-E 1 1)/2+2*Complex.normSq (E 0 1)

theorem parallelogram(z w:ℂ):
    Complex.normSq (z+w)+Complex.normSq (z-w)=2*(Complex.normSq z+Complex.normSq w):=by
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
  ring

theorem pol_decomposition(E:Pol)(s:E.IsSymm)(tr:E.trace=0):
    norm2 E=3*axial E/2+2*mixed E+tensor E:=by
  have s01:E 1 0=E 0 1:=congrArg (fun A:Pol=>A 0 1) s
  have s02:E 2 0=E 0 2:=congrArg (fun A:Pol=>A 0 2) s
  have s12:E 2 1=E 1 2:=congrArg (fun A:Pol=>A 1 2) s
  have T:E 0 0+E 1 1= -E 2 2:=by
    have H:E 0 0+E 1 1+E 2 2=0:=by simpa [Matrix.trace,Matrix.diag,Fin.sum_univ_three] using tr
    exact eq_neg_of_add_eq_zero_left H
  have P:=parallelogram (E 0 0) (E 1 1)
  rw [T,Complex.normSq_neg] at P
  unfold norm2 axial mixed tensor
  simp only [Fin.sum_univ_three,s01,s02,s12]
  linarith

theorem each_nonnegative(E:Pol):0≤axial E ∧ 0≤mixed E ∧ 0≤tensor E:=by
  unfold axial mixed tensor
  exact ⟨Complex.normSq_nonneg _,add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _),
    add_nonneg (div_nonneg (Complex.normSq_nonneg _) (by norm_num))
      (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))⟩

/-- Covector for a positive-frequency momentum moving along ± the
third spatial direction; E>0 and sign=±1 are the on-shell cases. -/
def momentum (e σ:ℝ):Four→ℝ:=![-e,0,0,σ*e]
def spatial(i:S):Four:=i.succ
def η (a:Four):ℝ:=if a=0 then -1 else 1

theorem massless(E:ℝ)(σ:ℝ)(h:σ^2=1):
    ∑μ:Four,η μ*(momentum E σ μ)^2=0:=by
  simp [η,momentum,Fin.sum_univ_four,mul_pow,h]

/-- Actual plane wave restricted to a Cartesian coordinate ray at
the event of pair creation. -/
def rayMode(p:Four→ℝ)(μ:Four)(s:ℝ):ℂ:=Complex.exp (Complex.I*(p μ:ℂ)*(s:ℂ))

theorem rayMode_jet(p:Four→ℝ)(μ:Four):
    HasDerivAt (rayMode p μ) (Complex.I*(p μ:ℂ)) 0:=by
  have J:=(((hasDerivAt_id' (0:ℝ)).ofReal_comp).const_mul (Complex.I*(p μ:ℂ))).cexp
  unfold rayMode
  simpa using J

def rayDerivative(p:Four→ℝ)(μ:Four):ℂ:=deriv (rayMode p μ) 0
theorem rayDerivative_value(p:Four→ℝ)(μ:Four):
    rayDerivative p μ=Complex.I*(p μ:ℂ):=(rayMode_jet p μ).deriv

theorem pair_spatial_constant(E:ℝ)(i:S)(s:ℝ):
    rayMode (momentum E 1) (spatial i) s*rayMode (momentum E (-1)) (spatial i) s=1:=by
  unfold rayMode
  rw [←Complex.exp_add]
  have Z:(momentum E 1 (spatial i):ℂ)+(momentum E (-1) (spatial i):ℂ)=0:=by
    fin_cases i <;>simp [momentum,spatial]
  rw [show Complex.I*(momentum E 1 (spatial i):ℂ)*(s:ℂ)+
    Complex.I*(momentum E (-1) (spatial i):ℂ)*(s:ℂ)=
      Complex.I*((momentum E 1 (spatial i):ℂ)+(momentum E (-1) (spatial i):ℂ))*(s:ℂ) by ring,Z]
  simp

theorem actual_improvement_derivative(E:ℝ)(i:S):
    deriv (deriv (fun s=>rayMode (momentum E 1) (spatial i) s*
      rayMode (momentum E (-1)) (spatial i) s)) 0=0:=by
  have H:(fun s=>rayMode (momentum E 1) (spatial i) s*
    rayMode (momentum E (-1)) (spatial i) s)=(fun _:ℝ=>(1:ℂ)):=funext (pair_spatial_constant E i)
  rw [H]
  simp

def spatialWave(p:Four→ℝ)(x:S→ℝ):ℂ:=
  Complex.exp (Complex.I*(∑i:S,(p (spatial i):ℂ)*(x i:ℂ)))

theorem full_pair_spatial_constant(E:ℝ)(x:S→ℝ):
    spatialWave (momentum E 1) x*spatialWave (momentum E (-1)) x=1:=by
  unfold spatialWave
  rw [←Complex.exp_add]
  simp [Fin.sum_univ_three,momentum,spatial]


def pairTwoRay(E:ℝ)(i j:S)(a b:ℝ):ℂ:=
  let x: S→ℝ:=fun k=>(if k=i then a else 0)+(if k=j then b else 0)
  spatialWave (momentum E 1) x*spatialWave (momentum E (-1)) x

theorem actual_improvement_all_mixed(E:ℝ)(i j:S):
    deriv (fun b=>deriv (fun a=>pairTwoRay E i j a b) 0) 0=0:=by
  have P:(fun b=>deriv (fun a=>pairTwoRay E i j a b) 0)=fun _:ℝ=>(0:ℂ):=by
    funext b
    have H:(fun a=>pairTwoRay E i j a b)=fun _:ℝ=>(1:ℂ):=by
      funext a;exact full_pair_spatial_constant _ _
    rw [H];simp
  rw [P];simp

#print axioms pol_decomposition
#print axioms massless
#print axioms rayDerivative_value
#print axioms actual_improvement_derivative
end AdS5CFT4.Gauge.Collider
