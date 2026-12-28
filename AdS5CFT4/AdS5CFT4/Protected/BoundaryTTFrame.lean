import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Literal positive Euclidean boundary metric for a diagonal
transverse traceless polarization depending on x₁:
ds²=dx₀²+dx₁²+e^{φ(x₁)}dx₂²+e^{−φ(x₁)}dx₃². This is a
nonlinear volume-preserving completion of linear TT shear,
not a conformal perturbation. Actual orthonormal frame, its
coordinate commutator, and Koszul coefficients. -/
noncomputable section
namespace AdS5CFT4.Protected.BoundaryTT
open Real Matrix Finset
open scoped BigOperators
abbrev I:=Fin 4

def δ(i j:I):ℝ:=if i=j then 1 else 0
def metric(φ:ℝ):Matrix I I ℝ:=Matrix.diagonal ![1,1,exp φ,exp (-φ)]
def scale(φ:ℝ)(i:I):ℝ:=if i=2 then exp (-φ/2) else if i=3 then exp (φ/2) else 1
def frame(φ:ℝ)(i j:I):ℝ:=δ i j*scale φ i
lemma scale_pos(φ:ℝ)(i:I):0<scale φ i:=by unfold scale;split_ifs <;>positivity
def density(φ:ℝ):ℝ:=sqrt ((metric φ).det)
lemma metric_det(φ:ℝ):(metric φ).det=1:=by
  rw [metric,Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ]
  rw [←exp_add,add_neg_cancel,exp_zero]
theorem actual_density(φ:ℝ):density φ=1:=by rw [density,metric_det,sqrt_one]

theorem actual_orthonormal(φ:ℝ)(i j:I):
    (∑m:I,∑n:I,metric φ m n*frame φ i m*frame φ j n)=δ i j:=by
  fin_cases i <;>fin_cases j <;>norm_num [metric,frame,δ,scale,Fin.sum_univ_succ]
  all_goals
    repeat rw [←Real.exp_add]
    have H:∀a b:ℝ,a+b=0→exp (a+b)=1:=by intro a b h;rw [h,exp_zero]
    apply H;ring

def speed(p:ℝ)(i:I):ℝ:=if i=2 then -p/2 else if i=3 then p/2 else 0
lemma scale_jet(φ:ℝ→ℝ)(x p:ℝ)(H:HasDerivAt φ p x)(i:I):
    HasDerivAt (fun s=>scale (φ s) i) (speed p i*scale (φ x) i) x:=by
  fin_cases i
  · simp [scale,speed];exact hasDerivAt_const _ _
  · simp [scale,speed];exact hasDerivAt_const _ _
  · simp [scale,speed]
    convert (H.neg.div_const 2).exp using 1 <;>simp [Pi.neg_apply] <;>ring
  · simp [scale,speed]
    convert (H.div_const 2).exp using 1 <;>ring
lemma frame_jet(φ:ℝ→ℝ)(x p:ℝ)(H:HasDerivAt φ p x)(i j:I):
    HasDerivAt (fun s=>frame (φ s) i j) (δ i j*(speed p i*scale (φ x) i)) x:=by
  unfold frame;exact (scale_jet φ x p H i).const_mul (δ i j)

def bracketSign(p:ℝ)(i j k:I):ℝ:=(δ i 1*δ j k-δ j 1*δ i k)*speed p k
def coordinateBracket(φ:ℝ→ℝ)(x:ℝ)(i j k:I):ℝ:=
    frame (φ x) i 1*deriv (fun s=>frame (φ s) j k) x-frame (φ x) j 1*deriv (fun s=>frame (φ s) i k) x

theorem actual_bracket(φ:ℝ→ℝ)(x p:ℝ)(H:HasDerivAt φ p x)(i j k:I):
    coordinateBracket φ x i j k/scale (φ x) k=bracketSign p i j k:=by
  unfold coordinateBracket
  rw [(frame_jet φ x p H j k).deriv,(frame_jet φ x p H i k).deriv]
  fin_cases i <;>fin_cases j <;>fin_cases k <;>norm_num [frame,δ,scale,speed,bracketSign] <;>
    field_simp [Real.exp_ne_zero] <;>ring

/-- The actual noncoordinate orthonormal frame's torsion-free,
metric-compatible Koszul connection. Sign convention Γ_{ijk}
=〈∇_{E_i}E_j,E_k〉. -/
def Γ(p:ℝ)(i j k:I):ℝ:=(bracketSign p i j k-bracketSign p j k i+bracketSign p k i j)/2
lemma bracket_skew(p:ℝ)(i j k:I):bracketSign p i j k= -bracketSign p j i k:=by unfold bracketSign;ring
theorem metricCompatible(p:ℝ)(i j k:I):Γ p i j k= -Γ p i k j:=by
  unfold Γ;rw [bracket_skew p j k i,bracket_skew p i j k,bracket_skew p k i j];ring

theorem torsionFree(p:ℝ)(i j k:I):Γ p i j k-Γ p j i k=bracketSign p i j k:=by
  unfold Γ;rw [bracket_skew p j i k,bracket_skew p j k i,bracket_skew p i k j];ring
lemma gamma_linear(p:ℝ)(i j k:I):Γ p i j k=p*Γ 1 i j k:=by
  unfold Γ bracketSign speed
  split_ifs <;>ring
lemma Γ_jet(p:ℝ→ℝ)(x d:ℝ)(H:HasDerivAt p d x)(i j k:I):
    HasDerivAt (fun s=>Γ (p s) i j k) (Γ d i j k) x:=by
  rw [show (fun s=>Γ (p s) i j k)=fun s=>p s*Γ 1 i j k from funext (fun s=>gamma_linear (p s) i j k),gamma_linear d i j k]
  exact H.mul_const _
#print axioms actual_orthonormal
#print axioms actual_bracket
#print axioms torsionFree
#print axioms Γ_jet
end AdS5CFT4.Protected.BoundaryTT
