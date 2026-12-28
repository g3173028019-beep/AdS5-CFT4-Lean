import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic
/-! Arbitrary curved five-dimensional product metrics, needed for the
universal massless IIB graviton truncation. Unlike the fixed embedded
AdS×sphere curvature, these are actual coordinate fields on arbitrary
open nonsingular patches. The inverse, coordinate derivatives and
Levi--Civita Christoffels split blockwise for an arbitrary pair of
metrics, not merely a constant-curvature ansatz. Physical use assumes
the two factors are symmetric C² metrics of the specified signatures. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBProduct
open Real Matrix Filter Set
open scoped Topology BigOperators

abbrev I:=Fin 5
abbrev J:=I⊕I
abbrev X:=I→ℝ
abbrev XX:=X×X
abbrev M:=Matrix I I ℝ
abbrev MM:=Matrix J J ℝ

structure Patch where
  g:X→M
  U:Set X
  openU:IsOpen U
  nonsingular:∀x∈U,(g x).det≠0

def block (A B:M):MM
  | .inl i,.inl j=>A i j
  | .inr i,.inr j=>B i j
  | _,_=>0

theorem block_mul(A B C D:M):block A B*block C D=block (A*C) (B*D):=by
  ext i j
  cases i <;>cases j <;>simp [Matrix.mul_apply,block,Fintype.sum_sum_type]

theorem block_one:block (1:M) 1=1:=by
  ext i j
  cases i <;>cases j <;>simp [block,Matrix.one_apply]

theorem block_inverse {A B:M}(ha:A.det≠0)(hb:B.det≠0):
    (block A B)⁻¹=block A⁻¹ B⁻¹:=by
  apply Matrix.inv_eq_right_inv
  rw [block_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hb),block_one]

def shift (x:X)(a:I)(t:ℝ):X:=fun i=>x i+(if i=a then t else 0)
def shiftBoth (x:XX)(a:J)(t:ℝ):XX:=match a with
  | .inl i=>(shift x.1 i t,x.2)
  | .inr i=>(x.1,shift x.2 i t)
@[simp] theorem shift_zero(x:X)(a:I):shift x a 0=x:=by funext i;simp [shift]
theorem shift_cont(x:X)(a:I):Continuous (shift x a):=by
  apply continuous_pi
  intro i
  unfold shift
  split_ifs <;>fun_prop

theorem stays_in_patch(P:Patch)(x:X)(hx:x∈P.U)(a:I):
    ∀ᶠ t:ℝ in 𝓝 0,shift x a t∈P.U:=by
  have C:ContinuousAt (shift x a) 0:=(shift_cont x a).continuousAt
  have A:P.U∈𝓝 (shift x a 0):=P.openU.mem_nhds (by rw [shift_zero];exact hx)
  exact C.tendsto A

def productMetric(A B:Patch)(x:XX):MM:=block (A.g x.1) (B.g x.2)
def part (P:Patch)(x:X)(a i j:I):ℝ:=deriv (fun t=>P.g (shift x a t) i j) 0
def productPart(A B:Patch)(x:XX)(a i j:J):ℝ:=
  deriv (fun t=>productMetric A B (shiftBoth x a t) i j) 0
def triBlock (P Q:I→I→I→ℝ):J→J→J→ℝ
  | .inl a,.inl i,.inl j=>P a i j
  | .inr a,.inr i,.inr j=>Q a i j
  | _,_,_=>0

theorem actual_metric_parts(A B:Patch)(x:XX)(a i j:J):
    productPart A B x a i j=triBlock (part A x.1) (part B x.2) a i j:=by
  cases a <;>cases i <;>cases j <;>
    simp [productPart,triBlock,part,productMetric,shiftBoth,block]

def lower(P:Patch)(x:X)(a i j:I):ℝ:=(part P x i a j+part P x j a i-part P x a i j)/2
def productLower(A B:Patch)(x:XX)(a i j:J):ℝ:=
  (productPart A B x i a j+productPart A B x j a i-productPart A B x a i j)/2

theorem actual_lower(A B:Patch)(x:XX)(a i j:J):
    productLower A B x a i j=triBlock (lower A x.1) (lower B x.2) a i j:=by
  cases a <;>cases i <;>cases j <;>simp [productLower,actual_metric_parts,triBlock,lower]

def connection(P:Patch)(x:X)(k i j:I):ℝ:=∑a:I,(P.g x)⁻¹ k a*lower P x a i j
def productConnection(A B:Patch)(x:XX)(k i j:J):ℝ:=
  ∑a:J,(productMetric A B x)⁻¹ k a*productLower A B x a i j

theorem actual_product_connection(A B:Patch)(x:XX)(ha:x.1∈A.U)(hb:x.2∈B.U)(k i j:J):
    productConnection A B x k i j=triBlock (connection A x.1) (connection B x.2) k i j:=by
  unfold productConnection productMetric
  rw [block_inverse (A.nonsingular _ ha) (B.nonsingular _ hb)]
  simp_rw [actual_lower,Fintype.sum_sum_type]
  cases k <;>cases i <;>cases j <;>simp [block,triBlock,connection]

#print axioms block_inverse
#print axioms actual_metric_parts
#print axioms actual_product_connection
end AdS5CFT4.Gauge.IIBProduct
