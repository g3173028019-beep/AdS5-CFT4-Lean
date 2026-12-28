import AdS5CFT4.Gauge.IIBProductGeometry
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Abs
/-! The actual second derivatives and Ricci contraction of the product
Levi--Civita connection on arbitrary two regular patches. Local
nondegeneracy is all that is needed for the eventual equality underlying
the Christoffel derivatives. Mixed components vanish, and scalar
curvature/metric volume split exactly. No assumption of the external
Einstein equations or constant external curvature is made. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBProduct
open Matrix Real Filter Set
open scoped Topology BigOperators
set_option maxRecDepth 2000

def connPart(P:Patch)(x:X)(a k i j:I):ℝ:=deriv (fun t=>connection P (shift x a t) k i j) 0
def productConnPart(A B:Patch)(x:XX)(a k i j:J):ℝ:=
  deriv (fun t=>productConnection A B (shiftBoth x a t) k i j) 0

def quadBlock(P Q:I→I→I→I→ℝ):J→J→J→J→ℝ
  | .inl a,.inl k,.inl i,.inl j=>P a k i j
  | .inr a,.inr k,.inr i,.inr j=>Q a k i j
  | _,_,_,_=>0

theorem actual_product_connection_parts(A B:Patch)(x:XX)(ha:x.1∈A.U)(hb:x.2∈B.U)(a k i j:J):
    productConnPart A B x a k i j=quadBlock (connPart A x.1) (connPart B x.2) a k i j:=by
  have E:(fun t:ℝ=>productConnection A B (shiftBoth x a t) k i j)=ᶠ[𝓝 0]
      (fun t=>triBlock (connection A (shiftBoth x a t).1) (connection B (shiftBoth x a t).2) k i j):=by
    cases a with
    | inl a =>
      filter_upwards [stays_in_patch A x.1 ha a] with t ht
      exact actual_product_connection A B (shift x.1 a t,x.2) ht hb k i j
    | inr a =>
      filter_upwards [stays_in_patch B x.2 hb a] with t ht
      exact actual_product_connection A B (x.1,shift x.2 a t) ha ht k i j
  unfold productConnPart
  rw [E.deriv_eq]
  cases a <;>cases k <;>cases i <;>cases j <;>
    simp [quadBlock,triBlock,shiftBoth,connPart]

def ricci(P:Patch)(x:X)(i j:I):ℝ:=
  (∑k:I,(connPart P x k k i j-connPart P x j k i k))+
  ∑k:I,∑l:I,(connection P x k k l*connection P x l i j-
    connection P x k j l*connection P x l i k)

def productRicci(A B:Patch)(x:XX)(i j:J):ℝ:=
  (∑k:J,(productConnPart A B x k k i j-productConnPart A B x j k i k))+
  ∑k:J,∑l:J,(productConnection A B x k k l*productConnection A B x l i j-
    productConnection A B x k j l*productConnection A B x l i k)

theorem actual_product_Ricci(A B:Patch)(x:XX)(ha:x.1∈A.U)(hb:x.2∈B.U)(i j:J):
    productRicci A B x i j=block (ricci A x.1) (ricci B x.2) i j:=by
  unfold productRicci
  simp_rw [actual_product_connection_parts A B x ha hb,actual_product_connection A B x ha hb,
    Fintype.sum_sum_type]
  cases i <;>cases j <;>simp [quadBlock,triBlock,block,ricci]

def scalar(P:Patch)(x:X):ℝ:=∑i:I,∑j:I,(P.g x)⁻¹ i j*ricci P x j i
def productScalar(A B:Patch)(x:XX):ℝ:=
  ∑i:J,∑j:J,(productMetric A B x)⁻¹ i j*productRicci A B x j i

theorem actual_scalar_split(A B:Patch)(x:XX)(ha:x.1∈A.U)(hb:x.2∈B.U):
    productScalar A B x=scalar A x.1+scalar B x.2:=by
  unfold productScalar productMetric scalar
  rw [block_inverse (A.nonsingular _ ha) (B.nonsingular _ hb)]
  simp_rw [actual_product_Ricci A B x ha hb,Fintype.sum_sum_type]
  simp only [block,mul_zero,Finset.sum_const_zero,add_zero,zero_add]

theorem block_det(A B:M):(block A B).det=A.det*B.det:=by
  have H:block A B=Matrix.fromBlocks A 0 0 B:=by
    ext i j;cases i <;>cases j <;>rfl
  rw [H,Matrix.det_fromBlocks_zero₂₁]

def volume(P:Patch)(x:X):ℝ:=sqrt |(P.g x).det|
theorem product_volume(A B:Patch)(x:XX):
    sqrt |(productMetric A B x).det|=volume A x.1*volume B x.2:=by
  unfold productMetric volume
  rw [block_det,abs_mul,Real.sqrt_mul (abs_nonneg _)]

theorem volume_pos(P:Patch)(x:X)(hx:x∈P.U):0<volume P x:=
  Real.sqrt_pos.mpr (abs_pos.mpr (P.nonsingular _ hx))

theorem volume_differentiable(P:Patch)(x:X)(hx:x∈P.U)
    (h:∀i j,DifferentiableAt ℝ (fun y=>P.g y i j) x):
    DifferentiableAt ℝ (volume P) x:=by
  have H:DifferentiableAt ℝ (fun y=>(P.g y).det) x:=by
    simp_rw [Matrix.det_apply']
    fun_prop (disch:=apply h)
  have N:(P.g x).det≠0:=P.nonsingular _ hx
  exact (H.abs N).sqrt (abs_pos.mpr N).ne'

#print axioms actual_product_connection_parts
#print axioms actual_product_Ricci
#print axioms actual_scalar_split
#print axioms product_volume
#print axioms volume_differentiable
end AdS5CFT4.Gauge.IIBProduct
