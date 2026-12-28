import AdS5CFT4.Localization.BoundarySQEDThreeInner
import AdS5CFT4.Localization.BoundaryNeumannFree
/-! Actual U(3) half-space boundary with NS5 linking numbers (1,2).
The one U(1) SQED node is evaluated first; its exact hyperbolic
factor cancels half of the original outer Weyl frequency. Both
sides vanish at Cartan collisions. The remaining genuine outer
Gaussian integral is precisely half the Neumann integral at t=π. -/
noncomputable section
open Real MeasureTheory Matrix Finset
namespace AdS5CFT4.Localization.BoundarySQED
open BoundaryNeumann WallRootLimit
def coshRoot {n:ℕ}(x:cartan n):ℝ:=rootProd (fun i j↦2*cosh (π*(x j-x i)/2))
theorem halfFreq {n:ℕ}(x:cartan n):hyper (2*π) x=hyper π x*coshRoot x:=by
  unfold hyper coshRoot
  rw [←WallRootLimit.product]
  apply prod_congr rfl;intro i _
  apply prod_congr rfl;intro j _
  change 2*sinh (2*π*(x j-x i)/2)=2*sinh (π*(x j-x i)/2)*(2*cosh (π*(x j-x i)/2))
  rw [show 2*π*(x j-x i)/2=2*(π*(x j-x i)/2) by ring,sinh_two_mul]
  ring
theorem rootThree {M:Type*}[CommMonoid M](f:Fin 3→Fin 3→M):
    rootProd f=f 0 1*f 0 2*f 1 2:=by
  unfold rootProd
  simp [Fin.prod_univ_three,prod_filter,mul_assoc]
theorem halfCosh(a b:ℝ):2*cosh (π*(b-a)/2)=
    (changeVar a+changeVar b)/exp (π*(a+b)/2):=by
  unfold changeVar
  rw [cosh_eq]
  field_simp [exp_ne_zero]
  rw [add_mul,←exp_add,←exp_add]
  rw [show π*(b-a)/2+π*(a+b)/2=π*b by ring,
    show -(π*(b-a)/2)+π*(a+b)/2=π*a by ring]
  ring
theorem coshThree(x:cartan 3):coshRoot x=
    ((changeVar (x 0)+changeVar (x 1))*(changeVar (x 0)+changeVar (x 2))*
      (changeVar (x 1)+changeVar (x 2)))/(changeVar (x 0)*changeVar (x 1)*changeVar (x 2)):=by
  unfold coshRoot
  rw [rootThree]
  simp_rw [halfCosh]
  rw [div_mul_div_comm,div_mul_div_comm,←exp_add,←exp_add]
  unfold changeVar
  rw [←exp_add,←exp_add]
  congr 2
  ring
theorem node_cancel(x:cartan 3)(X:Function.Injective x):
    coshRoot x*node (x 0) (x 1) (x 2)=1/2:=by
  rw [coshThree,exact_node (X.ne (by decide:(0:Fin 3)≠1))
    (X.ne (by decide:(0:Fin 3)≠2)) (X.ne (by decide:(1:Fin 3)≠2))]
  field_simp [(changePos (x 0)).ne',(changePos (x 1)).ne',(changePos (x 2)).ne',
    (add_pos (changePos (x 0)) (changePos (x 1))).ne',
    (add_pos (changePos (x 0)) (changePos (x 2))).ne',
    (add_pos (changePos (x 1)) (changePos (x 2))).ne']
def raw(σ:ℝ)(x:cartan 3):ℝ:=rawDensity σ (2*π) x*node (x 0) (x 1) (x 2)
theorem physicalReduction(σ:ℝ)(x:cartan 3):raw σ x=(1/2)*rawDensity σ π x:=by
  by_cases X:Function.Injective x
  · unfold raw rawDensity
    rw [halfFreq]
    rw [show exp (-(halfsq x)/σ^2)*(vandermonde x).det*(hyper π x*coshRoot x)*node (x 0) (x 1) (x 2)=
      exp (-(halfsq x)/σ^2)*(vandermonde x).det*hyper π x*(coshRoot x*node (x 0) (x 1) (x 2)) by ring,
      node_cancel x X]
    ring
  · obtain ⟨i,j,H,D⟩:=Function.not_injective_iff.mp X
    have E:(vandermonde x).det=0:=by
      apply Matrix.det_zero_of_row_eq D
      funext k;simp [Matrix.vandermonde_apply,H]
    simp [raw,rawDensity,E]
theorem outerI {σ:ℝ}(S:0<σ):Integrable (raw σ) volume:=by
  change Integrable (fun x:cartan 3↦raw σ x)
  simp_rw [physicalReduction]
  exact (originalIntegrable 3 S π).const_mul _
def partition(σ:ℝ):ℝ:=(∫x:cartan 3,raw σ x)/(3:ℕ).factorial
-- Divide by the real Weyl order 3!, while the U(1) inner order is 1!.
theorem partition_eq(σ:ℝ):partition σ=(1/2)*rawPartition 3 σ π:=by
  unfold partition rawPartition
  simp_rw [physicalReduction,integral_const_mul]
  norm_num
  ring
theorem actual_exact {σ:ℝ}(S:0<σ):
    partition σ=(sqrtTwoPi^3*π^3)*σ^9*exp (π^2*σ^2):=by
  rw [partition_eq,original_partition 3 S]
  norm_num [normProduct,Fin.prod_univ_three]
  ring
#print axioms physicalReduction
#print axioms actual_exact
end AdS5CFT4.Localization.BoundarySQED
