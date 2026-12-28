import AdS5CFT4.Protected.UpliftSquashedCritical
import AdS5CFT4.Protected.UpliftHessianGeodesic
/-! # The relative SO(5) singlet and symmetric-traceless masses of the 5d action
The SO(5) stationary point is isolated within the 1+5 Cartan line but is
unstable transverse to that line. The dimensionless mass uses both the true
sigma-model kinetic coefficient Tr(X²)/4 and the actual cosmological term
12/L²=−V in the R−V action. The undeformed AdS₅×S⁵ vacuum remains BF-saturated. -/
noncomputable section
namespace AdS5CFT4.Protected.Uplift
open Matrix BigOperators
def supported (X:Mat):Prop:=(∀ i,X 0 i=0) ∧ (∀ i,X i 0=0)
lemma support_square {X:Mat} (s:supported X):supported (X*X):=by
  constructor <;> intro i
  · simp only [Matrix.mul_apply,s.1,zero_mul,Finset.sum_const_zero]
  · simp only [Matrix.mul_apply,s.2,mul_zero,Finset.sum_const_zero]
lemma block_mul {X:Mat} (s:supported X) (a b:ℝ):squash a b*X=b • X ∧ X*squash a b=b • X:=by
  constructor
  · ext i j;rw [squash,Matrix.diagonal_mul];fin_cases i <;> simp [s.1]
  · ext i j;rw [squash,Matrix.mul_diagonal];fin_cases j <;> simp [s.2,mul_comm]
theorem all_transverse_hessian (a b:ℝ) (X:Mat) (s:supported X) (h:X.trace=0):
    HasDerivAt (deriv (fun t=>potential (geodesic (squash a b) X t)))
      (-(a+b)*b*(X*X).trace) 0:=by
  have A:=gauge_hessian (squash a b) X
  rw [(block_mul s a b).1] at A
  simp only [smul_mul_assoc,mul_smul_comm,trace_add,trace_smul,smul_eq_mul,h,mul_zero,
    zero_pow (by decide:2≠0),zero_add,squash_trace,(block_mul (support_square s) a b).1,
    (block_mul (support_square s) a b).2] at A
  convert A using 1 <;> ring
/-- Position of the actual SO(5) stationary point on det T=1. -/
def so5Point:ℝ:=Real.log 3/6
lemma so5_ratio:Real.exp (5*so5Point)=3*Real.exp (-so5Point):=by
  calc Real.exp (5*so5Point)=Real.exp (Real.log 3+-so5Point):=by congr 1;unfold so5Point;ring
       _=3*Real.exp (-so5Point):=by rw [Real.exp_add,Real.exp_log (by norm_num)]
def lSq (T:Mat):ℝ:= -12/potential T
def transverseMass (a b:ℝ):ℝ:= -2*(a+b)*b
lemma relative_mass {a b:ℝ} (hb:b≠0) (q:a=3*b):
    lSq (squash a b)*transverseMass a b= -16/3:=by
  rw [lSq,squash_potential,q,transverseMass]
  have z: (3*b)^2-10*(3*b)*b-15*b^2= -36*b^2:=by ring
  rw [z];field_simp;ring
lemma round_mass {b:ℝ} (hb:b≠0):lSq (squash b b)*transverseMass b b= -4:=by
  rw [lSq,squash_potential,transverseMass]
  have z:b^2-10*b*b-15*b^2= -24*b^2:=by ring
  rw [z];field_simp;ring
theorem real_dimension_obstruction (d:ℝ):d*(d-4)≠(-16/3:ℝ):=by nlinarith [sq_nonneg (d-2)]
lemma coset_singlet_metric:(squash 5 (-1)*squash 5 (-1)).trace/2=15:=by
  rw [squash_mul,squash_trace];norm_num
/-- Converting the true d²V/dλ² by the 15 dλ² singlet metric gives +8,
whereas every supported traceless polarization has mass −16/3. -/
theorem so5_spectrum:
    let b:=Real.exp (-so5Point)
    freeTrace (shapeTensor (singlet so5Point))=0 ∧ (singlet so5Point).det=1 ∧
    lSq (singlet so5Point)*transverseMass (3*b) b= -16/3 ∧
    lSq (singlet so5Point)*deriv (deriv (fun x=>potential (singlet x))) so5Point/15=8:=by
  dsimp only;have bpos:=Real.exp_pos (-so5Point)
  refine ⟨(stationary_iff ..).2 (Or.inr so5_ratio),singlet_volume _,?_,?_⟩
  · unfold singlet;rw [so5_ratio];exact relative_mass bpos.ne' rfl
  · rw [(singlet_hessian _).deriv,lSq,singlet,squash_potential,so5_ratio]
    generalize Real.exp (-so5Point)=b at *;field_simp
    ring_nf
end AdS5CFT4.Protected.Uplift
#print axioms AdS5CFT4.Protected.Uplift.all_transverse_hessian
#print axioms AdS5CFT4.Protected.Uplift.so5_spectrum
