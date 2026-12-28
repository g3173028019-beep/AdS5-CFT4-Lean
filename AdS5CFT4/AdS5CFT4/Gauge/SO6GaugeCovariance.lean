import AdS5CFT4.Gauge.SO6Noether
/-! Genuine local non-Abelian gauge covariance in the nonlinear
matrix scalar sector. The independently differentiable gauge
matrix O(t) supplies its original inverse derivative. Constant
conjugation is not substituted for a local gauge transformation.
The formulas work for any invertible O; the physical SO(6)
restriction is orthogonality and determinant one.
-/
noncomputable section
namespace AdS5CFT4.Gauge.SO6
open Matrix
open AdS5CFT4.Gauge.IIBLinear (EntryJet actual_inverse_derivative)
def conjugate(O X:Mat):Mat:=O*X*O⁻¹

theorem conjugate_mul {O:Mat}(hn:O.det≠0)(X Y:Mat):
    conjugate O (X*Y)=conjugate O X*conjugate O Y:=by
  unfold conjugate
  have E:(O*X*O⁻¹)*(O*Y*O⁻¹)=O*X*(O⁻¹*O)*Y*O⁻¹:=by noncomm_ring
  rw [E,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),mul_one,Matrix.mul_assoc O X Y]

theorem conjugate_bracket {O:Mat}(hn:O.det≠0)(X Y:Mat):
    conjugate O (bracket X Y)=bracket (conjugate O X) (conjugate O Y):=by
  unfold bracket
  have E:conjugate O (X*Y-Y*X)=conjugate O (X*Y)-conjugate O (Y*X):=by
    unfold conjugate;noncomm_ring
  rw [E,conjugate_mul hn,conjugate_mul hn]

theorem conjugate_trace {O:Mat}(hn:O.det≠0)(X:Mat):(conjugate O X).trace=X.trace:=by
  unfold conjugate
  rw [Matrix.trace_mul_comm (O*X) O⁻¹,←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),one_mul]

theorem conjugate_inverse {O T:Mat}(ho:O.det≠0)(ht:T.det≠0):
    (conjugate O T)⁻¹=conjugate O T⁻¹:=by
  apply Matrix.inv_eq_right_inv
  rw [←conjugate_mul ho,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht)]
  unfold conjugate
  rw [mul_one,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ho)]

def localClock(O Od:Mat):Mat:=Od*O⁻¹
def conjugatePart(O Od X Xd:Mat):Mat:=
  conjugate O Xd+bracket (localClock O Od) (conjugate O X)
def transformedA(g:ℝ)(O Od A:Mat):Mat:=
  conjugate O A-g⁻¹•localClock O Od

theorem true_conjugate_jet {O X:ℝ→Mat}{Od Xd:Mat}{t:ℝ}
    (dO:EntryJet O Od t)(dX:EntryJet X Xd t)(hn:(O t).det≠0):
    EntryJet (fun y=>conjugate (O y) (X y)) (conjugatePart (O t) Od (X t) Xd) t:=by
  have dI:=actual_inverse_derivative dO hn
  have D:=productJet (productJet dO dX) dI
  unfold conjugate
  convert D using 1
  unfold conjugatePart localClock conjugate bracket
  have R:Od*(O t)⁻¹*(O t*X t*(O t)⁻¹)=Od*((O t)⁻¹*O t)*X t*(O t)⁻¹:=by noncomm_ring
  rw [R,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),mul_one]
  noncomm_ring

theorem actual_covariance {O:Mat}(hn:O.det≠0){g:ℝ}(gn:g≠0)(Od A X Xd:Mat):
    cov g (transformedA g O Od A) (conjugate O X) (conjugatePart O Od X Xd)=
      conjugate O (cov g A X Xd):=by
  have E:conjugate O (Xd+g•bracket A X)=conjugate O Xd+g•conjugate O (bracket A X):=by
    unfold conjugate
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
  unfold cov transformedA conjugatePart
  rw [E,conjugate_bracket hn]
  unfold bracket
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    smul_sub,smul_add,smul_smul]
  simp only [←mul_assoc,mul_inv_cancel₀ gn,inv_mul_cancel₀ gn,one_mul]
  module

/-- Actual coordinate derivative of C_j=(∂_j O)O⁻¹ at a point. -/
theorem actual_clock_jet {O U:ℝ→Mat}{Od Ud:Mat}{t:ℝ}
    (dO:EntryJet O Od t)(dU:EntryJet U Ud t)(hn:(O t).det≠0):
    EntryJet (fun y=>localClock (O y) (U y))
      (Ud*(O t)⁻¹-localClock (O t) (U t)*localClock (O t) Od) t:=by
  have D:=productJet dU (actual_inverse_derivative dO hn)
  unfold localClock
  convert D using 1
  noncomm_ring

def transformedPart(g:ℝ)(O Oi Oj Oij A_j dAij:Mat):Mat:=
  conjugatePart O Oi A_j dAij-
    g⁻¹•(Oij*O⁻¹-localClock O Oj*localClock O Oi)

theorem true_transformedA_jet {O U A:ℝ→Mat}{Od Ud Ad:Mat}{t g:ℝ}
    (dO:EntryJet O Od t)(dU:EntryJet U Ud t)(dA:EntryJet A Ad t)(hn:(O t).det≠0):
    EntryJet (fun y=>transformedA g (O y) (U y) (A y))
      (transformedPart g (O t) Od (U t) Ud (A t) Ad) t:=
  subJet (true_conjugate_jet dO dA hn) (smulJet g⁻¹ (actual_clock_jet dO dU hn))

theorem actual_curvature_covariance {O:Mat}(hn:O.det≠0){g:ℝ}(gn:g≠0)
    (Od:Ix→Mat)(Odd:Ix→Ix→Mat)(A:Ix→Mat)(dA:Ix→Ix→Mat)
    (sym:∀i j,Odd i j=Odd j i)(i j:Ix):
    curvature g (fun k=>transformedA g O (Od k) (A k))
      (fun a k=>transformedPart g O (Od a) (Od k) (Odd a k) (A k) (dA a k)) i j=
      conjugate O (curvature g A dA i j):=by
  unfold curvature transformedPart transformedA conjugatePart
  have H:conjugate O (dA i j-dA j i+g•bracket (A i) (A j))=
      conjugate O (dA i j)-conjugate O (dA j i)+g•conjugate O (bracket (A i) (A j)):=by
    unfold conjugate;simp [Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.mul_smul,Matrix.smul_mul]
  rw [H,conjugate_bracket hn]
  dsimp only
  rw [sym i j]
  unfold bracket
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    smul_sub,smul_add,smul_smul]
  simp only [←mul_assoc,mul_inv_cancel₀ gn,inv_mul_cancel₀ gn,one_mul]
  module

theorem actual_current_covariance {O T:Mat}(ho:O.det≠0)(ht:T.det≠0)(P F:Mat):
    scalarCurrent (conjugate O T) (conjugate O P)=conjugate O (scalarCurrent T P) ∧
    displacement (conjugate O T) (conjugate O F)=conjugate O (displacement T F) :=by
  unfold scalarCurrent displacement
  rw [conjugate_inverse ho ht,conjugate_bracket ho,←conjugate_mul ho,←conjugate_mul ho]
  exact ⟨rfl,rfl⟩

theorem actual_quadratic_gauge_invariant {O T:Mat}(ho:O.det≠0)(ht:T.det≠0)(P:Mat):
    quadratic (conjugate O T) (conjugate O P)=quadratic T P:=by
  unfold quadratic
  rw [conjugate_inverse ho ht,←conjugate_mul ho,←conjugate_mul ho,←conjugate_mul ho,conjugate_trace ho]

theorem actual_potential_gauge_invariant {O:Mat}(ho:O.det≠0)(T:Mat)(g:ℝ):
    potential g (conjugate O T)=potential g T:=by
  unfold potential
  rw [←conjugate_mul ho,conjugate_trace ho,conjugate_trace ho]

#print axioms true_conjugate_jet
#print axioms actual_covariance
#print axioms true_transformedA_jet
#print axioms actual_curvature_covariance
#print axioms actual_current_covariance
end AdS5CFT4.Gauge.SO6
