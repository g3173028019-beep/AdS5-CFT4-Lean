import AdS5CFT4.SUSY.FiniteSchurContinuousState
/-! Local small coupling is an actual measured column norm, not
a regularity assumption on a diagonalizing complementary frame.
It tends to zero in the physical eigenframe of an isolated seed. -/
noncomputable section
open BigOperators Matrix Filter
open scoped Topology
namespace AdS5CFT4.SUSY.FiniteSchur
variable {I:Type*}[Fintype I][DecidableEq I]
variable {X:Type*}[TopologicalSpace X]

lemma actual_measured_column(H:HMat I)(h:H.IsHermitian):
    measuredCoupling H h=star (compU H h) *ᵥ sourceColumn H:=by
  funext i
  simp [measuredCoupling,rotated,W,seedLift,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply,Matrix.mul_apply,Fintype.sum_option,Matrix.mulVec,dotProduct,sourceColumn]

lemma column_norm_dot(b:I→ℂ):
    ((∑i,Complex.normSq (b i):ℝ):ℂ)=star b ⬝ᵥ b:=by
  simp [dotProduct,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self,Complex.star_def]

theorem actual_measured_coupling_norm(H:HMat I)(h:H.IsHermitian):
    (∑i,couplingWeight (measuredCoupling H h) i)=∑i,Complex.normSq (sourceColumn H i):=by
  let U:=compU H h
  let b:=sourceColumn H
  have W:U*star U=1:=by
    dsimp [U,compU]
    rw [←Unitary.coe_star,Unitary.coe_mul_star_self]
  rw [actual_measured_column]
  change (∑i,Complex.normSq ((star U *ᵥ b) i))=∑i,Complex.normSq (b i)
  have E:star (star U *ᵥ b) ⬝ᵥ (star U *ᵥ b)=star b ⬝ᵥ b:=by
    rw [Matrix.star_mulVec,←dotProduct_mulVec,mulVec_mulVec,←Matrix.star_eq_conjTranspose,
      star_star,W,one_mulVec]
  rw [←column_norm_dot,←column_norm_dot] at E
  exact_mod_cast E

theorem actual_local_small_coupling(H:X→HMat I)(hH:∀t,(H t).IsHermitian)(t₀:X)(g:ℝ)(hg:0<g)
    (Z:∀i,H t₀ (some i) none=0)
    (cont:∀i j,Continuous (fun t=>H t i j)):
    ∀ᶠ t in 𝓝 t₀,(∑i,couplingWeight (measuredCoupling (H t) (hH t)) i)≤g^2/16:=by
  have C:Continuous (fun t=>∑i,Complex.normSq (sourceColumn (H t) i)):=
    continuous_finsetSum _ (fun i _=>Complex.continuous_normSq.comp (cont (some i) none))
  have V:(∑i,Complex.normSq (sourceColumn (H t₀) i))=0:=by simp [sourceColumn,Z]
  have T:Tendsto (fun t=>∑i,Complex.normSq (sourceColumn (H t) i)) (𝓝 t₀)
      (𝓝 (∑i,Complex.normSq (sourceColumn (H t₀) i))):=C.continuousAt.tendsto
  rw [V] at T
  have J:=T.eventually_lt_const (by positivity :0<g^2/16)
  filter_upwards [J] with t ht
  rw [actual_measured_coupling_norm]
  exact ht.le

#print axioms actual_measured_coupling_norm
#print axioms actual_local_small_coupling
end AdS5CFT4.SUSY.FiniteSchur
