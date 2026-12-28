import AdS5CFT4.Localization.FiveInstantonTorus
import AdS5CFT4.Localization.FiveInstantonBPST
/-! # True wrapped particle action versus the actual four-dimensional BPST
For the zero-mode gauge field, A_v=0 and all curvature components with v
vanish. The remaining kinetic contraction is unchanged, and the actual
circle volume factor 2πR multiplies the four-dimensional density.
A regular unit-winding real lift has length at least that circumference.
-/
open Real MeasureTheory Set Finset Matrix
open scoped Interval
noncomputable section
namespace AdS5CFT4.Localization.FiveInstanton
open AdS5CFT4.Protected.Witten (E4)
def eta4:Fin 4→ℝ:=![-1,1,1,1]
def liftCurvature(C:Fin 4→Fin 4→ℝ):Fin 4⊕Fin 1→Fin 4⊕Fin 1→ℝ:=
  fun i j↦match i,j with | Sum.inl u,Sum.inl v=>C u v | _,_=>0
def metricInvCircle(R:ℝ):Fin 4⊕Fin 1→ℝ:=fun i↦match i with
  | Sum.inl j=>eta4 j
  | Sum.inr _=>(2*π*R)^(-2:ℤ)
def zeroModeContraction(R:ℝ)(C:Fin 4→Fin 4→ℝ):ℝ:=
  ∑i:Fin 4⊕Fin 1,∑j:Fin 4⊕Fin 1,metricInvCircle R i*metricInvCircle R j*(liftCurvature C i j)^2
theorem zero_mode_actual(R:ℝ)(C:Fin 4→Fin 4→ℝ):
    zeroModeContraction R C=∑i:Fin 4,∑j:Fin 4,eta4 i*eta4 j*(C i j)^2:=by
  unfold zeroModeContraction
  simp [Fintype.sum_sum_type,liftCurvature,metricInvCircle]
theorem true_circle_action{g5 R:ℝ}(G:0<g5)(R0:0<R)(C:Fin 4→Fin 4→ℝ):
    (∫s in (0:ℝ)..1,-(2*π*R)*zeroModeContraction R C/(4*g5))=
      -(∑i:Fin 4,∑j:Fin 4,eta4 i*eta4 j*(C i j)^2)/(4*coupling4Sq g5 R):=by
  rw [intervalIntegral.integral_const,zero_mode_actual]
  unfold coupling4Sq
  field_simp [G.ne',R0.ne',pi_ne_zero] <;> ring <;> field_simp [G.ne'] <;> ring
def wrappedLength(R:ℝ)(dv:ℝ→ℝ):ℝ:=2*π*R*∫s in (0:ℝ)..1,|dv s|
theorem actual_unit_wrapped{R:ℝ}(R0:0<R)(v dv:ℝ→ℝ)
    (H:∀s∈uIcc (0:ℝ) 1,HasDerivAt v (dv s) s)
    (I:IntervalIntegrable dv volume 0 1)(E:v 1-v 0=1):
    2*π*R≤wrappedLength R dv:=by
  have T:=intervalIntegral.norm_integral_le_integral_norm (f:=dv) (μ:=volume) (by norm_num:(0:ℝ)≤1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt H I,E] at T
  have F:1≤∫s in (0:ℝ)..1,|dv s|:=by simpa [Real.norm_eq_abs] using T
  unfold wrappedLength
  calc _=2*π*R*1:=by ring
       _≤_:=mul_le_mul_of_nonneg_left F (by positivity)
theorem straight_wrap(R v0:ℝ):
    (∀s:ℝ,HasDerivAt (fun s↦v0+s) 1 s)∧wrappedLength R (fun _↦1)=2*π*R:=by
  constructor
  · intro s;exact (hasDerivAt_id' s).const_add v0
  · unfold wrappedLength;simp
theorem bpst_wrap_exact{r g R:ℝ}(hr:0<r)(hg:0<g)(R0:0<R)(a:E4):
    2*π*R*totalEnergy g (fun _ _ _↦0) (bpstOn r a)=
      8*π^2/coupling4Sq (g^2) R:=by
  rw [bpst_actual_energy hr hg]
  unfold coupling4Sq
  field_simp [hg.ne',R0.ne',pi_ne_zero] <;> ring
theorem actual_energy_D4{r gs l:ℝ}(hr:0<r)(hg:0<gs)(hl:0<l)(a:E4):
    totalEnergy (sqrt (g5Sq gs l)) (fun _ _ _↦0) (bpstOn r a)=T0 gs l:=by
  have P:0<g5Sq gs l:=by unfold g5Sq;positivity
  rw [bpst_actual_energy hr (sqrt_pos.mpr P),sq_sqrt P.le]
  exact (mass_matches_D0 hg hl).1
theorem actual_energy_KK{r R:ℝ}(hr:0<r)(R0:0<R)(a:E4):
    totalEnergy (sqrt (kkG5 R)) (fun _ _ _↦0) (bpstOn r a)=1/R:=by
  have P:0<kkG5 R:=by unfold kkG5;positivity
  rw [bpst_actual_energy hr (sqrt_pos.mpr P),sq_sqrt P.le]
  unfold kkG5
  field_simp [R0.ne',pi_ne_zero] <;> ring
#print axioms actual_energy_D4
#print axioms actual_energy_KK
#print axioms zero_mode_actual
#print axioms true_circle_action
#print axioms actual_unit_wrapped
#print axioms bpst_wrap_exact
end AdS5CFT4.Localization.FiveInstanton
