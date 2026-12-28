import AdS5CFT4.Gauge.KKNonlinearTGaussianAngular
import AdS5CFT4.Gauge.KKNonlinearTAngularJet
import AdS5CFT4.Gauge.KKNonlinearTDetJet
/-! True first scalar-matrix variation of the exact angular
Gaussian normalization. Both sides independently differentiated
at an arbitrary strictly positive symmetric T, using the
original compact angular integral and the Jacobi determinant
derivative. The result is the full symmetric-tensor moment
in contraction against an arbitrary symmetric direction H. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open AdS5CFT4.Moduli Matrix Real Set MeasureTheory Filter
open scoped BigOperators Topology
theorem actual_angular_tensor_moment(Ts H:Mat)(hs:Tsᵀ=Ts)(hH:Hᵀ=H)(hp:positiveScalar Ts):
    (∫ω:FiveSphere,delta H (fluxPoint ω)*(delta Ts (fluxPoint ω))⁻¹^4 ∂sphereMeasure)=
      π^3*(Ts⁻¹*H).trace/(6*sqrt Ts.det):=by
  have hHerm:Ts.IsHermitian:=by simpa [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  have hP:Ts.PosDef:=Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hHerm,fun x hx=>by
    simpa [dot,action,dotProduct] using hp x hx⟩
  obtain ⟨m,M,hm,hM,lo,hi⟩:=actual_warp_bounds Ts H hp
  let e:=m/(2*(M+1))
  have he:0<e:=by unfold e;positivity
  have J:(fun t:ℝ=>∫ω:FiveSphere,angularVariation Ts H t ω ∂sphereMeasure)=ᶠ[𝓝 0]
      fun t=>π^3/sqrt (Ts+t•H).det:=by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) he] with t ht
    have ht':|t|<e:=by simpa [Metric.mem_ball,Real.dist_eq] using ht
    have P:=small_warp_positive Ts H hm hM ht' lo hi
    have S:(Ts+t•H)ᵀ=Ts+t•H:=by rw [Matrix.transpose_add,Matrix.transpose_smul,hs,hH]
    exact actual_non_diagonal_angular_mass _ S P
  have A:=actual_angular_integral_jet Ts H hp
  have B:HasDerivAt (fun t:ℝ=>∫ω:FiveSphere,angularVariation Ts H t ω ∂sphereMeasure)
      (-π^3*(Ts⁻¹*H).trace/(2*sqrt Ts.det)) 0:=
    (actual_inverse_sqrt_det_jet Ts H hP.det_pos).congr_of_eventuallyEq J
  have E:(∫ω:FiveSphere,angularVariationPart Ts H 0 ω ∂sphereMeasure)=
      -π^3*(Ts⁻¹*H).trace/(2*sqrt Ts.det):=A.deriv.symm.trans B.deriv
  have Q:(∫ω:FiveSphere,angularVariationPart Ts H 0 ω ∂sphereMeasure)=
      -3*(∫ω:FiveSphere,delta H (fluxPoint ω)*(delta Ts (fluxPoint ω))⁻¹^4 ∂sphereMeasure):=by
    unfold angularVariationPart
    simp only [zero_smul,add_zero,mul_assoc,integral_const_mul]
  calc _=-(1/3)*(∫ω:FiveSphere,angularVariationPart Ts H 0 ω ∂sphereMeasure):=by rw [Q];ring
       _=_:=by rw [E];ring
#print axioms actual_angular_tensor_moment
end AdS5CFT4.Gauge.KKNonAbelian
