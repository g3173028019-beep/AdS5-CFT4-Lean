import AdS5CFT4.Perturbative.EuclideanCuspPrimitive
/-! True simultaneous logarithmic radial cutoffs: T,S∈[0,L].
Evaluate the inner actual interval integral and use a bounded
unit-interval dominated-convergence argument on the remaining
primitive difference, avoiding unsupported interchange of
a UV limit and a divergent two-ray integral. -/
noncomputable section
namespace AdS5CFT4.Perturbative.EuclideanCusp
open Real Set Filter MeasureTheory
open scoped Topology Interval

def squareCut(φ L:ℝ):ℝ:=∫ T in 0..L,∫ S in 0..L,density φ (T-S)

theorem innerCut(φ T L:ℝ)(P:0<φ)(Q:φ<π):
    (∫ S in 0..L,density φ (T-S))=primitive φ T-primitive φ (T-L):=by
  rw [intervalIntegral.integral_comp_sub_left]
  simp only [sub_zero]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _=>primitive_jet φ x P Q) ((density_cont φ P Q).intervalIntegrable _ _)

def unitCut(φ L z:ℝ):ℝ:=primitive φ (z*L)-primitive φ (z*L-L)

theorem square_unit(φ L:ℝ)(P:0<φ)(Q:φ<π)(H:0<L):
    squareCut φ L / L=∫ z in Ioo 0 1,unitCut φ L z:=by
  unfold squareCut unitCut
  simp_rw [innerCut φ _ L P Q]
  rw [show (fun z=>primitive φ (z*L)-primitive φ (z*L-L))=
    (fun z=>(fun y=>primitive φ y-primitive φ (y-L)) (z*L)) by rfl,
    ←integral_Ioc_eq_integral_Ioo,
    ←intervalIntegral.integral_of_le (by norm_num: (0:ℝ)≤1)]
  have E:=intervalIntegral.integral_comp_mul_right (a:=(0:ℝ)) (b:=1)
      (fun y=>primitive φ y-primitive φ (y-L)) H.ne'
  simp only [zero_mul,one_mul,smul_eq_mul] at E
  rw [E]
  ring

theorem unitCut_limit(φ z:ℝ)(P:0<φ)(Q:φ<π)(Z:z∈Ioo 0 1):
    Tendsto (fun L=>unitCut φ L z) atTop (𝓝 (φ/sin φ)):=by
  have A:Tendsto (fun L:ℝ=>z*L) atTop atTop:=tendsto_const_mul_atTop_of_pos Z.1 |>.2 tendsto_id
  have B:Tendsto (fun L:ℝ=>z*L-L) atTop atBot:=by
    have H:= (tendsto_const_mul_atBot_of_neg (show z-1<0 by linarith [Z.2])).2 tendsto_id
    convert H using 1
    funext L;simp only [id_eq];ring
  have H:=((primitive_atTop φ P Q).comp A).sub ((primitive_atBot φ P Q).comp B)
  rw [show (π/2)/sin φ-(π/2-φ)/sin φ=φ/sin φ by ring] at H
  exact H

theorem unitCut_bound(φ L z:ℝ)(P:0<φ)(Q:φ<π):
    ‖unitCut φ L z‖≤π/sin φ:=by
  rw [Real.norm_eq_abs]
  unfold unitCut
  calc
    _≤|primitive φ (z*L)|+|primitive φ (z*L-L)|:=by simpa using abs_sub_le (primitive φ (z*L)) 0 (primitive φ (z*L-L))
    _≤π/(2*sin φ)+π/(2*sin φ):=add_le_add (primitive_uniform _ _ P Q) (primitive_uniform _ _ P Q)
    _=_:=by ring

theorem unitCut_cont(φ L:ℝ)(P:0<φ)(Q:φ<π):Continuous (unitCut φ L):=by
  have H:Continuous (primitive φ):=(show Differentiable ℝ (primitive φ) from fun x=>(primitive_jet φ x P Q).differentiableAt).continuous
  exact (H.comp (continuous_id.mul continuous_const)).sub (H.comp ((continuous_id.mul continuous_const).sub continuous_const))

theorem square_log_limit(φ:ℝ)(P:0<φ)(Q:φ<π):
    Tendsto (fun L=>squareCut φ L/L) atTop (𝓝 (φ/sin φ)):=by
  let μ:=volume.restrict (Ioo (0:ℝ) 1)
  have M:μ univ=1:=by simp [μ,Real.volume_Ioo]
  have I:Integrable (fun _ : ℝ=>π/sin φ) μ:=integrable_const (π/sin φ)
  have D:=tendsto_integral_filter_of_dominated_convergence
    (μ:=μ) (F:=fun L:ℝ=>unitCut φ L) (f:=fun _=>φ/sin φ)
    (fun _=>π/sin φ)
    (Eventually.of_forall (fun L=>(unitCut_cont φ L P Q).aestronglyMeasurable))
    (Eventually.of_forall (fun L=>Eventually.of_forall (fun z=>unitCut_bound φ L z P Q)))
    I
    (by
      change ∀ᵐ z ∂(volume.restrict (Ioo (0:ℝ) 1)),_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with z Z
      exact unitCut_limit φ z P Q Z)
  have C:(∫ _ : ℝ,φ/sin φ ∂μ)=φ/sin φ:=by simp [integral_const,measureReal_def,M]
  rw [C] at D
  apply D.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L H
  exact (square_unit φ L P Q H).symm

/-- Original finite-color Feynman-gauge ray exchange coefficient;
the source one-loop propagators and normalization of log W are inputs. -/
def cuspCut(g2 CR φ θ L:ℝ):ℝ:=g2*CR/(4*π^2)*
    (∫ T in 0..L,∫ S in 0..L,
      (dot tangentL (tangentR φ)-dot (pol 0) (pol θ))*exp T*exp S/
        CuspLadder.distanceSq φ T S)

theorem actual_cusp_oneLoop(g2 CR φ θ:ℝ)(P:0<φ)(Q:φ<π):
    Tendsto (fun L=>cuspCut g2 CR φ θ L/L) atTop
      (𝓝 (g2*CR/(4*π^2)*(cos φ-cos θ)*(φ/sin φ))) :=by
  have H:=(square_log_limit φ P Q).const_mul (g2*CR/(4*π^2)*(cos φ-cos θ))
  convert H using 1
  funext L
  unfold cuspCut squareCut
  simp_rw [actual_exchange φ θ _ _ P Q,intervalIntegral.integral_const_mul]
  ring

#print axioms square_log_limit
#print axioms actual_cusp_oneLoop
end AdS5CFT4.Perturbative.EuclideanCusp
