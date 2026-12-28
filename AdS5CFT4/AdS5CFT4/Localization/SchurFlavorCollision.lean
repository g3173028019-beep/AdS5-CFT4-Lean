import AdS5CFT4.Localization.SchurGasSpectrum
import AdS5CFT4.Localization.LatitudeCylinderAngular
/-! # Actual Haar-root collision control at the scalar pole
A pair of opposite roots combines the true Vandermonde factor and
the n=0 scalar denominator into |1−w|²/|1−zw|². For |w|=1 this is
uniformly bounded for z near one, even arbitrarily near collision.
The actual normalized angle product has no distinct-colour collisions
almost everywhere.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Finset Set
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.SchurFlavor
open SchurGas LatitudeCylinder
def rootRatio(z:ℝ)(w:ℂ):ℝ:=‖1-w‖^2/‖1-(z:ℂ)*w‖^2
theorem denominator_identity(z:ℝ){w:ℂ}(W:‖w‖=1):
    ‖1-(z:ℂ)*w‖^2=(1-z)^2+z*‖1-w‖^2:=by
  have H:Complex.normSq w=1:=by rw [Complex.normSq_eq_norm_sq,W,one_pow]
  simp only [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_one,Complex.normSq_mul,Complex.normSq_ofReal,H,
    map_mul,Complex.conj_ofReal,one_mul]
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring
theorem root_ratio_bound{z:ℝ}(Z:0<z)(Z1:z<1){w:ℂ}(W:‖w‖=1):
    0≤rootRatio z w ∧ rootRatio z w≤z⁻¹:=by
  refine ⟨by unfold rootRatio;positivity,?_⟩
  unfold rootRatio
  have A:0<‖1-(z:ℂ)*w‖^2:=by
    rw [denominator_identity z W]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr Z1)) (mul_nonneg Z.le (sq_nonneg _))
  apply (div_le_iff₀ A).mpr
  rw [denominator_identity z W,mul_add,←mul_assoc,inv_mul_cancel₀ Z.ne',one_mul]
  exact le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr Z.le) (sq_nonneg _))
theorem root_ratio_limit{w:ℂ}(H:w≠1):Tendsto (fun z:ℝ↦rootRatio z w) (𝓝[<] 1) (𝓝 1):=by
  have A:0<‖1-w‖^2:=sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr H.symm))
  have C:ContinuousAt (fun z:ℝ↦‖1-(z:ℂ)*w‖^2) 1:=by fun_prop
  have K:Tendsto (fun _z:ℝ↦‖1-w‖^2) (𝓝 1) (𝓝 (‖1-w‖^2)):=tendsto_const_nhds
  have D:=K.div C.tendsto (show ‖1-((1:ℝ):ℂ)*w‖^2≠0 by simpa using A.ne')
  have E:Tendsto (fun z:ℝ↦rootRatio z w) (𝓝 1) (𝓝 1):=by
    change Tendsto ((fun _z:ℝ↦‖1-w‖^2)/(fun z:ℝ↦‖1-(z:ℂ)*w‖^2)) (𝓝 1) (𝓝 1)
    simpa only [Complex.ofReal_one,one_mul,div_self A.ne'] using D
  exact E.mono_left nhdsWithin_le_nhds
def rootAngle{N:ℕ}(x:Fin N→ℝ)(i j:Fin N):ℂ:=char 1 (x i-x j)
theorem root_unit{N:ℕ}(x:Fin N→ℝ)(i j:Fin N):‖rootAngle x i j‖=1:=char_norm _ _
@[fun_prop] theorem root_cont{N:ℕ}(i j:Fin N):Continuous (fun x:Fin N→ℝ↦rootAngle x i j):=by unfold rootAngle;fun_prop
theorem root_re(x:ℝ):(char 1 x).re=Real.cos (2*π*x):=by
  unfold char
  rw [show ((1:ℤ):ℂ)*(2*(π:ℂ)*Complex.I)*(x:ℂ)=((2*π*x:ℝ):ℂ)*Complex.I by push_cast;ring,
    Complex.exp_ofReal_mul_I_re]
theorem root_not_one{N:ℕ}(x:Fin N→ℝ)(i j:Fin N)(A:x i∈Ioc (0:ℝ) 1)(B:x j∈Ioc (0:ℝ) 1)(H:x i≠x j):
    rootAngle x i j≠1:=by
  intro E
  have J:=congrArg Complex.re E
  rw [rootAngle,root_re,Complex.one_re] at J
  have P:-(2*π)<2*π*(x i-x j):=by nlinarith [A.1,A.2,B.1,B.2,pi_pos]
  have Q:2*π*(x i-x j)<2*π:=by nlinarith [A.1,A.2,B.1,B.2,pi_pos]
  have K:2*π*(x i-x j)=0:=(cos_eq_one_iff_of_lt_of_lt P Q).mp J
  exact H (by
    rcases mul_eq_zero.mp K with L|L
    · exfalso;exact (ne_of_gt (show 0<2*π by positivity)) L
    · exact sub_eq_zero.mp L)
instance circle_probability:IsProbabilityMeasure circle:=⟨circle_mass⟩
instance circle_no_atoms:NullSingletonClass circle:=by
  constructor
  intro x
  unfold circle
  rw [Measure.restrict_apply (measurableSet_singleton x)]
  exact measure_mono_null Set.inter_subset_left (measure_singleton x)
instance angles_probability(N:ℕ):IsProbabilityMeasure (angles N):=by unfold angles;infer_instance
theorem actual_angle_range{N:ℕ}(i:Fin N):∀ᵐx:Fin N→ℝ ∂angles N,x i∈Ioc (0:ℝ) 1:=by
  have A:∀ᵐt:ℝ ∂circle,t∈Ioc (0:ℝ) 1:=ae_restrict_mem measurableSet_Ioc
  have E:(angles N).map (fun x:Fin N→ℝ↦x i)=circle:=(measurePreserving_eval (fun _:Fin N↦circle) i).map_eq
  rw [←E] at A
  exact (ae_map_iff (measurable_pi_apply i).aemeasurable measurableSet_Ioc).1 A
theorem actual_distinct_angles{N:ℕ}(i j:Fin N)(H:i≠j):
    ∀ᵐx:Fin N→ℝ ∂angles N,x i≠x j:=by
  have I:iIndepFun (fun i:Fin N↦fun x:Fin N→ℝ↦x i) (angles N):=
    iIndepFun_pi (X:=fun _:Fin N↦(id:ℝ→ℝ)) (fun _↦aemeasurable_id)
  have E: (angles N).map (fun x:Fin N→ℝ↦(x i,x j))=circle.prod circle:=by
    have A:(angles N).map (fun x:Fin N→ℝ↦x i)=circle:=(measurePreserving_eval (fun _:Fin N↦circle) i).map_eq
    have B:(angles N).map (fun x:Fin N→ℝ↦x j)=circle:=(measurePreserving_eval (fun _:Fin N↦circle) j).map_eq
    rw [(I.indepFun H).map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable,A,B]
  have P:∀ᵐu:ℝ×ℝ ∂circle.prod circle,u.1≠u.2:=by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).2
    exact Eventually.of_forall (fun t↦(circle.ae_ne t).mono (fun y H↦Ne.symm H))
  rw [←E] at P
  exact (ae_map_iff ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable (measurableSet_eq_fun measurable_fst measurable_snd).compl).1 P
theorem actual_root_noncollision{N:ℕ}(i j:Fin N)(H:i≠j):
    ∀ᵐx:Fin N→ℝ ∂angles N,rootAngle x i j≠1:=by
  filter_upwards [actual_angle_range i,actual_angle_range j,actual_distinct_angles i j H] with x A B C
  exact root_not_one x i j A B C
#print axioms denominator_identity
#print axioms root_ratio_bound
#print axioms actual_root_noncollision
end AdS5CFT4.Localization.SchurFlavor
