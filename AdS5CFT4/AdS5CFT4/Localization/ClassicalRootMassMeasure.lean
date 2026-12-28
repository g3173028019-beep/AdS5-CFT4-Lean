import AdS5CFT4.Localization.OrientifoldWilson
import AdS5CFT4.Localization.MassRadius
import AdS5CFT4.Localization.MassLinear
/-! # Actual B/C/D Gaussian-Weyl measure for the S⁴ mass response
DGW arXiv:2202.05784 Appendix B.2 (B.10,B.12,B.14).
The parity weight e=0 (D), e=1 (B/C) is the genuine squared
root-product Gaussian measure. The C long-root normalization
contributes a common physical 4^N constant which cancels against
its own partition normalization. All original radial moments and
linear exponential envelopes are controlled without assuming a
compact eigenvalue domain. -/
open Real MeasureTheory Finset Matrix Filter
open scoped ENNReal
noncomputable section
namespace AdS5CFT4.Localization.ClassicalRootMass
open OrientifoldHermiteParity SelectedHermiteIntegral OrientifoldWilson MassRadius MassLinear

def rootMeasure(N e:ℕ):Measure (cartan N):=
  (gaussianCartan N).withDensity (fun x↦ENNReal.ofReal (parityWeyl e x))

def rootPartition(N e:ℕ):ℝ:=weightedPartition (parityWeyl e :cartan N→ℝ)

theorem parity_nonneg{N:ℕ}(e:ℕ)(x:cartan N):0≤parityWeyl e x:=by
  unfold parityWeyl
  exact mul_nonneg (sq_nonneg _) (prod_nonneg (fun i _↦by rw [pow_mul];exact pow_nonneg (sq_nonneg _) _))
theorem parity_meas(N e:ℕ):Measurable (parityWeyl e :cartan N→ℝ):=by
  unfold parityWeyl
  simp_rw [Matrix.det_vandermonde]
  fun_prop

theorem measured_root{N e:ℕ}(f:cartan N→ℝ):
    ∫x,f x ∂rootMeasure N e=∫x,parityWeyl e x*f x ∂gaussianCartan N:=by
  rw [rootMeasure,integral_withDensity_eq_integral_toReal_smul (f:=fun x:cartan N↦ENNReal.ofReal (parityWeyl e x))
    ((ENNReal.measurable_ofReal.comp (parity_meas N e))) (by simp)]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x↦by simp [ENNReal.toReal_ofReal (parity_nonneg e x),smul_eq_mul])

theorem root_integrability{N e:ℕ}(f:cartan N→ℝ):
    Integrable f (rootMeasure N e)↔Integrable (fun x↦parityWeyl e x*f x) (gaussianCartan N):=by
  rw [rootMeasure,integrable_withDensity_iff_integrable_smul₀' (f:=fun x:cartan N↦ENNReal.ofReal (parityWeyl e x))
    (ENNReal.measurable_ofReal.comp (parity_meas N e)).aemeasurable (by simp)]
  simp only [ENNReal.toReal_ofReal (parity_nonneg e _),smul_eq_mul]

theorem part_exact(N e:ℕ)(E:e≤1):rootPartition N e=part (chosen e N):=by
  unfold rootPartition
  rw [←show weight (chosen e N)=parityWeyl e from funext (measure_weight e E),weight_partition]
theorem part_pos(N e:ℕ)(E:e≤1):0<rootPartition N e:=by
  rw [ClassicalRootMass.part_exact N e E]
  exact part_positive _ (chosen_injective e N)

theorem measure_mass(N e:ℕ):(∫_x:cartan N,(1:ℝ) ∂rootMeasure N e)=rootPartition N e:=by
  rw [measured_root];simp [rootPartition,weightedPartition]

def parityIndex{N:ℕ}(e:ℕ)(p q:Equiv.Perm (Fin N))(i:Fin N):ℕ:=2*index p q i+2*e
def colorDim(N e:ℕ):ℝ:=(N:ℝ)*(2*N-1+2*e)

theorem parity_expanded{N:ℕ}(e:ℕ)(x:cartan N):
    parityWeyl e x=∑p:Equiv.Perm (Fin N),∑q,eps p*eps q*mon (parityIndex e p q) x:=by
  unfold parityWeyl
  change weylWeight (fun i:Fin N↦(x i)^2)*(∏i,x i^(2*e))=_
  rw [MassRadius.expanded]
  simp_rw [sum_mul]
  apply sum_congr rfl;intro p _
  apply sum_congr rfl;intro q _
  have A:mon (index p q) (fun i:Fin N↦(x i)^2)*(∏i,x i^(2*e))=mon (parityIndex e p q) x:=by
    unfold mon parityIndex
    rw [←prod_mul_distrib]
    apply prod_congr rfl;intro i _
    simp [pow_add,pow_mul]
  rw [mul_assoc,A]

theorem index_dim{N:ℕ}(e:ℕ)(p q:Equiv.Perm (Fin N)):coeff (parityIndex e p q)=colorDim N e:=by
  have H:=index_size p q
  unfold coeff parityIndex colorDim
  push_cast
  simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold coeff at H
  nlinarith only [H]

theorem radial_int(N e k:ℕ):Integrable (fun x:cartan N↦(R x)^k) (rootMeasure N e):=by
  rw [root_integrability]
  have A(x:cartan N):parityWeyl e x*(R x)^k=
      ∑p:Equiv.Perm (Fin N),∑q,eps p*eps q*((R x)^k*mon (parityIndex e p q) x):=by
    rw [parity_expanded]
    simp_rw [sum_mul]
    apply sum_congr rfl;intro p _
    apply sum_congr rfl;intro q _;ring
  simp_rw [A]
  exact integrable_finsetSum _ (fun p _↦integrable_finsetSum _ (fun q _↦(imon (parityIndex e p q) k).const_mul _))

theorem radial_measured(N e k:ℕ):
    (∫x:cartan N,(R x)^k ∂rootMeasure N e)=step k (colorDim N e)*rootPartition N e:=by
  rw [←measure_mass N e,measured_root,measured_root]
  have A(x:cartan N):parityWeyl e x*(R x)^k=
      ∑p:Equiv.Perm (Fin N),∑q,eps p*eps q*((R x)^k*mon (parityIndex e p q) x):=by
    rw [parity_expanded]
    simp_rw [sum_mul]
    apply sum_congr rfl;intro p _
    apply sum_congr rfl;intro q _;ring
  simp_rw [A,mul_one,parity_expanded]
  rw [integral_finsetSum _ (fun p _↦integrable_finsetSum _ (fun q _↦(imon (parityIndex e p q) k).const_mul _)),
    integral_finsetSum _ (fun p _↦integrable_finsetSum _ (fun q _↦(show Integrable (mon (parityIndex e p q)) (gaussianCartan N) by simpa using imon (parityIndex e p q) 0).const_mul _)),mul_sum]
  apply sum_congr rfl;intro p _
  rw [integral_finsetSum _ (fun q _↦(imon (parityIndex e p q) k).const_mul _),
    integral_finsetSum _ (fun q _↦(show Integrable (mon (parityIndex e p q)) (gaussianCartan N) by simpa using imon (parityIndex e p q) 0).const_mul _),mul_sum]
  apply sum_congr rfl;intro q _
  rw [integral_const_mul,mon_radial,index_dim,integral_const_mul]
  ring

theorem radial_second(N e:ℕ)(E:e≤1):
    (∫x:cartan N,R x ∂rootMeasure N e)/rootPartition N e=colorDim N e:=by
  have A:=radial_measured N e 1
  simp only [pow_one,step,mul_one] at A
  rw [A,mul_div_cancel_right₀ _ (part_pos N e E).ne']

theorem finite_exp{N e:ℕ}(E:e≤1)(h:cartan N):
    Integrable (fun x↦Real.exp (lin h x)) (rootMeasure N e):=by
  rw [root_integrability]
  apply (source_integrable (chosen e N) h).congr
  exact Eventually.of_forall (fun x↦by simp [sourceW,measure_weight e E,lin,Real.exp_sum])

theorem size_exp_root(N e:ℕ)(E:e≤1)(D:ℝ):
    Integrable (fun x↦Real.exp (D*size x)) (rootMeasure N e):=by
  let h:=fun b:Fin N→Bool=>fun i↦if b i then D else -D
  have I:=integrable_finsetSum univ (fun b _↦finite_exp E (h b))
  apply I.mono' (Continuous.aestronglyMeasurable (by unfold size;fun_prop))
  filter_upwards with x
  let b:Fin N→Bool:=fun i↦decide (0≤x i)
  have Z:lin (h b) x=D*size x:=by
    unfold lin size
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases K:0≤x i
    · simp [h,b,K,abs_of_nonneg K]
    · simp [h,b,K,abs_of_neg (lt_of_not_ge K)]
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),←Z]
  exact single_le_sum (fun _ _↦(Real.exp_pos _).le) (mem_univ b)

#print axioms radial_measured
#print axioms size_exp_root
end AdS5CFT4.Localization.ClassicalRootMass
