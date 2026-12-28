import AdS5CFT4.Localization.BoundaryFlavorHessian
/-! Actual fixed-rank, large-flavour Hessian and the finite-N
displacement Ward readout of Waddell arXiv:2612.17536 Eq.3.43.
The Ward identification is physical input, not inferred by
differentiating any asymptotic remainder. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryFlavor
open BoundaryNeumann MassRadius
def movingS(a:ℝ)(q:ℕ):ℝ:=log (8*π^2*(width a q)^2)
def scaledMoment(N:ℕ)(a:ℝ)(q k:ℕ):ℝ:=
  physicalJ N a q k/((width a q)^(2*k)*physicalJ N a q 0)
def sourceMoment(N q:ℕ)(b:ℝ)(k:ℕ):ℝ:=(∫x:cartan N,(halfsq x)^k ∂μ N q b)/(μ N q b).real univ

theorem zero_num_pos(N:ℕ)(a:ℝ){q:ℕ}(Q:0<q):0<numerator N a q 0:=by
  have M:weylMeasure N≠0:=by
    intro E
    have H:=MassLinear.measure_one N
    rw [E,integral_zero_measure] at H
    exact (partition_pos N).ne' H.symm
  have I:=numerator_integrable N a Q 0
  unfold numerator
  simp only [pow_zero,one_mul] at I ⊢
  have P(x:cartan N):0<weight a q x:=mul_pos (roots_pos _ _ _) (matter_pos _ _ _)
  rw [integral_pos_iff_support_of_nonneg (fun x↦(P x).le) I,
      show Function.support (weight (N:=N) a q)=univ by ext x;simp [(P x).ne']]
  exact pos_iff_ne_zero.mpr (Measure.measure_univ_ne_zero.mpr M)
theorem zero_J_pos(N:ℕ){a:ℝ}(A:0<a){q:ℕ}(Q:0<q):0<physicalJ N a q 0:=by
  rw [true_dilation N A Q]
  simp only [mul_zero,pow_zero,mul_one]
  exact mul_pos (factor_pos N A Q) (zero_num_pos N a Q)
theorem moving_beta{a:ℝ}(A:0<a){q:ℕ}(Q:0<q):β (movingS a q)=((width a q)^2)⁻¹:=by
  unfold β movingS
  rw [exp_neg,exp_log (by positivity [width_pos A Q])]
  field_simp [pi_ne_zero,(width_pos A Q).ne']
theorem moving_width{a:ℝ}(A:0<a){q:ℕ}(Q:0<q):precWidth (β (movingS a q))=width a q:=by
  unfold precWidth
  rw [moving_beta A Q,inv_inv,sqrt_sq (width_pos A Q).le]
theorem part_eq(N:ℕ){a:ℝ}(A:0<a){q:ℕ}(Q:0<q):
    part N q (β (movingS a q))=physicalJ N a q 0:=by
  unfold part precRho physicalJ
  simp [moving_width A Q]
theorem source_moment(N:ℕ){a:ℝ}(A:0<a){q:ℕ}(Q:0<q)(k:ℕ):
    (β (movingS a q))^k*sourceMoment N q (β (movingS a q)) k=scaledMoment N a q k/(2:ℝ)^k:=by
  have E:(∫x:cartan N,precRho q (β (movingS a q)) x*(halfsq x)^k)=physicalJ N a q k/(2:ℝ)^k:=by
    rw [physicalJ,←integral_div]
    apply integral_congr_ae
    filter_upwards with x
    rw [halfsq_R,div_pow]
    unfold precRho
    rw [moving_width A Q]
    ring
  unfold sourceMoment
  rw [true_moment,mass_real N q (β_pos _),E,part_eq N A Q,moving_beta A Q]
  unfold scaledMoment
  field_simp [(width_pos A Q).ne',(zero_J_pos N A Q).ne']
  rw [one_div,←inv_pow,←pow_mul]
  calc
    _ = (((width a q)^(2*k))⁻¹ * (width a q)^(2*k))*physicalJ N a q k :=by ring
    _ = _ :=by rw [inv_mul_cancel₀ (pow_ne_zero _ (width_pos A Q).ne'),one_mul]

theorem hessian_moments(N:ℕ){a:ℝ}(A:0<a){q:ℕ}(Q:0<q):
    iteratedDeriv 2 (F N q) (movingS a q)=scaledMoment N a q 1/2-
      (scaledMoment N a q 2-(scaledMoment N a q 1)^2)/4:=by
  rw [actual_F2 N Q]
  have H1:β (movingS a q)*mean N q (β (movingS a q))=scaledMoment N a q 1/2:=by
    simpa [sourceMoment,mean] using source_moment N A Q 1
  have H2:(β (movingS a q))^2*sourceMoment N q (β (movingS a q)) 2=scaledMoment N a q 2/4:=by
    simpa only [show (2:ℝ)^2=4 by norm_num] using source_moment N A Q 2
  have E:(β (movingS a q))^2*variance N q (β (movingS a q))=
    (β (movingS a q))^2*sourceMoment N q (β (movingS a q)) 2-
      (β (movingS a q)*mean N q (β (movingS a q)))^2:=by
    unfold variance sourceMoment
    ring
  rw [E,H1,H2]
  ring

theorem hessian_limit(N:ℕ){a:ℝ}(A:0<a):
    Tendsto (fun q:ℕ↦iteratedDeriv 2 (F N q) (movingS a q)) atTop
      (𝓝 ((N:ℝ)^2*a^2/(2*(1+a^2)^2))):=by
  have T1:=moving_moments N A 1
  have T2:=moving_moments N A 2
  have T:=
    (T1.div_const 2).sub ((T2.sub (T1.pow 2)).div_const 4)
  have E:(precision a)⁻¹^1*step 1 ((N:ℝ)^2)/2-
      ((precision a)⁻¹^2*step 2 ((N:ℝ)^2)-((precision a)⁻¹^1*step 1 ((N:ℝ)^2))^2)/4=
      (N:ℝ)^2*a^2/(2*(1+a^2)^2):=by
    simp [step,precision]
    field_simp [show (1+a^2)≠0 from (prec_pos a).ne']
    ring
  rw [E] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with q Q
  exact (hessian_moments N A Q).symm

def CD(N q:ℕ)(s:ℝ):ℝ:=60/π^4*(color N-iteratedDeriv 2 (F N q) s)
def Ω(a:ℝ):ℝ:=(1-a^2)/(1+a^2)
theorem displacement_limit(N:ℕ){a:ℝ}(A:0<a):
    Tendsto (fun q:ℕ↦CD N q (movingS a q)) atTop
      (𝓝 (15*(N:ℝ)^2/(2*π^4)*(1+Ω a^2))):=by
  have H:=((tendsto_const_nhds (x:=color N)).sub (hessian_limit N A)).const_mul (60/π^4)
  have E:(60/π^4)*(color N-(N:ℝ)^2*a^2/(2*(1+a^2)^2))=
      15*(N:ℝ)^2/(2*π^4)*(1+Ω a^2):=by
    unfold color Ω
    field_simp [pi_ne_zero,show (1+a^2)≠0 from (prec_pos a).ne']
    ring
  rw [E] at H
  exact H
#print axioms zero_J_pos
#print axioms hessian_limit
#print axioms displacement_limit
end AdS5CFT4.Localization.BoundaryFlavor
