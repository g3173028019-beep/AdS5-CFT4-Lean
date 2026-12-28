import AdS5CFT4.Localization.MassStrongLogLimit
import AdS5CFT4.SUSY.FourthMassSphere
/-! The actual zero-instanton fourth mass derivative at fixed rank.
The divergent common second-derivative shift cancels from the
connected variance exactly at every scale. The fourth insertion
itself has a finite neutral Cartan limit. No claim about the full
strong-coupling sphere including instantons. -/
noncomputable section
open Real Filter Set MeasureTheory Finset
open scoped Topology
namespace AdS5CFT4.Localization.MassStrongCurvature
open MassKernel MassCurvature MassAction MassHessian
open AdS5CFT4.SUSY.SphereFourth

def commonShift(N:ℕ)(s:ℝ):ℝ:=((N:ℝ)^2-(N:ℝ))*kernel s
theorem root_relative_plain{N:ℕ}(s:ℝ)(x:cartan N)(p:Fin N×Fin N):
    relativePair s x p=kernel (s*(x p.1-x p.2))-(kernel s-(if p.1=p.2 then kernel s else 0)):=by
  by_cases E:p.1=p.2
  · simp [relativePair,E]
  · simp [relativePair,E]

theorem centered_exact{N:ℕ}(s:ℝ)(x:cartan N):
    MassAction.insert s x=centeredInsertion s x+commonShift N s:=by
  unfold centeredInsertion MassAction.insert commonShift gap
  simp only [root_relative_plain,sum_sub_distrib,Fintype.sum_prod_type,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have H:(∑i:Fin N,∑j:Fin N,if i=j then kernel s else 0)=(N:ℝ)*kernel s:=by simp [sum_ite_eq',nsmul_eq_mul]
  rw [H]
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  ring

theorem integral_constant(N:ℕ)(c:ℝ):(∫_:cartan N,c ∂weylMeasure N)=c*partition N:=by
  rw [←MassLinear.measure_one N,←integral_const_mul]
  simp
theorem mean_shift{N:ℕ}(f:cartan N→ℝ)(c:ℝ)(I:Integrable f (weylMeasure N)):
    (∫x,(f x+c) ∂weylMeasure N)/partition N=(∫x,f x ∂weylMeasure N)/partition N+c:=by
  rw [integral_add I (mass_constant_integrable N c),integral_constant]
  field_simp [(partition_pos N).ne']
theorem variance_shift{N:ℕ}(f:cartan N→ℝ)(c:ℝ)(I:Integrable f (weylMeasure N))
    (J:Integrable (fun x=>f x^2) (weylMeasure N)):
    normVariance N (fun x=>f x+c)=normVariance N f:=by
  unfold normVariance
  rw [mean_shift f c I]
  have E:(fun x=>(f x+c)^2)=(fun x=>f x^2+2*c*f x+c^2):=by funext x;ring
  have H1:(∫x:cartan N,f x^2+2*c*f x+c^2 ∂weylMeasure N)=
      (∫x:cartan N,f x^2+2*c*f x ∂weylMeasure N)+∫_:cartan N,c^2 ∂weylMeasure N :=
    integral_add (J.add (I.const_mul (2*c))) (mass_constant_integrable N (c^2))
  have H2:(∫x:cartan N,f x^2+2*c*f x ∂weylMeasure N)=
      (∫x:cartan N,f x^2 ∂weylMeasure N)+∫x:cartan N,2*c*f x ∂weylMeasure N :=
    integral_add J (I.const_mul (2*c))
  rw [E,H1,H2,integral_const_mul,integral_constant]
  field_simp [(partition_pos N).ne']
  ring

theorem actual_variance_shift(N:ℕ)(s:ℝ):
    normVariance N (MassAction.insert s)=normVariance N (centeredInsertion s):=by
  rw [show (MassAction.insert s : cartan N→ℝ)=(fun x=>centeredInsertion s x+commonShift N s) from funext (centered_exact s)]
  exact variance_shift _ _ (relative_integrable N s) (relative_square_integrable N s)

theorem fourth_integrable(N:ℕ)(s:ℝ):Integrable (fun x:cartan N=>L4 s x 0) (weylMeasure N):=by
  apply Integrable.mono' (mass_constant_integrable N (bound N))
  · have H(i j:Fin N):Measurable (fun x:cartan N=>K2 (gap s x i j+0)):=
      meas_k2.comp (show Measurable (fun x:cartan N=>gap s x i j+0) by unfold gap;fun_prop)
    have M:Measurable (fun x:cartan N=>∑i:Fin N,∑j:Fin N,K2 (gap s x i j+0)):=
      Finset.measurable_sum _ (fun i _=>Finset.measurable_sum _ (fun j _=>H i j))
    exact (measurable_const.add M).aestronglyMeasurable
  · exact Eventually.of_forall (fun x=>four_bound s x 0)

theorem fourth_point(N:ℕ){x:cartan N}(H:Function.Injective x):
    Tendsto (fun s:ℝ=>L4 s x 0) atTop (𝓝 (((N:ℝ)-1)*K2 0)):=by
  have E:(∑i:Fin N,∑j:Fin N,if i=j then K2 0 else 0)=(N:ℝ)*K2 0:=by simp [sum_ite_eq',nsmul_eq_mul]
  have J:Tendsto (fun s:ℝ=>∑i:Fin N,∑j:Fin N,K2 (s*(x i-x j))) atTop
      (𝓝 (∑i:Fin N,∑j:Fin N,if i=j then K2 0 else 0)):=by
    apply tendsto_finsetSum;intro i _
    apply tendsto_finsetSum;intro j _
    by_cases e:i=j
    · subst j;simp [tendsto_const_nhds]
    · simpa [e] using fourth_gap_strong _ (sub_ne_zero.mpr (fun J=>e (H J)))
  rw [E] at J
  have T:=J.const_add (-K2 0)
  convert T using 1
  · funext s;simp [L4,gap]
  · ring

theorem fourth_mean_limit(N:ℕ):
    Tendsto (fun s:ℝ=>(∫x:cartan N,L4 s x 0 ∂weylMeasure N)/partition N) atTop
      (𝓝 (((N:ℝ)-1)*K2 0)):=by
  have H:Tendsto (fun s:ℝ=>∫x:cartan N,L4 s x 0 ∂weylMeasure N) atTop
      (𝓝 (∫_:cartan N,((N:ℝ)-1)*K2 0 ∂weylMeasure N)):=by
    apply tendsto_integral_filter_of_dominated_convergence (fun _:cartan N=>bound N)
    · exact Eventually.of_forall (fun s=>(fourth_integrable N s).aestronglyMeasurable)
    · exact Eventually.of_forall (fun s=>Eventually.of_forall (fun x=>four_bound s x 0))
    · exact mass_constant_integrable N _
    · exact (regular_weyl N).mono (fun x H=>fourth_point N H)
  rw [integral_constant] at H
  simpa only [mul_div_cancel_right₀ _ (partition_pos N).ne'] using H.div_const (partition N)

theorem actual_W_decomposition(N:ℕ)(s:ℝ):
    W N s=(∫x:cartan N,L4 s x 0 ∂weylMeasure N)/partition N+
      3*normVariance N (centeredInsertion s):=by
  have F:(MassAction.insert s:cartan N→ℝ)=(fun x=>centeredInsertion s x+commonShift N s):=funext (centered_exact s)
  have J:Integrable (fun x:cartan N=>MassAction.insert s x^2) (weylMeasure N):=by
    simp_rw [F]
    have E:(fun x:cartan N=>(centeredInsertion s x+commonShift N s)^2)=
      (fun x=>centeredInsertion s x^2+2*commonShift N s*centeredInsertion s x+(commonShift N s)^2):=by
      funext x;ring
    rw [E]
    exact ((relative_square_integrable N s).add ((relative_integrable N s).const_mul _)).add
      (mass_constant_integrable N _)
  rw [actual,z₄,response,←actual_variance_shift N s,normVariance]
  have B:(∫x:cartan N,3*MassAction.insert s x^2+L4 s x 0 ∂weylMeasure N)=
      (∫x:cartan N,3*MassAction.insert s x^2 ∂weylMeasure N)+∫x:cartan N,L4 s x 0 ∂weylMeasure N :=
      integral_add (J.const_mul 3) (fourth_integrable N s)
  rw [B,integral_const_mul]
  ring

theorem actual_zero_sector_fourth_strong(N:ℕ):
    Tendsto (W N) atTop (𝓝 (12*((N:ℝ)-1)*moment 3+3*normVariance N (logInsertion (N:=N)))):=by
  have H:=(fourth_mean_limit N).add ((centered_variance_limit N).const_mul 3)
  rw [fourth_zero] at H
  convert H using 1
  · funext s;exact actual_W_decomposition N s
  · ring

#print axioms actual_variance_shift
#print axioms fourth_mean_limit
#print axioms actual_zero_sector_fourth_strong
end AdS5CFT4.Localization.MassStrongCurvature
