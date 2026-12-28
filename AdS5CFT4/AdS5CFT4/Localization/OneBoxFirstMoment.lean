import AdS5CFT4.Localization.OneBoxFirstMomentPole
import AdS5CFT4.Localization.OneBoxCollision
/-! # Absolute integrability after pairing the two Cartan tails

The first moment of the positive kernel has a genuine paired half-line
Lebesgue integral, with a bound linear in the eigenvalues. No separate
integration of the unpaired x K(x) or of divergent pole terms is used. -/
noncomputable section
open MeasureTheory Finset Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.OneBox

theorem prod_difference_bound{ι:Type*}(s:Finset ι)(f g:ι→ℝ)
    (A:∀i∈s, f i∈Set.Icc 0 1)(B:∀i∈s,g i∈Set.Icc 0 1):
    |(∏i∈s,f i)-(∏i∈s,g i)|≤∑i∈s,|f i-g i|:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | insert i s hi ih=>
    have A':∀j∈s,f j∈Set.Icc 0 1:=fun j h↦A j (mem_insert_of_mem h)
    have B':∀j∈s,g j∈Set.Icc 0 1:=fun j h↦B j (mem_insert_of_mem h)
    have F:=A i (mem_insert_self _ _)
    have P:0≤∏j∈s,g j:=prod_nonneg (fun j h↦(B' j h).1)
    have Q:∏j∈s,g j≤1:=prod_le_one₀ (fun j h↦(B' j h).1) (fun j h↦(B' j h).2)
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    calc
      |f i*(∏j∈s,f j)-g i*(∏j∈s,g j)|=
          |(f i-g i)*(∏j∈s,g j)+f i*((∏j∈s,f j)-(∏j∈s,g j))|:=by congr 1;ring
      _≤|(f i-g i)*(∏j∈s,g j)|+|f i*((∏j∈s,f j)-(∏j∈s,g j))|:=abs_add_le _ _
      _≤|f i-g i|+|(∏j∈s,f j)-(∏j∈s,g j)|:=by
        rw [abs_mul,abs_mul,abs_of_nonneg P,abs_of_nonneg F.1]
        exact add_le_add (by nlinarith [mul_le_mul_of_nonneg_left Q (abs_nonneg (f i-g i))])
          (by nlinarith [mul_le_mul_of_nonneg_right F.2 (abs_nonneg ((∏j∈s,f j)-(∏j∈s,g j)))])
      _≤_:=add_le_add le_rfl (ih A' B')

private theorem profile_difference(b x:ℝ):
    |profile (x-b)-profile (-x-b)|=
      |(1+(x-b)^2)⁻¹-(1+(x+b)^2)⁻¹|:=by
  have E:profile (-x-b)=profile (x+b):=by unfold profile;rw [show -x-b= -(x+b) by ring,neg_sq]
  rw [E,←abs_neg]
  congr 1
  rw [←profile_complement,←profile_complement]
  ring

theorem lorentz_difference_bound(b x:ℝ)(X:0≤x):
    x * |(1+(x-b)^2)⁻¹-(1+(x+b)^2)⁻¹|≤
    2* |b| * ((1+(x-b)^2)⁻¹+(1+(x+b)^2)⁻¹):=by
  let A:ℝ:=1+(x-b)^2
  let B:ℝ:=1+(x+b)^2
  have Ap:0<A:=by dsimp [A];positivity
  have Bp:0<B:=by dsimp [B];positivity
  change x * |A⁻¹-B⁻¹|≤2* |b| * (A⁻¹+B⁻¹)
  have E:A⁻¹-B⁻¹=4*x*b/(A*B):=by
    field_simp [Ap.ne',Bp.ne'];dsimp [A,B];ring
  have F:A⁻¹+B⁻¹=(A+B)/(A*B):=by field_simp [Ap.ne',Bp.ne'];ring
  rw [E,F,abs_div,abs_of_nonneg (mul_nonneg Ap.le Bp.le),abs_mul,abs_mul,abs_of_nonneg X,abs_of_nonneg (by norm_num:0≤(4:ℝ))]
  simp only [←mul_div_assoc]
  apply (div_le_div_iff_of_pos_right (mul_pos Ap Bp)).mpr
  have D:4*x^2≤2*(A+B):=by dsimp [A,B];nlinarith [sq_nonneg b]
  nlinarith [mul_le_mul_of_nonneg_right D (abs_nonneg b)]

def foldedMoment{N:ℕ}(a:Fin N→ℝ)(x:ℝ):ℝ:=x*(positiveKernel a x-positiveKernel a (-x))

def momentBound{N:ℕ}(a:Fin N→ℝ)(x:ℝ):ℝ:=
    ∑i:Fin N,2* |a i| * ((1+(x-a i)^2)⁻¹+(1+(x+a i)^2)⁻¹)

theorem folded_continuous{N:ℕ}(a:Fin N→ℝ):Continuous (foldedMoment a):=
  continuous_id.mul ((kernel_continuous a).sub ((kernel_continuous a).comp continuous_neg))

theorem moment_bound{N:ℕ}(a:Fin N→ℝ)(x:ℝ)(X:0≤x):|foldedMoment a x|≤momentBound a x:=by
  unfold foldedMoment momentBound
  rw [abs_mul,abs_of_nonneg X]
  have H:=prod_difference_bound (univ:Finset (Fin N)) (fun i↦profile (x-a i)) (fun i↦profile (-x-a i))
    (fun i _↦⟨profile_nonneg _,profile_le_one _⟩) (fun i _↦⟨profile_nonneg _,profile_le_one _⟩)
  have E:|positiveKernel a x-positiveKernel a (-x)|=
      |(∏i:Fin N,profile (x-a i))-(∏i:Fin N,profile (-x-a i))|:=by
    unfold positiveKernel
    rw [←abs_neg];congr 1;ring
  rw [E]
  calc
    x * |(∏i:Fin N,profile (x-a i))-(∏i:Fin N,profile (-x-a i))|≤
      x*∑i:Fin N,|profile (x-a i)-profile (-x-a i)|:=mul_le_mul_of_nonneg_left H X
    _≤_:=by
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      rw [profile_difference]
      exact lorentz_difference_bound (a i) x X

theorem moment_bound_integrable{N:ℕ}(a:Fin N→ℝ):Integrable (momentBound a):=by
  unfold momentBound
  refine integrable_finsetSum (s:=(univ:Finset (Fin N))) (f:=fun (i:Fin N) (x:ℝ)↦2* |a i| * ((1+(x-a i)^2)⁻¹+(1+(x+a i)^2)⁻¹)) ?_
  intro i _
  have H:(Integrable (fun x:ℝ↦(1+(x+a i)^2)⁻¹)):=by simpa [sub_neg_eq_add] using lorentz_integrable (-a i)
  exact ((lorentz_integrable (a i)).add H).const_mul (2* |a i|)

theorem folded_integrable{N:ℕ}(a:Fin N→ℝ):IntegrableOn (foldedMoment a) (Ioi 0):=by
  apply (moment_bound_integrable a).integrableOn.mono' (folded_continuous a).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact moment_bound a x (mem_Ioi.mp hx).le

def firstMoment{N:ℕ}(a:Fin N→ℝ):ℝ:=∫x in Ioi 0,foldedMoment a x

theorem first_moment_bound{N:ℕ}(a:Fin N→ℝ):|firstMoment a|≤4*Real.pi*∑i:Fin N,|a i|:=by
  unfold firstMoment
  have I:=folded_integrable a
  calc
    |∫x in Ioi (0:ℝ),foldedMoment a x|≤∫x in Ioi (0:ℝ),|foldedMoment a x|:=abs_integral_le_integral_abs
    _≤∫x in Ioi (0:ℝ),momentBound a x:=by
      apply integral_mono_ae I.abs (moment_bound_integrable a).integrableOn
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact moment_bound a x (mem_Ioi.mp hx).le
    _≤∫x:ℝ,momentBound a x:=by
      apply integral_mono_measure Measure.restrict_le_self _ (moment_bound_integrable a)
      exact Eventually.of_forall (fun x↦by unfold momentBound;positivity)
    _=_:=by
      unfold momentBound
      have A:∀i:Fin N,Integrable (fun x:ℝ↦2* |a i| * ((1+(x-a i)^2)⁻¹+(1+(x+a i)^2)⁻¹)):=by
        intro i
        have H:Integrable (fun x:ℝ↦(1+(x+a i)^2)⁻¹):=by simpa [sub_neg_eq_add] using lorentz_integrable (-a i)
        exact ((lorentz_integrable (a i)).add H).const_mul _
      rw [integral_finsetSum _ (fun i _↦A i)]
      have E:∀b:ℝ,(∫x:ℝ,(1+(x-b)^2)⁻¹+(1+(x+b)^2)⁻¹)=Real.pi+Real.pi:=by
        intro b
        have J:Integrable (fun x:ℝ↦(1+(x+b)^2)⁻¹):=by simpa only [sub_neg_eq_add] using lorentz_integrable (-b)
        have K:(∫x:ℝ,(1+(x+b)^2)⁻¹)=Real.pi:=by simpa only [sub_neg_eq_add] using lorentz_integral (-b)
        rw [integral_add (lorentz_integrable b) J,lorentz_integral,K]
      have L:∀i:Fin N,(∫x:ℝ,2* |a i| * ((1+(x-a i)^2)⁻¹+(1+(x+a i)^2)⁻¹))=2* |a i| * (Real.pi+Real.pi):=by
        intro i
        rw [integral_const_mul,E]
      simp_rw [L]
      rw [mul_sum]
      apply sum_congr rfl
      intros
      ring

theorem paired_interval{N:ℕ}(a:Fin N→ℝ)(R:ℝ):
    (∫x:ℝ in -R..R,x*positiveKernel a x)=∫x:ℝ in 0..R,foldedMoment a x:=by
  let f:ℝ→ℝ:=fun x↦x*positiveKernel a x
  have C:Continuous f:=continuous_id.mul (kernel_continuous a)
  have H:=intervalIntegral.integral_add_adjacent_intervals (C.intervalIntegrable (μ:=volume) (-R) 0) (C.intervalIntegrable (μ:=volume) 0 R)
  change (∫x in -R..R,f x)=_
  rw [←H]
  have E:(∫x in -R..0,f x)=∫x in 0..R,f (-x):=by
    simpa using (intervalIntegral.integral_comp_neg (f:=f) (a:=0) (b:=R)).symm
  have J:IntervalIntegrable (fun x:ℝ↦f (-x)) volume 0 R:=(C.comp continuous_neg).intervalIntegrable 0 R
  rw [E,←intervalIntegral.integral_add J (C.intervalIntegrable (μ:=volume) 0 R)]
  apply intervalIntegral.integral_congr
  intro x _
  unfold f foldedMoment
  ring

theorem first_moment_eq_marked{N:ℕ}(a:Fin N→ℝ)(A:Function.Injective a):
    firstMoment a=Real.pi*∑i:Fin N,(markedTerm a i).re:=by
  have H:=intervalIntegral_tendsto_integral_Ioi (0:ℝ) (folded_integrable a) tendsto_id
  have E:=first_moment_cutoff a A
  simp_rw [paired_interval a] at E
  exact tendsto_nhds_unique H E

#print axioms first_moment_bound
#print axioms first_moment_eq_marked
end AdS5CFT4.Localization.OneBox
