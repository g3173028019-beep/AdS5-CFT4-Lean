import AdS5CFT4.Perturbative.MHVBoxReduction
import AdS5CFT4.Perturbative.MHVFiniteBox

/-! # Removing the Higgs regulator on the finite box

The regulated six-dimensional parameter integral converges to its independent
massless value. No interchange of limits at a null corner is postulated:
three positive dominated-convergence steps use the previously established
absolute integrability of the actual opposite-edge period. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FourCusp.Box
open Real Set MeasureTheory Filter Function
open scoped Interval Topology
set_option linter.unusedSimpArgs false

abbrev unitSet := Ioo (0:ℝ) 1
abbrev μ : Measure ℝ :=volume.restrict unitSet
theorem unit_ae : ∀ᵐ x ∂μ,x∈unitSet:=ae_restrict_mem measurableSet_Ioo
theorem unit_int (f : ℝ→ℝ) : (∫x in (0:ℝ)..1,f x)=∫ x,f x ∂μ:=by
  rw [intervalIntegral.integral_of_le (by norm_num),integral_Ioc_eq_integral_Ioo]
theorem unit_mass : μ.real univ=1:=by simp [μ,unitSet,measureReal_def,Real.volume_Ioo]

theorem positive_dct {f : ℝ→ℝ→ℝ} {b g : ℝ→ℝ} (I : Integrable b μ)
    (Me : ∀m,Measurable (f m)) (L : ∀m,0<m→∀x∈unitSet, 0≤f m x ∧ f m x≤b x)
    (T : ∀x∈unitSet,Tendsto (fun m=>f m x) (𝓝[>] 0) (𝓝 (g x))) :
    (∀m,0<m→0≤∫x,f m x ∂μ ∧ (∫x,f m x ∂μ)≤∫x,b x ∂μ) ∧
      Tendsto (fun m=>∫x,f m x ∂μ) (𝓝[>] 0) (𝓝 (∫x,g x ∂μ)) :=by
  have bound {m : ℝ} (M : 0<m) : ∀ᵐ x ∂μ, ‖f m x‖≤b x:=by
    filter_upwards [unit_ae] with x X;rw [Real.norm_eq_abs,abs_of_nonneg (L m M x X).1];exact (L m M x X).2
  constructor
  · intro m M;exact ⟨integral_nonneg_of_ae (unit_ae.mono (fun x X=>(L m M x X).1)),
      integral_mono_ae (I.mono' (Me m).aestronglyMeasurable (bound M)) I (unit_ae.mono (fun x X=>(L m M x X).2))⟩
  · apply tendsto_integral_filter_of_dominated_convergence b (Eventually.of_forall (fun m=>(Me m).aestronglyMeasurable))
      _ I (unit_ae.mono T);filter_upwards [self_mem_nhdsWithin] with m M;exact bound M

theorem disc_positive {s t x : ℝ} (S : 0<s) (T : 0<t) (X : x∈unitSet) {y : ℝ} (Y : y∈Icc 0 1) :
    0<disc s t x y:=by
  obtain ⟨x0,x1⟩:=X;obtain ⟨y0,y1⟩:=Y
  rcases lt_or_eq_of_le y1 with y1|y1
  · unfold disc;positivity
  · subst y;simp [disc];positivity

theorem row_integrable {s t x : ℝ} (S : 0<s) (T : 0<t) (X : x∈unitSet) :
    Integrable (fun y=>(disc s t x y)⁻¹) μ:=by
  have C : ContinuousOn (fun y=>(disc s t x y)⁻¹) (Icc 0 1):=by
    apply ContinuousOn.inv₀ (by unfold disc;fun_prop) (fun y Y=>(disc_positive S T X Y).ne')
  exact (C.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

theorem k_bounds {s t m r x y : ℝ} (S : 0<s) (T : 0<t) (M : 0<m) (R : r∈unitSet) (X : x∈unitSet) (Y : y∈unitSet) :
    0≤k6 s t m r x y ∧ k6 s t m r x y≤(disc s t x y)⁻¹ :=by
  have P:=disc_positive S T X (Ioo_subset_Icc_self Y)
  have F : 0<J r:=mul_pos R.1 (sub_pos.mpr R.2)
  have K:=den_pos S T M (Ioo_subset_Icc_self R) (Ioo_subset_Icc_self X) (Ioo_subset_Icc_self Y)
  unfold k6;refine ⟨(div_pos F K).le,?_⟩;rw [←one_div,div_le_div_iff₀ K P];unfold den;linarith
theorem k_limit {s t r x y : ℝ} (S : 0<s) (T : 0<t) (R : r∈unitSet) (X : x∈unitSet) (Y : y∈unitSet) :
    Tendsto (fun m=>k6 s t m r x y) (𝓝[>] 0) (𝓝 (disc s t x y)⁻¹) :=by
  have P:=disc_positive S T X (Ioo_subset_Icc_self Y)
  have F : 0<J r:=mul_pos R.1 (sub_pos.mpr R.2)
  have C : ContinuousAt (fun m : ℝ=>J r/(m+J r*disc s t x y)) 0:=by
    apply continuousAt_const.div (continuousAt_id.add continuousAt_const)
    change (0:ℝ)+J r*disc s t x y≠0;rw [zero_add];exact mul_ne_zero F.ne' P.ne'
  have V : J r/((0:ℝ)+J r*disc s t x y)=(disc s t x y)⁻¹:=by rw [zero_add];field_simp
  rw [←V];exact C.tendsto.mono_left nhdsWithin_le_nhds

def slice (f : Cubef) (r x : ℝ) :=∫y,f r x y ∂μ
def sector (f : Cubef) (r : ℝ) :=∫x,slice f r x ∂μ

theorem removal {s t c : ℝ} (S : 0<s) (T : 0<t) (f : ℝ→Cubef)
    (ME : ∀m,Measurable (pack (f m)))
    (bound : ∀ {m r x y : ℝ}, (0 < m) → (r ∈ unitSet) → (x ∈ unitSet) → (y ∈ unitSet) → 0 ≤ f m r x y ∧ f m r x y≤(disc s t x y)⁻¹)
    (point : ∀ {r x y : ℝ}, (r ∈ unitSet) → (x ∈ unitSet) → (y ∈ unitSet) → Tendsto (fun m=>f m r x y) (𝓝[>] 0) (𝓝 (c*(disc s t x y)⁻¹))) :
    Tendsto (fun m=>cube (f m)) (𝓝[>] 0) (𝓝 (c*box6zero s t)):=by
  have rowM (m : ℝ) : Measurable (Function.uncurry (slice (f m))):=
    ((ME m).stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable
  have secM (m : ℝ) : Measurable (sector (f m)):=
    ((rowM m).stronglyMeasurable.integral_prod_right (ν:=μ)).measurable
  have inr (r x : ℝ) (R : r∈unitSet) (X : x∈unitSet) :
      (∀m,0<m→0≤slice (f m) r x ∧ slice (f m) r x≤edgeBox s t x) ∧
      Tendsto (fun m=>slice (f m) r x) (𝓝[>] 0) (𝓝 (c*edgeBox s t x)):=by
    have E:=positive_dct (f:=fun m=>f m r x) (row_integrable S T X)
      (fun m=>(ME m).comp ((measurable_const (a:=(r,x))).prodMk measurable_id))
      (fun _ M _ Y=>bound M R X Y) (fun _ Y=>point R X Y)
    simpa only [slice,edgeBox,unit_int,MeasureTheory.integral_const_mul] using E
  have out (r : ℝ) (R : r∈unitSet) :
      (∀m,0<m→0≤sector (f m) r ∧ sector (f m) r≤box6zero s t) ∧
      Tendsto (fun m=>sector (f m) r) (𝓝[>] 0) (𝓝 (c*box6zero s t)):=by
    have E:=positive_dct (f:=fun m=>slice (f m) r) (finite_integrable S T)
      (fun m=>(rowM m).comp ((measurable_const (a:=r)).prodMk measurable_id))
      (fun m M x X=>(inr r x R X).1 m M) (fun x X=>(inr r x R X).2)
    simpa only [sector,box6zero,μ,unitSet,MeasureTheory.integral_const_mul] using E
  have F:=positive_dct (b:=fun _ : ℝ=>box6zero s t) (integrable_const _) (f:=fun m=>sector (f m)) secM
    (fun m M r R=>(out r R).1 m M) (fun r R=>(out r R).2)
  have E (m : ℝ) : cube (f m)=∫r,sector (f m) r ∂μ:=by simp only [cube,unit_int,sector,slice]
  simpa only [E,integral_const,unit_mass,one_smul] using F.2

theorem massive_six_limit {s t : ℝ} (S : 0<s) (T : 0<t) :
    Tendsto (I6 s t) (𝓝[>] 0) (𝓝 (box6zero s t)) :=by
  have H:=removal (c:=1) S T (k6 s t) (fun m=>by unfold pack k6 den J disc;fun_prop) (fun M R X Y=>k_bounds S T M R X Y)
     (fun R X Y=>by simpa only [one_mul] using k_limit S T R X Y)
  change Tendsto (fun m=>cube (k6 s t m)) _ _;simpa only [one_mul] using H

theorem massive_four_weight {s t : ℝ} (S : 0<s) (T : 0<t) :
    Tendsto (fun m=>m*I4 s t m) (𝓝[>] 0) (𝓝 0) :=by
  have H:=removal (c:=0) S T (fun m r x y=>m*k4 s t m r x y) (fun m=>by unfold pack k4 den J disc;fun_prop) ?_ ?_
  · simpa only [cube_mul,I4,zero_mul] using H
  · intro m r x y M R X Y
    have P:=disc_positive S T X (Ioo_subset_Icc_self Y)
    have F : 0<J r:=mul_pos R.1 (sub_pos.mpr R.2)
    have K:=den_pos S T M (Ioo_subset_Icc_self R) (Ioo_subset_Icc_self X) (Ioo_subset_Icc_self Y)
    have Z : m≤den s t m r x y:=by unfold den;linarith [mul_pos F P]
    obtain ⟨_,U⟩:=k_bounds S T M R X Y
    unfold k4;refine ⟨by positivity,le_trans ?_ U⟩;unfold k6
    rw [←mul_div_assoc,div_le_div_iff₀ (sq_pos_of_pos K) K]
    nlinarith [mul_nonneg (mul_nonneg F.le K.le) (sub_nonneg.mpr Z)]
  · intro r x y R X Y
    have P:=disc_positive S T X (Ioo_subset_Icc_self Y)
    have F : 0<J r:=mul_pos R.1 (sub_pos.mpr R.2)
    have L : Tendsto (fun m : ℝ=>m) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
    have D : Tendsto (fun m : ℝ=>m+J r*disc s t x y) (𝓝[>] 0) (𝓝 (J r*disc s t x y)):=by simpa only [zero_add] using L.add_const (J r*disc s t x y)
    have limit:=L.mul ((tendsto_const_nhds (x:=J r)).div (D.pow 2) (pow_ne_zero _ (mul_ne_zero F.ne' P.ne')))
    simpa only [k4,den,zero_mul,Pi.div_apply] using limit

end AdS5CFT4.Perturbative.FourCusp.Box
#print axioms AdS5CFT4.Perturbative.FourCusp.Box.massive_six_limit
#print axioms AdS5CFT4.Perturbative.FourCusp.Box.massive_four_weight
