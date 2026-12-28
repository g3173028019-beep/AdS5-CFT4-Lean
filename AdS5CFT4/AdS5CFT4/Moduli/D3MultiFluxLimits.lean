import AdS5CFT4.Moduli.D3MultiFluxKernels
/-! Genuine magnetic flux limits on shrinking spheres around one
selected separated stack, and on the expanding outer sphere in
the decoupled multicentre solution. Uniform separation yields
an explicit constant dominating angular function, so we keep the
actual S5 measure and derivative integral in both limits. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi
open Filter Set Finset Metric MeasureTheory
open scoped Topology BigOperators
local instance : IsFiniteMeasure sphereMeasure:=
  inferInstanceAs (IsFiniteMeasure ((volume : Measure D3Transverse).toSphere))

private theorem finite_tendsto {α:Type*}{l:Filter ℝ}(s:Finset α)(f:α→ℝ→ℝ)(g:α→ℝ)
    (h:∀a∈s,Tendsto (f a) l (𝓝 (g a))):
    Tendsto (fun t=>∑a∈s,f a t) l (𝓝 (∑a∈s,g a)):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp only [sum_empty];exact tendsto_const_nhds
  | @insert a s hs ih=>
    simp only [sum_insert hs]
    exact (h a (mem_insert_self _ _)).add (ih (fun b hb=>h b (mem_insert_of_mem hb)))

private theorem finite_measurable {α:Type*}(s:Finset α)(f:α→FiveSphere→ℝ)
    (h:∀a∈s,Measurable (f a)):Measurable (fun ω=>∑a∈s,f a ω):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp only [sum_empty];exact measurable_const
  | @insert a s hs ih=>
    simp only [sum_insert hs]
    exact (h a (mem_insert_self _ _)).add (ih (fun b hb=>h b (mem_insert_of_mem hb)))

theorem actual_multidir {K:ℕ}(h:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)
    (x v:D3Transverse)(reg:∀a,x≠P a):
    HasDerivAt (fun t:ℝ=>multiWarp h P Q (x+t • v))
      (∑a:Fin K,(-4*Q a)*transverseDot (x-P a) v/(transverseSq (x-P a))^3) 0:=by
  have term(a:Fin K):HasDerivAt (fun t:ℝ=>radialH 0 (Q a) (x-P a+t • v))
      ((-4*Q a)*transverseDot (x-P a) v/(transverseSq (x-P a))^3) 0:=
    radialH_directional 0 (Q a) (sub_ne_zero.mpr (reg a)) v
  convert (HasDerivAt.fun_sum (u:=univ) (fun a _=>term a)).const_add h using 1
  funext t
  unfold multiWarp radialH
  simp only [zero_add,transverseSq_norm,←pow_mul]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [show x+t • v-P a=x-P a+t • v by abel]

def fluxAround {K:ℕ}(gs h:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(p:D3Transverse)(r:ℝ):ℝ:=
    ∫ω:FiveSphere,(-r^5/gs)*deriv (fun t:ℝ=>multiWarp h P Q (p+r • (ω:D3Transverse)+t • (ω:D3Transverse))) 0
      ∂sphereMeasure

theorem actual_flux_read {K:ℕ}(gs h:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(p:D3Transverse)(r:ℝ)
    (reg:∀(ω:FiveSphere)(a:Fin K),p+r • (ω:D3Transverse)≠P a):
    fluxAround gs h P Q p r=
      ∫ω:FiveSphere,∑a:Fin K,r^5*angularKernel gs (Q a) (p+r • (ω:D3Transverse)-P a) ω
        ∂sphereMeasure:=by
  unfold fluxAround
  apply integral_congr_ae
  filter_upwards [] with ω
  rw [(actual_multidir h P Q (p+r • (ω:D3Transverse)) (ω:D3Transverse) (reg ω)).deriv,mul_sum]
  apply sum_congr rfl;intro a _
  rw [transverseDot_inner,transverseSq_norm,←pow_mul]
  unfold angularKernel
  norm_num
  ring

def nearNorm {K:ℕ}(gs:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(j:Fin K)(e:ℝ)(ω:FiveSphere):ℝ:=
    ∑a:Fin K,if a=j then 4*Q j/gs else nearCross gs (Q a) (P j-P a) e ω
def farNorm {K:ℕ}(gs:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(e:ℝ)(ω:FiveSphere):ℝ:=
    ∑a:Fin K,farCross gs (Q a) (P a) e ω

theorem near_eventual {K:ℕ}(P:Fin K→D3Transverse)(j:Fin K)(sep:Function.Injective P):
    ∀ᶠ e in 𝓝[>](0:ℝ),∀a:Fin K,a≠j→e≤‖P j-P a‖/2:=by
  apply Filter.eventually_all.mpr
  intro a
  by_cases h:a=j
  · exact Filter.Eventually.of_forall (fun e n=>False.elim (n h))
  · have p:0<‖P j-P a‖/2:=div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (fun v=>h (sep v).symm))) (by norm_num)
    filter_upwards [(eventually_lt_nhds p).filter_mono nhdsWithin_le_nhds] with e he _
    exact he.le

theorem far_eventual {K:ℕ}(P:Fin K→D3Transverse):
    ∀ᶠ e in 𝓝[>](0:ℝ),∀a:Fin K,e≤1/(2*(1+‖P a‖)):=by
  apply Filter.eventually_all.mpr
  intro a
  have hp:0<1/(2*(1+‖P a‖)):=by positivity
  exact ((eventually_lt_nhds hp).filter_mono nhdsWithin_le_nhds).mono fun _ h=>h.le

theorem near_norm_bound {K:ℕ}(gs:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(j:Fin K)
    (sep:Function.Injective P){e:ℝ}(ep:0<e)(small:∀a:Fin K,a≠j→e≤‖P j-P a‖/2)(ω:FiveSphere):
    |nearNorm gs P Q j e ω|≤∑a:Fin K,|4*Q a/gs|:=by
  unfold nearNorm
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro a _
  by_cases h:a=j
  · subst a;simp
  · rw [if_neg h]
    exact near_bound gs (Q a) (sub_ne_zero.mpr (fun v=>h (sep v).symm)) ep (small a h) ω

theorem far_norm_bound {K:ℕ}(gs:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)
    {e:ℝ}(ep:0<e)(small:∀a:Fin K,e≤1/(2*(1+‖P a‖)))(ω:FiveSphere):
    |farNorm gs P Q e ω|≤∑a:Fin K,32*|4*Q a/gs|:=by
  unfold farNorm
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro a _
  exact far_bound gs (Q a) (P a) ep (small a) ω

theorem near_actual_reg {K:ℕ}(P:Fin K→D3Transverse)(j:Fin K)(sep:Function.Injective P)
    {e:ℝ}(ep:0<e)(small:∀a:Fin K,a≠j→e≤‖P j-P a‖/2)(ω:FiveSphere)(a:Fin K):
    P j+e • (ω:D3Transverse)≠P a:=by
  apply sub_ne_zero.mp
  rw [show P j+e • (ω:D3Transverse)-P a=P j-P a+e • (ω:D3Transverse) by abel]
  by_cases h:a=j
  · subst a
    rw [sub_self,zero_add]
    apply smul_ne_zero ep.ne'
    exact norm_pos_iff.mp (by rw [norm_eq_of_mem_sphere];norm_num)
  · have d:P j-P a≠0:=sub_ne_zero.mpr (fun v=>h (sep v).symm)
    have hp:0<‖P j-P a‖/2:=div_pos (norm_pos_iff.mpr d) (by norm_num)
    exact norm_pos_iff.mp (hp.trans_le (near_distance _ ep.le (small a h) ω))

theorem far_actual_reg {K:ℕ}(P:Fin K→D3Transverse)
    {e:ℝ}(ep:0<e)(small:∀a:Fin K,e≤1/(2*(1+‖P a‖)))(ω:FiveSphere)(a:Fin K):
    0+e⁻¹ • (ω:D3Transverse)≠P a:=by
  apply sub_ne_zero.mp
  rw [zero_add,show e⁻¹ • (ω:D3Transverse)-P a=e⁻¹ • ((ω:D3Transverse)-e • P a) by
    rw [smul_sub,smul_smul,inv_mul_cancel₀ ep.ne',one_smul]]
  exact smul_ne_zero (inv_ne_zero ep.ne') (norm_pos_iff.mp ((by norm_num:0<(1/2:ℝ)).trans_le (far_distance (P a) ep.le (small a) ω)))

theorem near_flux_limit {K:ℕ}(gs h:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(j:Fin K)
    (sep:Function.Injective P):
    Tendsto (fun e:ℝ=>fluxAround gs h P Q (P j) e) (𝓝[>]0) (𝓝 (4*Real.pi^3/gs*Q j)):=by
  have lim:Tendsto (fun e:ℝ=>∫ω:FiveSphere,nearNorm gs P Q j e ω ∂sphereMeasure)
      (𝓝[>]0) (𝓝 (∫_:FiveSphere,4*Q j/gs ∂sphereMeasure)):=by
    apply tendsto_integral_filter_of_dominated_convergence (fun _=>∑a:Fin K,|4*Q a/gs|)
    · exact Filter.Eventually.of_forall fun e=>(finite_measurable univ _ (fun a _=>by
        by_cases h:a=j
        · simp only [if_pos h];exact measurable_const
        · simp only [if_neg h];unfold nearCross
          exact measurable_const.mul (kernel_measurable gs (Q a) _ (by fun_prop)))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin,near_eventual P j sep] with e ep he
      exact Filter.Eventually.of_forall fun ω=>by simpa [Real.norm_eq_abs] using near_norm_bound gs P Q j sep ep he ω
    · exact integrable_const _
    · apply Filter.Eventually.of_forall
      intro ω
      have e:=finite_tendsto (l:=𝓝[>] (0:ℝ)) univ (fun a e=>if a=j then 4*Q j/gs else nearCross gs (Q a) (P j-P a) e ω)
        (fun a=>if a=j then 4*Q j/gs else 0) (fun a _=>by
          by_cases h:a=j
          · simpa [h] using (tendsto_const_nhds (x:=4*Q j/gs))
          · simpa [h] using near_cross_limit gs (Q a) (P j-P a) (sub_ne_zero.mpr (fun v=>h (sep v).symm)) ω)
      simpa [nearNorm] using e
  rw [integral_const,smul_eq_mul,fiveSphere_area] at lim
  have e:(fun e:ℝ=>∫ω:FiveSphere,nearNorm gs P Q j e ω ∂sphereMeasure)=ᶠ[𝓝[>]0]
      (fun e=>fluxAround gs h P Q (P j) e):=by
    filter_upwards [self_mem_nhdsWithin,near_eventual P j sep] with e ep he
    rw [actual_flux_read gs h P Q _ _ (near_actual_reg P j sep ep he)]
    apply integral_congr_ae;filter_upwards [] with ω
    unfold nearNorm
    apply sum_congr rfl;intro a _
    by_cases h:a=j
    · subst a;rw [if_pos rfl,show P j+e • (ω:D3Transverse)-P j=e • (ω:D3Transverse) by abel,own_flux_kernel gs (Q j) ep ω]
    · rw [if_neg h,show P j+e • (ω:D3Transverse)-P a=P j-P a+e • (ω:D3Transverse) by abel]
      rfl
  convert lim.congr' e using 2
  ring

theorem far_flux_limit {K:ℕ}(gs:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ):
    Tendsto (fun e:ℝ=>fluxAround gs 0 P Q 0 e⁻¹) (𝓝[>]0) (𝓝 (4*Real.pi^3/gs*(∑a:Fin K,Q a))) :=by
  have lim:Tendsto (fun e:ℝ=>∫ω:FiveSphere,farNorm gs P Q e ω ∂sphereMeasure)
      (𝓝[>]0) (𝓝 (∫_:FiveSphere,∑a:Fin K,4*Q a/gs ∂sphereMeasure)):=by
    apply tendsto_integral_filter_of_dominated_convergence (fun _=>∑a:Fin K,32*|4*Q a/gs|)
    · exact Filter.Eventually.of_forall fun e=>(finite_measurable univ _ (fun a _=>by
        unfold farCross
        exact kernel_measurable gs (Q a) _ (by fun_prop))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin,far_eventual P] with e ep he
      exact Filter.Eventually.of_forall fun ω=>by simpa [Real.norm_eq_abs] using far_norm_bound gs P Q ep he ω
    · exact integrable_const _
    · apply Filter.Eventually.of_forall
      intro ω
      exact finite_tendsto univ _ _ (fun a _=>far_cross_limit gs (Q a) (P a) ω)
  rw [integral_const,smul_eq_mul,fiveSphere_area] at lim
  have e:(fun e:ℝ=>∫ω:FiveSphere,farNorm gs P Q e ω ∂sphereMeasure)=ᶠ[𝓝[>]0]
      (fun e=>fluxAround gs 0 P Q 0 e⁻¹):=by
    filter_upwards [self_mem_nhdsWithin,far_eventual P] with e ep he
    rw [actual_flux_read gs 0 P Q 0 _ (far_actual_reg P ep he)]
    apply integral_congr_ae;filter_upwards [] with ω
    unfold farNorm
    apply sum_congr rfl;intro a _
    rw [zero_add,far_flux_scaling gs (Q a) (P a) ep ω]
  convert lim.congr' e using 2
  rw [mul_sum,mul_sum]
  apply sum_congr rfl;intro a _;ring

#print axioms actual_multidir
#print axioms near_flux_limit
#print axioms far_flux_limit
end AdS5CFT4.Moduli.Multi
