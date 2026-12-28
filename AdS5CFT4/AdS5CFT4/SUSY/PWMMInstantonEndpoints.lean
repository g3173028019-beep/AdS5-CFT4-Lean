import AdS5CFT4.SUSY.PWMMInstantonCompact
/-! Individual physical endpoint coefficients and a strict
nonproportionality test. At every finite positive r, both
adjacent ladder links are nonzero, unequal. -/
noncomputable section
namespace AdS5CFT4.SUSY.PWMM.Instanton
open Filter
open scoped Topology

theorem nonproportional {r:ℝ}(H:0<r):0<b r ∧ b r<a r:=by
  have U:=up H
  have V:=vp H
  have UV:u r<v r:=by unfold v;linarith
  have PA:0<a r:=by unfold a;positivity
  have PB:0<b r:=by unfold b;positivity
  refine ⟨PB,?_⟩
  have S:b r^2<a r^2:=by
    unfold b a
    rw [div_pow,div_pow,mul_pow,mul_pow,Real.sq_sqrt U.le,Real.sq_sqrt V.le]
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    have P:u r^3<v r^3:=by gcongr
    calc
      r^2*u r*u r^2=r^2*u r^3:=by ring
      _<r^2*v r^3:=mul_lt_mul_of_pos_left P (by positivity)
      _=r^2*v r*v r^2:=by ring
  nlinarith

lemma compact_cont {s:ℝ} (hf:f s≠0) (hg:g s≠0) :
    ContinuousAt A s ∧ ContinuousAt B s ∧ ContinuousAt D₁ s ∧
      ContinuousAt D₂ s ∧ ContinuousAt D₃ s := by
  have FC:ContinuousAt f s:=by unfold f;fun_prop
  have GC:ContinuousAt g s:=by unfold g;fun_prop
  have AC:ContinuousAt A s:=((GC.div (FC.pow 2) (pow_ne_zero _ hf)).sqrt)
  have BC:ContinuousAt B s:=((((continuousAt_id.pow 3).mul FC).div (GC.pow 2) (pow_ne_zero _ hg)).sqrt)
  have DC:ContinuousAt D₁ s:=continuousAt_const.div (FC.const_mul 2) (mul_ne_zero (by norm_num:(2:ℝ)≠0) hf)
  have FC3:ContinuousAt D₃ s:=continuousAt_id.neg.div (GC.const_mul 2) (mul_ne_zero (by norm_num:(2:ℝ)≠0) hg)
  exact ⟨AC,BC,DC,DC.neg.sub FC3,FC3⟩

theorem individual_low :
    Tendsto a (𝓝[>] (0:ℝ)) (𝓝 1) ∧ Tendsto b (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto d₁ (𝓝[>] (0:ℝ)) (𝓝 (1/2)) ∧ Tendsto d₂ (𝓝[>] (0:ℝ)) (𝓝 (-1/2)) ∧
      Tendsto d₃ (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨AC,BC,D1,D2,D3⟩:=compact_cont (s:=0) (by norm_num [f]) (by norm_num [g])
  obtain ⟨a0,b0,d10,d20,d30,_,_,_,_,_⟩:=compact_endpoint_values
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals first
  | exact ((a0 ▸ AC.tendsto).comp compact_low).congr' (by filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Set.Ioi 0)] with r H;exact (compact_profile H).1.symm)
  | exact ((b0 ▸ BC.tendsto).comp compact_low).congr' (by filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Set.Ioi 0)] with r H;exact (compact_profile H).2.1.symm)
  | exact ((d10 ▸ D1.tendsto).comp compact_low).congr' (by filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Set.Ioi 0)] with r H;exact (compact_profile H).2.2.1.symm)
  | exact ((d20 ▸ D2.tendsto).comp compact_low).congr' (by filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Set.Ioi 0)] with r H;exact (compact_profile H).2.2.2.1.symm)
  | exact ((d30 ▸ D3.tendsto).comp compact_low).congr' (by filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Set.Ioi 0)] with r H;exact (compact_profile H).2.2.2.2.symm)

theorem individual_high :
    Tendsto a atTop (𝓝 (Real.sqrt 2)) ∧ Tendsto b atTop (𝓝 (Real.sqrt 2)) ∧
      Tendsto d₁ atTop (𝓝 1) ∧ Tendsto d₂ atTop (𝓝 0) ∧ Tendsto d₃ atTop (𝓝 (-1)) := by
  obtain ⟨AC,BC,D1,D2,D3⟩:=compact_cont (s:=1) (by norm_num [f]) (by norm_num [g])
  obtain ⟨_,_,_,_,_,a1,b1,d11,d21,d31⟩:=compact_endpoint_values
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals first
  | exact ((a1 ▸ AC.tendsto).comp compact_high).congr' (by filter_upwards [eventually_gt_atTop (0:ℝ)] with r H;exact (compact_profile H).1.symm)
  | exact ((b1 ▸ BC.tendsto).comp compact_high).congr' (by filter_upwards [eventually_gt_atTop (0:ℝ)] with r H;exact (compact_profile H).2.1.symm)
  | exact ((d11 ▸ D1.tendsto).comp compact_high).congr' (by filter_upwards [eventually_gt_atTop (0:ℝ)] with r H;exact (compact_profile H).2.2.1.symm)
  | exact ((d21 ▸ D2.tendsto).comp compact_high).congr' (by filter_upwards [eventually_gt_atTop (0:ℝ)] with r H;exact (compact_profile H).2.2.2.1.symm)
  | exact ((d31 ▸ D3.tendsto).comp compact_high).congr' (by filter_upwards [eventually_gt_atTop (0:ℝ)] with r H;exact (compact_profile H).2.2.2.2.symm)

#print axioms nonproportional
#print axioms individual_low
#print axioms individual_high
end AdS5CFT4.SUSY.PWMM.Instanton
