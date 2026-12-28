import AdS5CFT4.Localization.ClassicalRootMassQuartic
/-! # Actual two-loop coefficient of all classical gauge groups
The sixth root moment gives the global controlled remainder, so the
second coefficient of the original measured function is a genuine
divided-difference limit rather than formal expansion. -/
open Real Finset Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.ClassicalRootMass
open MassKernel MassLaplacianKernel MassCoupling MassRadius MassLinear

theorem upper_six(N k:ℕ)(K:k≤2)(s:ℝ):
    G N k s≤6*s^2*moment 3*momentRoot N k 1-30*s^4*moment 5*momentRoot N k 2+
        84*s^6*moment 7*momentRoot N k 3:=by
  let A:ℝ:=3*s^2*moment 3
  let B:ℝ:=15*s^4*moment 5
  let C:ℝ:=42*s^6*moment 7
  have H(r:Root N):
      sourceJ (μ N k) (fun x↦rootVal k x r) s≤
      A*(∫x:cartan N,(rootVal k x r)^2 ∂μ N k)-
      B*(∫x:cartan N,(rootVal k x r)^4 ∂μ N k)+
      C*(∫x:cartan N,(rootVal k x r)^6 ∂μ N k):=by
    have U:=(integrable2 k K r).const_mul A
    have V:Integrable (fun x:cartan N↦B*(rootVal k x r)^4) (μ N k):=
      (root_even_integrable k K r 2).const_mul B
    have W:Integrable (fun x:cartan N↦C*(rootVal k x r)^6) (μ N k):=
      (root_even_integrable k K r 3).const_mul C
    have T:=intJ k K r s
    have h0:=integral_mono T ((U.sub V).add W) (fun x↦by
      have H:=(bracket (s*rootVal k x r)).2.2
      simp only [Pi.sub_apply,Pi.add_apply,mul_pow] at H ⊢
      unfold A B C
      linarith only [H])
    rw [integral_add' (U.sub V) W] at h0
    simp only [Pi.sub_apply,integral_sub U V,integral_const_mul] at h0
    exact h0
  have T:=sum_le_sum (s:=roots N k) (fun r _↦H r)
  simp only [sum_sub_distrib,sum_add_distrib,←mul_sum] at T
  unfold G W momentRoot
  norm_num
  simp only [A,B,C] at T
  simp only [←mul_div_assoc,←add_div,←sub_div]
  apply (div_le_div_iff_of_pos_right (Ppos N k)).2
  linarith only [T]

theorem two_loop(N k:ℕ)(K:k≤2)(N0:0<N)(h:0<hEff N k):
    Tendsto (fun s:ℝ↦(G N k s-6*s^2*moment 3*momentRoot N k 1)/(4*hEff N k*s^2)^2)
    (𝓝[≠] 0) (𝓝 (-(75/8)*colorDim N (parity k)*moment 5)):=by
  let A:ℝ:=-30*moment 5*momentRoot N k 2/(16*(hEff N k)^2)
  have H:Tendsto (fun s:ℝ↦A+84*s^2*moment 7*momentRoot N k 3/(16*(hEff N k)^2))
    (𝓝[≠] 0) (𝓝 A):=by
    have C:Continuous (fun s:ℝ↦A+84*s^2*moment 7*momentRoot N k 3/(16*(hEff N k)^2)):=by fun_prop
    simpa using (C.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ))
  have ID:-(75/8)*colorDim N (parity k)*moment 5=A:=by
    unfold A
    rw [physical_root_four N k K N0]
    field_simp [h.ne'];ring
  rw [ID]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have nz:0<s^2:=sq_pos_of_ne_zero hs
    apply (le_div_iff₀ (by positivity)).2
    have T:=(bracketRoot N k K s).1
    unfold A
    field_simp [h.ne'];linarith only [T]
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have nz:0<s^2:=sq_pos_of_ne_zero hs
    apply (div_le_iff₀ (by positivity)).2
    have T:=upper_six N k K s
    unfold A
    field_simp [h.ne'];linarith only [T]
#print axioms two_loop
end AdS5CFT4.Localization.ClassicalRootMass
