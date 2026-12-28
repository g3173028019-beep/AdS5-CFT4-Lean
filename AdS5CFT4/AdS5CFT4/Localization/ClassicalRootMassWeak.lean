import AdS5CFT4.Localization.ClassicalRootMassRoots
import AdS5CFT4.Localization.MassCoupling
/-! # Integrated weak first coefficient for the B/C/D root measure
This is the actual coupling-Laplacian kernel J summed over both signs
of all positive roots. The control is global at fixed finite rank:
the fourth root moment controls the remainder, with no Taylor
series/interchange hypothesis. -/
open Real Filter Set MeasureTheory Finset
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.ClassicalRootMass
open MassKernel MassLaplacianKernel MassCoupling MassRadius MassLinear
abbrev μ(N k:ℕ):Measure (cartan N):=rootMeasure N (parity k)
abbrev P(N k:ℕ):ℝ:=rootPartition N (parity k)
def W(N k:ℕ)(f:(cartan N→ℝ)→ℝ→ℝ)(s:ℝ):ℝ:=
  2*(∑r∈roots N k,f (fun x↦rootVal k x r) s)/P N k
def G(N k:ℕ)(s:ℝ):ℝ:=W N k (sourceJ (μ N k)) s
def momentRoot(N k p:ℕ):ℝ:=
  (∑r∈roots N k,∫x:cartan N,(rootVal k x r)^(2*p) ∂μ N k)/P N k
theorem measRoot {N:ℕ}(k:ℕ)(r:Root N):
    Measurable (fun x:cartan N↦rootVal k x r):=(root_continuous k r).measurable
theorem integrable2 {N:ℕ}(k:ℕ)(K:k≤2)(r:Root N):
    Integrable (fun x:cartan N↦(rootVal k x r)^2) (μ N k):=by
  simpa only [mul_one] using root_even_integrable k K r 1
theorem Ppos(N k:ℕ):0<P N k:=part_pos N (parity k) (parity_le k)
theorem actual_root_second(N k:ℕ)(K:k≤2):momentRoot N k 1=hEff N k*colorDim N (parity k):=by
  unfold momentRoot
  simp only [mul_one]
  rw [←integral_finsetSum _ (fun r _↦integrable2 k K r)]
  simp_rw [quadratic_roots,integral_const_mul]
  rw [mul_div_assoc,radial_second N (parity k) (parity_le k)]
theorem intJ {N:ℕ}(k:ℕ)(K:k≤2)(r:Root N)(s:ℝ):
    Integrable (fun x:cartan N↦J (s*rootVal k x r)) (μ N k):=by
  let X:cartan N→ℝ:=fun x↦rootVal k x r
  have M:=measRoot k r
  have I:=integrable2 k K r
  have h:=(((i2 (μ N k) X M I s).const_mul (s^2)).add
    ((i1 (μ N k) X M I s).const_mul (3*s))).div_const 16
  apply h.congr
  filter_upwards with x;unfold J;dsimp [X];ring
theorem bracketRoot (N k:ℕ)(K:k≤2)(s:ℝ):
    6*s^2*moment 3*momentRoot N k 1-30*s^4*moment 5*momentRoot N k 2≤G N k s ∧
    G N k s≤6*s^2*moment 3*momentRoot N k 1:=by
  let A:ℝ:=3*s^2*moment 3
  let B:ℝ:=15*s^4*moment 5
  have H(r:Root N):
      A*(∫x:cartan N,(rootVal k x r)^2 ∂μ N k)-
      B*(∫x:cartan N,(rootVal k x r)^4 ∂μ N k)≤sourceJ (μ N k) (fun x↦rootVal k x r) s ∧
      sourceJ (μ N k) (fun x↦rootVal k x r) s≤A*(∫x:cartan N,(rootVal k x r)^2 ∂μ N k):=by
    have U:= (integrable2 k K r).const_mul A
    have V:Integrable (fun x:cartan N↦B*(rootVal k x r)^4) (μ N k):=
      (root_even_integrable k K r 2).const_mul B
    have T:=intJ k K r s
    have h0:=integral_mono (U.sub V) T (fun x↦by
      have H:=(bracket (s*rootVal k x r)).1
      simp only [Pi.sub_apply,mul_pow] at H ⊢
      unfold A B
      linarith only [H])
    have h1:=integral_mono T U (fun x↦by
      have H:=(bracket (s*rootVal k x r)).2.1
      simp only [mul_pow] at H
      unfold A
      linarith only [H])
    simp only [Pi.sub_apply,integral_sub U V,integral_const_mul] at h0 h1
    exact ⟨h0,h1⟩
  have T0:=sum_le_sum (s:=roots N k) (fun r _↦(H r).1)
  have T1:=sum_le_sum (s:=roots N k) (fun r _↦(H r).2)
  simp only [sum_sub_distrib,←mul_sum] at T0 T1
  unfold G W momentRoot
  norm_num
  simp only [A,B] at T0 T1
  constructor
  · rw [←mul_div_assoc,←mul_div_assoc,←add_div]
    apply (div_le_div_iff_of_pos_right (Ppos N k)).2
    linarith only [T0]
  · rw [←mul_div_assoc]
    apply (div_le_div_iff_of_pos_right (Ppos N k)).2
    linarith only [T1]
theorem weak (N k:ℕ)(K:k≤2)(h:0<hEff N k):
    Tendsto (fun s:ℝ↦G N k s/(4*hEff N k*s^2)) (𝓝[≠] 0)
      (𝓝 ((3/2)*colorDim N (parity k)*moment 3)):=by
  have ID:(3/2)*colorDim N (parity k)*moment 3=6*moment 3*momentRoot N k 1/(4*hEff N k):=by
    rw [actual_root_second N k K];field_simp [h.ne'];ring
  have F:Tendsto (fun s:ℝ↦(6*moment 3*momentRoot N k 1-30*s^2*moment 5*momentRoot N k 2)/(4*hEff N k))
    (𝓝[≠] 0) (𝓝 (6*moment 3*momentRoot N k 1/(4*hEff N k))):=by
    have C:Continuous (fun s:ℝ↦(6*moment 3*momentRoot N k 1-30*s^2*moment 5*momentRoot N k 2)/(4*hEff N k)):=by fun_prop
    simpa using (C.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ))
  rw [ID]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' F tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have nz:0<s^2:=sq_pos_of_ne_zero hs
    apply (le_div_iff₀ (by positivity)).2
    have L:=(bracketRoot N k K s).1
    field_simp [h.ne'];linarith only [L]
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have nz:0<s^2:=sq_pos_of_ne_zero hs
    apply (div_le_iff₀ (by positivity)).2
    have L:=(bracketRoot N k K s).2
    field_simp [h.ne'];linarith only [L]
#print axioms actual_root_second
#print axioms weak
end AdS5CFT4.Localization.ClassicalRootMass
