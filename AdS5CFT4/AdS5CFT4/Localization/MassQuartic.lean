import AdS5CFT4.Localization.MassRadius
import AdS5CFT4.Localization.MassShiftJet
import AdS5CFT4.Localization.MassIntegrated
/-! # Genuine two-loop integrated colour coefficient at arbitrary finite N
The eigenvalues are correlated: three different moments, including the
radius squared and the centre-cubic cross moment, enter the fourth gap. -/
open MeasureTheory Real Finset Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.MassQuartic
open MassKernel MassLinear MassPairs MassRadius MassShiftJet MassModular

theorem trace_four {N : ℕ} (hN : 0<N) :
    ∫ x : cartan N,(∑ i,(x i)^4) ∂weylMeasure N=(2*(N:ℝ)^3+N)*partition N := by
  rw [integral_finsetSum univ (fun i _ ↦int_coord i 4)]
  have H := rankMoment_cutoff N 4
  have A : tiltedMoment 2 0=1 := by simpa using tiltedMoment_recurrence 0 0
  have B : tiltedMoment 4 0=3 := by simpa [A] using tiltedMoment_recurrence 2 0
  have bin (n : ℕ) : (n.choose 3 : ℝ)=(n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)/6 := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [Nat.choose_succ_succ];push_cast;rw [ih,Nat.cast_choose_two];ring
  norm_num [rankMoment,rankCoeff,Finset.sum_range_succ,A,B,Nat.cast_choose_two,bin,
    show (4:ℕ).choose 2=6 by decide] at H
  have Z : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  field_simp [Z,(partition_pos N).ne'] at H
  linarith only [H]

theorem cubic_trace {N : ℕ} (hN : 0<N) :
    ∫ x : cartan N,(∑ i,traceX x*(x i)^3) ∂weylMeasure N=3*(N:ℝ)^2*partition N := by
  have I (i : Fin N) : Integrable (fun x : cartan N ↦traceX x*(x i)^3) (weylMeasure N) := by
    simpa only [←coord_lin] using cubic_integrable (singleSource i 1)
  have C (i : Fin N) : ∫ x : cartan N,traceX x*(x i)^3 ∂weylMeasure N=3*∫ x : cartan N,(x i)^2 ∂weylMeasure N := by
    simpa [E,←coord_lin,singleSource] using cubic (singleSource i 1)
  rw [integral_finsetSum _ (fun i _ ↦I i)]
  simp_rw [C,←Finset.mul_sum]
  have A := coordinate_sq hN
  rw [integral_finsetSum _ (fun i _ ↦int_coord i 2)] at A
  rw [A];ring

theorem gap_four {N} (x : cartan N) : pair 4 x=
    2*N*(∑ i,(x i)^4)-8*(∑ i,traceX x*(x i)^3)+6*(R x)^2 := by
  have PF (i j : Fin N) : (x i-x j)^4=(x i)^4+(x j)^4+6*((x i)^2*(x j)^2)-
      4*((x i)^3*x j+x i*(x j)^3) := by ring
  simp only [pair,PF,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,←Finset.mul_sum,←Finset.sum_mul,traceX,R]
  ring
theorem pair_four {N : ℕ} (hN : 0<N) : P N 4=10*(N:ℝ)^2*((N:ℝ)^2-1) := by
  have Z := partition_pos N
  have n : 0<(N:ℝ) := by exact_mod_cast hN
  have T : Integrable (fun x : cartan N ↦∑ i,(x i)^4) (weylMeasure N) :=
    integrable_finsetSum _ (fun i _ ↦int_coord i 4)
  have U : Integrable (fun x : cartan N ↦∑ i,traceX x*(x i)^3) (weylMeasure N) := by
    apply integrable_finsetSum;intro i _;simpa only [←coord_lin] using cubic_integrable (singleSource i 1)
  have Q := radial_integral N 2
  simp only [step,mul_one] at Q
  have V : Integrable (fun x : cartan N ↦(R x)^2) (weylMeasure N) := by
    by_contra H;rw [integral_undef H] at Q;have : 0<(N:ℝ)^2*((N:ℝ)^2+2)*partition N := by positivity
    linarith
  have I : Integrable (fun x : cartan N ↦2*N*(∑ i,(x i)^4)-8*(∑ i,traceX x*(x i)^3)) (weylMeasure N) :=
    (T.const_mul _).sub (U.const_mul _)
  unfold P;simp_rw [gap_four]
  rw [integral_add I (V.const_mul 6),integral_sub (T.const_mul _) (U.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,trace_four hN,cubic_trace hN,Q]
  field_simp [Z.ne'];ring

/-- Subtract the first perturbative coefficient and normalize by a².
The quotient tends to −75 (N²−1) ζ(5)/8, with a=4Ns². -/
theorem two_loop {N : ℕ} (hN : 0<N) :
    Tendsto (fun s : ℝ ↦(G N s-3*s^2*moment 3*P N 2)/(4*N*s^2)^2)
      (𝓝[≠] 0) (𝓝 (-(75/8)*((N:ℝ)^2-1)*moment 5)) := by
  have n : 0<(N:ℝ) := by exact_mod_cast hN
  let A := -15*moment 5*P N 4/(16*N^2)
  have H : Tendsto (fun s : ℝ ↦ A+42*s^2*moment 7*P N 6/(16*N^2)) (𝓝[≠] 0) (𝓝 A) := by
    have c : Continuous (fun s : ℝ ↦ A+42*s^2*moment 7*P N 6/(16*N^2)) := by fun_prop
    have T := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ))
    simpa only [zero_pow (by decide : 2≠0),mul_zero,zero_mul,zero_div,add_zero] using T
  have ID : -(75/8)*((N:ℝ)^2-1)*moment 5=A := by unfold A;rw [pair_four hN];field_simp;ring
  rw [ID];apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have nz : 0<s^2 := sq_pos_of_ne_zero hs
    apply (le_div_iff₀ (by positivity)).2;unfold A;have K := (MassIntegrated.band N s).1
    field_simp;linarith only [K]
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have nz : 0<s^2 := sq_pos_of_ne_zero hs
    apply (div_le_iff₀ (by positivity)).2;unfold A;have K := (MassIntegrated.band N s).2.2
    field_simp;linarith only [K]
#print axioms pair_four
#print axioms two_loop
end AdS5CFT4.Localization.MassQuartic
