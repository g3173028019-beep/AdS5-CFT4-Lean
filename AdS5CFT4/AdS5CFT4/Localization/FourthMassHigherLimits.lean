import AdS5CFT4.Localization.FourthMassHigherMean
/-! # Independent second integrated 2222 observable: genuine I₄ two and three loops
Use a=NgYM²/(4π²)=4Ns². We extract the exact real finite-rank second and
third divided differences of ∂⁴_m logZ rather than inserting a proposed
perturbative expansion into an integral. The contact term and physical
Ward identification are the same conventions as the previously checked
first-loop SphereFourth chain. -/
open Real Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.FourthMassHigher
open MassKernel MassPairs ChiralQuadratic
open AdS5CFT4.SUSY.SphereFourth

def coupling(N:ℕ)(s:ℝ):ℝ:=4*(N:ℝ)*s^2
def c1(N:ℕ):ℝ:= -60*d N*moment 5
def c2(N:ℕ):ℝ:=d N*((525/2)*moment 7+54*(moment 3)^2)
def c3(N:ℕ):ℝ:= -d N*((2205/2)*moment 9+450*moment 3*moment 5)
def expansion(N:ℕ)(s:ℝ):ℝ:=contact N+c1 N*coupling N s+c2 N*(coupling N s)^2+c3 N*(coupling N s)^3
def errUpper(N:ℕ):ℝ:=errL4 N+3*errSq N
def errLower(N:ℕ):ℝ:=3*errMean N
theorem model_exact{N:ℕ}(N0:0<N)(s:ℝ):
    modelMean N s+3*modelVariance N s=expansion N s:=by
  rw [modelVariance_exact N0]
  unfold modelMean expansion c1 c2 c3 coupling
  rw [measured_pair_two N0,MassQuartic.pair_four N0,MatrixGapWords.gap6]
  unfold d;ring
theorem rigorous_expansion {N:ℕ}(N0:0<N)(s:ℝ):
    expansion N s-s^8*errLower N ≤ W N s ∧
      W N s ≤ expansion N s+s^8*errUpper N:=by
  obtain ⟨A,B⟩:=actual_four_mean N s
  obtain ⟨C,D⟩:=connected_band N s
  rw [actual_decomposition,←model_exact N0 s]
  unfold errLower errUpper
  constructor <;>linarith only [A,B,C,D]
theorem two_loop{N:ℕ}(N0:0<N):
    Tendsto (fun s:ℝ↦(W N s-contact N-c1 N*coupling N s)/(coupling N s)^2)
      (𝓝[≠] 0) (𝓝 (c2 N)):=by
  have Z:0<(N:ℝ):=by exact_mod_cast N0
  let f:ℝ→ℝ:=fun s↦c2 N+c3 N*coupling N s-errLower N*s^4/(16*(N:ℝ)^2)
  let g:ℝ→ℝ:=fun s↦c2 N+c3 N*coupling N s+errUpper N*s^4/(16*(N:ℝ)^2)
  have F:Tendsto f (𝓝[≠] 0) (𝓝 (c2 N)):=by
    have C:Continuous f:=by unfold f coupling;fun_prop
    simpa [f,coupling] using (C.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ))
  have G:Tendsto g (𝓝[≠] 0) (𝓝 (c2 N)):=by
    have C:Continuous g:=by unfold g coupling;fun_prop
    simpa [g,coupling] using (C.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' F G
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have Q:0<coupling N s:=by unfold coupling;have :=sq_pos_of_ne_zero hs;positivity
    apply (le_div_iff₀ (sq_pos_of_ne_zero Q.ne')).2
    have E:f s*(coupling N s)^2=c2 N*(coupling N s)^2+c3 N*(coupling N s)^3-s^8*errLower N:=by
      unfold f coupling;field_simp [Z.ne'];ring
    rw [E]
    have H:=(rigorous_expansion N0 s).1
    unfold expansion at H
    linarith only [H]
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have Q:0<coupling N s:=by unfold coupling;have :=sq_pos_of_ne_zero hs;positivity
    apply (div_le_iff₀ (sq_pos_of_ne_zero Q.ne')).2
    have E:g s*(coupling N s)^2=c2 N*(coupling N s)^2+c3 N*(coupling N s)^3+s^8*errUpper N:=by
      unfold g coupling;field_simp [Z.ne'];ring
    rw [E]
    have H:=(rigorous_expansion N0 s).2
    unfold expansion at H
    linarith only [H]
theorem three_loop{N:ℕ}(N0:0<N):
    Tendsto (fun s:ℝ↦(W N s-contact N-c1 N*coupling N s-c2 N*(coupling N s)^2)/(coupling N s)^3)
      (𝓝[≠] 0) (𝓝 (c3 N)):=by
  have Z:0<(N:ℝ):=by exact_mod_cast N0
  let f:ℝ→ℝ:=fun s↦c3 N-errLower N*s^2/(64*(N:ℝ)^3)
  let g:ℝ→ℝ:=fun s↦c3 N+errUpper N*s^2/(64*(N:ℝ)^3)
  have F:Tendsto f (𝓝[≠] 0) (𝓝 (c3 N)):=by
    have C:Continuous f:=by unfold f;fun_prop
    simpa [f] using (C.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ))
  have G:Tendsto g (𝓝[≠] 0) (𝓝 (c3 N)):=by
    have C:Continuous g:=by unfold g;fun_prop
    simpa [g] using (C.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' F G
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have Q:0<coupling N s:=by unfold coupling;have :=sq_pos_of_ne_zero hs;positivity
    apply (le_div_iff₀ (pow_pos Q 3)).2
    have E:f s*(coupling N s)^3=c3 N*(coupling N s)^3-s^8*errLower N:=by
      unfold f coupling;field_simp [Z.ne'];ring
    rw [E]
    have H:=(rigorous_expansion N0 s).1
    unfold expansion at H
    linarith only [H]
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have Q:0<coupling N s:=by unfold coupling;have :=sq_pos_of_ne_zero hs;positivity
    apply (div_le_iff₀ (pow_pos Q 3)).2
    have E:g s*(coupling N s)^3=c3 N*(coupling N s)^3+s^8*errUpper N:=by
      unfold g coupling;field_simp [Z.ne'];ring
    rw [E]
    have H:=(rigorous_expansion N0 s).2
    unfold expansion at H
    linarith only [H]
#print axioms rigorous_expansion
#print axioms two_loop
#print axioms three_loop
end AdS5CFT4.Localization.FourthMassHigher
