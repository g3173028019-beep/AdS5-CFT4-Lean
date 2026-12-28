import AdS5CFT4.Protected.S5FinitePointPacket
import AdS5CFT4.Protected.S5PoissonExactSeries
import AdS5CFT4.Moduli.D3Quadrupole

/-! Finite-color angular point packet has a genuine large-rank
Abel limit. SU(N) single-particle BPS primaries start at degree two;
the result is exactly the angular Poisson kernel with the degree-zero
and degree-one projections removed, not a claim of finite-rank
point delta or absence of high-charge multi-particle states. -/
noncomputable section
namespace AdS5CFT4.Protected.S5Packet.Poisson
open Complex Finset Filter RoundFive TenGreen.Zonal
open scoped Topology BigOperators

def primitiveKernel(r:ℝ)(s t:S):ℂ:=(kernel r s t:ℂ)-projector s t 0-(r:ℂ)*projector s t 1
lemma shifted_partial(f:ℕ→ℂ)(K:ℕ):
 (∑k∈range K,f (k+2))=(∑k∈range (K+2),f k)-f 0-f 1:=by
 rw [add_comm K 2,sum_range_add]
 simp only [sum_range_succ,sum_range_zero,zero_add,add_zero]
 have E(k:ℕ):f (k+2)=f (2+k):=by rw [Nat.add_comm k 2]
 simp_rw [←E];ring

theorem finite_rank_limit{q:ℝ}(hq:0<q)(h1:q<1)(s t:S):
 Tendsto (fun K:ℕ=>Gaussian.inner (packet (K+1) K q s) (packet (K+1) K q t)) atTop
  (𝓝 (primitiveKernel (q^2) t s)):=by
 have H:=actual_series (show 0<q^2 by positivity) (show q^2<1 by nlinarith [mul_pos hq (sub_pos.mpr h1)]) t s
 have E:∀K:ℕ,Gaussian.inner (packet (K+1) K q s) (packet (K+1) K q t)=
 (∑k∈range (K+2),((q^2:ℝ):ℂ)^k*projector t s k)-projector t s 0-(q^2:ℂ)*projector t s 1:=by
  intro K;rw [exact_cutoff_packet (le_refl (K+1)),shifted_partial (fun k=>((q^2:ℝ):ℂ)^k*projector t s k)]
  simp
 simp_rw [E]
 have H':=H.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)
 unfold primitiveKernel
 simpa only [Function.comp_apply,Complex.ofReal_pow] using (H'.sub_const (projector t s 0)).sub_const ((q^2:ℂ)*projector t s 1)

lemma cos_self(s:S):cosValue s s=1:=by unfold cosValue;rw [dot_self];norm_num
lemma diagonal_exact{r:ℝ}(h:r<1)(s:S):kernel r s s=(1+r)/(Real.pi^3*(1-r)^5):=by
 unfold kernel;rw [cos_self,show 1-2*r*1+r^2=(1-r)^2 by ring]
 field_simp [show 1-r≠0 by linarith,Real.pi_ne_zero];ring
lemma lower_projector_zero(s t:S):projector s t 0=1/(Real.pi:ℂ)^3:=by simp [projector,value_is_gegen,AdS5CFT4.Moduli.Multipoles.raw_monopole] <;>ring
lemma lower_projector_one(s t:S):projector s t 1=6*(cosValue s t:ℂ)/(Real.pi:ℂ)^3:=by
 simp [projector,value_is_gegen,cos_read,AdS5CFT4.Moduli.Multipoles.raw_dipole];ring

/-- Fixed separated angular directions have vanishing *full* Poisson
kernel pointwise at the angular boundary. The low-degree subtraction
in `primitiveKernel` must not be silently discarded. -/
theorem angular_offdiag{t:ℝ}(ht:t<1):
 Tendsto (fun r:ℝ=>(1-r^2)/(Real.pi^3*(1-2*r*t+r^2)^3)) (𝓝[<]1) (𝓝 0):=by
 have H:ContinuousAt (fun r:ℝ=>(1-r^2)/(Real.pi^3*(1-2*r*t+r^2)^3)) 1:=by
  have Q:0<1-2*(1:ℝ)*t+1^2:=by nlinarith
  fun_prop (disch:=first | positivity | norm_num | linarith)
 have T:Tendsto _ (𝓝[<](1:ℝ)) _:=H.tendsto.mono_left nhdsWithin_le_nhds
 simpa using T

#print axioms finite_rank_limit
#print axioms diagonal_exact
#print axioms angular_offdiag
end AdS5CFT4.Protected.S5Packet.Poisson
