import AdS5CFT4.Protected.IIBOscillatorHagedornDivergence
noncomputable section
namespace AdS5CFT4.Protected.IIBOscillatorHagedorn
open Real Filter Set
open scoped Topology
theorem closed_diverges(C:ChiralCount)(b:ℝ)(hb:0<b)(hB:b<4*sqrt A):¬Summable (closed C b):=by
 intro H
 let K:=1+∑'n,closed C b n
 let r:=b/2
 have Kp:0<K:=by
  have Z:0≤∑'n:ℕ,closed C b n:=tsum_nonneg (closed_nonneg C b)
  dsimp [K];linarith
 have r2:r^2<4*A:=by dsimp [r];nlinarith [sq_sqrt Apos.le,mul_self_lt_mul_self hb.le hB]
 let d:ℝ:=(1-r^2/(4*A))/2
 have hD:0<d:=by dsimp [d];apply div_pos (sub_pos.2 ((div_lt_one (by positivity [Apos])).2 r2)) (by norm_num)
 have hd:d<1:=by dsimp [d];linarith [div_nonneg (sq_nonneg r) (by positivity [Apos]:0≤4*A)]
 let e:ℝ:=r^2/(4*(1-d))
 have he:e<A:=by
  apply (div_lt_iff₀ (by positivity:0<4*(1-d))).2
  have E:A*(4*(1-d))=2*A+r^2/2:=by dsimp [d];field_simp [Apos.ne'];ring
  rw [E];linarith
 have T:Tendsto (fun t:ℝ=>t) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
 have L:=((T.mul_const (log K)).const_add e).sub (log_scaling_limit d hD)
 simp only [zero_mul,add_zero,sub_zero] at L
 have M:∀ᶠt:ℝ in 𝓝[>] 0,t*logZ t≤e+t*log K-t*log (d*t/2):=by
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),(T.const_mul d).eventually_lt_const zero_lt_one] with t ht ht1
  have P:0<t:=ht
  have B:=log_upper C K r d t Kp hD hd P (fun n=>bound_from_closed C b H n)
  have J:=Real.log_le_log (by positivity:0<d*t/2) (denominator_lower d t hD P (by simpa [mul_comm] using ht1.le))
  have E:=mul_le_mul_of_nonneg_left B P.le
  have F:=mul_le_mul_of_nonneg_left J P.le
  have G:t*(r^2/(4*(1-d)*t))=e:=by dsimp [e];field_simp [P.ne'] <;>ring
  linarith [E,F,G]
 have W: A≤e:=by exact le_of_tendsto_of_tendsto (by simpa [A] using actual_high_temperature) L M
 exact (not_le_of_gt he) W

/-- Physical matched level energy =2√n/ls, hence b=2β/ls. -/
def betaH(ls:ℝ):ℝ:=2*ls*sqrt A
theorem physical_Hagedorn(C:ChiralCount)(ls β:ℝ)(hls:0<ls)(hβ:0<β):
 (betaH ls<β→Summable (closed C (2*β/ls)))∧(β<betaH ls→¬Summable (closed C (2*β/ls))):=by
 constructor
 · intro H;apply closed_converges;apply (lt_div_iff₀ hls).2;unfold betaH at H;nlinarith
 · intro H;apply closed_diverges _ _ (by positivity);apply (div_lt_iff₀ hls).2;unfold betaH at H;nlinarith
lemma betaH_physical(ls:ℝ):betaH ls=2*sqrt 2*π*ls:=by
 unfold betaH A
 rw [sqrt_mul (by norm_num:0≤(2:ℝ)),sqrt_sq Real.pi_pos.le];ring
#print axioms closed_diverges
#print axioms physical_Hagedorn
end AdS5CFT4.Protected.IIBOscillatorHagedorn
