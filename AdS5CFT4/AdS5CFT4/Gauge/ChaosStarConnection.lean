import AdS5CFT4.Gauge.ChaosStarPoleZero
/-! # Exact endpoint-to-interior connection formula at the exceptional divisor
Track a common physical UV subtraction for two arbitrary actual solutions.
The logarithms cancel in the Wronskian before taking the UV limit,
including when both Dirichlet sources are nonzero. -/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos.Star
open Real Complex Set Filter
open AdS5CFT4.Gauge.BulkSound
open AdS5CFT4.Gauge.VectorShear (zero)
open scoped Topology
def W2 (a b:ℂ × ℂ):=a.1*b.2-a.2*b.1
def WV (f g:ℝ→ℂ × ℂ) (u:ℝ):=W2 (f u) (g u)/(u:ℂ)
def pair (a b:ℂ) (u:ℝ):ℂ × ℂ:=(wave a b u,waveD a b u)
def UV (Y:ℝ→ℂ × ℂ) (a b:ℂ):Prop:=
  Tendsto (fun u:ℝ=>((Y u).1-a*(seed u:ℂ))/(u:ℂ)^2) (𝓝[>] 0) (𝓝 b) ∧
  Tendsto (fun u:ℝ=>((Y u).2-a*(seed' u:ℂ))/(u:ℂ)) (𝓝[>] 0) (𝓝 (2*b))
theorem pair_UV (a b:ℂ):UV (pair a b) a (response a b):=by
  have N:Tendsto (soln (a•force) b) (𝓝[>] 0) (𝓝 (response a b)):=by
    have z:soln (a•force) b 0=response a b:=agrees _ _ zero
    rw [←z];exact (soln_d _ _ _).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have U:Tendsto (fun u:ℝ=>(u:ℂ)) (𝓝[>] 0) (𝓝 0):=by simpa using Complex.continuous_ofReal.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))
  have G: Tendsto (extn (slope (a•force) b)) (𝓝[>] 0) (𝓝 (extn (slope (a•force) b) 0)):=(ext_cont _).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  constructor
  · apply N.congr';filter_upwards [self_mem_nhdsWithin] with u p;change 0<u at p;unfold pair wave;field_simp [ofReal_ne_zero.mpr p.ne'] <;>ring
  · have d:= (N.const_mul 2).add (U.mul G)
    simp only [zero_mul,add_zero] at d;apply d.congr';filter_upwards [self_mem_nhdsWithin] with u p
    change 0<u at p;unfold pair waveD;field_simp [ofReal_ne_zero.mpr p.ne'] <;>ring
theorem boundary_W {Y Z:ℝ→ℂ × ℂ} {a b c d:ℂ} (F:UV Y a b) (G:UV Z c d):
    Tendsto (WV Y Z) (𝓝[>] 0) (𝓝 (2*(a*d-c*b))):=by
  let y:=fun u:ℝ=>((Y u).1-a*(seed u:ℂ))/(u:ℂ)^2
  let z:=fun u:ℝ=>((Z u).1-c*(seed u:ℂ))/(u:ℂ)^2
  let y':=fun u:ℝ=>((Y u).2-a*(seed' u:ℂ))/(u:ℂ)
  let z':=fun u:ℝ=>((Z u).2-c*(seed' u:ℂ))/(u:ℂ)
  have U:Tendsto (fun u:ℝ=>(u:ℂ)) (𝓝[>] 0) (𝓝 0):=by simpa using Complex.continuous_ofReal.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))
  have P:Tendsto (fun u:ℝ=>(seed u:ℂ)) (𝓝[>] 0) (𝓝 1):=by
    have C:Continuous (fun u:ℝ=>(seed u:ℂ)):=Complex.continuous_ofReal.comp smooth_seed
    have e:(seed 0:ℂ)=1:=by norm_num [seed]
    simpa only [e] using C.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))
  have D:Tendsto (fun u:ℝ=>(seed' u:ℂ)) (𝓝[>] 0) (𝓝 (seed' 0:ℂ)):=(Complex.continuous_ofReal.comp d_cont).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have T1:=U.mul (F.1.mul ((D.const_mul c).add (U.mul G.2)))
  have T2:=U.mul (G.1.mul ((D.const_mul a).add (U.mul F.2)))
  have T3:=P.mul ((G.2.const_mul a).sub (F.2.const_mul c))
  have T: Tendsto (fun u:ℝ=>(u:ℂ)*(y u*(c*(seed' u:ℂ)+(u:ℂ)*z' u))-
    (u:ℂ)*(z u*(a*(seed' u:ℂ)+(u:ℂ)*y' u))+(seed u:ℂ)*(a*z' u-c*y' u)) (𝓝[>] 0) (𝓝 (2*(a*d-c*b))):=by
    convert (T1.sub T2).add T3 using 1 <;>ring
  apply T.congr';filter_upwards [self_mem_nhdsWithin] with u hu
  change 0<u at hu;unfold y z y' z' WV W2;field_simp [ofReal_ne_zero.mpr hu.ne'] <;>ring
def Solves (F:ℝ→ℂ × ℂ) (I:Set ℝ):Prop:=∀u∈I,HasDerivAt F ((F u).2,((F u).2-V u*(F u).1)/(u:ℂ)) u
theorem pair_solves (a b:ℂ):Solves (pair a b) (Ioo (0:ℝ) 1):=by
  intro u h;have E:=wave_reduced a b ⟨h.1,h.2.le⟩;unfold eqn at E
  apply ((wD a b h.1).prodMk (wDD a b h)).congr_deriv;ext1
  · rfl
  · apply (eq_div_iff (ofReal_ne_zero.mpr h.1.ne')).2;unfold pair;linear_combination -E
theorem d_fst {F:ℝ→ℂ × ℂ} {v:ℂ × ℂ} {x:ℝ} (h:HasDerivAt F v x):HasDerivAt (fun t=>(F t).1) v.1 x:=by simpa using h.hasFDerivAt.fst.hasDerivAt
theorem d_snd {F:ℝ→ℂ × ℂ} {v:ℂ × ℂ} {x:ℝ} (h:HasDerivAt F v x):HasDerivAt (fun t=>(F t).2) v.2 x:=by simpa using h.hasFDerivAt.snd.hasDerivAt
theorem W_der {F G:ℝ→ℂ × ℂ} {I:Set ℝ} (Y:Solves F I) (D:Solves G I) {u:ℝ} (h:u∈I) (n:u≠0):HasDerivAt (WV F G) 0 u:=by
  have a:=Y u h;have b:=D u h
  have v:HasDerivAt (fun u:ℝ=>(u:ℂ)) (1:ℂ) u:=(hasDerivAt_id' u).ofReal_comp
  have d:=(((d_fst a).mul (d_snd b)).sub ((d_snd a).mul (d_fst b))).div v (ofReal_ne_zero.mpr n)
  apply d.congr_deriv;simp only [Pi.sub_apply,Pi.mul_apply];field_simp [ofReal_ne_zero.mpr n] <;>ring
theorem constant_W {F G:ℝ→ℂ × ℂ} {a b:ℝ} (ha:0<a) (ab:a≤b)
    (C:ContinuousOn (WV F G) (Icc a b)) (D:∀u∈Ioo a b,HasDerivAt (WV F G) 0 u):
    WV F G a=WV F G b:=by
  have e:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ab C D intervalIntegrable_const
  have z:WV F G b-WV F G a=0:=by simpa using e.symm
  exact (sub_eq_zero.mp z).symm
#print axioms boundary_W
end AdS5CFT4.Gauge.Chaos.Star
