import AdS5CFT4.Moduli.D3ShellNoiseIID
/-! Quantitative regime of the finite-center shell variance. The
singlet mean is exact, but the second moment has a boundary-layer
enhancement. Joint N and radius limits are kept explicitly separate.
This is a variance criterion, not a lower tail-probability theorem. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi.Shell.Noise
open Real Filter Set MeasureTheory ProbabilityTheory
open scoped Topology BigOperators

def noise(N:ℕ)(t:ℝ):ℝ:=(second t-1)/(N:ℝ)
def shellScale(N:ℕ)(t:ℝ):ℝ:=(N:ℝ)*(1-t^2)^3

theorem shell_scaled_identity {N:ℕ}(Np:0<N){t:ℝ}(tp:0≤t)(tl:t<1):
    shellScale N t*noise N t=(3-t^2)/3-(1-t^2)^3:=by
  have d:0<1-t^2:=by nlinarith [mul_pos (sub_pos.mpr tl) (by linarith:0<1+t)]
  have Nn:(N:ℝ)≠0:=by exact_mod_cast Np.ne'
  unfold shellScale noise second
  field_simp [Nn,d.ne'] <;>ring

theorem near_shell_scaled_bounds {N:ℕ}(Np:0<N){t:ℝ}(tp:0≤t)(tl:t<1)(close:1/2≤t^2):
    1/2≤shellScale N t*noise N t ∧ shellScale N t*noise N t≤1:=by
  rw [shell_scaled_identity Np tp tl]
  let d:=1-t^2
  have dp:0≤d:=by unfold d;nlinarith
  have d1:d≤1/2:=by unfold d;linarith
  have cube:d^3≤(1/2:ℝ)^3:=pow_le_pow_left₀ dp d1 3
  have E:(3-t^2)/3-(1-t^2)^3=2/3+d/3-d^3:=by unfold d;ring
  rw [E]
  constructor <;>nlinarith [pow_nonneg dp 3]

theorem near_shell_variance_bounds {N:ℕ}(Np:0<N){t:ℝ}(tp:0≤t)(tl:t<1)(close:1/2≤t^2):
    1/(2*shellScale N t)≤noise N t ∧ noise N t≤1/shellScale N t:=by
  have d:0<1-t^2:=by nlinarith [mul_pos (sub_pos.mpr tl) (by linarith:0<1+t)]
  have sp:0<shellScale N t:=mul_pos (by exact_mod_cast Np) (pow_pos d 3)
  obtain ⟨lo,hi⟩:=near_shell_scaled_bounds Np tp tl close
  constructor
  · apply (div_le_iff₀ (by positivity:0<2*shellScale N t)).2
    nlinarith only [lo]
  · apply (le_div_iff₀ sp).2
    simpa [mul_comm] using hi

/-- A joint limit with N(1−t²)³→c>0 leaves an O(1) variance
2/(3c). Equivalently the root mean square does not uniformly vanish
on the shell approach scale (1−t²)~N^(-1/3). -/
theorem joint_limit {ι:Type*}{F:Filter ι}{N:ι→ℕ}{t:ι→ℝ}{c:ℝ}(cp:0<c)
    (regular:∀ᶠ i in F,0<N i ∧ 0≤t i ∧ t i<1)
    (T:Tendsto t F (𝓝 1))
    (S:Tendsto (fun i=>shellScale (N i) (t i)) F (𝓝 c)):
    Tendsto (fun i=>noise (N i) (t i)) F (𝓝 (2/(3*c))) :=by
  have A:=(((T.pow 2).const_sub (3:ℝ)).div_const 3).sub (((T.pow 2).const_sub (1:ℝ)).pow 3)
  have aa:Tendsto (fun i=>(3-(t i)^2)/3-(1-(t i)^2)^3) F (𝓝 (2/3)):=by convert A using 1;norm_num
  have E:=aa.div S cp.ne'
  have limit: (2/3:ℝ)/c=2/(3*c):=by ring
  rw [limit] at E
  apply E.congr'
  filter_upwards [regular] with i h
  have id:=shell_scaled_identity h.1 h.2.1 h.2.2
  change ((3-t i^2)/3-(1-t i^2)^3)/shellScale (N i) (t i)=noise (N i) (t i)
  rw [←id]
  have d:0<1-(t i)^2:=by nlinarith [mul_pos (sub_pos.mpr h.2.2) (by linarith [h.2.1]:0<1+t i)]
  have p:0<shellScale (N i) (t i):=mul_pos (by exact_mod_cast h.1) (pow_pos d 3)
  field_simp [p.ne']

theorem actual_near_shell_bounds {N:ℕ}(Np:0<N){h C R a:ℝ}(Cn:C≠0)(Rp:0<R)(ap:0≤a)(ar:a<R)
    (close:1/2≤(a/R)^2)(u:D3Transverse)(un:‖u‖=1):
    let V:=variance (actualRatio N h C R a u) (ensemble N)
    1/(2*shellScale N (a/R))≤V ∧ V≤1/shellScale N (a/R):=by
  dsimp only
  rw [(actual_ratio_variance N Np Cn Rp ap ar u un).1]
  exact near_shell_variance_bounds Np (div_nonneg ap Rp.le) ((div_lt_one Rp).mpr ar) close

#print axioms shell_scaled_identity
#print axioms near_shell_variance_bounds
#print axioms joint_limit
#print axioms actual_near_shell_bounds
end AdS5CFT4.Moduli.Multi.Shell.Noise
