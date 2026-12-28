import AdS5CFT4.Gauge.AxionScreenTrialEnergy
/-! Genuine local positive ground-state transform for all real radial
profiles, not just the rational test profile. Exact derivative boundary
work is retained. After its controlled two endpoint limits vanish, the
positive polynomial barrier implies m²≥23/2 for the Rayleigh infimum. -/
noncomputable section
namespace AdS5CFT4.Gauge.AxionScreen
open Real Set Filter MeasureTheory
open scoped Topology Interval

def boundaryWork(f:ℝ→ℝ)(u:ℝ):ℝ:=J u/G u*(f u)^2
def workDeriv(f d:ℝ→ℝ)(u:ℝ):ℝ:=
    ((DJ u*G u-J u*DG u)/(G u)^2)*(f u)^2+J u/G u*(2*f u*d u)

theorem work_jet {f d:ℝ→ℝ}{u:ℝ}(h:0<u)(h1:u<1)(D:HasDerivAt f (d u) u):
    HasDerivAt (boundaryWork f) (workDeriv f d u) u:=by
  have E:=((J_jet u).div (G_jet u) (G_positive h h1.le).ne').mul (D.pow 2)
  convert E using 1 <;>first | rfl | simp [workDeriv] | ring

theorem p_pos {u:ℝ}(h:0<u)(h1:u<1):0<p u:=by
  unfold p
  apply div_pos _ (by positivity)
  have A:u^4<1^4:=pow_lt_pow_left₀ h1 h.le (by decide :4≠0)
  norm_num at A;linarith

theorem local_identity {u:ℝ}(h:0<u)(h1:u<1)(f d:ℝ→ℝ):
    p u*(d u)^2-(23/2)*w u*(f u)^2=
      p u*(d u-DG u/G u*f u)^2+workDeriv f d u+
        (-DJ u-(23/2)*w u*G u)/G u*(f u)^2:=by
  have A:=J_exact h
  unfold workDeriv
  rw [←A]
  field_simp [(G_positive h h1.le).ne'];ring

theorem local_lower {u:ℝ}(h:0<u)(h1:u<1)(f d:ℝ→ℝ):
    (23/2)*w u*(f u)^2+workDeriv f d u≤p u*(d u)^2:=by
  have B:=local_identity h h1 f d
  have A:=mul_nonneg (p_pos h h1).le (sq_nonneg (d u-DG u/G u*f u))
  have C:=mul_nonneg (div_nonneg (barrier_radial h h1) (G_positive h h1.le).le) (sq_nonneg (f u))
  linarith

theorem work_lower_limit {f:ℝ→ℝ}{c:ℝ}(F:Tendsto (fun u=>f u/u^4) (𝓝[>] (0:ℝ)) (𝓝 c)):
    Tendsto (boundaryWork f) (𝓝[>] 0) (𝓝 0):=by
  have U:Tendsto (fun u:ℝ=>u) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have C:Continuous J:=by unfold J H P DP;fun_prop
  have PC:Continuous P:=by unfold P;fun_prop
  have J0:Tendsto J (𝓝[>] 0) (𝓝 (J 0)):=C.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have P0: P 0=1:=by norm_num [P]
  have T:=(J0.div (PC.continuousAt.tendsto.comp (U.pow 2)) (by simpa [P] using (one_ne_zero: (1:ℝ)≠0))).mul
      ((F.pow 2).mul (U.pow 4))
  have E:Tendsto (fun u=>J u/P (u^2)*((f u/u^4)^2*u^4)) (𝓝[>] 0) (𝓝 0):=by simpa [P0] using T
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin] with u (h:0<u)
  unfold boundaryWork G
  by_cases hu:P (u^2)=0
  · simp [hu]
  · field_simp [hu,h.ne'] <;>ring

theorem work_upper_limit {f:ℝ→ℝ}{c:ℝ}(F:Tendsto f (𝓝[<] (1:ℝ)) (𝓝 c)):
    Tendsto (boundaryWork f) (𝓝[<] 1) (𝓝 0):=by
  have C:Continuous J:=by unfold J H P DP;fun_prop
  have GC:Continuous G:=by unfold G P;fun_prop
  have J1:J 1=0:=by simp [J]
  have G1:(G 1)≠0:=(G_positive (by norm_num) le_rfl).ne'
  have A:Tendsto J (𝓝[<] (1:ℝ)) (𝓝 0):=by rw [←J1];exact C.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have B:Tendsto G (𝓝[<] (1:ℝ)) (𝓝 (G 1)):=GC.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  change Tendsto (fun u=>J u/G u*(f u)^2) _ _
  simpa using (A.div B G1).mul (F.pow 2)
#print axioms local_identity
#print axioms local_lower
#print axioms work_lower_limit
#print axioms work_upper_limit
end AdS5CFT4.Gauge.AxionScreen
