import AdS5CFT4.Perturbative.BassoResolventSlope
import AdS5CFT4.Perturbative.BassoOneLoopSlope
/-! # Independent weak-end comparison
The powers vanishing at Λ=0 must be cancelled before taking the Bessel
ratio limit. Continuity of the remaining entire series is proved by a
factorial majorant. For twist two this reproduces the actual independent
4d light-ray integral, not a harmonic-number interpolation by fiat. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Basso
open Real Filter Set
open scoped Topology
open AdS5CFT4.Localization.WilsonChiralBessel AdS5CFT4.Localization.ChiralEdgeLimit
open AdS5CFT4.Localization.ChiralBesselRecurrence
set_option linter.unusedSimpArgs false
theorem thick_at_zero (j:ℕ):Tendsto (fun L:ℝ=>thick j (L^2/4)) (𝓝[>] 0) (𝓝 (1/(j.factorial:ℝ))):=by
  have D:Tendsto (fun L:ℝ=>∑'n,a j n (L^2/4)) (𝓝[>] 0) (𝓝 (∑'n,a j n 0)):=by
    apply tendsto_tsum_of_dominated_convergence (summable_a j (by norm_num: (0:ℝ)≤1))
    · intro n;have T:Continuous (fun L:ℝ=>a j n (L^2/4)):=by unfold a;fun_prop
      have C:=T.continuousAt (x:=0)
      have U:Tendsto (fun L:ℝ=>a j n (L^2/4)) (𝓝[>] 0) (𝓝 (a j n ((0:ℝ)^2/4))):=C.tendsto.mono_left nhdsWithin_le_nhds
      simpa only [zero_pow (by decide:2≠0),zero_div] using U
    · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),(gt_mem_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with L LL LT n
      change 0<L at LL;unfold a;rw [Real.norm_of_nonneg (by positivity)]
      apply div_le_div_of_nonneg_right _ (by positivity);apply pow_le_pow_left₀ (by positivity)
      nlinarith [mul_nonneg (by linarith:0≤1-L) (by linarith:0≤1+L)]
  have Z:(∑'n,a j n 0)=1/(j.factorial:ℝ):=by
    rw [tsum_eq_single 0 (fun n h=>by simp [a,zero_pow h])];simp [a]
  rwa [Z] at D

theorem weak_slope {j:ℕ} (J:0<j):
    Tendsto (fun L:ℝ=>ratioSlope j L/L^2) (𝓝[>] 0) (𝓝 (1/(2*j*(j+1)))):=by
  have N:(j:ℝ)≠0:=by exact_mod_cast J.ne'
  have V:=(thick_at_zero (j+1)).div ((thick_at_zero j).const_mul (2*(j:ℝ))) (by positivity)
  rw [show 1/(↑(j+1).factorial:ℝ)/(2*j*(1/(j.factorial:ℝ)))=1/(2*j*(j+1)) by
    rw [Nat.factorial_succ];push_cast;field_simp [N,show (j.factorial:ℝ)≠0 by positivity]] at V
  apply V.congr';filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with L LL
  change 0<L at LL
  change thick (j+1) (L^2/4)/(2*(j:ℝ)*thick j (L^2/4))=_
  unfold ratioSlope bessel edgeI
  have Q:√(L^2/4)=L/2:=by rw [show L^2/4=(L/2)^2 by ring,sqrt_sq (by positivity)]
  rw [Q,pow_succ]
  have P:thick j (L^2/4)≠0:=by
    have H:=first_term_pos j LL;unfold bessel edgeI at H;exact (mul_ne_zero_iff.mp H.ne').2
  field_simp [LL.ne',N,P] <;> ring

theorem twist_two_weak_match:
    Tendsto (fun L:ℝ=>ratioSlope 2 L/L^2) (𝓝[>] 0) (𝓝 (1/12)) ∧
    Tendsto (fun s=>SL2.Mellin.continued 1 s/s) (𝓝[>] 0) (𝓝 (1/12)):=by
  exact ⟨by convert weak_slope (by norm_num:0<2) using 1 <;>norm_num,SL2.Mellin.small_spin_limit 1⟩
end AdS5CFT4.Perturbative.Basso
#print axioms AdS5CFT4.Perturbative.Basso.twist_two_weak_match
