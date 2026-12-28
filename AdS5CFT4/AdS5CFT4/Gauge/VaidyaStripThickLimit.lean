import AdS5CFT4.Gauge.VaidyaStripCorner
import AdS5CFT4.Gauge.VaidyaSmoothShell
/-! Independent controlled smooth-shell crossing limit. If regular
stationary strip branches through the real finite-width shells have
uniformly bounded radial force and convergent endpoint jets at a
common positive radius, p_x is exactly conserved and the p_r
increment is O(ε). Thus their actual limiting jets satisfy the
same sharp-shell refraction law derived by split action stationarity.
Uniform branch existence/bounds and global minimality are not claimed. -/
noncomputable section
namespace AdS5CFT4.Gauge.Vaidya.Strip
open Real Filter Set MeasureTheory
open AdS5CFT4.Gauge.Vaidya
open scoped Topology Interval
theorem smooth_crossing_bound {L m₀ m₁ ε C:ℝ} (he:0<ε) {R u w:ℝ→ℝ}
    (DX:∀v∈Icc (0:ℝ) ε,HasDerivAt (fun t=>pX L (shellMass m₀ m₁ ε t) (R t) (u t) (w t)) 0 v)
    (DR:∀v∈Icc (0:ℝ) ε,HasDerivAt (fun t=>pR L (shellMass m₀ m₁ ε t) (R t) (u t) (w t))
      (forceR L (shellMass m₀ m₁ ε v) (R v) (u v) (w v)) v)
    (I:IntervalIntegrable (fun t=>forceR L (shellMass m₀ m₁ ε t) (R t) (u t) (w t)) volume 0 ε)
    (B:∀v∈Icc (0:ℝ) ε,‖forceR L (shellMass m₀ m₁ ε v) (R v) (u v) (w v)‖≤C):
    pX L m₁ (R ε) (u ε) (w ε)=pX L m₀ (R 0) (u 0) (w 0) ∧
      ‖pR L m₁ (R ε) (u ε) (w ε)-pR L m₀ (R 0) (u 0) (w 0)‖≤C*ε:=by
  have P:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v hv=>DX v (by simpa only [uIcc_of_le he.le] using hv))
    (continuous_const.intervalIntegrable 0 ε : IntervalIntegrable (fun _:ℝ=>(0:ℝ)) volume 0 ε)
  have S:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v hv=>DR v (by simpa only [uIcc_of_le he.le] using hv)) I
  rw [shell_future he m₀ m₁ le_rfl,shell_past he m₀ m₁ le_rfl] at P S
  refine ⟨?_,?_⟩
  · simp only [intervalIntegral.integral_zero] at P
    exact sub_eq_zero.mp P.symm
  · rw [←S]
    have K:=intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=fun t=>forceR L (shellMass m₀ m₁ ε t) (R t) (u t) (w t))
      (a:=0) (b:=ε) (C:=C) (fun v hv=>B v (Ioc_subset_Icc_self (by simpa only [uIoc_of_le he.le] using hv)))
    simpa only [sub_zero,abs_of_pos he] using K
theorem pref_limit {l:Filter ℝ} {L m r u w:ℝ} (hl:0<L) (hr:0<r) (Q:0<q L m r u w)
    {R U W:ℝ→ℝ} (R0:Tendsto R l (𝓝 r)) (U0:Tendsto U l (𝓝 u)) (W0:Tendsto W l (𝓝 w)):
    Tendsto (fun e=>pref L m (R e) (U e) (W e)) l (𝓝 (pref L m r u w)) :=by
  have Ar:Tendsto (fun e=>A L (R e)) l (𝓝 (A L r)):=(R0.pow 2).div_const (L^2)
  have Fr:Tendsto (fun e=>f L m (R e)) l (𝓝 (f L m r)):=by
    unfold f
    have D: Tendsto (fun e=>m/(R e)^2) l (𝓝 (m/r^2)):=
      tendsto_const_nhds.div (R0.pow 2) (pow_ne_zero 2 hr.ne')
    exact (((R0.pow 2).sub D).div_const (L^2))
  have C:Tendsto (fun e=>q L m (R e) (U e) (W e)) l (𝓝 (q L m r u w)):=
    ((Ar.mul (U0.pow 2)).sub Fr).add (W0.const_mul 2)
  exact Ar.div C.sqrt (sqrt_pos.mpr Q).ne'
theorem pX_limit {l:Filter ℝ} {L m r u w:ℝ} (hl:0<L) (hr:0<r) (Q:0<q L m r u w)
    {R U W:ℝ→ℝ} (R0:Tendsto R l (𝓝 r)) (U0:Tendsto U l (𝓝 u)) (W0:Tendsto W l (𝓝 w)):
    Tendsto (fun e=>pX L m (R e) (U e) (W e)) l (𝓝 (pX L m r u w)):=
  ((pref_limit hl hr Q R0 U0 W0).mul ((R0.pow 2).div_const (L^2))).mul U0
theorem limiting_smooth_refraction {L m₀ m₁ r u₀ w₀ u₁ w₁ C:ℝ} (hl:0<L) (hr:0<r)
    (Q₀:0<q L m₀ r u₀ w₀) (Q₁:0<q L m₁ r u₁ w₁)
    {R₀ U₀ W₀ R₁ U₁ W₁:ℝ→ℝ}
    (A₀:Tendsto R₀ (𝓝[>] (0:ℝ)) (𝓝 r))
    (B₀:Tendsto U₀ (𝓝[>] (0:ℝ)) (𝓝 u₀))
    (D₀:Tendsto W₀ (𝓝[>] (0:ℝ)) (𝓝 w₀))
    (A₁:Tendsto R₁ (𝓝[>] (0:ℝ)) (𝓝 r))
    (B₁:Tendsto U₁ (𝓝[>] (0:ℝ)) (𝓝 u₁))
    (D₁:Tendsto W₁ (𝓝[>] (0:ℝ)) (𝓝 w₁))
    (E:∀ᶠ ε in 𝓝[>] (0:ℝ),
      pX L m₁ (R₁ ε) (U₁ ε) (W₁ ε)=pX L m₀ (R₀ ε) (U₀ ε) (W₀ ε) ∧
      ‖pR L m₁ (R₁ ε) (U₁ ε) (W₁ ε)-pR L m₀ (R₀ ε) (U₀ ε) (W₀ ε)‖≤C*ε):
    u₁=u₀ ∧ w₁=refractedR L m₀ m₁ r w₀ ∧
      pV L m₁ r u₁ w₁-pV L m₀ r u₀ w₀=forceM L m₀ r u₀ w₀*(m₁-m₀):=by
  have PX0:=pX_limit hl hr Q₀ A₀ B₀ D₀
  have PX1:=pX_limit hl hr Q₁ A₁ B₁ D₁
  have X:pX L m₁ r u₁ w₁=pX L m₀ r u₀ w₀:=tendsto_nhds_unique PX1 (PX0.congr' (E.mono fun e he=>he.1.symm))
  have PR0:=pref_limit hl hr Q₀ A₀ B₀ D₀
  have PR1:=pref_limit hl hr Q₁ A₁ B₁ D₁
  have R0:Tendsto (fun ε=>‖pR L m₁ (R₁ ε) (U₁ ε) (W₁ ε)-pR L m₀ (R₀ ε) (U₀ ε) (W₀ ε)‖)
      (𝓝[>] (0:ℝ)) (𝓝 0):=by
    apply squeeze_zero' (Eventually.of_forall fun e=>norm_nonneg _) (E.mono fun e he=>he.2)
    have Z:Tendsto (fun e:ℝ=>e) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)):=tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using Z.const_mul C
  have R1:‖pR L m₁ r u₁ w₁-pR L m₀ r u₀ w₀‖=0:=tendsto_nhds_unique ((PR1.sub PR0).norm) R0
  have R:pR L m₁ r u₁ w₁=pR L m₀ r u₀ w₀:=sub_eq_zero.mp (norm_eq_zero.mp R1)
  have V:=(corner_refraction_iff hl hr Q₀ Q₁).mp ⟨X,R⟩
  exact ⟨V.1,V.2,shell_time_momentum_jump hl hr Q₀ Q₁ X R⟩
#print axioms smooth_crossing_bound
#print axioms limiting_smooth_refraction
end AdS5CFT4.Gauge.Vaidya.Strip
