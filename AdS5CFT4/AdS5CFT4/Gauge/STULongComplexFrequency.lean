import AdS5CFT4.Gauge.STULongExteriorExistence
/-! Exact complex-frequency singular set of the physical Cramer
reduction. For real nonzero spatial momentum, the only possible
coordinate singularities occur on the imaginary s axis
(real Fourier frequency). This is not exclusion of normalizable
growing modes; it supplies the nonsingular *exterior ODE*
throughout the open retarded spectral half-plane. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex AdS5CFT4.Moduli.STU Set

theorem det_read_complex(M:Base)(B:BgJet)(s:ℂ)(k:ℝ):
    conDet M B s (Complex.I*(k:ℂ))=
      ((-(radialAlpha M B)*k^2/M.C:ℝ):ℂ)-((radialGamma M B/M.A:ℝ):ℂ)*s^2:=by
  unfold conDet
  push_cast
  rw [mul_pow,Complex.I_sq];ring
theorem det_complex_parts(M:Base)(B:BgJet)(s:ℂ)(k:ℝ):
    let x:=radialAlpha M B*k^2/M.C
    let y:=radialGamma M B/M.A
    (conDet M B s (Complex.I*(k:ℂ))).re= -x-y*(s.re^2-s.im^2)∧
    (conDet M B s (Complex.I*(k:ℂ))).im= -2*y*s.re*s.im:=by
  rw [det_read_complex]
  dsimp only
  norm_num [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,pow_two]
  constructor <;>ring
theorem actual_complex_det_zero_iff(M:Base)(B:BgJet)(α:0<radialAlpha M B)(γ:0<radialGamma M B)(s:ℂ)(k:ℝ)(hk:k≠0):
    conDet M B s (Complex.I*(k:ℂ))=0 ↔
      s.re=0∧(radialGamma M B/M.A)*s.im^2=radialAlpha M B*k^2/M.C:=by
  have x:0<radialAlpha M B*k^2/M.C:=div_pos (mul_pos α (sq_pos_of_ne_zero hk)) M.Cpos
  have y:0<radialGamma M B/M.A:=div_pos γ M.Apos
  have E:=det_complex_parts M B s k
  constructor
  · intro H;rw [H] at E
    simp only [ofReal_zero,zero_re,zero_im] at E
    have B0:s.re=0∨s.im=0:=by
      have F:(-2*(radialGamma M B/M.A))*s.re*s.im=0:=E.2.symm
      rcases mul_eq_zero.mp F with L|R
      · exact Or.inl ((mul_eq_zero.mp L).resolve_left (mul_ne_zero (by norm_num) y.ne'))
      · exact Or.inr R
    rcases B0 with R|I
    · refine ⟨R,?_⟩
      rw [R] at E
      nlinarith [E.1]
    · rw [I] at E
      have J:0≤radialGamma M B/M.A*s.re^2:=mul_nonneg y.le (sq_nonneg _)
      exfalso;nlinarith [E.1]
  · rintro ⟨R,I⟩
    apply Complex.ext
    · rw [E.1,R];norm_num;nlinarith
    · rw [E.2,R];simp
theorem physical_complex_det{Q:Charge}{h r:ℝ}(hp:0<h)(hr:h<r)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(s:ℂ)(k:ℝ)(hk:k≠0)(hs:s.re≠0):
    let M:=rationalBase Q (horizonM Q h) r (hp.trans hr) qp (physical_ap hp hr qp temp)
    conDet M (physicalBGJet Q (horizonM Q h) r) s (Complex.I*(k:ℂ))≠0:=by
  dsimp only
  apply mt (actual_complex_det_zero_iff _ _ ?_ ?_ s k hk).mp
  · exact fun H=>hs H.1
  · unfold radialAlpha
    exact div_pos (exterior_aprime hp hr qp temp) (physical_ap hp hr qp temp)
  · unfold radialGamma
    change 0<PD Q r/pPoly Q r
    unfold PD c w
    positivity [hp.trans hr,Ppos (hp.trans hr) qp,Bpos (hp.trans hr) qp 0,Bpos (hp.trans hr) qp 1,Bpos (hp.trans hr) qp 2]
theorem actual_complex_phys_smooth{Q:Charge}{h r:ℝ}(hp:0<h)(hr:h<r)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(s:ℂ)(k:ℝ)(hk:k≠0)(hs:s.re≠0)(a:State15):
    ContDiffAt ℝ 1 (physSlope Q h qp s (k:ℂ)) (r,a):=by
  have ap:=physical_ap hp hr qp temp
  apply state_slope_smooth
  · exact physical_smooth_data Q _ r qp (hp.trans hr) ap
  · rw [actual_safe_base Q _ r qp (hp.trans hr) ap]
    exact physical_complex_det hp hr qp temp s k hk hs
theorem actual_complex_local_state{Q:Charge}{h r:ℝ}(hp:0<h)(hr:h<r)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(s:ℂ)(k:ℝ)(hk:k≠0)(hs:s.re≠0)(a:State15):
    ∃u:ℝ→State15,u r=a∧∃ε>0,ε<r-h∧∀t∈Ioo (r-ε) (r+ε),
      HasDerivAt u (physSlope Q h qp s (k:ℂ) (t,u t)) t:=by
  have ap:=physical_ap hp hr qp temp
  have H:=physical_smooth_data Q (horizonM Q h) r qp (hp.trans hr) ap
  have hn:conDet (safeBase Q (horizonM Q h) qp r) (physicalBGJet Q (horizonM Q h) r) s (Complex.I*(k:ℂ))≠0:=by
    rw [actual_safe_base Q _ r qp (hp.trans hr) ap]
    exact physical_complex_det hp hr qp temp s k hk hs
  obtain ⟨u,U,δ,dp,J⟩:=local_state_exists (safeBase Q (horizonM Q h) qp) _ _ _ _ s (k:ℂ) r a H hn
  let ε:=min δ ((r-h)/2)
  refine ⟨u,U,ε,lt_min dp (by linarith),(min_le_right ..).trans_lt (by linarith),?_⟩
  intro t ht
  have le:ε≤δ:=min_le_left ..
  exact J t ⟨by linarith [ht.1],by linarith [ht.2]⟩
#print axioms actual_complex_det_zero_iff
#print axioms actual_complex_local_state
end AdS5CFT4.Gauge.STULongDual
