import AdS5CFT4.Gauge.RNDiracDGR
/-! Physical IR powers versus log oscillations. A negative squared
indicial exponent gives two actual oscillatory power solutions, not
a bosonic BF-instability theorem or a global Fermi-surface condition. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNDirac
open Real Complex
theorem imaginary_root {x:ℝ}(h:x≤0):
    (I*(Real.sqrt (-x):ℂ))^2=(x:ℂ):=by
  rw [mul_pow,Complex.I_sq,←Complex.ofReal_pow,sq_sqrt (neg_nonneg.mpr h)]
  push_cast;ring
theorem real_root {x:ℝ}(h:0≤x):((Real.sqrt x:ℂ))^2=(x:ℂ):=by
  rw [←Complex.ofReal_pow,sq_sqrt h]
theorem radial_phase_modulus (σ:ℝ){z:ℝ}(zp:0<z):
    ‖radialPower (1/2+I*(σ:ℂ)) z‖=Real.sqrt z:=by
  unfold radialPower
  rw [Complex.norm_exp]
  have E:(((1/2:ℂ)+I*(σ:ℂ))*(Real.log z:ℂ)).re=Real.log z/2:=by
    simp [Complex.mul_re];ring
  rw [E]
  apply (pow_left_inj₀ (Real.exp_pos _).le (Real.sqrt_nonneg _) (by decide: (2:ℕ)≠0)).mp
  rw [sq_sqrt zp.le,pow_two,←Real.exp_add,show Real.log z/2+Real.log z/2=Real.log z by ring,Real.exp_log zp]
theorem radial_log_rotation(σ:ℝ){z:ℝ}(zp:0<z):
    radialPower (1/2+I*(σ:ℂ)) z=
      radialPower (1/2) z*Complex.exp (I*(σ*Real.log z:ℝ)):=by
  unfold radialPower
  rw [add_mul,Complex.exp_add]
  congr 1
  push_cast;ring
theorem dgr_oscillatory_modes {L H a k:ℝ}(lp:0<L)(hp:0<H)(s:Fin 2)
    (h:dgrNuSq L H a k s<0):
    ∃σ:ℝ,0<σ ∧
      ∀sign:ℝ,sign^2=1→∃u:V2,u≠0 ∧ ∀Y:Ix→ℝ,0<Y 0→
        spinField (1/2+I*(sign*σ:ℝ)) 0 k (embed s u) Y≠0 ∧
        fullAction (radiusIR L) (H/L) (AdS5CFT4.Moduli.Charge.eIR L H a) (dgrMass L) dgrCharge (dgrPauli L)
          (1/2+I*(sign*σ:ℝ)) 0 k (embed s u) Y=0:=by
  let σ:=Real.sqrt (-dgrNuSq L H a k s)
  refine ⟨σ,sqrt_pos.mpr (neg_pos.mpr h),?_⟩
  intro sign S
  apply actual_DGR_mode lp hp k s
  push_cast
  rw [show I*((sign:ℂ)*(σ:ℂ))=(sign:ℂ)*(I*(σ:ℂ)) by ring,mul_pow,←Complex.ofReal_pow,S,Complex.ofReal_one,one_mul]
  exact imaginary_root h.le
theorem dgr_candidate_rates {L H a k:ℝ}(lp:0<L)(hp:0<H)(ext:a^2*L^2=6*H^6)(s:Fin 2)
    (K:(dgrMomentum L H a k s)^2=4*H^2/L^4):
    ∀sign:ℝ,sign^2=1→∃u:V2,u≠0 ∧ ∀Y:Ix→ℝ,0<Y 0→
      spinField (1/2+(sign/12:ℝ)) 0 k (embed s u) Y≠0 ∧
      fullAction (radiusIR L) (H/L) (AdS5CFT4.Moduli.Charge.eIR L H a) (dgrMass L) dgrCharge (dgrPauli L)
        (1/2+(sign/12:ℝ)) 0 k (embed s u) Y=0:=by
  intro sign S
  apply actual_DGR_mode lp hp k s
  rw [←Complex.ofReal_pow,div_pow,S,dgr_candidate_exact lp hp ext s K]
  norm_num
#print axioms radial_phase_modulus
#print axioms dgr_oscillatory_modes
#print axioms dgr_candidate_rates
end AdS5CFT4.Gauge.RNDirac
