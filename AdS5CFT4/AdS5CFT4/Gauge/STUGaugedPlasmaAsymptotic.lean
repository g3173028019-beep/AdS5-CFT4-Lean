import AdS5CFT4.Gauge.STUGaugedPlasmaBranch
import AdS5CFT4.Gauge.STUGaugedPlasmaPhysical
/-! Three genuinely existing local weak-gauge-coupling EFT
branches. Taking s=e*ell in the actual Maxwell-Ward characteristic
gives a plasmon pair at s/e→±i√(n²/w), mixed with a third slow
charge-orthogonal electric branch. Derivatives of ell give the
physical O(e²) damping, not a guessed relaxation time. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUGaugedPlasma
open Real Complex Filter
open scoped Topology
def gap(n:R2)(w:ℝ):ℝ:=Real.sqrt (nSq n/w)
def ac(S:Sigma)(n:R2):ℝ:=nForm S n/(2*nSq n)
def dc(S:Sigma)(n:R2):ℝ:=perpForm S n/nSq n

theorem polynomial_conv(S:Sigma)(n:R2)(w:ℝ)(e ell:ℂ):
    polynomial S n w e ell=P (traceS S:ℂ) (detS S:ℂ) (nSq n/w:ℝ) (perpForm S n/w:ℝ) (e,ell):=rfl

theorem gap_pos(n:R2)(w:ℝ)(wp:0<w)(np:n≠0):0<gap n w:=by
  unfold gap;exact Real.sqrt_pos.mpr (div_pos (n_pos n np) wp)

theorem square_oscillator(n:R2)(w:ℝ)(wp:0<w)(np:n≠0)(sg:ℝ)(H:sg^2=1):
    ((sg:ℂ)*Complex.I*(gap n w:ℂ))^2= -(nSq n/w:ℝ):=by
  rw [mul_pow,mul_pow,Complex.I_sq,←Complex.ofReal_pow,H,Complex.ofReal_one]
  unfold gap
  rw [←Complex.ofReal_pow,Real.sq_sqrt (div_nonneg (n_pos n np).le wp.le)]
  ring

theorem genuine_plasmon(S:Sigma)(n:R2)(w:ℝ)(wp:0<w)(np:n≠0)(sg:ℝ)(H:sg^2=1):
    ∃ f:ℂ→ℂ,f 0=(sg:ℂ)*Complex.I*(gap n w:ℂ)∧
      HasDerivAt f (-(ac S n:ℝ)) 0∧
      ∀ᶠ e:ℂ in 𝓝 0,polynomial S n w e (f e)=0:=by
  let r:ℂ:=(sg:ℂ)*Complex.I*(gap n w:ℂ)
  let c:ℂ:=(nSq n/w:ℝ)
  have C:c≠0:=Complex.ofReal_ne_zero.mpr (div_pos (n_pos n np) wp).ne'
  have sq:r^2= -c:=square_oscillator n w wp np sg H
  have r0:r^3+c*r=0:=by linear_combination r*sq
  have dR0:dR c r= -2*c:=by unfold dR;rw [sq];ring
  have dRpos:dR c r≠0:=by rw [dR0];exact mul_ne_zero (by norm_num) C
  obtain ⟨f,f0,df,P0⟩:=genuine_local_branch (traceS S:ℂ) (detS S:ℂ) c
    (perpForm S n/w:ℝ) r r0 dRpos
  refine ⟨f,f0,?_,P0⟩
  apply df.congr_deriv
  unfold dE ac
  rw [dR0,sq]
  dsimp [c]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr wp.ne',Complex.ofReal_ne_zero.mpr (n_pos n np).ne']
  have E:=n_form_plus_perp S n
  exact_mod_cast (by linarith [E] : -(traceS S * nSq n)+perpForm S n = -nForm S n)

theorem genuine_slow_branch(S:Sigma)(n:R2)(w:ℝ)(wp:0<w)(np:n≠0):
    ∃ f:ℂ→ℂ,f 0=0∧HasDerivAt f (-(dc S n:ℝ)) 0∧
      ∀ᶠ e:ℂ in 𝓝 0,polynomial S n w e (f e)=0:=by
  let c:ℂ:=(nSq n/w:ℝ)
  have C:c≠0:=Complex.ofReal_ne_zero.mpr (div_pos (n_pos n np) wp).ne'
  obtain ⟨f,f0,df,P0⟩:=genuine_local_branch (traceS S:ℂ) (detS S:ℂ) c
    (perpForm S n/w:ℝ) 0 (by ring) (by simpa [dR] using C)
  refine ⟨f,f0,?_,P0⟩
  apply df.congr_deriv
  unfold dc dE dR c
  push_cast
  norm_num
  field_simp [Complex.ofReal_ne_zero.mpr wp.ne',Complex.ofReal_ne_zero.mpr (n_pos n np).ne'] <;>ring

/-- Actual punctured slope in the physical growth parameter after
subtracting its O(e) oscillation. This is the genuine derivative
statement, rather than informally replacing o(e²) by zero. -/
theorem physical_growth_correction(f:ℂ→ℂ)(r a:ℂ)(F0:f 0=r)(d:HasDerivAt f a 0):
    Tendsto (fun e:ℂ=>(e*f e-e*r)/e^2) (𝓝[≠] (0:ℂ)) (𝓝 a):=by
  have D:=hasDerivAt_iff_tendsto_slope.mp d
  apply D.congr'
  filter_upwards [self_mem_nhdsWithin] with e E
  have en:e≠0:=E
  unfold slope
  simp only [sub_zero,smul_eq_mul,F0,vsub_eq_sub]
  field_simp [en] <;>ring

#print axioms genuine_plasmon
#print axioms genuine_slow_branch
#print axioms physical_growth_correction
end AdS5CFT4.Gauge.STUGaugedPlasma
