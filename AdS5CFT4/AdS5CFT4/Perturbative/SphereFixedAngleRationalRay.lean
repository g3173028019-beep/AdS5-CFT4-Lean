import AdS5CFT4.Perturbative.SphereFixedAngleEnvelope

/-! Explicit physical high-energy sequences for EVERY rational
nonforward/nonbackward angle fraction α=k/(k+l), β=l/(k+l),
k,l positive. Choose s=(k+l)n+1/2. Then s,αs,βs all stay
uniformly away from the actual sine zeros, including the
potentially suppressed numerator factors, not merely the string
poles in s. The leading result thus has a nonempty physical domain. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FixedAngle
open Real Filter Set
open scoped Topology

def fracA(k l:ℕ):ℝ:=(k:ℝ)/(k+l)
def fracB(k l:ℕ):ℝ:=(l:ℝ)/(k+l)
def ray(k l n:ℕ):ℝ:=((k+l)*n:ℕ)+1/2
def rayDelta(k l:ℕ):ℝ:=min (sin (π*(fracA k l/2))) (sin (π*(fracB k l/2)))

theorem fracA_pos {k l:ℕ}(hk:0<k)(hl:0<l):0<fracA k l:=by unfold fracA;positivity
theorem fracB_pos {k l:ℕ}(hk:0<k)(hl:0<l):0<fracB k l:=by unfold fracB;positivity

theorem frac_sum {k l:ℕ}(hk:0<k)(hl:0<l):fracA k l+fracB k l=1:=by
  unfold fracA fracB
  have H:0<(k:ℝ)+l:=by positivity
  rw [←add_div,div_self H.ne']

theorem ray_tendsto {k l:ℕ}(hk:0<k)(hl:0<l):Tendsto (ray k l) atTop atTop:=by
  have H:0<(k:ℝ)+l:=by positivity
  have T:=((tendsto_const_mul_atTop_of_pos H).2
    (tendsto_natCast_atTop_atTop (R:=ℝ)))
  apply (tendsto_atTop_add_const_right atTop (1/2:ℝ) T).congr
  intro n
  unfold ray
  push_cast
  rfl

theorem ray_fracA {k l:ℕ}(hk:0<k)(hl:0<l)(n:ℕ):fracA k l*ray k l n=(k*n:ℕ)+fracA k l/2:=by
  unfold fracA ray
  push_cast
  field_simp [show (k:ℝ)+l≠0 by positivity]
  <;>ring

theorem ray_fracB {k l:ℕ}(hk:0<k)(hl:0<l)(n:ℕ):fracB k l*ray k l n=(l*n:ℕ)+fracB k l/2:=by
  unfold fracB ray
  push_cast
  field_simp [show (k:ℝ)+l≠0 by positivity]
  <;>ring

theorem periodic_abs_sin (n:ℕ)(r:ℝ):|sin (π*((n:ℝ)+r))|=|sin (π*r)|:=by
  rw [show π*((n:ℝ)+r)=π*r+n*π by ring,sin_add_nat_mul_pi,abs_mul,abs_pow]
  norm_num

theorem ray_sine (k l n:ℕ):|sin (π*ray k l n)|=1:=by
  rw [ray,periodic_abs_sin,show π*(1/2)=π/2 by ring,sin_pi_div_two]
  simp

theorem ray_delta_pos {k l:ℕ}(hk:0<k)(hl:0<l):0<rayDelta k l:=by
  have ha:=fracA_pos hk hl
  have hb:=fracB_pos hk hl
  have H:=frac_sum hk hl
  unfold rayDelta
  refine lt_min (sin_pos_of_pos_of_lt_pi (by positivity) ?_) (sin_pos_of_pos_of_lt_pi (by positivity) ?_)
  · have e:fracA k l/2<1:=by linarith
    nlinarith [mul_lt_mul_of_pos_left e pi_pos]
  · have e:fracB k l/2<1:=by linarith
    nlinarith [mul_lt_mul_of_pos_left e pi_pos]

theorem ray_safe {k l:ℕ}(hk:0<k)(hl:0<l)(n:ℕ):
    safeAngles (fracA k l) (fracB k l) (ray k l n) (rayDelta k l):=by
  have D:=ray_delta_pos hk hl
  have a:0<sin (π*(fracA k l/2)):=D.trans_le (min_le_left _ _)
  have b:0<sin (π*(fracB k l/2)):=D.trans_le (min_le_right _ _)
  unfold safeAngles
  rw [ray_sine,ray_fracA hk hl,ray_fracB hk hl,periodic_abs_sin,periodic_abs_sin,abs_of_pos a,abs_of_pos b]
  exact ⟨(min_le_left _ _).trans (sin_le_one _),min_le_left _ _,min_le_right _ _⟩

theorem rational_rate {k l:ℕ}(hk:0<k)(hl:0<l):
    Tendsto (fun n:ℕ=>log |physicalAmplitude (fracA k l) (fracB k l) (ray k l n)|/ray k l n)
      atTop (𝓝 (2*entropyRate (fracA k l) (fracB k l))):=
  log_amplitude_envelope (fracA_pos hk hl) (fracB_pos hk hl) (frac_sum hk hl)
    (ray_delta_pos hk hl) (ray_tendsto hk hl) (Eventually.of_forall (ray_safe hk hl))

theorem rational_envelope {k l:ℕ}(hk:0<k)(hl:0<l){ε:ℝ}(he:0<ε):
    ∀ᶠ n:ℕ in atTop,
      exp ((2*entropyRate (fracA k l) (fracB k l)-ε)*ray k l n)<
        |physicalAmplitude (fracA k l) (fracB k l) (ray k l n)| ∧
      |physicalAmplitude (fracA k l) (fracB k l) (ray k l n)| < 
        exp ((2*entropyRate (fracA k l) (fracB k l)+ε)*ray k l n):=
  amplitude_two_sided (fracA_pos hk hl) (fracB_pos hk hl) (frac_sum hk hl)
    (ray_delta_pos hk hl) he (ray_tendsto hk hl) (Eventually.of_forall (ray_safe hk hl))

theorem right_angle_rate:
    Tendsto (fun n:ℕ=>log |physicalAmplitude (1/2) (1/2) (2*(n:ℝ)+1/2)|/(2*(n:ℝ)+1/2))
      atTop (𝓝 (-2*log 2)):=by
  have T:=rational_rate (k:=1) (l:=1) (by decide) (by decide)
  have E:entropyRate (1/2) (1/2)= -log 2:=by unfold entropyRate;rw [log_div one_ne_zero (by norm_num),log_one];ring
  norm_num [fracA,fracB,ray,Nat.cast_mul,Nat.cast_add] at T
  rw [E] at T
  simpa [mul_neg] using T

#print axioms ray_safe
#print axioms rational_rate
#print axioms rational_envelope
#print axioms right_angle_rate
end AdS5CFT4.Perturbative.FixedAngle
