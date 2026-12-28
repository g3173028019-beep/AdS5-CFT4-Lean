import AdS5CFT4.Gauge.SO5UpliftScalarWave
/-! Two explicit physical towers for the nonround internal scalar
operator: sine^ℓ and cosine·sine^ℓ, multiplied by an S4 scalar
harmonic. For integer ℓ they are restrictions of homogeneous
harmonic Cartesian polynomials of degree k=ℓ or ℓ+1.
The actual first and second jets and radial equations do not assume
the round-spectrum eigenvalues. The S4 harmonic itself is input.
-/
noncomputable section
namespace AdS5CFT4.Gauge.SO5Uplift
open Real Set
def cotTheta(t:ℝ):ℝ:=cos t/sin t
def baseMode(l t:ℝ):ℝ:=(sin t)^l
def basePrime(l t:ℝ):ℝ:=l*cotTheta t*baseMode l t
def baseSecondMode(l t:ℝ):ℝ:=
  l*(-(sin t^2)⁻¹)*baseMode l t+l*cotTheta t*basePrime l t
theorem cot_jet {t:ℝ}(ht:t∈Ioo 0 π):
    HasDerivAt cotTheta (-(sin t^2)⁻¹) t:=by
  unfold cotTheta
  apply ((hasDerivAt_cos t).div (hasDerivAt_sin t) (sine_pos ht).ne').congr_deriv
  field_simp [(sine_pos ht).ne']
  nlinarith [sin_sq_add_cos_sq t]
theorem base_mode_jet(l:ℝ){t:ℝ}(ht:t∈Ioo 0 π):
    HasDerivAt (baseMode l) (basePrime l t) t:=by
  unfold baseMode basePrime cotTheta
  have h:=((hasDerivAt_rpow_const (p:=l) (Or.inl (sine_pos ht).ne')).comp t (hasDerivAt_sin t))
  apply h.congr_deriv
  rw [rpow_sub (sine_pos ht),rpow_one]
  unfold baseMode
  ring
theorem base_prime_jet(l:ℝ){t:ℝ}(ht:t∈Ioo 0 π):
    HasDerivAt (basePrime l) (baseSecondMode l t) t:=by
  unfold basePrime baseSecondMode
  apply (((cot_jet ht).const_mul l).mul (base_mode_jet l ht)).congr_deriv
  rfl
theorem round_base(l:ℝ){t:ℝ}(ht:t∈Ioo 0 π):
    roundMode l (baseMode l t) (basePrime l t) (baseSecondMode l t) t=
      -l*(l+4)*baseMode l t:=by
  unfold roundMode baseSecondMode basePrime cotTheta
  field_simp [(sine_pos ht).ne']
  rw [show cos t^2=1-sin t^2 by linarith [sin_sq_add_cos_sq t]]
  ring
def oddMode(l t:ℝ):ℝ:=cos t*baseMode l t
def oddPrime(l t:ℝ):ℝ:= -sin t*baseMode l t+cos t*basePrime l t
def oddSecond(l t:ℝ):ℝ:= -cos t*baseMode l t-2*sin t*basePrime l t+cos t*baseSecondMode l t
theorem odd_mode_jet(l:ℝ){t:ℝ}(ht:t∈Ioo 0 π):
    HasDerivAt (oddMode l) (oddPrime l t) t:=by
  exact (hasDerivAt_cos t).mul (base_mode_jet l ht)
theorem odd_prime_jet(l:ℝ){t:ℝ}(ht:t∈Ioo 0 π):
    HasDerivAt (oddPrime l) (oddSecond l t) t:=by
  unfold oddPrime oddSecond
  apply ((((hasDerivAt_sin t).neg).mul (base_mode_jet l ht)).add
    ((hasDerivAt_cos t).mul (base_prime_jet l ht))).congr_deriv
  simp only [Pi.neg_apply]
  ring
theorem round_odd(l:ℝ){t:ℝ}(ht:t∈Ioo 0 π):
    roundMode l (oddMode l t) (oddPrime l t) (oddSecond l t) t=
      -(l+1)*(l+1+4)*oddMode l t:=by
  unfold roundMode oddMode oddPrime oddSecond baseSecondMode basePrime cotTheta
  field_simp [(sine_pos ht).ne']
  rw [show cos t^2=1-sin t^2 by linarith [sin_sq_add_cos_sq t]]
  ring
theorem actual_base_tower {a t:ℝ}(ha:0<a)(hn:3*a^6=1)(ht:t∈Ioo 0 π)(l:ℕ):
    rawTenScalar a (splitMass a l l) l (baseMode l) (basePrime l) t=0:=
  split_harmonic ha hn ht l l (baseMode l) (basePrime l) (baseSecondMode l t)
    (base_prime_jet l ht) (base_mode_jet l ht) (round_base l ht)
theorem actual_odd_tower {a t:ℝ}(ha:0<a)(hn:3*a^6=1)(ht:t∈Ioo 0 π)(l:ℕ):
    rawTenScalar a (splitMass a ((l:ℝ)+1) l) l (oddMode l) (oddPrime l) t=0:=
  split_harmonic ha hn ht ((l:ℝ)+1) l (oddMode l) (oddPrime l) (oddSecond l t)
    (odd_prime_jet l ht) (odd_mode_jet l ht) (round_odd l ht)
theorem mass_in_AdS_units {a:ℝ}(ha:0<a)(k l:ℝ):
    (nonroundRadius a)^2*splitMass a k l=2*k*(k+4)-4/3*l*(l+3):=by
  rw [nonroundRadius,sq_sqrt (by positivity)]
  unfold splitMass;field_simp [ha.ne'];ring
theorem first_nonround_split {a:ℝ}(ha:0<a):
    (nonroundRadius a)^2*splitMass a 1 0=10 ∧
    (nonroundRadius a)^2*splitMass a 1 1=14/3:=by
  rw [mass_in_AdS_units ha,mass_in_AdS_units ha];norm_num
/-- Standard external mass formula (Δ−2)^2=4+m²L².
The first round degree-one scalar multiplet splits into SO5 singlet
and fiveplet dimensions 2+√14 and 2+√(26/3), respectively. -/
theorem first_dimension_readout {a:ℝ}(ha:0<a):
    (2+sqrt (4+(nonroundRadius a)^2*splitMass a 1 0))=2+sqrt 14 ∧
    (2+sqrt (4+(nonroundRadius a)^2*splitMass a 1 1))=2+sqrt (26/3):=by
  obtain ⟨u,v⟩:=first_nonround_split ha
  rw [u,v];norm_num
#print axioms actual_base_tower
#print axioms actual_odd_tower
#print axioms first_dimension_readout
end AdS5CFT4.Gauge.SO5Uplift
