import AdS5CFT4.Perturbative.GiantChordNambu

/-! The selected interior straight chord is an actual smooth
worldsheet in the rotating ansatz; the freely ending second
plane angle is recovered from the zero angular current,
not held artificially constant. Only its rotating-frame
stationary family is claimed, not the full open string spectrum. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantChord
open Real Set MeasureTheory

def chord(ξ η:ℂ)(s:ℝ):ℂ:=ξ+(s:ℂ)*(η-ξ)
def cx(ξ η:ℂ)(s:ℝ):ℝ:=(chord ξ η s).re
def cy(ξ η:ℂ)(s:ℝ):ℝ:=(chord ξ η s).im
def dx(ξ η:ℂ):ℝ:=(η-ξ).re
def dy(ξ η:ℂ):ℝ:=(η-ξ).im

theorem chord_norm {ξ η:ℂ}{s:ℝ}(S:s∈Icc 0 1):
    ‖chord ξ η s‖≤ max ‖ξ‖ ‖η‖:=by
  have E:chord ξ η s=((1-s:ℝ):ℂ)*ξ+(s:ℂ)*η:=by unfold chord;push_cast;ring
  rw [E]
  calc
    _≤‖((1-s:ℝ):ℂ)*ξ‖+‖(s:ℂ)*η‖:=norm_add_le _ _
    _=(1-s)*‖ξ‖+s*‖η‖:=by
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
       abs_of_nonneg (sub_nonneg.mpr S.2),abs_of_nonneg S.1]
    _≤(1-s)*max ‖ξ‖ ‖η‖+s*max ‖ξ‖ ‖η‖:=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr S.2))
       (mul_le_mul_of_nonneg_left (le_max_right _ _) S.1)
    _=_:=by ring

def floorRadius(ξ η:ℂ):ℝ:=1-(max ‖ξ‖ ‖η‖)^2

theorem floor_pos {ξ η:ℂ}(X:‖ξ‖<1)(Y:‖η‖<1):0<floorRadius ξ η:=by
  unfold floorRadius
  have A:0≤ max ‖ξ‖ ‖η‖:=(norm_nonneg ξ).trans (le_max_left _ _)
  have B:=max_lt X Y
  nlinarith

theorem r_ge_floor {ξ η:ℂ}{s:ℝ}(S:s∈Icc 0 1):
    floorRadius ξ η≤r2 (cx ξ η s) (cy ξ η s):=by
  have A:=pow_le_pow_left₀ (norm_nonneg (chord ξ η s)) (chord_norm (ξ:=ξ) (η:=η) S) 2
  rw [Complex.sq_norm,Complex.normSq_apply] at A
  unfold floorRadius r2 cx cy
  nlinarith

theorem coordinate_jets(ξ η:ℂ)(s:ℝ):
    HasDerivAt (cx ξ η) (dx ξ η) s ∧ HasDerivAt (cy ξ η) (dy ξ η) s:=by
  have E:cx ξ η=fun z=>ξ.re+z*dx ξ η:=by
    funext z;simp [cx,chord,dx,Complex.add_re,Complex.mul_re,Complex.sub_re]
  have F:cy ξ η=fun z=>ξ.im+z*dy ξ η:=by
    funext z;simp [cy,chord,dy,Complex.add_im,Complex.mul_im,Complex.sub_im]
  rw [E,F]
  exact ⟨by simpa using ((hasDerivAt_id s).mul_const (dx ξ η)).const_add ξ.re,
    by simpa using ((hasDerivAt_id s).mul_const (dy ξ η)).const_add ξ.im⟩

def phaseRate(ξ η:ℂ)(ω s:ℝ):ℝ:=
  -ω*(cx ξ η s*dy ξ η-cy ξ η s*dx ξ η)/
    max (floorRadius ξ η) (r2 (cx ξ η s) (cy ξ η s))

def phase(ξ η:ℂ)(ω s:ℝ):ℝ:=∫z in 0..s,phaseRate ξ η ω z

theorem phaseRate_cont {ξ η:ℂ}(X:‖ξ‖<1)(Y:‖η‖<1)(ω:ℝ):
    Continuous (phaseRate ξ η ω):=by
  unfold phaseRate
  have B:Continuous (cx ξ η):=continuous_iff_continuousAt.2 fun s=>(coordinate_jets ξ η s).1.continuousAt
  have C:Continuous (cy ξ η):=continuous_iff_continuousAt.2 fun s=>(coordinate_jets ξ η s).2.continuousAt
  have N:Continuous (fun s=>-ω*(cx ξ η s*dy ξ η-cy ξ η s*dx ξ η)):=
    ((B.mul continuous_const).sub (C.mul continuous_const)).const_mul _
  have M:Continuous (fun s=>max (floorRadius ξ η) (r2 (cx ξ η s) (cy ξ η s))):=
    continuous_const.max ((continuous_const.sub (B.pow 2)).sub (C.pow 2))
  apply N.div M
  intro s
  exact ((floor_pos X Y).trans_le (le_max_left _ _)).ne'

theorem true_phase_jet {ξ η:ℂ}(X:‖ξ‖<1)(Y:‖η‖<1)(ω:ℝ){s:ℝ}(S:s∈Icc 0 1):
    HasDerivAt (phase ξ η ω) (fluxZero (cx ξ η s) (cy ξ η s) (dx ξ η) (dy ξ η) ω) s:=by
  have C:=phaseRate_cont X Y ω
  unfold phase
  have D:=intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable 0 s)
      C.aestronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt
  unfold phaseRate at D
  rwa [max_eq_right (r_ge_floor S)] at D

theorem speed_square(ξ η:ℂ): (dx ξ η)^2+(dy ξ η)^2=‖η-ξ‖^2:=by
  rw [Complex.sq_norm,Complex.normSq_apply];unfold dx dy;ring
-- Parenthesized forms avoid parsing powers on ξ or η instead of the
-- evaluated longitudinal coordinates.
theorem speed(ξ η:ℂ):sqrt ((dx ξ η)^2+(dy ξ η)^2)=‖η-ξ‖:=by
  rw [speed_square,Real.sqrt_sq (norm_nonneg _)]

def chordPoint(ξ η:ℂ)(ω t s:ℝ):Four:=point (cx ξ η) (cy ξ η) (phase ξ η ω) ω t s

theorem actual_chord_density {ξ η:ℂ}(X:‖ξ‖<1)(Y:‖η‖<1)
    (T t ω:ℝ)(W:0<1-ω^2){s:ℝ}(S:s∈Icc 0 1):
    let V:=fun i=>deriv (fun z=>chordPoint ξ η ω z s i) t
    let U:=fun i=>deriv (fun z=>chordPoint ξ η ω t z i) s
    T*sqrt ((dot V U)^2-(-1+dot V V)*dot U U)=T*sqrt (1-ω^2)*‖η-ξ‖:=by
  dsimp only
  obtain ⟨A,B⟩:=coordinate_jets ξ η s
  have H:0<r2 (cx ξ η s) (cy ξ η s):=(floor_pos X Y).trans_le (r_ge_floor S)
  have J:=actual_density A B (true_phase_jet X Y ω S) H T ω t
  rw [reduced_density _ _ _ _ _ _ H W,speed] at J
  exact J

theorem actual_chord_charge {ξ η:ℂ}(X:‖ξ‖<1)(Y:‖η‖<1)(E:ξ≠η)
    (T ω:ℝ)(W:0<1-ω^2){s:ℝ}(S:s∈Icc 0 1):
    let x:=cx ξ η s
    let y:=cy ξ η s
    let h:=deriv (phase ξ η ω) s
    HasDerivAt (fun z=>density T x y (dx ξ η) (dy ξ η) z ω) 0 h ∧
    HasDerivAt (fun z=>-density T x y (dx ξ η) (dy ξ η) h z)
      (T*ω*‖η-ξ‖/sqrt (1-ω^2)) ω:=by
  dsimp only
  rw [(true_phase_jet X Y ω S).deriv]
  have H:0<r2 (cx ξ η s) (cy ξ η s):=(floor_pos X Y).trans_le (r_ge_floor S)
  have V:0<(dx ξ η)^2+(dy ξ η)^2:=by
    rw [speed_square];exact sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.mpr E.symm))
  have F:=physical_zero_flux _ _ _ _ ω T H W V
  simpa only [speed] using F

#print axioms true_phase_jet
#print axioms actual_chord_density
#print axioms actual_chord_charge
end AdS5CFT4.Perturbative.GiantChord
