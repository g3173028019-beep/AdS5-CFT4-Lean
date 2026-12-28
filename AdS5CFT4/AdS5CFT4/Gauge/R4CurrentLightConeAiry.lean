import AdS5CFT4.Gauge.R4CurrentLightConeScale
/-! Exact differential intertwiner for the selected Airy inner
problem. Given an actual Airy solution A and its derivative B,
and assuming no leading homogeneous RR component, construct an
actual first-order inhomogeneous solution. The condition identifying
this particular solution with the globally matched incoming saddle
is NOT a proved statement here. -/
noncomputable section
namespace AdS5CFT4.Gauge.R4Current
open Real Complex

def airP(x:ℝ):ℝ:= -128*x^3/3
def airQ(x:ℝ):ℝ:= -1133*x/24+64*x^4/3
def airPD(x:ℝ):ℝ:= -128*x^2
def airQD(x:ℝ):ℝ:= -1133/24+256*x^3/3
def airPDD(x:ℝ):ℝ:= -256*x
def airQDD(x:ℝ):ℝ:=256*x^2
theorem actual_airy_coefficients (x:ℝ):
    HasDerivAt airP (airPD x) x ∧ HasDerivAt airQ (airQD x) x ∧
    HasDerivAt airPD (airPDD x) x ∧ HasDerivAt airQD (airQDD x) x:=by
  refine ⟨?_,?_,?_,?_⟩
  · have H:=((hasDerivAt_pow 3 x).const_mul (-128)).div_const 3
    convert H using 1
    · rfl
    · unfold airPD;norm_num;ring
  · have H:=(((hasDerivAt_id' x).const_mul (-1133)).div_const 24).add
      (((hasDerivAt_pow 4 x).const_mul 64).div_const 3)
    convert H using 1
    · rfl
    · unfold airQD;norm_num;ring
  · have H:=(hasDerivAt_pow 2 x).const_mul (-128)
    convert H using 1
    · rfl
    · unfold airPDD;norm_num;ring
  · have H:=(hasDerivAt_const x (-1133/24:ℝ)).add
      (((hasDerivAt_pow 3 x).const_mul 256).div_const 3)
    convert H using 1
    · rfl
    · unfold airQDD;norm_num;ring

def corrected (A B:ℝ→ℂ)(x:ℝ):ℂ:=(airP x:ℂ)*A x+(airQ x:ℂ)*B x
def correctedD (A B:ℝ→ℂ)(x:ℝ):ℂ:=
    ((airPD x-x*airQ x:ℝ):ℂ)*A x+((airP x+airQD x:ℝ):ℂ)*B x
theorem actual_first_jet {A B:ℝ→ℂ}{x:ℝ}
    (a:HasDerivAt A (B x) x)(b:HasDerivAt B (-(x:ℂ)*A x) x):
    HasDerivAt (corrected A B) (correctedD A B x) x:=by
  have H:=(((actual_airy_coefficients x).1.ofReal_comp.fun_mul a).add
      ((actual_airy_coefficients x).2.1.ofReal_comp.fun_mul b))
  convert H using 1
  · rfl
  · unfold correctedD;push_cast;ring

/-- The actual differential equation of this UV-normalized particular
solution is H''+xH=−forcing(x)A, not just a formal polynomial identity. -/
theorem actual_second_jet {A B:ℝ→ℂ}{x:ℝ}
    (a:HasDerivAt A (B x) x)(b:HasDerivAt B (-(x:ℂ)*A x) x):
    HasDerivAt (correctedD A B)
      (-(x:ℂ)*corrected A B x-(forcing x:ℂ)*A x) x:=by
  have C:=actual_airy_coefficients x
  have P:=C.2.2.1.sub ((hasDerivAt_id' x).fun_mul C.2.1)
  have Q:=C.1.add C.2.2.2
  have H:=(P.ofReal_comp.fun_mul a).add (Q.ofReal_comp.fun_mul b)
  convert H using 1
  · rfl
  · unfold corrected airP airQ airPD airQD airPDD airQDD forcing
    simp only [Pi.add_apply,Pi.sub_apply];push_cast;ring

theorem actual_forced_equation {A B:ℝ→ℂ}
    (a:∀x:ℝ,HasDerivAt A (B x) x)(b:∀x:ℝ,HasDerivAt B (-(x:ℂ)*A x) x)
    (x:ℝ):
    deriv (deriv (corrected A B)) x+(x:ℂ)*corrected A B x+
      (forcing x:ℂ)*A x=0:=by
  have E:deriv (corrected A B)=correctedD A B:=funext fun t=>(actual_first_jet (a t) (b t)).deriv
  rw [E,(actual_second_jet (a x) (b x)).deriv];ring

theorem independent_boundary_jet {A B:ℝ→ℂ}
    (a:HasDerivAt A (B 0) 0)(b:HasDerivAt B (-(0:ℂ)*A 0) 0):
    corrected A B 0=0 ∧ HasDerivAt (corrected A B) (-(1133/24:ℂ)*B 0) 0:=by
  constructor
  · norm_num [corrected,airP,airQ]
  · convert actual_first_jet a b using 1
    unfold correctedD airPD airP airQ airQD
    norm_num

/-- At fixed T the current readout includes the independently
derived H² factor. -241/3 is the *conditional local-model*
coefficient if the selected particular solution is the one
matched to the global incoming corrected solution. It is not an
assertion about an exact full-QNM high-frequency asymptotic. -/
def innerRatio(γ:ℝ):ℝ:=Real.exp (-2*γ*AdS5CFT4.Gauge.R4Trailing.tempCoeff)*(1-1133*γ/24)
theorem conditional_inner_coefficient:
    innerRatio 0=1∧HasDerivAt innerRatio (-(241/3)) 0:=by
  constructor
  · norm_num [innerRatio]
  · have H:=(((hasDerivAt_id' (0:ℝ)).const_mul (-2)).mul_const
      AdS5CFT4.Gauge.R4Trailing.tempCoeff).exp
    have J:=(hasDerivAt_const (0:ℝ) (1:ℝ)).sub
      (((hasDerivAt_id' (0:ℝ)).const_mul 1133).div_const 24)
    convert H.fun_mul J using 1
    · rfl
    · rw [AdS5CFT4.Gauge.R4Trailing.temp_actual];norm_num
#print axioms actual_forced_equation
#print axioms independent_boundary_jet
#print axioms conditional_inner_coefficient
end AdS5CFT4.Gauge.R4Current
