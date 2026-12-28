import AdS5CFT4.Localization.LatitudeLocalWorldsheet
/-! # Actual finite-distance latitude string vertex at either polar insertion
Use the original AdS and internal embedding energy densities, the
position-dependent KK harmonic and the actual chordal denominator.
The explicitly specified physical input is the already integrated-
by-parts linearized IIB worldsheet vertex (Giombi–Pestun Eq.5.27).
The literal coordinate density reduces to the elementary derivative
kernel of Eq.5.29, with the moving internal S² kept throughout.
No arbitrary-position independence of the bulk answer is asserted.
-/
open Real Set
noncomputable section
namespace AdS5CFT4.Localization.LatitudeLocalVertex
open LatitudeLocalWorldsheet LatitudeDisk

def poleOverlap(c z t e:ℝ):ℝ:=e*intPoint c z t 2
def poleSigma(c z t e:ℝ):ℝ:=e*intSigma c z t 2
def poleTau(c z t e:ℝ):ℝ:=e*intTau c z t 2
def bracket(c z t e:ℝ):ℝ:=
  intEnergy c z t+2*((poleSigma c z t e)^2+(poleTau c z t e)^2)/(poleOverlap c z t e)^2-
    extEnergy c z t/(c*z)^2

theorem bracket_exact {c z e:ℝ}(C:c∈Ioo (0:ℝ) 1)(Z:z∈Ioo (0:ℝ) 1)(E:e^2=1)(t:ℝ):
    bracket c z t e=2*(1/(q c z)^2-1/z^2):=by
  have Q:=q_positive C Z
  have E0:e≠0:=by intro H;rw [H] at E;norm_num at E
  unfold bracket poleOverlap poleSigma poleTau
  rw [ext_energy Z,int_energy C Z]
  simp [intPoint,intSigma,intTau]
  field_simp [C.1.ne',Z.1.ne',Q.1.ne',E0]
  ring

def u(c z:ℝ):ℝ:=z*q c z
def num(c z:ℝ):ℝ:=c*(1+z^2)+2*z
def uVel(c z:ℝ):ℝ:=num c z/(1+c*z)^2
def shape(c z:ℝ)(J:ℕ):ℝ:=(u c z)^J*num c z/(z^2*(z+c)^2)
def regular(c z:ℝ)(J:ℕ):ℝ:=(u c z)^(J-2)*uVel c z

theorem u_D {c z:ℝ}(D:1+c*z≠0):HasDerivAt (u c) (uVel c z) z:=by
  have H:=((hasDerivAt_id' z).mul (q_der D))
  apply H.congr_deriv
  unfold uVel num q k
  field_simp [D] <;>ring

theorem u_pos {c z:ℝ}(C:c∈Ioo (0:ℝ) 1)(Z:z∈Ioo (0:ℝ) 1):0<u c z:=
  mul_pos Z.1 (q_positive C Z).1

theorem shape_regular {c z:ℝ}(C:c∈Ioo (0:ℝ) 1)(Z:z∈Ioo (0:ℝ) 1){J:ℕ}(J0:2≤J):
    shape c z J=regular c z J:=by
  have P:0<1+c*z:=by positivity [C.1,Z.1]
  have R:0<z+c:=add_pos Z.1 C.1
  unfold shape regular uVel
  rw [show J=J-2+2 by omega,pow_add]
  -- The first power is J−2, even if the rewritten exponent occurs on both sides.
  have H:(u c z)^2=z^2*(z+c)^2/(1+c*z)^2:=by unfold u q;rw [mul_pow,div_pow];ring
  rw [H]
  simp only [Nat.add_sub_cancel]
  field_simp [P.ne',R.ne',Z.1.ne'] <;>ring

theorem bracket_reduce {c z e:ℝ}(C:c∈Ioo (0:ℝ) 1)(Z:z∈Ioo (0:ℝ) 1)(E:e^2=1)(t:ℝ):
    bracket c z t e/(1-z^2)= -2*c*num c z/(z^2*(z+c)^2):=by
  have Q:=q_positive C Z
  have Z0:0<1-z^2:=by nlinarith [mul_pos (sub_pos.mpr Z.2) (show 0<1+z by linarith [Z.1])]
  have P:0<1+c*z:=by positivity [C.1,Z.1]
  have R:0<z+c:=add_pos Z.1 C.1
  rw [bracket_exact C Z E]
  unfold q num
  field_simp [Q.1.ne',Z0.ne',P.ne',R.ne',Z.1.ne',show c+z≠0 by positivity [C.1,Z.1]] <;>ring

def chordal(c h z t e:ℝ):ℝ:=
  ∑i:Fin 5,(extPoint c h z t i-(![0,0,e,0,0]:Fin 5→ℝ) i)^2
def localMode(c h z t e:ℝ)(J:ℕ):ℝ:=
  ((extPoint c h z t 4/chordal c h z t e)*poleOverlap c z t e)^J
def original(c h z t e:ℝ)(J:ℕ):ℝ:=
  (bracket c z t e/(1-z^2))*localMode c h z t e J
theorem mode_exact {c h z e:ℝ}(R:c^2+h^2=1)(Z:z∈Ioo (0:ℝ) 1)(E:e^2=1)
    (D:1-e*h≠0)(J:ℕ)(t:ℝ):
    localMode c h z t e J=(e*c/(2*(1-e*h)))^J*(u c z)^J:=by
  unfold localMode chordal
  rw [ext_denominator R Z t e E]
  unfold poleOverlap
  simp only [extPoint,intPoint,Matrix.cons_val]
  unfold u
  rw [show (c*z/(2*(1-e*h)))*(e*q c z)=e*c/(2*(1-e*h))*(z*q c z) by ring,mul_pow]

theorem actual_vertex {c h z e:ℝ}(C:c∈Ioo (0:ℝ) 1)(R:c^2+h^2=1)(Z:z∈Ioo (0:ℝ) 1)
    (E:e^2=1)(D:1-e*h≠0){J:ℕ}(J0:2≤J)(t:ℝ):
    original c h z t e J= -2*c*(e*c/(2*(1-e*h)))^J*regular c z J:=by
  rw [original,bracket_reduce C Z E,mode_exact R Z E D]
  rw [←shape_regular C Z J0]
  unfold shape
  ring

#print axioms bracket_exact
#print axioms shape_regular
#print axioms actual_vertex
end AdS5CFT4.Localization.LatitudeLocalVertex
