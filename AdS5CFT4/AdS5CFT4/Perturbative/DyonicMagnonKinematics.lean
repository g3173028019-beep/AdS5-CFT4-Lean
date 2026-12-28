import AdS5CFT4.Perturbative.GiantMagnonGeometry

/-! # Rapidities of the genuine two-plane dyonic giant magnon

For fixed physical equatorial angle p and internal ratio ξ=q/r,
there is a unique elementary choice r=1/√(1+ξ²), q=ξr, sinh θ=r cot(p/2).
The second complex plane rotates with its own independent worldsheet
phase. The boost and rapidity identities below will be used in the
equations and both independent Noether charges. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantMagnon.Dyonic
open Real
set_option linter.unusedSimpArgs false

structure Motion where
  c : ℝ
  s : ℝ
  r : ℝ
  q : ℝ
  gamma : ℝ
  boost : ℝ
  sp : 0<s
  rp : 0<r
  gp : 0<gamma
  angle : c^2+s^2=1
  internal : r^2+q^2=1
  lorentz : gamma^2-boost^2=1
  moving : s*boost=r*c

def r0 (ξ : ℝ) :=1/sqrt (1+ξ^2)
def actual {p : ℝ} (P : 0<p) (Q : p<2*π) (ξ : ℝ) : Motion where
  c:=cos (p/2)
  s:=sin (p/2)
  r:=r0 ξ
  q:=ξ*r0 ξ
  gamma:=sqrt (1+(r0 ξ*cos (p/2)/sin (p/2))^2)
  boost:=r0 ξ*cos (p/2)/sin (p/2)
  sp:=sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rp:=by unfold r0;positivity
  gp:=by positivity
  angle:=by linarith [sin_sq_add_cos_sq (p/2)]
  internal:=by
    unfold r0;field_simp [show sqrt (1+ξ^2)≠0 by positivity];rw [sq_sqrt (by positivity)] <;>ring
  lorentz:=by rw [sq_sqrt (by positivity)] <;>ring
  moving:=by field_simp [(sin_pos_of_pos_of_lt_pi (show 0<p/2 by linarith) (by linarith)).ne']

def ut (k : Motion) := -k.r*k.boost
def us (k : Motion) :=k.r*k.gamma
def vt (k : Motion) :=k.q*k.gamma
def vs (k : Motion) := -k.q*k.boost
def U (k : Motion) (t x : ℝ) :=ut k*t+us k*x
def V (k : Motion) (t x : ℝ) :=vt k*t+vs k*x
def width (k : Motion) :=k.s^2*k.gamma^2

theorem invariants (k : Motion) :
    ut k^2-us k^2= -k.r^2 ∧ vt k^2-vs k^2=k.q^2 ∧ ut k*vt k-us k*vs k=0 ∧ k.s*ut k= -k.r^2*k.c:=by
  unfold ut us vt vs
  refine ⟨?_,?_,by ring,?_⟩
  · linear_combination -k.r^2*k.lorentz
  · linear_combination k.q^2*k.lorentz
  · linear_combination -k.r*k.moving

theorem spatial (k : Motion) : k.s^2*(us k^2+vs k^2)=k.r^2:=by
  unfold us vs
  have V : k.s^2*k.boost^2=k.r^2*k.c^2:=by rw [←mul_pow,←mul_pow,k.moving]
  calc _=k.s^2*(k.r^2+(k.r^2+k.q^2)*k.boost^2) :=by linear_combination k.s^2*k.r^2*k.lorentz
       _=k.s^2*k.r^2+k.r^2*k.c^2:=by rw [k.internal,one_mul, mul_add,V]
       _=_:=by linear_combination k.r^2*k.angle

theorem mixed (k : Motion) : k.c*k.s*us k+k.s^2*(ut k*us k+vt k*vs k)=0 :=by
  unfold ut us vt vs
  calc _=k.c*k.s*k.r*k.gamma-k.s^2*k.gamma*k.boost*(k.r^2+k.q^2):=by ring
       _=0:=by rw [k.internal];linear_combination -(k.s*k.gamma)*k.moving

theorem temporal (k : Motion) : -k.s^2+2*k.c*k.s*ut k+k.s^2*(ut k^2+vt k^2)= -k.r^2:=by
  have sum : ut k^2+vt k^2=k.boost^2+k.q^2:=by
    unfold ut vt
    calc _=(k.r^2+k.q^2)*k.boost^2+k.q^2:=by linear_combination k.q^2*k.lorentz
         _=_:=by rw [k.internal,one_mul]
  have Z := (invariants k).2.2.2
  have V : k.s^2*k.boost^2=k.r^2*k.c^2:=by rw [←mul_pow,←mul_pow,k.moving]
  rw [sum];linear_combination 2*k.c*Z+V+k.s^2*k.internal-k.r^2*k.angle

theorem width_eq (k : Motion) : k.s^2-k.c*k.s*ut k=width k:=by
  have V : k.s^2*k.boost^2=k.r^2*k.c^2:=by rw [←mul_pow,←mul_pow,k.moving]
  unfold width
  linear_combination -k.c*(invariants k).2.2.2 -V-k.s^2*k.lorentz

theorem velocity_jets (k : Motion) (t x : ℝ) :
    HasDerivAt (fun y=>U k y x) (ut k) t ∧ HasDerivAt (fun y=>U k t y) (us k) x ∧
    HasDerivAt (fun y=>V k y x) (vt k) t ∧ HasDerivAt (fun y=>V k t y) (vs k) x:=by
  refine ⟨?_,?_,?_,?_⟩
  · simpa [U] using ((hasDerivAt_id t).const_mul (ut k)).add_const (us k*x)
  · simpa [U] using ((hasDerivAt_id x).const_mul (us k)).const_add (ut k*t)
  · simpa [V] using ((hasDerivAt_id t).const_mul (vt k)).add_const (vs k*x)
  · simpa [V] using ((hasDerivAt_id x).const_mul (vs k)).const_add (vt k*t)
end AdS5CFT4.Perturbative.GiantMagnon.Dyonic
#print axioms AdS5CFT4.Perturbative.GiantMagnon.Dyonic.temporal
