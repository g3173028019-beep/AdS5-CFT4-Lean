import AdS5CFT4.Perturbative.OctagonLadderRemainder
/-! The true remainder class needed when composing divergent
scalar ladders into the connected perturbative logarithm.
In particular the O(1) limit of a single remainder is not
used to justify multiplying by divergent log powers. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Octagon
open Real Set Filter MeasureTheory
open AdS5CFT4.Perturbative.BES (zeta)
open scoped Topology

def RapidZero(f:ℝ→ℝ):Prop:=∀n:ℕ,Tendsto (fun h:ℝ=>h^n*f h) atTop (𝓝 0)

theorem RapidZero.limit {f:ℝ→ℝ}(F:RapidZero f):Tendsto f atTop (𝓝 0):=by simpa using F 0

theorem RapidZero.add {f g:ℝ→ℝ}(F:RapidZero f)(G:RapidZero g):
    RapidZero (fun h=>f h+g h):=by
  intro n
  apply (show Tendsto (fun h:ℝ=>h^n*f h+h^n*g h) atTop (𝓝 0) by simpa using (F n).add (G n)).congr
  intro h;ring

theorem RapidZero.sub {f g:ℝ→ℝ}(F:RapidZero f)(G:RapidZero g):
    RapidZero (fun h=>f h-g h):=by
  intro n
  apply (show Tendsto (fun h:ℝ=>h^n*f h-h^n*g h) atTop (𝓝 0) by simpa using (F n).sub (G n)).congr
  intro h;ring

theorem RapidZero.const_mul {f:ℝ→ℝ}(F:RapidZero f)(a:ℝ):
    RapidZero (fun h=>a*f h):=by
  intro n
  apply (show Tendsto (fun h:ℝ=>a*(h^n*f h)) atTop (𝓝 0) by simpa using (F n).const_mul a).congr
  intro h;ring

theorem RapidZero.mul {f g:ℝ→ℝ}(F:RapidZero f)(G:RapidZero g):
    RapidZero (fun h=>f h*g h):=by
  intro n
  apply (show Tendsto (fun h:ℝ=>(h^n*f h)*g h) atTop (𝓝 0) by simpa using (F n).mul G.limit).congr
  intro h;ring

theorem RapidZero.pow_mul {f:ℝ→ℝ}(F:RapidZero f)(k:ℕ):
    RapidZero (fun h=>h^k*f h):=by
  intro n
  apply (F (n+k)).congr
  intro h;rw [pow_add];ring

theorem RapidZero.P1_mul {f:ℝ→ℝ}(F:RapidZero f):RapidZero (fun h=>P1 h*f h):=by
  have A:RapidZero (fun h=>h^2*f h+(2*zeta 2)*f h):=
    (F.pow_mul 2).add (F.const_mul (2*zeta 2))
  convert A using 1
  funext h;unfold P1;ring

theorem RapidZero.P2_mul {f:ℝ→ℝ}(F:RapidZero f):RapidZero (fun h=>P2 h*f h):=by
  have A:RapidZero (fun h=>(1/4)*(h^4*f h)+(3*zeta 2)*(h^2*f h)+((21/2)*zeta 4)*f h):=
    (((F.pow_mul 4).const_mul (1/4)).add ((F.pow_mul 2).const_mul (3*zeta 2))).add
      (F.const_mul ((21/2)*zeta 4))
  convert A using 1
  funext h;unfold P2;ring

def err1(h:ℝ):ℝ:=phi1 (massRatio h)-P1 h
def err2(h:ℝ):ℝ:=phi2 (massRatio h)-P2 h
def err3(h:ℝ):ℝ:=phi3 (massRatio h)-P3 h

theorem err1_rapid:RapidZero err1:=phi1_remainder
theorem err2_rapid:RapidZero err2:=phi2_remainder
theorem err3_rapid:RapidZero err3:=phi3_remainder

theorem phi1sq_rapid:RapidZero (fun h=>phi1 (massRatio h)^2-(P1 h)^2):=by
  have A:RapidZero (fun h=>err1 h*err1 h+2*(P1 h*err1 h)):=
    (err1_rapid.mul err1_rapid).add (err1_rapid.P1_mul.const_mul 2)
  convert A using 1
  funext h;unfold err1;ring

theorem phi1cube_rapid:RapidZero (fun h=>phi1 (massRatio h)^3-(P1 h)^3):=by
  have A:RapidZero (fun h=>err1 h*err1 h*err1 h+3*(P1 h*(err1 h*err1 h))+
      3*(P1 h*(P1 h*err1 h))):=
    (((err1_rapid.mul err1_rapid).mul err1_rapid).add
      ((err1_rapid.mul err1_rapid).P1_mul.const_mul 3)).add
      (err1_rapid.P1_mul.P1_mul.const_mul 3)
  convert A using 1
  funext h;unfold err1;ring

theorem phi1phi2_rapid:
    RapidZero (fun h=>phi1 (massRatio h)*phi2 (massRatio h)-P1 h*P2 h):=by
  have A:RapidZero (fun h=>err1 h*err2 h+P1 h*err2 h+P2 h*err1 h):=
    ((err1_rapid.mul err2_rapid).add err2_rapid.P1_mul).add err1_rapid.P2_mul
  convert A using 1
  funext h;unfold err1 err2;ring

#print axioms phi1sq_rapid
#print axioms phi1cube_rapid
#print axioms phi1phi2_rapid
end AdS5CFT4.Perturbative.Octagon
