import Mathlib
/-! Local genuine calculus of the regular τ ratio field
4 atan(I/R); both derivatives and the sine polynomial
are independently proved, not assumed from a formal tau ansatz. -/
noncomputable section
open Real
namespace AdS5CFT4.Localization.WilsonBoundarySG

def N(r i:ℝ):ℝ:=r^2+i^2
def j(r i dr di:ℝ):ℝ:=4*(r*di-i*dr)/N r i
def j2(r i dr di ddr ddi:ℝ):ℝ:=
    4*((r*ddi-i*ddr)*N r i-2*(r*di-i*dr)*(r*dr+i*di))/(N r i)^2

lemma N_pos{r i:ℝ}(R:0<r):0<N r i:=by unfold N;positivity

theorem phase_D {R I:ℝ→ℝ}{t dr di:ℝ}(H:0<R t)
    (U:HasDerivAt R dr t)(V:HasDerivAt I di t):
    HasDerivAt (fun x:ℝ=>4*Real.arctan (I x/R x)) (j (R t) (I t) dr di) t:=by
  have D:=((V.div U H.ne').arctan).const_mul 4
  have Q:N (R t) (I t)≠0:=(N_pos H).ne'
  convert D using 1
  unfold j N at *
  simp only [Pi.div_apply]
  field_simp [H.ne',Q]

theorem jet_D {R I DR DI:ℝ→ℝ}{t ddr ddi:ℝ}(H:0<R t)
    (U:HasDerivAt R (DR t) t)(V:HasDerivAt I (DI t) t)
    (U2:HasDerivAt DR ddr t)(V2:HasDerivAt DI ddi t):
    HasDerivAt (fun x:ℝ=>j (R x) (I x) (DR x) (DI x)) (j2 (R t) (I t) (DR t) (DI t) ddr ddi) t:=by
  have A:HasDerivAt (fun x:ℝ=>R x*DI x-I x*DR x) (R t*ddi-I t*ddr) t:=by
    convert (U.mul V2).sub (V.mul U2) using 1
    ring
  have B:HasDerivAt (fun x:ℝ=>N (R x) (I x)) (2*(R t*DR t+I t*DI t)) t:=by
    convert (U.pow 2).add (V.pow 2) using 1
    · rfl
    · ring
  have D:= (A.const_mul 4).div B (N_pos H).ne'
  convert D using 1
  · rfl
  · unfold j2
    ring

lemma sine_phase{r i:ℝ}(R:0<r):
    Real.sin (4*Real.arctan (i/r))=4*r*i*(r^2-i^2)/(N r i)^2:=by
  have H:0<Real.sqrt (1+(i/r)^2):=Real.sqrt_pos.2 (by positivity)
  have J:Real.sqrt (1+(i/r)^2)^2=1+(i/r)^2:=Real.sq_sqrt (by positivity)
  have E:Real.sin (2*Real.arctan (i/r))=2*(i/r)/(1+(i/r)^2):=by
    rw [Real.sin_two_mul,Real.sin_arctan,Real.cos_arctan]
    calc _=2*(i/r)/Real.sqrt (1+(i/r)^2)^2:=by ring
         _=_:=by rw [J]
  have F:Real.cos (2*Real.arctan (i/r))=(1-(i/r)^2)/(1+(i/r)^2):=by
    rw [Real.cos_two_mul,Real.cos_arctan,div_pow,pow_two (1:ℝ),one_mul,J]
    field_simp [show 1+(i/r)^2≠0 by positivity]
    ring
  rw [show 4*Real.arctan (i/r)=2*(2*Real.arctan (i/r)) by ring,Real.sin_two_mul,E,F]
  unfold N
  have Q:r^2+i^2≠0:=by positivity
  field_simp [show 1+(i/r)^2≠0 by positivity,Q,R.ne']
  ring

#print axioms phase_D
#print axioms jet_D
#print axioms sine_phase
end AdS5CFT4.Localization.WilsonBoundarySG
