import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
/-! # Rising-factorial basis for physical L=2 weak QSC
For x=1/2−iu the actual Baxter equation derived from the Pμ rows
becomes D f=S(S+1)f with D=x²(shift+−1)+(x−1)²(shift−−1).
Compute its triangular action on actual rising factorials, separately
from the length-three Wilson basis. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Complex

def rising:ℕ→ℂ→ℂ
  | 0,_=>1
  | n+1,x=>rising n x*(x+n)
theorem rising_succ(n:ℕ)(x:ℂ):rising (n+1) x=rising n x*(x+n):=rfl

theorem shifted_down(n:ℕ)(x:ℂ):rising (n+1) (x-1)=(x-1)*rising n x:=by
  induction n with
  | zero=>simp [rising]
  | succ n ih=>
    rw [rising_succ (n+1),ih,rising_succ n]
    push_cast
    ring
theorem shifted_up(n:ℕ)(x:ℂ):rising (n+1) x=x*rising n (x+1):=by
  have H:=shifted_down n (x+1)
  rw [show x+1-1=x by ring] at H
  exact H
theorem diff_up(n:ℕ)(x:ℂ):rising (n+1) (x+1)-rising (n+1) x=(n+1:ℂ)*rising n (x+1):=by
  rw [rising_succ n (x+1),shifted_up n x]
  ring
theorem diff_down(n:ℕ)(x:ℂ):rising (n+1) (x-1)-rising (n+1) x= -(n+1:ℂ)*rising n x:=by
  rw [shifted_down,rising_succ]
  ring

def D(f:ℂ→ℂ)(x:ℂ):ℂ:=x^2*(f (x+1)-f x)+(x-1)^2*(f (x-1)-f x)
theorem Dzero(x:ℂ):D (rising 0) x=0:=by simp [D,rising]
theorem Dbasis(n:ℕ)(x:ℂ):D (rising (n+1)) x=
    ((n:ℂ)+1)*((n:ℂ)+2)*rising (n+1) x-((n:ℂ)+1)^3*rising n x:=by
  rw [D,diff_up,diff_down]
  calc
    _=((n:ℂ)+1)*x*rising (n+1) x-(x-1)^2*((n:ℂ)+1)*rising n x:=by
      rw [shifted_up];ring
    _=_:=by rw [rising_succ];ring

theorem Dadd(f h:ℂ→ℂ)(x:ℂ):D (fun z=>f z+h z) x=D f x+D h x:=by unfold D;ring
theorem Dscale(c:ℂ)(f:ℂ→ℂ)(x:ℂ):D (fun z=>c*f z) x=c*D f x:=by unfold D;ring
theorem Dreflect(f:ℂ→ℂ)(x:ℂ):D (fun z=>f (1-z)) x=D f (1-x):=by
  dsimp only [D]
  rw [show 1-(x+1)=1-x-1 by ring,show 1-(x-1)=1-x+1 by ring]
  ring

def rapidity(u:ℂ):ℂ:=1/2-I*u
theorem rapidity_plus(u:ℂ):rapidity (u+I)=rapidity u+1:=by unfold rapidity;ring_nf;rw [I_sq];ring
theorem rapidity_minus(u:ℂ):rapidity (u-I)=rapidity u-1:=by unfold rapidity;ring_nf;rw [I_sq];ring
theorem rapidity_neg(u:ℂ):rapidity (-u)=1-rapidity u:=by unfold rapidity;ring
theorem rapidity_half:rapidity (I/2)=1:=by unfold rapidity;ring_nf;rw [I_sq];ring
theorem rapidity_minus_half:rapidity (-I/2)=0:=by unfold rapidity;ring_nf;rw [I_sq];ring

theorem physical_D(f:ℂ→ℂ)(u:ℂ):
    (u+I/2)^2*(f (rapidity (u+I))-f (rapidity u))+
      (u-I/2)^2*(f (rapidity (u-I))-f (rapidity u))= -D f (rapidity u):=by
  rw [rapidity_plus,rapidity_minus]
  have A:(u+I/2)^2= -(rapidity u)^2:=by unfold rapidity;ring_nf;rw [I_sq];ring
  have B:(u-I/2)^2= -(rapidity u-1)^2:=by unfold rapidity;ring_nf;rw [I_sq];ring
  rw [A,B,D]
  ring

end AdS5CFT4.Perturbative.QSC.Hahn
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.Dbasis
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.physical_D
