import AdS5CFT4.Localization.BFQuadraticShear
import Mathlib.Analysis.SpecialFunctions.Complex.Log
/-! Even-level BF quadratic T phase in a genuinely chosen spin
refinement. Unlike the odd case, 2 has no inverse in Z_N.
The integer-lift formula is proved independent of lift modulo N
for even positive N. This verifies a selected quantum shear, not
the full even-level modular framing/anomaly or all refinements. -/
open Complex ZMod AddChar
noncomputable section
namespace AdS5CFT4.Localization.BFEvenQuadratic
open BFHeisenberg
variable {N:ℕ}[NeZero N]
def liftPhase(N:ℕ)(m:ℤ):ℂ:=exp (-(Real.pi:ℂ)*I*(m:ℂ)^2/(N:ℂ))
lemma lift_nonzero(N:ℕ)(m:ℤ):liftPhase N m≠0:=exp_ne_zero _
lemma even_period (E:Even N)(m k:ℤ):
    liftPhase N (m+k*N)=liftPhase N m:=by
  obtain ⟨r,R⟩:=E
  have NZ:(N:ℂ)≠0:=by exact_mod_cast (NeZero.ne N)
  have A:(N:ℂ)=2*(r:ℂ):=by
    have T:=congrArg (fun n:ℕ↦(n:ℂ)) R
    push_cast at T
    linear_combination T
  have C:exp (((-(m*k+k^2*r):ℤ):ℂ)*(2*(Real.pi:ℂ)*I))=1:=by
    rw [Complex.exp_eq_one_iff]
    exact ⟨-(m*k+k^2*r),rfl⟩
  unfold liftPhase
  have F:-(Real.pi:ℂ)*I*((m+k*N:ℤ):ℂ)^2/(N:ℂ)=
      -(Real.pi:ℂ)*I*(m:ℂ)^2/(N:ℂ)+
      ((-(m*k+k^2*r):ℤ):ℂ)*(2*(Real.pi:ℂ)*I):=by
    push_cast
    field_simp [NZ]
    rw [A]
    ring
  rw [F,exp_add,C,mul_one]
lemma equal_lift (E:Even N){m n:ℤ}(H:(m:ZMod N)=(n:ZMod N)):
    liftPhase N m=liftPhase N n:=by
  obtain ⟨k,K⟩:=(ZMod.intCast_eq_intCast_iff_dvd_sub m n N).mp H
  have Q:n=m+k*N:=by linear_combination K
  rw [Q,even_period E]
def phase(x:ZMod N):ℂ:=liftPhase N (x.val:ℤ)
lemma phase_lift(E:Even N)(m:ℤ):phase (m:ZMod N)=liftPhase N m:=by
  unfold phase
  apply equal_lift E
  rw [Int.cast_natCast,ZMod.natCast_val,ZMod.cast_id]
lemma lift_add(m k:ℤ):
    liftPhase N (m+k)=liftPhase N m*liftPhase N k*stdAddChar (-(m*k:ℤ):ZMod N):=by
  unfold liftPhase
  rw [←Int.cast_neg,stdAddChar_coe,←exp_add,←exp_add]
  congr 1
  push_cast
  ring
lemma phase_add(E:Even N)(x b:ZMod N):
    phase (x+b)=phase x*phase b*stdAddChar (-(x*b)):=by
  have X:((x.val:ℤ):ZMod N)=x:=by simp
  have B:((b.val:ℤ):ZMod N)=b:=by simp
  rw [←X,←B,←Int.cast_add,phase_lift E,lift_add,phase_lift E,phase_lift E]
  rw [Int.cast_mul]
def Teven(ψ:State N)(x:ZMod N):ℂ:=phase x*ψ x
theorem actual_even_shear(E:Even N)(a b:ZMod N)(ψ:State N)(x:ZMod N):
    phase b*Teven (W a b ψ) x=W (a+b) b (Teven ψ) x:=by
  unfold Teven W e m
  dsimp only
  rw [phase_add E,add_mul,map_add_eq_mul]
  have C:stdAddChar (b*x)*stdAddChar (-(x*b))=1:=by
    rw [←map_add_eq_mul,show b*x+-(x*b)=0 by ring,map_zero_eq_one]
  calc
    _=(phase b*phase x*stdAddChar (a*x)*ψ (x+b))*1:=by ring
    _=(phase b*phase x*stdAddChar (a*x)*ψ (x+b))*
       (stdAddChar (b*x)*stdAddChar (-(x*b))):=by rw [C]
    _=_:=by ring
def inverse(ψ:State N)(x:ZMod N):ℂ:=(phase x)⁻¹*ψ x
theorem actual_inverse(ψ:State N):inverse (Teven ψ)=ψ:=by
  funext x
  unfold inverse Teven
  have P:phase x≠0:=lift_nonzero N _
  rw [←mul_assoc,inv_mul_cancel₀ P,one_mul]
#print axioms equal_lift
#print axioms actual_even_shear
#print axioms actual_inverse
end AdS5CFT4.Localization.BFEvenQuadratic
