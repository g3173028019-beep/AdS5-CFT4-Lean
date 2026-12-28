import AdS5CFT4.Protected.GlobalContactNullAmbient
import Mathlib.Data.Nat.Factorial.Basic
/-! Actual repeated null raising of the holomorphic ambient
scalar U^(-Δ), with integer Δ≥1; the coefficient is derived
from the actual isometry flow by ordinary complex derivatives.
Lowering in every complex direction is retained. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalContactSpin
open Complex Finset
def rise(d j:ℕ):ℂ:=(d.ascFactorial j:ℂ)
lemma rise_succ(d j:ℕ):rise d (j+1)=((d:ℂ)+j)*rise d j:=by
 simp [rise,Nat.ascFactorial_succ]
lemma rise_ne(d j:ℕ)(hd:0<d):rise d j≠0:=by
 obtain ⟨k,rfl⟩:∃k,d=k+1:=⟨d-1,by omega⟩
 unfold rise;exact_mod_cast (Nat.ascFactorial_pos k j).ne'

def wave(d j:ℕ)(v:Vec)(z:Ambient):ℂ:=
 (2:ℂ)^j*rise d j*(bil v z.2.2)^j*(z.1^(d+j))⁻¹
def Paction(v:Vec)(F:Ambient→ℂ)(z:Ambient):ℂ:=deriv (fun t=>F (Pstep v z t)) 0
def Kaction(v:Vec)(F:Ambient→ℂ)(z:Ambient):ℂ:=deriv (fun t=>F (Kstep v z t)) 0

lemma wave_zero(d:ℕ)(v:Vec)(z:Ambient):wave d 0 v z=(z.1^d)⁻¹:=by simp [wave,rise]

lemma inverse_power_jet(u a:ℂ)(n:ℕ)(h:u≠0):
 HasDerivAt (fun t:ℂ=>( (u-2*t*a)^n )⁻¹) (2*(n:ℂ)*a*(u^(n+1))⁻¹) 0:=by
 cases n with
 | zero=>simpa using (hasDerivAt_const (0:ℂ) (1:ℂ))
 | succ n=>
   have J:HasDerivAt (fun t:ℂ=>u-2*t*a) (-2*a) 0:=by
     have T:=((hasDerivAt_id' (0:ℂ)).const_mul (2*a)).const_sub u
     convert T using 1
     · funext t;ring
     · ring
   have P:=J.pow (n+1)
   have D:=P.inv (by simpa using pow_ne_zero (n+1) h)
   convert D using 1
   simp only [Pi.pow_apply,Nat.add_one_sub_one,Nat.cast_succ,zero_mul,zero_sub,sub_zero,pow_succ]
   field_simp [h] <;>ring

theorem actual_raise(d j:ℕ)(v:Vec)(nv:bil v v=0)(z:Ambient)(hz:z.1≠0):
 Paction v (wave d j v) z=wave d (j+1) v z:=by
 have A(t:ℂ):wave d j v (Pstep v z t)=
   ((2:ℂ)^j*rise d j*(bil v z.2.2)^j)*((z.1-2*t*bil v z.2.2)^(d+j))⁻¹:=by
   rw [wave,(actual_null_unchanged v z nv t).1,(actual_null_unchanged v z nv t).2]
 unfold Paction
 simp_rw [A]
 rw [((inverse_power_jet z.1 (bil v z.2.2) (d+j) hz).const_mul _).deriv,wave,rise_succ]
 push_cast
 simp only [pow_succ]
 ring

theorem actual_lower_zero(d:ℕ)(v w:Vec)(z:Ambient):
 Kaction w (wave d 0 v) z=0:=by
 unfold Kaction
 simp_rw [wave_zero]
 simp [Kstep]

theorem actual_lower(d j:ℕ)(v w:Vec)(z:Ambient)(hz:z.1≠0):
 Kaction w (wave d (j+1) v) z=
 (2*(j+1:ℂ)*((d:ℂ)+j)*bil v w)*wave d j v z:=by
 have A(t:ℂ):wave d (j+1) v (Kstep w z t)=
   ((2:ℂ)^(j+1)*rise d (j+1)*(z.1^(d+(j+1)))⁻¹)*(bil v z.2.2+t*z.1*bil v w)^(j+1):=by
   rw [wave,K_transverse]
   simp only [Kstep]
   ring
 have T:HasDerivAt (fun t:ℂ=>bil v z.2.2+t*z.1*bil v w) (z.1*bil v w) 0:=by
   have J:=((hasDerivAt_id' (0:ℂ)).const_mul (z.1*bil v w)).const_add (bil v z.2.2)
   convert J using 1
   · funext t;ring
   · ring
 unfold Kaction
 simp_rw [A]
 have Q:=((T.pow (j+1)).const_mul ((2:ℂ)^(j+1)*rise d (j+1)*(z.1^(d+(j+1)))⁻¹)).deriv
 simp only [Pi.pow_apply] at Q
 rw [Q,wave,rise_succ]
 simp only [Nat.add_one_sub_one,Nat.cast_succ,zero_mul,zero_add,zero_add,pow_succ,Nat.add_assoc]
 field_simp [hz] <;>ring

#print axioms actual_raise
#print axioms actual_lower_zero
#print axioms actual_lower
end AdS5CFT4.Protected.GlobalContactSpin
