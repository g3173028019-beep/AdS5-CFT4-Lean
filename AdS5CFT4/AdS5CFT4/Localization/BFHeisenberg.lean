import Mathlib.Analysis.Fourier.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
/-! # True finite Heisenberg operators of the rank-N bulk BF sector
The topological action at integer five-form flux N is the physical
long-distance input of hep-th/9812012, Eqs.1.1--1.3,2.11. Its finite
polarized state-space carries actual shift and clock operators.
Here the root-of-unity character is Mathlib's genuine complex
stdAddChar on ZMod N, injective for every positive N, not just primes.
We prove the exact projective group multiplication, the commutation
criterion for *all* arbitrary wavefunctions, and discrete Fourier
change of polarization. The equality of this finite topological
sector with the Dirac pairing of unscreened line charges is the
selected dictionary, not a construction of all IIB quantum states.
-/
open ZMod AddChar Finset Complex
noncomputable section
namespace AdS5CFT4.Localization.BFHeisenberg
variable {N:ℕ} [NeZero N]
abbrev Charge(N:ℕ):=ZMod N
abbrev State(N:ℕ):=ZMod N→ℂ
def e(a:ZMod N)(ψ:State N)(x:ZMod N):ℂ:=stdAddChar (a*x)*ψ x
def m(b:ZMod N)(ψ:State N)(x:ZMod N):ℂ:=ψ (x+b)
def W(a b:ZMod N)(ψ:State N):State N:=e a (m b ψ)
def pairing(a b c d:ZMod N):ZMod N:=a*d-b*c
theorem char_nonzero(x:ZMod N):stdAddChar x≠0:=by
  intro E
  have H:=stdAddChar.map_add_eq_mul x (-x)
  rw [add_neg_cancel,map_zero_eq_one,E,zero_mul] at H
  exact one_ne_zero H
theorem e_id(ψ:State N):e 0 ψ=ψ:=by ext x;simp [e]
theorem m_id(ψ:State N):m 0 ψ=ψ:=by ext x;simp [m]
theorem e_group(a b:ZMod N)(ψ:State N):e a (e b ψ)=e (a+b) ψ:=by
  funext x;unfold e;rw [add_mul,map_add_eq_mul];ring
theorem m_group(a b:ZMod N)(ψ:State N):m a (m b ψ)=m (a+b) ψ:=by funext x;unfold m;congr 1;ring
theorem group(a b c d:ZMod N)(ψ:State N)(x:ZMod N):
    W a b (W c d ψ) x=stdAddChar (c*b)*W (a+c) (b+d) ψ x:=by
  unfold W e m
  dsimp
  rw [mul_add,add_mul,map_add_eq_mul,map_add_eq_mul]
  rw [show x+b+d=x+(b+d) by ring]
  ring
theorem commute_iff(a b c d:ZMod N):
    (∀ψ:State N,W a b (W c d ψ)=W c d (W a b ψ))↔pairing a b c d=0:=by
  constructor
  · intro H
    have E:=congrFun (H (fun _ ↦1)) 0
    rw [group,group] at E
    have K:stdAddChar (c*b)=stdAddChar (a*d):=by
      simpa [W,e,m] using E
    have Q:=injective_stdAddChar K
    unfold pairing;rw [mul_comm b c,Q,sub_self]
  · intro H ψ
    have E:a*d=c*b:=by unfold pairing at H;rw [mul_comm b c] at H;exact sub_eq_zero.mp H
    funext x;rw [group,group,←E,add_comm c a,add_comm d b]
theorem dimension:Module.finrank ℂ (State N)=N:=by simp [State,Module.finrank_pi]
theorem Fourier_e(a:ZMod N)(ψ:State N):ZMod.dft (e a ψ)=m (-a) (ZMod.dft ψ):=by
  funext k
  simp only [ZMod.dft_apply,e,m,smul_eq_mul]
  apply sum_congr rfl;intro j J
  rw [←mul_assoc,←map_add_eq_mul]
  congr 1;congr 1;ring
theorem Fourier_m(b:ZMod N)(ψ:State N):ZMod.dft (m b ψ)=e b (ZMod.dft ψ):=by
  funext k
  simp only [ZMod.dft_apply,e,m,smul_eq_mul,mul_sum]
  apply Fintype.sum_equiv (Equiv.addRight b)
  intro j
  change stdAddChar (-(j*k))*ψ (j+b)=stdAddChar (b*k)*(stdAddChar (-((j+b)*k))*ψ (j+b))
  rw [←mul_assoc,←map_add_eq_mul]
  congr 1;congr 1;ring
#print axioms group
#print axioms commute_iff
#print axioms Fourier_e
#print axioms Fourier_m
end AdS5CFT4.Localization.BFHeisenberg
