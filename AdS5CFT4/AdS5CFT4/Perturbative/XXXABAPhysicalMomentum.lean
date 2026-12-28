import AdS5CFT4.Perturbative.XXXABAChargeRead

/-! At zero spectral parameter every actual R crossing is the swap.
The entire closed auxiliary row is exactly one cyclic translation
of the original binary spin word, at all finite L≥1. For a regular
Bethe solution with nonzero vector this identifies the physical
cyclic momentum condition, and reads the first planar charge in
the cyclic sector using the earlier actual transfer derivative. -/
noncomputable section
namespace AdS5CFT4.Perturbative.XXX.ABA
open Matrix
set_option backward.isDefEq.respectTransparency false

def pushLast:(n:ℕ)→Row n→Bool→Row (n+1)
  | 0,_,b=>(b,())
  | n+1,x,b=>(x.1,pushLast n x.2 b)
def cyclicShift(n:ℕ)(y:Row (n+1)):Row (n+1):=pushLast n y.2 y.1

theorem actual_zero_vertex(n:ℕ)(x y:Row (n+1))(a b:Bool):
    monoAt (0:ℂ) (n+1) x y a b=
      if a=y.1 ∧ x=pushLast n y.2 b then 1 else 0:=by
  induction n generalizing a b with
  | zero=>
    rcases x with ⟨p,x⟩;rcases y with ⟨q,y⟩
    have X:x=():=@Subsingleton.elim Unit inferInstance _ _
    subst x
    cases a <;>cases b <;>cases p <;>cases q <;>
      simp [monoAt,vertex,pushLast,Matrix.mul_apply,Fintype.sum_bool,Prod.mk.injEq] <;>intro E <;>cases E
  | succ n ih=>
    rcases x with ⟨p,x⟩;rcases y with ⟨q,y⟩
    change (vertex (0:ℂ) p q*monoAt (0:ℂ) (n+1) x y) a b=
      if a=q ∧ (p,x)=(y.1,pushLast n y.2 b) then 1 else 0
    simp only [Matrix.mul_apply,ih]
    cases a <;>cases p <;>cases q <;>
      simp [Fintype.sum_bool,vertex,Prod.mk.injEq]

theorem actual_zero_shift(n:ℕ)(x y:Row (n+1)):
    transfer (0:ℂ) (n+1) x y=if x=cyclicShift n y then 1 else 0:=by
  unfold transfer Matrix.trace Matrix.diag cyclicShift
  rw [Fintype.sum_bool,actual_zero_vertex,actual_zero_vertex]
  cases H:y.1 <;>simp [H]

theorem cyclic_condition_equiv(n:ℕ)(s:Finset ℂ)(H:BetheEq (n+1) s)
    (H0:∀v∈s,v≠0)(NZ:betheVec (n+1) s≠0):
    transfer 0 (n+1)*ᵥbetheVec (n+1) s=betheVec (n+1) s ↔ momentumFactor s=1:=by
  rw [actual_momentum (n+1) (by omega) s H H0]
  constructor
  · intro E
    have F:(momentumFactor s-1) • betheVec (n+1) s=0:=by
      rw [sub_smul,E,one_smul,sub_self]
    rcases smul_eq_zero.mp F with K | K
    · exact sub_eq_zero.mp K
    · exact (NZ K).elim
  · intro E;rw [E,one_smul]

theorem actual_cyclic_charge(n:ℕ)(N:2≤n)(s:Finset ℂ)(H:BetheEq n s)
    (H0:∀v∈s,v≠0)(H1:∀v∈s,v≠ -1)(P:momentumFactor s=1):
    (n:ℂ) • betheVec n s-transferDerivative ℂ n*ᵥbetheVec n s=
      -invCharge s • betheVec n s:=by
  have E:=actual_charge_difference n N s H H0 H1
  rw [actual_momentum n (by omega) s H H0,P,one_smul,neg_mul,one_mul] at E
  exact E

#print axioms actual_zero_shift
#print axioms cyclic_condition_equiv
#print axioms actual_cyclic_charge
end AdS5CFT4.Perturbative.XXX.ABA
