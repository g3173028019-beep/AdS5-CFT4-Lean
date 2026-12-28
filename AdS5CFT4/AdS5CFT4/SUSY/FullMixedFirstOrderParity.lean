import AdS5CFT4.SUSY.FullMixedPlanarExpansion
import Mathlib.Tactic.Module
/-! Exact first-order spectral selection rule for the planar
and join/split decomposition. The statement uses the genuine
first-order eigenvector equation, not a convergence or
nondegenerate perturbation assumption disguised as a result.
An isolated algebraically simple planar eigenvalue supplies one
eigenline and absence of a Jordan predecessor. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
variable {V:Type*}[AddCommGroup V][Module ℂ V]

theorem first_order_no_shift (A B J:Module.End ℂ V)
    (JJ:∀x,J (J x)=x) (JA:∀x,J (A x)=A (J x)) (JB:∀x,J (B x)=-B (J x))
    (e μ:ℂ)(v w:V)(hv:v≠0)(Eig:A v=e • v)
    (simple:∀x,A x=e • x→∃c:ℂ,x=c • v)
    (noJordan:∀x,A x-e • x≠v)
    (First:A w+B v=e • w+μ • v):μ=0:=by
  have EV:A (J v)=e • J v:=by rw [←JA,Eig,map_smul]
  obtain ⟨c,C⟩:=simple (J v) EV
  have C0:c≠0:=by
    intro Z
    rw [Z,zero_smul] at C
    apply hv
    rw [←JJ v,C,map_zero]
  have E:=congrArg J First
  rw [map_add,map_add,map_smul,map_smul,JA,JB,C,map_smul] at E
  let z:=J w+c • w
  have D:A z-e • z=(2*c*μ) • v:=by
    calc
      _=(A (J w)+ -(c • B v))+c • (A w+B v)-e • (J w+c • w):=by
        simp only [z,map_add,map_smul]
        module
      _=_:=by rw [E,First];module
  by_contra M
  have T:2*c*μ≠0:=mul_ne_zero (mul_ne_zero (by norm_num) C0) M
  apply noJordan ((2*c*μ)⁻¹ • z)
  calc
    _=(2*c*μ)⁻¹ • (A z-e • z):=by rw [map_smul];module
    _=v:=by rw [D,smul_smul,inv_mul_cancel₀ T,one_smul]

theorem degenerate_opposite_parity (B J P:Module.End ℂ V)
    (JB:∀x,J (B x)=-B (J x))(JP:∀x,J (P x)=P (J x))
    (v:V)(s:ℂ)(H:J v=s • v):
    J (P (B v))= -s • P (B v):=by
  rw [JP,JB,H,map_smul,map_neg,map_smul,neg_smul]

/-- Actual degenerate first-order equation projected to the
full semisimple planar eigenspace. If its spectral projector P
commutes with trace parity then the measured first-order mixing
maps the two parity spaces into each other; it need not vanish. -/
theorem degenerate_projected_equation (A B P:Module.End ℂ V)(e μ:ℂ)(v w:V)
    (PA:∀x,P (A x)=e • P x)(PV:P v=v)
    (First:A w+B v=e • w+μ • v):P (B v)=μ • v:=by
  have E:=congrArg P First
  simp only [map_add,map_smul,PA,PV] at E
  exact add_left_cancel E

/-- With two opposite-parity degenerate states, a nonzero
off-diagonal real Hermitian mixing admits a linear splitting.
This is the universal two-state restricted model, not an
assertion of such a mixing for every SYM eigenspace. -/
theorem doublet_example (e b t:ℂ):
    let A:Matrix (Fin 2) (Fin 2) ℂ:=!![e,b*t; b*t,e]
    A.mulVec ![1,1]=(e+b*t) • ![1,1] ∧
    A.mulVec ![1,-1]=(e-b*t) • ![1,-1] :=by
  dsimp
  constructor <;>ext i <;>fin_cases i <;>simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;>ring

#print axioms first_order_no_shift
#print axioms degenerate_opposite_parity
#print axioms degenerate_projected_equation
#print axioms doublet_example
end AdS5CFT4.SUSY.FullMixed
