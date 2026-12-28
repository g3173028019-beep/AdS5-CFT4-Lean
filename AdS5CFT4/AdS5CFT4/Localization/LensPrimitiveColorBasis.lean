import AdS5CFT4.Localization.LensPrimitiveAdjoint
/-! The joint adjoint characters fill the entire original finite
matrix algebra, not a selected subspace. Orthogonality in the
actual trace pairing and the exact N² count yield a genuine basis.
Only the identity coefficient is omitted for the SU(N) adjoint. -/
open Matrix Module Finset
open scoped ComplexConjugate BigOperators
noncomputable section
namespace AdS5CFT4.Localization.LensPrimitive
open BetaMatrix BetaMoment

theorem color_independent{d:ℕ}(D:0<d)(g h:MatC d){q:ℂ}(Q:IsPrimitiveRoot q d)
    (G:twoSidedUnitary g)(H:twoSidedUnitary h)(R:g*h=q •(h*g)):
    LinearIndependent ℂ (monomial g h):=by
  rw [Fintype.linearIndependent_iff]
  intro f F p
  have E:=congrArg (fun A:MatC d↦pairing (monomial g h p) A) F
  unfold pairing at E
  simp only [Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,mul_zero,Matrix.trace_zero] at E
  have V(i:Fin d×Fin d):trace ((monomial g h p)ᴴ*monomial g h i)=if p=i then (d:ℂ) else 0:=
    color_gram D g h Q G H R p i
  simp_rw [V] at E
  rw [sum_eq_single p] at E
  · simp only [if_pos rfl] at E
    exact (mul_eq_zero.mp E).resolve_right (by exact_mod_cast D.ne')
  · intro j _ J
    simp [J.symm]
  · simp

def colorBasis(n:ℕ)(g h:MatC (n+1)){q:ℂ}(Q:IsPrimitiveRoot q (n+1))
    (G:twoSidedUnitary g)(H:twoSidedUnitary h)(R:g*h=q •(h*g)):
    Basis (Fin (n+1)×Fin (n+1)) ℂ (MatC (n+1)):=
  basisOfLinearIndependentOfCardEqFinrank (color_independent (by omega) g h Q G H R) (by
    rw [Module.finrank_matrix,Fintype.card_prod]
    simp)
theorem basis_monomial(n:ℕ)(g h:MatC (n+1)){q:ℂ}(Q:IsPrimitiveRoot q (n+1))
    (G:twoSidedUnitary g)(H:twoSidedUnitary h)(R:g*h=q •(h*g))(p:Fin (n+1)×Fin (n+1)):
    colorBasis n g h Q G H R p=monomial g h p:=by
  unfold colorBasis
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
lemma zero_monomial(n:ℕ)(g h:MatC (n+1)):
    monomial g h (0,0)=1:=by simp [monomial]
theorem color_trace(n:ℕ)(g h:MatC (n+1)){q:ℂ}(Q:IsPrimitiveRoot q (n+1))
    (G:twoSidedUnitary g)(H:twoSidedUnitary h)(R:g*h=q •(h*g))(p:Fin (n+1)×Fin (n+1)):
    trace (monomial g h p)=if (0,0)=p then (n+1:ℕ) else 0:=by
  have E:=color_gram (by omega) g h Q G H R (0,0) p
  simpa [pairing,zero_monomial] using E
theorem trace_coordinate(n:ℕ)(g h:MatC (n+1)){q:ℂ}(Q:IsPrimitiveRoot q (n+1))
    (G:twoSidedUnitary g)(H:twoSidedUnitary h)(R:g*h=q •(h*g))(A:MatC (n+1)):
    trace A=(n+1:ℕ)*(colorBasis n g h Q G H R).repr A (0,0):=by
  let B:=colorBasis n g h Q G H R
  have E:=congrArg Matrix.trace (B.sum_repr A)
  simp only [Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul] at E
  have trB (i:Fin (n+1)×Fin (n+1)):trace (B i)=if (0,0)=i then ((n+1:ℕ):ℂ) else 0:=by
    dsimp [B]
    rw [basis_monomial,color_trace n g h Q G H R]
    split <;>simp
  simp_rw [trB] at E
  rw [sum_eq_single (0,0)] at E
  · simpa [B,mul_comm] using E.symm
  · intro i _ I
    simp [I.symm]
  · simp
theorem traceless_iff(n:ℕ)(g h:MatC (n+1)){q:ℂ}(Q:IsPrimitiveRoot q (n+1))
    (G:twoSidedUnitary g)(H:twoSidedUnitary h)(R:g*h=q •(h*g))(A:MatC (n+1)):
    trace A=0↔(colorBasis n g h Q G H R).repr A (0,0)=0:=by
  rw [trace_coordinate n g h Q G H R A,mul_eq_zero]
  have E:((n+1:ℕ):ℂ)≠0:=by exact_mod_cast Nat.succ_ne_zero n
  exact or_iff_right E
#print axioms color_independent
#print axioms basis_monomial
#print axioms traceless_iff
end AdS5CFT4.Localization.LensPrimitive
