import AdS5CFT4.Moduli.CoulombBifundamentalLoopQuartic
import Mathlib.Analysis.Matrix.Spectrum
/-! Actual W colour spectrum on arbitrary Hermitian block
magnetic generators in one spatial plane. The two blocks may
be diagonalized independently without changing the central
scalar mass. Show the actual similarity on the rectangular
state space, not an assumed sum of charge differences. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombBlock.LoopColor
open Matrix Complex Finset
open scoped Matrix Kronecker BigOperators

def physicalDiag {N:ℕ}(v:Fin N→ℝ):Mat N:=diagonal (Complex.ofReal ∘ v)

theorem adj_diagonal {N M:ℕ}(a:Fin N→ℝ)(b:Fin M→ℝ):
    adjOp (physicalDiag a) (physicalDiag b)=diagonal (fun i:Pair N M=>((a i.1-b i.2:ℝ):ℂ)):=by
  ext i j
  rcases i with ⟨i,k⟩;rcases j with ⟨j,l⟩
  by_cases h:i=j <;>by_cases h':k=l <;>
    simp [adjOp,L,R,physicalDiag,Function.comp_def,kroneckerMap_apply,Matrix.one_apply,Matrix.diagonal_apply,
      h,h',Prod.ext_iff,eq_comm,Complex.ofReal_sub]

def Wbasis {N M:ℕ}(U:Mat N)(V:Mat M):End N M:=L M U*R N (star V)
def Wback {N M:ℕ}(U:Mat N)(V:Mat M):End N M:=L M (star U)*R N V

theorem basis_right_inverse {N M:ℕ}(U:Mat N)(V:Mat M)(hu:U*star U=1)(hv:V*star V=1):
    Wbasis U V*Wback U V=1:=by
  unfold Wbasis Wback
  rw [←mul_assoc,mul_assoc (L M U) (R N (star V)) (L M (star U)),
    (left_right_commute (star U) (star V)).eq.symm,←mul_assoc,left_mul,hu,left_one,
    one_mul,right_mul,hv,right_one]

theorem basis_left_inverse {N M:ℕ}(U:Mat N)(V:Mat M)(hu:star U*U=1)(hv:star V*V=1):
    Wback U V*Wbasis U V=1:=by
  unfold Wbasis Wback
  rw [←mul_assoc,mul_assoc (L M (star U)) (R N V) (L M U),
    (left_right_commute U V).eq.symm,←mul_assoc,left_mul,hu,left_one,
    one_mul,right_mul,hv,right_one]

theorem basis_left_intertwines {N M:ℕ}(A U:Mat N)(AD:Mat N)(V:Mat M)(h:A*U=U*AD):
    L M A*Wbasis U V=Wbasis U V*L M AD:=by
  unfold Wbasis
  rw [←mul_assoc,left_mul,h,←left_mul,mul_assoc (L M U) (L M AD) (R N (star V)),
     (left_right_commute AD (star V)).eq,←mul_assoc]

theorem basis_right_intertwines {N M:ℕ}(U:Mat N)(B V BD:Mat M)(h:star V*B=BD*star V):
    R N B*Wbasis U V=Wbasis U V*R N BD:=by
  unfold Wbasis
  rw [←mul_assoc,(left_right_commute U B).eq.symm,mul_assoc,right_mul,h,←right_mul,←mul_assoc]

theorem actual_intertwines {N M:ℕ}(A U AD:Mat N)(B V BD:Mat M)
    (ha:A*U=U*AD)(hb:star V*B=BD*star V):
    adjOp A B*Wbasis U V=Wbasis U V*adjOp AD BD:=by
  rw [adjOp,adjOp,sub_mul,mul_sub,basis_left_intertwines A U AD V ha,basis_right_intertwines U B V BD hb]

theorem actual_W_operator_trace_pow {N M:ℕ}(A:Mat N)(B:Mat M)
    (ha:A.IsHermitian)(hb:B.IsHermitian)(n:ℕ):
    ((adjOp A B)^n).trace=∑i:Pair N M,((ha.eigenvalues i.1-hb.eigenvalues i.2:ℝ):ℂ)^n:=by
  let U:=ha.eigenvectorUnitary
  let V:=hb.eigenvectorUnitary
  let AD:=physicalDiag ha.eigenvalues
  let BD:=physicalDiag hb.eigenvalues
  have EA:A=(U:Mat N)*AD*star (U:Mat N):=by
    rw [ha.spectral_theorem,Unitary.conjStarAlgAut_apply];rfl
  have EB:B=(V:Mat M)*BD*star (V:Mat M):=by
    rw [hb.spectral_theorem,Unitary.conjStarAlgAut_apply];rfl
  have A1:A*(U:Mat N)=(U:Mat N)*AD:=by
    rw [EA,mul_assoc,Unitary.coe_star_mul_self U,Matrix.mul_one]
  have B1:star (V:Mat M)*B=BD*star (V:Mat M):=by
    rw [EB,←mul_assoc,←mul_assoc,Unitary.coe_star_mul_self V,Matrix.one_mul]
  let S:=Wbasis (U:Mat N) (V:Mat M)
  let T:=Wback (U:Mat N) (V:Mat M)
  have ST:S*T=1:=basis_right_inverse _ _ (Unitary.coe_mul_star_self U) (Unitary.coe_mul_star_self V)
  have TS:T*S=1:=basis_left_inverse _ _ (Unitary.coe_star_mul_self U) (Unitary.coe_star_mul_self V)
  have H:adjOp A B*S=S*adjOp AD BD:=actual_intertwines A _ _ B _ _ A1 B1
  have PW:(adjOp A B)^n=S*(adjOp AD BD)^n*T:=by
    induction n with
    | zero=>simp [ST]
    | succ n ih=>
      rw [pow_succ',ih,←mul_assoc,←mul_assoc,H,mul_assoc S,pow_succ']
  rw [PW,Matrix.trace_mul_cycle,TS,Matrix.one_mul]
  dsimp [AD,BD]
  rw [adj_diagonal,Matrix.diagonal_pow]
  simp [Matrix.trace,Matrix.diag]

#print axioms adj_diagonal
#print axioms actual_intertwines
#print axioms actual_W_operator_trace_pow
end AdS5CFT4.Moduli.CoulombBlock.LoopColor
