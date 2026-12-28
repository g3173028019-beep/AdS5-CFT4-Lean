import AdS5CFT4.Localization.AnnularTransferAndreief
import AdS5CFT4.Localization.AnnularHermiteCrossing

/-! Exactly expand an ordinary polynomial trace times the Fermi-sea
wave into its vacuum part and single particle–hole excitations.
This is the literal finite Hermite expansion, no assumed completeness. -/
open Real Finset Matrix
noncomputable section
namespace AdS5CFT4.Localization.AnnularTransfer
open ChiralSlater WilsonMultiplicative JointHermite Annular
open scoped BigOperators Matrix

theorem orbital_expand(N p i L:ℕ)(x:ℝ)(H:i+p<L):
    (scale N*x)^p*JointHermite.orbital i x=
      ∑j∈range L,entry N p i j*JointHermite.orbital j x:=by
  induction p generalizing i with
  | zero =>
    simp only [pow_zero,one_mul,entry_zero,ite_mul,one_mul,zero_mul]
    rw [sum_ite_eq,if_pos (mem_range.mpr (by omega))]
  | succ p IH =>
    have A:i+1+p<L:=by omega
    have B:i-1+p<L:=by omega
    calc
      _=up N i*((scale N*x)^p*JointHermite.orbital (i+1) x)+
          down N i*((scale N*x)^p*JointHermite.orbital (i-1) x):=by
        unfold up down
        rw [pow_succ,show (scale N*x)^p*(scale N*x)*JointHermite.orbital i x=
          (scale N*x)^p*scale N*(x*JointHermite.orbital i x) by ring,orbital_ladder]
        ring
      _=_:=by
        rw [IH _ A,IH _ B]
        simp_rw [recurrence,add_mul,mul_sum,sum_add_distrib,←mul_assoc]

def sea(N:ℕ):Fin N→ℕ:=Fin.val
def excite {N:ℕ}(i:Fin N)(j:ℕ):Fin N→ℕ:=Function.update (sea N) i j
def vacuum(N:ℕ)(x:cartan N):ℝ:=wave (sea N) x
def traceP(N p:ℕ)(x:cartan N):ℝ:=∑i:Fin N,(scale N*x i)^p

theorem replace_expansion {N:ℕ}(p:ℕ)(i:Fin N)(x:cartan N):
    S (marked (basis (sea N)) i (fun z=>(scale N*z)^p)) x=
      ∑j∈range (N+p),entry N p i j*wave (excite i j) x:=by
  let A:Matrix (Fin N) (Fin N) ℝ:=Matrix.of (fun a b=>JointHermite.orbital b (x a))
  let col:ℕ→Fin N→ℝ:=fun j a=>entry N p i j*JointHermite.orbital j (x a)
  have E:Matrix.of (fun a b:Fin N=>marked (basis (sea N)) i (fun z=>(scale N*z)^p) b (x a))=
      A.updateCol i (∑j∈range (N+p),col j):=by
    ext a b
    by_cases B:b=i
    · subst b
      simp only [of_apply,marked,if_pos rfl,updateCol_self,Finset.sum_apply,col,basis,sea]
      exact orbital_expand N p i (N+p) (x a) (by have:=i.isLt;omega)
    · simp [A,marked,B,basis,sea,Matrix.updateCol_ne]
  have I:∀U:Finset ℕ,(A.updateCol i (∑j∈U,col j)).det=∑j∈U,(A.updateCol i (col j)).det:=by
    intro U
    induction U using Finset.induction_on with
    | empty=>
      simp only [sum_empty]
      exact det_eq_zero_of_column_eq_zero i (by intro a;simp)
    | insert j U H IH=>rw [sum_insert H,det_updateCol_add,IH,sum_insert H]
  have J(j:ℕ):(A.updateCol i (col j)).det=entry N p i j*wave (excite i j) x:=by
    have D:col j=entry N p i j • (fun a:Fin N=>JointHermite.orbital j (x a)):=rfl
    rw [D,det_updateCol_smul]
    congr 1
    unfold wave S
    congr 1
    ext a b
    by_cases B:b=i <;> simp [A,excite,B,Matrix.updateCol_ne,basis,sea]
  unfold ChiralSlater.S
  rw [E,I]
  exact sum_congr rfl (fun j _=>J j)

theorem excitation_collision {N:ℕ}(i:Fin N)(j:ℕ)(J:j<N)(H:j≠i.val)(x:cartan N) :
    wave (excite i j) x=0:=by
  unfold wave S basis
  let k:Fin N:=⟨j,J⟩
  have K:k≠i:=fun E=>H (congrArg Fin.val E)
  apply det_zero_of_column_eq K
  intro a
  simp [excite,sea,Function.update_of_ne K,k]

theorem excitation_self {N:ℕ}(i:Fin N)(x:cartan N):
    wave (excite i i.val) x=vacuum N x:=by
  congr 1
  funext j
  by_cases J:j=i <;> simp [excite,sea,J]

theorem transfer_trace_expansion(N p:ℕ)(x:cartan N):
    traceP N p x*vacuum N x=
      (∑i:Fin N,entry N p i i)*vacuum N x+
       ∑i:Fin N,∑j∈range p,entry N p i (N+j)*wave (excite i (N+j)) x:=by
  unfold traceP vacuum
  change (∑i:Fin N,(scale N*x i)^p)*S (basis (sea N)) x=_
  rw [ChiralSlater.one_body (basis (sea N)) (fun z=>(scale N*z)^p) x]
  simp_rw [replace_expansion,Annular.split_range (a:=N) (b:=p),sum_add_distrib]
  have H(i:Fin N):(∑j∈range N,entry N p i j*wave (excite i j) x)=entry N p i i*wave (sea N) x:=by
    rw [sum_eq_single i.val]
    · exact congrArg (fun v=>entry N p i i*v) (excitation_self i x)
    · intro j J E;rw [excitation_collision i j (mem_range.mp J) E, mul_zero]
    · intro J;exact (J (mem_range.mpr i.isLt)).elim
  simp_rw [H]
  rw [sum_mul]

#print axioms orbital_expand
#print axioms transfer_trace_expansion
end AdS5CFT4.Localization.AnnularTransfer
