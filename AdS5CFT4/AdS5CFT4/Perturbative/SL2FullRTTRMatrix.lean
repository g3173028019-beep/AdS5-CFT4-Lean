import AdS5CFT4.Perturbative.SL2FullRTTAuxiliary

/-! Actual 4×4 scalar fundamental rational R-matrix on the two
auxiliary spaces; lifted over the noncommutative physical ring. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.FullRTT
open Matrix Complex
def flip (p:Fin 2×Fin 2):Fin 2×Fin 2:=(p.2,p.1)
@[simp] theorem flip_flip(p:Fin 2×Fin 2):flip (flip p)=p:=rfl

def auxSwap {A:Type*}[Zero A][One A]:Both A:=
    fun p q=>if flip p=q then 1 else 0

theorem swap_left {A:Type*}[Semiring A](M:Both A)(p q:Fin 2×Fin 2):
    ((auxSwap:Both A)*M) p q=M (flip p) q:=by
  simp [auxSwap,Matrix.mul_apply,ite_mul,Finset.sum_ite_eq]

theorem swap_right {A:Type*}[Semiring A](M:Both A)(p q:Fin 2×Fin 2):
    (M*(auxSwap:Both A)) p q=M p (flip q):=by
  have E(x:Fin 2×Fin 2):flip x=q ↔ x=flip q:=by
    constructor
    · intro h; rw [←h,flip_flip]
    · intro h; rw [h,flip_flip]
  simp [auxSwap,Matrix.mul_apply,mul_ite,E,Finset.sum_ite_eq']

def auxR {A:Type*}[Ring A][Algebra ℂ A](d:ℂ):Both A:=
    d • (1:Both A)+I • auxSwap

theorem R_left {A:Type*}[Ring A][Algebra ℂ A](d:ℂ)(M:Both A)(p q:Fin 2×Fin 2):
    ((auxR d:Both A)*M) p q=d • M p q+I • M (flip p) q:=by
  simp [auxR,Matrix.add_mul,smul_mul_assoc,swap_left]

theorem R_right {A:Type*}[Ring A][Algebra ℂ A](d:ℂ)(M:Both A)(p q:Fin 2×Fin 2):
    (M*(auxR d:Both A)) p q=d • M p q+I • M p (flip q):=by
  simp [auxR,Matrix.mul_add,mul_smul_comm,swap_right]

theorem actual_local_RLL {n:ℕ}(i:Fin n)(u v:ℂ):
    auxR (u-v)*(lift1 (Lax i u)*lift2 (Lax i v))=
      (lift2 (Lax i v)*lift1 (Lax i u))*auxR (u-v):=by
  apply Matrix.ext
  intro p q
  rw [R_left,R_right,lift12_apply,lift12_apply,lift21_apply,lift21_apply]
  have E:=local_RTT_component i u v p.1 q.1 p.2 q.2
  unfold bracket at E
  rw [smul_sub,smul_sub] at E
  change (u-v) • (Lax i u p.1 q.1*Lax i v p.2 q.2)+
      I • (Lax i u p.2 q.1*Lax i v p.1 q.2)=
      (u-v) • (Lax i v p.2 q.2*Lax i u p.1 q.1)+
      I • (Lax i v p.2 q.1*Lax i u p.1 q.2)
  -- The auxiliary swap exchanges both row labels, not the physical operators.
  -- RTT entries with (a,b,c,d) yield the partner order on the right.
  -- Check column/row orientation using the actual reversed Lie generators.
  rw [add_comm ((u-v) • (Lax i v p.2 q.2*Lax i u p.1 q.1))]
  exact sub_eq_sub_iff_add_eq_add.mp E

#print axioms swap_left
#print axioms swap_right
#print axioms actual_local_RLL
end AdS5CFT4.Perturbative.SL2.FullRTT
