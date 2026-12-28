import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Data.Finsupp.Order
import Mathlib.Tactic.NoncommRing
/-! Rank-independent refinement of the earlier SU(2) BMN
construction. The genuine contraction-and-wedge differential on
an exterior coefficient algebra and commuting f exponents is
nilpotent whenever the actual source covector annihilates its
f-to-fermion vectors. No fixed three-color enumeration. -/
noncomputable section
namespace AdS5CFT4.SUSY.BMNGeneric
open Finset
open scoped Classical BigOperators
variable {R C V:Type*} [CommRing R] [Fintype C] [DecidableEq C] [AddCommGroup V] [Module R V]
abbrev E (R V:Type*) [CommRing R] [AddCommGroup V] [Module R V]:=ExteriorAlgebra R V
abbrev Exp (C:Type*):=C→₀ℕ
abbrev A (R C V:Type*) [CommRing R] [AddCommGroup V] [Module R V]:=Exp C→₀E R V
abbrev EndA (R C V:Type*) [CommRing R] [AddCommGroup V] [Module R V]:=A R C V→ₗ[R]A R C V

def K (q:Module.Dual R V):E R V→ₗ[R]E R V:=CliffordAlgebra.contractLeft q
def W (v:V):E R V→ₗ[R]E R V:=LinearMap.mulLeft R (ExteriorAlgebra.ι R v)
def drop (c:C) (m:Exp C):Exp C:=m-Finsupp.single c 1
def P (q:Module.Dual R V):EndA R C V:=Finsupp.lsum R (fun m=>(Finsupp.lsingle m).comp (K q))
def F (f:C→V) (c:C):EndA R C V:=Finsupp.lsum R
  (fun m:Exp C=>(m c:R) • ((Finsupp.lsingle (drop c m)).comp (W (f c))))
def Q (q:Module.Dual R V) (f:C→V):EndA R C V:=P q+∑c:C,F f c

lemma P_read (q:Module.Dual R V) (m:Exp C) (e:E R V):
    P q (Finsupp.single m e)=Finsupp.single m (K q e) := by
  rw [P,Finsupp.lsum_single]
  rfl
lemma F_read (f:C→V) (c:C) (m:Exp C) (e:E R V):
    F f c (Finsupp.single m e)=(m c:R) • Finsupp.single (drop c m) (W (f c) e):=by
  rw [F,Finsupp.lsum_single]
  rfl
theorem Q_read (q:Module.Dual R V) (f:C→V) (m:Exp C) (e:E R V):
    Q q f (Finsupp.single m e)=Finsupp.single m (K q e)+
      ∑c:C,(m c:R) • Finsupp.single (drop c m) (W (f c) e):=by
  simp only [Q,LinearMap.add_apply,LinearMap.sum_apply,P_read,F_read]

lemma drop_other (c d:C) (h:c≠d) (m:Exp C):drop c m d=m d := by
  simp [drop,Finsupp.tsub_apply,Finsupp.single_eq_of_ne h.symm]
lemma drop_comm (c d:C) (m:Exp C):drop c (drop d m)=drop d (drop c m):=by
  ext i
  simp only [drop,Finsupp.tsub_apply]
  omega
lemma W_square (v:V) (e:E R V):W v (W v e)=0:=by
  change ExteriorAlgebra.ι R v*(ExteriorAlgebra.ι R v*e)=0
  rw [←mul_assoc,ExteriorAlgebra.ι_sq_zero,zero_mul]
lemma W_anti (u v:V) (e:E R V):W u (W v e)= -W v (W u e):=by
  apply eq_neg_of_add_eq_zero_left
  change ExteriorAlgebra.ι R u*(ExteriorAlgebra.ι R v*e)+
    ExteriorAlgebra.ι R v*(ExteriorAlgebra.ι R u*e)=0
  rw [←mul_assoc,←mul_assoc,←add_mul,ExteriorAlgebra.ι_add_mul_swap,zero_mul]
lemma K_W_anti (q:Module.Dual R V) (v:V) (H:q v=0) (e:E R V):
    K q (W v e)= -W v (K q e):=by
  change CliffordAlgebra.contractLeft q (ExteriorAlgebra.ι R v*e)=_
  rw [CliffordAlgebra.contractLeft_ι_mul,H,zero_smul,zero_sub]
  rfl

lemma P_sq (q:Module.Dual R V):(P (C:=C) q)^2=0:=by
  rw [pow_two]
  apply Finsupp.lhom_ext
  intro m e
  change P q (P q (Finsupp.single m e))=0
  rw [P_read,P_read]
  change Finsupp.single m (CliffordAlgebra.contractLeft q (CliffordAlgebra.contractLeft q e))=0
  rw [CliffordAlgebra.contractLeft_contractLeft,Finsupp.single_zero]
lemma F_double (f:C→V) (c d:C) (m:Exp C) (e:E R V):
    F f c (F f d (Finsupp.single m e))=((m d:R)*(drop d m c:R)) •
      Finsupp.single (drop c (drop d m)) (W (f c) (W (f d) e)):=by
  rw [F_read,map_smul,F_read,smul_smul]
lemma F_sq (f:C→V) (c:C):F (R:=R) f c*F f c=0:=by
  apply Finsupp.lhom_ext
  intro m e
  change F f c (F f c (Finsupp.single m e))=0
  rw [F_double,W_square,Finsupp.single_zero,smul_zero]
lemma F_anti (f:C→V) (c d:C):F (R:=R) f c*F f d+F f d*F f c=0:=by
  by_cases h:c=d
  · subst d;rw [F_sq,add_zero]
  apply Finsupp.lhom_ext
  intro m e
  change F f c (F f d (Finsupp.single m e))+F f d (F f c (Finsupp.single m e))=0
  rw [F_double,F_double,drop_other d c (Ne.symm h),drop_other c d h,drop_comm c d,
    W_anti (f c) (f d),Finsupp.single_neg,mul_comm (m d:R) (m c:R),smul_neg,neg_add_cancel]
lemma P_F_anti (q:Module.Dual R V) (f:C→V) (c:C) (H:q (f c)=0):
    P q*F f c+F f c*P q=0:=by
  apply Finsupp.lhom_ext
  intro m e
  change P q (F f c (Finsupp.single m e))+F f c (P q (Finsupp.single m e))=0
  rw [F_read,map_smul,P_read,P_read,F_read,←smul_add,←Finsupp.single_add,
    K_W_anti q _ H,neg_add_cancel,Finsupp.single_zero,smul_zero]

lemma anti_sum (A:EndA R C V) (G:C→EndA R C V) (s:Finset C)
    (H:∀c∈s,A*G c+G c*A=0):
    A*(∑c∈s,G c)+(∑c∈s,G c)*A=0:=by
  rw [mul_sum,sum_mul,←sum_add_distrib]
  exact sum_eq_zero H

lemma F_sum_square (f:C→V) (s:Finset C):(∑c∈s,F (R:=R) f c)*(∑c∈s,F f c)=0:=by
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert c s h IH =>
    rw [sum_insert h]
    have E:=anti_sum (R:=R) (F f c) (F f) s (fun d _=>F_anti f c d)
    calc
      _=F f c*F f c+(∑d∈s,F f d)*(∑d∈s,F f d)+
        (F f c*(∑d∈s,F f d)+(∑d∈s,F f d)*F f c):=by noncomm_ring
      _=0:=by rw [F_sq,IH,E];simp

theorem Q_nilpotent (q:Module.Dual R V) (f:C→V) (H:∀c,q (f c)=0):
    Q q f*Q q f=0 := by
  unfold Q
  have A:=anti_sum (P (C:=C) q) (F f) univ (fun c _=>P_F_anti q f c (H c))
  have B:=F_sum_square (R:=R) f univ
  have E:=P_sq (C:=C) q
  rw [pow_two] at E
  calc
    _=P q*P q+(∑c:C,F f c)*(∑c:C,F f c)+
      (P q*(∑c:C,F f c)+(∑c:C,F f c)*P q):=by noncomm_ring
    _=0:=by rw [A,B,E];simp

#print axioms Q_nilpotent
end AdS5CFT4.SUSY.BMNGeneric
