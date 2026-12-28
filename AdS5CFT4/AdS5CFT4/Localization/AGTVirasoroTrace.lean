import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Tactic
/-! Okuda--Pestun arXiv:1004.1222, Eq.(8) and the following
weight-one torus block. The primary-field mode commutator
[L_n,V_m]=((h-1)n-m)V_{n+m} and the actual ordered PBW
descendant basis of a nondegenerate internal Verma module
are representation-theoretic inputs. At h=1, m=0, the
mode commutes exactly with every lowering operator. We
prove its action on *every* ordered descendant and its
true finite-level linear trace, not just the vacuum term. -/
noncomputable section
open Finset Complex Module
namespace AdS5CFT4.Localization.AGT
variable {V W:Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
abbrev End(V:Type*)[AddCommGroup V][Module ℂ V]:=V→ₗ[ℂ]V
def ward (L F:ℤ→End V)(h:ℂ):Prop:=
    ∀n m, L n*F m-F m*L n=(((h-1)*(n:ℂ)-(m:ℂ))•F (n+m))
theorem weight_one_commute(L F:ℤ→End V)(H:ward L F 1)(n:ℤ)(x:V):
    F 0 (L n x)=L n (F 0 x):=by
  have A:=congrArg (fun T:End V↦T x) (H n 0)
  simp only [LinearMap.sub_apply,mul_apply_eq_comp,sub_self,zero_mul,Int.cast_zero,sub_zero,zero_smul,LinearMap.zero_apply] at A
  exact (sub_eq_zero.mp A).symm
def descendant(L:ℤ→End V):List ℕ→V→V
  | [],v=>v
  | n::ns,v=>L (-(n:ℤ)) (descendant L ns v)
theorem commute_descendants(L F:ℤ→End V)(H:ward L F 1)(Ω:V)(c:ℂ)(C:F 0 Ω=c•Ω)
    (ns:List ℕ):F 0 (descendant L ns Ω)=c•descendant L ns Ω:=by
  induction ns with
  | nil=>exact C
  | cons n ns IH=>
      rw [descendant,weight_one_commute L F H,IH,map_smul]
def order{n:ℕ}(p:Nat.Partition n):List ℕ:=p.parts.sort (· ≥ ·)
theorem ordered_grade{n:ℕ}(p:Nat.Partition n):(order p).sum=n:=by
  change (p.parts.sort (· ≥ ·)).sum=n
  rw [←Multiset.sum_coe,Multiset.sort_eq]
  exact p.parts_sum
theorem full_level_action(L F:ℤ→End V)(H:ward L F 1)(Ω:V)(c:ℂ)(C:F 0 Ω=c•Ω)
    {n:ℕ}(B:Basis (Nat.Partition n) ℂ W)(ι:W→ₗ[ℂ]V)(I:Function.Injective ι)
    (P:∀p,ι (B p)=descendant L (order p) Ω)(Z:End W)(Zeq:∀x,ι (Z x)=F 0 (ι x)):
    Z=c•LinearMap.id:=by
  apply B.ext
  intro p
  apply I
  rw [Zeq,P,commute_descendants L F H Ω c C,LinearMap.smul_apply,LinearMap.id_apply,map_smul,P]
theorem actual_level_trace(L F:ℤ→End V)(H:ward L F 1)(Ω:V)(c:ℂ)(C:F 0 Ω=c•Ω)
    {n:ℕ}(B:Basis (Nat.Partition n) ℂ W)(ι:W→ₗ[ℂ]V)(I:Function.Injective ι)
    (P:∀p,ι (B p)=descendant L (order p) Ω)(Z:End W)(Zeq:∀x,ι (Z x)=F 0 (ι x)):
    LinearMap.trace ℂ W Z=c*(Fintype.card (Nat.Partition n):ℂ):=by
  haveI:FiniteDimensional ℂ W:=Module.Finite.of_basis B
  rw [full_level_action L F H Ω c C B ι I P Z Zeq,map_smul,LinearMap.trace_id,
    Module.finrank_eq_card_basis B,smul_eq_mul]
#print axioms commute_descendants
#print axioms actual_level_trace
end AdS5CFT4.Localization.AGT
