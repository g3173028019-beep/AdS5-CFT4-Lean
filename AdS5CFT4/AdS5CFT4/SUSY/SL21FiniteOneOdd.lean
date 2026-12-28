import AdS5CFT4.SUSY.SL2FiniteHermitianVertex
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
/-! SL(2|1) with exactly one fermionic letter and total derivative
number≤1. The spin/color modes are true independent exterior
letters over the scalar polynomial ring. There is a faithful
auxiliary four-flavor polynomial read only on the ONE-odd
subspace; no replacement of the full fermion exterior algebra
by a commuting polynomial algebra. This read lets us reuse the
already measured color split/join normal-ordering. -/
noncomputable section
open MvPolynomial BigOperators
namespace AdS5CFT4.SUSY.SL21Finite
open AdS5CFT4.SUSY.SL2Finite (Ix Coord Poly mono)
set_option backward.isDefEq.respectTransparency false
abbrev Vec(N:ℕ):=Coord 2 N→Poly 2 N
abbrev Ext(N:ℕ):=ExteriorAlgebra (Poly 2 N) (Vec N)
def be(N:ℕ):Coord 2 N↪Coord 4 N where
 toFun p:=(⟨p.1.val,by omega⟩,p.2)
 inj' :=by intro a b h;have H:=congrArg Prod.fst h;have G:=congrArg Prod.snd h;exact Prod.ext (Fin.ext (by exact congrArg (Fin.val (n:=4)) H)) G
def oe(N:ℕ):Coord 2 N↪Coord 4 N where
 toFun p:=(⟨p.1.val+2,by omega⟩,p.2)
 inj' :=by intro a b h;have H:=congrArg Prod.fst h;have G:=congrArg Prod.snd h;exact Prod.ext (Fin.ext (by have J:=congrArg Fin.val H;change a.1.val+2=b.1.val+2 at J;omega)) G
lemma disjoint{N:ℕ}(p q:Coord 2 N):be N p≠oe N q:=by
 intro H
 have E:=congrArg (fun x:Coord 4 N=>x.1.val) H
 change p.1.val=q.1.val+2 at E
 omega
def liftB{N:ℕ}(P:Poly 2 N):Poly 4 N:=rename (be N) P
def book{N:ℕ}(v:Vec N):Poly 4 N:=
 ∑p:Coord 2 N,liftB (v p)*X (oe N p)
def χ{N:ℕ}(p:Coord 2 N):Ext N:=ExteriorAlgebra.ι (Poly 2 N) (Pi.single p 1)
def actual{N:ℕ}(v:Vec N):Ext N:=ExteriorAlgebra.ι (Poly 2 N) v
def car{N:ℕ}(p:Coord 2 N):Module.End (Poly 2 N) (Ext N):=
 CliffordAlgebra.contractLeft (LinearMap.proj (R:=Poly 2 N) (φ:=fun _ :Coord 2 N=>Poly 2 N) p)
theorem actual_car{N:ℕ}(p:Coord 2 N)(v:Vec N):
 car p (actual v)=algebraMap (Poly 2 N) (Ext N) (v p):=by
 unfold car actual
 rw [CliffordAlgebra.contractLeft_ι];rfl
theorem actual_single{N:ℕ}(p:Coord 2 N)(P:Poly 2 N):
 actual (Pi.single p P)=P • χ p:=by
 unfold actual χ
 rw [←map_smul]
 congr 1;ext q;by_cases E:p=q<;>simp [Pi.single_apply,E]
theorem actual_injective(N:ℕ):Function.Injective (actual (N:=N)):=by
 intro v w H
 funext p
 have E:=congrArg (car p) H
 rw [actual_car,actual_car] at E
 exact (ExteriorAlgebra.algebraMap_leftInverse (Vec N)).injective E
lemma oddD_lift{N:ℕ}(p:Coord 2 N)(P:Poly 2 N):
 pderiv (oe N p) (liftB P)=0:=by
 apply pderiv_eq_zero_of_notMem_vars
 intro H
 obtain ⟨q,h,E⟩:=mem_vars_rename (be N) P H
 exact disjoint q p E
lemma evenD_lift{N:ℕ}(p:Coord 2 N)(P:Poly 2 N):
 pderiv (be N p) (liftB P)=liftB (pderiv p P):=pderiv_rename (be N).injective p P
lemma book_single{N:ℕ}(p:Coord 2 N)(P:Poly 2 N):
 book (Pi.single p P)=liftB P*X (oe N p):=by
 unfold book
 simp [Pi.single_apply,apply_ite,liftB,ite_mul,Finset.sum_ite_eq,Finset.sum_ite_eq']
theorem oddD_book{N:ℕ}(p:Coord 2 N)(v:Vec N):
 pderiv (oe N p) (book v)=liftB (v p):=by
 unfold book
 simp only [map_sum,pderiv_mul,oddD_lift,zero_mul,zero_add,pderiv_X]
 simp [Pi.single_apply,(oe N).injective.eq_iff,mul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq']
theorem evenD_book{N:ℕ}(p:Coord 2 N)(v:Vec N):
 pderiv (be N p) (book v)=book (fun q=>pderiv p (v q)):=by
 unfold book
 simp_rw [map_sum,pderiv_mul,evenD_lift,pderiv_X_of_ne (disjoint p _).symm,mul_zero,add_zero]
theorem book_inj(N:ℕ):Function.Injective (book (N:=N)):=by
 intro v w H
 funext p
 have E:=congrArg (pderiv (oe N p)) H
 rw [oddD_book,oddD_book] at E
 exact rename_injective (be N) (be N).injective E
lemma lift_mul{N:ℕ}(P Q:Poly 2 N):liftB (P*Q)=liftB P*liftB Q:=by simp [liftB]
lemma lift_X{N:ℕ}(p:Coord 2 N):liftB (X p)=X (be N p):=by simp [liftB]
lemma book_mul_even{N:ℕ}(P:Poly 2 N)(v:Vec N):
 liftB P*book v=book (fun q=>P*v q):=by
 unfold book
 simp only [Finset.mul_sum,lift_mul,mul_assoc]
theorem actual_mixed_mono{N:ℕ}(a b c d:Coord 2 N)(v:Vec N):
 mono (be N a) (oe N b) (be N c) (oe N d) (book v)=
  book (Pi.single b (X a*pderiv c (v d))):=by
 unfold mono
 rw [evenD_book,oddD_book,book_single,lift_mul,lift_X]
 ring
theorem actual_even_mono{N:ℕ}(a b c d:Coord 2 N)(v:Vec N):
 mono (be N a) (be N b) (be N c) (be N d) (book v)=
  book (fun p=>mono a b c d (v p)):=by
 unfold mono
 rw [evenD_book,evenD_book,←lift_X a,←lift_X b,book_mul_even,book_mul_even]
theorem two_odd_zero{N:ℕ}(a b:Coord 4 N)(c d:Coord 2 N)(v:Vec N):
 mono a b (oe N c) (oe N d) (book v)=0:=by
 unfold mono
 rw [oddD_book,oddD_lift,mul_zero,mul_zero]
#print axioms actual_car
#print axioms actual_injective
#print axioms book_inj
#print axioms actual_mixed_mono
#print axioms actual_even_mono
#print axioms two_odd_zero
end AdS5CFT4.SUSY.SL21Finite
