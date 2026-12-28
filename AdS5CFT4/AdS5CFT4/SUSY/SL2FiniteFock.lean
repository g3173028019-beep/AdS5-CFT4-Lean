import AdS5CFT4.SUSY.SL2FiniteColorSew
import AdS5CFT4.Perturbative.SL2OccupationMatrix
import AdS5CFT4.Perturbative.SL2PhysicalDescendantGram
import Mathlib.Algebra.MvPolynomial.PDeriv
/-! Actual finite-color chiral SL(2) scalar derivative modes. Use
the divided covariant-derivative letter (D_+)^n Z/n!, whose free
radial norm was independently measured by SL2PhysicalDescendantGram.
Thus the polynomial coordinates have ordinary unit Bargmann norm
for every independent derivative level and color. Original one-loop
normal ordering is Beisert hep-th/0307015 Eq(2.16),(2.22);
C_{ab;cd}=H'_{ab;cd}/2 uses the separately integrated light-ray
occupation matrix Eq(3.14), not an assumed planar color sum.
Finite cutoff K is closed on total derivative level <K. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.SL2Finite
set_option backward.isDefEq.respectTransparency false
abbrev Coord(K N:ℕ):=Fin K×Ix N
abbrev Poly(K N:ℕ):=MvPolynomial (Coord K N) ℂ
def Z{K N:ℕ}(a:Fin K):Mat N (Poly K N):=fun i j=>X (a,i,j)
def dm{K N:ℕ}(a:Fin K)(p:Ix N)(A:Mat N (Poly K N)):Mat N (Poly K N):=
 fun i j=>pderiv (a,p) (A i j)
lemma dm_mul{K N:ℕ}(a:Fin K)(p:Ix N)(A B:Mat N (Poly K N)):
 dm a p (A*B)=dm a p A*B+A*dm a p B:=by
 ext i j
 simp only [dm,Matrix.mul_apply,Matrix.add_apply,map_sum,pderiv_mul,Finset.sum_add_distrib]
lemma dm_trace{K N:ℕ}(a:Fin K)(p:Ix N)(A:Mat N (Poly K N)):
 pderiv (a,p) (trace A)=trace (dm a p A):=by simp [Matrix.trace,Matrix.diag,dm,map_sum]
lemma dm_Z{K N:ℕ}(a b:Fin K)(p:Ix N):
 dm a p (Z (N:=N) b)=if a=b then E p else 0:=by
 rcases p with ⟨i,j⟩
 ext k l
 have H:dm a (i,j) (Z (N:=N) b) k l=
   Pi.single (M:=fun _ :Coord K N=>Poly K N) (a,i,j) 1 (b,k,l):=by
  change pderiv (a,(i,j)) (X (b,(k,l)))=_
  rw [pderiv_X]
 rw [H]
 by_cases T:a=b
 · subst b
   by_cases P:i=k∧j=l
   · rcases P with ⟨rfl,rfl⟩;simp [E,Matrix.single]
   · simp [E,Matrix.single,Pi.single_apply,Prod.mk.injEq,eq_comm,P]
 · simp [T,Pi.single_apply,Prod.mk.injEq,eq_comm]
lemma dm_E{K N:ℕ}(a:Fin K)(p q:Ix N):
 dm a p (E q:Mat N (Poly K N))=0:=by
 ext i j;simp [dm,E,Matrix.single,apply_ite]
def coefficient{K N:ℕ}(a b:Fin K)(p q:Ix N):Poly K N:=
 trace (br (Z (N:=N) a) (E (d p))*br (Z (N:=N) b) (E (d q)))
def V{K N:ℕ}(a b c e:Fin K)(P:Poly K N):Poly K N:=
 ∑p:Ix N,∑q:Ix N,coefficient (N:=N) a b p q*pderiv (e,q) (pderiv (c,p) P)
def VH{K:ℕ}(a b c d:Fin K):ℂ:=
 if a.val+b.val=c.val+d.val then
   (AdS5CFT4.Perturbative.SL2.h (c.val+d.val) a.val c.val:ℂ) else 0
def H{K N:ℕ}(P:Poly K N):Poly K N:=
 (-(1/(2*(N:ℂ)))) • ∑a:Fin K,∑b:Fin K,∑c:Fin K,∑e:Fin K,
 VH a b c e • V a b c e P
theorem actual_vertex_swap{K N:ℕ}(a b c d:Fin K)(P:Poly K N):
 V a b c d P=V b a d c P:=by
 unfold V coefficient
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl;intro q _
 apply Finset.sum_congr rfl;intro p _
 rw [Matrix.trace_mul_comm,pderiv_comm]
theorem physical_vertex_linear{K N:ℕ}(a b c d:Fin K):
 ∃L:Poly K N→ₗ[ℂ]Poly K N,∀P,L P=V a b c d P:=by
 let L:Poly K N→ₗ[ℂ]Poly K N:=∑p:Ix N,∑q:Ix N,
   (LinearMap.mulLeft ℂ (coefficient (N:=N) a b p q)).comp ((pderiv (d,q)).toLinearMap.comp (pderiv (c,p)).toLinearMap)
 refine ⟨L,?_⟩
 intro P;simp [L,V,LinearMap.sum_apply]
#print axioms dm_Z
#print axioms actual_vertex_swap
#print axioms physical_vertex_linear
end AdS5CFT4.SUSY.SL2Finite
