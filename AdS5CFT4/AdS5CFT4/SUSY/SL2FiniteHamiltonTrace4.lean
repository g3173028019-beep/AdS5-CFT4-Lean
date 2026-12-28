import AdS5CFT4.SUSY.SL2FiniteTrace4Deriv
/-! Sum the actual scalar derivative labels in the genuine
original finite-color vertex. No planarity/adjacency restriction:
all twelve ordered cuts of a four-slot trace survive until actual
polynomial color contractions have been taken. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.SL2Finite
set_option backward.isDefEq.respectTransparency false
def spinSum{K:ℕ}{A:Type*}[AddCommMonoid A][Module ℂ A]
 (i j:Fin K)(f:Fin K→Fin K→A):A:=
 ∑a:Fin K,∑b:Fin K,VH a b i j • f a b
lemma select_spins{K:ℕ}{A:Type*}[AddCommMonoid A][Module ℂ A]
 (i j:Fin K)(f:Fin K→Fin K→A):
 (∑a:Fin K,∑b:Fin K,∑c:Fin K,∑e:Fin K,
 VH a b c e • (δ c i • (δ e j • f a b)))=spinSum i j f:=by
 have H(a b c:Fin K):
  (∑e:Fin K,VH a b c e • (δ c i • (δ e j • f a b)))=
    if c=i then VH a b i j • f a b else 0:=by
  by_cases C:c=i
  · subst c
    simp [δ,ite_smul,smul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq']
  · simp [δ,C]
 simp_rw [H]
 simp [spinSum]
def J4{K N:ℕ}(i j:Fin K)(X Y:Mat N (Poly K N)):Poly K N:=
 spinSum i j (fun a b=>splitRead a b X Y)
def cuts4{K N:ℕ}(i j k l:Fin K):Poly K N:=
 J4 i j 1 (S k*S l)+J4 i k (S j) (S l)+J4 i l (S j*S k) 1
theorem H_trace4{K:ℕ}(N:ℕ)(i j k l:Fin K):
 H (T4 N i j k l)=(-(1/(2*(N:ℂ)))) •
   (cuts4 i j k l+cuts4 j k l i+cuts4 k l i j+cuts4 l i j k):=by
 simp only [H,actual_trace4_cuts,cutRead,smul_add,Finset.sum_add_distrib,select_spins,cuts4,J4]
-- The spin reflection is an actual property of the measured
-- divided-derivative kernel, hence two orientations agree.
lemma h_reflect{n a c:ℕ}(ha:a≤n)(hc:c≤n):
 AdS5CFT4.Perturbative.SL2.h n (n-a) (n-c)=AdS5CFT4.Perturbative.SL2.h n a c:=by
 unfold AdS5CFT4.Perturbative.SL2.h
 by_cases E:a=c
 · subst c;rw [if_pos rfl,if_pos rfl,show n-(n-a)=a by omega];ring
 · have H:n-a≠n-c:=by omega
   rw [if_neg E,if_neg H,Nat.cast_sub ha,Nat.cast_sub hc]
   rw [show (n:ℝ)-(a:ℝ)-((n:ℝ)-(c:ℝ))= -((a:ℝ)-(c:ℝ)) by ring,abs_neg]
theorem VH_reflect{K:ℕ}(a b c d:Fin K):VH b a d c=VH a b c d:=by
 unfold VH
 by_cases H:a.val+b.val=c.val+d.val
 · have S:b.val+a.val=d.val+c.val:=by omega
   rw [if_pos H,if_pos S]
   have A:a.val≤c.val+d.val:=by omega
   have B:c.val≤c.val+d.val:=by omega
   have E:=h_reflect A B
   have D:c.val+d.val-c.val=d.val:=by omega
   have Q:c.val+d.val-a.val=b.val:=by omega
   rw [Q,D] at E
   rw [show d.val+c.val=c.val+d.val by omega,E]
 · have H':b.val+a.val≠d.val+c.val:=by omega
   simp [H,H']
lemma J4_flip{K N:ℕ}(i j:Fin K)(X Y:Mat N (Poly K N)):
 J4 i j X Y=J4 j i Y X:=by
 unfold J4 spinSum
 rw [Finset.sum_comm]
 have E(a b:Fin K):VH b a i j • splitRead b a X Y=VH a b j i • splitRead a b Y X:=by
  rw [VH_reflect a b j i,split_flip b a X Y]
 simp_rw [E]
theorem H_trace4_unordered{K:ℕ}(N:ℕ)(i j k l:Fin K):
 H (T4 N i j k l)=(-(1/(N:ℂ))) •
  (J4 i j 1 (S k*S l)+J4 i k (S j) (S l)+J4 i l (S j*S k) 1+
    J4 j k 1 (S l*S i)+J4 j l (S k) (S i)+J4 k l 1 (S i*S j)):=by
 rw [H_trace4]
 unfold cuts4
 rw [J4_flip j i  (S k*S l) 1,J4_flip k i (S l) (S j),
 J4_flip k j (S l*S i) 1,J4_flip l j (S i) (S k),
 J4_flip l k (S i*S j) 1,J4_flip l i 1 (S j*S k)]
 module
#print axioms select_spins
#print axioms H_trace4_unordered
end AdS5CFT4.SUSY.SL2Finite
