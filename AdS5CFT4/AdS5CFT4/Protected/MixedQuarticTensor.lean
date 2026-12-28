import AdS5CFT4.Protected.MixedQuarticReduction
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Six actual tensor contractions in the quartic 22pp action.
The two heavy fields have n+2 symmetric indices and the tail is
an actual finite function with n indices. This avoids treating
formal cross-ratio symbols as independent couplings. The formulas
are the literal component contractions of source Eq.(85). -/
noncomputable section
namespace AdS5CFT4.Protected.MixedQuartic
open Finset
abbrev Six(R:Type*):=Fin 6→R
abbrev RankTwo(R:Type*):=Fin 6→Fin 6→R
abbrev RankP(R:Type*)(n:ℕ):=Fin 6→Fin 6→(Fin n→Fin 6)→R
variable {R:Type*} [CommRing R] {n:ℕ}

def I(A B:RankTwo R)(P Q:RankP R n):R:=
 (∑i,∑j,A i j*B i j)*(∑i,∑j,∑a,P i j a*Q i j a)
def tensorC (A B:RankTwo R)(P Q:RankP R n):R:=
 ∑i,∑j,∑k,∑l,∑a,A i j*B j k*P k l a*Q i l a
def S(A B:RankTwo R)(P Q:RankP R n):R:=
 ∑i,∑j,∑k,∑l,∑a,A i k*B j l*P l k a*Q i j a
def U(A B:RankTwo R)(P Q:RankP R n):R:=
 ∑i,∑j,∑k,∑l,∑a,A i j*B k l*P i j a*Q k l a
def slots(A B:RankTwo R)(P Q:RankP R n):Slot→R
 | .id=>I A B P Q
 | .c=>tensorC A B P Q
 | .ct=>tensorC A B Q P
 | .s=>S A B P Q
 | .u=>U A B P Q
 | .ut=>U A B Q P

def dot(a b:Six R):R:=∑i,a i*b i
def pure2(a:Six R):RankTwo R:=fun i j=>a i*a j
def tail(a:Six R)(v:Fin n→Fin 6):R:=∏i,a (v i)
def pureP(a:Six R):RankP R n:=fun i j v=>a i*a j*tail a v
lemma tail_read(a b:Six R)(n:ℕ):(∑v:Fin n→Fin 6,tail a v*tail b v)=dot a b^n:=by
 unfold tail dot
 simp_rw [←Finset.prod_mul_distrib]
 rw [Finset.sum_pow']
 simp

private lemma four_sum(A B C D:Fin 6→R)(T:(Fin n→Fin 6)→R):
 (∑i,∑j,∑k,∑l,∑a,A i*B j*C k*D l*T a)=(∑i,A i)*(∑j,B j)*(∑k,C k)*(∑l,D l)*(∑a,T a):=by
 simp only [←Finset.sum_mul,←Finset.mul_sum]
private lemma two_sum(A B:Fin 6→R)(T:(Fin n→Fin 6)→R):
 (∑i,∑j,∑a,A i*B j*T a)=(∑i,A i)*(∑j,B j)*(∑a,T a):=by
 simp only [←Finset.sum_mul,←Finset.mul_sum]

theorem literal_id(a b c e:Six R)(n:ℕ):
 I (pure2 a) (pure2 b) (pureP c :RankP R n) (pureP e)=dot a b^2*dot c e^(n+2):=by
 unfold I pureP pure2
 have A(i j:Fin 6):a i*a j*(b i*b j)=(a i*b i)*(a j*b j):=by ring
 have B(i j:Fin 6)(v:Fin n→Fin 6):c i*c j*tail c v*(e i*e j*tail e v)=(c i*e i)*(c j*e j)*(tail c v*tail e v):=by ring
 simp_rw [A,B,two_sum,tail_read]
 have F:(∑i:Fin 6,∑j:Fin 6,(a i*b i)*(a j*b j))=dot a b^2:=by unfold dot;rw [pow_two];simp only [←Finset.sum_mul,←Finset.mul_sum]
 rw [F]
 change _*((dot c e)*(dot c e)*(dot c e)^n)=_
 rw [pow_succ _ (n+1),pow_succ _ n];ring

theorem literal_c(a b c e:Six R)(n:ℕ):
 tensorC (pure2 a) (pure2 b) (pureP c:RankP R n) (pureP e)=dot a e*dot a b*dot b c*dot c e^(n+1):=by
 unfold tensorC pure2 pureP
 have E(i j k l:Fin 6)(v:Fin n→Fin 6):
  a i*a j*(b j*b k)*(c k*c l*tail c v)*(e i*e l*tail e v)=
   (a i*e i)*(a j*b j)*(b k*c k)*(c l*e l)*(tail c v*tail e v):=by ring
 simp_rw [E,four_sum,tail_read]
 unfold dot;rw [pow_succ];ring

theorem literal_s(a b c e:Six R)(n:ℕ):
 S (pure2 a) (pure2 b) (pureP c:RankP R n) (pureP e)=dot a e*dot b e*dot a c*dot b c*dot c e^n:=by
 unfold S pure2 pureP
 have E(i j k l:Fin 6)(v:Fin n→Fin 6):
  a i*a k*(b j*b l)*(c l*c k*tail c v)*(e i*e j*tail e v)=
   (a i*e i)*(b j*e j)*(a k*c k)*(b l*c l)*(tail c v*tail e v):=by ring
 simp_rw [E,four_sum,tail_read];rfl

theorem literal_u(a b c e:Six R)(n:ℕ):
 U (pure2 a) (pure2 b) (pureP c:RankP R n) (pureP e)=dot a c^2*dot b e^2*dot c e^n:=by
 unfold U pure2 pureP
 have E(i j k l:Fin 6)(v:Fin n→Fin 6):
  a i*a j*(b k*b l)*(c i*c j*tail c v)*(e k*e l*tail e v)=
   (a i*c i)*(a j*c j)*(b k*e k)*(b l*e l)*(tail c v*tail e v):=by ring
 simp_rw [E,four_sum,tail_read];unfold dot;ring

def derivativeCoupling(n:ℕ)(A B:RankTwo ℝ)(P Q:RankP ℝ n):ℝ:=
  -1/4*(tensorC A B P Q-S A B P Q)
def potentialCoupling(p:ℝ)(A B:RankTwo ℝ)(P Q:RankP ℝ n):ℝ:=
 p/8*(-I A B P Q+(p+6)*tensorC A B P Q+(3*p-4)*S A B P Q-p*U A B P Q)
theorem source_coefficients(n:ℕ)(A B:RankTwo ℝ)(P Q:RankP ℝ n):
 (∑i∈{Slot.id,Slot.c,Slot.ct,Slot.s,Slot.u,Slot.ut},derivativeTotal ((n:ℝ)+2) i*slots A B P Q i)=derivativeCoupling n A B P Q ∧
 (∑i∈{Slot.id,Slot.c,Slot.ct,Slot.s,Slot.u,Slot.ut},scalarReduced ((n:ℝ)+2) i*slots A B P Q i)=potentialCoupling ((n:ℝ)+2) A B P Q:=by
 classical
 have H:2≤(n:ℝ)+2:=by linarith [Nat.cast_nonneg (α:=ℝ) n]
 simp_rw [actual_derivative H,actual_scalar H]
 simp [correctDerivative,expectedScalar,slots,derivativeCoupling,potentialCoupling]
 <;>constructor <;>first | trivial | ring
#print axioms literal_c
#print axioms literal_s
#print axioms literal_u
#print axioms source_coefficients
end AdS5CFT4.Protected.MixedQuartic
