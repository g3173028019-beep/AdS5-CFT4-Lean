import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Notation
/-! Actual bilinear symplectic-boson contractions in the protected
Schur free-field realization. Beem et al. arXiv:1312.5344 §5.3.
q_i^a(z) q_j^b(w) has simple pole δ_ab ε_ij. Both Wick double
pairings and all four single pairings are summed over finite color;
the singular coefficients are not an assumed Lie algebra.
No assertion about the whole quantum relative BRST cohomology. -/
noncomputable section
namespace AdS5CFT4.SUSY.Schur
open Finset Matrix
abbrev M2:=Matrix (Fin 2) (Fin 2) ℝ
def eps:M2:=!![0,1;-1,0]
inductive G where | E | F | H deriving DecidableEq
def m:G→M2
 | .E=> !![1,0;0,0]
 | .F=> !![0,0;0,-1]
 | .H=> !![0,-1/2;-1/2,0]
def bil(M:M2)(q:Fin 2→ℝ):ℝ:= (∑i,∑j,M i j*q i*q j)/2
def single(M N:M2)(q r:Fin 2→ℝ):ℝ:=
 (∑i,∑j,∑k,∑l,M i j*N k l*
   (eps i k*q j*r l+eps i l*q j*r k+eps j k*q i*r l+eps j l*q i*r k))/4
def double(M N:M2):ℝ:=
 (∑i,∑j,∑k,∑l,M i j*N k l*(eps i k*eps j l+eps i l*eps j k))/4
def curr {D:ℕ}(g:G)(q:Fin D→Fin 2→ℝ):ℝ:=∑a,bil (m g) (q a)
def singleWick {D:ℕ}(g h:G)(q:Fin D→Fin 2→ℝ):ℝ:=
 ∑a,∑b,if a=b then single (m g) (m h) (q a) (q b) else 0
def doubleWick {D:ℕ}(g h:G):ℝ:=
 ∑a:Fin D,∑b:Fin D,if a=b then double (m g) (m h) else 0
theorem single_color {D:ℕ}(g h:G)(q:Fin D→Fin 2→ℝ):
 singleWick g h q=∑a,single (m g) (m h) (q a) (q a):=by
  unfold singleWick;apply sum_congr rfl;intro a _
  rw [sum_ite_eq];simp
theorem double_color {D:ℕ}(g h:G):
 doubleWick (D:=D) g h=(D:ℝ)*double (m g) (m h):=by
  unfold doubleWick;have Q(a:Fin D):(∑b:Fin D,if a=b then double (m g) (m h) else 0)=double (m g) (m h):=by
    rw [sum_ite_eq];simp
  simp_rw [Q];simp
def comm(G1 G2:G)(q:Fin 2→ℝ):ℝ:=
 match G1,G2 with
 | .E,.F=>2*bil (m .H) q
 | .F,.E=> -2*bil (m .H) q
 | .H,.E=>bil (m .E) q
 | .E,.H=> -bil (m .E) q
 | .H,.F=> -bil (m .F) q
 | .F,.H=>bil (m .F) q
 | _,_=>0
def levelPair(G1 G2:G):ℝ:=
 match G1,G2 with
 | .E,.F=> -1/2
 | .F,.E=> -1/2
 | .H,.H=> -1/4
 | _,_=>0
theorem actual_simple(g h:G)(q:Fin 2→ℝ):
 single (m g) (m h) q q=comm g h q:=by
  cases g <;>cases h <;>norm_num [single,comm,bil,m,eps,Fin.sum_univ_two] <;>ring
theorem actual_double(g h:G):double (m g) (m h)=levelPair g h:=by
  cases g <;>cases h <;>norm_num [double,levelPair,m,eps,Fin.sum_univ_two]
theorem affine_su2 {D:ℕ}(g h:G)(q:Fin D→Fin 2→ℝ):
 singleWick g h q=(∑a,comm g h (q a)) ∧
 doubleWick (D:=D) g h=(D:ℝ)*levelPair g h:=by
  rw [single_color,double_color,actual_double];simp_rw [actual_simple];simp
theorem root_level(D:ℕ):
 doubleWick (D:=D) .E .F= -(D:ℝ)/2 ∧
 doubleWick (D:=D) .H .H= -(D:ℝ)/4:=by
  rw [double_color,double_color,actual_double,actual_double];norm_num [levelPair];constructor<;>ring
#print axioms affine_su2
#print axioms root_level
end AdS5CFT4.SUSY.Schur
