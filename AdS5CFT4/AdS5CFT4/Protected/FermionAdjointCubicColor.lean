import AdS5CFT4.Protected.FermionAdjointCubicWick
/-! Exact finite-colour signed index loops of the original cubic
single-fermion trace. The three even contractions have three colour
cycles; the three odd permutations constrain every index equal.
This is the full matrix-entry CAR norm, not planar counting. -/
noncomputable section
namespace AdS5CFT4.Protected.FermionTrace
open AdS5CFT4.Protected.Gaugino Matrix Finset
open scoped Classical BigOperators

def delta(P:Prop):ℂ:=if P then 1 else 0
lemma delta_mul(P Q:Prop):delta P*delta Q=delta (P∧Q):=by by_cases h:P <;>by_cases k:Q <;>simp [delta,h,k]
lemma delta_congr {P Q:Prop}(h:P↔Q):delta P=delta Q:=by simp [delta,h]
lemma pair_kr {N:ℕ}(a b c d:Fin N):kr (a,b) (c,d)=delta (a=c∧b=d):=by simp [kr,delta,Prod.mk.injEq]
lemma scalar_kr {N:ℕ}(a b:Fin N):kr a b=delta (a=b):=by simp [kr,delta]

lemma contraction0 {N:ℕ}(i j k a b c:Fin N):
 kr (i,j) (a,b) * kr (j,k) (b,c) * kr (k,i) (c,a) =
 kr i a*kr j b*kr k c:=by
 simp only [pair_kr,scalar_kr,delta_mul]
 apply delta_congr
 grind

lemma contraction1 {N:ℕ}(i j k a b c:Fin N):
 kr (i,j) (b,c) * kr (j,k) (c,a) * kr (k,i) (a,b) =
 kr i b*kr j c*kr k a:=by
 simp only [pair_kr,scalar_kr,delta_mul]
 apply delta_congr
 grind

lemma contraction2 {N:ℕ}(i j k a b c:Fin N):
 kr (i,j) (c,a) * kr (j,k) (a,b) * kr (k,i) (b,c) =
 kr i c*kr j a*kr k b:=by
 simp only [pair_kr,scalar_kr,delta_mul]
 apply delta_congr
 grind

lemma contraction3 {N:ℕ}(i j k a b c:Fin N):
 kr (i,j) (a,b) * kr (j,k) (c,a) * kr (k,i) (b,c) =
 kr i a*kr i b*kr i c*(kr i j*kr j k):=by
 simp only [pair_kr,scalar_kr,delta_mul]
 apply delta_congr
 grind

lemma contraction4 {N:ℕ}(i j k a b c:Fin N):
 kr (i,j) (b,c) * kr (j,k) (a,b) * kr (k,i) (c,a) =
 kr i a*kr i b*kr i c*(kr i j*kr j k):=by
 simp only [pair_kr,scalar_kr,delta_mul]
 apply delta_congr
 grind

lemma contraction5 {N:ℕ}(i j k a b c:Fin N):
 kr (i,j) (c,a) * kr (j,k) (b,c) * kr (k,i) (a,b) =
 kr i a*kr i b*kr i c*(kr i j*kr j k):=by
 simp only [pair_kr,scalar_kr,delta_mul]
 apply delta_congr
 grind

lemma actual_six_terms {N:ℕ}(i j k a b c:Fin N):
 determinant3 (i,j) (j,k) (k,i) (a,b) (b,c) (c,a)=
 kr i a*kr j b*kr k c+kr k a*kr i b*kr j c+kr j a*kr k b*kr i c-
 3*(kr i a*kr i b*kr i c*(kr i j*kr j k)):=by
 unfold determinant3
 simp only [mul_sub,←mul_assoc]
 rw [contraction0,contraction1,contraction2,contraction3,contraction4,contraction5]
 ring

lemma kr_summed {N:ℕ}(i:Fin N):∑ j:Fin N,kr i j=1:=by simp [kr,Finset.sum_ite_eq]

lemma unrestricted_rows {N:ℕ}(i j k:Fin N):
 (∑a:Fin N,∑b:Fin N,∑c:Fin N,kr i a*kr j b*kr k c)=1:=by
 simp_rw [←mul_sum,kr_summed,mul_one]
 simp_rw [←mul_sum,kr_summed,mul_one]
 exact kr_summed _

lemma constrained_rows {N:ℕ}(i j k:Fin N):
 (∑a:Fin N,∑b:Fin N,∑c:Fin N,kr i a*kr i b*kr i c*(kr i j*kr j k))=kr i j*kr j k:=by
 simp_rw [←sum_mul]
 rw [unrestricted_rows,mul_comm, mul_one]

lemma measured_row {N:ℕ}(i j k:Fin N):
 (∑a:Fin N,∑b:Fin N,∑c:Fin N,determinant3 (i,j) (j,k) (k,i) (a,b) (b,c) (c,a))=
 3-3*(kr i j*kr j k):=by
 simp_rw [actual_six_terms,sum_sub_distrib,sum_add_distrib]
 have C:(∑a:Fin N,∑b:Fin N,∑c:Fin N,3*(kr i a*kr i b*kr i c*(kr i j*kr j k)))=
    3*(∑a:Fin N,∑b:Fin N,∑c:Fin N,kr i a*kr i b*kr i c*(kr i j*kr j k)):=by simp_rw [mul_sum]
 rw [C,unrestricted_rows,unrestricted_rows,unrestricted_rows,constrained_rows]
 ring

/-- Exact rank-dependent signed finite-colour norm. In contrast
with a complex bosonic Tr(Z³), Pauli exchange subtracts 3N. -/
theorem true_unit_entry_cubic_norm(N:ℕ):
 traceBra N (traceWord N 3)= (3*(N:ℂ)*((N:ℂ)^2-1)) • (1:Fock N):=by
 rw [actual_trace_cube_Wick]
 simp_rw [measured_row,sum_sub_distrib]
 have B:(∑i:Fin N,∑j:Fin N,∑k:Fin N,kr i j*kr j k)=(N:ℂ):=by
    simp_rw [←mul_sum,kr_summed,mul_one]
    simp_rw [kr_summed]
    simp
 have C:(∑i:Fin N,∑j:Fin N,∑k:Fin N,3*(kr i j*kr j k))=3*(N:ℂ):=by
    rw [←B]
    simp_rw [mul_sum]
 rw [C]
 apply congrArg (fun z:ℂ=>z • (1:Fock N))
 simp only [sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
 ring

#print axioms actual_six_terms
#print axioms measured_row
#print axioms true_unit_entry_cubic_norm
end AdS5CFT4.Protected.FermionTrace
