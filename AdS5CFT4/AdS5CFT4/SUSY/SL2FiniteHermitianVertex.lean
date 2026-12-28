import AdS5CFT4.SUSY.SL2FiniteHermitianGram
/-! Expand the ORIGINAL matrix trace source into individual
color entries before using Gaussian adjoints. This proves
Hermitian transposition of every finite-color vertex as a
polynomial identity in the actual measure. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.Protected.Gaussian (inner)
open AdS5CFT4.Perturbative.BargmannTransport
set_option backward.isDefEq.respectTransparency false
lemma Z_span{K N:ℕ}(a:Fin K):
 Z (N:=N) a=∑r:Ix N,(X (a,r):Poly K N) • (E r:Mat N (Poly K N)):=by
 apply Matrix.ext
 intro i j
 simp only [Z,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Fintype.sum_prod_type,E]
 simp [Matrix.single,ite_and,mul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq']
lemma br_Z_span{K N:ℕ}(a:Fin K)(p:Ix N):
 br (Z (N:=N) a) (E (d p))=∑r:Ix N,(X (a,r):Poly K N) • br (E r:Mat N (Poly K N)) (E (d p)):=by
 rw [Z_span]
 unfold br
 simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_sub,Finset.sum_sub_distrib]
lemma E_mapC{K N:ℕ}(p:Ix N):
 (E p:Mat N (Poly K N))=(E p:Mat N ℂ).map (C:ℂ→+*Poly K N):=by
 apply Matrix.ext;intro i j
 by_cases I:p.1=i∧p.2=j <;>simp [E,Matrix.single,I]
lemma color_mapC{K N:ℕ}(r s p q:Ix N):
 trace (br (E r:Mat N (Poly K N)) (E (d p))*br (E s) (E (d q)))=C (color r s p q):=by
 unfold br color
 simp only [E_mapC]
 rw [←Matrix.map_mul,←Matrix.map_mul,←Matrix.map_sub,←Matrix.map_mul,←Matrix.map_mul,←Matrix.map_sub,←Matrix.map_mul]
 simp only [←AddMonoidHom.map_trace]
 all_goals first | rfl | exact map_add (C:ℂ→+*Poly K N) | exact map_sub (C:ℂ→+*Poly K N) | exact map_mul (C:ℂ→+*Poly K N) | exact map_zero (C:ℂ→+*Poly K N)
theorem coefficient_entries{K N:ℕ}(a b:Fin K)(p q:Ix N):
 coefficient (N:=N) a b p q=
 ∑r:Ix N,∑s:Ix N,X (a,r)*X (b,s)*C (color r s p q):=by
 unfold coefficient
 simp_rw [br_Z_span]
 simp only [Finset.sum_mul,Finset.mul_sum,Matrix.trace_sum,smul_mul_assoc,mul_smul_comm,Matrix.trace_smul,smul_smul,smul_eq_mul,color_mapC]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl;intro r _
 apply Finset.sum_congr rfl;intro s _
 ring
lemma sum2_read{ι γ:Type*}[Fintype ι][AddCommMonoid γ](f:ι×ι→γ):
 (∑x,f x)=∑p:ι,∑q:ι,f (p,q):=Fintype.sum_prod_type _
theorem vertex_entries{K N:ℕ}(a b c d:Fin K)(P:Poly K N):
 V a b c d P=
 ∑i:Ix N×Ix N,∑o:Ix N×Ix N,
 color o.1 o.2 i.1 i.2 • mono (a,o.1) (b,o.2) (c,i.1) (d,i.2) P:=by
 unfold V
 rw [sum2_read (ι:=Ix N)]
 simp_rw [sum2_read (ι:=Ix N)]
 simp only [coefficient_entries,Finset.sum_mul,MvPolynomial.smul_eq_C_mul,mono]
 apply Finset.sum_congr rfl;intro p _
 apply Finset.sum_congr rfl;intro q _
 apply Finset.sum_congr rfl;intro r _
 apply Finset.sum_congr rfl;intro s _
 ring
theorem V_Hermitian{K N:ℕ}(a b c d:Fin K)(P Q:Poly K N):
 inner (V a b c d P) Q=inner P (V c d a b Q):=by
 rw [vertex_entries,vertex_entries]
 simp_rw [inner_sum_left,inner_sum_right,bra_smul,ket_smul,color_real,mono_adjoint]
 rw [Finset.sum_comm]
 simp only [color_sym]
#print axioms coefficient_entries
#print axioms vertex_entries
#print axioms V_Hermitian
end AdS5CFT4.SUSY.SL2Finite
