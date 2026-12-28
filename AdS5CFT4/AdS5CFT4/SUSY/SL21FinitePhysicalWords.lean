import AdS5CFT4.SUSY.SL21FiniteTrace
/-! The mixed trace polynomials used in the actual color
computation have exactly one odd occurrence, including the
tracefree center subtraction. They are explicit images of
actual exterior degree-1 vectors, not a general commuting
approximation to Grassmann matrices. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.SL21Finite
open AdS5CFT4.SUSY.SL2Finite (Ix Coord Poly Mat S Z E PE ic T4 T22 T2 Z_span traceE)
set_option backward.isDefEq.respectTransparency false
def eb(a:Fin 2):Fin 4:=⟨a.val,by omega⟩
def fb(a:Fin 2):Fin 4:=⟨a.val+2,by omega⟩
lemma ev_map_Z{N:ℕ}(a:Fin 2):
 (Z (N:=N) a).map (rename (be N))=Z (eb a):=by
 apply Matrix.ext
 intro i j
 change rename (be N) (X (a,i,j))=X (eb a,i,j)
 rw [rename_X];rfl
lemma even_map_S{N:ℕ}(a:Fin 2):
 (S (N:=N) a).map (rename (be N))=S (eb a):=by
 unfold S
 rw [Matrix.map_sub,ev_map_Z]
 have H:rename (be N) (trace (Z a))=trace (Z (N:=N) (eb a)):=by rw [AddMonoidHom.map_trace,ev_map_Z]
 apply Matrix.ext
 intro i j
 by_cases I:i=j<;>simp [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,I,ic,H]
 all_goals first | exact map_sub (rename (be N)) | exact map_add (rename (be N)) | exact map_mul (rename (be N)) | exact map_zero (rename (be N))
lemma map_PE{N:ℕ}(p:Ix N):
 (PE (ic 2 N) p).map (rename (be N))=PE (ic 4 N) p:=by
 have E0:(E p:Mat N (Poly 2 N)).map (rename (be N))=E p:=by
  apply Matrix.ext;intro i j
  by_cases H:p.1=i∧p.2=j<;>simp [E,Matrix.single,H]
 have H:rename (be N) ((E p:Mat N (Poly 2 N)).trace)=(E p:Mat N (Poly 4 N)).trace:=by rw [AddMonoidHom.map_trace,E0]
 unfold PE
 rw [Matrix.map_sub,E0]
 apply Matrix.ext
 intro i j
 by_cases I:i=j<;>simp [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,I,ic,H]
 all_goals first | exact map_sub (rename (be N)) | exact map_add (rename (be N)) | exact map_mul (rename (be N)) | exact map_zero (rename (be N))
def proj4(N:ℕ):Mat N (Poly 4 N)→ₗ[Poly 4 N]Mat N (Poly 4 N):=
 LinearMap.id-(ic 4 N) • ((Matrix.traceLinearMap (Fin N) (Poly 4 N) (Poly 4 N)).smulRight (1:Mat N (Poly 4 N)))
lemma proj4_read{N:ℕ}(A:Mat N (Poly 4 N)):
 proj4 N A=A-(ic 4 N*trace A) • 1:=by
 simp only [proj4,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,LinearMap.smulRight_apply,Matrix.traceLinearMap_apply,smul_smul,smul_eq_mul]
set_option backward.isDefEq.respectTransparency true in
lemma S_odd_span{N:ℕ}(a:Fin 2):
 S (N:=N) (fb a)=∑p:Ix N,(X (oe N (a,p)):Poly 4 N) • PE (ic 4 N) p:=by
 have A: S (N:=N) (fb a)=proj4 N (Z (fb a)):=by rw [S,proj4_read]
 rw [A,Z_span,map_sum]
 simp only [map_smul,proj4_read,PE]
 rfl
def vec4{N:ℕ}(n a b c:Fin 2):Vec N:=
 fun p=>if p.1=n then trace (PE (ic 2 N) p.2*S a*S b*S c) else 0
def vec22{N:ℕ}(n a b c:Fin 2):Vec N:=
 fun p=>if p.1=n then trace (PE (ic 2 N) p.2*S a)*trace (S b*S c) else 0
lemma book_vec4{N:ℕ}(n a b c:Fin 2):
 book (N:=N) (vec4 n a b c)=T4 N (fb n) (eb a) (eb b) (eb c):=by
 unfold book vec4
 rw [Fintype.sum_prod_type]
 simp only [Prod.fst,Prod.snd]
 have H(k:Fin 2)(p:Ix N):liftB (if k=n then trace (PE (ic 2 N) p*S a*S b*S c) else 0)=
   if k=n then trace (PE (ic 4 N) p*S (eb a)*S (eb b)*S (eb c)) else 0:=by
    by_cases T:k=n
    · simp only [T,ite_true,liftB]
      rw [AddMonoidHom.map_trace,Matrix.map_mul,Matrix.map_mul,Matrix.map_mul,map_PE,even_map_S,even_map_S,even_map_S]
      all_goals first | exact map_add (rename (be N)) | exact map_mul (rename (be N)) | exact map_zero (rename (be N))
    · simp [T,liftB]
 simp_rw [H,ite_mul]
 simp [Finset.sum_ite_irrel,Finset.sum_ite_eq,Finset.sum_ite_eq']
 unfold T4
 rw [S_odd_span]
 simp only [Finset.sum_mul,Matrix.trace_sum,smul_mul_assoc,Matrix.trace_smul,smul_eq_mul,mul_comm]
theorem book_vec22{N:ℕ}(n a b c:Fin 2):
 book (N:=N) (vec22 n a b c)=T22 N (fb n) (eb a) (eb b) (eb c):=by
 unfold book vec22
 rw [Fintype.sum_prod_type]
 simp only [Prod.fst,Prod.snd]
 have H(k:Fin 2)(p:Ix N):liftB (if k=n then trace (PE (ic 2 N) p*S a)*trace (S b*S c) else 0)=
   if k=n then trace (PE (ic 4 N) p*S (eb a))*trace (S (eb b)*S (eb c)) else 0:=by
    by_cases T:k=n
    · simp only [T,ite_true,liftB,map_mul]
      rw [AddMonoidHom.map_trace,AddMonoidHom.map_trace,Matrix.map_mul,Matrix.map_mul,map_PE,even_map_S,even_map_S,even_map_S]
      all_goals first | exact map_add (rename (be N)) | exact map_mul (rename (be N)) | exact map_zero (rename (be N))
    · simp [T,liftB]
 simp_rw [H,ite_mul]
 simp [Finset.sum_ite_irrel,Finset.sum_ite_eq,Finset.sum_ite_eq']
 unfold T22 T2
 rw [S_odd_span]
 simp only [Finset.sum_mul,Matrix.trace_sum,smul_mul_assoc,Matrix.trace_smul,smul_eq_mul]
 apply Finset.sum_congr rfl
 intro p _
 ring
#print axioms even_map_S
#print axioms book_vec4
#print axioms book_vec22
end AdS5CFT4.SUSY.SL21Finite
