import AdS5CFT4.SUSY.SL2FiniteCenter
/-! Literal SU(N) traces in the divided-derivative Bargmann
space: no equality of abstract trace labels at small rank.
Their color-coordinate derivatives have the actual PE packet
above, and output commutators do not see the center. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.SL2Finite
set_option backward.isDefEq.respectTransparency false
def ic(K N:ℕ):Poly K N:=C (1/(N:ℂ))
def S{K N:ℕ}(a:Fin K):Mat N (Poly K N):=
 Z a-(ic K N*trace (Z a)) • (1:Mat N (Poly K N))
def δ{K:ℕ}(a b:Fin K):ℂ:=if a=b then 1 else 0
lemma dm_sub{K N:ℕ}(a:Fin K)(p:Ix N)(A B:Mat N (Poly K N)):
 dm a p (A-B)=dm a p A-dm a p B:=by ext i j;simp [dm,map_sub]
lemma dm_smulC{K N:ℕ}(a:Fin K)(p:Ix N)(c:ℂ)(A:Mat N (Poly K N)):
 dm a p (c • A)=c • dm a p A:=by ext i j;simp [dm,map_smul]
lemma dm_scalar{K N:ℕ}(a:Fin K)(p:Ix N)(P:Poly K N):
 dm a p (P • (1:Mat N (Poly K N)))=(pderiv (a,p) P) • 1:=by
 ext i j
 by_cases E:i=j <;>simp [dm,Matrix.one_apply,smul_eq_mul,E,pderiv_mul]
lemma dm_S{K N:ℕ}(a b:Fin K)(p:Ix N):
 dm a p (S (N:=N) b)=δ a b • PE (ic K N) p:=by
 unfold S
 rw [dm_sub,dm_scalar,ic,pderiv_C_mul,dm_trace,dm_Z]
 by_cases T:a=b <;>simp [δ,T,PE,ic]
lemma dm_PE{K N:ℕ}(a:Fin K)(p q:Ix N):
 dm a p (PE (ic K N) q:Mat N (Poly K N))=0:=by
 unfold PE
 rw [dm_sub,dm_E,dm_scalar,ic,pderiv_C_mul,dm_trace,dm_E]
 simp
lemma S_trace{K N:ℕ}(hN:0<N)(a:Fin K):trace (S (N:=N) a)=0:=by
 unfold S
 rw [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one]
 have H:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 have C:ic K N*(N:Poly K N)=1:=by
  unfold ic
  rw [←map_natCast (C:ℂ→+*Poly K N),←map_mul]
  field_simp [H];simp
 simp only [smul_eq_mul,nsmul_eq_mul]
 simp only [Fintype.card_fin]
 rw [mul_assoc,mul_comm (trace (Z (N:=N) a)),←mul_assoc,C,one_mul,sub_self]
lemma br_S_E{K N:ℕ}(a:Fin K)(p:Ix N):
 br (S (N:=N) a) (E p)=br (Z a) (E p):=by
 unfold S br
 rw [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,Matrix.one_mul,Matrix.mul_one]
 abel
lemma coeff_S{K N:ℕ}(a b:Fin K)(p q:Ix N):
 coefficient (N:=N) a b p q=trace (br (S a) (E (d p))*br (S b) (E (d q))):=by
 simp only [coefficient,br_S_E]
def splitRead{K N:ℕ}(a b:Fin K)(X Y:Mat N (Poly K N)):Poly K N:=
 trace (S a*X)*trace (S b*Y)+trace (S b*X)*trace (S a*Y)-
 trace (S b*S a*X)*trace Y-trace X*trace (Y*S a*S b)
def joinRead{K N:ℕ}(a b:Fin K)(X Y:Mat N (Poly K N)):Poly K N:=
 trace (br (S a) X*br (S b) Y)
theorem actual_split_read{K N:ℕ}(a b:Fin K)(X Y:Mat N (Poly K N)):
 (∑p:Ix N,∑q:Ix N,coefficient a b p q*trace (PE (ic K N) p*X*PE (ic K N) q*Y))=splitRead a b X Y:=by
 simp_rw [coeff_S]
 exact split_projected _ _ _ _ _
theorem actual_join_read{K N:ℕ}(a b:Fin K)(X Y:Mat N (Poly K N)):
 (∑p:Ix N,∑q:Ix N,coefficient a b p q*trace (PE (ic K N) p*X)*trace (PE (ic K N) q*Y))=joinRead a b X Y:=by
 simp_rw [coeff_S]
 exact join_projected _ _ _ _ _
lemma split_flip{K N:ℕ}(a b:Fin K)(X Y:Mat N (Poly K N)):
 splitRead a b X Y=splitRead b a Y X:=by
 unfold splitRead
 rw [mul_assoc Y (S a) (S b),mul_assoc X (S b) (S a),Matrix.trace_mul_comm Y (S a*S b),Matrix.trace_mul_comm X (S b*S a)]
 ring
#print axioms dm_S
#print axioms S_trace
#print axioms actual_split_read
#print axioms actual_join_read
end AdS5CFT4.SUSY.SL2Finite
