import AdS5CFT4.Protected.QuarticOffDiagonalDictionary

/-! Original finite-color alternating quartic differential operator
on literal trace words. Its single-trace action splits into two
nonzero powers (no empty strand); its product cross-term joins two
trace factors. This is a direct coordinate derivative and color
contraction, not a prescribed Schur eigenvalue. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open Matrix MvPolynomial Finset
open AdS5CFT4.Protected.TraceSplit (mat tr dx dx_pow derivative_trace)
open AdS5CFT4.Protected.GiantHHL.Color (alternating)
open scoped Classical
variable {N:ℕ}

lemma alt_power_derivative(i j a b:Fin N)(k:ℕ):
 pderiv (i,j) ((mat N^(k+1)) a b)=
 ∑r∈range (k+1),(mat N^r) a i*(mat N^(k-r)) j b:=by
 change dx i j (mat N^(k+1)) a b=_
 rw [dx_pow,Matrix.sum_apply]
 simp only [Nat.add_one_sub_one,AdS5CFT4.Perturbative.sandwich_entry]

lemma single_loop_read(k:ℕ):
 (∑a:Fin N,∑b:Fin N,X (a,b)*(mat N^k) b a)=tr N (k+1):=by
 rw [tr,pow_succ']
 simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,mat]

lemma double_loop_read(k l:ℕ):
 (∑a:Fin N,∑b:Fin N,∑c:Fin N,∑d:Fin N,(X (a,b)*(mat N^k) b a)*(X (c,d)*(mat N^l) d c))=
 tr N (k+1)*tr N (l+1):=by
 simp_rw [←mul_sum,single_loop_read,←sum_mul]
 rw [single_loop_read]

theorem alternating_single_trace(k:ℕ):alternating (tr N (k+2))=
 (k+2) • ∑r∈range (k+1),tr N (k-r+1)*tr N (r+1):=by
 unfold alternating
 have D(a b c d:Fin N):pderiv (c,b) (pderiv (a,d) (tr N (k+2)))=
  (k+2) • ∑r∈range (k+1),(mat N^r) d c*(mat N^(k-r)) b a:=by
  rw [show k+2=(k+1)+1 by omega,derivative_trace,map_nsmul,alt_power_derivative]
 have E(a b c d:Fin N):X (a,b)*(X (c,d)*pderiv (c,b) (pderiv (a,d) (tr N (k+2))))=
   (k+2) • ∑r∈range (k+1),(X (a,b)*(mat N^(k-r)) b a)*(X (c,d)*(mat N^r) d c):=by
  simp only [D,mul_smul_comm,mul_sum]
  apply congrArg ((k+2) • ·)
  apply sum_congr rfl;intro r hr;ring
 simp only [E,←Finset.smul_sum]
 apply congrArg ((k+2) • ·)
 simp_rw [Finset.sum_comm (s:=univ) (t:=range (k+1))]
 exact sum_congr rfl (fun r hr=>double_loop_read (k-r) r)

theorem alternating_trace1:alternating (tr N 1)=0:=by
 simp [alternating,deriv_trace_one_entry,derivative_deltaPoly]

def altCross(F G:P N):P N:=∑a:Fin N,∑b:Fin N,∑c:Fin N,∑d:Fin N,
 X (a,b)*X (c,d)*pderiv (a,d) F*pderiv (c,b) G


#print axioms alternating_single_trace
#print axioms alternating_trace1
end AdS5CFT4.Protected.OneBridge
