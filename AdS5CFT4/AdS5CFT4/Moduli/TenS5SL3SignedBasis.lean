import AdS5CFT4.Moduli.TenS5SL3SectorSlots
noncomputable section
namespace AdS5CFT4.Moduli.ChiralSL3
open Finset Matrix ChiralTTGeometry ChiralE6
open scoped Matrix BigOperators
abbrev BMat:=Matrix BIdx BIdx ℝ
abbrev Mat3:=Matrix Tri Tri ℝ
def bs(n:BIdx):ℝ:=(basisSign n:ℝ)
def signedPull(A:M27):BMat:=fun i j=>bs i*A (oldLabel i) (oldLabel j)*bs j
def signedPush(A:BMat):M27:=fun i j=>bs (newLabel i)*A (newLabel i) (newLabel j)*bs (newLabel j)
lemma actual_bs_square(n:BIdx):(bs n)^2=1:=by unfold bs;exact_mod_cast cert_SL3_basisSign n
lemma actual_pull_push(A:BMat):signedPull (signedPush A)=A:=by
 ext i j;unfold signedPull signedPush;rw [cert_SL3_labels.1,cert_SL3_labels.1]
 calc _=(bs i)^2*(bs j)^2*A i j:=by ring
      _=_:=by rw [actual_bs_square,actual_bs_square,one_mul,one_mul]
lemma actual_push_pull(A:M27):signedPush (signedPull A)=A:=by
 ext i j;unfold signedPull signedPush;dsimp only;rw [cert_SL3_labels.2,cert_SL3_labels.2]
 calc _=(bs (newLabel i))^2*(bs (newLabel j))^2*A i j:=by ring
      _=_:=by rw [actual_bs_square,actual_bs_square,one_mul,one_mul]
lemma actual_signedPull_injective:Function.Injective signedPull:=by intro A B h;have E:=congrArg signedPush h;rw [actual_push_pull,actual_push_pull] at E;exact E
/-- Actual signed basis matrix product, exact cancellation sign²=1. -/
theorem actual_pull_mul(A B:M27):signedPull (A*B)=signedPull A*signedPull B:=by
 ext i j
 change bs i*(∑k:Idx,A (oldLabel i) k*B k (oldLabel j))*bs j=∑n:BIdx,(bs i*A (oldLabel i) (oldLabel n)*bs n)*(bs n*B (oldLabel n) (oldLabel j)*bs j)
 rw [mul_sum,sum_mul];symm
 calc _=∑n:BIdx,bs i*(A (oldLabel i) (oldLabel n)*B (oldLabel n) (oldLabel j))*bs j:=by
        apply sum_congr rfl;intro n _
        calc _=(bs n)^2*(bs i*(A (oldLabel i) (oldLabel n)*B (oldLabel n) (oldLabel j))*bs j):=by ring
             _=_:=by rw [actual_bs_square,one_mul]
      _=_:=Equiv.sum_comp sectorEquiv (fun k=>bs i*(A (oldLabel i) k*B k (oldLabel j))*bs j)
lemma actual_pull_transpose(A:M27):signedPull Aᵀ=(signedPull A)ᵀ:=by ext i j;change bs i*A (oldLabel j) (oldLabel i)*bs j=bs j*A (oldLabel j) (oldLabel i)*bs i;ring
lemma actual_pull_trace(A:M27):(signedPull A).trace=A.trace:=by
 change (∑n:BIdx,bs n*A (oldLabel n) (oldLabel n)*bs n)=∑i:Idx,A i i
 calc _=∑n:BIdx,A (oldLabel n) (oldLabel n):=by
        apply sum_congr rfl;intro n _
        calc _=(bs n)^2*A (oldLabel n) (oldLabel n):=by ring
             _=_:=by rw [actual_bs_square,one_mul]
      _=_:=Equiv.sum_comp sectorEquiv (fun i=>A i i)
lemma actual_pull_one:signedPull (1:M27)=1:=by
 ext i j;by_cases h:i=j
 · subst j;simp [signedPull,Matrix.one_apply];nlinarith [actual_bs_square i]
 · have H:oldLabel i≠oldLabel j:=sectorEquiv.injective.ne h
   simp [signedPull,Matrix.one_apply,h,H]
#print axioms actual_pull_mul
#print axioms actual_pull_trace
#print axioms actual_pull_one
end AdS5CFT4.Moduli.ChiralSL3
