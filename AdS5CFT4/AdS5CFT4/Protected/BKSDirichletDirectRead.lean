import AdS5CFT4.Protected.BKSDirichletGaussCancel
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (d3)
open AdS5CFT4.Protected.MultiFlavorJM (scalarPairLow)
open scoped Classical BigOperators
variable {K N:ℕ}
def directMatrix(a b c:Fin K)(F:Poly K N):Mat N (Poly K N):=∑r:Ix N,br (dm c r (bksLowRead a b F)) (E (d r))
def directLinear{R:Type*}[CommRing R](D T:Mat N R):Mat N R→ₗ[R]R where
 toFun M:=trace (D*br M T)
 map_add' A B:=by
   have L:br (A+B) T=br A T+br B T:=by unfold br;noncomm_ring
   rw [L,mul_add,Matrix.trace_add]
 map_smul' c A:=by
   have L:br (c•A) T=c•br A T:=by unfold br;rw [smul_mul_assoc,mul_smul_comm,smul_sub]
   rw [L,mul_smul_comm,Matrix.trace_smul];rfl
theorem actual_directMatrix_read(a b c:Fin K)(F:Poly K N):
 bksDirect a b c F=trace (br (br (S a) (S b)) (S c)*directMatrix a b c F):=by
 let w(p q r:Ix N):Poly K N:=bksDirectColor (br (S a) (S b)) (S c) p q r*d3 a b c p q r F
 change (∑p:Ix N,∑q:Ix N,∑r:Ix N,w p q r)=_
 conv_lhs=>enter [2,p];rw [sum_comm]
 rw [sum_comm]
 unfold directMatrix
 rw [Matrix.mul_sum,Matrix.trace_sum]
 apply sum_congr rfl;intro r _
 change (∑p:Ix N,∑q:Ix N,w p q r)=directLinear (br (br (S a) (S b)) (S c)) (E (d r)) (dm c r (bksLowRead a b F))
 rw [actual_bks_low_derivative,map_sum]
 simp_rw [map_sum,map_smul]
 apply sum_congr rfl;intro p _;apply sum_congr rfl;intro q _
 unfold w bksDirectColor
 change _=d3 a b c p q r F•trace (br (br (S a) (S b)) (S c)*br (br (E (d p)) (E (d q))) (E (d r)))
 rw [smul_eq_mul,mul_comm]
lemma bks_mark_entry(r:Ix N)(i j:Fin N):(E (d r):Mat N (Poly K N)) i j=if r=(j,i) then 1 else 0:=by
 rcases r with ⟨u,v⟩
 simp [E,d,Matrix.single,Prod.mk.injEq,and_comm]
lemma actual_unit_mark_deriv(a:Fin K)(i j:Fin N)(F:Poly K N):
 (∑r:Ix N,(E (d r):Mat N (Poly K N)) i j*pderiv (a,r) F)=pderiv (a,(j,i)) F:=by
 simp_rw [bks_mark_entry,ite_mul,one_mul,zero_mul];simp
lemma actual_directMatrix_entry(a b c:Fin K)(F:Poly K N)(i j:Fin N):
 directMatrix a b c F i j=∑k:Fin N,(pderiv (c,(j,k)) (bksLowRead a b F i k)-pderiv (c,(k,i)) (bksLowRead a b F k j)):=by
 let M:Mat N (Poly K N):=bksLowRead a b F
 have markEq(r:Ix N):br (dm c r M) (E (d r)) i j=
 ∑k:Fin N,(pderiv (c,r) (M i k)*(E (d r):Mat N (Poly K N)) k j-(E (d r):Mat N (Poly K N)) i k*pderiv (c,r) (M k j)):=by
   rw [br,Matrix.sub_apply,Matrix.mul_apply,Matrix.mul_apply,←sum_sub_distrib];rfl
 change (∑r:Ix N,br (dm c r M) (E (d r))) i j=_
 simp only [Matrix.sum_apply]
 simp_rw [markEq]
 rw [sum_comm]
 apply sum_congr rfl;intro k _
 rw [sum_sub_distrib]
 have T:(∑r:Ix N,pderiv (c,r) (M i k)*(E (d r):Mat N (Poly K N)) k j)=pderiv (c,(j,k)) (M i k):=by
   calc
    _=∑r:Ix N,(E (d r):Mat N (Poly K N)) k j*pderiv (c,r) (M i k):=by apply sum_congr rfl;intro r _;ring
    _=_:=actual_unit_mark_deriv c k j (M i k)
 rw [T,actual_unit_mark_deriv]
def cubicLowRead(c:Fin 2)(i j:Fin N)(F:Poly 2 N):Poly 2 N:=∑k:Fin N,(pderiv (c,(k,j)) (scalarPairLow 0 1 (i,k) F)-pderiv (c,(i,k)) (scalarPairLow 0 1 (k,j) F))
theorem actual_directMatrix_low(c:Fin 2)(F:Poly 2 N)(i j:Fin N):directMatrix 0 1 c F i j=cubicLowRead c j i F:=by
 rw [actual_directMatrix_entry]
 unfold cubicLowRead
 apply sum_congr rfl;intro k _
 rw [bks_low_entry,bks_low_entry,map_neg,map_neg];ring
#print axioms actual_directMatrix_read
#print axioms actual_directMatrix_low
end AdS5CFT4.Protected.TwoLoopBPS
