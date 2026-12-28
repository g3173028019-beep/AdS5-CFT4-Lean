import AdS5CFT4.SUSY.GaugeScalarMixedFock
import AdS5CFT4.SUSY.GaugeScalarMixedColor
/-! Literal finite-rank projected traces. Matrix-valued
fields are sums of actual projected matrix units times
creation coordinates. The trace of their actual product
yields the color metric times the ordered field monomials.
Odd cyclic exchange carries the genuine CAR minus sign. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.GaugeScalarMixed
open SL2Finite (Poly Coord Ix Mat PE E d)
open SL21Finite (Ext χ)
set_option backward.isDefEq.respectTransparency false
def rawPair{N:ℕ}(s t:Bool)(p q:Ix N):Ext N:=
 if s then
   if t then evPair (0,p) (1,q) else -(odPair (1,p) (0,q))
 else if t then odPair (0,p) (1,q) else evPair (1,p) (0,q)
def tracePair(N:ℕ)(s t:Bool):Ext N:=∑p:Ix N,∑q:Ix N,metric p q • rawPair s t p q
def gaugeScalar(N:ℕ):Ext N:=tracePair N true true
def fermPair(N:ℕ):Ext N:=tracePair N false true
lemma ev_swap{N:ℕ}(p q:Coord 2 N):evPair p q=evPair q p:=by
 unfold evPair evLetter
 rw [←map_mul,mul_comm, map_mul]
lemma od_swap{N:ℕ}(p q:Coord 2 N):odPair p q= -odPair q p:=by
 unfold odPair χ
 exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
lemma raw_even_swap{N:ℕ}(p q:Ix N):rawPair false false p q=rawPair true true q p:=by
 unfold rawPair;simp only [Bool.false_eq_true,ite_true,ite_false];exact ev_swap _ _
lemma raw_odd_swap{N:ℕ}(p q:Ix N):rawPair true false p q=rawPair false true q p:=by
 unfold rawPair
 simp only [Bool.false_eq_true,ite_true,ite_false]
 rw [od_swap (1,p) (0,q),neg_neg]
lemma trace_even_swap(N:ℕ):tracePair N false false=gaugeScalar N:=by
 unfold tracePair gaugeScalar tracePair
 rw [Finset.sum_comm]
 simp only [raw_even_swap,metric_sym]
lemma trace_odd_swap(N:ℕ):tracePair N true false=fermPair N:=by
 unfold tracePair fermPair tracePair
 rw [Finset.sum_comm]
 simp only [raw_odd_swap,metric_sym]
def packetM{N:ℕ}(A:Mat N ℂ)(x:Ext N):Mat N (Ext N):=fun i j=>A i j • x
lemma packet_mul{N:ℕ}(A B:Mat N ℂ)(x y:Ext N):packetM A x*packetM B y=packetM (A*B) (x*y):=by
 apply Matrix.ext;intro i j
 simp only [packetM,Matrix.mul_apply,smul_mul_assoc,mul_smul_comm,smul_smul,Finset.sum_smul]
 simp only [mul_comm (B _ _) (A _ _)]
lemma trace_packet{N:ℕ}(A:Mat N ℂ)(x:Ext N):trace (packetM A x)=trace A • x:=by
 simp only [packetM,Matrix.trace,Matrix.diag,Finset.sum_smul]
def projected{N:ℕ}(L:Ix N→Ext N):Mat N (Ext N):=
 ∑p:Ix N,packetM (PE (1/(N:ℂ)) p) (L p)
theorem projected_trace{N:ℕ}(L M:Ix N→Ext N):
 trace (projected L*projected M)=∑p:Ix N,∑q:Ix N,metric p q • (L p*M q):=by
 unfold projected metric
 simp only [Finset.sum_mul,Finset.mul_sum,Matrix.trace_sum,packet_mul,trace_packet]
 rw [Finset.sum_comm]
theorem true_gauge_trace(N:ℕ):
 gaugeScalar N=trace (projected (fun p=>evLetter (0,p))*projected (fun p=>evLetter (1,p))):=by
 rw [projected_trace]
 rfl
theorem true_fermion_trace(N:ℕ):
 fermPair N=trace (projected (fun p=>χ (0,p))*projected (fun p=>χ (1,p))):=by
 rw [projected_trace]
 rfl
#print axioms projected_trace
#print axioms true_gauge_trace
#print axioms true_fermion_trace
end AdS5CFT4.SUSY.GaugeScalarMixed
