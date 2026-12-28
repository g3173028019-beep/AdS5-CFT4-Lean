import AdS5CFT4.SUSY.DynamicNestedColor
import AdS5CFT4.SUSY.DerivativeFermionExterior
/-! Extend the measured finite-color nested adjoint to literally
odd, noncommutative exterior-valued matrices. The two Fin 2
labels here are physical spin polarizations, NOT derivative
levels; no derivative radial weights enter this construction. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.DynamicNested
open AdS5CFT4.Localization.MixedColor
set_option backward.isDefEq.respectTransparency false
abbrev Ferm(N:ℕ):=DerivativeFermion.Fock 2 N
abbrev OddMat(N:ℕ):=Matrix (Fin N) (Fin N) (Ferm N)
abbrev OddOp(N:ℕ):=Module.End ℂ (OddMat N)
def packet{N:ℕ}(A:M N)(x:Ferm N):OddMat N:=fun i j=>A i j • x
def packetL{N:ℕ}(x:Ferm N):M N→ₗ[ℂ]OddMat N where
 toFun A:=packet A x
 map_add' A B:=by ext i j;simp [packet,add_smul]
 map_smul' c A:=by ext i j;simp [packet,smul_smul,smul_eq_mul]
def oddAd{N:ℕ}(A:M N):OddOp N where
 toFun Y:=fun i j=>(∑k:Fin N,A i k • Y k j)-(∑k:Fin N,A k j • Y i k)
 map_add' U V:=by
  ext i j
  simp only [Matrix.add_apply,smul_add,Finset.sum_add_distrib]
  abel
 map_smul' c U:=by
  ext i j
  simp [Matrix.smul_apply,smul_smul,mul_comm,Finset.smul_sum,smul_sub]
theorem oddAd_actual{N:ℕ}(A:M N)(Y:OddMat N):
 oddAd A Y=A.map (algebraMap ℂ (Ferm N))*Y-Y*A.map (algebraMap ℂ (Ferm N)):=by
 ext i j
 change (∑k:Fin N,A i k • Y k j)-(∑k:Fin N,A k j • Y i k)=_
 simp only [Matrix.sub_apply,Matrix.mul_apply,Matrix.map_apply,Algebra.smul_def]
 have E(k:Fin N):algebraMap ℂ (Ferm N) (A k j)*Y i k=
    Y i k*algebraMap ℂ (Ferm N) (A k j):=Algebra.commutes _ _
 simp_rw [E]
lemma oddAd_packet{N:ℕ}(A B:M N)(x:Ferm N):
 oddAd A (packet B x)=packet (br A B) x:=by
 ext i j
 change (∑k:Fin N,A i k • (B k j • x))-(∑k:Fin N,A k j • (B i k • x))=_
 simp only [br,packet,Matrix.sub_apply,Matrix.mul_apply,smul_smul,mul_comm (A _ _) (B _ _),
   Finset.sum_smul,sub_smul]
lemma packet_span{N:ℕ}(Y:OddMat N):Y=∑p:UnitIndex N,packet (unit p) (Y p.1 p.2):=by
 ext i j
 simp only [Matrix.sum_apply,packet,unit,E,Fintype.sum_prod_type]
 simp [Matrix.single,ite_smul,ite_and,Finset.sum_ite_eq,Finset.sum_ite_eq']
def K2odd{N:ℕ}(p:UnitIndex N):OddOp N:=
 ∑q:UnitIndex N,∑r:UnitIndex N,coeff p q r • (oddAd (unit (dual q))*oddAd (unit (dual r)))
def Kodd(N:ℕ):OddOp N:=∑p:UnitIndex N,oddAd (unit (dual p))*K2odd p
lemma K2_packet{N:ℕ}(p:UnitIndex N)(A:M N)(x:Ferm N):
 K2odd p (packet A x)=packet (K2 p A) x:=by
 simp only [K2odd,LinearMap.sum_apply,LinearMap.smul_apply,Module.End.mul_apply,oddAd_packet]
 change (∑q:UnitIndex N,∑r:UnitIndex N,coeff p q r • packetL x (br (unit (dual q)) (br (unit (dual r)) A)))=
  packetL x (K2 p A)
 rw [K2]
 simp only [map_sum,map_smul]
lemma Kodd_packet{N:ℕ}(A:M N)(x:Ferm N):Kodd N (packet A x)=packet (K A) x:=by
 simp only [Kodd,LinearMap.sum_apply,Module.End.mul_apply,K2_packet,oddAd_packet]
 change (∑p:UnitIndex N,packetL x (br (unit (dual p)) (K2 p A)))=packetL x (K A)
 rw [K,map_sum]
lemma trace_unit_read{N:ℕ}(p:UnitIndex N):trace (unit p)=if p.1=p.2 then 1 else 0:=by
 simpa [Matrix.one_apply,eq_comm] using (trace_unit (1:M N) p)
lemma packet_trace_split{N:ℕ}(Y:OddMat N):
 (∑p:UnitIndex N,packet ((trace (unit p)) • (1:M N)) (Y p.1 p.2))=
  Matrix.diagonal (fun _ :Fin N=>trace Y):=by
 ext i j
 simp only [Matrix.sum_apply,packet,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,trace_unit_read,Fintype.sum_prod_type]
 by_cases E:i=j
 · subst j
   simp [Matrix.diagonal_apply,Matrix.trace,Matrix.diag,ite_smul,Finset.sum_ite_eq,Finset.sum_ite_eq']
 · simp [Matrix.diagonal_apply,E]
theorem actual_nested_odd{N:ℕ}(Y:OddMat N):Kodd N Y=
 -(2*(N:ℂ)^2) • Y+(2*(N:ℂ)) • Matrix.diagonal (fun _ :Fin N=>trace Y):=by
 conv_lhs=>rw [packet_span Y]
 simp only [map_sum,Kodd_packet,actual_nested_color]
 have E(p:UnitIndex N):packet (-(2*(N:ℂ)^2) • unit p+(2*(N:ℂ)*trace (unit p)) • (1:M N)) (Y p.1 p.2)=
  -(2*(N:ℂ)^2) • packet (unit p) (Y p.1 p.2)+(2*(N:ℂ)) • packet ((trace (unit p)) • (1:M N)) (Y p.1 p.2):=by
  change packetL (Y p.1 p.2) _=_
  rw [map_add,map_smul,map_smul]
  change _= _ +(2*(N:ℂ)) • packetL (Y p.1 p.2) ((trace (unit p)) • (1:M N))
  rw [map_smul,smul_smul]
  rfl
 simp_rw [E]
 rw [Finset.sum_add_distrib,←Finset.smul_sum,←Finset.smul_sum,←packet_span Y,packet_trace_split]
#print axioms oddAd_actual
#print axioms actual_nested_odd
end AdS5CFT4.SUSY.DynamicNested
