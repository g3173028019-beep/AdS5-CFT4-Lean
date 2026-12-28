import AdS5CFT4.Protected.FermionAdjointTrace
/-! Actual matrix-entry CAR for the compact selected single
gaugino letter Ψ of the SU(1|1) sector. The Lie-algebra gauge
current is c†c with left minus right fundamental action. This
reuses the exact exterior field, not distinguishable fermion
slots. The second-order product is split into its *literal*
normal-ordered quartic term and its CAR contraction. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.FermionD2
open Protected.FermionTrace Protected.Gaugino
abbrev Op(N:ℕ):=Module.End ℂ (Fock N)
def C {N:ℕ}(p:Color N):Op N:=LinearMap.mulLeft ℂ (gen p)
def A {N:ℕ}(p:Color N):Op N:=remove (colorMode p)
def δ {N:ℕ}(p q:Color N):ℂ:=if p=q then 1 else 0
theorem actual_car {N:ℕ}(p q:Color N):
 A p*C q+C q*A p=δ p q • (1:Op N):=by
 ext v
 simp only [LinearMap.add_apply,Module.End.mul_apply,LinearMap.smul_apply,Module.End.one_apply,C,A]
 change remove (colorMode p) (gen q*v)+gen q*remove (colorMode p) v=_
 unfold remove gen
 rw [CliffordAlgebra.contractLeft_ι_mul]
 simp only [LinearMap.proj_apply,AdS5CFT4.Protected.Gaugino.basis,add_sub_cancel_right]
 -- contraction of the first literal colour basis vector
 simp [kr,δ,mode_eq,eq_comm]
lemma car_move {N:ℕ}(p q:Color N):A p*C q=δ p q • (1:Op N)-C q*A p:=
 eq_sub_of_add_eq (actual_car p q)
def E {N:ℕ}(p q:Color N):Op N:=C p*A q
def ordered {N:ℕ}(p q r t:Color N):Op N:= -(C p*C r*A q*A t)
theorem exact_normal_order {N:ℕ}(p q r t:Color N):
 E p q*E r t=ordered p q r t+δ q r • E p t:=by
 unfold E ordered
 calc
  _=C p*(A q*C r)*A t:=by simp only [mul_assoc]
  _=_:=by
   rw [car_move]
   simp only [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one]
   simp only [mul_assoc]
   abel
/-- Number operator for the original single marked letter only. -/
def count(N:ℕ):Op N:=∑i:Fin N,∑j:Fin N,E (i,j) (i,j)
def centerCreate(N:ℕ):Op N:=∑i:Fin N,C (i,i)
def centerRemove(N:ℕ):Op N:=∑i:Fin N,A (i,i)
def gauge {N:ℕ}(i j:Fin N):Op N:=∑k:Fin N,(E (i,k) (j,k)-E (k,j) (k,i))
theorem bilinear_action {N:ℕ}(p q r:Color N):
 E p q*C r-C r*E p q=δ q r • C p:=by
 have h:C p*C r= -(C r*C p):=by
  ext v
  simp only [C,Module.End.mul_apply,LinearMap.mulLeft_apply,LinearMap.neg_apply,←mul_assoc]
  rw [actual_anticommutation,neg_mul]
 unfold E
 rw [mul_assoc,car_move,mul_sub,mul_smul_comm,mul_one,←mul_assoc,h]
 ext v
 simp only [LinearMap.sub_apply,LinearMap.neg_apply,Module.End.mul_apply]
 abel
#print axioms actual_car
#print axioms exact_normal_order
#print axioms bilinear_action
end AdS5CFT4.SUSY.FermionD2
