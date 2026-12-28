import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Module
/-! Beisert thesis hep-th/0407277v4 §3.2.4 Eq(3.39), selected
all-fermion collinear derivative subsector. In divided-jet
convention Ψ_n, Q₋ Ψ_n = 1/2 Σ_{a+b=n−1} Ψ_a Ψ_b.
Fix any finite color N and derivative cutoff K (0≤n<K).
Actual exterior color coordinates keep Pauli signs; splitting
never increases the individual derivative level. The full
one-loop QFT identification is physical input. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.DerivativeFermion
abbrev Mode(K N:ℕ):=Fin K×Fin N×Fin N
abbrev Vec(K N:ℕ):=Mode K N→ℂ
abbrev Fock(K N:ℕ):=ExteriorAlgebra ℂ (Vec K N)
abbrev Mat(K N:ℕ):=Matrix (Fin N) (Fin N) (Fock K N)
abbrev Op(K N:ℕ):=Module.End ℂ (Fock K N)
def basis {K N:ℕ}(p:Mode K N):Vec K N:=Pi.single p 1
def χ {K N:ℕ}(p:Mode K N):Fock K N:=ExteriorAlgebra.ι ℂ (basis p)
def A {K N:ℕ}(p:Mode K N):Op K N:=
 CliffordAlgebra.contractLeft (LinearMap.proj (R:=ℂ) (φ:=fun _ :Mode K N=>ℂ) p)
def δ {K N:ℕ}(p q:Mode K N):ℂ:=if p=q then 1 else 0
lemma car_mul {K N:ℕ}(p q:Mode K N)(w:Fock K N):
 A p (χ q*w)=δ p q • w-χ q*A p w:=by
 unfold A χ
 rw [CliffordAlgebra.contractLeft_ι_mul]
 simp [basis,δ,Pi.single_apply,eq_comm]
lemma A_vac {K N:ℕ}(p:Mode K N):A p 1=0:=by unfold A;simp only [CliffordAlgebra.contractLeft_one]
lemma A_letter {K N:ℕ}(p q:Mode K N):A p (χ q)=δ p q • (1:Fock K N):=by
 simpa [A_vac] using car_mul p q (1:Fock K N)
lemma letter_swap {K N:ℕ}(p q:Mode K N):χ p*χ q= -(χ q*χ p):=
 eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
lemma even_commute {K N:ℕ}(p q r:Mode K N):χ p*(χ q*χ r)=(χ q*χ r)*χ p:=by
 rw [←mul_assoc,letter_swap p q,neg_mul,mul_assoc,letter_swap p r,mul_neg,neg_neg,←mul_assoc]

def ψ(K N n:ℕ):Mat K N:=
 fun i j=>if h:n<K then χ (⟨n,h⟩,i,j) else 0
lemma ψ_read{K N n:ℕ}(h:n<K)(i j:Fin N):
 ψ K N n i j=χ (⟨n,h⟩,i,j):=by
 simp [ψ,h]
def Φ(K N:ℕ):ℕ→Mat K N
 | 0=>0
 | n+1=>ψ K N n
def conv {R:Type*}[Semiring R](f g:ℕ→R)(n:ℕ):R:=
 ∑p∈Finset.antidiagonal n,f p.1*g p.2
theorem conv_assoc {R:Type*}[Semiring R](f g h:ℕ→R)(n:ℕ):
 conv (conv f g) h n=conv f (conv g h) n:=by
 have E(F G:ℕ→R)(m:ℕ):
  PowerSeries.coeff m (PowerSeries.mk F*PowerSeries.mk G)=conv F G m:=by
  simp [PowerSeries.coeff_mul,conv,PowerSeries.coeff_mk]
 calc
  _=PowerSeries.coeff n ((PowerSeries.mk f*PowerSeries.mk g)*PowerSeries.mk h):=by
    rw [PowerSeries.coeff_mul,conv]
    simp [E,PowerSeries.coeff_mk]
  _=PowerSeries.coeff n (PowerSeries.mk f*(PowerSeries.mk g*PowerSeries.mk h)):=by rw [mul_assoc]
  _=_:=by rw [PowerSeries.coeff_mul,conv];simp [E,PowerSeries.coeff_mk]

def dΦ(K N n:ℕ):Mat K N:=(1/2:ℂ) • conv (Φ K N) (Φ K N) n
def dgen {K N:ℕ}(p:Mode K N):Fock K N:=dΦ K N (p.1.val+1) p.2.1 p.2.2
def Q(K N:ℕ):Op K N:=
 ∑p:Mode K N,(LinearMap.mulLeft ℂ (dgen p)).comp (A p)
lemma Q_apply {K N:ℕ}(w:Fock K N):Q K N w=∑p:Mode K N,dgen p*A p w:=by
 simp [Q,LinearMap.sum_apply]
lemma Q_vac(K N:ℕ):Q K N (1:Fock K N)=0:=by simp [Q_apply,A_vac]
theorem actual_Q_letter {K N:ℕ}(p:Mode K N):Q K N (χ p)=dgen p:=by
 rw [Q_apply]
 simp [A_letter,δ,ite_smul,Finset.sum_ite_eq,Finset.sum_ite_eq']
lemma entry_even {K N:ℕ}(a b:ℕ)(i j l:Fin N)(p:Mode K N):
 Φ K N a i j*(Φ K N b j l)*χ p=χ p*(Φ K N a i j*Φ K N b j l):=by
 cases a with
 | zero=>simp [Φ]
 | succ a=>
   cases b with
   | zero=>simp [Φ]
   | succ b=>
     by_cases h:a<K <;>by_cases k:b<K <;>simp [Φ,ψ,h,k] <;>rw [even_commute]
lemma dgen_even {K N:ℕ}(p q:Mode K N):dgen p*χ q=χ q*dgen p:=by
 unfold dgen dΦ conv
 simp only [Matrix.smul_apply,Matrix.sum_apply,Matrix.mul_apply,smul_mul_assoc,mul_smul_comm,Finset.sum_mul,Finset.mul_sum]
 simp_rw [entry_even]
theorem actual_Q_left {K N:ℕ}(p:Mode K N)(w:Fock K N):
 Q K N (χ p*w)=dgen p*w-χ p*Q K N w:=by
 rw [Q_apply,Q_apply]
 simp only [car_mul,mul_sub,Finset.sum_sub_distrib,mul_smul_comm]
 have H:(∑q:Mode K N,δ q p • (dgen q*w))=dgen p*w:=by
  simp [δ,ite_smul,Finset.sum_ite_eq,Finset.sum_ite_eq']
 rw [H]
 simp_rw [←mul_assoc,dgen_even,mul_assoc,←Finset.mul_sum]
lemma dΦ_zero(K N:ℕ):dΦ K N 0=0:=by simp [dΦ,conv,Φ]
theorem actual_Q_Φ {K N m:ℕ}(h:m≤K)(i j:Fin N):
 Q K N (Φ K N m i j)=dΦ K N m i j:=by
 cases m with
 | zero=>simp [Φ,dΦ_zero]
 | succ n=>
   have H:n<K:=by omega
   rw [show Φ K N (n+1)=ψ K N n from rfl,ψ_read H]
   exact actual_Q_letter (⟨n,H⟩,i,j)
theorem actual_split_sum {K N:ℕ}(p:Mode K N):
 Q K N (χ p)= (1/2:ℂ) • ∑q∈Finset.antidiagonal (p.1.val+1),
    (Φ K N q.1*Φ K N q.2) p.2.1 p.2.2:=by
 rw [actual_Q_letter,dgen,dΦ,Matrix.smul_apply,conv,Matrix.sum_apply]
#print axioms conv_assoc
#print axioms actual_Q_letter
#print axioms actual_Q_left
#print axioms actual_Q_Φ
#print axioms actual_split_sum
end AdS5CFT4.SUSY.DerivativeFermion
