import AdS5CFT4.Perturbative.NearBMNFiniteBoxVertex
import AdS5CFT4.Perturbative.PPWaveFock

/-! Actual normal-ordered two-mode four-source polynomial
readout. On the measured Bargmann ket a₊† a₋†|0⟩, a homogeneous
quartic monomial contributes only if every one of its four
annihilation/creation labels occurs once. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NearBMN.FiniteBox
open Complex MvPolynomial Finsupp PPWave Function
open AdS5CFT4.Protected.Gaussian
open AdS5CFT4.Perturbative.BargmannTransport

def pairExp:Bool→₀ℕ:=single false 1+single true 1

theorem pair_monomial:pairVector=monomial pairExp 1:=by
  unfold pairVector pairExp
  rw [X, X,monomial_mul_monomial,one_mul]

theorem pairRead(p:Fock):inner pairVector p=p.coeff pairExp:=by
  rw [pair_monomial,inner_coeff]
  have M:AdS5CFT4.Protected.Gaussian.multiplicity pairExp=1:=by
    unfold AdS5CFT4.Protected.Gaussian.multiplicity
    simp [pairExp,Fintype.prod_bool]
  simp [M]

theorem pair_annih_true:annihilation true pairVector=X false:=by
  simp [annihilation,pairVector,pderiv_mul]
theorem pair_annih_false:annihilation false pairVector=X true:=by
  simp [annihilation,pairVector,pderiv_mul]

theorem annih_twice(k:Bool):(annihilation k)^[2] pairVector=0:=by
  cases k
  · rw [show (2:ℕ)=1+1 by decide,iterate_add_apply,iterate_one,pair_annih_false]
    simp [annihilation]
  · rw [show (2:ℕ)=1+1 by decide,iterate_add_apply,iterate_one,pair_annih_true]
    simp [annihilation]

theorem annih_zero_iter(k:Bool)(n:ℕ):(annihilation k)^[n] (0:Fock)=0:=
  iterate_fixed (by simp [annihilation]) n

theorem annih_pair_high(k:Bool)(n:ℕ)(h:2≤n):(annihilation k)^[n] pairVector=0:=by
  rw [show n=(n-2)+2 by omega,iterate_add_apply,annih_twice,annih_zero_iter]

theorem annih_low(a b:ℕ)(ha:a≤1)(hb:b≤1):
    (annihilation false)^[a] ((annihilation true)^[b] pairVector)=
      X false^(1-a)*X true^(1-b):=by
  have A:a=0∨a=1:=by omega
  have B:b=0∨b=1:=by omega
  rcases A with rfl|rfl <;>rcases B with rfl|rfl <;>
    simp [pairVector,annihilation,pderiv_mul]

theorem annih_double_high(a b:ℕ)(h:2≤a∨2≤b):
    (annihilation false)^[a] ((annihilation true)^[b] pairVector)=0:=by
  rcases h with A|B
  · by_cases H:2≤b
    · rw [annih_pair_high true b H,annih_zero_iter]
    · have E:b=0∨b=1:=by omega
      rcases E with rfl|rfl
      · simpa using annih_pair_high false a A
      · rw [iterate_one,pair_annih_true,show a=(a-2)+2 by omega,iterate_add_apply]
        have Z:(annihilation false)^[2] (X false:Fock)=0:=by
          rw [show (2:ℕ)=1+1 by decide,iterate_add_apply,iterate_one]
          simp [annihilation]
        rw [Z,annih_zero_iter]
  · rw [annih_pair_high true b B,annih_zero_iter]

def normalMonomial(d:Fin 4→₀ℕ):Fock:=
  X false^(d 2)*X true^(d 3)*
    ((annihilation false)^[d 0] ((annihilation true)^[d 1] pairVector))

def quarticLabel(d:Fin 4→₀ℕ):Prop:=d 0+d 1+d 2+d 3=4
def marked : Fin 4→₀ℕ:=single 0 1+single 1 1+single 2 1+single 3 1

theorem marked_apply(i:Fin 4):marked i=1:=by
  fin_cases i <;>simp [marked,Finsupp.single_apply]

theorem pair_occupation_eq(a b:ℕ):
    single false a+single true b=pairExp↔a=1∧b=1:=by
  constructor
  · intro h
    have A:=congrArg (fun d:Bool→₀ℕ=>d false) h
    have B:=congrArg (fun d:Bool→₀ℕ=>d true) h
    simp [pairExp,Finsupp.single_apply,Finsupp.add_apply] at A B
    exact ⟨A,B⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem normal_read(d:Fin 4→₀ℕ)(h:quarticLabel d):
    inner pairVector (normalMonomial d)=if d=marked then 1 else 0:=by
  rw [pairRead]
  by_cases H:2≤d 0∨2≤d 1
  · unfold normalMonomial
    rw [annih_double_high _ _ H,mul_zero]
    have E:d≠marked:=by
      intro E
      rw [E,marked_apply,marked_apply] at H
      omega
    simp [E]
  · have A:d 0≤1:=by omega
    have B:d 1≤1:=by omega
    unfold normalMonomial
    rw [annih_low _ _ A B]
    have E:X false^(d 2)*X true^(d 3)*(X false^(1-d 0)*X true^(1-d 1))=
        (X false: Fock)^(d 2+1-d 0)*(X true)^(d 3+1-d 1):=by
      rw [show d 2+1-d 0=d 2+(1-d 0) by omega,show d 3+1-d 1=d 3+(1-d 1) by omega,pow_add,pow_add]
      ring
    rw [E,X_pow_eq_monomial,X_pow_eq_monomial,monomial_mul_monomial,one_mul,coeff_monomial]
    have K:(pairExp=single false (d 2+1-d 0)+single true (d 3+1-d 1))↔
        (d 2+1-d 0=1∧d 3+1-d 1=1):=eq_comm.trans (pair_occupation_eq _ _)
    have E':(d 2+1-d 0=1∧d 3+1-d 1=1)↔d=marked:=by
      unfold quarticLabel at h
      constructor
      · intro F
        have L:d 0=1∧d 1=1∧d 2=1∧d 3=1:=by omega
        ext i
        fin_cases i <;>simp [marked_apply,L.1,L.2.1,L.2.2.1,L.2.2.2]
      · rintro rfl
        simp [marked_apply]
    simp only [K,E']

/-- Apply the normal-ordered polynomial to the actual ket and
read its expectation in the measured positive Gaussian pairing. -/
def normalOnPair(P:Poly):Fock:=
  ∑ d∈P.support,C (P.coeff d)*normalMonomial d

theorem physical_normal_readout(P:Poly)(h:∀d∈P.support,quarticLabel d):
    inner pairVector (normalOnPair P)=readout P:=by
  unfold normalOnPair readout
  rw [inner_sum_right]
  have H(d:Fin 4→₀ℕ)(hd:d∈P.support):
      inner pairVector (C (P.coeff d)*normalMonomial d)=
        if d=marked then P.coeff d else 0:=by
    rw [pairRead,coeff_C_mul,←pairRead,normal_read d (h d hd)]
    split <;>simp
  rw [Finset.sum_congr rfl H,Finset.sum_ite_eq']
  have E:marked=AdS5CFT4.Localization.DefectQuarticSource.target:=by
    ext i
    fin_cases i <;>simp [marked,AdS5CFT4.Localization.DefectQuarticSource.target,Finsupp.single_apply]
  rw [←E]
  by_cases M:marked∈P.support
  · simp [M]
  · simp [M,MvPolynomial.notMem_support_iff.mp M]

#print axioms physical_normal_readout
end AdS5CFT4.Perturbative.NearBMN.FiniteBox
