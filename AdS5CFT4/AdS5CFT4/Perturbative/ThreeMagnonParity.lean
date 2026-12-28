import AdS5CFT4.Perturbative.ThreeMagnonTrace
import AdS5CFT4.Perturbative.BMNTopology

/-! # A genuine length-seven parity doublet

Two inequivalent three-X, four-Z single-trace operators of opposite trace
reversal parity have the same one-loop planar energy 5. Their independence
is measured on explicit traceless four-color fields. This is finite data,
not by itself a proof of all-length integrability. -/
noncomputable section
namespace AdS5CFT4.Perturbative.ThreeMagnon
open Matrix BMN
open scoped BigOperators
set_option linter.unusedSimpArgs false
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

def score (r s t : ℕ) := r*(r+s+t+1)^2+s*(r+s+t+1)+t
def reduced (r s t : ℕ) : Pol ι R :=
  if score r s t ≥ score s t r ∧ score r s t ≥ score t r s then three r s t
  else if score s t r ≥score t r s then three s t r else three t r s

theorem three_reduce (r s t : ℕ) : (three r s t : Pol ι R)=reduced r s t := by
  unfold reduced
  split
  · rfl
  · split
    · exact three_rot ..
    · exact (three_rot ..).symm

def sevenOdd (O : ℕ→ℕ→ℕ→Pol ι R) : Pol ι R := O 3 1 0-O 3 0 1
def sevenEven (O : ℕ→ℕ→ℕ→Pol ι R) : Pol ι R := 2*O 4 0 0-3*O 3 1 0-3*O 3 0 1+2*O 2 2 0+2*O 2 1 1

theorem seven_actions :
    (sevenOdd (fun r s t=>planarH (word3 r s t)) : Pol ι R)=5*sevenOdd three ∧
    (sevenEven (fun r s t=>planarH (word3 r s t)) : Pol ι R)=5*sevenEven three := by
  simp only [sevenOdd,sevenEven,three_body_action,jump,three_reduce]
  constructor <;> norm_num [reduced,score] <;> ring

/-- Reversing a trace reverses the cyclic order of all the gaps. -/
theorem three_reversal (r s t : ℕ) :
    (obs (word3 r s t).reverse : Pol ι R)=three t s r := by
  have e : (word3 r s t).reverse=(zs t++(false::zs s)++(false::zs r))++[false] := by
    simp [word3,block,zs,List.append_assoc]
  rw [e,obs_rotate]
  simp [three,word3,block,List.append_assoc]

theorem parity_signs :
    (sevenOdd (fun r s t=>obs (word3 r s t).reverse) : Pol ι R)= -sevenOdd three ∧
    (sevenEven (fun r s t=>obs (word3 r s t).reverse) : Pol ι R)= sevenEven three := by
  simp only [sevenOdd,sevenEven,three_reversal,three_reduce]
  norm_num [reduced,score] <;> ring

def orbitM (a b c : ℂ) : Mat (Fin 4) ℂ := single 0 1 a+single 1 2 b+single 2 0 c
def diagZ (a b c : ℂ) : Mat (Fin 4) ℂ := diagonal ![a,b,c,-(a+b+c)]
def shiftX := orbitM 1 1 1

theorem single_diag (i j : Fin 4) (c : ℂ) (z : Fin 4 → ℂ) :
    Matrix.single i j c * diagonal z = Matrix.single i j (c*z j) := by
  ext l m
  by_cases h : i=l <;> by_cases g : j=m <;> simp [single_apply,mul_diagonal,h,g,eq_comm]

theorem trace_probe (a b c : ℂ) : shiftX.trace=0 ∧ (diagZ a b c).trace=0 := by
  simp [shiftX,orbitM,diagZ,Matrix.trace_diagonal,Fin.sum_univ_four]

theorem shift_diag_power (a b c : ℂ) (n : ℕ) :
    shiftX*(diagZ a b c)^n = orbitM (b^n) (c^n) (a^n) := by
  simp [shiftX,orbitM,diagZ,diagonal_pow,add_mul,single_diag]

theorem orbit_trace (a b c A B C u v w : ℂ) :
    (orbitM a b c*orbitM A B C*orbitM u v w).trace=a*B*w+b*C*u+c*A*v := by
  simp [orbitM,mul_add,add_mul]; ring

theorem probe_three (a b c : ℂ) (r s t : ℕ) :
    readAt shiftX (diagZ a b c) (three r s t) =
      b^r*c^s*a^t+c^r*a^s*b^t+a^r*b^s*c^t := by
  rw [three,obs_at,word3,value_append,value_append]
  simp only [block,valueWord,Bool.false_eq_true,ite_false,value_zs,shift_diag_power]
  rw [←Matrix.mul_assoc,orbit_trace]

theorem actual_doublet_independent {c d : ℂ}
    (h : ∀ X Z : Mat (Fin 4) ℂ, X.trace=0 → Z.trace=0 →
      readAt X Z (MvPolynomial.C c*sevenOdd three+MvPolynomial.C d*sevenEven three)=0) : c=0 ∧ d=0 := by
  have E (a b e : ℂ) := h shiftX (diagZ a b e) (trace_probe a b e).1 (trace_probe a b e).2
  have h₁ := E 1 2 4
  have h₂ := E 4 2 1
  simp only [sevenOdd,sevenEven,map_add,map_sub,map_mul,map_ofNat,probe_three] at h₁ h₂
  simp only [readAt,MvPolynomial.eval_C] at h₁ h₂
  norm_num at h₁ h₂
  constructor
  · linear_combination (h₂-h₁)/84
  · linear_combination (h₂+h₁)/224

end AdS5CFT4.Perturbative.ThreeMagnon
#print axioms AdS5CFT4.Perturbative.ThreeMagnon.seven_actions
#print axioms AdS5CFT4.Perturbative.ThreeMagnon.actual_doublet_independent
