import AdS5CFT4.Perturbative.SMTModeShift

/-! Actual off-diagonal mode-transfer coefficient in the
normal-ordered quartic product. One current raises one
oscillator by l and its adjoint lowers the other by l.
The scalar coefficient is precisely 1/|k-k'| after both
orientations are included, rather than hypothesized from
the planar SL(2) Hamiltonian. Color label coefficient is
retained separately, including its nonplanar action. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SMT
open Matrix Finset
open scoped Kronecker ComplexConjugate

def transferWeight(K a b c d:ℕ):ℂ:=
  ∑l∈Finset.range (K+1),if a=b+l∧d=c+l then (l:ℂ)⁻¹ else 0

theorem exact_transfer(K a b c d:ℕ)(ha:a≤K):
    transferWeight K a b c d=
      if b≤a∧d=c+(a-b) then ((a-b:ℕ):ℂ)⁻¹ else 0:=by
  unfold transferWeight
  by_cases h:b≤a∧d=c+(a-b)
  · rw [if_pos h,Finset.sum_eq_single (a-b)]
    · have Q:a=b+(a-b):=by omega
      rw [if_pos ⟨Q,h.2⟩]
    · intro l _ H
      have E:¬(a=b+l∧d=c+l):=by omega
      simp [E]
    · intro H
      exact (H (Finset.mem_range.mpr (by omega))).elim
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro l _
    have E:¬(a=b+l∧d=c+l):=by omega
    simp [E]

theorem measured_both_orientations(K m a b:ℕ)(ha:a≤m)(hb:b≤m)(hm:m≤K):
    transferWeight K a b (m-a) (m-b)+transferWeight K (m-a) (m-b) a b=
      ((max a b-min a b:ℕ):ℂ)⁻¹:=by
  rw [exact_transfer _ _ _ _ _ (by omega),exact_transfer _ _ _ _ _ (by omega)]
  rcases lt_trichotomy a b with H|H|H
  · have F:¬(b≤a∧m-b=m-a+(a-b)):=by omega
    have E:(m-b≤m-a∧b=a+(m-a-(m-b))):=by omega
    rw [if_neg F,if_pos E,max_eq_right H.le,min_eq_left H.le,
      show m-a-(m-b)=b-a by omega,zero_add]
  · subst b;simp
  · have E:(b≤a∧m-b=m-a+(a-b)):=by omega
    have F:¬(m-b≤m-a∧b=a+(m-a-(m-b))):=by omega
    rw [if_pos E,if_neg F,max_eq_left H.le,min_eq_right H.le,add_zero]

variable {ι:Type*}[Fintype ι][DecidableEq ι]

def quarticCoeff(K:ℕ)(r s t u:ModeColor K ι)(i j:ι):ℂ:=
  ∑l∈Finset.range (K+1),(l:ℂ)⁻¹*
     ((chargeCoeff K l i j)ᴴ r s)*(chargeCoeff K l i j t u)

theorem actual_quartic_transfer(K:ℕ)(r s t u:ModeColor K ι)(i j:ι):
    quarticCoeff K r s t u i j=
      transferWeight K r.1.val s.1.val t.1.val u.1.val*
       (conj (adColor i j s.2 r.2)*adColor i j t.2 u.2):=by
  unfold quarticCoeff transferWeight
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  change (l:ℂ)⁻¹*conj (modeShift K l s.1 r.1*adColor i j s.2 r.2)*
      (modeShift K l t.1 u.1*adColor i j t.2 u.2)=_
  by_cases A:r.1.val=s.1.val+l <;>by_cases B:u.1.val=t.1.val+l <;>
    simp [A,B,modeShift,map_mul,mul_assoc]

#print axioms exact_transfer
#print axioms measured_both_orientations
#print axioms actual_quartic_transfer
end AdS5CFT4.Perturbative.SMT
