import AdS5CFT4.Localization.BubbleFirstScreenTangent
import AdS5CFT4.Localization.BubbleFirstScreenCompensate

/-! Actual compensated action on the two tangent quotient coordinates.
Using integer-free powers on the finite cut avoids artificial
restrictions at either endpoint, including p=2. -/
open Finset
noncomputable section
namespace AdS5CFT4.Localization.BubbleFirstScreen

def act(m:ℕ)(t c:ℂ)(g:ℕ → ℂ)(d:Data):Data:=
  ⟨fun i=>t*g (i+1)/g i*d.a i,fun i=>t*g i/g (i+1)*d.b i,
    t*g 0/c*d.ih,t*c*g m*d.il,t*c/g 0*d.jh,t/(c*g m)*d.jl⟩

theorem actual_gaugeVariation(m:ℕ)(d:Data)(u:ℕ → ℂ)(ε:ℂ)
    (NZ:∀i ≤ m,1+ε*u i ≠ 0):
    let w:=act m 1 1 (fun i=>1+ε*u i) d
    let v:=gaugeVel m d u
    (∀i < m,(1+ε*u i)*(w.a i-d.a i)=ε*v.a i)∧
    (∀i < m,(1+ε*u (i+1))*(w.b i-d.b i)=ε*v.b i)∧
    w.ih-d.ih=ε*v.ih∧w.il-d.il=ε*v.il∧
    (1+ε*u 0)*(w.jh-d.jh)=ε*v.jh∧(1+ε*u m)*(w.jl-d.jl)=ε*v.jl:=by
  dsimp
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i I
    simp [act,gaugeVel]
    field_simp [NZ i I.le];ring
  · intro i I
    simp [act,gaugeVel]
    field_simp [NZ (i+1) (by omega)];ring
  · simp [act,gaugeVel];ring
  · simp [act,gaugeVel];ring
  · simp [act,gaugeVel];field_simp [NZ 0 (by omega)];ring
  · simp [act,gaugeVel];field_simp [NZ m le_rfl];ring

def weights(m k:ℕ)(t c:ℂ):ℂ × ℂ:=
    let g:=scaleCut m k t c
    if k=0 then (t*g 0/c,t*c/g 0) else
    if k=m+1 then (t*c*g m,t/(c*g m)) else
    (t*g k/g (k-1),t*g (k-1)/g k)

theorem actual_quotient_weights(m k:ℕ)(K:k ≤ m+1)(t c:ℂ)(v:Data):
    cutCoords m k (act m t c (scaleCut m k t c) v)=
    ((weights m k t c).1*(cutCoords m k v).1,(weights m k t c).2*(cutCoords m k v).2):=by
  by_cases H:k=0
  · simp [cutCoords,act,weights,H]
  · by_cases J:k=m+1
    · simp [cutCoords,act,weights,H,J]
    · simp [cutCoords,act,weights,H,J,show k-1+1=k by omega]

theorem scaleCut_nonzero(m k:ℕ)(t c:ℂ)(T:t ≠ 0)(C:c ≠ 0)(i:ℕ):
    scaleCut m k t c i ≠ 0:=by
  unfold scaleCut
  split_ifs
  · exact div_ne_zero C (pow_ne_zero _ T)
  · exact div_ne_zero one_ne_zero (mul_ne_zero C (pow_ne_zero _ T))

theorem symplectic_product(m k:ℕ)(t c:ℂ)(T:t ≠ 0)(C:c ≠ 0):
    (weights m k t c).1*(weights m k t c).2=t^2:=by
  have G:=scaleCut_nonzero m k t c T C
  by_cases H:k=0
  · subst k
    simp only [weights,if_pos rfl,if_true];field_simp [G,C]
    <;> ring
  · by_cases J:k=m+1
    · subst k
      simp only [weights,if_neg (Nat.succ_ne_zero m),if_pos rfl,if_true];field_simp [G,C]
      <;> ring
    · simp only [weights,H,J,if_false];field_simp [G,C]
      <;> ring

def sign(m:ℕ):ℂ:=(-1:ℂ)^m

theorem sign_sq(m:ℕ):sign m*sign m=1:=by
  unfold sign
  rw [←mul_pow]
  norm_num

theorem sign_nonzero(m:ℕ):sign m ≠ 0:=pow_ne_zero _ (by norm_num)

theorem sign_mul(m n:ℕ):sign (m+n)=sign m*sign n:=pow_add _ _ _

theorem sign_inv(m:ℕ):(sign m)⁻¹=sign m:=by
  rw [←one_div]
  exact (div_eq_iff (sign_nonzero m)).2 (sign_sq m).symm

theorem scale_minus_one(m k:ℕ)(c:ℂ)(i:ℕ):
    scaleCut m k (-1) c i=
      if i < k then c*sign (i+1) else sign (m-i+1)/c:=by
  by_cases H:i < k
  · simp only [scaleCut,H,if_true]
    change c/sign (i+1)=c*sign (i+1)
    rw [div_eq_mul_inv,sign_inv]
  · simp only [scaleCut,H,if_false]
    change 1/(c*sign (m-i+1))=sign (m-i+1)/c
    rw [one_div,mul_inv,sign_inv,div_eq_mul_inv,mul_comm]

def physicalPair(m:ℕ)(c:ℂ):ℂ × ℂ:=(sign m/c^2,sign m*c^2)

theorem physical_weights(m k:ℕ)(K:k ≤ m+1)(c:ℂ)(C:c ≠ 0):
    weights m k (-1) c=physicalPair m c ∨
      weights m k (-1) c=((physicalPair m c).2,(physicalPair m c).1):=by
  by_cases H:k=0
  · left
    apply Prod.ext
    all_goals simp only [weights,H,if_true,physicalPair,scale_minus_one,show ¬(0:ℕ) < 0 by omega,if_false]
    · rw [show m-0+1=m+1 by omega,sign_mul,show sign 1=(-1:ℂ) by norm_num [sign]]
      field_simp [C] <;> ring
    · rw [show m-0+1=m+1 by omega,sign_mul,show sign 1=(-1:ℂ) by norm_num [sign]]
      field_simp [C,sign_nonzero]
      linear_combination -sign_sq m
  · by_cases J:k=m+1
    · subst k
      right
      apply Prod.ext
      all_goals simp only [weights,if_neg (Nat.succ_ne_zero m),if_pos rfl,if_true,physicalPair,scale_minus_one,show m < m+1 by omega]
      · rw [sign_mul,show sign 1=(-1:ℂ) by norm_num [sign]]
        ring
      · rw [sign_mul,show sign 1=(-1:ℂ) by norm_num [sign]]
        field_simp [C,sign_nonzero]
        linear_combination -sign_sq m
    · left
      have K0:k-1 < k:=by omega
      have D:1 ≤ k:=by omega
      have E:m-k+1+k=m+1:=by omega
      have A:sign (m-k+1)*sign k= -sign m:=by
        rw [←sign_mul,E,sign_mul]
        rw [show sign 1=(-1:ℂ) by norm_num [sign]]
        ring
      apply Prod.ext
      all_goals simp only [weights,H,J,if_false,physicalPair,scale_minus_one,lt_irrefl,K0,if_true,show k-1+1=k by omega]
      · have F:sign (m-k+1) = -sign m*sign k:=by
          have E:=congrArg (fun z:ℂ=>z*sign k) A
          rw [mul_assoc,sign_sq,mul_one] at E
          exact E
        rw [F]
        field_simp [C,sign_nonzero]
        <;> ring
      · have F:sign k = -sign m*sign (m-k+1):=by
          have J0:sign k*sign (m-k+1)= -sign m:=by rw [mul_comm,A]
          have E:=congrArg (fun z:ℂ=>z*sign (m-k+1)) J0
          rw [mul_assoc,sign_sq,mul_one] at E
          exact E
        rw [F]
        field_simp [C,sign_nonzero]
        <;> ring

def genusFactor(w u:ℂ):ℂ:=(1-u*w)/(1-w)
def chi(m:ℕ)(t c u:ℂ):ℂ:=
    ∑k:Fin (m+2),genusFactor (weights m k t c).1 u*genusFactor (weights m k t c).2 u

theorem physical_index(m:ℕ)(c u:ℂ)(C:c ≠ 0):
    chi m (-1) c u=(m+2:ℕ)*genusFactor (physicalPair m c).1 u*genusFactor (physicalPair m c).2 u:=by
  unfold chi
  have H(k:Fin (m+2)):
      genusFactor (weights m k (-1) c).1 u*genusFactor (weights m k (-1) c).2 u=
        genusFactor (physicalPair m c).1 u*genusFactor (physicalPair m c).2 u:=by
    rcases physical_weights m k (by have:=k.isLt;omega) c C with E|E <;>rw [E] <;>simp [mul_comm]
  simp_rw [H]
  simp [mul_assoc]

theorem massless(m:ℕ)(c:ℂ)(C:c ≠ 0)
    (H:1-(physicalPair m c).1 ≠ 0)(J:1-(physicalPair m c).2 ≠ 0):
    chi m (-1) c 1=(m+2:ℕ):=by
  rw [physical_index m c 1 C]
  simp [genusFactor,H,J]

#print axioms actual_gaugeVariation
#print axioms actual_quotient_weights
#print axioms symplectic_product
#print axioms physical_index
#print axioms massless
end AdS5CFT4.Localization.BubbleFirstScreen
end
