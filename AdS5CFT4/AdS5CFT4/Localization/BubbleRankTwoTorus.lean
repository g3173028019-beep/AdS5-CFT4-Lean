import AdS5CFT4.Localization.BubbleRankTwoADHM
/-! The actual rank-N diagonal flavour and rotation torus of the
invariant ADHM variables, as in GOP (7.26),(7.104). The common gauge
rescaling of the ADHM U(1) converts its half-rotation weights γ into
the chart action with t=γ² and relative weight c_b/c_a. In particular
the absence of additional spectator tangent factors follows from the
original weight constraints, not from a rank-two index postulate. -/
noncomputable section
open Finset
namespace AdS5CFT4.Localization.BubbleRankTwo

def fullAct{N:ℕ}{a b:Fin N}(X:ADHM a b)(c:Fin N→ℂ)(C:∀k,c k≠0)(γ:ℂ)(G:γ≠0):ADHM a b where
  B1:=γ*X.B1
  B2:=γ*X.B2
  I:=fun k↦γ*c k*X.I k
  J:=fun k↦γ/c k*X.J k
  b1_invariance:=by rw [(adjoint_zero X).1];ring
  b2_invariance:=by rw [(adjoint_zero X).2];ring
  i_invariance:=by
    intro k
    rw [show (1-(charge a b k:ℂ))*(γ*c k*X.I k)=γ*c k*((1-(charge a b k:ℂ))*X.I k) by ring,
      X.i_invariance,mul_zero]
  j_invariance:=by
    intro k
    rw [show ((charge a b k:ℂ)-1)*(γ/c k*X.J k)=γ/c k*(((charge a b k:ℂ)-1)*X.J k) by ring,
      X.j_invariance,mul_zero]
  level:=by
    have E(k:Fin N):γ*c k*X.I k*(γ/c k*X.J k)=γ^2*(X.I k*X.J k):=by field_simp [C k] <;>ring
    simp_rw [E,←mul_sum,(adjoint_zero X).1,(adjoint_zero X).2]
    have H:=X.level
    rw [(adjoint_zero X).1,(adjoint_zero X).2] at H
    simp at H ⊢
    simp [H]
  stable:=by obtain ⟨k,K⟩:=X.stable;exact ⟨k,mul_ne_zero (mul_ne_zero G (C k)) K⟩

theorem normalized_active{N:ℕ}{a b:Fin N}(D:a≠b)(X:ADHM a b)
    (c:Fin N→ℂ)(C:∀k,c k≠0)(γ:ℂ)(G:γ≠0):
    BubbleResolution.same (activeData D (fullAct X c C γ G))
      (BubbleResolution.act (c b/c a) (γ^2) (div_ne_zero (C b) (C a)) (activeData D X)):=by
  refine ⟨(γ*c a)⁻¹,inv_ne_zero (mul_ne_zero G (C a)),?_,?_,?_,?_⟩
  all_goals simp only [activeData,fullAct,BubbleResolution.act]
  all_goals field_simp [G,C a,C b] <;>ring

theorem scale_trans{N:ℕ}{a b:Fin N}{X Y Z:ADHM a b}(H:same X Y)(J:same Y Z):same X Z:=by
  obtain ⟨h,H,I,J1⟩:=H
  obtain ⟨k,K,I2,J2⟩:=J
  refine ⟨k*h,mul_ne_zero K H,?_,?_⟩
  · intro i;rw [I2,I];ring
  · intro i;rw [mul_comm k h,mul_assoc,J2,J1]

theorem scale_symm{N:ℕ}{a b:Fin N}{X Y:ADHM a b}(H:same X Y):same Y X:=by
  obtain ⟨h,H,I,J⟩:=H
  refine ⟨h⁻¹,inv_ne_zero H,?_,?_⟩
  · intro i;rw [I,←mul_assoc,inv_mul_cancel₀ H,one_mul]
  · intro i;rw [←J i,←mul_assoc,inv_mul_cancel₀ H,one_mul]

theorem original_action_fixed{N:ℕ}{a b:Fin N}(D:a≠b)(X:ADHM a b)
    (c:Fin N→ℂ)(C:∀k,c k≠0)(γ:ℂ)(G:γ≠0)
    (dn:c b/c a≠1)(td:γ^2≠c b/c a)(tp:γ^2*(c b/c a)≠1):
    same X (fullAct X c C γ G) ↔
      (X.I a≠0 ∧ X.I b=0 ∧ X.J a=0 ∧ X.J b=0) ∨
      (X.I b≠0 ∧ X.I a=0 ∧ X.J a=0 ∧ X.J b=0):=by
  let d:=c b/c a
  let t:=γ^2
  have H:same (fullAct X c C γ G) (act D d t (div_ne_zero (C b) (C a)) X):=by
    rw [scale_equiv D,act,retraction]
    exact normalized_active D X c C γ G
  constructor
  · intro Q
    exact (fixed_pair D d t (div_ne_zero (C b) (C a)) dn td tp X).mp (scale_trans Q H)
  · intro Q
    exact scale_trans ((fixed_pair D d t (div_ne_zero (C b) (C a)) dn td tp X).mpr Q) (scale_symm H)

#print axioms original_action_fixed
end AdS5CFT4.Localization.BubbleRankTwo
