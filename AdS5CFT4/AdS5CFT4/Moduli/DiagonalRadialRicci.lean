import AdS5CFT4.SUSY.TwistSolitonCurvature
/-! Generic radial diagonal metric coordinate Ricci reduction.
Reuse the genuine SUSY coordinate Γ,DΓ,Ric definitions, but avoid the
failed large twenty-five-component expansion. Prove each contraction
using the support of its actual connection coefficients. No geometry
field equation is introduced into these purely differential identities. -/
noncomputable section
namespace AdS5CFT4.Moduli.DiagonalRadial
open AdS5CFT4.SUSY.SpatialSoliton (Ix rd δ Γ DΓ Ric)
open scoped BigOperators

variable (g dg ddg:Ix→ℝ)

def q (a:Ix):ℝ:=dg a/(2*g a)
def qd (a:Ix):ℝ:=ddg a/(2*g a)-dg a*dg a/(2*(g a)^2)
def p (a:Ix):ℝ:= -dg a/(2*g rd)
def pd (a:Ix):ℝ:= -ddg a/(2*g rd)+dg a*dg rd/(2*(g rd)^2)

theorem gamma_radial_upper (b c:Ix):
    Γ g dg rd b c=if b=c then if b=rd then q g dg rd else p g dg b else 0:=by
  by_cases h:b=c
  · subst c
    by_cases h:b=rd
    · subst b
      simp [Γ,δ,q]
      <;>ring
    · simp [Γ,δ,q,p,h,Ne.symm h]
      <;>ring
  · by_cases hb:b=rd <;> by_cases hc:c=rd <;> simp_all [Γ,δ,Ne.symm]

theorem dgamma_radial_upper (b c:Ix):
    DΓ g dg ddg rd b c=if b=c then if b=rd then qd g dg ddg rd else pd g dg ddg b else 0:=by
  by_cases h:b=c
  · subst c
    by_cases h:b=rd
    · subst b
      simp [DΓ,δ,qd]
      <;>ring
    · simp [DΓ,δ,qd,pd,h,Ne.symm h]
      <;>ring
  · by_cases hb:b=rd <;> by_cases hc:c=rd <;> simp_all [DΓ,δ,Ne.symm]

theorem gamma_rleg (a d:Ix):Γ g dg a rd d=if a=d then q g dg a else 0:=by
  by_cases h:a=d
  · subst d
    by_cases ha:a=rd <;> simp_all [Γ,δ,q,Ne.symm] <;> ring
  · by_cases ha:a=rd <;> by_cases hd:d=rd <;> simp_all [Γ,δ,Ne.symm]

theorem gamma_trace (a d:Ix):Γ g dg a a d=if d=rd then q g dg a else 0:=by
  by_cases h:d=rd
  · subst d
    by_cases ha:a=rd <;> simp_all [Γ,δ,q,Ne.symm] <;> ring
  · by_cases ha:a=rd <;> by_cases e:a=d <;> simp_all [Γ,δ,q,Ne.symm]

theorem gamma_lower_symm (a b c:Ix):Γ g dg a b c=Γ g dg a c b:=by
  by_cases h:b=c
  · subst c;rfl
  · simp [Γ,δ,h,Ne.symm h]
    ring

theorem dgamma_trace (a b:Ix):DΓ g dg ddg a b a=if b=rd then qd g dg ddg a else 0:=by
  by_cases h:b=rd
  · subst b
    by_cases ha:a=rd <;> simp_all [DΓ,δ,qd,Ne.symm] <;> ring
  · by_cases ha:a=rd <;> by_cases e:a=b <;> simp_all [DΓ,δ,qd,Ne.symm]

theorem gamma_nonradial {c:Ix}(hc:c≠rd)(a d:Ix):
    Γ g dg a c d=
      if a=rd then if d=c then p g dg c else 0
      else if a=c ∧ d=rd then q g dg c else 0:=by
  by_cases ha:a=rd
  · subst a
    rw [gamma_radial_upper]
    simp [hc,eq_comm]
  · by_cases e:a=c <;> by_cases hd:d=rd <;>
      simp_all [Γ,δ,q,Ne.symm]

/-- First actual Christoffel-product contraction. -/
theorem first_contract (b c:Ix):
    (∑ a:Ix,∑ d:Ix,Γ g dg a a d*Γ g dg d b c)=
      (∑ a:Ix,q g dg a)*Γ g dg rd b c:=by
  simp_rw [gamma_trace,ite_mul,zero_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  simp

private theorem second_rr :
    (∑a:Ix,∑d:Ix,Γ g dg a rd d*Γ g dg d rd a)=∑a:Ix,(q g dg a)^2:=by
  simp_rw [gamma_rleg]
  apply Finset.sum_congr rfl
  intro a ha
  calc
    _=∑d:Ix,if d=a then (q g dg a)^2 else 0:=by
      apply Finset.sum_congr rfl
      intro d hd
      by_cases h:d=a <;> simp_all [pow_two,Ne.symm]
    _=_:=by simp

private theorem second_rleft {c:Ix}(hc:c≠rd):
    (∑a:Ix,∑d:Ix,Γ g dg a c d*Γ g dg d rd a)=0:=by
  simp_rw [gamma_rleg]
  apply Finset.sum_eq_zero
  intro a ha
  apply Finset.sum_eq_zero
  intro d hd
  by_cases e:d=a
  · subst d
    rw [gamma_lower_symm g dg a c a,gamma_trace]
    simp [hc]
  · simp [e]

private theorem second_rright {b:Ix}(hb:b≠rd):
    (∑a:Ix,∑d:Ix,Γ g dg a rd d*Γ g dg d b a)=0:=by
  simp_rw [gamma_rleg]
  apply Finset.sum_eq_zero
  intro a ha
  apply Finset.sum_eq_zero
  intro d hd
  by_cases e:a=d
  · subst d
    rw [gamma_lower_symm g dg a b a,gamma_trace]
    simp [hb]
  · simp [e]

private theorem second_nonradial_inner {c:Ix}(hc:c≠rd)(a b:Ix):
    (∑d:Ix,Γ g dg a c d*Γ g dg d b a)=
      if a=rd then p g dg c*Γ g dg c b rd
      else if a=c then q g dg c*Γ g dg rd b c else 0:=by
  by_cases ha:a=rd
  · subst a
    simp [gamma_nonradial g dg hc rd,ite_mul]
  · by_cases e:a=c
    · subst a
      simp [gamma_nonradial g dg hc c,hc,ite_mul]
    · simp [gamma_nonradial g dg hc a,ha,e,ite_mul]

private theorem second_nonradial {b c:Ix}(hb:b≠rd)(hc:c≠rd):
    (∑a:Ix,∑d:Ix,Γ g dg a c d*Γ g dg d b a)=
      if b=c then 2*p g dg c*q g dg c else 0:=by
  simp_rw [second_nonradial_inner g dg hc]
  rw [gamma_nonradial g dg hb c rd,gamma_radial_upper g dg b c]
  by_cases e:b=c
  · subst b
    simp [hc]
    calc
      _=(∑a:Ix,((if a=rd then p g dg c*q g dg c else 0)+
          (if a=c then q g dg c*p g dg c else 0))):=by
        apply Finset.sum_congr rfl
        intro a ha
        by_cases h:a=rd <;> by_cases h':a=c <;> simp_all
      _=_:=by rw [Finset.sum_add_distrib]; simp;ring
  · simp [e,Ne.symm e,hc]

theorem second_contract (b c:Ix):
    (∑a:Ix,∑d:Ix,Γ g dg a c d*Γ g dg d b a)=
    if b=rd ∧ c=rd then ∑a:Ix,(q g dg a)^2
    else if b=c then 2*p g dg c*q g dg c else 0:=by
  by_cases hb:b=rd
  · subst b
    by_cases hc:c=rd
    · subst c; simp [second_rr]
    · rw [second_rleft g dg hc]
      simp [hc,Ne.symm hc]
  · by_cases hc:c=rd
    · subst c
      rw [second_rright g dg hb]
      simp [hb]
    · rw [second_nonradial g dg hb hc]
      simp [hb]

theorem derivative_contract (b c:Ix):
    (∑a:Ix,(δ a rd*DΓ g dg ddg a b c-δ c rd*DΓ g dg ddg a b a))=
      DΓ g dg ddg rd b c-
        if b=rd ∧ c=rd then ∑a:Ix,qd g dg ddg a else 0:=by
  rw [Finset.sum_sub_distrib]
  simp_rw [δ,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_pos]
  by_cases hb:b=rd <;> by_cases hc:c=rd <;>
    simp_all [dgamma_trace]

/-- Generic full Ricci diagonal formula; off-diagonal components vanish
for every such radial metric, even without any Einstein equation. -/
theorem diagonal_ricci (b c:Ix):
    Ric g dg ddg b c=
      if b=rd ∧ c=rd then qd g dg ddg rd-(∑a:Ix,qd g dg ddg a)+
        (∑a:Ix,q g dg a)*q g dg rd-(∑a:Ix,(q g dg a)^2)
      else if b=c then pd g dg ddg c+(∑a:Ix,q g dg a)*p g dg c-2*p g dg c*q g dg c
      else 0:=by
  rw [Ric,derivative_contract]
  simp_rw [Finset.sum_sub_distrib]
  rw [first_contract,second_contract,dgamma_radial_upper,gamma_radial_upper]
  by_cases hb:b=rd <;> by_cases hc:c=rd <;> by_cases e:b=c <;> simp_all <;> ring

#print axioms diagonal_ricci
end AdS5CFT4.Moduli.DiagonalRadial
