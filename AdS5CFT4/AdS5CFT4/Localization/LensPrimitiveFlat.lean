import AdS5CFT4.Localization.BetaSeedOrbit
/-! Primitive almost-commuting holonomy sector of SU(N)/Z_N on
L(r,1)×S¹ (Razamat--Willett arXiv:1307.4381 §5.1).
Reuse the proven primitive clock-shift normal form for matrix pairs,
not the beta-deformed physics. The SU determinant imposes additional
central powers and a true flat-cycle obstruction. -/
open Matrix Complex Module
open scoped ComplexConjugate
noncomputable section
namespace AdS5CFT4.Localization.LensPrimitive
open BetaMatrix BetaOrbit BetaMoment BetaTraceSelection
def SU{N:ℕ}(g:MatC N):Prop:=twoSidedUnitary g∧g.det=1
theorem actual_normal(n:ℕ)(g h:MatC (n+1)){q:ℂ}(Q:IsPrimitiveRoot q (n+1))
    (G:twoSidedUnitary g)(H:twoSidedUnitary h)(R:g*h=q •(h*g)):
    ∃l a:ℂ,∃U:MatC (n+1),l≠0∧a≠0∧twoSidedUnitary U∧
      g=U*(seedX n q l)*Uᴴ ∧ h=U*(seedY n a)*Uᴴ:=by
  have M:normalMoment (![g,h,0]:Fin 3→MatC (n+1))=0:=by
    unfold normalMoment
    simp [Fin.sum_univ_three,G.1,G.2,H.1,H.2]
  obtain ⟨l,a,t,U,L,A,U0,X,Y,_⟩:=actual_dflat_unitary_normal_form n g h 0 gᴴ hᴴ Q R
    (by simp) (by simp) G.2 H.2 M
  exact ⟨l,a,U,L,A,U0,X,Y⟩

lemma shift_det(n:ℕ):(shiftSeed n).det=(-1:ℂ)^n:=by
  unfold shiftSeed
  rw [Matrix.det_permutation,Equiv.Perm.sign_inv,sign_finRotate]
  simp
lemma det_similarity{N:ℕ}(U A:MatC N)(U0:twoSidedUnitary U):
    (U*A*Uᴴ).det=A.det:=by
  have P:U.det*Uᴴ.det=1:=by rw [←Matrix.det_mul,U0.1,Matrix.det_one]
  rw [Matrix.det_mul,Matrix.det_mul,mul_comm U.det A.det,mul_assoc,P,mul_one]
lemma sign_square(n:ℕ):((-1:ℂ)^n)*(-1)^n=1:=by rw [←mul_pow];norm_num
theorem second_power(n:ℕ)(g h:MatC (n+1)){q:ℂ}(Q:IsPrimitiveRoot q (n+1))
    (G:twoSidedUnitary g)(H:SU h)(R:g*h=q •(h*g)):
    h^(n+1)=((-1:ℂ)^n) • (1:MatC (n+1)):=by
  obtain ⟨l,a,U,L,A,U0,X,Y⟩:=actual_normal n g h Q G H.1 R
  have D:=H.2
  rw [Y,det_similarity U _ U0,seedY,Matrix.det_smul,shift_det,Fintype.card_fin] at D
  have E:a^(n+1)=(-1:ℂ)^n:=by
    calc
      _=(a^(n+1)*(-1)^n)*(-1)^n:=by rw [mul_assoc,sign_square,mul_one]
      _=_:=by rw [D,one_mul]
  have K:=sim_pow U0 (seedY n a) (n+1)
  change sim U Uᴴ ((seedY n a)^(n+1))=(U*(seedY n a)*Uᴴ)^(n+1) at K
  rw [←Y,seedY_power,E,sim_scalar_one U0] at K
  exact K.symm
theorem first_power(n:ℕ)(g h:MatC (n+1)){q:ℂ}(Q:IsPrimitiveRoot q (n+1))
    (G:SU g)(H:twoSidedUnitary h)(R:g*h=q •(h*g)):
    g^(n+1)=((-1:ℂ)^n) • (1:MatC (n+1)):=by
  have E:h*g=q⁻¹ •(g*h):=by rw [R,smul_smul,inv_mul_cancel₀ (Q.ne_zero (by omega)),one_smul]
  exact second_power n h g Q.inv H G E

theorem cycle_order(n r:ℕ)(g h:MatC (n+1)){q μ:ℂ}(Q:IsPrimitiveRoot q (n+1))
    (H:twoSidedUnitary h)(R:g*h=q •(h*g))(M:μ≠0)(F:g^r=μ •(1:MatC (n+1))):
    (n+1)∣r:=by
  have C:=move_left R r
  rw [F,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,smul_smul] at C
  have E:=congrArg (fun A:MatC (n+1)↦A*hᴴ) C
  simp only [Matrix.smul_mul,H.1] at E
  have J:=congrFun (congrFun E (0:Fin (n+1))) (0:Fin (n+1))
  simp only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] at J
  have V:q^r=1:=by apply mul_right_cancel₀ M;rw [one_mul];exact J.symm
  exact Q.dvd_of_pow_eq_one _ V
theorem actual_cycle(n r:ℕ)(g h:MatC (n+1)){q μ:ℂ}(Q:IsPrimitiveRoot q (n+1))
    (G:SU g)(H:SU h)(R:g*h=q •(h*g))(M:μ≠0)(F:g^r=μ •(1:MatC (n+1))):
    ∃k:ℕ,r=(n+1)*k ∧ μ=((-1:ℂ)^n)^k:=by
  obtain ⟨k,E⟩:=cycle_order n r g h Q H.1 R M F
  refine ⟨k,E,?_⟩
  rw [E,pow_mul,first_power n g h Q G H.1 R,smul_pow,one_pow] at F
  have J:=congrFun (congrFun F (0:Fin (n+1))) (0:Fin (n+1))
  simpa only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] using J.symm
#print axioms actual_normal
#print axioms first_power
#print axioms actual_cycle
end AdS5CFT4.Localization.LensPrimitive
