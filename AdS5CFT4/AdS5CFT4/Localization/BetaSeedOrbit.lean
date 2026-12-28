import AdS5CFT4.Localization.BetaSeedCenterPoints
/-! Unitariy equivalence of the actual rational-beta seeds and of
minimal-rank original D-flat triples. The apparent d-th-root choices
in the clock/shift parameters are ordinary unitary color gauges. -/
open Matrix Module
open scoped ComplexConjugate
noncomputable section
namespace AdS5CFT4.Localization.BetaMatrix
open BetaOrbit BetaMoment
lemma unit_pow{d:ℕ}{A:MatC d}(A0:twoSidedUnitary A)(h:ℕ):twoSidedUnitary (A^h):=by
  induction h with
  | zero=>simp [twoSidedUnitary]
  | succ h IH=>rw [pow_succ];exact unit_product IH A0
lemma sim_comp{d:ℕ}(A B X:MatC d):
    sim (A*B) (A*B)ᴴ X=sim A Aᴴ (sim B Bᴴ X):=by
  simp only [sim,Matrix.conjTranspose_mul,Matrix.mul_assoc]
lemma sim_scalar{d:ℕ}(A X:MatC d)(s:ℂ):
    sim A Aᴴ (s • X)=s • sim A Aᴴ X:=by
  simp only [sim,Matrix.mul_smul,Matrix.smul_mul]
lemma sim_scalar_one{d:ℕ}{A:MatC d}(A0:twoSidedUnitary A)(s:ℂ):
    sim A Aᴴ (s • (1:MatC d))=s • (1:MatC d):=by
  rw [sim_scalar,sim,mul_one,A0.1]
lemma sim_pow{d:ℕ}{A:MatC d}(A0:twoSidedUnitary A)(X:MatC d)(h:ℕ):
    sim A Aᴴ (X^h)=(sim A Aᴴ X)^h:=by
  induction h with
  | zero=>simp [sim,A0.1]
  | succ h IH=>rw [pow_succ,sim_mul _ _ _ _ A0.2,IH,pow_succ]
lemma sim_pow_eigen{d:ℕ}{A X:MatC d}{z:ℂ}(E:sim A Aᴴ X=z • X)(h:ℕ):
    sim (A^h) (A^h)ᴴ X=z^h • X:=by
  induction h with
  | zero=>simp [sim]
  | succ h IH=>
    rw [pow_succ',sim_comp,IH,sim_scalar,E,smul_smul,pow_succ]
lemma sim_self{d:ℕ}{A:MatC d}(A0:twoSidedUnitary A):sim A Aᴴ A=A:=by
  unfold sim
  rw [Matrix.mul_assoc,A0.1,mul_one]
lemma sim_adjoint_self{d:ℕ}{A:MatC d}(A0:twoSidedUnitary A):sim Aᴴ (Aᴴ)ᴴ A=A:=by
  unfold sim
  rw [Matrix.conjTranspose_conjTranspose,A0.2,one_mul]
lemma phase_ratio{d:ℕ}[NeZero d]{q a b:ℂ}(Q:IsPrimitiveRoot q d)(A0:a≠0)(E:a^d=b^d):
    ∃h:ℕ,b=q^h*a:=by
  have H:(b/a)^d=1:=by rw [div_pow,←E,div_self (pow_ne_zero _ A0)]
  obtain ⟨h,_,S⟩:=Q.eq_pow_of_pow_eq_one H
  exact ⟨h,(div_eq_iff A0).mp S.symm⟩
theorem seeds_orbit_unique(n:ℕ){q l r l' r' t:ℂ}(Q:IsPrimitiveRoot q (n+1))
    (L0:l≠0)(R0:r≠0)(L0':l'≠0)(R0':r'≠0)
    (L:l^(n+1)=l'^(n+1))(R:r^(n+1)=r'^(n+1)):
    ∃U:MatC (n+1),twoSidedUnitary U ∧
      sim U Uᴴ (seedX n q l)=seedX n q l' ∧
      sim U Uᴴ (seedY n r)=seedY n r' ∧
      sim U Uᴴ (seedZ n q l r t)=seedZ n q l' r' t:=by
  obtain ⟨h,H⟩:=phase_ratio Q L0 L
  obtain ⟨k,K⟩:=phase_ratio Q R0 R
  let C:=clockSeed n q
  let P:=shiftSeed n
  have CU:twoSidedUnitary C:=clock_seed_unitary n Q
  have PU:twoSidedUnitary P:=shift_seed_unitary n
  have E:C*P=q •(P*C):=clock_shift n Q
  have A:sim Pᴴ (Pᴴ)ᴴ C=q • C:=by
    rw [sim,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,E,Matrix.mul_smul,←Matrix.mul_assoc,PU.2,one_mul]
  have B:sim C Cᴴ P=q • P:=by
    rw [sim,E,Matrix.smul_mul,Matrix.mul_assoc,CU.1,mul_one]
  let U:MatC (n+1):=(Pᴴ)^h*C^k
  have UU:twoSidedUnitary U:=unit_product (unit_pow (unit_adjoint PU) h) (unit_pow CU k)
  have DC:sim U Uᴴ C=q^h • C:=by
    change sim ((Pᴴ)^h*C^k) ((Pᴴ)^h*C^k)ᴴ C=q^h • C
    rw [sim_comp,sim_pow_eigen (show sim C Cᴴ C=(1:ℂ) • C by simp [sim_self CU]) k,one_pow,one_smul,sim_pow_eigen A]
  have DP:sim U Uᴴ P=q^k • P:=by
    change sim ((Pᴴ)^h*C^k) ((Pᴴ)^h*C^k)ᴴ P=q^k • P
    rw [sim_comp,sim_pow_eigen B,sim_scalar,
      sim_pow_eigen (show sim Pᴴ (Pᴴ)ᴴ P=(1:ℂ) • P by rw [one_smul];exact sim_adjoint_self PU) h,one_pow,one_smul]
  have DX:sim U Uᴴ (seedX n q l)=seedX n q l':=by
    change sim U Uᴴ (l • C)=l' • C
    rw [sim_scalar,DC,smul_smul,H,mul_comm l]
  have DY:sim U Uᴴ (seedY n r)=seedY n r':=by
    change sim U Uᴴ (r • P)=r' • P
    rw [sim_scalar,DP,smul_smul,K,mul_comm r]
  refine ⟨U,UU,DX,DY,?_⟩
  have E1:=congrArg (sim U Uᴴ) (seed_xyz n (t:=t) Q L0 R0)
  rw [sim_mul _ _ _ _ UU.2,sim_mul _ _ _ _ UU.2,DX,DY,sim_scalar_one UU] at E1
  rw [←seed_xyz n (t:=t) Q L0' R0',Matrix.mul_assoc,Matrix.mul_assoc] at E1
  obtain ⟨XI,YI⟩:=seed_invertible n Q L0' R0'
  have E2:=congrArg (fun M:MatC (n+1)↦(l'⁻¹ • Cᴴ)*M) E1
  change (l'⁻¹ • Cᴴ)*(seedX n q l'*(seedY n r'*sim U Uᴴ (seedZ n q l r t)))=
    (l'⁻¹ • Cᴴ)*(seedX n q l'*(seedY n r'*seedZ n q l' r' t)) at E2
  rw [←Matrix.mul_assoc (l'⁻¹ • Cᴴ),XI,one_mul,←Matrix.mul_assoc (l'⁻¹ • Cᴴ),XI,one_mul] at E2
  have E3:=congrArg (fun M:MatC (n+1)↦(r'⁻¹ • Pᴴ)*M) E2
  change (r'⁻¹ • Pᴴ)*(seedY n r'*sim U Uᴴ (seedZ n q l r t))=
    (r'⁻¹ • Pᴴ)*(seedY n r'*seedZ n q l' r' t) at E3
  rw [←Matrix.mul_assoc (r'⁻¹ • Pᴴ),YI,one_mul,←Matrix.mul_assoc (r'⁻¹ • Pᴴ),YI,one_mul] at E3
  exact E3
#print axioms seeds_orbit_unique
end AdS5CFT4.Localization.BetaMatrix
