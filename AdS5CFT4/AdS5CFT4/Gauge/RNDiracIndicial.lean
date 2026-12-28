import AdS5CFT4.Gauge.RNDiracHelicity
/-! Exact two-component charged Dirac IR mass matrix. The signs of the
electric term and Pauli-shifted spatial term are different in the
quadratic relation because the original tangent time is Lorentzian.
Both indicial rates are realized by nonzero finite spinors; a
degenerate ν=0 need not have two independent eigenvectors. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNDirac
open Matrix Complex
def indicial(M Q K:ℝ):M2:=!![(M:ℂ),I*((Q:ℂ)-K);I*((Q:ℂ)+K),-(M:ℂ)]
def discriminant(M Q K:ℝ):ℝ:=M^2+K^2-Q^2
theorem actual_indicial_algebra(M Q K:ℝ):
    indicial M Q K=(M:ℂ) • radial2+(I*(Q:ℂ)) • (radial2*time2)-
       (I*(K:ℂ)) • time2:=by
  ext i j;fin_cases i <;>fin_cases j <;>
    norm_num [indicial,radial2,time2,Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply,smul_eq_mul] <;>ring
theorem indicial_square(M Q K:ℝ):
    indicial M Q K*indicial M Q K=(discriminant M Q K:ℂ) • (1:M2):=by
  ext i j;fin_cases i <;>fin_cases j <;>
    norm_num [indicial,discriminant,Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,←mul_assoc] <;>
    push_cast <;>ring_nf <;>simp [Complex.I_sq] <;>ring
theorem eigen_discriminant(M Q K:ℝ)(ν:ℂ)(u:V2)(N:u≠0)
    (E:indicial M Q K*ᵥu=ν • u):ν^2=(discriminant M Q K:ℂ):=by
  have T:(indicial M Q K*indicial M Q K)*ᵥu=ν^2 • u:=by
    rw [←Matrix.mulVec_mulVec,E,Matrix.mulVec_smul,E,smul_smul,pow_two]
  rw [indicial_square,Matrix.smul_mulVec,one_mulVec] at T
  have Z:( (ν^2-(discriminant M Q K:ℂ))) •u=0:=by rw [sub_smul,←T,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp Z).resolve_right N)
theorem nonzero_eigen(M Q K:ℝ)(ν:ℂ)(H:ν^2=(discriminant M Q K:ℂ)):
    ∃u:V2,u≠0 ∧ indicial M Q K*ᵥu=ν • u:=by
  let b:ℂ:=I*((Q:ℂ)-K)
  let c:ℂ:=I*((Q:ℂ)+K)
  have R0(u:V2):(indicial M Q K*ᵥu) 0=(M:ℂ)*u 0+b*u 1:=by norm_num [indicial,b,mulVec,dotProduct,Fin.sum_univ_two]
  have R1(u:V2):(indicial M Q K*ᵥu) 1=c*u 0-(M:ℂ)*u 1:=by norm_num [indicial,c,mulVec,dotProduct,Fin.sum_univ_two];ring
  have D:b*c=ν^2-(M:ℂ)^2:=by
    rw [H];unfold b c discriminant
    push_cast
    calc
      _=I^2*((Q:ℂ)-K)*((Q:ℂ)+K):=by ring
      _=_:=by rw [Complex.I_sq];ring
  by_cases B:b≠0
  · let u:V2:=![b,ν-(M:ℂ)]
    refine ⟨u,?_,?_⟩
    · intro h;exact B (by simpa [u] using congrFun h 0)
    · ext i;fin_cases i
      · norm_num [indicial,mulVec,dotProduct,Fin.sum_univ_two,u,b,c];ring
      · change (indicial M Q K*ᵥu) 1=(ν • u) 1
        rw [R1]
        change c*b-(M:ℂ)*(ν-(M:ℂ))=ν*(ν-(M:ℂ))
        rw [mul_comm c b,D];ring
  · by_cases C:c≠0
    · let u:V2:=![ν+(M:ℂ),c]
      refine ⟨u,?_,?_⟩
      · intro h;exact C (by simpa [u] using congrFun h 1)
      · ext i;fin_cases i
        · change (indicial M Q K*ᵥu) 0=(ν • u) 0
          rw [R0]
          change (M:ℂ)*(ν+(M:ℂ))+b*c=ν*(ν+(M:ℂ))
          rw [D];ring
        · norm_num [indicial,mulVec,dotProduct,Fin.sum_univ_two,u,b,c];ring
    · have B0:b=0:=not_ne_iff.mp B
      have C0:c=0:=not_ne_iff.mp C
      have E:ν=(M:ℂ) ∨ ν= -(M:ℂ):=by
        rw [B0,C0,zero_mul] at D
        have P:(ν-(M:ℂ))*(ν+(M:ℂ))=0:=by linear_combination -D
        rcases mul_eq_zero.mp P with h|h
        · exact Or.inl (sub_eq_zero.mp h)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h)
      rcases E with h|h
      · let u:V2:=![1,0]
        refine ⟨u,?_,?_⟩
        · intro h;have T:=congrFun h 0;norm_num [u] at T
        · ext i;fin_cases i
          · change (indicial M Q K*ᵥu) 0=(ν • u) 0
            rw [R0]
            change (M:ℂ)*1+b*0=ν*1;simp [h]
          · change (indicial M Q K*ᵥu) 1=(ν • u) 1
            rw [R1]
            change c*1-(M:ℂ)*0=ν*0;simp [C0]
      · let u:V2:=![0,1]
        refine ⟨u,?_,?_⟩
        · intro h;have T:=congrFun h 1;norm_num [u] at T
        · ext i;fin_cases i
          · change (indicial M Q K*ᵥu) 0=(ν • u) 0
            rw [R0]
            change (M:ℂ)*0+b*1=ν*0;simp [B0]
          · change (indicial M Q K*ᵥu) 1=(ν • u) 1
            rw [R1]
            change c*0-(M:ℂ)*1=ν*1;simp [h]
#print axioms eigen_discriminant
#print axioms nonzero_eigen
end AdS5CFT4.Gauge.RNDirac
