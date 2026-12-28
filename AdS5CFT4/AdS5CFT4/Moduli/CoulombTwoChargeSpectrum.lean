import AdS5CFT4.Moduli.CoulombTwoChargeInvariant
/-! Actual two skew magnitudes in any given unitary skew frame.
No existence of a skew frame or of a saturating interacting dyon
state is inferred from this matrix theorem. -/
noncomputable section
namespace AdS5CFT4.Moduli.TwoCharge
open SUSY.Scalar SUSY.MassiveRest Matrix Real Finset
open scoped Matrix BigOperators

def conjugate(U M:FourByFour):FourByFour:=U*M*Uᴴ

theorem conjugate_trace(U M:FourByFour)(hu:U∈Matrix.unitaryGroup (Fin 4) ℂ):
    (conjugate U M).trace=M.trace:=by
  unfold conjugate
  have E:Uᴴ*U=1:=Matrix.mem_unitaryGroup_iff'.mp hu
  rw [Matrix.trace_mul_comm (U*M),←mul_assoc,E,one_mul]

theorem conjugate_square(U M:FourByFour)(hu:U∈Matrix.unitaryGroup (Fin 4) ℂ):
    conjugate U M*conjugate U M=conjugate U (M*M):=by
  have E:Uᴴ*U=1:=Matrix.mem_unitaryGroup_iff'.mp hu
  unfold conjugate
  calc _=U*M*(Uᴴ*U)*M*Uᴴ:=by simp [mul_assoc]
       _=_:=by rw [E,mul_one];simp [mul_assoc]

theorem conjugate_scalar(U:FourByFour)(hu:U∈Matrix.unitaryGroup (Fin 4) ℂ)(v:ℂ):
    conjugate U (v•(1:FourByFour))=v•(1:FourByFour):=by
  unfold conjugate
  rw [Matrix.mul_smul,mul_one,Matrix.smul_mul,show U*Uᴴ=1 from Matrix.mem_unitaryGroup_iff.mp hu]

theorem transformed_gram(U Z:FourByFour)(hu:U∈Matrix.unitaryGroup (Fin 4) ℂ):
    transform U Z*(transform U Z)ᴴ=conjugate U (Z*Zᴴ):=by
  have E:U.transpose*U.transposeᴴ=1:=Matrix.mem_unitaryGroup_iff.mp (Matrix.transpose_mem_unitaryGroup_iff.mpr hu)
  unfold transform conjugate
  simp only [Matrix.conjTranspose_mul]
  calc _=U*Z*(U.transpose*U.transposeᴴ)*Zᴴ*Uᴴ:=by simp [mul_assoc]
       _=_:=by rw [E,mul_one];simp [mul_assoc]

def skewDiag(z:Two→ℝ)(i:Fin 4):ℂ:=
  if i.val<2 then (z 0:ℂ)^2 else (z 1:ℂ)^2

theorem skew_gram(z:Two→ℝ):skewForm z*(skewForm z)ᴴ=diagonal (skewDiag z):=by
  ext i j;fin_cases i <;>fin_cases j <;>
    norm_num [skewForm,skewDiag,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.diagonal_apply,Fin.sum_univ_four,pow_two]

theorem conjugate_centered(d e:RealSix)(U:FourByFour)(hu:U∈Matrix.unitaryGroup (Fin 4) ℂ)
    (z:Two→ℝ)(form:transform U (charge d e)=skewForm z):
    conjugate U (centered d e)=
      diagonal (fun i=>skewDiag z i-(massSum d e:ℂ)):=by
  have H:=transformed_gram U (charge d e) hu
  rw [form,skew_gram,charge_gram] at H
  unfold conjugate at H
  rw [mul_add,add_mul,show U*((massSum d e:ℂ)•(1:FourByFour))*Uᴴ=
      ((massSum d e:ℂ)•(1:FourByFour)) from conjugate_scalar U hu _] at H
  change diagonal (skewDiag z)=(massSum d e:ℂ)•(1:FourByFour)+conjugate U (centered d e) at H
  rw [eq_sub_of_add_eq' H.symm]
  ext i j
  by_cases E:i=j
  · subst j;simp
  · simp [Matrix.diagonal_apply_ne _ E,Matrix.one_apply,E]

theorem normal_invariants(d e:RealSix)(U:FourByFour)(hu:U∈Matrix.unitaryGroup (Fin 4) ℂ)
    (z:Two→ℝ)(form:transform U (charge d e)=skewForm z):
    z 0^2+z 1^2=2*massSum d e ∧ (z 0^2-massSum d e)^2=4*D d e:=by
  have E:=conjugate_centered d e U hu z form
  constructor
  · have H:=conjugate_trace U (centered d e) hu
    rw [E,centered_trace] at H
    have h:=congrArg Complex.re H
    norm_num [Matrix.trace,Matrix.diag_apply,Matrix.diagonal_apply_eq,skewDiag,Fin.sum_univ_four,
      pow_two,Complex.mul_re] at h
    push_cast at h
    nlinarith
  · have H:=conjugate_square U (centered d e) hu
    rw [centered_square,conjugate_scalar U hu,E,Matrix.diagonal_mul_diagonal] at H
    have V:=congrArg (fun M:FourByFour=>M 0 0) H
    norm_num [skewDiag] at V
    rw [pow_two]
    exact_mod_cast V

theorem skew_magnitudes(d e:RealSix)(U:FourByFour)(hu:U∈Matrix.unitaryGroup (Fin 4) ℂ)
    (z:Two→ℝ)(form:transform U (charge d e)=skewForm z)
    (hn:∀i,0≤z i)(hs:z 1≤z 0):
    z 0=sqrt (massSum d e+2*sqrt (D d e)) ∧
      z 1=sqrt (massSum d e-2*sqrt (D d e)):=by
  obtain ⟨A,B⟩:=normal_invariants d e U hu z form
  have Dn:=D_nonneg d e
  have hi:z 1^2≤z 0^2:=pow_le_pow_left₀ (hn 1) hs 2
  have H0:0≤z 0^2-massSum d e:=by linarith
  have E:z 0^2-massSum d e=2*sqrt (D d e):=by
    apply (sq_eq_sq₀ H0 (by positivity)).mp
    rw [B,mul_pow,sq_sqrt Dn];ring
  have E0:z 0^2=massSum d e+2*sqrt (D d e):=by linarith
  have E1:z 1^2=massSum d e-2*sqrt (D d e):=by linarith
  rw [←E0,←E1,sqrt_sq (hn 0),sqrt_sq (hn 1)]
  exact ⟨rfl,rfl⟩

#print axioms transformed_gram
#print axioms normal_invariants
#print axioms skew_magnitudes
end AdS5CFT4.Moduli.TwoCharge
