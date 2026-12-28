import AdS5CFT4.Moduli.EqualRHopfCharge
import Mathlib.Analysis.SpecialFunctions.Complex.Log
/-! Quantization of actual Hopf eigencharges follows from the real
periodic circle, not from assigning an abstract Cartan integer.
Nonzero homogeneous polynomials also have a nonzero true unit
sphere evaluation. -/
noncomputable section
namespace AdS5CFT4.Moduli.EqualR.HopfWave
open Complex Real MvPolynomial Finset Set
open scoped BigOperators

theorem real_value_nonzero(p:P)(pn:p≠0):∃x:V,evalReal p x≠0:=by
  by_contra nh
  push_neg at nh
  apply pn
  apply MvPolynomial.funext_set (fun _:Axis=>Set.range Complex.ofReal)
    (fun _=>Set.infinite_range_of_injective Complex.ofReal_injective)
  intro z hz
  have h(i:Axis):z i∈Set.range Complex.ofReal:=hz i (Set.mem_univ i)
  choose v hv using h
  have e:z=castV v:=by funext i;exact (hv i).symm
  rw [e,map_zero]
  exact nh v

private theorem radial_form(v:V):∃(r:ℝ)(x:V),dot x x=1 ∧ v=r • x:=by
  have A:0≤dot v v:=by
    unfold dot
    exact sum_nonneg (fun i _=>mul_self_nonneg (v i))
  by_cases h:dot v v=0
  · have z(i:Axis):v i=0:=by
      have le:v i*v i≤dot v v:=by unfold dot;exact single_le_sum (fun j hj=>mul_self_nonneg (v j)) (mem_univ i)
      rw [h] at le
      nlinarith
    let x:V:=fun i=>if i=0 then 1 else 0
    have hx:dot x x=1:=by simp [dot,x]
    refine ⟨0,x,hx,?_⟩
    funext i;simp [z i]
  · let r:=Real.sqrt (dot v v)
    have rp:0<r:=Real.sqrt_pos.2 (lt_of_le_of_ne A (Ne.symm h))
    have rsq:r^2=dot v v:=Real.sq_sqrt A
    let x:V:=fun i=>v i/r
    have hx:dot x x=1:=by
      calc
        dot x x=dot v v/r^2:=by
          unfold dot x
          rw [Finset.sum_div]
          apply sum_congr rfl
          intro i hi
          rw [div_mul_div_comm,pow_two]
        _=1:=by rw [←rsq];exact div_self (pow_ne_zero _ rp.ne')
    refine ⟨r,x,hx,?_⟩
    funext i
    change v i=r*(v i/r)
    field_simp [rp.ne']

theorem sphere_value_nonzero(p:P)(k:ℕ)(hp:p.IsHomogeneous k)(pn:p≠0):
    ∃x:V,dot x x=1 ∧ evalReal p x≠0:=by
  obtain ⟨v,hv⟩:=real_value_nonzero p pn
  obtain ⟨r,x,hx,e⟩:=radial_form v
  refine ⟨x,hx,?_⟩
  intro z
  apply hv
  rw [e,evalReal]
  have scale:castV (r • x)=(r:ℂ) • castV x:=by funext i;simp [castV]
  rw [scale,hp.eval_smul]
  change _*evalReal p x=0
  rw [z,mul_zero]

theorem rotate_period(x:V):rotate x (2*Real.pi)=x:=by
  funext i;simp [rotate,Real.cos_two_pi,Real.sin_two_pi]

theorem physical_integer_charge(p:P)(pn:p≠0)(m:ℝ)(eig:chargeOp p=C (m:ℂ)*p):
    ∃j:ℤ,m=(j:ℝ):=by
  obtain ⟨x,nx⟩:=real_value_nonzero p pn
  let f:ℝ→ℂ:=fun t=>Complex.exp (-I*(m:ℂ)*(t:ℂ))*evalReal p (rotate x t)
  have h(t:ℝ):HasDerivAt f 0 t:=by
    have aux:HasDerivAt (fun s:ℝ=>-I*(m:ℂ)*(s:ℂ)) (-I*(m:ℂ)) t:=by
      simpa using ((hasDerivAt_id t).ofReal_comp.const_mul (-I*(m:ℂ)))
    apply (aux.cexp.fun_mul (physical_charge_eigenwave p m eig x t)).congr_deriv
    ring
  have c:=is_const_of_deriv_eq_zero (fun t=>(h t).differentiableAt)
    (fun t=>(h t).deriv) (2*Real.pi) 0
  change Complex.exp (-I*(m:ℂ)*((2*Real.pi:ℝ):ℂ))*evalReal p (rotate x (2*Real.pi))=
    Complex.exp (-I*(m:ℂ)*(0:ℂ))*evalReal p (rotate x 0) at c
  rw [rotate_period,rotate_zero,mul_zero,Complex.exp_zero] at c
  have e:Complex.exp (-I*(m:ℂ)*((2*Real.pi:ℝ):ℂ))=1:=mul_right_cancel₀ nx c
  obtain ⟨n,hn⟩:=Complex.exp_eq_one_iff.mp e
  have re:=congrArg Complex.im hn
  simp [Complex.mul_im,Complex.mul_re] at re
  have z:(m+(n:ℝ))*(2*Real.pi)=0:=by linarith
  have z0: m+(n:ℝ)=0:=(mul_eq_zero.mp z).resolve_right (by positivity)
  refine ⟨-n,?_⟩
  push_cast
  linarith

#print axioms sphere_value_nonzero
#print axioms physical_integer_charge
end AdS5CFT4.Moduli.EqualR.HopfWave
