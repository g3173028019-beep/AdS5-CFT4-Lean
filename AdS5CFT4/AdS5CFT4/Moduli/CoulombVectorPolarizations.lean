import AdS5CFT4.Moduli.CoulombVectorProca
/-! The physical massive kernel is exactly three-dimensional for
every real timelike on-shell momentum, without choosing a rest
frame or declaring an arbitrary three-state toy space. Its
Minkowski-induced norm is positive on nonzero physical vectors. -/
noncomputable section
namespace AdS5CFT4.Moduli.ScalarPhoton
open Real Finset
open scoped BigOperators
abbrev V3:=Fin 3→ℝ

theorem spatial_dot(p u:V4):
    mdot p u= -p 0*u 0+∑i:Fin 3,p i.succ*u i.succ:=by
  unfold mdot
  rw [Fin.sum_univ_succ]
  simp [eta]

theorem timelike_time_nonzero {M:ℝ}(Mp:0<M){p:V4}(mass:mdot p p= -M^2):
    p 0≠0:=by
  intro h
  have E:=spatial_dot p p
  rw [mass,h,neg_zero,zero_mul,zero_add] at E
  have N:0≤∑i:Fin 3,p i.succ*p i.succ:=sum_nonneg (fun i _=>mul_self_nonneg _)
  nlinarith

def dotLinear(p:V4):V4→ₗ[ℝ]ℝ where
  toFun u:=mdot p u
  map_add' u v:=dot_add_right u v p
  map_smul' a u:=dot_smul_right a p u

def polarizationSpace(p:V4):Submodule ℝ V4:=(dotLinear p).ker

def embedPol(p:V4)(w:V3):V4:=Fin.cases ((∑i:Fin 3,p i.succ*w i)/p 0) w

theorem embedPol_mem {p:V4}(pn:p 0≠0)(w:V3):embedPol p w∈polarizationSpace p:=by
  show mdot p (embedPol p w)=0
  rw [spatial_dot]
  simp only [embedPol,Fin.cases_zero,Fin.cases_succ]
  field_simp [pn] <;>ring

def physicalPolEquiv(p:V4)(pn:p 0≠0):V3≃ₗ[ℝ]polarizationSpace p where
  toFun w:=⟨embedPol p w,embedPol_mem pn w⟩
  invFun u:=fun i=>u.val i.succ
  left_inv w:=by funext i;simp [embedPol]
  right_inv u:=by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun i=>by simp [embedPol]) i
    have H:mdot p u.val=0:=u.property
    rw [spatial_dot] at H
    simp only [embedPol,Fin.cases_zero]
    apply (div_eq_iff pn).mpr
    linarith
  map_add' z w:=by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun i=>by simp [embedPol,Pi.add_apply]) i
    simp [embedPol,Pi.add_apply,mul_add,sum_add_distrib,add_div]
  map_smul' a z:=by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun i=>by simp [embedPol,Pi.smul_apply,smul_eq_mul]) i
    simp only [embedPol,Fin.cases_zero,Pi.smul_apply,smul_eq_mul]
    change (∑ j:Fin 3,p j.succ*(a*z j))/p 0=a*((∑j:Fin 3,p j.succ*z j)/p 0)
    rw [←mul_div_assoc,Finset.mul_sum]
    congr 1
    apply sum_congr rfl;intro j _;ring

theorem actual_three_polarizations {M:ℝ}(Mp:0<M){p:V4}(mass:mdot p p= -M^2):
    Module.finrank ℝ (polarizationSpace p)=3:=by
  have E:Module.finrank ℝ V3=Module.finrank ℝ (polarizationSpace p):=
    (physicalPolEquiv p (timelike_time_nonzero Mp mass)).finrank_eq
  simpa [V3] using E.symm

theorem physical_pol_is_kernel {M:ℝ}(Mp:0<M){p:V4}(mass:mdot p p= -M^2)(u:V4):
    u∈polarizationSpace p ↔ inverseKinetic M p u=0:=
  (actual_on_shell_kernel Mp mass u).symm

/-- For a genuine timelike p, any nonzero transverse polarization
has strictly positive Lorentz Gram norm. -/
theorem actual_physical_norm_positive {M:ℝ}(Mp:0<M){p u:V4}(mass:mdot p p= -M^2)
    (hp:mdot p u=0)(un:u≠0):0<mdot u u:=by
  let P:=∑i:Fin 3,(p i.succ)^2
  let U:=∑i:Fin 3,(u i.succ)^2
  let S:=∑i:Fin 3,p i.succ*u i.succ
  have pn:=timelike_time_nonzero Mp mass
  have CS:S^2≤P*U:=sum_mul_sq_le_sq_mul_sq _ _ _
  have Pid:p 0^2=P+M^2:=by
    have E:=spatial_dot p p
    rw [mass] at E
    unfold P
    simp only [pow_two]
    linarith
  have Sid:S=p 0*u 0:=by
    have E:=spatial_dot p u
    rw [hp] at E
    unfold S;linarith
  have Uid:mdot u u=U-u 0^2:=by
    rw [spatial_dot]
    unfold U
    simp only [pow_two]
    ring
  have Un:0≤U:=sum_nonneg (fun _ _=>sq_nonneg _)
  have Up:0<U:=by
    by_contra! h
    have Z:U=0:=le_antisymm h Un
    have Zs:∀i:Fin 3,u i.succ=0:=by
      intro i
      exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun i _=>sq_nonneg (u i.succ))).mp Z i (mem_univ _))
    have Z0:u 0=0:=by
      rw [show S=0 by unfold S;simp [Zs]] at Sid
      exact (mul_eq_zero.mp Sid.symm).resolve_left pn
    apply un
    funext i
    refine Fin.cases Z0 (fun i=>Zs i) i
  rw [Sid,mul_pow,show P=p 0^2-M^2 by linarith [Pid]] at CS
  have H:0<(p 0)^2*(U-u 0^2):=by nlinarith only [CS,mul_pos (sq_pos_of_pos Mp) Up]
  rw [Uid]
  exact pos_of_mul_pos_right H (sq_nonneg _)

#print axioms actual_three_polarizations
#print axioms physical_pol_is_kernel
#print axioms actual_physical_norm_positive
end AdS5CFT4.Moduli.ScalarPhoton
