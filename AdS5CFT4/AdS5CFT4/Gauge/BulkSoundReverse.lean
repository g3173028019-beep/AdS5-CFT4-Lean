import AdS5CFT4.Gauge.BulkSoundBianchi

/-! # Reverse, noncharacteristic Einstein sound reduction
The direct master equation tests only one combination of evolution rows.
Here the other three come from differentiating the original constraints.
We prove that the master and those true constraints force the untruncated
4-metric Einstein evolution. There is no real-frequency assumption. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound.Raw
open Complex Matrix Ix

def ePhys (w q u:ℂ) (s d:SJet):SJet :=
  ⟨2*E00 w q u s d noD/(u*(f u)^2),2*E01 w q u s d noD/(u*f u),
   2*E11 w q u s d noD/(u*f u),4*E22 w q u s d noD/(u*f u)⟩

private theorem physical_e {u:ℂ} (un:u≠0) (fnz:f u≠0) (w q:ℂ) (s d:SJet) :
    let e:=ePhys w q u s d
    E00 w q u s d e=0 ∧ E01 w q u s d e=0 ∧ E11 w q u s d e=0 ∧ E22 w q u s d e=0 := by
  dsimp only;refine ⟨?_,?_,?_,?_⟩ <;>
    simp [ePhys,noD,E00,E01,E11,E22] <;> field_simp [un,fnz] <;> ring

private theorem diff_rows {u w q:ℂ} (un:u≠0) (fnz:f u≠0) (dn:3*w^2+q^2*(u^2-3)≠0)
    (s d a b:SJet) (h:hc1 w q u s d a=hc1 w q u s d b)
    (t:tc1 w q u s d a=tc1 w q u s d b) (z:zc1 w q u s d a=zc1 w q u s d b)
    (m:master w q u (Z w q u s) (Z1 w q u s d) (Z2 w q u s d a)=
       master w q u (Z w q u s) (Z1 w q u s d) (Z2 w q u s d b)) :
    a=b := by
  have eq:(system w q u)*ᵥcomponents a=(system w q u)*ᵥcomponents b := by
    funext i;fin_cases i <;> simp [system,components,mulVec,dotProduct,Fin.sum_univ_four]
    · apply (mul_right_inj' (mul_ne_zero (by norm_num:(2:ℂ)≠0) fnz)).mp
      unfold hc1 at h;linear_combination h
    · apply (mul_right_inj' (mul_ne_zero (by norm_num:(2:ℂ)≠0) fnz)).mp
      unfold tc1 at t;linear_combination I*t
    · apply (mul_right_inj' (mul_ne_zero (by norm_num:(2:ℂ)≠0) fnz)).mp
      unfold zc1 at z;field_simp [fnz];linear_combination z
    · apply (mul_right_inj' (mul_ne_zero (mul_ne_zero un (pow_ne_zero 2 fnz)) dn)).mp
      unfold master Z2 Z1 Z soundZ at m;linear_combination m
  have dn':q^2*(u^2-3)+3*w^2≠0:=by rwa [add_comm]
  have det:(system w q u).det≠0:=by rw [det_actual fnz];exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr un) (pow_ne_zero _ dn')) (by norm_num)
  have v:=congrArg (fun x=>(system w q u)⁻¹ *ᵥ x) eq
  simp only [mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr det),one_mulVec] at v
  exact congrArg pack v

/-- All four tangential original Einstein equations and the radial-radial
equation follow from the three constraints, their derivatives and Z's ODE. -/
theorem original_evolution {u w q:ℂ} (un:u≠0) (fnz:f u≠0) (dn:3*w^2+q^2*(u^2-3)≠0)
    {s d e:SJet} (h:Ec w q u s d=0) (t:E0r w q u s d=0) (z:E1r w q u s d=0)
    (h1:hc1 w q u s d e=0) (t1:tc1 w q u s d e=0) (z1:zc1 w q u s d e=0)
    (m:master w q u (Z w q u s) (Z1 w q u s d) (Z2 w q u s d e)=0) :
    ein w q u s d e Ix.t Ix.t=0 ∧ ein w q u s d e Ix.t Ix.z=0 ∧
    ein w q u s d e Ix.z Ix.z=0 ∧ ein w q u s d e Ix.x Ix.x=0 ∧ Euu w q u s d e=0 := by
  let a:=ePhys w q u s d
  obtain ⟨A,B,C,D⟩:=physical_e un fnz w q s d
  have U:Euu w q u s d a=0:=by unfold Euu;simp [a,h,A,C,D]
  have H:hc1 w q u s d a=0:=by rw [propagated_h un fnz];simp [h,t,z,U,a,A,C,D]
  have T:tc1 w q u s d a=0:=by rw [propagated_t un fnz];simp [t,U,a,A,B,C,D]
  have Z0:zc1 w q u s d a=0:=by rw [propagated_z un fnz];simp [z,U,a,A,B,C,D]
  have M:master w q u (Z w q u s) (Z1 w q u s d) (Z2 w q u s d a)=0:=by
    rw [offShell_master un fnz,tt_row un fnz,tz_row un fnz,zz_row un fnz,xx_row un fnz,tr_row un fnz,zr_row un fnz]
    simp [a,A,B,C,D,t,z]
  rw [diff_rows un fnz dn s d e a (h1.trans H.symm) (t1.trans T.symm) (z1.trans Z0.symm) (m.trans M.symm)]
  rw [tt_row un fnz,tz_row un fnz,zz_row un fnz,xx_row un fnz];exact ⟨A,B,C,D,U⟩

#print axioms original_evolution
end AdS5CFT4.Gauge.BulkSound.Raw
