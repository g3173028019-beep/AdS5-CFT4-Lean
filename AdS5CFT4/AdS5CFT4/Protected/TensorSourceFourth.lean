import AdS5CFT4.Protected.TensorSourceRotation
/-! Actual mixed fourth power-law moment for tensor source normalization.
The SO(4)-invariant coordinate measure is used throughout; the fourth
moment identity comes from the checked 45° reflection and permutations. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.TensorSource
open Real MeasureTheory Filter MaxwellSource ProcaSource
def four(n:ℕ)(i j k l:Idx)(u:E4):ℝ:=u i*u j*u k*u l*MaxwellSource.scalar (n+2) u
lemma fourL1 {n:ℕ}(h:2<(n:ℝ))(i j k l:Idx):Integrable (four n i j k l):=by
 apply (MaxwellSource.scalarL1 n h).mono' (by apply Measurable.aestronglyMeasurable;unfold four MaxwellSource.scalar;fun_prop)
 filter_upwards with u
 have H:0<1+‖u‖^2:=by positivity
 have A:=mul_le_mul (PiLp.norm_apply_le u i) (PiLp.norm_apply_le u j) (norm_nonneg _) (norm_nonneg _)
 have B:=mul_le_mul (PiLp.norm_apply_le u k) (PiLp.norm_apply_le u l) (norm_nonneg _) (norm_nonneg _)
 have C:=mul_le_mul A B (by positivity) (by positivity : 0≤‖u‖*‖u‖)
 simp only [Real.norm_eq_abs] at C
 have D:|u i| *|u j| *|u k| *|u l|≤(1+‖u‖^2)^2:=by
    nlinarith only [C, sq_nonneg ‖u‖]
 unfold four MaxwellSource.scalar
 rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (show 0≤((1+‖u‖^2)^(n+2))⁻¹ by positivity)]
 calc _≤(1+‖u‖^2)^2*((1+‖u‖^2)^(n+2))⁻¹:=mul_le_mul_of_nonneg_right D (by positivity)
      _=_:=by rw [pow_add];field_simp [H.ne'] <;>ring
private def swap(i j:Idx):E4≃ₗᵢ[ℝ] E4:=LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
private def flip(i:Idx):E4≃ₗᵢ[ℝ] E4:=LinearIsometryEquiv.piLpCongrRight 2 fun j=>if j=i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
private lemma same (f:E4→ℝ)(S:E4≃ₗᵢ[ℝ] E4):(∫u,f (S u))=∫u,f u:=
 S.measurePreserving.integral_comp S.toHomeomorph.measurableEmbedding f
private lemma odd₁(n:ℕ):(∫u,four n 0 0 0 1 u)=0:=by
 have e (u:E4):four n 0 0 0 1 (flip 1 u)= -four n 0 0 0 1 u:=by
   have h0:flip 1 u 0=u 0:=by simp [flip,←PiLp.toLp_apply]
   have h1:flip 1 u 1= -u 1:=by simp [flip,←PiLp.toLp_apply]
   unfold four MaxwellSource.scalar;rw [h0,h1,(flip 1).norm_map];ring
 have H:=same (four n 0 0 0 1) (flip 1);simp_rw [e] at H;rw [integral_neg] at H;linarith
private lemma odd₂(n:ℕ):(∫u,four n 0 1 1 1 u)=0:=by
 have e (u:E4):four n 0 1 1 1 (flip 0 u)= -four n 0 1 1 1 u:=by
   have h0:flip 0 u 0= -u 0:=by simp [flip,←PiLp.toLp_apply]
   have h1:flip 0 u 1=u 1:=by simp [flip,←PiLp.toLp_apply]
   unfold four MaxwellSource.scalar;rw [h0,h1,(flip 0).norm_map];ring
 have H:=same (four n 0 1 1 1) (flip 0);simp_rw [e] at H;rw [integral_neg] at H;linarith
lemma diag_eq(n:ℕ):(∫u,four n 0 0 0 0 u)=∫u,four n 1 1 1 1 u:=by
 have e (u:E4):four n 0 0 0 0 (swap 0 1 u)=four n 1 1 1 1 u:=by
   have a:swap 0 1 u 0=u 1:=by change u ((Equiv.swap (0:Idx) 1).symm 0)=u 1;simp
   unfold four MaxwellSource.scalar;rw [a,(swap 0 1).norm_map]
 have H:=same (four n 0 0 0 0) (swap 0 1);simp_rw [e] at H;exact H.symm
lemma off_eq(n:ℕ)(j:Idx)(h:j≠0):(∫u,four n 0 0 j j u)=∫u,four n 0 0 1 1 u:=by
 have e (u:E4):four n 0 0 1 1 (swap 1 j u)=four n 0 0 j j u:=by
   have a:swap 1 j u 0=u 0:=by change u ((Equiv.swap (1:Idx) j).symm 0)=u 0;simp [h,Ne.symm h,Equiv.swap_apply_of_ne_of_ne]
   have b:swap 1 j u 1=u j:=by change u ((Equiv.swap (1:Idx) j).symm 1)=u j;simp
   unfold four MaxwellSource.scalar;rw [a,b,(swap 1 j).norm_map]
 have H:=same (four n 0 0 1 1) (swap 1 j);simp_rw [e] at H;exact H
theorem diag_three{n:ℕ}(h:2<(n:ℝ)):
 (∫u,four n 0 0 0 0 u)=3*(∫u,four n 0 0 1 1 u):=by
 have H:=rotation_mass (four n 0 0 0 0)
 have E(u:E4):four n 0 0 0 0 (rotate u)=
  (1/4:ℝ)*((((four n 0 0 0 0 u+4*four n 0 0 0 1 u)+6*four n 0 0 1 1 u)+4*four n 0 1 1 1 u)+four n 1 1 1 1 u):=by
   unfold four MaxwellSource.scalar
   rw [(rotate_read u).1,show ‖rotate u‖=‖u‖ from rot.norm_map u]
   have Q:q^4=4:=by rw [show (4:ℕ)=2*2 by rfl,pow_mul,q_sq];norm_num
   field_simp [q_pos.ne']
   ring_nf;rw [Q];ring
 simp_rw [E] at H;rw [integral_const_mul] at H
 have A:=fourL1 h 0 0 0 0
 have B:Integrable (fun u=>4*four n 0 0 0 1 u):=(fourL1 h 0 0 0 1).const_mul _
 have C:Integrable (fun u=>6*four n 0 0 1 1 u):=(fourL1 h 0 0 1 1).const_mul _
 have D:Integrable (fun u=>4*four n 0 1 1 1 u):=(fourL1 h 0 1 1 1).const_mul _
 have AB:Integrable (fun u=>four n 0 0 0 0 u+4*four n 0 0 0 1 u):=A.add B
 have ABC:Integrable (fun u=>(four n 0 0 0 0 u+4*four n 0 0 0 1 u)+6*four n 0 0 1 1 u):=AB.add C
 have ABCD:Integrable (fun u=>((four n 0 0 0 0 u+4*four n 0 0 0 1 u)+6*four n 0 0 1 1 u)+4*four n 0 1 1 1 u):=ABC.add D
 rw [integral_add ABCD (fourL1 h 1 1 1 1),integral_add ABC D,integral_add AB C,integral_add A B,integral_const_mul,integral_const_mul,integral_const_mul,odd₁,odd₂,←diag_eq] at H
 linarith
theorem fourth_cross{n:ℕ}(h:2<(n:ℝ)):
 (∫u,four n 0 0 1 1 u)=π^2/(4*(n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)*((n:ℝ)+1)):=by
 have hp:2<((n+1:ℕ):ℝ):=by push_cast;linarith
 have M(u:E4):(∑ j:Idx,four n 0 0 j j u)=
    ProcaSource.moment n 0 0 u-ProcaSource.moment (n+1) 0 0 u:=by
   unfold four ProcaSource.moment MaxwellSource.scalar
   simp_rw [←Finset.sum_mul,←sq]
   have E:(∑j:Idx,u 0^2*u j^2)=u 0^2*‖u‖^2:=by rw [←Finset.mul_sum,←EuclideanSpace.real_norm_sq_eq]
   simp_rw [show ∀ j:Idx,u 0^2*u j*u j=u 0^2*u j^2 by intro;ring]
   rw [E,pow_add _ n 2,pow_add _ n 1]
   have D:0<1+‖u‖^2:=by positivity
   field_simp [D.ne'] <;>ring
 have P:=integral_finsetSum Finset.univ (fun (j:Idx) _=>fourL1 h 0 0 j j)
 simp_rw [M] at P
 rw [integral_sub (ProcaSource.momentL1 h 0 0) (ProcaSource.momentL1 hp 0 0),
     ProcaSource.diag_mass h,ProcaSource.diag_mass hp,Fin.sum_univ_four,diag_three h,off_eq n 2 (by decide),off_eq n 3 (by decide)] at P
 push_cast at P
 simp only [show (n:ℝ)+1-2=(n:ℝ)-1 by ring,show (n:ℝ)+1-1=(n:ℝ) by ring] at P
 have a:0<(n:ℝ):=by linarith
 have b:0<(n:ℝ)-1:=by linarith
 have c:0<(n:ℝ)-2:=by linarith
 have e:0<(n:ℝ)+1:=by linarith
 field_simp [a.ne',b.ne',c.ne',e.ne'] at P ⊢
 nlinarith only [P]
end AdS5CFT4.Protected.Witten.TensorSource
#print axioms AdS5CFT4.Protected.Witten.TensorSource.fourth_cross
