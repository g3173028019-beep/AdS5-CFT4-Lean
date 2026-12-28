import AdS5CFT4.Protected.GlobalTwoFormCoexactMode
/-! Genuine UV response and nonzero polarization for every
selected angular degree. Origin powers alone are explicitly
not used as a proof of Cartesian tensor smoothness. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalTwoForm.Coexact
open Real Complex Finset Filter Set
open scoped Topology Quaternion
open AdS5CFT4.Protected.GlobalTwoForm (sin_positive cos_positive bScale)
open AdS5CFT4.Protected.KK.ThreeForm (Slot)

lemma read_slot(Y:Fin 3→ℂ)(f g h:ℂ):twoAll Y f g h (ss 0)=Y 0*h:=by
 unfold twoAll twoAlong
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
 change
  Y 0*(if ss 0=ts 0 then f else if ss 0=rs 0 then g else if ss 0=ss 0 then (sg 0:ℂ)*h else 0)+
   (Y 1*(if ss 0=ts 1 then f else if ss 0=rs 1 then g else if ss 0=ss 1 then (sg 1:ℂ)*h else 0)+
    Y 2*(if ss 0=ts 2 then f else if ss 0=rs 2 then g else if ss 0=ss 2 then (sg 2:ℂ)*h else 0))=_
 simp [show ss 0≠ts 0 by decide,show ss 0≠rs 0 by decide,
    show ss 0≠ts 1 by decide,show ss 0≠rs 1 by decide,show ss 0≠ss 1 by decide,
    show ss 0≠ts 2 by decide,show ss 0≠rs 2 by decide,show ss 0≠ss 2 by decide,sg]

theorem nonzero_higher(n m:ℕ)(t r:ℝ)(A:0 < r)(B:r < Real.pi/2):
 field n m t r 1 (ss 0)≠0:=by
 unfold field
 rw [read_slot,original_seed_nonzero,one_mul]
 unfold modeH H
 have L:0<radial (n+2) m r:=by unfold radial;positivity [sin_positive r A B,cos_positive r A B]
 exact mul_ne_zero (Complex.exp_ne_zero _) (by exact_mod_cast L.ne')

theorem endpoint_scaling(p m:ℕ)(r:ℝ)(P:0 < p)(A:0 < r)(B:r < Real.pi/2):
 H p m r/(Real.cos r:ℂ)^m=(Real.sin r:ℂ)^p ∧
 G p m r/(Real.cos r:ℂ)^(m+1)= -(Real.sin r:ℂ)^(p-1) ∧
 H p m r/(Real.sin r:ℂ)^p=(Real.cos r:ℂ)^m ∧
 G p m r/(Real.sin r:ℂ)^(p-1)= -(Real.cos r:ℂ)^(m+1):=by
 obtain ⟨j,rfl⟩:∃j,p=j+1:=⟨p-1,by omega⟩
 have N:(Real.sin r:ℂ)≠0:=by exact_mod_cast (sin_positive r A B).ne'
 have K:(Real.cos r:ℂ)≠0:=by exact_mod_cast (cos_positive r A B).ne'
 unfold H G radial bScale
 push_cast
 simp only [←Complex.ofReal_sin,←Complex.ofReal_cos,Nat.add_one_sub_one,pow_succ]
 constructor
 · field_simp [N,K] <;>ring
 constructor
 · field_simp [N,K] <;>ring
 constructor
 · field_simp [N,K] <;>ring
 · field_simp [N,K] <;>ring

theorem actual_uv_response(p m:ℕ)(P:0 < p):
 Tendsto (fun r=>H p m r/(Real.cos r:ℂ)^m) (𝓝[Ioo 0 (Real.pi/2)] (Real.pi/2)) (𝓝 1) ∧
 Tendsto (fun r=>G p m r/(Real.cos r:ℂ)^(m+1)) (𝓝[Ioo 0 (Real.pi/2)] (Real.pi/2)) (𝓝 (-1)):=by
 have N:Continuous (fun r:ℝ=>(Real.sin r:ℂ)^p):=by fun_prop
 have L:Continuous (fun r:ℝ=> -(Real.sin r:ℂ)^(p-1)):=by fun_prop
 have H1:Tendsto (fun r:ℝ=>(Real.sin r:ℂ)^p) (𝓝[Ioo 0 (Real.pi/2)] (Real.pi/2)) (𝓝 1):=by
   simpa only [ContinuousWithinAt,Real.sin_pi_div_two,Complex.ofReal_one,one_pow] using (N.continuousAt (x:=Real.pi/2)).continuousWithinAt (s:=Ioo 0 (Real.pi/2))
 have H2:Tendsto (fun r:ℝ=> -(Real.sin r:ℂ)^(p-1)) (𝓝[Ioo 0 (Real.pi/2)] (Real.pi/2)) (𝓝 (-1)):=by
   simpa only [ContinuousWithinAt,Real.sin_pi_div_two,Complex.ofReal_one,one_pow] using (L.continuousAt (x:=Real.pi/2)).continuousWithinAt (s:=Ioo 0 (Real.pi/2))
 constructor
 · apply H1.congr'
   filter_upwards [self_mem_nhdsWithin] with r hr
   exact (endpoint_scaling p m r P hr.1 hr.2).1.symm
 · apply H2.congr'
   filter_upwards [self_mem_nhdsWithin] with r hr
   exact (endpoint_scaling p m r P hr.1 hr.2).2.1.symm

#print axioms nonzero_higher
#print axioms endpoint_scaling
#print axioms actual_uv_response
end AdS5CFT4.Protected.GlobalTwoForm.Coexact
