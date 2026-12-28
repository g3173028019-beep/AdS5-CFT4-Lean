import AdS5CFT4.Protected.MaxwellSourceMass
/-! Massive-vector source mass for each integer boundary dimension Δ≥3.
Unlike the scalar normalization the inversion tensor removes one
factor 1/Δ from the integrated profile. This is an independent
Euclidean Gaussian/radial calculation for every polarization. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.ProcaSource
open Real MeasureTheory Filter Set MaxwellSource
abbrev Idx:=MaxwellSource.Idx
def moment (k:ℕ)(i j:Idx)(u:E4):ℝ:=u i*u j*MaxwellSource.scalar (k+1) u
def normC(k:ℕ):ℝ:=(k:ℝ)*((k:ℝ)-2)/π^2
def profile (k:ℕ)(i j:Idx)(u:E4):ℝ:=normC k*(eta i j*MaxwellSource.scalar k u-2*moment k i j u)
lemma momentL1 {k:ℕ}(hk:2<(k:ℝ))(i j:Idx):Integrable (moment k i j):=by
 apply (scalarL1 k hk).mono' (by apply Measurable.aestronglyMeasurable;unfold moment MaxwellSource.scalar;fun_prop)
 filter_upwards with u
 have hi:|u i|≤‖u‖:=PiLp.norm_apply_le u i
 have hj:|u j|≤‖u‖:=PiLp.norm_apply_le u j
 have C:0<1+‖u‖^2:=by positivity
 unfold moment MaxwellSource.scalar
 rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (show 0≤((1+‖u‖^2)^(k+1))⁻¹ by positivity)]
 have H:=mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)
 calc _ ≤ (1+‖u‖^2)*((1+‖u‖^2)^(k+1))⁻¹:=mul_le_mul_of_nonneg_right (by nlinarith only [H]) (by positivity)
      _ = _ :=by rw [pow_succ];field_simp [C.ne'] <;>rw [pow_succ] <;>ring
private def flip (i:Idx):E4≃ₗᵢ[ℝ] E4:=LinearIsometryEquiv.piLpCongrRight 2 fun j=>if j=i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
private def swap (i j:Idx):E4≃ₗᵢ[ℝ] E4:=LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
private lemma same (f:E4→ℝ) (S:E4≃ₗᵢ[ℝ] E4):(∫ x,f (S x))=∫ x,f x:=
 S.measurePreserving.integral_comp S.toHomeomorph.measurableEmbedding f
lemma offdiag (k:ℕ){i j:Idx}(h:i≠j):(∫ x,moment k i j x)=0:=by
 have e (u:E4):moment k i j (flip i u)= -moment k i j u:=by
   have f1:flip i u i= -u i:=by simp [flip,←PiLp.toLp_apply]
   have f2:flip i u j=u j:=by simp [flip,h.symm,←PiLp.toLp_apply]
   unfold moment MaxwellSource.scalar;rw [f1,f2,(flip i).norm_map];ring
 have H:=same (moment k i j) (flip i);simp_rw [e] at H;rw [integral_neg] at H;linarith
lemma diag_eq (k:ℕ)(i j:Idx):(∫ u,moment k i i u)=∫ u,moment k j j u:=by
 have e (u:E4):moment k i i (swap i j u)=moment k j j u:=by
   have s:swap i j u i=u j:=by change u ((Equiv.swap i j).symm i)=u j;simp
   unfold moment MaxwellSource.scalar;rw [s,(swap i j).norm_map]
 have H:=same (moment k i i) (swap i j);simp_rw [e] at H;exact H.symm
lemma diag_mass {k:ℕ}(hk:2<(k:ℝ))(i:Idx):
 (∫ u:E4,moment k i i u)=π^2/(2*(k:ℝ)*((k:ℝ)-1)*((k:ℝ)-2)):=by
 have hk1:2<((k+1:ℕ):ℝ):=by push_cast;linarith
 have atU (u:E4):(∑ j:Idx,moment k j j u)=MaxwellSource.scalar k u-MaxwellSource.scalar (k+1) u:=by
   unfold moment;simp_rw [←Finset.sum_mul,←sq,←EuclideanSpace.real_norm_sq_eq]
   unfold MaxwellSource.scalar;rw [pow_succ];field_simp [show 0<1+‖u‖^2 by positivity] <;> ring
 have P:=integral_finsetSum Finset.univ (fun (j:Idx) _=>momentL1 hk j j)
 simp_rw [atU] at P
 rw [integral_sub (scalarL1 k hk) (scalarL1 _ hk1),radial_mass k hk,radial_mass _ hk1] at P
 have E (j:Idx):(∫ u,moment k j j u)=∫ u,moment k i i u:=diag_eq _ _ _
 simp_rw [E] at P;norm_num at P
 have pos:0<(k:ℝ):=by linarith
 have A:0<(k:ℝ)-1:=by linarith
 have B:0<(k:ℝ)-2:=by linarith
 rw [show (k:ℝ)+1-2=(k:ℝ)-1 by ring] at P
 field_simp [pos.ne',A.ne',B.ne'] at P ⊢
 nlinarith only [P]
lemma profileL1 {k:ℕ}(hk:2<(k:ℝ))(i j:Idx):Integrable (profile k i j):=
 ((((scalarL1 k hk).const_mul (eta i j)).sub ((momentL1 hk i j).const_mul 2)).const_mul (normC k))
theorem tensor_source_mass {k:ℕ}(hk:2<(k:ℝ))(i j:Idx):(∫ u,profile k i j u)=eta i j:=by
 unfold profile
 rw [integral_const_mul,integral_sub ((scalarL1 k hk).const_mul _) ((momentL1 hk i j).const_mul _),integral_const_mul,integral_const_mul,radial_mass k hk]
 by_cases h:i=j
 · subst j;rw [diag_mass hk];unfold eta normC;simp
   have pos:0<(k:ℝ):=by linarith
   have A:0<(k:ℝ)-1:=by linarith
   have B:0<(k:ℝ)-2:=by linarith
   field_simp [pi_ne_zero,pos.ne',A.ne',B.ne'] <;>ring
 · rw [offdiag k h];simp [eta,h]
end AdS5CFT4.Protected.Witten.ProcaSource
#print axioms AdS5CFT4.Protected.Witten.ProcaSource.tensor_source_mass
