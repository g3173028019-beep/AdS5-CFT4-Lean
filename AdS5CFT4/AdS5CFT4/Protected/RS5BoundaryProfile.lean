import AdS5CFT4.Protected.RS5SourceRecovery
import AdS5CFT4.Protected.RS5ActualKernel

/-! True position-space massless gravitino profile and exact source
rescaling. Tangent vector indices i,j range over four boundary
directions; the coframe radial numerator Γ₀ acts on the negative
source chirality. The finite spinor matrix response is not a scalar
propagator. Physical kinetic normalization remains a separate input. -/
noncomputable section
namespace AdS5CFT4.Protected.RS5.Source
open AdS5CFT4.Protected.Witten AdS5CFT4.SUSY.SchurKK Matrix Finset Filter Real MeasureTheory
open scoped BigOperators Topology
def Y(z:ℝ)(u:E4):R5:=Fin.cases z u
def profileEntry(z:ℝ)(u:E4)(i j:Fin 4)(m n:Spin):ℂ:=
  -(normalizer:ℂ) * (scalarH (Y z u):ℂ) * S (CX (Y z u)) m n *
     (de i.succ j.succ-2*CX (Y z u) i.succ*CX (Y z u) j.succ/Q (CX (Y z u)))
lemma Y_read(z:ℝ)(u:E4):Y z u 0=z∧∀i:Fin 4,Y z u i.succ=u i:=⟨rfl,fun _=>rfl⟩
lemma q_split(z:ℝ)(u:E4):q (Y z u)=z^2+‖u‖^2:=by
  rw [q,Fin.sum_univ_succ,EuclideanSpace.real_norm_sq_eq]
  rfl
lemma slash_split(z:ℝ)(u:E4):S (CX (Y z u))=(z:ℂ) • Γ 0+∑k:Fin 4,(u k:ℂ) • Γ k.succ:=by
  rw [S,Fin.sum_univ_succ];rfl
lemma profile_of_B(z:ℝ)(u:E4)(w:VS)(h0:w 0=0)(i:Fin 4)(m:Spin):
    -(normalizer:ℂ)*actualB (Y z u) w i.succ m=
      ∑j:Fin 4,∑n:Spin,profileEntry z u i j m n*w j.succ n:=by
  let X:=CX (Y z u)
  have E:invVector X w i.succ=∑j:Fin 4,(de i.succ j.succ-2*X i.succ*X j.succ/Q X) • w j.succ:=by
    unfold invVector dotSource
    rw [Fin.sum_univ_succ,h0,smul_zero,zero_add]
    simp only [sub_smul,sum_sub_distrib,smul_smul]
    have D:(∑j:Fin 4,de i.succ j.succ • w j.succ)=w i.succ:=by
      rw [sum_eq_single i]
      · simp [de]
      · intro j hj H;simp [de,Ne.symm H]
      · simp
    rw [D]
    congr 1
    simp_rw [show ∀j:Fin 4,2*X i.succ*X j.succ/Q X=(2*X i.succ/Q X)*X j.succ from fun j=>by ring,←smul_smul,←smul_sum]
  unfold actualB B
  change -(normalizer:ℂ)*((scalarH (Y z u):ℂ) • (S X *ᵥinvVector X w i.succ)) m=_
  rw [E,Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct]
  simp_rw [mul_sum]
  apply sum_congr rfl;intro j hj
  apply sum_congr rfl;intro n hn;unfold profileEntry X;ring
def refl(z:ℝ)(u:E4)(i j:Fin 4):ℝ:=MaxwellSource.eta i j-2*u i*u j/(z^2+‖u‖^2)
lemma profile_factor(z:ℝ)(u:E4)(i j:Fin 4)(m n:Spin):
    profileEntry z u i j m n=-(normalizer:ℂ)*((scalarH (Y z u)*refl z u i j:ℝ):ℂ)*S (CX (Y z u)) m n:=by
  unfold profileEntry refl
  rw [q_real,q_split]
  simp only [CX,Fin.cases_succ,Y,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_pow,Complex.ofReal_add]
  by_cases H:i=j <;>simp [de,MaxwellSource.eta,H] <;>ring
lemma radial_dilation(z:ℝ)(hz:0<z)(u:E4)(i j:Fin 4):
    z^(-(1/2:ℝ))*(scalarH (Y z u)*refl z u i j)*z=z⁻¹^4*even i j (z⁻¹ • u):=by
  have A:0<z^2+‖u‖^2:=by positivity
  have D:1+(z⁻¹*‖u‖)^2=(z^2+‖u‖^2)/z^2:=by field_simp [hz.ne'] <;>ring
  have E:z^(-(1/2:ℝ))*z^(7/2:ℝ)=z^3:=by rw [←Real.rpow_add hz];norm_num
  unfold scalarH refl even ProcaSource.moment MaxwellSource.scalar
  simp only [Y_read,q_split,PiLp.smul_apply,smul_eq_mul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hz).le]
  rw [D,show z^(-(1/2:ℝ))*(z^(7/2:ℝ)/(z^2+‖u‖^2)^4*(MaxwellSource.eta i j-2*u i*u j/(z^2+‖u‖^2)))*z=
    (z^(-(1/2:ℝ))*z^(7/2:ℝ))/(z^2+‖u‖^2)^4*(MaxwellSource.eta i j-2*u i*u j/(z^2+‖u‖^2))*z by ring,E]
  simp only [div_pow,inv_div]
  field_simp [A.ne',hz.ne'] <;>ring
lemma slash_dilation(z:ℝ)(hz:0<z)(u:E4):
    S (CX (Y z u))=(z:ℂ) • S (CX (Y 1 (z⁻¹ • u))):=by
  rw [slash_split,slash_split,smul_add,smul_smul,smul_sum]
  simp only [Complex.ofReal_one,mul_one,PiLp.smul_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_inv,smul_smul]
  have Z:(z:ℂ)≠0:=by exact_mod_cast hz.ne'
  simp [←mul_assoc,mul_inv_cancel₀ Z]
lemma original_dilation(z:ℝ)(hz:0<z)(u:E4)(i j:Fin 4)(m n:Spin):
    ((z^(-(1/2:ℝ)):ℝ):ℂ)*profileEntry z u i j m n=
       ((z⁻¹^4:ℝ):ℂ)*(-(normalizer:ℂ))*
       ((Γ 0 m n)*(even i j (z⁻¹ • u):ℂ)+
           ∑k:Fin 4,Γ k.succ m n*(odd k i j (z⁻¹ • u):ℂ)):=by
  rw [profile_factor,slash_dilation z hz,Matrix.smul_apply,smul_eq_mul]
  rw [show ((z^(-(1/2:ℝ)):ℝ):ℂ)*((-(normalizer:ℂ))*((scalarH (Y z u)*refl z u i j:ℝ):ℂ)*
    ((z:ℂ)*S (CX (Y 1 (z⁻¹ • u))) m n))=-(normalizer:ℂ)*((z^(-(1/2:ℝ))*(scalarH (Y z u)*refl z u i j)*z:ℝ):ℂ)*S (CX (Y 1 (z⁻¹ • u))) m n by push_cast;ring]
  rw [radial_dilation z hz]
  rw [slash_split]
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_one,one_mul,Matrix.sum_apply,Complex.ofReal_mul,odd]
  have E:(∑k:Fin 4,Γ k.succ m n*((z⁻¹ • u) k:ℂ)*(even i j (z⁻¹ • u):ℂ))=
     (∑k:Fin 4,((z⁻¹ • u) k:ℂ)*Γ k.succ m n)*(even i j (z⁻¹ • u):ℂ):=by
    rw [sum_mul];apply sum_congr rfl;intro k hk;ring
  have F:(∑k:Fin 4,Γ k.succ m n*(((z⁻¹ • u) k:ℂ)*(even i j (z⁻¹ • u):ℂ)))=
      (∑k:Fin 4,((z⁻¹ • u) k:ℂ)*Γ k.succ m n)*(even i j (z⁻¹ • u):ℂ):=by
    rw [←E];apply sum_congr rfl;intro k hk;ring
  rw [F];ring
def responseShape(z:ℝ)(u:E4)(i j:Fin 4)(m n:Spin):ℂ:=
  -(normalizer:ℂ)*((refl z u i j/(z^2+‖u‖^2)^4:ℝ):ℂ)*S (CX (Y z u)) m n
lemma response_cont {u:E4}(hu:u≠0)(i j:Fin 4)(m n:Spin):Continuous (fun z=>responseShape z u i j m n):=by
  have H(z:ℝ):z^2+‖u‖^2≠0:=(add_pos_of_nonneg_of_pos (sq_nonneg z) (sq_pos_of_pos (norm_pos_iff.mpr hu))).ne'
  unfold responseShape refl
  simp_rw [slash_split,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply]
  fun_prop (disch:=first | exact fun z=>H z | exact fun z=>pow_ne_zero _ (H z))
lemma rescale_response(z:ℝ)(hz:0<z)(u:E4)(i j:Fin 4)(m n:Spin):
    ((z^(-(7/2:ℝ)):ℝ):ℂ)*profileEntry z u i j m n=responseShape z u i j m n:=by
  have E:z^(-(7/2:ℝ))*z^(7/2:ℝ)=1:=by rw [←Real.rpow_add hz];norm_num
  rw [profile_factor]
  unfold scalarH responseShape
  rw [(Y_read z u).1,q_split]
  have F:((z^(-(7/2:ℝ)):ℝ):ℂ)*((z^(7/2:ℝ):ℝ):ℂ)=1:=by exact_mod_cast E
  push_cast
  calc _=-(normalizer:ℂ)*(((z^(-(7/2:ℝ)):ℝ):ℂ)*((z^(7/2:ℝ):ℝ):ℂ))*(refl z u i j:ℂ)/((z:ℂ)^2+(‖u‖:ℂ)^2)^4*S (CX (Y z u)) m n:=by ring
       _=_:=by rw [F,mul_one];ring
/-- Absolute separated field response in the unit Dirichlet source
convention: slash numerator × inversion tensor on the boundary. -/
theorem actual_separated_response{u:E4}(hu:u≠0)(i j:Fin 4)(m n:Spin):
    Tendsto (fun z=>((z^(-(7/2:ℝ)):ℝ):ℂ)*profileEntry z u i j m n) (𝓝[>] 0)
    (𝓝 (-(normalizer:ℂ)*((MaxwellSource.eta i j-2*u i*u j/‖u‖^2:ℝ):ℂ)*(∑k:Fin 4,(u k:ℂ)*Γ k.succ m n)/(‖u‖:ℂ)^8)):=by
  have E:responseShape 0 u i j m n=-(normalizer:ℂ)*((MaxwellSource.eta i j-2*u i*u j/‖u‖^2:ℝ):ℂ)*(∑k:Fin 4,(u k:ℂ)*Γ k.succ m n)/(‖u‖:ℂ)^8:=by
    unfold responseShape refl
    rw [slash_split]
    simp only [zero_pow (by decide: (2:ℕ)≠0),zero_add,Complex.ofReal_zero,zero_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_div,Complex.ofReal_pow,←pow_mul]
    norm_num;ring
  rw [←E]
  apply ((response_cont hu i j m n).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (rescale_response z hz u i j m n).symm
#print axioms profile_of_B
#print axioms radial_dilation
#print axioms original_dilation
#print axioms actual_separated_response
end AdS5CFT4.Protected.RS5.Source
