import AdS5CFT4.Protected.DilatinoNonlocalCore
import AdS5CFT4.Protected.DilatinoSourceMoments

/-! Genuine all-n nonlocal spinor source/response from the original
field and measured profile. The even/odd spinor matrix shape is
independently normalized, not inferred from the larger indicial root.
For source chirality s the actual source coefficient is s Γ0,
identity on that eigenspace. Both selected IIB dilatino signs follow. -/
noncomputable section
namespace AdS5CFT4.Protected.Dilatino
open AdS5CFT4.Protected.Witten AdS5CFT4.Protected.RS5 AdS5CFT4.SUSY.SchurKK Matrix Finset Real MeasureTheory Filter
open scoped BigOperators Topology
abbrev Point:=RS5.Source.Y
def entry(n:ℕ)(s:ℂ)(z:ℝ)(u:E4)(m j:Spin):ℂ:=s*(Cn n:ℂ)*(density n (Point z u):ℂ)*S (CX (Point z u)) m j
lemma entry_of_field(n:ℕ)(s:ℂ)(z:ℝ)(u:E4)(w:V)(m:Spin):
    s*(Cn n:ℂ)*spinKernel n (Point z u) w m=∑j:Spin,entry n s z u m j*w j:=by
  unfold spinKernel entry
  simp only [Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct]
  simp_rw [mul_sum];apply sum_congr rfl;intro j hj;ring
lemma source_weight(n:ℕ){z:ℝ}(hz:0<z):z^(Delta n-4)*z^(Delta n)*z=(z^2)^n*z⁻¹^4:=by
  calc z^(Delta n-4)*z^(Delta n)*z=z^(Delta n-4)*z^(Delta n)*z^(1:ℝ):=by rw [rpow_one]
       _=z^(Delta n-4+Delta n+1):=by rw [←rpow_add hz,←rpow_add hz]
       _=z^(2*(n:ℝ)+(-4)):=by congr 1;unfold Delta;ring
       _=z^(2*(n:ℝ))*z^(-4:ℝ):=rpow_add hz _ _
       _=_:=by rw [Real.rpow_mul hz.le,Real.rpow_two,Real.rpow_natCast,Real.rpow_neg hz.le];norm_num [←inv_pow]
lemma density_dilation(n:ℕ){z:ℝ}(hz:0<z)(u:E4):z^(Delta n-4)*density n (Point z u)*z=z⁻¹^4*MaxwellSource.scalar n (z⁻¹ • u):=by
  have A:0<z^2+‖u‖^2:=by positivity
  have D:1+(z⁻¹*‖u‖)^2=(z^2+‖u‖^2)/z^2:=by field_simp [hz.ne'] <;>ring
  unfold density MaxwellSource.scalar Point
  rw [(RS5.Source.Y_read z u).1,RS5.Source.q_split,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hz).le,D]
  rw [show z^(Delta n-4)*(z^(Delta n)/(z^2+‖u‖^2)^n)*z=(z^(Delta n-4)*z^(Delta n)*z)/(z^2+‖u‖^2)^n by ring,source_weight n hz]
  rw [div_pow,inv_div];ring
lemma actual_entry_dilation(n:ℕ)(s:ℂ){z:ℝ}(hz:0<z)(u:E4)(m j:Spin):
    ((z^(Delta n-4):ℝ):ℂ)*entry n s z u m j=((z⁻¹^4:ℝ):ℂ)*shape n s m j (z⁻¹ • u):=by
  unfold entry shape
  rw [RS5.Source.slash_dilation z hz,Matrix.smul_apply,smul_eq_mul]
  rw [show ((z^(Delta n-4):ℝ):ℂ)*(s*(Cn n:ℂ)*(density n (Point z u):ℂ)*((z:ℂ)*S (CX (Point 1 (z⁻¹ • u))) m j))=
    s*(Cn n:ℂ)*((z^(Delta n-4)*density n (Point z u)*z:ℝ):ℂ)*S (CX (Point 1 (z⁻¹ • u))) m j by push_cast;ring]
  rw [density_dilation n hz,RS5.Source.slash_split]
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_one,one_mul,Matrix.sum_apply,Complex.ofReal_mul,oddRadial]
  have A:(∑k:Fin 4,Γ k.succ m j*((Cn n:ℂ)*(((z⁻¹ • u) k:ℝ):ℂ)*(MaxwellSource.scalar n (z⁻¹ • u):ℂ)))=
     (∑k:Fin 4,((z⁻¹ • u) k:ℂ)*Γ k.succ m j)*(Cn n:ℂ)*(MaxwellSource.scalar n (z⁻¹ • u):ℂ):=by
    simp_rw [sum_mul];apply sum_congr rfl;intro k hk;ring
  have E:(∑k:Fin 4,Γ k.succ m j*((Cn n:ℂ)*((((z⁻¹ • u) k:ℝ):ℂ)*(MaxwellSource.scalar n (z⁻¹ • u):ℂ))))=
     (∑k:Fin 4,((z⁻¹ • u) k:ℂ)*Γ k.succ m j)*(Cn n:ℂ)*(MaxwellSource.scalar n (z⁻¹ • u):ℂ):=by
    rw [←A];apply sum_congr rfl;intro k hk;ring
  rw [E];ring
/-- Actual normalized spinor matrix Dirichlet source, tested against
all bounded continuous real source profiles. -/
theorem actual_spin_source{n:ℕ}(hn:3<(n:ℝ))(s:ℂ)(m j:Spin)(x:E4){f:E4→ℝ}(hf:Continuous f){M:ℝ}(bd:∀u,‖f u‖≤M):
  Tendsto (fun z:ℝ=>∫a:E4,((z^(Delta n-4):ℝ):ℂ)*entry n s z (x-a) m j*(f a:ℂ)) (𝓝[>] 0)
    (𝓝 (s*Γ 0 m j*(f x:ℂ))):=by
  have H:=complex_shape_source (shape_L1 hn s m j) x hf bd
  rw [actual_shape_mass hn] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp_rw [actual_entry_dilation n s hz]
lemma actual_source_identity(s:ℂ)(hs:s^2=1)(w:V)(hc:Γ 0 *ᵥw=s • w):s • (Γ 0 *ᵥw)=w:=by
  rw [hc,smul_smul,←pow_two,hs,one_smul]
def resp(n:ℕ)(s:ℂ)(z:ℝ)(u:E4)(m j:Spin):ℂ:=s*(Cn n:ℂ)/((z^2+‖u‖^2)^n:ℝ)*S (CX (Point z u)) m j
lemma resp_cont(n:ℕ)(s:ℂ){u:E4}(hu:u≠0)(m j:Spin):Continuous (fun z=>resp n s z u m j):=by
  have H(z:ℝ):z^2+‖u‖^2≠0:=(add_pos_of_nonneg_of_pos (sq_nonneg z) (sq_pos_of_pos (norm_pos_iff.mpr hu))).ne'
  have D:Continuous (fun z:ℝ=>((z^2+‖u‖^2)^n:ℝ)):=by fun_prop
  have C:Continuous (fun z:ℝ=>(((z^2+‖u‖^2)^n:ℝ):ℂ)):=Complex.continuous_ofReal.comp D
  have Z(z:ℝ):(((z^2+‖u‖^2)^n:ℝ):ℂ)≠0:=by exact_mod_cast pow_ne_zero n (H z)
  have S':Continuous (fun z:ℝ=>S (CX (Point z u)) m j):=by
    simp_rw [RS5.Source.slash_split,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply]
    fun_prop
  exact (continuous_const.div C Z).mul S'
lemma actual_rescale(n:ℕ)(s:ℂ){z:ℝ}(hz:0<z)(u:E4)(m j:Spin):
    ((z^(-Delta n):ℝ):ℂ)*entry n s z u m j=resp n s z u m j:=by
  unfold entry density resp Point
  rw [(RS5.Source.Y_read z u).1,RS5.Source.q_split]
  have F:((z^(-Delta n):ℝ):ℂ)*((z^(Delta n):ℝ):ℂ)=1:=by
    exact_mod_cast (show z^(-Delta n)*z^(Delta n)=1 by rw [←rpow_add hz,neg_add_cancel,rpow_zero])
  push_cast
  calc _=s*(Cn n:ℂ)*(((z^(-Delta n):ℝ):ℂ)*((z^(Delta n):ℝ):ℂ))/((z:ℂ)^2+(‖u‖:ℂ)^2)^n*S (CX (Point z u)) m j:=by ring
       _=_:=by rw [F,mul_one] <;>ring
theorem actual_spin_response(n:ℕ)(s:ℂ){u:E4}(hu:u≠0)(m j:Spin):
    Tendsto (fun z=>((z^(-Delta n):ℝ):ℂ)*entry n s z u m j) (𝓝[>] 0)
      (𝓝 (s*(Cn n:ℂ)*(∑k:Fin 4,(u k:ℂ)*Γ k.succ m j)/(‖u‖:ℂ)^(2*n))) :=by
  have E:resp n s 0 u m j=s*(Cn n:ℂ)*(∑k:Fin 4,(u k:ℂ)*Γ k.succ m j)/(‖u‖:ℂ)^(2*n):=by
    unfold resp
    rw [RS5.Source.slash_split]
    simp only [zero_pow (by decide:(2:ℕ)≠0),zero_add,Complex.ofReal_zero,zero_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_pow,←pow_mul]
    norm_num;ring
  rw [←E]
  apply ((resp_cont n s hu m j).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (actual_rescale n s hz u m j).symm
#print axioms actual_entry_dilation
#print axioms actual_spin_source
#print axioms actual_spin_response
end AdS5CFT4.Protected.Dilatino
