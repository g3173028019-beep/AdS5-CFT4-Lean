import AdS5CFT4.Gauge.DilatinoExteriorEnergy
/-! Zero net flux does not directly imply a zero spinor at real
frequency: in the exact EF basis f|p|²=|q|². The true nonextremal
sqrt(r−H) integrable singularity supplies the missing endpoint
uniqueness. This rules out the whole selected real axis too. -/
noncomputable section
namespace AdS5CFT4.Gauge.DilatinoExterior
open Real Complex Set Filter
open AdS5CFT4.Moduli.Black (lapse)
open scoped Topology ComplexConjugate
theorem sq_norm(z:ℂ):sq z=‖z‖^2:=by
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply];unfold sq;ring
def B(L H m k e:ℝ):ℝ:=|m|+|e*k*L|/H
def c(L H:ℝ):ℝ:=Real.sqrt (2*H/L^2)
def rate(L H m k e:ℝ):ℝ:=2*B L H m k e/c L H
theorem B_nonneg{L H m k e:ℝ}(hh:0<H):0≤B L H m k e:=by unfold B;positivity
theorem c_pos{L H:ℝ}(hl:0<L)(hh:0<H):0<c L H:=by unfold c;positivity
theorem qd_bound{L H m k e:ℝ}{s:ℂ}(E:e^2=1)(M:Mode L H m k e s)
    (hh:0<H){r:ℝ}(hr:H<r):‖M.dq r‖≤B L H m k e*‖M.p r‖:=by
  have rp:=hh.trans hr
  rw [(rows E M hr).1,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real]
  unfold B
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_of_pos rp]
  exact add_le_add_right (div_le_div_of_nonneg_left (abs_nonneg _) hh hr.le) _
theorem radius_norm_bound{L H m k e:ℝ}{s:ℂ}(M:Mode L H m k e s)
    (hl:0<L)(hh:0<H){r:ℝ}(hr:H<r)(F:flux M r=0):
    c L H*Real.sqrt (r-H)*‖M.p r‖≤‖M.q r‖:=by
  have HF: lapse L H r*‖M.p r‖^2=‖M.q r‖^2:=by
    unfold flux at F;simp only [sq_norm] at F;linarith
  have U:=mul_le_mul_of_nonneg_right (lapse_lower hl hh hr) (_root_.sq_nonneg ‖M.p r‖)
  rw [HF] at U
  have A:(c L H*Real.sqrt (r-H)*‖M.p r‖)^2=(2*H/L^2)*(r-H)*‖M.p r‖^2:=by
    unfold c
    rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (sub_nonneg.mpr hr.le)]
  have N:0≤c L H*Real.sqrt (r-H)*‖M.p r‖:=mul_nonneg (mul_nonneg (c_pos hl hh).le (Real.sqrt_nonneg _)) (norm_nonneg _)
  nlinarith [show (c L H*Real.sqrt (r-H)*‖M.p r‖)^2≤‖M.q r‖^2 by rw [A];exact U,norm_nonneg (M.q r)]
theorem qsq_deriv_bound{L H m k e:ℝ}{s:ℂ}(E:e^2=1)(M:Mode L H m k e s)
    (hl:0<L)(hh:0<H){r:ℝ}(hr:H<r)(F:flux M r=0):
    2*(M.q r).re*(M.dq r).re+2*(M.q r).im*(M.dq r).im≤
      rate L H m k e/Real.sqrt (r-H)*sq (M.q r):=by
  have N:=radius_norm_bound M hl hh hr F
  have P:‖M.p r‖≤‖M.q r‖/(c L H*Real.sqrt (r-H)):=
    (le_div_iff₀ (mul_pos (c_pos hl hh) (sqrt_pos.mpr (sub_pos.mpr hr)))).mpr (by simpa [mul_comm] using N)
  have K:=qd_bound E M hh hr
  have C: (conj (M.q r)*M.dq r).re≤‖M.q r‖*‖M.dq r‖:=by
    simpa [norm_mul] using Complex.re_le_norm (conj (M.q r)*M.dq r)
  have Z:(2*(M.q r).re*(M.dq r).re+2*(M.q r).im*(M.dq r).im)=
      2*(conj (M.q r)*M.dq r).re:=by simp [mul_re,conj_re,conj_im];ring
  rw [Z]
  calc
    _≤2*(‖M.q r‖*‖M.dq r‖):=by linarith
    _≤2*(‖M.q r‖*(B L H m k e*‖M.p r‖)):=by gcongr
    _≤2*(‖M.q r‖*(B L H m k e*(‖M.q r‖/(c L H*Real.sqrt (r-H))))):=by
      have B0:=B_nonneg (L:=L) (m:=m) (k:=k) (e:=e) hh
      gcongr
    _=_:=by unfold rate;rw [sq_norm];ring
def weighted{L H m k e:ℝ}{s:ℂ}(M:Mode L H m k e s)(r:ℝ):ℝ:=
  Real.exp (-2*rate L H m k e*Real.sqrt (r-H))*sq (M.q r)
theorem weighted_jet{L H m k e:ℝ}{s:ℂ}(M:Mode L H m k e s){r:ℝ}(hr:H<r):
    HasDerivAt (weighted M)
      (Real.exp (-2*rate L H m k e*Real.sqrt (r-H))*
       ((2*(M.q r).re*(M.dq r).re+2*(M.q r).im*(M.dq r).im)-
        (rate L H m k e/Real.sqrt (r-H))*sq (M.q r))) r:=by
  have S:=(((hasDerivAt_id' r).sub_const H).sqrt (sub_pos.mpr hr).ne')
  have J:=((S.const_mul (-2*rate L H m k e)).exp.mul (sq_jet (M.jq r hr)))
  unfold weighted
  apply J.congr_deriv
  field_simp [(sqrt_pos.mpr (sub_pos.mpr hr)).ne'] <;>ring
theorem no_real_or_growing{L H m k e:ℝ}{s:ℂ}(E:e^2=1)(M:Mode L H m k e s)
    (hl:0<L)(hh:0<H)(hs:0≤s.re)(U:UVData M)(D:HorizonData M):
    ∀r>H,M.p r=0∧M.q r=0:=by
  obtain ⟨QH,F⟩:=zero_flux E M hl hh hs U D
  have A:AntitoneOn (weighted M) (Set.Ioi H):=by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _) (fun r hr=>(weighted_jet M hr).continuousAt.continuousWithinAt)
    · intro r hr;rw [isOpen_Ioi.interior_eq] at hr;exact (weighted_jet M hr).differentiableAt.differentiableWithinAt
    · intro r hr;rw [isOpen_Ioi.interior_eq] at hr;rw [(weighted_jet M hr).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr (qsq_deriv_bound E M hl hh hr (F r hr)))
  have V:Tendsto (weighted M) (𝓝[>] H) (𝓝 0):=by
    have C:Continuous (fun r:ℝ=>Real.exp (-2*rate L H m k e*Real.sqrt (r-H))):=by fun_prop
    have T:=(C.continuousAt (x:=H)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi H))
    have U:=sq_cont.continuousAt.tendsto.comp D.qLim
    unfold weighted
    simpa [QH,sq,Function.comp_def] using T.mul U
  intro r hr
  have Z:weighted M r≤0:=by
    apply ge_of_tendsto V
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds hr)] with x hx hxr
    exact A hx hr hxr.le
  have Q:sq (M.q r)=0:=by
    unfold weighted at Z
    exact le_antisymm (nonpos_of_mul_nonpos_right Z (exp_pos _)) (sq_nonneg _)
  have P:=F r hr;unfold flux at P;rw [Q,sub_zero] at P
  exact ⟨sq_zero ((mul_eq_zero.mp P).resolve_left (lapse_pos hl hh hr).ne'),sq_zero Q⟩
#print axioms qsq_deriv_bound
#print axioms no_real_or_growing
end AdS5CFT4.Gauge.DilatinoExterior
