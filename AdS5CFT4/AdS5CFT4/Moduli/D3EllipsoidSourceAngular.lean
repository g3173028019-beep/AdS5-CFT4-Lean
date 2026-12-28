import AdS5CFT4.Moduli.D3EllipsoidSourceVolume
/-! Polar integration in real four-space: the original ellipsoidal
unit volume equals a true angular integral of the inverse quadratic
form squared. The determinant identity fixes its normalization. -/
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid.Source4
open Real Set Finset MeasureTheory Metric
open scoped ENNReal

def ellCut(b:A4)(z:S3×Ioi (0:ℝ)):ℝ≥0∞:=
  if z.2.val^2*quad b z.1.val<1 then 1 else 0
theorem ellCut_meas(b:A4):Measurable (ellCut b):=by
  unfold ellCut
  exact measurable_const.piecewise
    (measurableSet_lt
      ((measurable_subtype_coe.comp measurable_snd).pow_const 2 |>.mul
      ((quad_continuous b).measurable.comp (measurable_subtype_coe.comp measurable_fst)))
      measurable_const) measurable_const

theorem radial_cut {b:A4}(bp:∀i,0<b i)(u:S3):
    (∫⁻r:Ioi (0:ℝ),ellCut b (u,r) ∂Measure.volumeIoiPow 3)=
      ENNReal.ofReal ((quad b u.val)⁻¹^2/4):=by
  have q:=quad_pos_sphere bp u
  let R:Ioi (0:ℝ):=⟨(sqrt (quad b u.val))⁻¹,inv_pos.mpr (sqrt_pos.2 q)⟩
  have H(r:Ioi (0:ℝ)):r.val^2*quad b u.val<1 ↔ r<R:=by
    change r.val^2*quad b u.val<1 ↔ r.val < (sqrt (quad b u.val))⁻¹
    have s:=sqrt_pos.2 q
    rw [←one_div,lt_div_iff₀ s]
    conv_lhs => rw [←sq_sqrt q.le,←mul_pow]
    constructor <;>intro h <;>nlinarith [mul_pos r.property s]
  have P:(fun r:Ioi (0:ℝ)=>ellCut b (u,r))=(Iio R).indicator (fun _=>1):=by
    funext r;unfold ellCut;dsimp only
    by_cases h:r<R <;>simp [H,h]
  rw [P,lintegral_indicator measurableSet_Iio,lintegral_const,one_mul,Measure.restrict_apply_univ,Measure.volumeIoiPow_apply_Iio]
  congr 1
  change ((sqrt (quad b u.val))⁻¹)^(3+1)/(3+1:ℝ)=(quad b u.val)⁻¹^2/4
  calc _=(((sqrt (quad b u.val))⁻¹)^2)^2/4:=by ring
       _=_:=by rw [inv_pow,sq_sqrt q.le]

theorem polar_ell_volume {b:A4}(bp:∀i,0<b i):
    volume (ellBall b)=∫⁻u:S3,ENNReal.ofReal ((quad b u.val)⁻¹^2/4) ∂area:=by
  let e:=homeomorphUnitSphereProd E4
  let f:E4→ℝ≥0∞:=(ellBall b).indicator (fun _=>1)
  have P(z:S3×Ioi (0:ℝ)):f (e.symm z).val=ellCut b z:=by
    change f ((homeomorphUnitSphereProd E4).symm z).val=_
    rw [homeomorphUnitSphereProd_symm_apply_coe]
    simp only [f,ellBall,Set.indicator,mem_setOf_eq,quad_smul,ellCut]
  calc
    _=∫⁻x:E4,f x:=by
      rw [show f=(ellBall b).indicator (fun _=>1) by rfl,lintegral_indicator (ellBall_meas b),
        lintegral_const,one_mul,Measure.restrict_apply_univ]
    _=∫⁻x:({0}ᶜ:Set E4),f x.val ∂volume.comap Subtype.val:=by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl,restrict_compl_singleton]
    _=∫⁻z,ellCut b z ∂area.prod (Measure.volumeIoiPow 3):=by
      have H:=(volume:Measure E4).measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
        e.measurableEmbedding (fun z=>f (e.symm z).val)
      simpa only [e,Homeomorph.symm_apply_apply,P,area,show Module.finrank ℝ E4=4 by simp [E4],
        show (4:ℕ)-1=3 by decide] using H
    _=_:=by
      rw [lintegral_prod _ (ellCut_meas b).aemeasurable]
      simp_rw [radial_cut bp]

theorem angular_inverse_norm {b:A4}(bp:∀i,0<b i):
    (∫⁻u:S3,ENNReal.ofReal ((quad b u.val)⁻¹^2) ∂weight)=ENNReal.ofReal (rootProduct b)⁻¹:=by
  have Q:=polar_ell_volume bp
  rw [ellipsoid_volume bp] at Q
  have E(u:S3):ENNReal.ofReal ((quad b u.val)⁻¹^2/4)=
      ENNReal.ofReal (1/4)*ENNReal.ofReal ((quad b u.val)⁻¹^2):=by
    rw [←ENNReal.ofReal_mul (by norm_num:0≤(1/4:ℝ))]
    congr 1;ring
  simp_rw [E] at Q
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at Q
  have H: (∫⁻u:S3,ENNReal.ofReal ((quad b u.val)⁻¹^2) ∂area)=
      ENNReal.ofReal (rootProduct b)⁻¹*ENNReal.ofReal (2*π^2):=by
    apply (ENNReal.mul_left_inj (by norm_num:ENNReal.ofReal (1/4:ℝ)≠0) ENNReal.ofReal_ne_top).mp
    rw [mul_comm (∫⁻u:S3,ENNReal.ofReal ((quad b u.val)⁻¹^2) ∂area),←Q,mul_assoc]
    rw [←ENNReal.ofReal_mul (by positivity:0≤2*π^2)]
    congr 2 <;>ring
  rw [weight,lintegral_smul_measure,H,smul_eq_mul]
  have H2:2*π^2≠0:=by positivity
  rw [mul_left_comm,←ENNReal.ofReal_mul (by positivity:0≤1/(2*π^2)),one_div,inv_mul_cancel₀ H2,ENNReal.ofReal_one,mul_one]

#print axioms polar_ell_volume
#print axioms angular_inverse_norm
end AdS5CFT4.Moduli.Ellipsoid.Source4
