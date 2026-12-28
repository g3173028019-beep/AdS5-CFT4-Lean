import AdS5CFT4.Gauge.STUTensorMode
import AdS5CFT4.Gauge.STUTensorNormalization
import AdS5CFT4.Gauge.MagneticWaveFlux
/-! Homogeneous charged shear ingoing absorptive current of the actual
compact mode. Conservation holds at nonzero frequency before taking
UV or Kubo limit. The normalization uses the original EH shear
variation rather than assigning a massless scalar action by analogy. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUTensor
open Real Complex Set Filter AdS5CFT4.Moduli.STU ShearVolterra
open AdS5CFT4.Gauge.MagneticShear.Compact
open scoped Topology ComplexConjugate Interval

private theorem real_flux_derivative {a κ ω:ℝ} {w f p:ℂ} (E:(a:ℂ)*w=freq ω*((κ:ℂ)*f-p)):
    (conj w*(freq ω*p)+conj f*(freq ω*(-((κ:ℂ)*w)))).im=0:=by
  have eq:freq ω*p=freq ω*(κ:ℂ)*f-(a:ℂ)*w:=by linear_combination E
  rw [eq];simp [freq,mul_im,mul_re];ring

theorem actual_current_jet {Q:Charge}{L h ω y:ℝ}(lp:0<L)(hp:0<h)(qp:∀i,0≤Q i)
    (th:0<2+s1 Q h-s3 Q h)(yp:0<y)(yl:y<1)
    (small:Near (coeff Q L h lp hp qp th) (freq ω)):
    HasDerivAt (current (coeff Q L h lp hp qp th) ω) 0 y:=by
  let C:=coeff Q L h lp hp qp th
  let s:=freq ω
  have d:=modeD C s y
  have p:=momD C s yp yl.le
  rw [actual_weighted_integrand lp hp qp th yp yl.le] at p
  have cd:HasDerivAt (fun t=>conj (mode C s t)) (conj (wf C s y)) y:=
    conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y d
  apply (imCLM.hasFDerivAt.comp_hasDerivAt y (cd.fun_mul (p.const_mul s))).congr_deriv
  apply real_flux_derivative (a:=y^2/h*Pflux Q L h (h/y))
  simpa only [ofReal_mul,ofReal_div,ofReal_pow] using actual_charged_constitutive lp hp qp th yp yl small

theorem actual_flux_constant {Q:Charge}{L h ω y:ℝ}(lp:0<L)(hp:0<h)(qp:∀i,0≤Q i)
    (th:0<2+s1 Q h-s3 Q h)(yp:0<y)(yl:y≤1)
    (small:Near (coeff Q L h lp hp qp th) (freq ω)):
    current (coeff Q L h lp hp qp th) ω y= -ω*area Q L h:=by
  let C:=coeff Q L h lp hp qp th
  let s:=freq ω
  have all:∀t∈Icc y 1,ContinuousAt (current C ω) t:=by
    intro t ht
    exact Complex.continuous_im.continuousAt.comp ((continuous_conj.continuousAt.comp (modeD C s t).continuousAt).mul
      (continuousAt_const.mul (momD C s (yp.trans_le ht.1) ht.2).continuousAt))
  have E:=constant_of_has_deriv_right_zero (a:=y) (b:=1) (f:=current C ω)
    (fun t ht=>(all t ht).continuousWithinAt)
    (fun t ht=>(actual_current_jet lp hp qp th (yp.trans_le ht.1) ht.2 small).hasDerivWithinAt)
  rw [←E 1 ⟨yl,le_rfl⟩,current,mode_hor,mom_hor]
  have M:C.M (1:unitInterval)=area Q L h:=by
    change massC Q L h 1=area Q L h
    simpa using actual_mass_compact (Q:=Q) lp hp qp (y:=(1:ℝ)) zero_lt_one
  rw [M];simp [freq,mul_im,mul_re]

def retarded(G ω ct:ℝ)(C:MagneticShear.Compact.Coeff)(y:ℝ):ℂ:=
  ((1/(16*π*G):ℝ):ℂ)*(freq ω*mom C (freq ω) y/mode C (freq ω) y)+(ct:ℂ)

theorem actual_cutoff_Kubo {Q:Charge}{L h G ω y:ℝ}(lp:0<L)(hp:0<h)(gp:0<G)(qp:∀i,0≤Q i)
    (th:0<2+s1 Q h-s3 Q h)(yp:0<y)(yl:y≤1)(wn:ω≠0)
    (small:Near (coeff Q L h lp hp qp th) (freq ω))(ct:ℝ):
    let C:=coeff Q L h lp hp qp th;
    -(retarded G ω ct C y).im/ω=area Q L h/(16*π*G*normSq (mode C (freq ω) y)):=by
  intro C
  have E:=actual_flux_constant lp hp qp th yp yl small
  have T:((freq ω*mom C (freq ω) y)/mode C (freq ω) y).im=
    (conj (mode C (freq ω) y)*(freq ω*mom C (freq ω) y)).im/normSq (mode C (freq ω) y):=by
    rw [div_im];simp [mul_im];ring
  rw [retarded,add_im,mul_im]
  simp only [ofReal_im,ofReal_re,zero_mul,add_zero]
  rw [T]
  change -(1/(16*π*G)*(current C ω y/normSq (mode C (freq ω) y)))/ω=_
  rw [E]
  have N:mode C (freq ω) y≠0:=by
    intro he
    have en: -ω*area Q L h≠0:=mul_ne_zero (neg_ne_zero.mpr wn) (by unfold area;positivity [root_pos Q h])
    apply en
    rw [←E,current,he];simp
  field_simp [wn,gp.ne',pi_ne_zero,(normSq_pos.mpr N).ne'] <;>ring

theorem ordered_Kubo {Q:Charge}{L h G:ℝ}(lp:0<L)(hp:0<h)(gp:0<G)(qp:∀i,0≤Q i)
    (th:0<2+s1 Q h-s3 Q h)(ct:ℝ→ℝ→ℝ):
    let C:=coeff Q L h lp hp qp th
    limUnder (𝓝[>] (0:ℝ)) (fun ω=>limUnder (𝓝[>] (0:ℝ)) (fun y=>
      -(retarded G ω (ct ω y) C y).im/ω))=area Q L h/(16*π*G):=by
  intro C
  have H:Tendsto (fun ω:ℝ=>freq ω) (𝓝[>] 0) (𝓝 0):=by
    unfold freq;simpa using ((Complex.continuous_ofReal.continuousAt (x:=0)).tendsto.const_mul (-Complex.I)).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have T:=((Complex.continuous_normSq.tendsto (1:ℂ)).comp ((mode_uv C).comp H))
  have V:Tendsto (fun ω=>area Q L h/(16*π*G*normSq (mode C (freq ω) 0))) (𝓝[>] 0)
      (𝓝 (area Q L h/(16*π*G))):=by
    have D:16*π*G*(1:ℝ)≠0:=by positivity
    simpa [Pi.div_apply,Function.comp_def] using! (tendsto_const_nhds (x:=area Q L h)).div (T.const_mul (16*π*G)) (by simpa using D)
  apply Tendsto.limUnder_eq
  apply V.congr'
  filter_upwards [self_mem_nhdsWithin,H.eventually (eventually_near C),((mode_uv C).comp H).eventually_ne one_ne_zero] with ω (wp:0<ω) small nz
  have W:Tendsto (fun y=>mode C (freq ω) y) (𝓝[>] (0:ℝ)) (𝓝 (mode C (freq ω) 0)):=
    (modeD C (freq ω) 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have nz':mode C (freq ω) 0≠0:=nz
  have D:16*π*G*normSq (mode C (freq ω) 0)≠0:=by positivity [normSq_pos.mpr nz']
  have E: Tendsto (fun y=>area Q L h/(16*π*G*normSq (mode C (freq ω) y))) (𝓝[>] (0:ℝ))
        (𝓝 (area Q L h/(16*π*G*normSq (mode C (freq ω) 0)))):=
    tendsto_const_nhds.div (((Complex.continuous_normSq.tendsto _).comp W).const_mul _) D
  symm
  apply Tendsto.limUnder_eq
  apply E.congr'
  have near:∀ᶠ y:ℝ in 𝓝[>] (0:ℝ),y<1:=(eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,near] with y (yp:0<y) yl
  exact (actual_cutoff_Kubo lp hp gp qp th yp yl.le wp.ne' small (ct ω y)).symm

theorem physical_eta_over_s {Q:Charge}{L h G:ℝ}(lp:0<L)(hp:0<h)(gp:0<G)(qp:∀i,0≤Q i)
    (th:0<2+s1 Q h-s3 Q h)(ct:ℝ→ℝ→ℝ):
    let C:=coeff Q L h lp hp qp th
    (limUnder (𝓝[>] (0:ℝ)) (fun ω=>limUnder (𝓝[>] (0:ℝ)) (fun y=>
      -(retarded G ω (ct ω y) C y).im/ω)))/(sqrt (xEF Q L h^3)/(4*G))=1/(4*π):=by
  dsimp only
  rw [ordered_Kubo lp hp gp qp th ct]
  exact horizon_absorption_ratio lp hp gp qp
#print axioms actual_flux_constant
#print axioms ordered_Kubo
#print axioms physical_eta_over_s
end AdS5CFT4.Gauge.STUTensor
