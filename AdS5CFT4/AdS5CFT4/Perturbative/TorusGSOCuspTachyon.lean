import AdS5CFT4.Perturbative.TorusGSOCuspTheta
import AdS5CFT4.Perturbative.TorusGSOModularDensity

/-! Single, actual unprojected NS-even chiral ground term
(O8 including the eight transverse bosons). This is a diagnostic
of the type-0 rather than supersymmetric type-II projection,
not a claim about the convergence of a full type-0 vacuum. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GSO
open Complex Filter Topology Function

def cuspArg(y:ℝ):ℂ:=(y:ℂ)*I
def etaProduct(q:ℂ):ℂ:=∏' n : ℕ, (1-q^(n+1))

theorem cuspArg_im(y:ℝ):(cuspArg y).im=y:=by simp [cuspArg,mul_im]

theorem etaProduct_zero:etaProduct 0=1:=by simp [etaProduct]

theorem etaProduct_cont : ContinuousAt etaProduct 0:=by
  have D:=ModularForm.differentiableOn_tprod_one_sub_pow
  unfold etaProduct
  exact (D.differentiableAt (Metric.ball_mem_nhds 0 zero_lt_one)).continuousAt

theorem etaQ_cusp_eq(y:ℝ):Periodic.qParam 1 (cuspArg y)=(Real.exp (-2*Real.pi*y):ℂ):=by
  unfold Periodic.qParam cuspArg
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring_nf
  rw [I_sq]
  ring

theorem etaQ_cusp:Tendsto (fun y=>Periodic.qParam 1 (cuspArg y)) atTop (𝓝 0):=by
  have H:Tendsto (fun y:ℝ=>Real.exp ((-2*Real.pi)*y)) atTop (𝓝 0):=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (by nlinarith [Real.pi_pos] :(-2*Real.pi)<0)).mpr tendsto_id)
  have E := Complex.continuous_ofReal.continuousAt.tendsto.comp H
  simp only [Function.comp_def,Complex.ofReal_zero] at E
  simp_rw [etaQ_cusp_eq]
  exact E

theorem etaProduct_cusp:
    Tendsto (fun y=>etaProduct (Periodic.qParam 1 (cuspArg y))) atTop (𝓝 1):=by
  simpa only [etaProduct_zero,Function.comp_def] using etaProduct_cont.tendsto.comp etaQ_cusp

def OevenChiral(τ:ℂ):ℂ:=(block3 τ+block4 τ)/2

theorem eta_prefactor_twelve(τ:ℂ):
    (Periodic.qParam 24 τ)^12=cexp ((Real.pi:ℂ)*I*τ):=by
  unfold Periodic.qParam
  rw [←Complex.exp_natCast_mul]
  push_cast
  congr 1
  ring

theorem O_scaled {τ:ℂ}(h:0<τ.im):
    cexp ((Real.pi:ℂ)*I*τ)*OevenChiral τ =
    (theta3 τ^4+theta4 τ^4)/(2*etaProduct (Periodic.qParam 1 τ)^12):=by
  unfold OevenChiral block3 block4
  have H:ModularForm.eta τ=Periodic.qParam 24 τ*etaProduct (Periodic.qParam 1 τ):=rfl
  rw [H,mul_pow,eta_prefactor_twelve]
  have E:=Complex.exp_ne_zero ((Real.pi:ℂ)*I*τ)
  have P:etaProduct (Periodic.qParam 1 τ)≠0:=by
    intro HP
    have H0:ModularForm.eta τ=0:=by rw [H,HP,mul_zero]
    exact ModularForm.eta_ne_zero h H0
  field_simp [E,P]

/-- q^(1/2) OevenChiral(iy)→1: the selected unprojected
NS-even leading term is q^(−1/2). Its closed string product
with the right-moving counterpart is the type-0B tachyon term. -/
theorem O_tachyon_leading :
    Tendsto (fun y=>cexp ((Real.pi:ℂ)*I*cuspArg y)*OevenChiral (cuspArg y)) atTop (𝓝 1):=by
  have H3:= (theta3_cusp cuspArg_im).pow 4
  have H4:= (theta4_cusp cuspArg_im).pow 4
  have P:=etaProduct_cusp.pow 12
  have D:Tendsto (fun y=>2*(etaProduct (Periodic.qParam 1 (cuspArg y)))^12) atTop (𝓝 (2:ℂ)):=by
    simpa using P.const_mul 2
  have H:Tendsto (fun y=>(theta3 (cuspArg y)^4+theta4 (cuspArg y)^4)/
      (2*etaProduct (Periodic.qParam 1 (cuspArg y))^12)) atTop (𝓝 1):=by
    have X := (H3.add H4).div D (by norm_num:(2:ℂ)≠0)
    change Tendsto (fun y=>(theta3 (cuspArg y)^4+theta4 (cuspArg y)^4)/(2*etaProduct (Periodic.qParam 1 (cuspArg y))^12)) atTop (𝓝 ((1^4+1^4:ℂ)/2)) at X
    norm_num at X
    exact X
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  exact (O_scaled (show 0<(cuspArg y).im by rw [cuspArg_im];exact hy)).symm

#print axioms O_tachyon_leading
end AdS5CFT4.Perturbative.GSO
