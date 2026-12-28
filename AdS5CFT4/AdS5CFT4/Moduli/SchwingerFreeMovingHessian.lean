import AdS5CFT4.Moduli.SchwingerFreeMovingIntegral
/-! True moving-domain integral Hessian, within the regular
normal-graph family η=εf(u,θ). The boundary at u=U(ε,θ)
is required to satisfy the actual probe cutoff z=z0. Actual
∂u f=p and ∂θ f=sinh(u)q are the normal graph's jets;
continuity of q at the origin is the polar regularity condition.
Existence of every conceivable free-boundary graph family is
not needed for this second-variation readout. -/
noncomputable section
namespace AdS5CFT4.Moduli.SchwingerFree
open Real Set Filter MeasureTheory
open AdS5CFT4.Moduli.Schwinger (shc_cont)
open scoped Topology Interval

structure GraphFamily where
  F : ℝ×ℝ→ℝ
  P : ℝ×ℝ→ℝ
  Q : ℝ×ℝ→ℝ
  U : ℝ×ℝ→ℝ
  f_cont:Continuous F
  p_cont:Continuous P
  q_cont:Continuous Q
  u_cont:Continuous U

def boundaryHeight(g:GraphFamily)(e θ:ℝ):ℝ:=e*g.F (g.U (e,θ),θ)
def normalizedDensity(g:GraphFamily)(e θ t:ℝ):ℝ:=
  excess e t (g.F (t,θ)) (g.P (t,θ)) (g.Q (t,θ))
def rawIntegrand(g:GraphFamily)(C E rho e θ:ℝ):ℝ:=
  C*(∫t in (0:ℝ)..g.U (e,θ),
      areaDensity (e*g.F (t,θ)) t (e*g.P (t,θ)) (e*g.Q (t,θ)))-
    E/2*(r rho (boundaryHeight g e θ) (g.U (e,θ)))^2

def regIntegrand(g:GraphFamily)(C c e θ:ℝ):ℝ:=
  C*(∫t in (0:ℝ)..g.U (e,θ),normalizedDensity g e θ t)+
    boundaryExcess C c e (g.F (g.U (e,θ),θ))

def action(g:GraphFamily)(C E rho e:ℝ):ℝ:=
  ∫θ in (0:ℝ)..2*π,rawIntegrand g C E rho e θ
def regAction(g:GraphFamily)(C c e:ℝ):ℝ:=
  ∫θ in (0:ℝ)..2*π,regIntegrand g C c e θ

theorem continuous_normalized_density(g:GraphFamily):
    Continuous (fun v:(ℝ×ℝ)×ℝ=>normalizedDensity g v.1.1 v.1.2 v.2):=by
  unfold normalizedDensity
  apply excess_continuous.comp
  exact (continuous_fst.comp continuous_fst).prodMk
    (continuous_snd.prodMk ((g.f_cont.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).prodMk
      ((g.p_cont.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).prodMk
        (g.q_cont.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))))

theorem continuous_boundary_excess(g:GraphFamily)(C c:ℝ):
    Continuous (fun v:ℝ×ℝ=>boundaryExcess C c v.1 (g.F (g.U v,v.2))):=by
  let h:ℝ×ℝ→ℝ:=fun v=>g.F (g.U v,v.2)
  have H:Continuous h:=g.f_cont.comp (g.u_cont.prodMk continuous_snd)
  have K:Continuous (fun v:ℝ×ℝ=>v.1*h v):=continuous_fst.mul H
  have S:=shc_cont.comp K
  change Continuous (fun v:ℝ×ℝ=>boundaryExcess C c v.1 (h v))
  unfold boundaryExcess
  apply Continuous.div
  · exact ((((continuous_sinh.comp K).const_add c).const_mul (-C)).mul (H.pow 2)).mul (S.pow 2)
  · exact (continuous_cosh.comp K).mul ((continuous_cosh.comp K).add_const 1)
  · intro v
    exact mul_ne_zero (cosh_pos _).ne' (add_pos_of_pos_of_nonneg (cosh_pos _) zero_le_one).ne'

theorem continuous_reg(g:GraphFamily)(C c:ℝ):
    Continuous (fun v:ℝ×ℝ=>regIntegrand g C c v.1 v.2):=by
  unfold regIntegrand
  exact ((continuous_moving_integral _ (continuous_normalized_density g) g.U g.u_cont).const_mul C).add
    (continuous_boundary_excess g C c)

theorem continuous_regAction(g:GraphFamily)(C c:ℝ):
    Continuous (regAction g C c):=by
  unfold regAction
  exact continuous_parameter_integral _ (continuous_reg g C c) (by positivity)

theorem raw_zero(g:GraphFamily){rho z0:ℝ}(zp:0<z0)(C E θ:ℝ)
    (cut:z rho 0 (g.U (0,θ))=z0):
    rawIntegrand g C E rho 0 θ=boundaryAction C E z0 (rho/z0) 0:=by
  unfold rawIntegrand boundaryHeight
  simp only [zero_mul]
  have A(t:ℝ):areaDensity 0 t 0 0=sinh t:=by simp [areaDensity]
  simp_rw [A]
  exact actual_boundary_action zp C E 0 (g.U (0,θ)) cut

theorem raw_expansion(g:GraphFamily){rho z0 C E e:ℝ}(zp:0<z0)
    (h:E*z0^2*(rho/z0)=C)(he:e≠0)(θ:ℝ)
    (cut:z rho (boundaryHeight g e θ) (g.U (e,θ))=z0):
    rawIntegrand g C E rho e θ=
      boundaryAction C E z0 (rho/z0) 0+e^2*regIntegrand g C (rho/z0) e θ:=by
  have F(t:ℝ):areaDensity (e*g.F (t,θ)) t (e*g.P (t,θ)) (e*g.Q (t,θ))=
      sinh t+e^2*normalizedDensity g e θ t:=by
    have A:=actual_quadratic_excess he t (g.F (t,θ)) (g.P (t,θ)) (g.Q (t,θ))
    have B:areaDensity (e*g.F (t,θ)) t (e*g.P (t,θ)) (e*g.Q (t,θ))-sinh t=
      normalizedDensity g e θ t*e^2:=(div_eq_iff (pow_ne_zero _ he)).mp A
    linarith
  have K:Continuous (normalizedDensity g e θ):=
    (continuous_normalized_density g).comp (continuous_const.prodMk continuous_id)
  unfold rawIntegrand
  simp_rw [F]
  rw [intervalIntegral.integral_add (continuous_sinh.intervalIntegrable _ _) ((K.const_mul (e^2)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  have A:=actual_boundary_action zp C E (boundaryHeight g e θ) (g.U (e,θ)) cut
  have B:=actual_boundary_excess h he (g.F (g.U (e,θ),θ))
  have B':boundaryAction C E z0 (rho/z0) (boundaryHeight g e θ)-boundaryAction C E z0 (rho/z0) 0=
      boundaryExcess C (rho/z0) e (g.F (g.U (e,θ),θ))*e^2:=
    (div_eq_iff (pow_ne_zero _ he)).mp B
  unfold regIntegrand
  linarith

theorem actual_moving_hessian(g:GraphFamily){rho z0 C E:ℝ}(zp:0<z0)
    (h:E*z0^2*(rho/z0)=C)
    (cut0:∀θ,z rho 0 (g.U (0,θ))=z0)
    (cut:∀ᶠ e in 𝓝[≠] (0:ℝ),∀θ,z rho (boundaryHeight g e θ) (g.U (e,θ))=z0):
    Tendsto (fun e:ℝ=>(action g C E rho e-action g C E rho 0)/e^2)
      (𝓝[≠] 0) (𝓝 (regAction g C (rho/z0) 0)):=by
  have K:=continuous_regAction g C (rho/z0)
  apply (K.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds |>.congr'
  filter_upwards [self_mem_nhdsWithin,cut] with e he hc
  have A:(fun θ=>rawIntegrand g C E rho e θ)=fun θ=>
      boundaryAction C E z0 (rho/z0) 0+e^2*regIntegrand g C (rho/z0) e θ:=
    funext (fun θ=>raw_expansion g zp h he θ (hc θ))
  have B:(fun θ=>rawIntegrand g C E rho 0 θ)=fun _=>boundaryAction C E z0 (rho/z0) 0:=
    funext (fun θ=>raw_zero g zp C E θ (cut0 θ))
  have J:Continuous (regIntegrand g C (rho/z0) e):=
    (continuous_reg g C (rho/z0)).comp (continuous_const.prodMk continuous_id)
  unfold action regAction
  rw [A,B,intervalIntegral.integral_add intervalIntegrable_const ((J.const_mul (e^2)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  field_simp [he]
  ring

#print axioms actual_moving_hessian
end AdS5CFT4.Moduli.SchwingerFree
