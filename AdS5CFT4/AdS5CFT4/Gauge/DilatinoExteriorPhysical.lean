import AdS5CFT4.Gauge.DilatinoExteriorUVRead
import AdS5CFT4.Gauge.DilatinoExteriorReal
import AdS5CFT4.Gauge.DilatinoPolePhysical
/-! Literal original Dirac-Fourier residual and physical no-source
normalizable branch. Neutral light IIB mass is independently
derived from the S5 flux-shifted spinor KK tower. -/
noncomputable section
namespace AdS5CFT4.Gauge.DilatinoExterior
open Real Complex Matrix Filter Set AdS5CFT4.SUSY.SchurKK
open DilatinoPole
open AdS5CFT4.Moduli.Black (lapse lapseD)
open scoped Topology
def originalAmp(L e:ℝ)(p q:ℝ→ℂ)(r:ℝ):Spin→ℂ:=
  (amp L r:ℂ)•polar (e:ℂ) (p r) (q r)
def fromOriginal{L H m k e:ℝ}{s:ℂ}(hl:0<L)(hh:0<H)
    (p q dp dq:ℝ→ℂ)
    (jp:∀r>H,HasDerivAt p (dp r) r)(jq:∀r>H,HasDerivAt q (dq r) r)
    (eqn:∀r>H,raw L (lapse L H r) r (lapseD L H r) m (Complex.I*s) (k:ℂ)
      (originalAmp L e p q r) (fun j=>deriv (fun t=>originalAmp L e p q t j) r)=0):
    Mode L H m k e s where
  p:=p
  q:=q
  dp:=dp
  dq:=dq
  jp:=jp
  jq:=jq
  equation:=by
    intro r hr
    have rp:=hh.trans hr
    have E:(fun j=>deriv (fun t=>originalAmp L e p q t j) r)=
      (((-3/(2*r)*amp L r:ℝ):ℂ) • polar (e:ℂ) (p r) (q r)+
        (amp L r:ℂ) • polar (e:ℂ) (dp r) (dq r)):=by
      funext j
      exact (((actual_rescale_jet hl rp).ofReal_comp).mul
        (((jp r hr).mul_const (seedP (e:ℂ) j)).add ((jq r hr).mul_const (seedM (e:ℂ) j)))).deriv
    have Q:=eqn r hr
    rw [E] at Q
    unfold originalAmp at Q
    rw [actual_reduced hl rp] at Q
    exact (smul_eq_zero.mp Q).resolve_left
      (ofReal_ne_zero.mpr (ThermalDilatino.outer_pos hl rp).ne')
def physical_horizon{L H m k e:ℝ}{s:ℂ}(M:Mode L H m k e s)
    (hl:0<L)(hh:0<H)(C D:ℂ)
    (A:Tendsto (fun r=>originalAmp L e M.p M.q r (Sum.inl 0)) (𝓝[>] H) (𝓝 C))
    (B:Tendsto (fun r=>originalAmp L e M.p M.q r (Sum.inr 0)) (𝓝[>] H) (𝓝 D)):
    HorizonData M:=by
  have G:Tendsto (fun r=>(amp L r:ℂ)) (𝓝[>] H) (𝓝 (amp L H:ℂ)):=
    (continuous_ofReal.continuousAt.tendsto.comp ((actual_rescale_jet hl hh).continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
  have W:(amp L H:ℂ)≠0:=ofReal_ne_zero.mpr (ThermalDilatino.outer_pos hl hh).ne'
  refine ⟨(C+D)/(2*(amp L H:ℂ)),(C-D)/(2*(amp L H:ℂ)),?_,?_⟩
  · have J:=(A.add B).div (G.const_mul 2) (mul_ne_zero (by norm_num) W)
    apply J.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    unfold originalAmp polar seedP seedM eig
    simp [Pi.smul_apply,Pi.add_apply]
    have Z:(amp L r:ℂ)≠0:=ofReal_ne_zero.mpr (ThermalDilatino.outer_pos hl (hh.trans hr)).ne'
    field_simp [Z] <;>ring
  · have J:=(A.sub B).div (G.const_mul 2) (mul_ne_zero (by norm_num) W)
    apply J.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    unfold originalAmp polar seedP seedM eig
    simp [Pi.smul_apply,Pi.add_apply]
    have Z:(amp L r:ℂ)≠0:=ofReal_ne_zero.mpr (ThermalDilatino.outer_pos hl (hh.trans hr)).ne'
    field_simp [Z] <;>ring
theorem actual_IIB_no_mode{L H k e:ℝ}{s:ℂ}(hl:0<L)(hh:0<H)(he:e^2=1)(hs:0≤s.re)
    (M:Mode L H (ThermalDilatino.mass L) k e s)(U:PhysicalUV M)(D:HorizonData M):
    ∀r>H,∀v x:ℝ,field L (Complex.I*s) (k:ℂ) (e:ℂ) M.p M.q r v x=0:=by
  intro r hr v x
  obtain ⟨P,Q⟩:=no_real_or_growing he M hl hh hs (physical_uv hl hh U) D r hr
  unfold field
  simp [P,Q,polar]
#print axioms fromOriginal
#print axioms physical_horizon
#print axioms actual_IIB_no_mode
end AdS5CFT4.Gauge.DilatinoExterior
