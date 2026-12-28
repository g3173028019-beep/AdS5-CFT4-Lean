import AdS5CFT4.Gauge.RNVaidyaHorizon
import AdS5CFT4.Gauge.RNChaosLapse
/-! Positive-temperature simple selected root is genuinely exterior
outermost at every fixed advanced-time slice. Independent
temperature/charge normalization converts the local balance into
the CFT energy and chemical work relation, conditional only on a
differentiable root curve and classical background. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNVaidya
open Real AdS5CFT4.Moduli.Black AdS5CFT4.Moduli.Charge
open AdS5CFT4.Gauge.Vaidya Ix
open scoped Topology
theorem positive_root_slope {L t:ℝ}{m a H:Time}(lp:0<L)(hp:0<H t)(root:f L m a t (H t)=0):
    fr L m a t (H t)=4*Real.pi*Tcharged L (H t) (a t):=by
  have P: m t=horizonM L (H t) (a t):=root_mass lp hp root
  unfold fr 
  rw [P]
  rw [←(blackF_jet L (horizonM L (H t) (a t)) (a t) hp).deriv,(charged_horizon lp hp (a t)).2.2]
  unfold Tcharged;field_simp [Real.pi_ne_zero]
theorem outermost {L t r:ℝ}{m a H:Time}(lp:0<L)(hp:0<H t)(root:f L m a t (H t)=0)
    (sp:0<fr L m a t (H t))(rp:H t<r):
    0<f L m a t r:=by
  have P:m t=horizonM L (H t) (a t):=root_mass lp hp root
  have T:0<Tcharged L (H t) (a t):=by
    rw [positive_root_slope lp hp root] at sp
    exact pos_of_mul_pos_right sp (by positivity)
  have E:RNChaos.ratio L (H t) (a t)<2:=(RNChaos.positive_T_ratio lp hp _).1 T
  have U:1<r/(H t):=by rw [lt_div_iff₀ hp];simpa using rp
  have Q:0<r/(H t):=by linarith
  unfold f
  rw [P,show r=H t*(r/H t) by field_simp [hp.ne'],RNChaos.original_lapse lp hp Q]
  exact mul_pos (by positivity) (RNChaos.exterior_lapse E U)
theorem exterior_NEC_from_horizon {L G t r dm da:ℝ}{m a H:Time}(gp:0<G)(hp:0<H t)(rp:H t≤r)
    (mp:0≤dm)
    (NEC:∀p:Ix→ℝ,AdS5CFT4.Gauge.Vaidya.pair (g L m a t (H t)) p p=0→0≤AdS5CFT4.Gauge.Vaidya.pair (stress G (a t) dm da (H t)) p p):
    ∀p:Ix→ℝ,AdS5CFT4.Gauge.Vaidya.pair (g L m a t r) p p=0→0≤AdS5CFT4.Gauge.Vaidya.pair (stress G (a t) dm da r) p p:=by
  have R:0<r:=hp.trans_le rp
  unfold g at NEC ⊢
  rw [external_NEC gp hp] at NEC
  rw [external_NEC gp R]
  exact NEC.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le rp 2) (by positivity))
theorem local_boundary_work {L G t dm da dH:ℝ}{m a H:Time}(M:HasDerivAt m dm t)(A:HasDerivAt a da t)
    (D:HasDerivAt H dH t)(lp:0<L)(gp:0<G)(hp:0<H t)(sp:0<fr L m a t (H t))
    (root:∀ᶠ s in 𝓝 t,f L m a s (H s)=0):
    deriv (fun s=>3*m s/(16*Real.pi*G*L^3)) t=
      Tcharged L (H t) (a t)*deriv (fun s=>entropy L G (H s)) t+
      chemR L (H t) (a t)*deriv (fun s=>rhoR L G (a s)) t:=by
  obtain ⟨E,Q⟩:=boundary_energy_charge_jets (L:=L) (G:=G) M A
  rw [E.deriv,Q.deriv]
  have R:=outer_local_first_law M A D lp gp hp sp root
  rw [positive_root_slope lp hp root.self_of_nhds,
    show 4*Real.pi*Tcharged L (H t) (a t)/(4*Real.pi)=Tcharged L (H t) (a t) by field_simp [Real.pi_ne_zero],
    true_power lp gp hp] at R
  rw [R]
  unfold chemR
  ring
#print axioms outermost
#print axioms exterior_NEC_from_horizon
#print axioms local_boundary_work
end AdS5CFT4.Gauge.RNVaidya
