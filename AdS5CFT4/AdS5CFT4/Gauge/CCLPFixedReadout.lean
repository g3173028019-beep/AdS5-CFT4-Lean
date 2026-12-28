import AdS5CFT4.Gauge.CCLPFixedThermalJets
import AdS5CFT4.Gauge.CCLPFixedRegular
import AdS5CFT4.Gauge.CCLPFixedKilling
/-! True selected near-BPS canonical-charge response. All x on a
sufficiently small punctured positive interval are actual roots on
the original CCLP family, with positive temperature and largest
positive root; physical entropy measured from original horizon. 
CCLP solution/EOM and Komar boundary expressions supplied as in
hep-th/0506029v1; no claim of all rotating charges or quantum JT. -/
noncomputable section
namespace AdS5CFT4.Gauge.CCLPFixed
open Real Filter
open scoped Topology

def physicalAt (G a b x:ℝ):Prop:=
  0<x ∧ 0<b ∧ b<1 ∧ 0<q a b ∧ 0<m a b ∧
  horizonP b (q a b) (m a b) x=0 ∧ 0<temperature b (q a b) x ∧
  (∀y>x,0<horizonP b (q a b) (m a b) y) ∧
  Qphys G b (q a b)=Qphys G a (q0 a) ∧
  Jphys G b (q a b) (m a b)=Jphys G a (q0 a) (m0 a) ∧
  actualArea b (q a b) (m a b) x/(4*G)=entropy G b (q a b) x ∧
  temperature b (q a b) x=surfGravity b (q a b) (m a b) x/(2*π) ∧
  ∀y≥x,∀s∈Set.Ioo (0:ℝ) 1,∀u v:ℝ,u≠0∨v≠0→
    AdS5CFT4.Gauge.CCLP.tangentMetric b b (m a b) (q a b) y s ![0,0,u,v] ![0,0,u,v]>0

theorem actual_fixed_near_BPS_thermal {a G:ℝ}(ap:0<a)(au:a<1)(Gp:0<G):
    ∃ b:ℝ→ℝ,b (x0 a)=a ∧ HasDerivAt b 0 (x0 a) ∧
      (∀ᶠ x in 𝓝[>] (x0 a),physicalAt G a (b x) x) ∧
      Tendsto (fun x=>(entropy G (b x) (q a (b x)) x-entropy G a (q0 a) (x0 a))/
        temperature (b x) (q a (b x)) x) (𝓝[>] (x0 a)) (𝓝 (heatSlope G a)):=by
  obtain ⟨b,B0,Bd,B⟩:=actual_near_BPS_branch ap au
  have M:=positive_mass_shape_along ap au B0 Bd
  have Q:=positive_q_along ap au B0 Bd
  have J:=outer_simple_branch ap au B0 Bd
  have L:=true_fixed_heat_slope ap au Gp B0 Bd
  refine ⟨b,B0,Bd,?_,L⟩
  filter_upwards [B.filter_mono nhdsWithin_le_nhds,M.filter_mono nhdsWithin_le_nhds,
    Q.filter_mono nhdsWithin_le_nhds,J] with x h m qpos p
  obtain ⟨xp,bp,bu,hor⟩:=h
  have Tp:0<temperature (b x) (q a (b x)) x:=by
    rw [temperature,temp_horizon_identity _ _ _ _ hor]
    have NP:0<areaN (b x) (q a (b x)) x:=by unfold areaN;positivity
    positivity
  have C:=actual_fixed_physical ap au bp bu G
  refine ⟨xp,bp,bu,qpos,m.1,hor,Tp,
    fun y hy=>outer_horizon xp p hor hy,C.2.2.1,C.2.2.2,
    actual_entropy_area Gp bp bu qpos xp hor,
    actual_kappa_temperature bp bu qpos xp hor p,?_⟩
  intro y hy s hs u v ne
  exact torus_spacelike bp bu qpos (xp.trans_le hy) (exterior_shape_pos qpos m.1 m.2 hy) hs.1 hs.2 u v ne

theorem heat_coefficient_positive {a G:ℝ}(ap:0<a)(au:a<1)(Gp:0<G):0<heatSlope G a:=by
  have A:0<3-a:=by linarith
  have B:0<1-a:=by linarith
  unfold heatSlope
  positivity

#print axioms actual_fixed_near_BPS_thermal
#print axioms heat_coefficient_positive
end AdS5CFT4.Gauge.CCLPFixed
