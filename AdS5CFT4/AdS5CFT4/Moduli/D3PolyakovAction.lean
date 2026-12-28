import AdS5CFT4.Moduli.D3PolyakovCigar
import AdS5CFT4.Moduli.D3PolyakovTopology
import AdS5CFT4.Localization.ThermalFreeEnergy
/-! Reuse the existing exact static straight-string renormalized
cutoff, halved for a single worldsheet. Match its physical
dimensionless coordinates to the actual smooth black D3 cigar
rather than assigning the Polyakov action normalization. The
fundamental string tension and leading semiclassical Wilson
worldsheet prescription are physical inputs. -/
noncomputable section
namespace AdS5CFT4.Moduli.Polyakov
open Real Filter Set Black
open scoped Topology

theorem original_dimensionless_lapse{L H z:ℝ}(Lp:0<L)(Hp:0<H)(hz:0<z):
    lapse L H (H/z)=H^2/L^2*(1-z^4)/z^2:=by
  unfold lapse
  field_simp [Lp.ne',Hp.ne',hz.ne']

theorem actual_scaled_worldsheet_rows{L H z:ℝ}(Lp:0<L)(Hp:0<H)(hz:z∈Ioo (0:ℝ) 1):
    (L^2/H)^2*lapse L H (H/z)=L^2*(1-z^4)/z^2 ∧
    (H/z^2)^2/lapse L H (H/z)=L^2/(z^2*(1-z^4)):=by
  have B:0<1-z^4:=sub_pos.mpr (pow_lt_one₀ hz.1.le hz.2 (by norm_num))
  rw [original_dimensionless_lapse Lp Hp hz.1]
  constructor <;>field_simp [Lp.ne',Hp.ne',hz.1.ne',B.ne'] <;>ring

theorem actual_dimensionless_period{L H:ℝ}(Lp:0<L)(Hp:0<H):H/L^2*β L H=Real.pi:=by
  unfold β;field_simp

/-- Exact same finite rim-counterterm and coordinate convention as
the previously checked disconnected pair. -/
def singleCut(ε:ℝ):ℝ:=Localization.ThermalString.straightCut ε/2

theorem single_renormalized:Tendsto singleCut (𝓝[>] (0:ℝ)) (𝓝 (-1)):=by
  unfold singleCut
  simpa using Localization.ThermalString.disconnected_renormalized.div_const 2

def fundamentalTension(α:ℝ):ℝ:=1/(2*Real.pi*α)
def probeActionCut(L H α ε:ℝ):ℝ:=fundamentalTension α*L^2*(H/L^2*β L H)*singleCut ε

theorem actual_probe_renormalized{L H α:ℝ}(Lp:0<L)(Hp:0<H)(ap:0<α):
    Tendsto (probeActionCut L H α) (𝓝[>] (0:ℝ)) (𝓝 (-(L^2/(2*α)))):=by
  have T:=single_renormalized.const_mul (fundamentalTension α*L^2*(H/L^2*β L H))
  have E:fundamentalTension α*L^2*(H/L^2*β L H)*(-1)= -(L^2/(2*α)):=by
    rw [actual_dimensionless_period Lp Hp]
    unfold fundamentalTension
    field_simp [Real.pi_ne_zero,ap.ne']
  rw [E] at T
  exact T

/-- The selected classical finite Euclidean disk saddle contributes
log P=-S_ren; λ enters by the independently obtained D3 radius
dictionary L⁴=λ α'². The finite source renormalization is the same
rim counterterm as above. -/
theorem actual_classical_polyakov_log{L H α lam:ℝ}(Lp:0<L)(Hp:0<H)(ap:0<α)
    (lp:0<lam)(h:L^4=lam*α^2):
    Tendsto (fun ε=> -probeActionCut L H α ε) (𝓝[>] (0:ℝ)) (𝓝 (Real.sqrt lam/2)):=by
  have E:(L^2/α)^2=lam:=by field_simp;linear_combination h
  have J:Real.sqrt lam=L^2/α:=by rw [←E,Real.sqrt_sq (by positivity)]
  have M:= (actual_probe_renormalized Lp Hp ap).neg
  rw [neg_neg] at M
  rw [J]
  convert M using 1 <;>ring_nf

#print axioms actual_scaled_worldsheet_rows
#print axioms single_renormalized
#print axioms actual_probe_renormalized
#print axioms actual_classical_polyakov_log
end AdS5CFT4.Moduli.Polyakov
