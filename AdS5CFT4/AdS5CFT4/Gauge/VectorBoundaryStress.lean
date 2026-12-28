import AdS5CFT4.Gauge.VectorShearAreal
import AdS5CFT4.Moduli.D3BoundaryFluid

/-! # Reading the normalizable helicity-one response in the actual boundary stress

For a normalizable perturbation in radial gauge, the mixed Einstein vector
charge equals the Brown–York momentum density times 16πG (with the sign
for the covariant t index). The intrinsic Einstein counterterm is allowed
with arbitrary coefficient: its xy Ward combination is proportional to kE,
and vanishes for the normalizable mode even after radial rescaling. -/
noncomputable section
namespace AdS5CFT4.Gauge.VectorStress
open Real Set Filter VectorShear
open AdS5CFT4.Moduli.Black
open scoped Topology

/-- Direct variation of Γʳᵥᵧ from the EF inverse radial row and metric first
jet: the repeated ∂ᵥgᵥᵧ terms cancel before making a Fourier substitution. -/
def gammaRY (L H r V Vr Vv : ℝ) :=
  (1/2:ℝ)*((r/L)^2*Vv-(r/L)^2*Vv)-lapse L H r/2*(2*r/L^2*V+(r/L)^2*Vr)

def byCov (L H G r V Vr Vv E k counter : ℝ) := (r/L)^2*
  (gammaRY L H r V Vr Vv/√(lapse L H r)+(Btrace L H r-3/L)*(r/L)^2*V+counter*k*E/2)/(8*π*G)

theorem cutoff_by {L H G r : ℝ} (hL : 0<L) (hH : 0<H) (hG : 0<G) (hr : H<r)
    (V Vr Vv E k counter : ℝ) : byCov L H G r V Vr Vv E k counter=
    V*stressB L H G r (.y 1) (.y 1)-wcut H r*((r/L)^5*Vr)/(16*π*G)+
      (r/L)^2*counter*k*E/(16*π*G) := by
  have rp := hH.trans hr
  have w := wcut_pos hH hr
  obtain ⟨_,hf,hs,_⟩ := black_cutoff_jet hL hH hr
  rw [byCov,gammaRY,stressB,Bcurv_components hL rp,inducedB_components,hs,hf];simp only [ite_true]
  field_simp [hL.ne',hG.ne',rp.ne',w.ne',pi_ne_zero];ring

/-- The genuine four-dimensional flat-slice off-diagonal linearized Ricci
row δRᵥᵧ. With longitudinal spatial Fourier momentum, local curvature depends
only on the gauge-invariant electric source, not on an independently chosen
normal-derivative counterterm. -/
def linearIntrinsicTY (F W htvv hxvx htxx : ℝ) :=
  (-(htvv/F)+hxvx/W-(-(htvv/F)+htxx/W))/2

theorem intrinsic_electric {W : ℝ} (w : W≠0) (F V X s k : ℝ) :
    linearIntrinsicTY F W (s^2*W*V) (k*s*W*X) (-k^2*W*V) = k*(s*X+k*V)/2 := by
  unfold linearIntrinsicTY;field_simp [w];ring

private theorem prO4 (Y : S) : Tendsto (fun x : ℝ=>primitive Y x/x^2) (𝓝[>] 0) (𝓝 0) := by
  have f : Tendsto (fun x : ℝ=>x^2*A Y (ShearVolterra.clip x)) (𝓝[>] 0) (𝓝 0) := by
    have c := ((A Y).continuous.comp ShearVolterra.clipC).continuousAt (x:=0)
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2).mul (c.continuousWithinAt.tendsto (s:=Ioi 0))
  apply f.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with x hx h1
  change 0<x at hx;change x<1 at h1
  let u : ShearVolterra.Seg:=⟨x,hx.le,h1.le⟩
  have e := left_frame Y u
  change x^4*A Y u=primitive Y x at e
  rw [←e,show ShearVolterra.clip x=u from projIcc_of_mem zero_le_one u.property];field_simp [hx.ne']

theorem eigen_stress_UV {L H G k : ℝ} (hL : 0<L) (hH : 0<H) (hG : 0<G) (hk : k≠0)
    (small : |momentum2 L H k|<1/64) (counter : ℝ) :
    let W:=branch _ small;let s:=decay L H k small
    Tendsto (fun r=>byCov L H G r (Av L H W r) (deriv (Av L H W) r) (s*Av L H W r)
      (Efield L H k s W r) k counter) atTop (𝓝 (-(charge W 0)/(16*π*G))) := by
  let W:=branch _ small;let s:=decay L H k small
  have xr : Tendsto (fun r : ℝ=>H/r) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_id,by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr;exact div_pos hH hr⟩
  have xu := xr.mono_right nhdsWithin_le_nhds
  have vr : Tendsto (Av L H W) atTop (𝓝 0) := by
    have p := (primitiveD (Q W) 0).continuousAt.tendsto.comp xu
    change Tendsto (fun r : ℝ=> -(L^5/H^4)*primitive (Q W) (H/r)) _ _
    simpa [Function.comp_def,primitive] using p.const_mul (-(L^5/H^4))
  have w : Tendsto (wcut H) atTop (𝓝 1) := by
    change Tendsto (fun r : ℝ=> √(1-(H/r)^4)) _ _
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub (xu.pow 4)).sqrt
  have ch := (charge_deriv W 0).continuousAt.tendsto.comp xu
  have E := (prO4 (V (momentum2 L H k) W)).comp xr
  have el : Tendsto (fun r=>(r/L)^2*counter*k*Efield L H k s W r/(16*π*G)) atTop (𝓝 0) := by
    apply (show Tendsto (fun r=> (-counter/L/(16*π*G))*(primitive (V (momentum2 L H k) W) (H/r)/(H/r)^2)) atTop (𝓝 0) by simpa [Function.comp_def] using E.const_mul (-counter/L/(16*π*G))).congr'
    filter_upwards [eventually_gt_atTop H] with r hr
    have eq := electric_identification hL hH hk small (H/r)
    change k*Efield L H k s W r=(L/H^2)*(-primitive (V _ W) (H/r)) at eq
    field_simp [hL.ne',hH.ne',hG.ne',(hH.trans hr).ne',pi_ne_zero] at eq ⊢
    linear_combination -counter*eq
  have main := (((vr.mul ((stress_uv hL hH hG).2 1)).sub ((w.mul ch).div_const (16*π*G))).add el)
  simp only [zero_mul,one_mul,zero_sub,add_zero,Function.comp_apply,←neg_div] at main
  dsimp only;apply main.congr'
  filter_upwards [eventually_gt_atTop H] with r hr
  rw [cutoff_by hL hH hG hr,←rho_charge hL hH hr.le W];rfl

#print axioms cutoff_by
#print axioms eigen_stress_UV
end AdS5CFT4.Gauge.VectorStress
