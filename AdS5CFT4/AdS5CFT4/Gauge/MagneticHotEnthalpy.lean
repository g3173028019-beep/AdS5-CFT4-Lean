import AdS5CFT4.Gauge.MagneticHotHorizon
/-! # Conformally normalized heat charge from actual finite-cutoff Brown–York stress
Project the proper-normal extrinsic form and the boundary Maxwell stress on
time and the field direction. Both counterterm pieces cancel for any radial
local Maxwell coefficient (including logarithms) and any scalar common term.
Individual separated pressures are not being assumed to converge here. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticHot
open MagneticWall Real Filter
open scoped Topology

def mixedK (m:Warp) (r:ℝ) (i:Ax):=
  deriv (fun t=>grid (factors m t) (some i) (some i)) r/(2*factors m r i)
theorem extrinsic {m:Warp} {B r:ℝ} (h:OnShell m B) (p:0<r) (i:Ax):mixedK m r i=slopes m r i:=by
  obtain ⟨n,z,w⟩:=h.positive r p
  have d:=((actual_geometry h p).1 i).deriv
  have f:factors m r i≠0:=by fin_cases i <;>simp [factors,n.ne',z.ne',w.ne']
  unfold mixedK;simp only [grid,ite_true,diag];rw [d];field_simp [f]
def counterF (m:Warp) (B r:ℝ) (i:Ax):=
   (∑j:Ax,(xy B (some i) (some j))^2/(factors m r i*factors m r j))-mag2 (factors m r) B/4
def mixedBY (m:Warp) (B G:ℝ) (c d:ℝ→ℝ) (r:ℝ) (i:Ax):=
    exp (4*r)/(8*π*G)*((∑j:Ax,mixedK m r j)-3+c r-mixedK m r i+d r*counterF m B r i)
theorem brown_york_difference {m:Warp} {B r:ℝ} (h:OnShell m B) (p:0<r) (G:ℝ) (c d:ℝ→ℝ):
    mixedBY m B G c d r 1-mixedBY m B G c d r 0=exp (4*r)/(8*π*G)*(heat m r/volume4 m r):=by
  obtain ⟨n,z,w⟩:=h.positive r p
  have v:volume4 m r≠0:=(mul_pos (mul_pos n z) (sq_pos_of_pos w)).ne'
  have eq:counterF m B r 0=counterF m B r 1:=by norm_num [counterF,xy,Fin.sum_univ_four]
  rw [(geometric_fluxes h p).1];unfold mixedBY;simp_rw [extrinsic h p]
  rw [eq];simp only [slopes,Matrix.cons_val_zero,Matrix.cons_val_one];field_simp [v] <;>ring

theorem longitudinal_enthalpy {m:Warp} {B:ℝ} (h:OnShell m B) (H:Horizon m) (u:UV m) (G:ℝ) (c d:ℝ→ℝ):
    Tendsto (fun r=>mixedBY m B G c d r 1-mixedBY m B G c d r 0) atTop (𝓝 (temp m u*entropy m u G)):=by
  have V:Tendsto (fun r=>volume4 m r/exp (4*r)) atTop (𝓝 (u.n*u.z*u.w^2)):=by
    apply ((u.lapse.mul u.longitudinal).mul (u.transverse.pow 2)).congr'
    exact Eventually.of_forall fun r=>by
      change m.n r/exp r*(m.z r/exp r)*(m.w r/exp r)^2=volume4 m r/exp (4*r)
      rw [show exp (4*r)=(exp r)^4 by rw [←Real.exp_nat_mul];norm_num]
      unfold volume4;ring
  let Q:=deriv m.n 0*m.z 0*(m.w 0)^2
  have q:=((tendsto_const_nhds (x:=Q)).div V (mul_pos (mul_pos u.npos u.zpos) (sq_pos_of_pos u.wpos)).ne').div_const (8*π*G)
  have v: (Q/(u.n*u.z*u.w^2))/(8*π*G)=temp m u*entropy m u G:=by
    unfold Q temp entropy;rw [harea H];ring
  rw [←v];apply q.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [brown_york_difference h ht,conserved h H ht.le];change Q/(volume4 m t/exp (4*t))/(8*π*G)=exp (4*t)/(8*π*G)*(Q/volume4 m t);simp only [div_eq_mul_inv,mul_inv_rev,inv_inv];ring
#print axioms extrinsic
#print axioms brown_york_difference
#print axioms longitudinal_enthalpy
end AdS5CFT4.Gauge.MagneticHot
