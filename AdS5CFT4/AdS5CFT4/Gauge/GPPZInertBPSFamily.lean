import AdS5CFT4.Gauge.GPPZInertPotential
/-! True two-scalar canonical GPPZ BPS family near the zero
condensate wall. For |c|<1, u>0, z=e^(-u/L), Y=c z³,
η_c=log((1+Y)/(1−Y)),
A_c=A_0+log(1−Y²)/6, φ_c=φ_0.
The first derivatives of this literal family satisfy all three
original superpotential rows. Its ordinary c-tangent at zero
is the already verified massless inert mode (up to normalization),
with vanishing metric/active-field tangent. No full ten-dimensional
singularity resolution or general active fluctuation spectrum. -/
noncomputable section
namespace AdS5CFT4.Gauge.GPPZInert
open Real Filter Set
open AdS5CFT4.Moduli.RGWall.GPPZ
open scoped Topology

def Y(L c u:ℝ):ℝ:=c*Z L u^3
def B(y:ℝ):ℝ:=log ((1+y)/(1-y))
def etaBG(L c u:ℝ):ℝ:=B (Y L c u)
def warpBG(L c u:ℝ):ℝ:=warp L u+log (1-(Y L c u)^2)/6

theorem Y_range {L c u:ℝ}(hl:0<L)(hu:0<u)(hc:|c|<1):
    -1<Y L c u ∧ Y L c u<1:=by
  have A:0≤Z L u^3:=pow_nonneg (z_pos L u).le _
  have B0:Z L u^3≤1:=by simpa using pow_le_pow_left₀ (z_pos L u).le (z_lt hl hu).le 3
  have E:|Y L c u|<1:=by
    unfold Y
    rw [abs_mul,abs_of_nonneg A]
    exact (mul_le_of_le_one_right (abs_nonneg c) B0).trans_lt hc
  exact abs_lt.mp E

theorem Y_jet (L c u:ℝ):HasDerivAt (Y L c) (-3/L*Y L c u) u:=by
  unfold Y
  apply (((z_jet L u).pow 3).const_mul c).congr_deriv
  norm_num;ring

theorem B_jet {y:ℝ}(h1:-1<y)(h2:y<1):HasDerivAt B (2/(1-y^2)) y:=by
  have A:0<1+y:=by linarith
  have C:0<1-y:=by linarith
  have D:0<(1+y)/(1-y):=div_pos A C
  have U:=((hasDerivAt_id' y).const_add 1).div ((hasDerivAt_id' y).const_sub 1) C.ne'
  unfold B
  apply (U.log D.ne').congr_deriv
  norm_num
  have E:0<1-y^2:=by nlinarith
  field_simp [A.ne',C.ne',E.ne'] <;>ring

theorem true_hyperbolic {y:ℝ}(h1:-1<y)(h2:y<1):
    cosh (B y)=(1+y^2)/(1-y^2) ∧ sinh (B y)=2*y/(1-y^2):=by
  have A:0<1+y:=by linarith
  have C:0<1-y:=by linarith
  have E:0<1-y^2:=by nlinarith
  unfold B
  rw [cosh_eq,sinh_eq,exp_neg,exp_log (div_pos A C)]
  constructor <;>field_simp [A.ne',C.ne',E.ne'] <;>ring

theorem etaBG_jet {L c u:ℝ}(hl:0<L)(hu:0<u)(hc:|c|<1):
    HasDerivAt (etaBG L c) (Uy L (etaBG L c u)) u:=by
  obtain ⟨h1,h2⟩:=Y_range hl hu hc
  unfold etaBG
  apply ((B_jet h1 h2).comp u (Y_jet L c u)).congr_deriv
  unfold Uy
  rw [(true_hyperbolic h1 h2).2]
  ring

theorem warpBG_jet {L c u:ℝ}(hl:0<L)(hu:0<u)(hc:|c|<1):
    HasDerivAt (warpBG L c) ( -Ufull L (phi L u) (etaBG L c u)/6) u:=by
  obtain ⟨h1,h2⟩:=Y_range hl hu hc
  have G:0<1-(Y L c u)^2:=by nlinarith
  unfold warpBG
  apply ((warp_jet hl hu).add (((((Y_jet L c u).pow 2).const_sub 1).log G.ne').div_const 6)).congr_deriv
  unfold Ufull etaBG
  rw [(actual_cosh_sinh hl hu).1,(true_hyperbolic h1 h2).1]
  unfold D
  simp only [Pi.pow_apply]
  field_simp [hl.ne',(gap_pos hl hu).ne',G.ne']
  unfold gap
  ring

theorem original_first_order {L c u:ℝ}(hl:0<L)(hu:0<u)(hc:|c|<1):
    HasDerivAt (phi L) (U1 L (phi L u)) u ∧
    HasDerivAt (etaBG L c) (Uy L (etaBG L c u)) u ∧
    HasDerivAt (warpBG L c) (-Ufull L (phi L u) (etaBG L c u)/6) u:=by
  refine ⟨?_,etaBG_jet hl hu hc,warpBG_jet hl hu hc⟩
  rw [←(flow_BPS hl hu).2.1];exact phi_jet hl hu

theorem zero_family(L u:ℝ):etaBG L 0 u=0 ∧ warpBG L 0 u=warp L u:=by
  simp [etaBG,warpBG,B,Y]

theorem parameter_tangent (L u:ℝ):
    HasDerivAt (fun c=>etaBG L c u) (2*Z L u^3) 0 ∧
    HasDerivAt (fun c=>warpBG L c u) 0 0 ∧
    HasDerivAt (fun _:ℝ=>phi L u) 0 0:=by
  have A:HasDerivAt (fun c=>Y L c u) (Z L u^3) 0:=by
    unfold Y;simpa using (hasDerivAt_id' (0:ℝ)).mul_const (Z L u^3)
  have V:Y L 0 u=0:=by simp [Y]
  constructor
  · unfold etaBG
    have D:HasDerivAt B 2 0:=by simpa using B_jet (y:=0) (by norm_num) (by norm_num)
    exact D.comp_of_eq 0 A V.symm
  · constructor
    · unfold warpBG
      have H:=((((A.pow 2).const_sub 1).log (by simp [V])).div_const 6).const_add (warp L u)
      simpa [V] using H
    · exact hasDerivAt_const _ _
#print axioms original_first_order
#print axioms parameter_tangent
end AdS5CFT4.Gauge.GPPZInert
