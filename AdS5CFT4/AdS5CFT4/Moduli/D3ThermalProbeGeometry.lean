import AdS5CFT4.Moduli.D3BoundaryFluid
import AdS5CFT4.Moduli.D3ProbeQuartic
/-! Parallel D3 probe in the actual verified neutral black membrane.
The four-dimensional induced metric is pulled back from ingoing areal
coordinates at fixed radius, not a postulated local potential.
The five-form electric density is fixed by the actual external
determinant; a horizon-zero C4 gauge is chosen explicitly. -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalProbe
open Real Matrix
open scoped BigOperators
abbrev W:=Fin 1⊕Fin 3
abbrev E5:=Fin 2⊕Fin 3
def worldMap:W→Black.Ix
  | Sum.inl _=>Black.Ix.v
  | Sum.inr i=>Black.Ix.x i
def extMap:E5→Black.Ix
  | Sum.inl i=>if i=0 then Black.Ix.v else Black.Ix.r
  | Sum.inr i=>Black.Ix.x i

def worldGram(L H r:ℝ):Matrix W W ℝ:=fun i j=>
  Black.metric L r (Black.lapse L H r) (worldMap i) (worldMap j)
def extGram(L H r:ℝ):Matrix E5 E5 ℝ:=fun i j=>
  Black.metric L r (Black.lapse L H r) (extMap i) (extMap j)

def blackFactor(H r:ℝ):ℝ:=1-(H/r)^4
theorem factor_eq {L H r:ℝ}(lp:0<L)(rp:0<r):
    Black.lapse L H r=(r/L)^2*blackFactor H r:=by
  unfold Black.lapse blackFactor
  field_simp [lp.ne',rp.ne']
theorem factor_nonneg {H r:ℝ}(hp:0<H)(hr:H≤r):0≤blackFactor H r:=by
  have rp:=hp.trans_le hr
  have z:0≤H/r:=by positivity
  have w:H/r≤1:=(div_le_one rp).mpr hr
  unfold blackFactor
  exact sub_nonneg.mpr (by simpa using (pow_le_pow_left₀ z w 4))
theorem factor_pos {H r:ℝ}(hp:0<H)(hr:H<r):0<blackFactor H r:=by
  unfold blackFactor
  have rp:=hp.trans hr
  have z:0≤H/r:=by positivity
  have w:H/r<1:=(div_lt_one rp).mpr hr
  apply sub_pos.mpr
  simpa using pow_lt_pow_left₀ w z (by decide:4≠0)

theorem worldGram_block(L H r:ℝ):
    worldGram L H r=Matrix.fromBlocks ((-Black.lapse L H r)•(1:Matrix (Fin 1) (Fin 1) ℝ))
      0 0 ((r^2/L^2)•(1:Matrix (Fin 3) (Fin 3) ℝ)):=by
  ext i j
  rcases i with i|i<;>rcases j with j|j
  · fin_cases i;fin_cases j;simp [worldGram,worldMap,Black.metric]
  · fin_cases i;rfl
  · fin_cases j;rfl
  · by_cases h:i=j <;>simp [worldGram,worldMap,Black.metric,h,Matrix.one_apply]
theorem extGram_block(L H r:ℝ):
    extGram L H r=Matrix.fromBlocks !![-Black.lapse L H r,1;1,0] 0 0
      ((r^2/L^2)•(1:Matrix (Fin 3) (Fin 3) ℝ)):=by
  ext i j
  rcases i with i|i<;>rcases j with j|j
  · fin_cases i<;>fin_cases j<;>rfl
  · fin_cases i<;>rfl
  · fin_cases j<;>rfl
  · by_cases h:i=j <;>simp [extGram,extMap,Black.metric,h,Matrix.one_apply]

theorem world_actual_det {L H r:ℝ}(lp:0<L)(rp:0<r):
    -(worldGram L H r).det=(r/L)^8*blackFactor H r:=by
  rw [worldGram_block,Matrix.det_fromBlocks_zero₂₁,Matrix.det_smul,Matrix.det_smul,
    Matrix.det_one,Matrix.det_one,Fintype.card_fin,Fintype.card_fin,factor_eq lp rp]
  ring
theorem ext_actual_density {L H r:ℝ}(lp:0<L)(rp:0<r):
    sqrt |(extGram L H r).det|=r^3/L^3:=by
  rw [extGram_block,Matrix.det_fromBlocks_zero₂₁,Matrix.det_fin_two_of,Matrix.det_smul,
    Matrix.det_one,Fintype.card_fin]
  norm_num
  rw [abs_of_nonneg (by positivity)]
  apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  ring

/-- The physical static DBI factor is a genuine induced determinant. -/
theorem DBI_sqrt {L H r:ℝ}(lp:0<L)(hp:0<H)(hr:H≤r):
    sqrt (-(worldGram L H r).det)=r^4/L^4*sqrt (blackFactor H r):=by
  rw [world_actual_det lp (hp.trans_le hr),sqrt_mul (by positivity)]
  have h:sqrt ((r/L)^8)=r^4/L^4:=by
    apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr;ring
  rw [h]

/-- Electric four-form in the horizon-zero gauge. Its actual derivative
matches F₅ amplitude 4/L times the independently computed exterior
volume. The BPS orientation is used; anti-D3 charge differs. -/
def C4(L H r:ℝ):ℝ:=(r^4-H^4)/L^4
theorem C4_horizon(L H:ℝ):C4 L H H=0:=by simp [C4]
theorem C4_true_flux {L H r:ℝ}(lp:0<L)(rp:0<r):
    HasDerivAt (C4 L H) (4/L*sqrt |(extGram L H r).det|) r:=by
  rw [ext_actual_density lp rp]
  apply (((hasDerivAt_pow 4 r).sub_const (H^4)).div_const (L^4)).congr_deriv
  ring

def staticFree(T3 L H r:ℝ):ℝ:=
  T3*(sqrt (-(worldGram L H r).det)-C4 L H r)
theorem actual_static_free {L H r:ℝ}(lp:0<L)(hp:0<H)(hr:H≤r)(T3:ℝ):
    staticFree T3 L H r=T3/L^4*(r^4*sqrt (blackFactor H r)-(r^4-H^4)):=by
  unfold staticFree
  rw [DBI_sqrt lp hp hr]
  unfold C4;ring

#print axioms world_actual_det
#print axioms ext_actual_density
#print axioms C4_true_flux
#print axioms actual_static_free
end AdS5CFT4.Moduli.ThermalProbe
