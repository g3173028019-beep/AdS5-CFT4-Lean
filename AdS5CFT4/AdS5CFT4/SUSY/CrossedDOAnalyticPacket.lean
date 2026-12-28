import AdS5CFT4.SUSY.CrossedDONormalWaveBound
import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! A genuine normally convergent crossed long OPE packet. The
physical input is its positive ordinary long-block expansion with
summability at a fixed larger real crossed coordinate b<a. The
previous uniform wave bound now proves actual complex holomorphy
in a common open chart around every point on the winding path. -/
noncomputable section
namespace AdS5CFT4.SUSY.CrossedDO
open Real Complex Set Filter Blocks MarginalSpin PositiveLightcone LocalCircleLog
open scoped Topology Classical

structure LongPacket(ι:Type*) where
  h:ι→ℝ
  spin:ι→ℕ
  weight:ι→ℝ
  h_pos:∀i,0<h i
  weight_nonneg:∀i,0≤weight i

def LongPacket.g{ι:Type*}(D:LongPacket ι)(i:ι):ℝ:=D.h i+(D.spin i+1:ℕ)
def LongPacket.base{ι:Type*}(D:LongPacket ι)(a b:ℝ)(i:ι):ℝ:=
  D.weight i*lcRealWave (D.h i) (D.g i) b a
def LongPacket.cellChart{ι:Type*}(D:LongPacket ι)(δ a r t:ℝ)(i:ι)(z:ℂ):ℂ:=
  (D.weight i:ℂ)*crossedChart δ (D.g i) (D.h i) a r t z
def LongPacket.chart{ι:Type*}(D:LongPacket ι)(δ a r t:ℝ)(z:ℂ):ℂ:=∑'i,D.cellChart δ a r t i z
def LongPacket.cellWave{ι:Type*}(D:LongPacket ι)(δ a r t:ℝ)(i:ι):ℂ:=
  (D.weight i:ℂ)*crossedWave δ (D.g i) (D.h i) a r t
def LongPacket.wave{ι:Type*}(D:LongPacket ι)(δ a r t:ℝ):ℂ:=∑'i,D.cellWave δ a r t i

lemma actual_LongPacket_cell_bound{ι:Type*}(D:LongPacket ι)(δ a r t m b:ℝ)
    (d:0≤δ)(P:0<r)(M:0<m)(B:b∈UnitOpen)(A:a∈UnitOpen)(BA:b<a)(z:ℂ)(Z:z∈chartRegion r t m b)(i:ι):
    ‖D.cellChart δ a r t i z‖≤normalConstant δ a m b*D.base a b i:=by
  unfold LongPacket.cellChart LongPacket.base
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (D.weight_nonneg i)]
  have E:=mul_le_mul_of_nonneg_left
    (actual_crossed_chart_uniform_wave_bound δ (D.h i) (D.spin i) a r t m b d (D.h_pos i) P M B A BA z Z)
    (D.weight_nonneg i)
  unfold LongPacket.g
  linarith only [E]

theorem actual_LongPacket_chart_summable{ι:Type*}(D:LongPacket ι)(δ a r t m b:ℝ)
    (S:Summable (D.base a b))(d:0≤δ)(P:0<r)(M:0<m)(B:b∈UnitOpen)(A:a∈UnitOpen)(BA:b<a)
    (z:ℂ)(Z:z∈chartRegion r t m b):
    Summable (fun i=>D.cellChart δ a r t i z):=
  (S.mul_left (normalConstant δ a m b)).of_norm_bounded (actual_LongPacket_cell_bound D δ a r t m b d P M B A BA z Z)

theorem actual_LongPacket_chart_holomorphic{ι:Type*}(D:LongPacket ι)(δ a r t m b:ℝ)
    (S:Summable (D.base a b))(d:0≤δ)(P:0<r)(M:0<m)(B:b∈UnitOpen)(A:a∈UnitOpen)(BA:b<a):
    DifferentiableOn ℂ (D.chart δ a r t) (chartRegion r t m b):=by
  unfold LongPacket.chart
  apply differentiableOn_tsum_of_summable_norm (S.mul_left (normalConstant δ a m b)) _
    (actual_chartRegion_open r t m b)
  · intro i z Z
    exact actual_LongPacket_cell_bound D δ a r t m b d P M B A BA z Z i
  · intro i z Z
    have G:0<D.g i:=by unfold LongPacket.g;positivity [D.h_pos i]
    have E:=actual_crossed_chart_analytic_on δ (D.g i) (D.h i) a r t m b G (D.h_pos i) B.1 BA A.2 z Z
    unfold LongPacket.cellChart
    exact (analyticAt_const.mul E).differentiableAt.differentiableWithinAt

theorem actual_LongPacket_chart_analytic{ι:Type*}(D:LongPacket ι)(δ a r t m b:ℝ)
    (S:Summable (D.base a b))(d:0≤δ)(P:0<r)(M:0<m)(B:b∈UnitOpen)(A:a∈UnitOpen)(BA:b<a)
    (MR:m<r)(RB:r<b):
    AnalyticAt ℂ (D.chart δ a r t) (path r t):=
  (actual_LongPacket_chart_holomorphic D δ a r t m b S d P M B A BA).analyticAt
    ((actual_chartRegion_open r t m b).mem_nhds (actual_chartRegion_center r t m b P MR RB))

theorem actual_LongPacket_chart_match{ι:Type*}(D:LongPacket ι)(δ a r t u:ℝ)(P:0<r)(T:|u-t|<π):
    D.chart δ a r t (path r u)=D.wave δ a r u:=by
  unfold LongPacket.chart LongPacket.wave
  apply tsum_congr
  intro i
  unfold LongPacket.cellChart LongPacket.cellWave
  rw [actual_crossed_chart_matches δ _ _ a r t u P T]

theorem actual_LongPacket_wave_summable{ι:Type*}(D:LongPacket ι)(δ a r t m b:ℝ)
    (S:Summable (D.base a b))(d:0≤δ)(P:0<r)(M:0<m)(B:b∈UnitOpen)(A:a∈UnitOpen)(BA:b<a)
    (MR:m<r)(RB:r<b):Summable (D.cellWave δ a r t):=by
  have T:|t-t|<π:=by simp [pi_pos]
  have E:=actual_LongPacket_chart_summable D δ a r t m b S d P M B A BA (path r t)
    (actual_chartRegion_center r t m b P MR RB)
  apply E.congr
  intro i
  unfold LongPacket.cellChart LongPacket.cellWave
  rw [actual_crossed_chart_matches δ _ _ a r t t P T]

/-- The initial germ is common to every primary; no unsupported
countable intersection of state-dependent neighborhoods is needed. -/
theorem actual_LongPacket_initial_germ{ι:Type*}(D:LongPacket ι)(δ a r:ℝ)(P:0<r)(R:r<1):
    D.chart δ a r 0=ᶠ[𝓝 (path r 0)](fun z=>∑'i,
      (D.weight i:ℂ)*LorentzInversion.basePower δ a*Complex.exp ((δ:ℂ)*(Complex.log z-Complex.log (1-z)))*
      block (seed 0 0 (D.g i:ℂ)) (seed 0 0 (D.h i:ℂ)) (a:ℂ) (1-z)):=by
  filter_upwards [LorentzInversion.initial_log P R,LorentzInversion.actual_power_initial P R δ,
    eventually_ne_nhds (avoids P R 0).2] with z hz hP hn
  have E(h:ℝ):seedChart h r 0 z=seed 0 0 (h:ℂ) (1-z):=by
    unfold seedChart seed
    rw [hz,add_zero,Complex.cpow_def_of_ne_zero (sub_ne_zero.mpr hn.symm)]
    ring_nf
  unfold LongPacket.chart
  apply tsum_congr
  intro i
  unfold LongPacket.cellChart crossedChart block alternating
  rw [hP,E,E]
  ring

#print axioms actual_LongPacket_chart_holomorphic
#print axioms actual_LongPacket_chart_analytic
#print axioms actual_LongPacket_initial_germ
end AdS5CFT4.SUSY.CrossedDO
