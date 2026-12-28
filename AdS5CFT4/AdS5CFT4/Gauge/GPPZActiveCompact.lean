import AdS5CFT4.Gauge.GPPZActiveModes
/-! Compact radial equation and the lowest mode of the active scalar. See arXiv:hep-th/0310129. -/
noncomputable section
namespace AdS5CFT4.Gauge.GPPZActive
open Real
open AdS5CFT4.Moduli.RGWall.GPPZ

def compactMaster(q L v f f1 f2:ℝ):ℝ:=
  v*(1-v)*f2+2*(1-v)*f1+q*L^2/4*f

def amplitude(L:ℝ)(f:ℝ→ℝ)(u:ℝ):ℝ:=Z L u*f (gap L u)
def amplitude1(L:ℝ)(f f1:ℝ→ℝ)(u:ℝ):ℝ:=
  -Z L u/L*f (gap L u)+2*Z L u^3/L*f1 (gap L u)
def amplitude2(L:ℝ)(f f1 f2:ℝ→ℝ)(u:ℝ):ℝ:=
  Z L u/L^2*f (gap L u)-8*Z L u^3/L^2*f1 (gap L u)+4*Z L u^5/L^2*f2 (gap L u)

theorem amplitude_jet(L u:ℝ){f f1:ℝ→ℝ}
    (h:HasDerivAt f (f1 (gap L u)) (gap L u)):
    HasDerivAt (amplitude L f) (amplitude1 L f f1 u) u:=by
  unfold amplitude amplitude1
  apply ((z_jet L u).mul (h.comp u (gap_jet L u))).congr_deriv
  simp only [Function.comp_apply]
  ring

theorem amplitude1_jet(L u:ℝ){f f1 f2:ℝ→ℝ}
    (h:HasDerivAt f (f1 (gap L u)) (gap L u))
    (h1:HasDerivAt f1 (f2 (gap L u)) (gap L u)):
    HasDerivAt (amplitude1 L f f1) (amplitude2 L f f1 f2 u) u:=by
  have A:=(((z_jet L u).neg.div_const L).mul (h.comp u (gap_jet L u)))
  have B:=(((((z_jet L u).pow 3).const_mul 2).div_const L).mul
    (h1.comp u (gap_jet L u)))
  unfold amplitude1 amplitude2
  apply (A.add B).congr_deriv
  norm_num
  ring

theorem actual_compactification {L u:ℝ}(hl:0<L)(hu:0<u)(q:ℝ)(f f1 f2:ℝ→ℝ):
    master L u q (amplitude L f u) (amplitude1 L f f1 u) (amplitude2 L f f1 f2 u)=
      (4*Z L u^3/(L^2*gap L u))*
      compactMaster q L (gap L u) (f (gap L u)) (f1 (gap L u)) (f2 (gap L u)):=by
  unfold master amplitude amplitude1 amplitude2 compactMaster D
  rw [(Tensor.exp_warp hl hu).1]
  field_simp [hl.ne',(gap_pos hl hu).ne']
  unfold gap
  ring

def lowCompact(v:ℝ):ℝ:=1-v

def alternateEquation(q L v:ℝ)(f:ℝ→ℝ):ℝ:=
  v*(1-v)*deriv (deriv f) v-2*(1-v)*deriv f v+q*L^2/4*f v

theorem lowest_compact_actual {L:ℝ}(hl:0<L)(v:ℝ):
    compactMaster (8/L^2) L v (lowCompact v) (deriv lowCompact v)
       (deriv (deriv lowCompact) v)=0 ∧
    alternateEquation (8/L^2) L v lowCompact=4*(1-v):=by
  have H:deriv lowCompact=fun _=> -1:=by
    funext x
    exact ((hasDerivAt_id' x).const_sub 1).deriv
  rw [H]
  simp [compactMaster,alternateEquation,lowCompact,H]
  constructor <;>field_simp [hl.ne'] <;>ring

theorem opposite_sign_test {L v:ℝ}(hl:0<L)(hv:v<1):
    alternateEquation (8/L^2) L v lowCompact≠0:=by
  rw [(lowest_compact_actual hl v).2]
  intro h
  linarith

theorem actual_low_mode_compaction(L u:ℝ):
    amplitude L lowCompact u=mode 0 L u:=by
  unfold amplitude lowCompact gap
  change Z L u*(1-(1-Z L u^2))=GPPZInert.η 0 L u
  rw [(GPPZInert.zero_mode L u).2]
  ring

#print axioms amplitude1_jet
#print axioms actual_compactification
#print axioms lowest_compact_actual
#print axioms opposite_sign_test
#print axioms actual_low_mode_compaction
end AdS5CFT4.Gauge.GPPZActive
