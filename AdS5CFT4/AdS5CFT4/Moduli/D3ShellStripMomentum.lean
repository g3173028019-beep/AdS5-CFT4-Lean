import AdS5CFT4.Moduli.D3ShellStripGeometry

/-! The actual horizontal canonical momentum of the original
eight-dimensional area fixes the regular monotonic branch. The
specific turning condition p=b(m) is the smooth vertical-tangent
condition of the r-parametrized graph. -/
noncomputable section
namespace AdS5CFT4.Moduli.UniformShell.Strip
open Real Filter
open scoped Topology

theorem weight_ratio {Q R m r:ℝ}(qp:0<Q)(mp:0<m)(mr:m≤r):
    (r/m)^3≤weight Q R r/weight Q R m:=by
  have rp:=mp.trans_le mr
  have Mp:=String.max_pos R mp
  have Ap:=String.max_pos R rp
  have V: max R r*m≤max R m*r:=by
    rcases le_total R r with hr|hr
    · rw [max_eq_right hr]
      simpa [mul_comm] using (mul_le_mul_of_nonneg_right (le_max_right R m) rp.le)
    · have hm:m≤R:=mr.trans hr
      rw [max_eq_left hr,max_eq_left hm]
      exact mul_le_mul_of_nonneg_left mr (rp.trans_le hr).le
  rw [weight_formula qp mp,weight_formula qp rp]
  have q:=sqrt_pos.2 qp
  have W: (max R r*m)^2≤(max R m*r)^2:=
    pow_le_pow_left₀ (mul_nonneg Ap.le mp.le) V 2
  have E:(r^5*sqrt Q/(max R r)^2)/(m^5*sqrt Q/(max R m)^2)=
      (r^5*(max R m)^2)/(m^5*(max R r)^2):=by
    field_simp [mp.ne',rp.ne',Mp.ne',Ap.ne',q.ne'] <;>ring
  rw [E,div_pow]
  apply (div_le_div_iff₀ (pow_pos mp _) (mul_pos (pow_pos mp _) (pow_pos Ap _))).mpr
  convert mul_le_mul_of_nonneg_left W (by positivity : 0≤r^3*m^3) using 1 <;>ring

theorem weight_lt {Q R m r:ℝ}(qp:0<Q)(mp:0<m)(mr:m<r):
    weight Q R m<weight Q R r:=by
  have T:1<r/m:=(one_lt_div mp).mpr mr
  have A:1<(r/m)^3:=by
    simpa using (pow_lt_pow_left₀ T (by norm_num:0≤(1:ℝ)) (by decide : 3≠0))
  exact (one_lt_div (weight_pos qp mp)).mp (A.trans_le (weight_ratio qp mp mr.le))

def slope (Q R m r:ℝ):ℝ:=
  sqrt (radialWarp Q R r)/sqrt ((weight Q R r/weight Q R m)^2-1)

theorem slope_pos {Q R m r:ℝ}(qp:0<Q)(mp:0<m)(mr:m<r):
    0<slope Q R m r:=by
  have D:1<weight Q R r/weight Q R m:=(one_lt_div (weight_pos qp mp)).mpr (weight_lt qp mp mr)
  unfold slope
  exact div_pos (sqrt_pos.2 (String.warp_pos_r qp (mp.trans mr)))
    (sqrt_pos.2 (by nlinarith only [D,sq_nonneg (weight Q R r/weight Q R m-1)]))

theorem actual_momentum_slope {Q R m r v:ℝ}(qp:0<Q)(mp:0<m)(mr:m<r)(vp:0≤v):
    moment Q R r v=weight Q R m ↔ v=slope Q R m r:=by
  let p:=weight Q R m
  let b:=weight Q R r
  let H:=radialWarp Q R r
  have pp:0<p:=weight_pos qp mp
  have bp:p<b:=weight_lt qp mp mr
  have Hp:0<H:=String.warp_pos_r qp (mp.trans mr)
  have D:1<b/p:=(one_lt_div pp).mpr bp
  have K:0<(b/p)^2-1:=by nlinarith only [D,sq_nonneg (b/p-1)]
  have Vp:0≤slope Q R m r:=(slope_pos qp mp mr).le
  have X:(moment Q R r v)^2=p^2 ↔ v^2=H/((b/p)^2-1):=by
    unfold moment
    change (b*v/sqrt (H+v^2))^2=p^2 ↔ _
    rw [div_pow,sq_sqrt (by positivity : 0≤H+v^2)]
    constructor
    · intro h
      apply (eq_div_iff K.ne').mpr
      have Z: (b*v)^2=p^2*(H+v^2):=(div_eq_iff (by positivity)).mp h
      field_simp [pp.ne'] 
      nlinarith only [Z]
    · intro h
      apply (div_eq_iff (by positivity)).mpr
      have Z: v^2*((b/p)^2-1)=H:=(eq_div_iff K.ne').mp h
      field_simp [pp.ne'] at Z
      nlinarith only [Z]
  have M:0≤moment Q R r v:=by
    unfold moment
    exact div_nonneg (mul_nonneg (weight_pos qp (mp.trans mr)).le vp) (sqrt_nonneg _)
  have S:(slope Q R m r)^2=H/((b/p)^2-1):=by
    unfold slope
    change (sqrt H/sqrt ((b/p)^2-1))^2=_
    rw [div_pow,sq_sqrt Hp.le,sq_sqrt K.le]
  rw [←sq_eq_sq₀ M pp.le,←sq_eq_sq₀ vp Vp,S]
  exact X

#print axioms weight_ratio
#print axioms weight_lt
#print axioms actual_momentum_slope
end AdS5CFT4.Moduli.UniformShell.Strip
