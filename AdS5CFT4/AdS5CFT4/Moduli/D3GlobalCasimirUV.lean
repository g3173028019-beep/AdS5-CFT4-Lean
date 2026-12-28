import AdS5CFT4.Moduli.D3GlobalCasimirGeom
/-! Rationalized absolute stress limit. The r⁴ divergence cancels the
covariant curvature counterterm before taking any limit. The surviving
constant includes both the genuine thermal-AdS Casimir term and the
independent Schwarzschild mass. -/
noncomputable section
namespace AdS5CFT4.Moduli.Global.Casimir
open Real Filter Set MeasureTheory
open scoped Topology
def warg(L m r:ℝ):ℝ:=1+L^2/r^2-L^2*m/r^4
def w(L m r:ℝ):ℝ:=sqrt (warg L m r)
def uQ(L m r:ℝ):ℝ:=L^2-L^2*m/r^2
def aReg(L m r:ℝ):ℝ:=uQ L m r^2/(2*(1+w L m r)^2)+L^2*m/2
def bReg(L m r:ℝ):ℝ:=uQ L m r^2/(w L m r*(1+w L m r)^2)-aReg L m r+L^2*m/w L m r
def commonLimit(L m:ℝ):ℝ:=L^4/8+L^2*m/2

theorem lapse_prefactor {L m r:ℝ}(lp:0<L)(rp:0<r):
    Global.F L m r=(r/L)^2*warg L m r:=by
  unfold Global.F warg
  field_simp [lp.ne',rp.ne'];ring
theorem w_pos {L m r:ℝ}(lp:0<L)(rp:0<r)(fp:0<Global.F L m r):0<w L m r:=by
  apply sqrt_pos.mpr
  have h:=lapse_prefactor (m:=m) lp rp
  rw [h] at fp
  exact pos_of_mul_pos_right fp (sq_nonneg _)
theorem w_squared {L m r:ℝ}(lp:0<L)(rp:0<r)(fp:0<Global.F L m r):w L m r^2=warg L m r:=
  sq_sqrt (sqrt_pos.mp (w_pos lp rp fp)).le
theorem lapse_w {L m r:ℝ}(lp:0<L)(rp:0<r)(fp:0<Global.F L m r):
    Global.F L m r=(r/L)^2*w L m r^2∧sqrt (Global.F L m r)=r/L*w L m r:=by
  have h:=lapse_prefactor (m:=m) lp rp
  refine ⟨h.trans (by rw [w_squared lp rp fp]),?_⟩
  rw [h,sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)]
  rfl

theorem cutoff_rationalization {L m r:ℝ}(lp:0<L)(rp:0<r)(fp:0<Global.F L m r):
    r^2*(w L m r-1)=uQ L m r/(1+w L m r)∧
    r^4*(1-w L m r+L^2/(2*r^2))=aReg L m r:=by
  let q:=w L m r
  have qp:0<q:=w_pos lp rp fp
  have h:q^2=1+L^2/r^2-L^2*m/r^4:=w_squared lp rp fp
  have e:r^2*(q-1)=uQ L m r/(1+q):=by
    apply (eq_div_iff (by positivity :1+q≠0)).mpr
    unfold uQ
    field_simp [rp.ne'] at h ⊢
    linear_combination h
  have f:r^4*(1-q+L^2/(2*r^2))=(r^2*(q-1))^2/2+L^2*m/2:=by
    field_simp [rp.ne'] at h ⊢
    linear_combination -h
  refine ⟨e,?_⟩
  change _=uQ L m r^2/(2*(1+q)^2)+L^2*m/2
  change r^4*(1-q+L^2/(2*r^2))=_
  rw [f,e]
  field_simp [show 1+q≠0 by positivity]

theorem cutoff_space_rationalization {L m r:ℝ}(lp:0<L)(rp:0<r)(fp:0<Global.F L m r):
    r^4*((1+L^2*m/r^4)/w L m r+2*w L m r-3-L^2/(2*r^2))=bReg L m r:=by
  let q:=w L m r
  have qp:0<q:=w_pos lp rp fp
  obtain ⟨a,b⟩:=cutoff_rationalization lp rp fp
  change r^4*((1+L^2*m/r^4)/q+2*q-3-L^2/(2*r^2))=_
  have e:r^4*((1+L^2*m/r^4)/q+2*q-3-L^2/(2*r^2))=
      (r^2*(q-1))^2/q-r^4*(1-q+L^2/(2*r^2))+L^2*m/q:=by
    field_simp [rp.ne',qp.ne'];ring
  rw [e]
  change r^2*(q-1)=uQ L m r/(1+q) at a
  change r^4*(1-q+L^2/(2*r^2))=aReg L m r at b
  rw [a,b]
  change (uQ L m r/(1+q))^2/q-aReg L m r+L^2*m/q=
    uQ L m r^2/(q*(1+q)^2)-aReg L m r+L^2*m/q
  field_simp [qp.ne',show 1+q≠0 by positivity]
  <;>ring

theorem exact_regular_stress {L m G r:ℝ}(lp:0<L)(gp:0<G)(rp:0<r)(fp:0<Global.F L m r):
    actualStress L m G r Black.Bx.t Black.Bx.t=
      3/(8*π*G*L^5)*w L m r^2*aReg L m r∧
    ∀i:Fin 3,actualStress L m G r (Black.Bx.y i) (Black.Bx.y i)=
      bReg L m r/(8*π*G*L^3):=by
  obtain ⟨a,b⟩:=actual_stress_diagonal lp gp rp fp
  obtain ⟨c,d⟩:=lapse_w lp rp fp
  have qp:=w_pos lp rp fp
  constructor
  · rw [a,d,c,←(cutoff_rationalization lp rp fp).2]
    field_simp [lp.ne',gp.ne',rp.ne',pi_ne_zero]
    <;>ring
  · intro i
    rw [b i,d,←cutoff_space_rationalization lp rp fp]
    unfold Global.FD
    field_simp [lp.ne',gp.ne',rp.ne',qp.ne',pi_ne_zero]
    <;>ring

theorem UV_regular_limits {L:ℝ}(lp:0<L)(m:ℝ):
    Tendsto (w L m) atTop (𝓝 1)∧
    Tendsto (aReg L m) atTop (𝓝 (commonLimit L m))∧
    Tendsto (bReg L m) atTop (𝓝 (commonLimit L m))∧
    ∀ᶠ r in atTop,0<Global.F L m r:=by
  let x:=fun r:ℝ=>r⁻¹
  have x0:Tendsto x atTop (𝓝 0):=tendsto_inv_atTop_zero
  have v2:Tendsto (fun r:ℝ=>L^2/r^2) atTop (𝓝 0):=by
    simpa [x,div_eq_mul_inv,inv_pow] using (x0.pow 2).const_mul (L^2)
  have v4:Tendsto (fun r:ℝ=>L^2*m/r^4) atTop (𝓝 0):=by
    simpa [x,div_eq_mul_inv,inv_pow] using (x0.pow 4).const_mul (L^2*m)
  have arg:Tendsto (warg L m) atTop (𝓝 1):=by
    unfold warg
    simpa using (v2.const_add 1).sub v4
  have q:Tendsto (w L m) atTop (𝓝 1):=by
    change Tendsto (fun r=>sqrt (warg L m r)) atTop (𝓝 1)
    simpa using arg.sqrt
  have U:Tendsto (uQ L m) atTop (𝓝 (L^2)):=by
    unfold uQ
    simpa [x,div_eq_mul_inv,inv_pow] using ((x0.pow 2).const_mul (L^2*m)).const_sub (L^2)
  have al:Tendsto (aReg L m) atTop (𝓝 (commonLimit L m)):=by
    have h:=( (U.pow 2).div (((q.const_add 1).pow 2).const_mul 2) (by norm_num)).add_const (L^2*m/2)
    have e:(L^2)^2/(2*(1+1)^2)+L^2*m/2=commonLimit L m:=by unfold commonLimit;ring
    rw [e] at h
    exact h
  have bl:Tendsto (bReg L m) atTop (𝓝 (commonLimit L m)):=by
    have h:=(((U.pow 2).div (q.mul ((q.const_add 1).pow 2)) (by norm_num)).sub al).add
      (tendsto_const_nhds.div q one_ne_zero : Tendsto (fun r=>L^2*m/w L m r) atTop (𝓝 (L^2*m/1)))
    have e:(L^2)^2/(1*(1+1)^2)-commonLimit L m+L^2*m/1=commonLimit L m:=by
      unfold commonLimit;ring
    change Tendsto (bReg L m) atTop (𝓝 ((L^2)^2/(1*(1+1)^2)-commonLimit L m+L^2*m/1)) at h
    rwa [e] at h
  refine ⟨q,al,bl,?_⟩
  filter_upwards [arg.eventually_const_lt zero_lt_one,eventually_gt_atTop (0:ℝ)] with r hr rp
  rw [lapse_prefactor lp rp]
  exact mul_pos (by positivity) hr

def vacuumDensity(L G:ℝ):ℝ:=3/(64*π*G*L)
def massDensity(L m G:ℝ):ℝ:=3*m/(16*π*G*L^3)
def absoluteDensity(L m G:ℝ):ℝ:=vacuumDensity L G+massDensity L m G
theorem absolute_boundary_stress {L G:ℝ}(lp:0<L)(gp:0<G)(m:ℝ):
    Tendsto (fun r=>actualStress L m G r Black.Bx.t Black.Bx.t) atTop (𝓝 (absoluteDensity L m G))∧
    ∀i:Fin 3,Tendsto (fun r=>actualStress L m G r (Black.Bx.y i) (Black.Bx.y i))
      atTop (𝓝 (L^2*absoluteDensity L m G/3)):=by
  obtain ⟨q,a,b,e⟩:=UV_regular_limits lp m
  constructor
  · have h:=(((q.pow 2).mul a).const_mul (3/(8*π*G*L^5)))
    have t:3/(8*π*G*L^5)*(1^2*commonLimit L m)=absoluteDensity L m G:=by
      unfold absoluteDensity vacuumDensity massDensity commonLimit
      field_simp [lp.ne',gp.ne',pi_ne_zero];ring
    rw [t] at h
    apply h.congr'
    filter_upwards [e,eventually_gt_atTop (0:ℝ)] with r fp rp
    rw [(exact_regular_stress lp gp rp fp).1]
    ring
  · intro i
    have h:=b.div_const (8*π*G*L^3)
    have t:commonLimit L m/(8*π*G*L^3)=L^2*absoluteDensity L m G/3:=by
      unfold commonLimit absoluteDensity vacuumDensity massDensity
      field_simp [lp.ne',gp.ne',pi_ne_zero];ring
    rw [t] at h
    apply h.congr'
    filter_upwards [e,eventually_gt_atTop (0:ℝ)] with r fp rp
    exact ((exact_regular_stress lp gp rp fp).2 i).symm

def absoluteEnergy(L m G:ℝ):ℝ:=∫ _:Global.S3,L^3*absoluteDensity L m G ∂Global.area3
theorem absolute_energy_actual {L G:ℝ}(lp:0<L)(gp:0<G)(m:ℝ):
    absoluteEnergy L m G=3*π*L^2/(32*G)+3*π*m/(8*G):=by
  simp [absoluteEnergy,Global.unit3_area,smul_eq_mul,absoluteDensity,vacuumDensity,massDensity]
  field_simp [lp.ne',gp.ne',pi_ne_zero];ring
theorem vacuum_energy_actual {L G:ℝ}(lp:0<L)(gp:0<G):
    absoluteEnergy L 0 G=3*π*L^2/(32*G):=by
  rw [absolute_energy_actual lp gp];ring
theorem absolute_relative_match {L H G:ℝ}(lp:0<L)(hp:0<H)(gp:0<G):
    absoluteEnergy L (Global.mass L H) G-absoluteEnergy L 0 G=Global.excessEnergy L G H:=by
  rw [absolute_energy_actual lp gp,absolute_energy_actual lp gp,Global.excess_energy_eq lp gp hp]
  ring
#print axioms absolute_boundary_stress
#print axioms vacuum_energy_actual
#print axioms absolute_relative_match
end AdS5CFT4.Moduli.Global.Casimir
