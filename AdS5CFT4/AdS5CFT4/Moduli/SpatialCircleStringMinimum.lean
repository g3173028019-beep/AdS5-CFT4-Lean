import AdS5CFT4.Moduli.SpatialCircleStringIntegral
/-! Variational problem of two ordinary radial-graph branches plus a
horizontal connecting segment at a common lowest radius m>H.
Coordinates are chosen to measure positive horizontal separation
out from the bottom on each branch. Derivatives are actual derivatives
on the regular interiors; both branches have continuous endpoint
traces and finite NG energy. Piecewise smooth, cornered competitors
are permitted. This is not a proof that every possible U-shaped or
topologically different string in full AdS has this graph structure. -/
noncomputable section
namespace AdS5CFT4.Moduli.SpatialCircle.String
open Real Set Filter MeasureTheory
open scoped Interval Topology

structure UPath (L H R ell:ℝ) where
  m : ℝ
  mGT:H<m
  mLE:m≤R
  left : ℝ→ℝ
  right : ℝ→ℝ
  dl : ℝ→ℝ
  dr : ℝ→ℝ
  bottom : ℝ
  bottomNonneg:0≤bottom
  leftZero:left m=0
  rightZero:right m=0
  width:left R+right R+bottom=ell
  leftCont:ContinuousOn left (Icc m R)
  rightCont:ContinuousOn right (Icc m R)
  dlActual:∀r∈Ioo m R,HasDerivAt left (dl r) r
  drActual:∀r∈Ioo m R,HasDerivAt right (dr r) r
  dlNonneg:∀r∈Icc m R,0≤dl r
  drNonneg:∀r∈Icc m R,0≤dr r
  dlInt:IntervalIntegrable dl volume m R
  drInt:IntervalIntegrable dr volume m R
  leftAreaInt:IntervalIntegrable (fun r=>optical L H r (dl r) 1) volume m R
  rightAreaInt:IntervalIntegrable (fun r=>optical L H r (dr r) 1) volume m R

def renLength {L H R ell:ℝ}(u:UPath L H R ell):ℝ:=
  (∫r in u.m..R,optical L H r (u.dl r) 1)+
  (∫r in u.m..R,optical L H r (u.dr r) 1)+horizontal L u.m*u.bottom-2*R

theorem branch_displacement {L H R ell:ℝ}(u:UPath L H R ell):
    (∫r in u.m..R,u.dl r)=u.left R ∧ (∫r in u.m..R,u.dr r)=u.right R:=by
  constructor
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le u.mLE u.leftCont u.dlActual u.dlInt,
      u.leftZero,sub_zero]
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le u.mLE u.rightCont u.drActual u.drInt,
      u.rightZero,sub_zero]

theorem path_calibrated_bound {L H R ell:ℝ}(lp:0<L)(hp:0<H)(u:UPath L H R ell):
    renLength u≥horizontal L u.m*ell-8*u.m/3:=by
  have a:=branch_lower lp hp u.mGT u.mLE u.dl u.dlNonneg u.dlInt u.leftAreaInt
  have b:=branch_lower lp hp u.mGT u.mLE u.dr u.drNonneg u.drInt u.rightAreaInt
  obtain ⟨d1,d2⟩:=branch_displacement u
  rw [d1] at a
  rw [d2] at b
  unfold renLength
  have h:horizontal L u.m*(u.left R+u.right R+u.bottom)=horizontal L u.m*ell:=by rw [u.width]
  linarith [h]

/-- A literal admissible competitor with both radial legs straight,
and a horizontal segment at chosen m. -/
def rectangularPath {L H m R ell:ℝ}(hp:0<H)(hm:H<m)(mr:m≤R)(ep:0≤ell):
    UPath L H R ell where
  m:=m
  mGT:=hm
  mLE:=mr
  left:=fun _=>0
  right:=fun _=>0
  dl:=fun _=>0
  dr:=fun _=>0
  bottom:=ell
  bottomNonneg:=ep
  leftZero:=rfl
  rightZero:=rfl
  width:=by norm_num
  leftCont:=continuousOn_const
  rightCont:=continuousOn_const
  dlActual:=fun r _=>hasDerivAt_const r 0
  drActual:=fun r _=>hasDerivAt_const r 0
  dlNonneg:=fun _ _=>le_rfl
  drNonneg:=fun _ _=>le_rfl
  dlInt:=intervalIntegrable_const
  drInt:=intervalIntegrable_const
  leftAreaInt:=by
    refine (vertical_integrable hp hm mr).congr ?_
    intro r hr
    rw [uIoc_of_le mr] at hr
    exact (vertical_branch_exact hp (hm.trans hr.1)).symm
  rightAreaInt:=by
    refine (vertical_integrable hp hm mr).congr ?_
    intro r hr
    rw [uIoc_of_le mr] at hr
    exact (vertical_branch_exact hp (hm.trans hr.1)).symm

theorem rectangular_upper {L H m R ell:ℝ}(hp:0<H)(hm:H<m)(mr:m≤R)(ep:0≤ell):
    renLength (rectangularPath (L:=L) hp hm mr ep)≤
      horizontal L m*ell+2*H^4/(3*Black.wcut H m*m^3):=by
  unfold renLength
  simp only [rectangularPath]
  have e:(∫r in m..R,optical L H r 0 1)=∫r in m..R,vertical H r:=
    intervalIntegral.integral_congr (fun r hr=>by
      rw [uIcc_of_le mr] at hr
      exact vertical_branch_exact hp (hm.trans_le hr.1))
  rw [e]
  have bound:=radial_tail_integral hp hm mr
  rw [show 2*H^4/(3*Black.wcut H m*m^3)=2*(H^4/(3*Black.wcut H m*m^3)) by ring]
  linarith [show 0≤m from (hp.trans hm).le]

def energySet(L H R ell:ℝ):Set ℝ:={z|∃u:UPath L H R ell, z=renLength u}

def measuredLength(L H R ell:ℝ):ℝ:=sInf (energySet L H R ell)

/-- The lower bound after subtracting the two UV quark mass divergences
does not depend on R for every connected monotone-branch competitor. -/
theorem floor_uniform_bound {L H R ell:ℝ}(lp:0<L)(hp:0<H)
    (ellLarge:4*L^2/(3*H)≤ell)(u:UPath L H R ell):
    horizontal L H*ell-8*H/3≤renLength u:=by
  have h:=path_calibrated_bound lp hp u
  have e:8/3≤(u.m+H)*ell/L^2:=by
    have E:4*L^2≤ell*(3*H):=(div_le_iff₀ (by positivity)).mp ellLarge
    have ep:0≤ell:=(by positivity : 0≤4*L^2/(3*H)).trans ellLarge
    apply (le_div_iff₀ (sq_pos_of_pos lp)).mpr
    nlinarith only [E,mul_nonneg (sub_nonneg.mpr u.mGT.le) ep]
  have d:=mul_nonneg (sub_nonneg.mpr u.mGT.le) (sub_nonneg.mpr e)
  have f:horizontal L u.m*ell-8*u.m/3-(horizontal L H*ell-8*H/3)=
      (u.m-H)*((u.m+H)*ell/L^2-8/3):=by unfold horizontal;ring
  linarith

theorem all_lower {L H R ell:ℝ}(lp:0<L)(hp:0<H)(rp:H<R)
    (ellLarge:4*L^2/(3*H)≤ell):
    horizontal L H*ell-8*H/3≤measuredLength L H R ell:=by
  have ep:0≤ell:=(by positivity : 0≤4*L^2/(3*H)).trans ellLarge
  let m:=(H+R)/2
  have hm:H<m:=by unfold m;linarith
  have mr:m≤R:=by unfold m;linarith
  unfold measuredLength
  apply le_csInf
  · exact ⟨renLength (rectangularPath (L:=L) hp hm mr ep),⟨_,rfl⟩⟩
  · rintro z ⟨u,rfl⟩
    exact floor_uniform_bound lp hp ellLarge u

theorem all_upper {L H m R ell:ℝ}(lp:0<L)(hp:0<H)(hm:H<m)(mr:m≤R)
    (ellLarge:4*L^2/(3*H)≤ell):
    measuredLength L H R ell≤horizontal L m*ell+2*H^4/(3*Black.wcut H m*m^3):=by
  have ep:0≤ell:=(by positivity : 0≤4*L^2/(3*H)).trans ellLarge
  have bb:BddBelow (energySet L H R ell):=⟨horizontal L H*ell-8*H/3,by
    rintro z ⟨u,rfl⟩
    exact floor_uniform_bound lp hp ellLarge u⟩
  exact (csInf_le bb ⟨rectangularPath hp hm mr ep,rfl⟩).trans
    (rectangular_upper hp hm mr ep)

#print axioms path_calibrated_bound
#print axioms all_lower
#print axioms all_upper
end AdS5CFT4.Moduli.SpatialCircle.String
