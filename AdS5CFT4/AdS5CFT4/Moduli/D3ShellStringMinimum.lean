import AdS5CFT4.Moduli.D3ShellStringIntegral

/-! All connected two-monotone-branch radial graphs with a horizontal
bottom at positive radius and a fixed common angular direction. Actual
derivatives, endpoints and finite unrenormalized NG lengths are part of
admissibility, piecewise smooth corners are permitted. The subtraction
of two straight radial masses is exactly 2C in these string units.
No global/topological Wilson-loop saddle assertion is made. -/
noncomputable section
namespace AdS5CFT4.Moduli.UniformShell.String
open Real Set MeasureTheory
open scoped Interval

structure UPath(Q R C ell:ℝ) where
  m:ℝ
  mp:0<m
  mC:m≤C
  left:ℝ→ℝ
  right:ℝ→ℝ
  dl:ℝ→ℝ
  dr:ℝ→ℝ
  bottom:ℝ
  bottomNonneg:0≤bottom
  leftZero:left m=0
  rightZero:right m=0
  width:left C+right C+bottom=ell
  leftCont:ContinuousOn left (Icc m C)
  rightCont:ContinuousOn right (Icc m C)
  dlActual:∀r∈Ioo m C,HasDerivAt left (dl r) r
  drActual:∀r∈Ioo m C,HasDerivAt right (dr r) r
  dlNonneg:∀r∈Icc m C,0≤dl r
  drNonneg:∀r∈Icc m C,0≤dr r
  dlInt:IntervalIntegrable dl volume m C
  drInt:IntervalIntegrable dr volume m C
  leftAreaInt:IntervalIntegrable (fun r=>opt Q R r (dl r)) volume m C
  rightAreaInt:IntervalIntegrable (fun r=>opt Q R r (dr r)) volume m C

def renLength {Q R C ell:ℝ}(u:UPath Q R C ell):ℝ:=
  (∫r in u.m..C,opt Q R r (u.dl r))+
  (∫r in u.m..C,opt Q R r (u.dr r))+horiz Q R u.m*u.bottom-2*C

theorem branch_displacement {Q R C ell:ℝ}(u:UPath Q R C ell):
    (∫r in u.m..C,u.dl r)=u.left C ∧ (∫r in u.m..C,u.dr r)=u.right C:=by
  constructor
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le u.mC u.leftCont u.dlActual u.dlInt,
      u.leftZero,sub_zero]
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le u.mC u.rightCont u.drActual u.drInt,
      u.rightZero,sub_zero]

theorem path_bound {Q R C ell:ℝ}(qp:0<Q)(RC:R≤C)(u:UPath Q R C ell):
    renLength u≥horiz Q R u.m*ell-8*max R u.m/3:=by
  have a:=branch_bound qp u.mp u.mC RC u.dl u.dlNonneg u.dlInt u.leftAreaInt
  have b:=branch_bound qp u.mp u.mC RC u.dr u.drNonneg u.drInt u.rightAreaInt
  obtain ⟨d1,d2⟩:=branch_displacement u
  rw [d1] at a
  rw [d2] at b
  unfold renLength
  have h:horiz Q R u.m*(u.left C+u.right C+u.bottom)=horiz Q R u.m*ell:=by rw [u.width]
  linarith [h]

def rectangle {Q R m C ell:ℝ}(mp:0<m)(mC:m≤C)(ep:0≤ell):UPath Q R C ell where
  m:=m
  mp:=mp
  mC:=mC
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
  leftAreaInt:=by simp only [vertical_exact];exact intervalIntegrable_const
  rightAreaInt:=by simp only [vertical_exact];exact intervalIntegrable_const

theorem rectangle_length {Q R m C ell:ℝ}(mp:0<m)(mC:m≤C)(ep:0≤ell):
    renLength (rectangle (Q:=Q) (R:=R) mp mC ep)=horiz Q R m*ell-2*m:=by
  simp only [renLength,rectangle,vertical_exact,intervalIntegral.integral_const,
    smul_eq_mul,mul_one]
  ring

def energySet(Q R C ell:ℝ):Set ℝ:={z|∃u:UPath Q R C ell,z=renLength u}
def measuredLength(Q R C ell:ℝ):ℝ:=sInf (energySet Q R C ell)
def measuredEnergy(α Q R C ell:ℝ):ℝ:=stringTension α*measuredLength Q R C ell

theorem shell_path_bound {Q R C ell:ℝ}(qp:0<Q)(Rp:0<R)(RC:R≤C)
    (large:4*sqrt Q/(3*R)≤ell)(u:UPath Q R C ell):
    R^2/sqrt Q*ell-8*R/3≤renLength u:=by
  let M:=max R u.m
  have H:=path_bound qp RC u
  have q:=sqrt_pos.2 qp
  have ep:0≤ell:=(by positivity : 0≤4*sqrt Q/(3*R)).trans large
  have hM:R≤M:=le_max_left _ _
  have E:4*sqrt Q≤ell*(3*R):=(div_le_iff₀ (by positivity)).mp large
  have F:8/3≤(M+R)*ell/sqrt Q:=by
    apply (le_div_iff₀ q).mpr
    nlinarith only [E,mul_nonneg (sub_nonneg.mpr hM) ep]
  have I:=mul_nonneg (sub_nonneg.mpr hM) (sub_nonneg.mpr F)
  have eq:M^2/sqrt Q*ell-8*M/3-(R^2/sqrt Q*ell-8*R/3)=
      (M-R)*((M+R)*ell/sqrt Q-8/3):=by ring
  change M^2/sqrt Q*ell-8*M/3≤renLength u at H
  linarith

theorem shell_measured_bounds {Q R C ell:ℝ}(qp:0<Q)(Rp:0<R)(RC:R≤C)
    (large:4*sqrt Q/(3*R)≤ell):
    R^2/sqrt Q*ell-8*R/3≤measuredLength Q R C ell ∧
    measuredLength Q R C ell≤R^2/sqrt Q*ell-R:=by
  have ep:0≤ell:=(by positivity : 0≤4*sqrt Q/(3*R)).trans large
  have mp:0<R/2:=by positivity
  have mC:R/2≤C:=by linarith
  let u:=rectangle (Q:=Q) (R:=R) mp mC ep
  have BB:BddBelow (energySet Q R C ell):=⟨_,by
    rintro z ⟨v,rfl⟩
    exact shell_path_bound qp Rp RC large v⟩
  have In:renLength u∈energySet Q R C ell:=⟨u,rfl⟩
  constructor
  · exact le_csInf ⟨_,In⟩ (by rintro z ⟨v,rfl⟩;exact shell_path_bound qp Rp RC large v)
  · have H:=csInf_le BB In
    have E:renLength u=R^2/sqrt Q*ell-R:=by
      rw [show renLength u=renLength (rectangle mp mC ep) by rfl,rectangle_length]
      unfold horiz
      rw [max_eq_left (by linarith : R/2≤R)]
      ring
    exact H.trans_eq E

theorem point_path_bound {Q C ell:ℝ}(qp:0<Q)(Cp:0<C)(ep:0<ell)
    (u:UPath Q 0 C ell):
    -16*sqrt Q/(9*ell)≤renLength u:=by
  have h:=path_bound qp Cp.le u
  rw [max_eq_right u.mp.le] at h
  simp only [horiz,max_eq_right u.mp.le] at h
  have d:=sq_nonneg (u.m-4*sqrt Q/(3*ell))
  have D:0≤(u.m-4*sqrt Q/(3*ell))^2*ell/sqrt Q:=
    div_nonneg (mul_nonneg d ep.le) (sqrt_nonneg _)
  have E:(u.m-4*sqrt Q/(3*ell))^2*ell/sqrt Q=
      u.m^2/sqrt Q*ell-8*u.m/3+16*sqrt Q/(9*ell):=by
    field_simp [ep.ne',(sqrt_pos.2 qp).ne'] <;>ring
  rw [E] at D
  have B:-(16*sqrt Q/(9*ell))≤u.m^2/sqrt Q*ell-8*u.m/3:=by linarith only [D]
  rw [show -16*sqrt Q/(9*ell)= -(16*sqrt Q/(9*ell)) by ring]
  exact B.trans h

theorem point_measured_bounds {Q C ell:ℝ}(qp:0<Q)(Cp:0<C)(ep:0<ell):
    -16*sqrt Q/(9*ell)≤measuredLength Q 0 C ell ∧
    measuredLength Q 0 C ell≤0:=by
  let m:=min C (sqrt Q/ell)
  have mp:0<m:=lt_min Cp (div_pos (sqrt_pos.2 qp) ep)
  have mC:m≤C:=min_le_left _ _
  let u:=rectangle (Q:=Q) (R:=0) mp mC ep.le
  have In:renLength u∈energySet Q 0 C ell:=⟨u,rfl⟩
  have BB:BddBelow (energySet Q 0 C ell):=⟨_,by
    rintro z ⟨v,rfl⟩
    exact point_path_bound qp Cp ep v⟩
  constructor
  · exact le_csInf ⟨_,In⟩ (by rintro z ⟨v,rfl⟩;exact point_path_bound qp Cp ep v)
  · apply (csInf_le BB In).trans
    have h:m≤sqrt Q/ell:=min_le_right _ _
    have e:m*ell≤sqrt Q:=(le_div_iff₀ ep).mp h
    have F:m^2/sqrt Q*ell≤m:=by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (sqrt_pos.2 qp)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left e mp.le]
    -- use the actual rectangular length
    change renLength (rectangle mp mC ep.le)≤0
    rw [rectangle_length]
    simp only [horiz,max_eq_right mp.le]
    linarith

#print axioms path_bound
#print axioms shell_measured_bounds
#print axioms point_measured_bounds
end AdS5CFT4.Moduli.UniformShell.String
