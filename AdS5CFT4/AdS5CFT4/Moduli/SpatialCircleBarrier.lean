import AdS5CFT4.Moduli.SpatialCircleSchwinger
/-! Positive minimum static barrier strictly below the upper local
DBI threshold in the same neutral spatial cigar. The lower tension
threshold is independent; thus between E_s and E_c the actual
constrained connected static potential has a positive barrier yet
an allowed asymptotically negative branch. No Euclidean instanton
rate or dominance criterion is asserted. -/
noncomputable section
namespace AdS5CFT4.Moduli.SpatialCircle.String
open Real Filter Set MeasureTheory
open scoped Topology Interval

def radialK(m R:ℝ):ℝ:=R-4*m/3+m^4/(3*R^3)

theorem radialK_actual {m R:ℝ}(mp:0<m)(mr:m≤R):
    (∫r in m..R,1-(m/r)^4)=radialK m R:=by
  have f (r:ℝ):(m/r)^4=m^4*(1/r^4):=by rw [div_pow];ring
  simp_rw [f]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((inv_four_integrable mp mr).const_mul _),intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,inv_four_integral mp mr]
  simp only [smul_eq_mul,mul_one,radialK]
  field_simp [mp.ne',(mp.trans_le mr).ne']
  <;>ring

theorem radialK_factor {m R:ℝ}(rp:0<R):
    radialK m R=(R-m)^2*(3*R^2+2*R*m+m^2)/(3*R^3):=by
  unfold radialK
  field_simp [rp.ne'];ring

theorem radialK_nonneg {m R:ℝ}(mp:0<m)(mr:m≤R):0≤radialK m R:=by
  rw [radialK_factor (mp.trans_le mr)]
  positivity [mp.trans_le mr]

theorem radialK_pos {m R:ℝ}(mp:0<m)(mr:m<R):0<radialK m R:=by
  rw [radialK_factor (mp.trans mr)]
  have d:=sub_pos.mpr mr
  positivity [mp.trans mr]

theorem radialK_antitone {m n R:ℝ}(mp:0<m)(mn:m≤n)(nr:n≤R):
    radialK n R≤radialK m R:=by
  have np:=mp.trans_le mn
  have rp:=np.trans_le nr
  have h1:m+n≤2*R:=by linarith
  have h2:m^2+n^2≤2*R^2:=by
    linarith [pow_le_pow_left₀ mp.le (mn.trans nr) 2,pow_le_pow_left₀ np.le nr 2]
  have h:0≤4/3-(m+n)*(m^2+n^2)/(3*R^3):=by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by positivity)).mpr
    have p:=mul_le_mul h1 h2 (by positivity : 0≤m^2+n^2) (by positivity:0≤2*R)
    linarith
  have e:radialK m R-radialK n R=(n-m)*(4/3-(m+n)*(m^2+n^2)/(3*R^3)):=by
    unfold radialK;ring
  rw [←sub_nonneg,e]
  exact mul_nonneg (sub_nonneg.mpr mn) h

theorem branch_K_bound {L H m R:ℝ}(lp:0<L)(hp:0<H)(hm:H<m)(mr:m≤R)
    (v:ℝ→ℝ)(vp:∀r∈Icc m R,0≤v r)
    (iv:IntervalIntegrable v volume m R)
    (ie:IntervalIntegrable (fun r=>optical L H r (v r) 1) volume m R):
    horizontal L m*(∫r in m..R,v r)+radialK m R≤∫r in m..R,optical L H r (v r) 1:=by
  have mp:=hp.trans hm
  have h:ContinuousOn (fun r:ℝ=>m/r) (Icc m R):=
    continuousOn_const.div continuousOn_id (fun r hr=>(mp.trans_le hr.1).ne')
  have hc:ContinuousOn (fun r:ℝ=>1-(m/r)^4) (Icc m R):=continuousOn_const.sub (h.pow 4)
  have ic:=hc.intervalIntegrable_of_Icc (μ:=volume) mr
  have im:= (iv.const_mul (horizontal L m)).add ic
  have b(r:ℝ)(hr:r∈Icc m R):
      horizontal L m*v r+(1-(m/r)^4)≤optical L H r (v r) 1:=by
    linarith [calibrated_speed lp hp hm hr.1 (vp r hr)]
  have e:=intervalIntegral.integral_mono_on mr im ie b
  rw [intervalIntegral.integral_add (iv.const_mul _) ic,intervalIntegral.integral_const_mul,
    radialK_actual mp mr] at e
  exact e

theorem path_K_bound {L H R ell:ℝ}(lp:0<L)(hp:0<H)(u:UPath L H R ell):
    horizontal L u.m*ell+2*radialK u.m R≤renLength u+2*R:=by
  have a:=branch_K_bound lp hp u.mGT u.mLE u.dl u.dlNonneg u.dlInt u.leftAreaInt
  have b:=branch_K_bound lp hp u.mGT u.mLE u.dr u.drNonneg u.drInt u.rightAreaInt
  obtain ⟨d1,d2⟩:=branch_displacement u
  rw [d1] at a
  rw [d2] at b
  have h:horizontal L u.m*(u.left R+u.right R+u.bottom)=horizontal L u.m*ell:=by rw [u.width]
  unfold renLength
  linarith

private theorem choose_probe_floor {L H R α E:ℝ}(hr:H<R)(sub:E<upperField α L R):
    ∃m>H,m<R ∧ E<upperField α L m:=by
  have hc:Continuous (upperField α L):=by unfold upperField horizontal;fun_prop
  have hf:∀ᶠ m:ℝ in 𝓝[<] R,E<upperField α L m:=
    ((hc.continuousAt (x:=R)).tendsto.eventually_const_lt sub).filter_mono nhdsWithin_le_nhds
  have hg:∀ᶠ m:ℝ in 𝓝[<] R,H<m:=(eventually_gt_nhds hr).filter_mono nhdsWithin_le_nhds
  have hh:∀ᶠ m:ℝ in 𝓝[<] R,m∈Iio R:=self_mem_nhdsWithin
  obtain ⟨m,h₁,h₂,h₃⟩:=(hg.and (hh.and hf)).exists
  exact ⟨m,h₁,h₂,h₃⟩

/-- A genuine strictly positive static barrier for every positive field
below the local DBI critical field. It is a lower bound on every
admissible competitor at a suitably chosen separation, hence on the
variational minimum, not merely on a stationary candidate. -/
theorem positive_minimum_barrier {L H R α E:ℝ}
    (lp:0<L)(hp:0<H)(hr:H<R)(ap:0<α)(ep:0≤E)(sub:E<upperField α L R):
    ∃ell>0,0<tiltedPotential α L H R E ell:=by
  obtain ⟨m,hm,mr,hE⟩:=choose_probe_floor hr sub
  have tp:0<stringTension α:=inv_pos.mpr (stringScale_pos ap)
  let C:=stringTension α*radialK m R
  have cp:0<C:=mul_pos tp (radialK_pos (hp.trans hm) mr)
  let ell:=C/(E+1)
  have ellp:0<ell:=div_pos cp (by positivity)
  have Ebound:E*ell≤C:=by unfold ell;field_simp [show E+1≠0 by positivity];nlinarith
  let gap:=min ((upperField α L m-E)*ell) C
  have gapP:0<gap:=lt_min (mul_pos (sub_pos.mpr hE) ellp) cp
  have all(u:UPath L H R ell):
      gap≤stringTension α*(renLength u+2*R)-E*ell:=by
    have h:=mul_le_mul_of_nonneg_left (path_K_bound lp hp u) tp.le
    by_cases he:m≤u.m
    · have a:=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (horizontal_mono lp (hp.trans hm) he) tp.le) ellp.le
      have kn:0≤radialK u.m R:=radialK_nonneg (hp.trans u.mGT) u.mLE
      have k:=mul_nonneg tp.le kn
      have gm:gap≤(upperField α L m-E)*ell:=min_le_left _ _
      unfold upperField at gm
      linarith
    · have a:=mul_nonneg tp.le (mul_nonneg (by unfold horizontal;positivity) ellp.le :
          0≤horizontal L u.m*ell)
      have kn:=radialK_antitone (hp.trans u.mGT) (le_of_not_ge he) mr.le
      have k:=mul_le_mul_of_nonneg_left kn tp.le
      have gm:gap≤C:=min_le_right _ _
      unfold C at Ebound gm
      linarith
  let target:=(gap+E*ell)/stringTension α-2*R
  have lower:target≤measuredLength L H R ell:=by
    unfold measuredLength
    apply le_csInf
    · exact ⟨renLength (rectangularPath (L:=L) hp hm mr.le ellp.le),⟨_,rfl⟩⟩
    · rintro z ⟨u,rfl⟩
      unfold target
      have h:=all u
      have h1:(gap+E*ell)/stringTension α≤renLength u+2*R:=(div_le_iff₀ tp).mpr (by linarith)
      linarith
  have e:=mul_le_mul_of_nonneg_left lower tp.le
  have id:stringTension α*target=gap+E*ell-2*R*stringTension α:=by
    unfold target
    field_simp [tp.ne']
    <;>ring
  rw [id] at e
  refine ⟨ell,ellp,?_⟩
  unfold tiltedPotential
  linarith

theorem minimum_barrier_agrees_DBI {L H R α E:ℝ}
    (lp:0<L)(hp:0<H)(hr:H<R)(ap:0<α)(ep:0≤E):
    (∃ell>0,0<tiltedPotential α L H R E ell) ↔
      0< -(probeDBI L H R α E).det:=by
  rw [DBI_real_nondegenerate lp hp hr ap ep]
  constructor
  · rintro ⟨ell,ellp,he⟩
    by_contra h
    exact (not_lt_of_ge (no_barrier_above_upper lp hp hr ap ellp.le (le_of_not_gt h))) he
  · exact positive_minimum_barrier lp hp hr ap ep

theorem window {L H R α E:ℝ}
    (lp:0<L)(hp:0<H)(hr:H<R)(ap:0<α)
    (a:lowerField α L H<E)(b:E<upperField α L R):
    (∃ell>0,0<tiltedPotential α L H R E ell) ∧
      Tendsto (tiltedPotential α L H R E) atTop atBot:=by
  have e:0≤E:=((thresholds_separated lp hp hr ap).1.trans a).le
  exact ⟨positive_minimum_barrier lp hp hr ap e b,separation_allowed_above_lower lp hp hr ap a⟩

#print axioms minimum_barrier_agrees_DBI
#print axioms window
end AdS5CFT4.Moduli.SpatialCircle.String
