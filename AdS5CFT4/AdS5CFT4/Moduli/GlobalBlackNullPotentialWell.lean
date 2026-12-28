import AdS5CFT4.Moduli.GlobalBlackNullCircles

/-! Beyond the sign of the linearized radial potential curvature, the
upper critical point is surrounded by an actual strict local well.
Any continuous future null curve satisfying the exact conserved radial
constraint at sufficiently low excess energy cannot pass either
barrier. This is a conditional selected radial trapping statement,
not dynamical stability of the whole black hole or a spectral claim.
-/
noncomputable section
namespace AdS5CFT4.Moduli.GlobalBlackNull
open Set Real

theorem actual_well {μ κ v:ℝ}(h:μ<κ)(cv:middle μ κ<v)(V:critPoly μ κ v=0)
    {y:ℝ}(cy:middle μ κ<y)(different:y≠v):
    potential μ κ v<potential μ κ y:=by
  have cp:=middle_pos h
  have mono:=critical_right_increasing h
  rcases lt_or_gt_of_ne different with yv|vy
  · have C:ContinuousOn (potential μ κ) (Icc y v):=by
      unfold potential lapse
      fun_prop (disch:=intro x hx;exact (cp.trans (cy.trans_le hx.1)).ne')
    have A:StrictAntiOn (potential μ κ) (Icc y v):=by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) C
      intro x hx;rw [interior_Icc] at hx
      have xp:=cp.trans (cy.trans hx.1)
      have N:=mono (cy.trans hx.1).le cv.le hx.2
      rw [V] at N
      rw [(potential_jet μ κ xp).deriv]
      exact div_neg_of_neg_of_pos N (pow_pos xp _)
    exact A (left_mem_Icc.mpr yv.le) (right_mem_Icc.mpr yv.le) yv
  · have C:ContinuousOn (potential μ κ) (Icc v y):=by
      unfold potential lapse
      fun_prop (disch:=intro x hx;exact (cp.trans (cv.trans_le hx.1)).ne')
    have A:StrictMonoOn (potential μ κ) (Icc v y):=by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) C
      intro x hx;rw [interior_Icc] at hx
      have xp:=cp.trans (cv.trans hx.1)
      have N:=mono cv.le (cv.trans hx.1).le hx.1
      rw [V] at N
      rw [(potential_jet μ κ xp).deriv]
      exact div_pos N (pow_pos xp _)
    exact A (left_mem_Icc.mpr vy.le) (right_mem_Icc.mpr vy.le) vy

/-- An actual low-excess-energy interval bounded by two finite exterior
barriers. The exact normalized null radial constraint restricts
accessible y to Vnorm≤e; no extrapolation of a harmonic oscillator
approximation is used. -/
theorem true_well_barriers {μ κ v:ℝ}(mp:0<μ)(h:μ<κ)
    (cv:middle μ κ<v)(V:critPoly μ κ v=0):
    ∃ l r e:ℝ,2*μ<l ∧ l<v ∧ v<r ∧
    potential μ κ v<e ∧ e<potential μ κ l ∧ e<potential μ κ r := by
  have vp:0<v:=(middle_pos h).trans cv
  have VE:2*μ<v:=(critical_exterior mp (mp.trans h).le vp V).1
  let l:ℝ:=(max (2*μ) (middle μ κ)+v)/2
  let r:ℝ:=v+1
  have M:max (2*μ) (middle μ κ)<v:=max_lt VE cv
  have lv:l<v:=by unfold l;linarith
  have lc:middle μ κ<l:=by
    unfold l;linarith [le_max_right (2*μ) (middle μ κ)]
  have lext:2*μ<l:=by
    unfold l;linarith [le_max_left (2*μ) (middle μ κ)]
  have vr:v<r:=by unfold r;linarith
  have P:=actual_well h cv V lc lv.ne
  have Q:=actual_well h cv V (cv.trans vr) vr.ne'
  let e:ℝ:=(potential μ κ v+min (potential μ κ l) (potential μ κ r))/2
  have E:potential μ κ v<min (potential μ κ l) (potential μ κ r):=lt_min P Q
  refine ⟨l,r,e,lext,lv,vr,?_,?_,?_⟩
  · unfold e;linarith
  · unfold e;linarith [min_le_left (potential μ κ l) (potential μ κ r)]
  · unfold e;linarith [min_le_right (potential μ κ l) (potential μ κ r)]

/-- Exact finite barrier exclusion for a continuous radial path with
conserved charges satisfying the selected null relation. This applies
to any path that stays in the exterior chart and starts inside the
well. The theorem does not assert existence of arbitrary perturbations. -/
theorem cannot_escape_well {μ κ J e l r a b:ℝ}(Jp:0<J)(ab:a≤b)
    (barL:e<potential μ κ l)(barR:e<potential μ κ r)
    (y dy:ℝ→ℝ)(c:ContinuousOn y (Icc a b))
    (start:l<y a ∧ y a<r)
    (radial:∀s∈Icc a b,0<y s ∧
      dy s^2=4*y s*J^2*(e-potential μ κ (y s))):
    ∀ s∈Icc a b,l<y s ∧ y s<r:=by
  have allowed(s:ℝ)(hs:s∈Icc a b):potential μ κ (y s)≤e:=by
    obtain ⟨sp,H⟩:=radial s hs
    by_contra N
    have E:4*y s*J^2*(e-potential μ κ (y s))<0 :=
      mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr (lt_of_not_ge N))
    linarith [sq_nonneg (dy s)]
  intro s hs
  have cc:ContinuousOn y (Icc a s):=c.mono fun t ht ↦ ⟨ht.1,ht.2.trans hs.2⟩
  constructor
  · by_contra N
    obtain ⟨t,ht,E⟩:=intermediate_value_Icc' hs.1 cc ⟨le_of_not_gt N,start.1.le⟩
    have A:=allowed t ⟨ht.1,ht.2.trans hs.2⟩
    rw [E] at A
    exact barL.not_ge A
  · by_contra N
    obtain ⟨t,ht,E⟩:=intermediate_value_Icc hs.1 cc ⟨start.2.le,le_of_not_gt N⟩
    have A:=allowed t ⟨ht.1,ht.2.trans hs.2⟩
    rw [E] at A
    exact barR.not_ge A

#print axioms actual_well
#print axioms true_well_barriers
#print axioms cannot_escape_well
end AdS5CFT4.Moduli.GlobalBlackNull
