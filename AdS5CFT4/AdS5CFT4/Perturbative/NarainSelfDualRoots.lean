import AdS5CFT4.Perturbative.NarainRadiusDuality
import Mathlib.Algebra.Group.Int.Units

/-! The dimension-one chiral lattice roots of the c=1 compact
boson. Existence is equivalent to the genuine self-dual radius,
not inferred from a presumed enhanced spacetime spectrum. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Narain

theorem chiral_weight_diff {R α:ℝ}(hR:R≠0)(hα:α≠0)(n w:ℤ):
    hLeft R α n w-hRight R α n w=(n:ℝ)*w:=by
  have H:=(chiral_energy hR hα 0 n w 0).2
  rw [level_momentum hR hα] at H
  exact H.symm

theorem left_root_condition {R α:ℝ}(hR:0<R)(hα:0<α)(n w:ℤ)
    (hp:pRight R α n w=0)(hh:hLeft R α n w=1):
    R=Real.sqrt α ∧ ((n=1∧w=1)∨(n= -1∧w= -1)):=by
  have H0:hRight R α n w=0:=by simp [hRight,hp]
  have E:=chiral_weight_diff hR.ne' hα.ne' n w
  rw [hh,H0,sub_zero] at E
  have H:n*w=1:=by exact_mod_cast E.symm
  have Z:=Int.mul_eq_one_iff_eq_one_or_neg_one.mp H
  refine ⟨?_,Z⟩
  have R2:R^2=α:=by
    rcases Z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · norm_num [pRight] at hp
      field_simp [hR.ne',hα.ne'] at hp
      linarith
    · norm_num [pRight] at hp
      field_simp [hR.ne',hα.ne'] at hp
      linarith
  rw [←R2,Real.sqrt_sq hR.le]

theorem left_root_exists {α:ℝ}(hα:0<α):
    pRight (Real.sqrt α) α 1 1=0 ∧ hLeft (Real.sqrt α) α 1 1=1 ∧
    pRight (Real.sqrt α) α (-1) (-1)=0 ∧ hLeft (Real.sqrt α) α (-1) (-1)=1:=by
  have R:=Real.sqrt_pos.mpr hα
  have E:=Real.sq_sqrt hα.le
  unfold pRight hLeft pLeft
  norm_num
  constructor
  · field_simp [hα.ne',R.ne']
    linarith
  constructor
  · rw [←E,Real.sqrt_sq R.le]
    field_simp [R.ne']
    ring
  constructor
  · field_simp [R.ne',hα.ne']
    linarith
  · rw [←E,Real.sqrt_sq R.le]
    field_simp [R.ne']
    ring

theorem chiral_left_root_charge {α:ℝ}(hα:0<α):
    pLeft (Real.sqrt α) α 1 1=2/Real.sqrt α ∧
    pLeft (Real.sqrt α) α (-1) (-1)= -(2/Real.sqrt α):=by
  have R:=Real.sqrt_pos.mpr hα
  have E:=Real.sq_sqrt hα.le
  unfold pLeft
  rw [←E,Real.sqrt_sq R.le]
  constructor <;>push_cast <;>field_simp [R.ne'] <;>ring

theorem self_dual_radius {R α:ℝ}(hR:0<R)(hα:0<α):
    dualR R α=R↔R=Real.sqrt α:=by
  constructor
  · intro h
    have E:α=R^2:=by
      unfold dualR at h
      exact (div_eq_iff hR.ne').mp h |>.trans (by ring)
    rw [E,Real.sqrt_sq hR.le]
  · rintro rfl
    unfold dualR
    rw [div_eq_iff (Real.sqrt_pos.mpr hα).ne']
    rw [←pow_two,Real.sq_sqrt hα.le]

theorem reverse_winding (R α:ℝ)(n w:ℤ):
    pLeft R α n (-w)=pRight R α n w ∧ pRight R α n (-w)=pLeft R α n w:=by
  unfold pLeft pRight
  constructor <;>push_cast <;>ring

/-- Right-chiral roots classified by the actual reflection of
winding charge, not separate assumed symmetry. -/
theorem right_root_condition {R α:ℝ}(hR:0<R)(hα:0<α)(n w:ℤ)
    (hp:pLeft R α n w=0)(hh:hRight R α n w=1):
    R=Real.sqrt α ∧ ((n=1∧w= -1)∨(n= -1∧w=1)):=by
  have ⟨A,B⟩:=reverse_winding R α n w
  have E:hLeft R α n (-w)=1:=by unfold hLeft;rw [A];exact hh
  have ⟨H,K⟩:=left_root_condition hR hα n (-w) (B.trans hp) E
  refine ⟨H,?_⟩
  rcases K with ⟨hn,hw⟩|⟨hn,hw⟩
  · exact Or.inl ⟨hn,by omega⟩
  · exact Or.inr ⟨hn,by omega⟩

#print axioms left_root_condition
#print axioms left_root_exists
#print axioms right_root_condition
#print axioms self_dual_radius
end AdS5CFT4.Perturbative.Narain
