import AdS5CFT4.Gauge.BulkSoundMaster

/-! # Independent acoustic gradient hierarchy of the original gravitational master
The displayed ingoing profile leaves a verified exact q² remainder, uniform
on the closed radial interval. The frequency jet at its Dirichlet zero is
not postulated from the boundary fluid. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound
open Complex Filter Set
def y0 (c u : ℂ) := (1+u^2-3*c^2)/4
def y1 (c u : ℂ) := -I*c*f u/2
def trialY (c q u : ℂ) := y0 c u+q*y1 c u

theorem trial_derivative (c q u : ℂ) :
    HasDerivAt (trialY c q) (u/2+q*I*c*u) u ∧
    HasDerivAt (fun u=>u/2+q*I*c*u) (1/2+q*I*c) u := by
  constructor
  · have v:=(hasDerivAt_id' u).pow 2
    have h0:=(((hasDerivAt_const u (1:ℂ)).add v).sub_const (3*c^2)).div_const 4
    have h1:=((((hasDerivAt_const u (1:ℂ)).sub v).const_mul (-I*c)).div_const 2).const_mul q
    convert h0.add h1 using 1 <;> first | rfl | ring
  · convert ((hasDerivAt_id' u).div_const 2).add ((hasDerivAt_id' u).const_mul (q*I*c)) using 1 <;> first | rfl | ring

theorem exact_trial_residual {u : ℂ} (hp : 1+u≠0) (c q : ℂ) :
    regular c q u (trialY c q u) (u/2+q*I*c*u) (1/2+q*I*c)=
    q^2*(-2*c^2*u^3*(3*c^2-2)+r c u/(1+u)*trialY c q u) := by
  unfold regular trialY y0 y1 f g n;field_simp [hp];ring_nf;simp [I_sq];ring

theorem horizon_trial (c q : ℂ) : trialY c q 1=(2-3*c^2)/4 := by unfold trialY y0 y1 f;ring
theorem boundary_trial (c q : ℂ) : trialY c q 0=(1-3*c^2)/4-I*c*q/2 := by unfold trialY y0 y1 f;ring

/-- When w=q(c+q d), the two first Dirichlet coefficients vanish exactly
when c has either real acoustic sign and d=−i/3. -/
theorem homogeneous_UV (c d : ℂ) :
    1-3*c^2=0 ∧ -3*c*d/2-I*c/2=0 ↔ c^2=1/3 ∧ d= -I/3 := by
  constructor
  · rintro ⟨a,b⟩
    have hc : c≠0 := by intro e;simpa [e] using a
    have e : c*(3*d+I)=0 := by linear_combination -2*b
    have v:3*d+I=0 := (mul_eq_zero.mp e).resolve_left hc
    exact ⟨by linear_combination -a/3,by linear_combination v/3⟩
  · rintro ⟨a,rfl⟩;constructor
    · rw [a];norm_num
    · ring

#print axioms exact_trial_residual
#print axioms homogeneous_UV
end AdS5CFT4.Gauge.BulkSound
