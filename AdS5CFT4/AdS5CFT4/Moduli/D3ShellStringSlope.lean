import AdS5CFT4.Moduli.D3ShellStringMinimum

/-! Uniform-in-cutoff large horizontal separation, for the original
connected radial graph infimum only. The continuous-source shell and
the actual coincident point stack have radically different slopes.
This is not a theorem of confinement in full quantum N=4 SYM.
Other Wilson configurations/topologies and finite multi-center
interacting gauge singlets do not fall into this comparison. -/
noncomputable section
namespace AdS5CFT4.Moduli.UniformShell.String
open Real Set

theorem shell_slope_bounds {α Q R C ell:ℝ}(ap:0<α)(qp:0<Q)(Rp:0<R)(RC:R≤C)
    (large:4*sqrt Q/(3*R)≤ell):
    |measuredEnergy α Q R C ell/ell-stringTension α*R^2/sqrt Q|≤
    stringTension α*(8*R/(3*ell)):=by
  have ep:0<ell:=(by positivity : 0<4*sqrt Q/(3*R)).trans_le large
  have t:0≤stringTension α:=(inv_pos.2 (stringScale_pos ap)).le
  obtain ⟨lo,hi⟩:=shell_measured_bounds qp Rp RC large
  have L:=div_le_div_of_nonneg_right lo ep.le
  have H:=div_le_div_of_nonneg_right hi ep.le
  have E:(R^2/sqrt Q*ell-8*R/3)/ell=R^2/sqrt Q-8*R/(3*ell):=by
    field_simp [ep.ne'] <;>ring
  have F:(R^2/sqrt Q*ell-R)/ell=R^2/sqrt Q-R/ell:=by
    field_simp [ep.ne'] <;>ring
  rw [E] at L;rw [F] at H
  have M:=mul_le_mul_of_nonneg_left L t
  have N:=mul_le_mul_of_nonneg_left H t
  rw [mul_sub] at M N
  unfold measuredEnergy
  rw [mul_div_assoc, mul_div_assoc (stringTension α) (R^2) (sqrt Q)]
  apply abs_le.mpr
  constructor
  · linarith
  · have S:0≤stringTension α*(R/ell):=mul_nonneg t (div_nonneg Rp.le ep.le)
    have U:0≤stringTension α*(8*R/(3*ell)):=mul_nonneg t (by positivity)
    linarith

theorem point_slope_bounds {α Q C ell:ℝ}(ap:0<α)(qp:0<Q)(Cp:0<C)(ep:0<ell):
    |measuredEnergy α Q 0 C ell/ell|≤stringTension α*(16*sqrt Q/(9*ell^2)):=by
  have t:0≤stringTension α:=(inv_pos.2 (stringScale_pos ap)).le
  obtain ⟨lo,hi⟩:=point_measured_bounds qp Cp ep
  have L:=div_le_div_of_nonneg_right lo ep.le
  have H:=div_le_div_of_nonneg_right hi ep.le
  rw [show -16*sqrt Q/(9*ell)/ell= -(16*sqrt Q/(9*ell^2)) by field_simp <;>ring] at L
  have M:=mul_le_mul_of_nonneg_left L t
  have N:=mul_le_mul_of_nonneg_left H t
  unfold measuredEnergy
  rw [mul_div_assoc]
  apply abs_le.mpr
  constructor
  · linarith
  · have U:0≤stringTension α*(16*sqrt Q/(9*ell^2)):=mul_nonneg t (by positivity)
    simpa using (show stringTension α*(measuredLength Q 0 C ell/ell)≤
      stringTension α*(16*sqrt Q/(9*ell^2)) by simpa using N.trans (by simpa using U))

/-- Simultaneously arbitrarily large width and arbitrary radial UV cutoff.
No interchange of an uncontrolled order of limits is used. -/
theorem shell_uniform_tension {α Q R:ℝ}(ap:0<α)(qp:0<Q)(Rp:0<R) :
    ∀ε:ℝ,0<ε→∃ell0:ℝ,0<ell0 ∧ ∀ell C:ℝ,ell0≤ell→R≤C→
      |measuredEnergy α Q R C ell/ell-stringTension α*R^2/sqrt Q|<ε:=by
  intro ε εp
  let K:=stringTension α*(8*R/3)
  have Kp:0<K:=mul_pos (inv_pos.2 (stringScale_pos ap)) (by positivity)
  let b:=max (4*sqrt Q/(3*R)) (2*K/ε)
  have bp:0<b:=(by positivity:0<2*K/ε).trans_le (le_max_right _ _)
  refine ⟨b,bp,?_⟩
  intro ell C he hC
  have ep:=bp.trans_le he
  have A:4*sqrt Q/(3*R)≤ell:=(le_max_left _ _).trans he
  have H:=shell_slope_bounds ap qp Rp hC A
  have B:2*K/ε≤ell:=(le_max_right _ _).trans he
  have E:2*K≤ell*ε:=(div_le_iff₀ εp).mp B
  have F:K/ell<ε:=(div_lt_iff₀ ep).mpr (by nlinarith only [E,Kp])
  exact H.trans_lt (by convert F using 1 <;> unfold K <;> ring)

theorem point_uniform_zero_tension {α Q:ℝ}(ap:0<α)(qp:0<Q):
    ∀ε:ℝ,0<ε→∃ell0:ℝ,0<ell0 ∧ ∀ell C:ℝ,ell0≤ell→0<C→
      |measuredEnergy α Q 0 C ell/ell|<ε:=by
  intro ε εp
  let K:=stringTension α*(16*sqrt Q/9)
  have Kp:0<K:=mul_pos (inv_pos.2 (stringScale_pos ap)) (by positivity)
  let b:=max 1 (2*K/ε)
  have bp:0<b:=(by norm_num:0<(1:ℝ)).trans_le (le_max_left _ _)
  refine ⟨b,bp,?_⟩
  intro ell C he Cp
  have ep:=bp.trans_le he
  have A:1≤ell:=(le_max_left _ _).trans he
  have B:2*K/ε≤ell:=(le_max_right _ _).trans he
  have E:2*K≤ell*ε:=(div_le_iff₀ εp).mp B
  have D:ell≤ell^2:=by nlinarith only [mul_nonneg ep.le (sub_nonneg.mpr A)]
  have F:K/ell^2<ε:=(div_lt_iff₀ (pow_pos ep _)).mpr
    (by nlinarith only [E,Kp,mul_le_mul_of_nonneg_right D εp.le])
  exact (point_slope_bounds ap qp Cp ep).trans_lt (by convert F using 1 <;> unfold K <;> ring)

#print axioms shell_uniform_tension
#print axioms point_uniform_zero_tension
end AdS5CFT4.Moduli.UniformShell.String
