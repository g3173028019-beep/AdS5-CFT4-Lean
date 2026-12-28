import AdS5CFT4.Perturbative.HopfSpinString

/-! # Exact uniform-charge decomposition of the string phase-space constraints

At the AdS center in static global time, the conformal (Hamiltonian)
constraints are P·X'=0 and E²=P²+λ X'² on the same round S³ ⊂ S⁵.
We solve the first for the fiber slope, and retain the full transverse
momentum and quartic correction in the positive Hamiltonian. The round
metric is the previously derived induced metric, not a free spin-chain ansatz.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.LongWave
open Complex Real Penrose
open scoped ComplexConjugate BigOperators
set_option linter.unusedSimpArgs false

def dot (u v : Spinor) := (sip u v).re
def K (u : Spinor) := phaseV 1 u
def mix (p : ℝ) (u : Spinor) (q : ℝ) (v : Spinor) : Spinor :=
  fun b=>(p:ℂ)*u b+(q:ℂ)*v b
theorem dot_sphere (u v : Spinor) : inner ℝ (s5 u) (s5 v)=dot u v := s5_induced u v
theorem dot_sym (u v : Spinor) : dot u v=dot v u := by rw [dot,sip_swap v u];rfl
theorem dot_self (u : Spinor) : dot u u=mag u := by rw [dot,sip_self,Complex.ofReal_re]
theorem fiber_dual (u v : Spinor) : dot (K u) v=(sip u v).im := by simpa [K,←dot_sphere] using phase_pair 1 u v
theorem fiber_norm (u : Spinor) : dot (K u) (K u)=mag u := by simpa [K,←dot_sphere] using phase_speed 1 u
theorem dot_mix (p q : ℝ) (u v w : Spinor) : dot (mix p u q v) w=p*dot u w+q*dot v w := by
  simp [mix,dot,sip,Fintype.sum_bool,Complex.mul_re,Complex.mul_im];ring
theorem mix_dot (p q : ℝ) (u v w : Spinor) : dot w (mix p u q v)=p*dot w u+q*dot w v := by
  rw [dot_sym w _,dot_mix,dot_sym u w,dot_sym v w]

def horizontal (u v : Spinor) := mix 1 v (-(sip u v).im) (K u)

theorem decomposed (u v : Spinor) (hu : mag u=1) :
    dot (K u) (horizontal u v)=0 ∧ mag (horizontal u v)=(∑ q : Fin 3,(dbloch u v q)^2)/4 := by
  have proj : dot (K u) (horizontal u v)=0 := by
    simp [horizontal,mix_dot,fiber_dual u v,fiber_norm,hu]
  refine ⟨proj,?_⟩
  rw [←dot_self,show horizontal u v=mix 1 v (-(sip u v).im) (K u) from rfl,dot_mix,←show horizontal u v=mix 1 v (-(sip u v).im) (K u) from rfl,proj]
  simp [horizontal,mix_dot,dot_self,dot_sym v (K u),fiber_dual,hopf_tangent,hu]
  ring

def momentum (u πt : Spinor) (J p : ℝ) := mix J (K u) p πt
def slope (u w : Spinor) (a : ℝ) := mix 1 w a (K u)

theorem mixed_constraint {u πt w : Spinor} (hu : mag u=1)
    (hπ : dot (K u) πt=0) (hw : dot (K u) w=0) (J p a : ℝ) :
    dot (momentum u πt J p) (slope u w a)=J*a+p*dot πt w := by
  simp [momentum,slope,dot_mix,mix_dot,hw,dot_sym πt (K u),hπ,fiber_norm,hu];ring

theorem norm_constraint {u πt w : Spinor} (hu : mag u=1)
    (hπ : dot (K u) πt=0) (hw : dot (K u) w=0) (J p a lam : ℝ) :
    dot (momentum u πt J p) (momentum u πt J p)+lam*dot (slope u w a) (slope u w a)=
    J^2+p^2*mag πt+lam*(mag w+a^2) := by
  unfold momentum slope
  simp only [dot_mix,mix_dot]
  rw [dot_sym πt (K u),dot_sym w (K u)]
  simp only [hw,hπ,fiber_norm,hu,dot_self]
  rw [show mag (K u)=1 from ((dot_self (K u)).symm.trans (fiber_norm u)).trans hu]
  ring

theorem solve_uniform {u πt w : Spinor} (hu : mag u=1)
    (hπ : dot (K u) πt=0) (hw : dot (K u) w=0) {J : ℝ} (j : J≠0) (p a lam et : ℝ) :
    (dot (momentum u πt J p) (slope u w a)=0 ∧
       et^2=dot (momentum u πt J p) (momentum u πt J p)+lam*dot (slope u w a) (slope u w a)) ↔
    (a= -p*dot πt w/J ∧ et^2=J^2+p^2*mag πt+lam*(mag w+(p*dot πt w/J)^2)) := by
  rw [mixed_constraint hu hπ hw,norm_constraint hu hπ hw]
  constructor
  · rintro ⟨c,e⟩
    have h : a= -p*dot πt w/J:=by apply (eq_div_iff j).2;linarith
    exact ⟨h,by rw [h] at e;linear_combination e⟩
  · rintro ⟨rfl,e⟩
    constructor
    · field_simp;ring
    · linear_combination e

/-- The canonical one-form, including the actual derivative of the time-dependent
fiber phase a. No transverse momentum is silently set to zero. -/
theorem canonical_one_form {u πt : Spinor} (hu : mag u=1)
    (hπ : dot (K u) πt=0) (J p a : ℝ) (v : Spinor) :
    dot (momentum u πt J p) (slope u v a)=J*(a+(sip u v).im)+p*dot πt v := by
  simp [momentum,slope,dot_mix,mix_dot,fiber_norm,hu,fiber_dual u v,dot_sym πt (K u),hπ]
  ring

end AdS5CFT4.Perturbative.LongWave
#print axioms AdS5CFT4.Perturbative.LongWave.solve_uniform
#print axioms AdS5CFT4.Perturbative.LongWave.canonical_one_form
