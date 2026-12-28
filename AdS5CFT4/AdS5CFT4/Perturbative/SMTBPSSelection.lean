import AdS5CFT4.Perturbative.NarainLaurentResidue

/-! Finite-color near-BPS bosonic sector on R×S³.
The independent physical input is the original free spherical
harmonics of the conformally coupled SYM scalar and Coulomb
gauge vector in Harmark–Wintergerst arXiv:1912.05554v2
Eqs.(4),(8)–(10). This measures the exact free charge
constraint mode by mode; full interacting transverse
vector-harmonic sum will remain a separate input. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SMT
open Complex
open scoped ComplexConjugate

def scalarOmega(s:ℕ):ℝ:=s+1
def scalarCharge(q:Bool)(delta:ℝ):ℝ:=(if q then 1 else 0)-delta

def freeEnergy(w:ℝ)(φ π:ℂ):ℝ:=normSq π+w^2*normSq φ
def angularCharge(k:ℝ)(φ π:ℂ):ℝ:= -2*k*(φ*π).im
def excess(w k:ℝ)(φ π:ℂ):ℝ:=freeEnergy w φ π-angularCharge k φ π
def completed(w k:ℝ)(φ π:ℂ):ℝ:=
  normSq (π+I*(k:ℂ)*conj φ)+(w^2-k^2)*normSq φ

theorem actual_completion(w k:ℝ)(φ π:ℂ):excess w k φ π=completed w k φ π:=by
  unfold excess freeEnergy angularCharge completed
  simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
  ring

theorem completion_nonnegative(w k:ℝ)(φ π:ℂ)(h:k^2≤w^2):
    0≤excess w k φ π:=by
  rw [actual_completion]
  unfold completed
  exact add_nonneg (Complex.normSq_nonneg _) (mul_nonneg (sub_nonneg.mpr h) (Complex.normSq_nonneg _))

theorem positive_gap_zero(w k:ℝ)(φ π:ℂ)(h:k^2<w^2)
    (H:excess w k φ π=0):φ=0∧π=0:=by
  rw [actual_completion] at H
  unfold completed at H
  have A:=Complex.normSq_nonneg (π+I*(k:ℂ)*conj φ)
  have B:=Complex.normSq_nonneg φ
  have C:0<w^2-k^2:=sub_pos.mpr h
  have Z:normSq φ=0:=by
    by_contra N
    have D:0<normSq φ:=lt_of_le_of_ne B (Ne.symm N)
    nlinarith [mul_pos C D]
  have E:φ=0:=Complex.normSq_eq_zero.mp Z
  subst φ
  simp only [map_zero,mul_zero,add_zero,Complex.normSq_zero,zero_mul,add_zero] at H
  exact ⟨rfl,Complex.normSq_eq_zero.mp H⟩

theorem true_scalar_gap(s:ℕ)(q:Bool)(delta:ℝ)(h1:-(s:ℝ)≤delta)(h2:delta≤s):
    (scalarCharge q delta)^2≤(scalarOmega s)^2:=by
  cases q <;>simp [scalarCharge,scalarOmega]
  all_goals nlinarith [mul_nonneg (show 0≤(s:ℝ)+delta by linarith) (show 0≤(s:ℝ)-delta by linarith)]

theorem scalar_gap_equality(s:ℕ)(q:Bool)(delta:ℝ)(h1:-(s:ℝ)≤delta)(h2:delta≤s):
    scalarCharge q delta^2=scalarOmega s^2 ↔ q=true∧delta= -(s:ℝ):=by
  cases q
  · simp [scalarCharge,scalarOmega]
    nlinarith [mul_nonneg (show 0≤(s:ℝ)+delta by linarith) (show 0≤(s:ℝ)-delta by linarith)]
  · simp [scalarCharge,scalarOmega]
    constructor
    · intro H
      have A:(delta+(s:ℝ))*(delta-(s:ℝ)-2)=0:=by nlinarith
      rcases mul_eq_zero.mp A with L|R <;>linarith
    · intro H;rw [H];ring

/-- Nonzero free excess-zero scalar modes are exactly the
highest-weight m=-J, mtilde=J of the first complex scalar;
delta=m-mtilde=-s, s=2J. -/
theorem surviving_scalar(s:ℕ)(q:Bool)(delta:ℝ)(φ π:ℂ)
    (h1:-(s:ℝ)≤delta)(h2:delta≤s)(hφ:φ≠0)
    (H:excess (scalarOmega s) (scalarCharge q delta) φ π=0):
    q=true∧delta= -(s:ℝ)∧π= -I*(scalarOmega s:ℂ)*conj φ:=by
  have A:=true_scalar_gap s q delta h1 h2
  have E:scalarCharge q delta^2=scalarOmega s^2:=by
    by_contra N
    exact hφ (positive_gap_zero _ _ _ _ (lt_of_le_of_ne A N) H).1
  obtain ⟨hq,hd⟩:=(scalar_gap_equality s q delta h1 h2).mp E
  subst q
  subst delta
  have S:scalarCharge true (-(s:ℝ))=scalarOmega s:=by simp [scalarCharge,scalarOmega];ring
  rw [S,actual_completion] at H
  have K:π+I*(scalarOmega s:ℂ)*conj φ=0:=by
    apply Complex.normSq_eq_zero.mp
    simpa [completed] using H
  refine ⟨rfl,rfl,?_⟩
  linear_combination K

theorem actual_vector_gap(s:ℕ)(delta:ℝ)
    (h1:-(s:ℝ)-1≤delta)(h2:delta≤(s:ℝ)+1):
    delta^2<((s:ℝ)+2)^2:=by
  nlinarith [mul_nonneg (show 0≤(s:ℝ)+1+delta by linarith)
    (show 0≤(s:ℝ)+1-delta by linarith)]

def canonMode(s:ℕ)(φ:ℂ):ℂ:=(Real.sqrt (2*scalarOmega s):ℂ)*φ

theorem physical_canonical_energy(s:ℕ)(φ π:ℂ)
    (H:π= -I*(scalarOmega s:ℂ)*conj φ):
    freeEnergy (scalarOmega s) φ π=scalarOmega s*normSq (canonMode s φ):=by
  rw [H]
  unfold freeEnergy canonMode
  simp [Complex.normSq_mul,Complex.normSq_neg,Complex.normSq_I,Complex.normSq_conj,
    Complex.normSq_ofReal]
  rw [Real.mul_self_sqrt (by unfold scalarOmega;positivity:0≤scalarOmega s)]
  ring

#print axioms actual_completion
#print axioms surviving_scalar
#print axioms actual_vector_gap
#print axioms physical_canonical_energy
end AdS5CFT4.Perturbative.SMT
