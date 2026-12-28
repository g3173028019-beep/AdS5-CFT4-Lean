import AdS5CFT4.Localization.MagneticMehta
import AdS5CFT4.Localization.DyonicCircle
import AdS5CFT4.Localization.ExteriorCenter
/-! # All finite ranks: antisymmetric minuscule magnetic orbits
At m=0 use the physical localized north/south Vandermondes at conjugate
shifts, the θ-dependent classical Gaussian, and the Weyl orbit of the
traceless k-column coweight. For these coweights there is no lower
magnetic charge of the same center class. A non-minuscule loop may
receive screened contributions; no equality for such a line is claimed.
For A_(N−1) the fundamental electric line of the simply connected group
is compared to the corresponding magnetic line of the dual global form. -/
open Real Finset MeasureTheory UpperHalfPlane
open scoped BigOperators UpperHalfPlane MatrixGroups
noncomputable section
namespace AdS5CFT4.Localization.MinusculeMagnet
open ExteriorWilson MagneticMehta MagneticAlternant
def B {N : ℕ} (s : Finset (Fin N)) (i : Fin N) : ℝ := (if i∈s then 1 else 0)-(s.card:ℝ)/N
def z (τ : ℍ) : ℂ := (sqrt (π/τ.im):ℂ)*(-τ.re+τ.im*Complex.I)
def T (N k : ℕ) (τ : ℍ) := (∑s∈(univ : Finset (Fin N)).powersetCard k,unscreened (B s) (z τ))/partition N/(N.choose k:ℝ)
def E (N k : ℕ) (τ : ℍ) := extSU N k (sqrt (π/τ.im))/(N.choose k:ℝ)

theorem phase_norm (τ : ℍ) : ‖z τ‖^2=MagneticCircle.u τ.re τ.im := by
  rw [←Complex.normSq_eq_norm_sq];unfold z;rw [map_mul,Complex.normSq_ofReal,←sq,sq_sqrt (by positivity)]
  simp [Complex.normSq_apply,MagneticCircle.u];ring

theorem column {N : ℕ} (s : Finset (Fin N)) (u : ℂ) :
    unscreened (B s) u=centeredSourceIntegral s ‖u‖ := by
  rw [measured,centered_source];apply congrArg sourceIntegral;funext i
  unfold B charges;split <;>ring

theorem genuine_S (N k : ℕ) (τ : ℍ) : T N k τ=E N k (ModularGroup.S • τ) := by
  have P : sqrt (π/(ModularGroup.S • τ).im)=‖z τ‖ := by rw [DyonicCircle.S_parameter,←phase_norm,sqrt_sq (norm_nonneg _)]
  simp only [T,E,extSU,column,P]

theorem minuscule (N : ℕ) (m : Fin N → ℤ) :
    (∑i,m i)≤∑i,(m i)^2 := by
  apply sum_le_sum;intro i _
  rcases le_or_gt (m i) 0 with h|h
  · exact h.trans (sq_nonneg _)
  · have a : 0≤m i*(m i-1) := mul_nonneg h.le (by omega)
    nlinarith only [a]

theorem equality_iff (N : ℕ) (m : Fin N → ℤ) :
    (∑i,(m i)^2)=(∑i,m i) ↔ ∀i,m i=0 ∨ m i=1 := by
  have h (i : Fin N) : 0≤(m i)^2-m i := by
    rcases le_or_gt (m i) 0 with a|a
    · linarith only [sq_nonneg (m i),a]
    · have b : 0≤m i*(m i-1) := mul_nonneg a.le (by omega)
      nlinarith only [b]
  constructor
  · intro H i
    have P : (∑j,(m j^2-m j))=0 := by rw [sum_sub_distrib,H,sub_self]
    have Q := (sum_eq_zero_iff_of_nonneg (fun j _ ↦h j)).mp P i (mem_univ _)
    have R : m i*(m i-1)=0 := by nlinarith only [Q]
    rcases mul_eq_zero.mp R with L|L
    · exact Or.inl L
    · exact Or.inr (by omega)
  · intro H;apply sum_congr rfl;intro i _;rcases H i with a|a <;>simp [a]

/-- The exact magnetic orbital average is also given by the independent
electric finite Hermite minor formula (including its U(1) removal). -/
theorem finite_minors {N : ℕ} (hN : 0<N) (k : ℕ) (τ : ℍ) :
    T N k τ=exp (-((k:ℝ)*‖z τ‖)^2/(2*N))/(N.choose k:ℝ)*
      ∑ s∈(univ : Finset (Fin N)).powersetCard k,
        ((occupied N ‖z τ‖).submatrix (Subtype.val : s→Fin N) Subtype.val).det := by
  simp only [T,column];exact normalized_exterior_formula hN k ‖z τ‖

#print axioms genuine_S
#print axioms equality_iff
#print axioms finite_minors
end AdS5CFT4.Localization.MinusculeMagnet
