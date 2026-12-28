import AdS5CFT4.Perturbative.SO6ScalarOperators
/-! # The actual length-two trace quotient at every SU(N), N≥2
Cyclicity kills the antisymmetric tensor. Conversely a family of traceless
Hermitian commuting probes already detects each symmetric quadratic form.
Thus the SO(6) singlet/20′ split is not a spectrum of fictitious formal
flavor states; rank-two trace relations introduce no extra null state here. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SO6
open Matrix
open scoped BigOperators
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
set_option linter.unusedSimpArgs false
def mixed (T:State) (X Y:F→Mat ι ℂ):=∑i:F,∑j:F,T i j*(X i*Y j).trace
def oneProbe (a b:ι) (i t:F):Mat ι ℂ:=if t=i then H a b else 0
theorem mixed_one {a b:ι} (D:a≠b) (i j:F) (T:State):
    mixed T (oneProbe a b i) (oneProbe a b j)=2*T i j:=by
  unfold mixed oneProbe
  rw [Finset.sum_eq_single i (by intro k _ e;simp [e]) (by simp),
    Finset.sum_eq_single j (by intro k _ e;simp [e]) (by simp)]
  simp [Hsq D,mul_comm]
theorem one_real (a b:ι) (i t:F):(oneProbe a b i t).IsHermitian ∧ (oneProbe a b i t).trace=0:=by
  by_cases h:t=i
  · simpa [oneProbe,h,probe] using probe_real a b (0:F)
  · simp [oneProbe,h]
def physical {ι:Type*} [Fintype ι] (Y:F→Mat ι ℂ):=∀t,(Y t).IsHermitian ∧ (Y t).trace=0
theorem add_physical {Y Z:F→Mat ι ℂ} (P:physical Y) (Q:physical Z):physical (Y+Z):=by
  intro i;apply And.intro ((P i).1.add (Q i).1);simp [(P i).2,(Q i).2]
theorem polarize_observable (T:State) (X Y:F→Mat ι ℂ):
    observable T (X+Y)=observable T X+observable T Y+mixed T X Y+mixed T Y X:=by
  unfold observable mixed
  simp only [Pi.add_apply,add_mul,mul_add,Matrix.trace_add,Finset.sum_add_distrib];ring
theorem transpose_observable (T:State) (Y:F→Mat ι ℂ):observable T.transpose Y=observable T Y:=by
  unfold observable;rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _;simp only [Matrix.transpose_apply];rw [Matrix.trace_mul_comm]
theorem kernel_iff {a b:ι} (D:a≠b) (T:State):
    (∀Y:F→Mat ι ℂ,physical Y→ observable T Y=0) ↔ T.transpose= -T:=by
  constructor
  · intro Z;apply Matrix.ext;intro i j
    let X:=oneProbe a b i;let Y:=oneProbe a b j
    have U:=polarize_observable T X Y
    rw [Z X (one_real a b i),Z Y (one_real a b j),Z (X+Y) (add_physical (one_real a b i) (one_real a b j)),
      mixed_one D i j,mixed_one D j i] at U
    change T j i= -T i j;linear_combination (-1/2:ℂ)*U
  · intro T0 Y _
    have A:=transpose_observable T Y;rw [T0] at A
    have P:observable (-T) Y= -observable T Y:=by simp [observable,Finset.sum_neg_distrib]
    rw [P] at A;linear_combination (-1/2:ℂ)*A
theorem symmetric_faithful {a b:ι} (D:a≠b) {T:State} (S:T.transpose=T)
    (Z:∀Y:F→Mat ι ℂ,physical Y→ observable T Y=0):T=0:=by
  have E:=(kernel_iff D T).mp Z;rw [S] at E;apply Matrix.ext;intro i j
  have Q:=congrFun (congrFun E i) j;change T i j= -T i j at Q;change T i j=0;linear_combination (1/2:ℂ)*Q
end AdS5CFT4.Perturbative.SO6
#print axioms AdS5CFT4.Perturbative.SO6.kernel_iff
