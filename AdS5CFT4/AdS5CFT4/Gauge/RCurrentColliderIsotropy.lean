import AdS5CFT4.Gauge.RCurrentColliderAngular
import AdS5CFT4.Protected.RCurrentNormalization
/-! Actual parity-even normalized current energy distributions.
The SO(2) current's scalar and Weyl two-point weights come from
the independent finite-color Wick computation, not energy flux
fitted at a special angle. Their sum yields a₂=0 for the free
unit Cartan current of SYM. This does not use nonrenormalization. -/
noncomputable section
namespace AdS5CFT4.Gauge.RCurrentCollider
open Real Complex Finset
open AdS5CFT4.Gauge.Collider (S)
open AdS5CFT4.Protected.Witten.RCurrent
open scoped BigOperators

/-- Arbitrary orthonormal detector frame, written as its real
orthogonal matrix. The transverse/longitudinal spin calculations
in the aligned frame extend by ordinary spatial rotations. -/
def rotated(ε:Pol)(R:S→S→ℝ):Pol:=fun i=>dot ε (R i)

theorem norm_rotated(ε:Pol)(R:S→S→ℝ)
    (orth:∀j k:S,∑i:S,R i j*R i k=if j=k then 1 else 0):
    norm2 (rotated ε R)=norm2 ε:=by
  unfold norm2 rotated
  simp_rw [actual_norm_expansion]
  -- Explicit finite sums; each coefficient multiplies one orthogonality row.
  have E: (∑i:S,∑j:S,∑k:S,coeff ε i j*R k i*R k j)=
      ∑i:S,∑j:S,coeff ε i j*(∑k:S,R k i*R k j):=by
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    rw [Finset.mul_sum]
    apply sum_congr rfl;intro k _;ring
  -- isolate the two needed index exchanges (don't use an arbitrary sum rewrite)
  have F:(∑i:S,∑j:S,∑k:S,coeff ε j k*R i j*R i k)=
      ∑j:S,∑k:S,∑i:S,coeff ε j k*R i j*R i k:=by
    rw [Finset.sum_comm]
    apply sum_congr rfl;intro j _
    rw [Finset.sum_comm]
  rw [F,E]
  simp_rw [orth]
  norm_num [Fin.sum_univ_three,coeff_diagonal]

theorem detector_projection(ε:Pol)(R:S→S→ℝ):
    longitudinal (rotated ε R)=Complex.normSq (dot ε (R 2)):=rfl

def scalarShape(n l:ℝ):ℝ:=3*l/n
def weylShape(n l:ℝ):ℝ:=3/2*(n-l)/n

/-- Divide the actual two-body intensities by their independent
physical S² averages, from our real angular second moments. -/
theorem normalized_intensity (ε:Pol)(e:ℝ)(ep:0<e)(hn:0<norm2 ε):
    scalarIntensity ε e/(4*e^2*(norm2 ε/3))=scalarShape (norm2 ε) (longitudinal ε) ∧
    weylIntensity ε e/(4*e^2*(2*norm2 ε/3))=weylShape (norm2 ε) (longitudinal ε):=by
  rw [true_scalar_intensity,true_weyl_intensity ε e ep.le]
  have E:transverse ε=norm2 ε-longitudinal ε:=by linarith [decomposition ε]
  rw [E]
  unfold scalarShape weylShape
  constructor <;> field_simp [ep.ne',hn.ne'] <;>ring

/-- Separate color multiplicity and independently measured current
Wick strengths per adjoint color. Both total strengths are positive. -/
def cScalar(n:ℕ):ℝ:=(n:ℝ)/(4*Real.pi^4)
def cWeyl(n:ℕ):ℝ:=(n:ℝ)/(2*Real.pi^4)*(∑i:AdS5CFT4.Protected.Witten.MaxwellSource.Idx,(charge i)^2)

theorem independent_weights(n:ℕ)(hn:0<n):
    cScalar n+cWeyl n=freeCJ n ∧
    cScalar n/freeCJ n=1/3 ∧ cWeyl n/freeCJ n=2/3:=by
  have N:0<(n:ℝ):=by exact_mod_cast hn
  unfold cScalar cWeyl freeCJ
  rw [generator_index]
  refine ⟨?_,?_,?_⟩ <;> field_simp [N.ne',Real.pi_ne_zero] <;>ring

def totalShape(n:ℕ)(ε:Pol):ℝ:=
  cScalar n/freeCJ n*scalarShape (norm2 ε) (longitudinal ε)+
  cWeyl n/freeCJ n*weylShape (norm2 ε) (longitudinal ε)

theorem actual_isotropy(n:ℕ)(hn:0<n)(ε:Pol)(hp:0<norm2 ε):
    totalShape n ε=1:=by
  obtain ⟨_,A,B⟩:=independent_weights n hn
  unfold totalShape scalarShape weylShape
  rw [A,B]
  field_simp [hp.ne'] <;>ring

/-- Conformal collider definition of parity-even parameter a₂:
    4π E/(total energy)=1+a₂(l/n−1/3).
The actual free two-body expectation forces a₂=0, if expressed
in this conventional conformal tensor basis. -/
def conventional(a n l:ℝ):ℝ:=1+a*(l/n-1/3)

theorem free_a2_zero(n:ℕ)(hn:0<n)(a:ℝ)
    (F:∀ε:Pol,0<norm2 ε→totalShape n ε=conventional a (norm2 ε) (longitudinal ε)):
    a=0:=by
  let ε:Pol:=![0,0,1]
  have N:norm2 ε=1:=by norm_num [norm2,ε,Fin.sum_univ_three]
  have J:longitudinal ε=1:=by norm_num [longitudinal,ε]
  have pos:0<norm2 ε:=by rw [N];norm_num
  have E:=F ε pos
  rw [actual_isotropy n hn ε pos,N,J] at E
  unfold conventional at E
  linarith
#print axioms normalized_intensity
#print axioms independent_weights
#print axioms actual_isotropy
#print axioms free_a2_zero
end AdS5CFT4.Gauge.RCurrentCollider
