import AdS5CFT4.SUSY.ShortRecombineWeights
import AdS5CFT4.SUSY.LongGapDictionary

/-! An actual unitary radial packet in one fixed
scalar highest-weight corner. All used odd and compact
generators are the previously verified physical
su(2|1) matrices with their actual adjoints.
Physical input: a common invariant pre-Hilbert domain,
orthogonal selected highest states/overlaps at various
energies, fixed R wall, and finite reference norm.
This is a packet of physical primaries, not an assumption
that arbitrary CFT sources are already primary projected. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialShortening
open Super.Gap Super.BPS
open scoped InnerProductSpace

variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℂ V]
variable {side:Bool}(R:Rep side V)

structure Packet(wall:ℝ) where
  state:ℕ→V
  energy:ℕ→ℝ
  nonnegative:∀n,0≤energy n
  physicalPrimary:∀n,Primary R (state n) ((energy n-wall)/2) 0
  energyRead:∀n,CX R Extra.E (state n)=(energy n:ℂ) • state n
  orthogonal:∀m n,m≠n→inner ℂ (state m) (state n)=0
  reference:Summable (fun n=>‖state n‖^2)

variable {R}{wall:ℝ}(d:Packet R wall)

def kappaRead(n:ℕ):ℝ:=(d.energy n-wall)/2
def firstState(n:ℕ):V:=Q R 0 (d.state n)
def secondState(n:ℕ):V:=Q R 0 (Q R 1 (d.state n))

theorem first_actual_Gram(m n:ℕ):
    inner ℂ (firstState d m) (firstState d n)=
      (kappaRead d n:ℂ)*inner ℂ (d.state m) (d.state n):=by
  have P:=d.physicalPrimary n
  unfold firstState
  have E:=R.adjQ 0 (d.state m) (Q R 0 (d.state n))
  change inner ℂ (Q R 0 (d.state m)) (Q R 0 (d.state n))=
    inner ℂ (d.state m) (S R 0 (Q R 0 (d.state n))) at E
  rw [E,S0Q0_primary P,add_zero,inner_smul_right]
  rfl

theorem second_actual_Gram(m n:ℕ):
    inner ℂ (secondState d m) (secondState d n)=
      ((kappaRead d n*(kappaRead d n-1):ℝ):ℂ)*inner ℂ (d.state m) (d.state n):=by
  have P:=d.physicalPrimary n
  unfold secondState
  have E:=R.adjQ 0 (Q R 1 (d.state m)) (Q R 0 (Q R 1 (d.state n)))
  change inner ℂ (Q R 0 (Q R 1 (d.state m))) (Q R 0 (Q R 1 (d.state n)))=
    inner ℂ (Q R 1 (d.state m)) (S R 0 (Q R 0 (Q R 1 (d.state n)))) at E
  rw [E,scalar_S0Q0Q1 P rfl,inner_smul_right]
  have A:=R.adjQ 1 (d.state m) (Q R 1 (d.state n))
  change inner ℂ (Q R 1 (d.state m)) (Q R 1 (d.state n))=
    inner ℂ (d.state m) (S R 1 (Q R 1 (d.state n))) at A
  rw [A,S1Q1_primary P,sub_zero,inner_smul_right]
  unfold kappaRead
  push_cast
  ring

theorem descendant_orthogonal(m n:ℕ)(H:m≠n):
    inner ℂ (firstState d m) (firstState d n)=0∧
      inner ℂ (secondState d m) (secondState d n)=0:=by
  rw [first_actual_Gram,second_actual_Gram,d.orthogonal m n H,mul_zero,mul_zero]
  simp

theorem first_energy(d:Packet R wall)(L:ExtLaw R)(n:ℕ):
    CX R Extra.E (firstState d n)=((d.energy n+1/2:ℝ):ℂ) • firstState d n:=by
  unfold firstState
  have H:=extQ_eigen R L Extra.E 0 (d.state n) (d.energy n) (d.energyRead n)
  simpa [shift] using H

theorem second_energy(d:Packet R wall)(L:ExtLaw R)(n:ℕ):
    CX R Extra.E (secondState d n)=((d.energy n+1:ℝ):ℂ) • secondState d n:=by
  change CX R Extra.E (secondDesc R (d.state n))=((d.energy n+1:ℝ):ℂ) • secondDesc R (d.state n)
  have H:=second_extra R L Extra.E (d.state n) _ (d.energyRead n)
  simpa [shift] using H

def primaryWeight(n:ℕ):ℝ:=‖d.state n‖^2
def firstWeight(n:ℕ):ℝ:=‖firstState d n‖^2
def secondWeight(n:ℕ):ℝ:=‖secondState d n‖^2

theorem first_weight_read(n:ℕ):firstWeight d n=kappaRead d n*primaryWeight d n:=
  by simpa [firstWeight,firstState,primaryWeight,kappaRead] using norm_Q0 (d.physicalPrimary n)

theorem second_weight_read(n:ℕ):secondWeight d n=kappaRead d n*(kappaRead d n-1)*primaryWeight d n:=
  scalar_second_norm (d.physicalPrimary n) rfl

theorem visible_primary_wall(n:ℕ)(N:primaryWeight d n≠0):
    kappaRead d n=0∨1≤kappaRead d n:=by
  have V:d.state n≠0:=by intro H;apply N;simp [primaryWeight,H]
  exact scalar_gap (d.physicalPrimary n) V rfl

theorem second_wall_invisible(n:ℕ)(N:primaryWeight d n≠0):
    secondWeight d n=0↔d.energy n=wall∨d.energy n=wall+2:=by
  rw [second_weight_read,mul_eq_zero,or_iff_left N,mul_eq_zero,sub_eq_zero]
  unfold kappaRead
  constructor
  · rintro (H|H)
    · left;linarith
    · right;linarith
  · rintro (H|H)
    · left;linarith
    · right;linarith

-- Bridge fixed wall to genuine original SU(4) weights of every vector.
theorem physical_scalar_primary (R:Rep side V)(a b c:ℕ)(v:V)(Δ:ℝ)
    (W:weights R v a b c)(center:R.op (1:Super.SMat)=0)
    (E:R.op energy v=(Δ:ℂ) • v)(J:R.op (spin side) v=0)
    (S0:S R 0 v=0)(S1:S R 1 v=0)(Top:Super.Gap.J R v=0):
    Primary R v ((Δ-wallLevel side a b c)/2) 0:=by
  apply actual_primary R W center E
  · simpa using J
  · exact S0
  · exact S1
  · exact Top

#print axioms first_actual_Gram
#print axioms second_actual_Gram
#print axioms second_energy
#print axioms second_wall_invisible
#print axioms physical_scalar_primary
end AdS5CFT4.SUSY.RadialShortening
