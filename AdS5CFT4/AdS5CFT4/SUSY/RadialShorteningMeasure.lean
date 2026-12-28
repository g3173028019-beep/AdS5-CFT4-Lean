import AdS5CFT4.SUSY.RadialShorteningPacket
import AdS5CFT4.SUSY.RadialSpectralMoments
import AdS5CFT4.SUSY.RadialSpectralFiberSum

/-! Actual aggregate primary and descendant measures.
Each state coefficient is a measured squared norm,
with opposite hand fixed and scalar highest-weight
packet projection already supplied. Degenerate dimensions
are summed over the true fiber, not separated. The
one- and two-supercharge descendant weights are exact
polynomial filters of the same primary measure. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialShortening
open Super.Gap RadialSpectralInverse Real Filter Set
open scoped Topology InnerProductSpace
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℂ V]
variable {side:Bool}{R:Rep side V}{wall:ℝ}(d:Packet R wall)

def mass(e:ℝ):ℝ:=groupWeight d.energy (primaryWeight d) e
def massFirst(e:ℝ):ℝ:=groupWeight d.energy (firstWeight d) e
def massSecond(e:ℝ):ℝ:=groupWeight d.energy (secondWeight d) e

def κ(wall e:ℝ):ℝ:=(e-wall)/2
def filter₂(wall e:ℝ):ℝ:=κ wall e*(κ wall e-1)

lemma mass_nonneg(e:ℝ):0≤mass d e:=tsum_nonneg (fun _=>sq_nonneg _)
lemma firstMass_nonneg(e:ℝ):0≤massFirst d e:=tsum_nonneg (fun _=>sq_nonneg _)
lemma secondMass_nonneg(e:ℝ):0≤massSecond d e:=tsum_nonneg (fun _=>sq_nonneg _)

theorem mass_summable:Summable (fun e=>‖mass d e‖):=by
  simp_rw [Real.norm_of_nonneg (mass_nonneg d _)]
  exact (group_sum d.energy (primaryWeight d) d.reference (fun _=>sq_nonneg _)).1

lemma mass_nonnegative_support(e:ℝ)(H:e<0):mass d e=0:=by
  unfold mass groupWeight
  haveI:IsEmpty (Fiber d.energy e):=⟨fun p=>(not_le_of_gt H) (p.property ▸ d.nonnegative p.val)⟩
  exact tsum_empty

theorem actual_first_filter(e:ℝ):
    massFirst d e=κ wall e*mass d e:=by
  unfold massFirst mass groupWeight
  rw [←tsum_mul_left]
  apply tsum_congr
  intro p
  rw [first_weight_read]
  unfold kappaRead κ
  rw [p.property]

theorem actual_second_filter(e:ℝ):
    massSecond d e=filter₂ wall e*mass d e:=by
  unfold massSecond mass groupWeight
  rw [←tsum_mul_left]
  apply tsum_congr
  intro p
  rw [second_weight_read]
  unfold kappaRead filter₂ κ
  rw [p.property]

theorem wall_second_invisible(e:ℝ):
    massSecond d e=0↔mass d e=0∨e=wall∨e=wall+2:=by
  rw [actual_second_filter,mul_eq_zero,or_comm]
  unfold filter₂ κ
  rw [mul_eq_zero,sub_eq_zero]
  constructor
  · rintro (H|H|H)
    · exact Or.inl H
    · right;left;linarith
    · right;right;linarith
  · rintro (H|H|H)
    · exact Or.inl H
    · right;left;linarith
    · right;right;linarith

def seqMoment(k:ℕ)(t:ℝ)(n:ℕ):ℝ:=primaryWeight d n*(d.energy n^k*exp (-t*d.energy n))

lemma seqMoment_summable(k:ℕ){t:ℝ}(T:0<t):Summable (seqMoment d k t):=by
  apply (d.reference.mul_right (momentBound k t)).of_nonneg_of_le
  · intro n;unfold seqMoment primaryWeight;positivity [d.nonnegative n]
  · intro n
    exact mul_le_mul_of_nonneg_left (energy_moment_bound k T le_rfl (d.nonnegative n)) (sq_nonneg _)

theorem actual_grouped_moment(k:ℕ){t:ℝ}(T:0<t):
    (∑'n,seqMoment d k t n)=moment (mass d) k t:=by
  have H:=group_sum d.energy (seqMoment d k t) (seqMoment_summable d k T)
    (fun n=>by unfold seqMoment primaryWeight;positivity [d.nonnegative n])
  rw [←H.2]
  unfold moment
  apply tsum_congr
  intro e
  exact group_weighted d.energy (primaryWeight d) (fun e=>e^k*exp (-t*e)) e

#print axioms actual_first_filter
#print axioms actual_second_filter
#print axioms wall_second_invisible
#print axioms actual_grouped_moment
end AdS5CFT4.SUSY.RadialShortening
