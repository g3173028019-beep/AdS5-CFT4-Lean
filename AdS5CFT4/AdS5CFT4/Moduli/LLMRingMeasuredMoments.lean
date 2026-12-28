import AdS5CFT4.Moduli.LLMFermionCell
/-! Actual planar radial moments of a finite black union. Coordinates
a_i,b_i are SQUARED radii, not radial distances. The half-open
choice of intervals keeps coincident touching edges harmless for
the actual region; oriented boundary atoms can cancel there. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.RingMoments
open Real Set MeasureTheory Metric Finset
open scoped Interval BigOperators Classical

structure Bands(N:ℕ) where
  a : Fin N→ℝ
  b : Fin N→ℝ
  aNonneg : ∀i,0≤a i
  width : ∀i,a i<b i
  apart : ∀i j,i≠j→b i≤a j ∨ b j≤a i

variable {N:ℕ}
def band(B:Bands N)(i:Fin N):Set ℂ:=annulus (sqrt (B.a i)) (sqrt (B.b i))
def black(B:Bands N):Set ℂ:=⋃i,band B i

theorem bPos(B:Bands N)(i:Fin N):0<B.b i:=lt_of_le_of_lt (B.aNonneg i) (B.width i)
theorem disjointBands(B:Bands N):(Set.univ:Set (Fin N)).PairwiseDisjoint (band B):=by
  intro i _ j _ ne
  apply Set.disjoint_left.mpr
  intro z I J
  rcases B.apart i j ne with E|E
  · exact (not_le_of_gt I.2) ((sqrt_le_sqrt E).trans J.1)
  · exact (not_le_of_gt J.2) ((sqrt_le_sqrt E).trans I.1)

theorem measBand(B:Bands N)(i:Fin N):MeasurableSet (band B i):=annulus_meas _ _

theorem planar_annulus_moment{a b:ℝ}(A:0≤a)(B:a≤b)(k:ℕ):
    (∫z in annulus (sqrt a) (sqrt b),‖z‖^(2*k))=Real.pi*(b^(k+1)-a^(k+1))/(k+1):=by
  rw [annulus_radial (fun t=>t^(2*k)) (sqrt_nonneg _) (sqrt_le_sqrt B)]
  simp_rw [show ∀t:ℝ,t*t^(2*k)=t^(2*k+1) by intro t;rw [pow_succ];ring]
  rw [integral_pow]
  have ap:(sqrt a)^(2*k+1+1)=a^(k+1):=by
    rw [show 2*k+1+1=2*(k+1) by omega,pow_mul,sq_sqrt A]
  have bp:(sqrt b)^(2*k+1+1)=b^(k+1):=by
    rw [show 2*k+1+1=2*(k+1) by omega,pow_mul,sq_sqrt (A.trans B)]
  rw [ap,bp]
  push_cast
  field_simp
  <;>ring

def measured(B:Bands N)(k:ℕ):ℝ:=(∫z in black B,‖z‖^(2*k))
def readMoment(B:Bands N)(k:ℕ):ℝ:=(k+1)*measured B k/Real.pi

theorem bandMoment_int(B:Bands N)(i:Fin N)(k:ℕ):
    IntegrableOn (fun z:ℂ=>‖z‖^(2*k)) (band B i):=by
  have C:Continuous (fun z:ℂ=>‖z‖^(2*k)):=by fun_prop
  apply (C.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) (sqrt (B.b i)))).mono_set
  intro z Z
  exact mem_closedBall.mpr (by simpa [dist_zero_right] using Z.2.le)

theorem measured_formula(B:Bands N)(k:ℕ):
    readMoment B k=∑i,((B.b i)^(k+1)-(B.a i)^(k+1)):=by
  unfold readMoment measured black
  rw [integral_iUnion_fintype (measBand B) (fun i j h=>disjointBands B (by trivial) (by trivial) h) (fun i=>bandMoment_int B i k)]
  simp_rw [band,planar_annulus_moment (B.aNonneg _) (B.width _).le]
  rw [←Finset.sum_div,←Finset.mul_sum]
  field_simp [pi_ne_zero]
  <;>ring

theorem point_membership (B:Bands N)(i:Fin N)(z:ℂ):
    z∈band B i ↔ B.a i≤‖z‖^2 ∧ ‖z‖^2<B.b i:=by
  change sqrt (B.a i)≤‖z‖ ∧ ‖z‖<sqrt (B.b i) ↔ _
  rw [←sq_le_sq₀ (sqrt_nonneg _) (norm_nonneg z),←sq_lt_sq₀ (norm_nonneg z) (sqrt_nonneg _),
    sq_sqrt (B.aNonneg i),sq_sqrt (bPos B i).le]

/-- A cumulative weighted count of oriented endpoints is the
literal characteristic function, NOT a density fitted to moments. -/
def step(t x:ℝ):ℝ:=if x≤t then 1 else 0

theorem step_band(B:Bands N)(i:Fin N)(z:ℂ):
    step (‖z‖^2) (B.a i)-step (‖z‖^2) (B.b i)=if z∈band B i then 1 else 0:=by
  rw [point_membership]
  unfold step
  by_cases a:B.a i≤‖z‖^2 <;>by_cases b:B.b i≤‖z‖^2
  · simp [a,b,not_lt_of_ge b]
  · simp [a,b,lt_of_not_ge b]
  · exfalso;exact a ((B.width i).le.trans b)
  · simp [a,b]

theorem read_step(B:Bands N)(z:ℂ):
    (∑i,(step (‖z‖^2) (B.a i)-step (‖z‖^2) (B.b i)))=
      if z∈black B then 1 else 0:=by
  simp_rw [step_band]
  by_cases H:z∈black B
  · rw [if_pos H]
    obtain ⟨i,hi⟩:=mem_iUnion.mp H
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ ne
      have J:z∉band B j:=by
        intro J
        exact (Set.disjoint_left.mp (disjointBands B (by trivial) (by trivial) ne)) J hi
      simp [J]
    · simp
  · rw [if_neg H]
    apply Finset.sum_eq_zero
    intro i _
    have J:z∉band B i:=fun J=>H (mem_iUnion.mpr ⟨i,J⟩)
    simp [J]

#print axioms planar_annulus_moment
#print axioms measured_formula
#print axioms read_step
end AdS5CFT4.Moduli.LLM.RingMoments
