import AdS5CFT4.Gauge.STUDCPhysical
import AdS5CFT4.Gauge.STUDCConservation
/-! Momentum-orthogonal multi-charge DC current. The boost/horizon
velocity is a genuine undetermined translation zero mode, not fixed
to zero to read off a spurious full conductivity matrix.
For a no-force electric source n·E=0 the projected response P J
equals P diag(σ_H) E for every regular stationary linear solution.
No global existence of that solution or finite-frequency limit is
claimed by the local constraint and horizon calculation. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUDC
open Real Set Filter
open scoped BigOperators Topology
open AdS5CFT4.Moduli.STU
abbrev Vec:=Fin 3→ℝ
def dot(n E:Vec):ℝ:=∑i:Fin 3,n i*E i
def project(n E:Vec):Vec:=fun i=>E i-(dot n E/dot n n)*n i
def diagApply(σ E:Vec):Vec:=fun i=>σ i*E i

theorem dot_comm(n E:Vec):dot n E=dot E n:=by unfold dot;simp_rw [mul_comm]
theorem dot_self_positive {n:Vec}(h:n≠0):0<dot n n:=by
  obtain ⟨i,hi⟩:=Function.ne_iff.mp h
  have e:n i≠0:=by simpa using hi
  unfold dot
  exact Finset.sum_pos' (fun i _=>mul_self_nonneg _) ⟨i,Finset.mem_univ i,mul_self_pos.mpr e⟩
theorem project_orthogonal {n:Vec}(h:n≠0)(E:Vec):dot n (project n E)=0:=by
  have H:(dot n n)≠0:=(dot_self_positive h).ne'
  unfold project
  have D:dot n (fun i=>E i-dot n E/dot n n*n i)=
    dot n E-dot n E/dot n n*dot n n:=by simp [dot,Fin.sum_univ_three];ring
  rw [D]
  field_simp [H]
  ring
theorem project_source(n E:Vec)(h:dot n E=0):project n E=E:=by
  funext i
  simp [project,h]
theorem project_velocity(n J:Vec)(v:ℝ):project n (fun i=>J i+n i*v)=project n J:=by
  by_cases hn:n=0
  · subst n;simp [project,dot]
  · have H:(dot n n)≠0:=(dot_self_positive hn).ne'
    have F:dot n (fun i=>J i+n i*v)=dot n J+dot n n*v:=by simp [dot,Fin.sum_univ_three];ring
    funext i
    unfold project
    rw [F]
    field_simp [H]
    ring

theorem actual_projected_power(n σ E:Vec)(h:dot n E=0):
    dot E (project n (diagApply σ E))=∑i:Fin 3,σ i*(E i)^2:=by
  have P:dot E n=0:=(dot_comm _ _).trans h
  let J:=diagApply σ E
  have D:dot E (project n J)=dot E J-(dot n J/dot n n)*dot E n:=by
    simp [project,dot,Fin.sum_univ_three]
    ring
  rw [D,P,mul_zero,sub_zero]
  unfold J diagApply dot
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem actual_projected_positive(n σ E:Vec)(h:dot n E=0)
    (pos:∀i,0<σ i)(he:E≠0):0<dot E (project n (diagApply σ E)):=by
  rw [actual_projected_power n σ E h]
  obtain ⟨i,hi⟩:=Function.ne_iff.mp he
  have e:E i≠0:=by simpa using hi
  exact Finset.sum_pos' (fun i _=>mul_nonneg (pos i).le (sq_nonneg _))
    ⟨i,Finset.mem_univ i,mul_pos (pos i) (sq_pos_of_ne_zero e)⟩

theorem projected_physical_horizon {Q:Charge}{L G h:ℝ}(lp:0<L)(hp:0<h)(qp:∀i,0≤Q i)
    (s:ℝ)(E Bd:Vec):
    project (boundaryDensity Q L G h) (fun i=>physicalCurrent Q L G h h i s (E i) (Bd i))=
      project (boundaryDensity Q L G h) (diagApply (horizonConductance Q L G h) E):=by
  have F:(fun i=>physicalCurrent Q L G h h i s (E i) (Bd i))=
      (fun i=>diagApply (horizonConductance Q L G h) E i+boundaryDensity Q L G h i*(-s)):=by
    funext i
    exact actual_physical_horizon_Ohm lp hp qp i s (E i) (Bd i)
  rw [F,project_velocity]

set_option maxHeartbeats 550000 in
/-- A solution with conserved actual first-order Maxwell rows and
regular EF horizon current has the stated projected response at every
exterior radial cutoff. This is a necessary response of any such
solution, not an existence or uniqueness assumption disguised as
a computed full DC conductivity. -/
theorem projected_DC_of_solution {Q:Charge}{L G h r:ℝ}(lp:0<L)(hp:0<h)(qp:∀i,0≤Q i)(hr:h<r)
    (E:Vec)(s:ℝ→ℝ)(Bd:Fin 3→ℝ→ℝ)
    (C:∀i,ContinuousOn (fun u=>physicalCurrent Q L G h u i (s u) (E i) (Bd i u)) (Icc h r))
    (D:∀i,∀u∈Ioo h r,HasDerivAt (fun z=>physicalCurrent Q L G h z i (s z) (E i) (Bd i z)) 0 u):
    project (boundaryDensity Q L G h) (fun i=>physicalCurrent Q L G h r i (s r) (E i) (Bd i r))=
      project (boundaryDensity Q L G h) (diagApply (horizonConductance Q L G h) E):=by
  have J:(fun i=>physicalCurrent Q L G h r i (s r) (E i) (Bd i r))=
      (fun i=>physicalCurrent Q L G h h i (s h) (E i) (Bd i h)):=by
    funext i
    exact actual_horizon_trace_constant (J:=fun u=>physicalCurrent Q L G h u i (s u) (E i) (Bd i u)) hr (C i) (D i)
  rw [J,projected_physical_horizon lp hp qp]

set_option maxHeartbeats 550000 in
theorem actual_projected_boundary_DC {Q:Charge}{L G h:ℝ}(lp:0<L)(hp:0<h)(qp:∀i,0≤Q i)
    (E:Vec)(s:ℝ→ℝ)(Bd:Fin 3→ℝ→ℝ)
    (C:∀r>h,∀i,ContinuousOn (fun u=>physicalCurrent Q L G h u i (s u) (E i) (Bd i u)) (Icc h r))
    (D:∀i,∀u>h,HasDerivAt (fun z=>physicalCurrent Q L G h z i (s z) (E i) (Bd i z)) 0 u):
    Tendsto (fun r=>project (boundaryDensity Q L G h)
      (fun i=>physicalCurrent Q L G h r i (s r) (E i) (Bd i r))) atTop
      (𝓝 (project (boundaryDensity Q L G h) (diagApply (horizonConductance Q L G h) E))) :=by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop h] with r hr
  exact (projected_DC_of_solution lp hp qp hr E s Bd (C r hr) (fun i u hu=>D i u hu.1)).symm
#print axioms actual_projected_power
#print axioms projected_physical_horizon
#print axioms projected_DC_of_solution
#print axioms actual_projected_boundary_DC
end AdS5CFT4.Gauge.STUDC
